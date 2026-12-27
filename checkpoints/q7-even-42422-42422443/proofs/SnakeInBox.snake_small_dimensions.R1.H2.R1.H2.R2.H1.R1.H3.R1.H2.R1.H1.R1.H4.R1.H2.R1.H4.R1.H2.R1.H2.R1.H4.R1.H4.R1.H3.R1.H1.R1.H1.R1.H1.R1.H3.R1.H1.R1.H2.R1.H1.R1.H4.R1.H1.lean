import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H2_R1_H1_R1_H4_R1
import Mathlib
namespace Q7.Orbit012556
def adjacent (p x : Nat) : Bool := [1,2,4,8,16,32].contains (p ^^^ x)

def odd6 (x : Nat) : Bool :=
  ((List.range 6).countP x.testBit % 2 == 1)


-- Only the disjoint successive pairs of the projected walk are needed.
def paired : List Nat → Prop
  | [] => True
  | [_] => False
  | x :: y :: xs => adjacent x y = true ∧ paired xs


set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
private theorem flip (x y : Nat) (hx : x < 64) (a : adjacent x y) :
    odd6 x != odd6 y := by
  have all : ∀ i : Fin 64, [1,2,4,8,16,32].all
      (fun k => odd6 i.val != odd6 (i.val ^^^ k)) = true := by decide
  have t := List.all_eq_true.mp (all ⟨x,hx⟩) (x ^^^ y) (List.contains_iff_mem.mp a)
  simp only [← Nat.xor_assoc, Nat.xor_self, Nat.zero_xor] at t
  exact t

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
private theorem balance (w : List Nat) (bounds : ∀ x ∈ w, x < 64)
    (pairs : paired w) : 2 * w.countP odd6 = w.length := by
  match w with
  | [] => simp
  | [_] => exact False.elim pairs
  | x :: y :: xs =>
    have ih := balance xs (fun z hz => bounds z (by simp [hz])) pairs.2
    have f := flip x y (bounds x (by simp)) pairs.1
    cases ex : odd6 x <;> cases ey : odd6 y <;>
      simp [ex,ey] at f ⊢ <;> omega

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
-- true indexes odd holes (the two even ports).
def fstPort (b : Bool) : Nat := if b then 0 else 26
def sndPort (b : Bool) : Nat := if b then 36 else 56
def common (b : Bool) : List Nat := if b then [4,32] else [24,58]
def exclL (b : Bool) : List Nat := if b then [1,2,8,16] else [10,18,27,30]
def exclR (b : Bool) : List Nat := if b then [37,38,44,52] else [40,48,57,60]
def region (b : Bool) := common b ++ exclL b ++ exclR b
def columns (b : Bool) := (List.range 64).filter (fun x => odd6 x == b)
def outside (b : Bool) := (columns b).filter (fun x => !(region b).contains x)
def missing (w l : List Nat) := (l.filter (fun x => !w.contains x)).length

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem balanceBoth (w : List Nat) (bounds : ∀ x ∈ w, x < 64) (nd : w.Nodup)
    (size : w.length = 48) (pairs : paired w) (b : Bool) : missing w (columns b) = 8 := by
  have no : (columns b).Nodup := List.nodup_range.sublist List.filter_sublist
  have bal := balance w bounds pairs
  have cnt : w.countP (fun x => odd6 x == b) = 24 := by
    have splitCount (l : List Nat) :
        l.countP odd6 + l.countP (fun x => !odd6 x) = l.length := by
      induction l with
      | nil => simp
      | cons x xs ih => cases e : odd6 x <;> simp [e] <;> omega
    have := splitCount w
    cases b
    · simp; change w.countP (fun x => !odd6 x) = 24; omega
    · simp; change w.countP odd6 = 24; omega
  have eq : ((columns b).filter w.contains).length = w.countP (fun x => odd6 x == b) := by
    rw [List.countP_eq_length_filter]
    apply Nat.le_antisymm
    · apply List.Nodup.length_le_of_subset (no.sublist List.filter_sublist)
      intro x hx
      simp only [columns,List.mem_filter,List.contains_iff_mem] at hx ⊢
      exact ⟨hx.2,hx.1.2⟩
    · apply List.Nodup.length_le_of_subset (nd.sublist List.filter_sublist)
      intro x hx
      simp only [columns,List.mem_filter,List.contains_iff_mem,List.mem_range] at hx ⊢
      exact ⟨⟨bounds x hx.1,hx.2⟩,hx.1⟩
  have part := partition (columns b) w (fun _ => true)
  have trivialFilter (l : List Nat) : l.filter (fun _ => true) = l := by
    induction l with
    | nil => rfl
    | cons x xs ih => simp [ih]
  simp only [List.countP_eq_length_filter, trivialFilter] at part
  have total : (columns b).length = 32 := by cases b <;> decide
  unfold missing
  omega

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem missing_append (w a b : List Nat) :
    missing w (a++b) = missing w a + missing w b := by simp [missing,List.filter_append]

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem demand (w ns : List Nat) (x : Nat) (nsOk : ns.Nodup ∧ ns.length = 6 ∧ ∀ y ∈ ns, adjacent x y)
    (degree : w.countP (adjacent x) ≤ 2) : 4 ≤ missing w ns := by
  have part := partition ns w (adjacent x)
  have all (l : List Nat) (h : ∀ y ∈ l, adjacent x y) : l.countP (adjacent x) = l.length := by
    induction l with
    | nil => rfl
    | cons y ys ih =>
      simp [h y (by simp),ih (fun z hz => h z (by simp [hz]))]
  have sub := subsetCount ns w (adjacent x) nsOk.1
  rw [all ns nsOk.2.2,all _ (fun y hy => nsOk.2.2 y (List.mem_filter.mp hy).1),
    all _ (fun y hy => nsOk.2.2 y (List.mem_filter.mp hy).1)] at part
  rw [all _ (fun y hy => nsOk.2.2 y (List.mem_filter.mp hy).1)] at sub
  unfold missing; omega

-- A reusable local statement. The two lists of six distinct neighbors
-- certify the decomposition directly, without choosing a cube isometry.
def neighborhood (x : Nat) (ns : List Nat) : Prop :=
  ns.Nodup ∧ ns.length = 6 ∧ ∀ y ∈ ns, adjacent x y
instance (x ns) : Decidable (neighborhood x ns) := by unfold neighborhood; infer_instance

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem exclusive_demand (w : List Nat) (x y : Nat) (shared left right : List Nat)
    (nx : neighborhood x (shared ++ left)) (ny : neighborhood y (shared ++ right))
    (dx : w.countP (adjacent x) ≤ 2) (dy : w.countP (adjacent y) ≤ 2) :
    4 - missing w shared ≤ missing w left ∧
    4 - missing w shared ≤ missing w right := by
  have a := demand w _ x nx dx
  have c := demand w _ y ny dy
  rw [missing_append] at a c
  omega

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem pair_geometry (b : Bool) :
    odd6 (fstPort b) = odd6 (sndPort b) ∧
    (List.range 6).countP (fstPort b ^^^ sndPort b).testBit = 2 ∧
    (common b).length = 2 ∧ (exclL b).length = 4 ∧ (exclR b).length = 4 ∧
    (region b).Nodup ∧
    neighborhood (fstPort b) (common b ++ exclL b) ∧
    neighborhood (sndPort b) (common b ++ exclR b) := by
  cases b <;> decide

structure PoolCut (w : List Nat) (b : Bool) : Prop where
  eight : missing w (columns b) = 8
  left : 4 - missing w (common b) ≤ missing w (exclL b)
  right : 4 - missing w (common b) ≤ missing w (exclR b)
  outer : missing w (outside b) ≤ missing w (common b)

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem geometry (w : List Nat) (bounds : ∀ x ∈ w, x < 64) (nd : w.Nodup)
    (size : w.length = 48) (pairs : paired w)
    (degree : ∀ p ∈ [0,26,36,56], w.countP (adjacent p) ≤ 2) (b : Bool) : PoolCut w b := by
  have eight := balanceBoth w bounds nd size pairs b
  obtain ⟨_,_,_,_,_,_,nx,ny⟩ := pair_geometry b
  obtain ⟨dl,dr⟩ := exclusive_demand w _ _ _ _ _ nx ny
    (degree _ (by cases b <;> decide)) (degree _ (by cases b <;> decide))
  have sub : region b ++ outside b ⊆ columns b := by cases b <;> decide
  have nod : (region b ++ outside b).Nodup := by cases b <;> decide
  have bound : missing w (region b ++ outside b) ≤ missing w (columns b) := by
    apply List.Nodup.length_le_of_subset (nod.sublist List.filter_sublist)
    intro x hx
    obtain ⟨m,u⟩ := List.mem_filter.mp hx
    exact List.mem_filter.mpr ⟨sub m,u⟩
  simp only [region,missing_append] at bound
  exact ⟨eight,dl,dr,by omega⟩
end Q7.Orbit012556
namespace Q7.Orbit012556
abbrev Path := Fin 52 → Bool × Fin 64
abbrev pack (x : Fin 64) := x.val
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem pack_lt (x : Fin 64) : pack x < 64 := x.isLt
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem pack_injective : Function.Injective pack := fun _ _ e => Fin.ext e
abbrev col (p : Path) (i : Fin 52) := pack (p i).2
abbrev Good (p : Path) := Function.Injective p ∧ ∀ i j,
  ((p i).1=(p j).1 ∧ adjacent (col p i) (col p j)) ∨ ((p i).1≠(p j).1 ∧ (p i).2=(p j).2) ↔
  i.val+1=j.val ∨ j.val+1=i.val
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem adj_pack (x y : Fin 64) : adjacent (pack x) (pack y) ↔ adjacent (pack x) (pack y) := Iff.rfl
def Ports (p : Path) (a b c d e : Nat) (len : a+b+c+d+e=47) :=
  [col p ⟨a,by omega⟩,col p ⟨a+1+b+1,by omega⟩,
   col p ⟨a+1+b+1+c,by omega⟩,col p ⟨a+1+b+1+c+1+d+1,by omega⟩]

def side (p : Path) (k l m n : Nat) (i : Nat) :=
  if i ≤ k ∨ (l < i ∧ i ≤ m) ∨ n < i then (p 0).1 else !(p 0).1


def Shape (p : Path) (a b c d e : Nat) :=
    ∀ i, (p i).1 = side p a (a+b+1) (a+b+c+2) (a+b+c+d+3) i.val
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem sides (p : Path) (a b c d e : Nat) (_ : a+b+c+d+e=47) (sh : Shape p a b c d e) :
    ∀ i, (p i).1 = side p a (a+b+1) (a+b+c+2) (a+b+c+d+3) i.val := sh
structure Cuts where
  k : Nat
  l : Nat
  m : Nat
  n : Nat
  kl : k+1 < l
  lm : l+1 < m
  mn : m+1 < n
  hi : n < 51

def Cuts.cross (t : Cuts) (i : Nat) := i=t.k ∨ i=t.l ∨ i=t.m ∨ i=t.n
def Cuts.rank (t : Cuts) (i : Nat) :=
  if i ≤ t.k then i else if i ≤ t.l then i-1 else if i ≤ t.m then i-2 else if i ≤ t.n then i-3 else i-4

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem step (t : Cuts) (p : Path) (ord : Good p)
    (sh : ∀ i, (p i).1 = side p t.k t.l t.m t.n i.val)
    (i j : Fin 52) (ij : i.val+1=j.val) :
    (t.cross i.val ∧ t.rank i.val = t.rank j.val ∧ col p i = col p j ∧ (p i).1 ≠ (p j).1) ∨
    (¬t.cross i.val ∧ t.rank i.val + 1 = t.rank j.val ∧ adjacent (col p i) (col p j)) := by
  have a := t.kl
  have b := t.lm
  have c := t.mn
  have dh : (p i).1 ≠ (p j).1 ↔ t.cross i.val := by
    rw [sh,sh]
    unfold side Cuts.cross
    split <;> split <;> simp <;> omega
  rcases (ord.2 i j).mpr (Or.inl ij) with h | h
  · have nc := mt dh.mpr (fun z => z h.1)
    refine Or.inr ⟨nc,?_,(adj_pack _ _).mpr h.2⟩
    unfold Cuts.cross at nc
    unfold Cuts.rank
    repeat' first | omega | split
  · have cr := dh.mp h.1
    refine Or.inl ⟨cr,?_,congrArg pack h.2,h.1⟩
    unfold Cuts.cross at cr
    unfold Cuts.rank
    repeat' first | omega | split

def Cuts.pick (t : Cuts) (i : Fin 48) : Fin 52 :=
  ⟨if i.val ≤ t.k then i.val else if i.val+1 ≤ t.l then i.val+1 else
    if i.val+2 ≤ t.m then i.val+2 else if i.val+3 ≤ t.n then i.val+3 else i.val+4,
    by repeat' first | omega | split⟩

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Cuts.right (t : Cuts) (i : Fin 48) : t.rank (t.pick i) = i.val := by
  unfold pick rank
  simp only
  repeat' first | omega | split

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Cuts.bound (t : Cuts) (i : Fin 52) : t.rank i.val < 48 := by
  have := t.kl; have := t.lm; have := t.mn; have := t.hi
  unfold rank
  repeat' first | omega | split

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Cuts.fiber (t : Cuts) (i j : Fin 52) (le : i.val < j.val) :
    t.rank i.val = t.rank j.val → i.val+1=j.val := by
  have := t.kl; have := t.lm; have := t.mn
  unfold rank
  repeat' first | omega | split | intro

structure Trace (t : Cuts) (p : Path) : Prop where
  ord : Good p
  sh : ∀ i, (p i).1 = side p t.k t.l t.m t.n i.val

variable {t : Cuts} {p : Path}
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Trace.same (h : Trace t p) (i j : Fin 52) :
    col p i = col p j ↔ t.rank i.val = t.rank j.val := by
  have f : ∀ u v : Fin 52, u.val + 1 = v.val →
      (col p u = col p v ↔ t.rank u.val = t.rank v.val) := by
    intro u v uv
    rcases step t p h.ord h.sh u v uv with a|a
    · exact iff_of_true a.2.2.1 a.2.1
    · have ne : col p u ≠ col p v := by
        intro eq
        have ad := a.2.2
        rw [eq, adjacent,Nat.xor_self] at ad
        contradiction
      exact iff_of_false ne (by have := a.2.1; omega)
  constructor
  · intro eq
    by_cases s : (p i).1 = (p j).1
    · rw [h.ord.1 (Prod.ext s (pack_injective eq))]
    rcases (h.ord.2 i j).mp (Or.inr ⟨s,pack_injective eq⟩) with a|a
    · exact (f i j a).mp eq
    · exact ((f j i a).mp eq.symm).symm
  · intro e
    by_cases l : i.val < j.val
    · exact (f i j (t.fiber i j l e)).mpr e
    by_cases g : j.val < i.val
    · exact ((f j i (t.fiber j i g e.symm)).mpr e.symm).symm
    rw [show i=j from Fin.ext (by omega)]

def walk (t : Cuts) (p : Path) := List.ofFn fun i : Fin 48 => col p (t.pick i)

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Trace.mem (h : Trace t p) (x : Nat) : x ∈ walk t p ↔ ∃ i, col p i = x := by
  rw [walk,List.mem_ofFn]
  constructor
  · rintro ⟨i,rfl⟩; exact ⟨_,rfl⟩
  · rintro ⟨i,rfl⟩
    exact ⟨⟨_,t.bound i⟩,(h.same _ _).mpr (t.right _)⟩

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Trace.nd (h : Trace t p) : (walk t p).Nodup := by
  apply List.pairwise_iff_getElem.mpr
  intro i j hi hj lt eq
  simp only [walk,List.getElem_ofFn] at eq
  have e := (h.same _ _).mp eq
  rw [t.right,t.right] at e
  exact Nat.ne_of_lt lt e

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem paired_fn {n : Nat} (f : Fin n → Nat) (even : n%2 = 0)
    (adj : ∀ i j, i.val+1=j.val → adjacent (f i) (f j)) : paired (List.ofFn f) := by
  match n with
  | 0 => simp [paired]
  | 1 => omega
  | n+2 =>
    rw [List.ofFn_succ,List.ofFn_succ,paired]
    exact ⟨adj 0 (Fin.succ 0) rfl,paired_fn _ (by omega) (fun i j e =>
      adj i.succ.succ j.succ.succ (by simp; omega))⟩

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Trace.pairs (h : Trace t p) : paired (walk t p) := by
  apply paired_fn _ (by decide)
  intro i j ij
  have r := t.right j
  have pos : 0 < (t.pick j).val := by
    apply Classical.byContradiction; intro e
    rw [show (t.pick j).val=0 by omega] at r
    simp [Cuts.rank] at r
    omega
  let v : Fin 52 := ⟨(t.pick j).val - 1,by omega⟩
  have ev : v.val+1=(t.pick j).val := by simp [v]; omega
  rcases step t p h.ord h.sh v (t.pick j) ev with a|a
  · have ne : (t.pick j).val ≠ 0 := by omega
    have pick_first : ∀ u : Fin 52, t.rank u.val = j.val → (t.pick j).val ≤ u.val := by
      intro u
      unfold Cuts.rank Cuts.pick
      simp only
      repeat' first | omega | split | intro
    have := pick_first v (a.2.1.trans r)
    omega
  · have eq := (h.same v (t.pick i)).mpr (by rw [t.right]; have := a.2.1; omega)
    rw [← eq]
    exact a.2.2

def Double (p : Path) (x : Nat) := ∃ i j : Fin 52, i.val+1=j.val ∧
  col p i = x ∧ col p j = x ∧ (p i).1 ≠ (p j).1

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Trace.doubled (h : Trace t p) (i : Fin 52) (cr : t.cross i.val) : Double p (col p i) := by
  have b : i.val < 51 := by
    have := t.kl; have := t.lm; have := t.mn; have := t.hi
    unfold Cuts.cross at cr
    omega
  let j : Fin 52 := ⟨i.val+1,by omega⟩
  rcases step t p h.ord h.sh i j rfl with a|a
  · exact ⟨i,j,rfl,rfl,a.2.2.1.symm,a.2.2.2⟩
  · exact (a.1 cr).elim

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Trace.degree (h : Trace t p) (x : Nat) (dbl : Double p x) :
    (walk t p).countP (adjacent x) ≤ 2 := by
  obtain ⟨i,j,ij,ci,cj,ne⟩ := dbl
  let l : Fin 52 := ⟨i.val-1,by omega⟩
  let r : Fin 52 := ⟨(j.val+1)%52,by omega⟩
  rw [List.countP_eq_length_filter]
  suffices sub : (walk t p).filter (adjacent x) ⊆ [col p l,col p r] from
    (h.nd.sublist List.filter_sublist).length_le_of_subset sub
  intro y mem
  obtain ⟨m,a⟩ := List.mem_filter.mp mem
  obtain ⟨v,rfl⟩ := (h.mem y).mp m
  have sep : col p v ≠ x := by
    intro eq
    rw [eq,adjacent,Nat.xor_self] at a
    contradiction
  have vi : v ≠ i := fun e => sep (e ▸ ci)
  have vj : v ≠ j := fun e => sep (e ▸ cj)
  have close : ∀ u, col p u = x → (p u).1 = (p v).1 →
      u.val+1=v.val ∨ v.val+1=u.val := by
    intro u c s
    rw [← c] at a
    exact (h.ord.2 u v).mp (Or.inl ⟨s,(adj_pack _ _).mp a⟩)
  by_cases si : (p i).1 = (p v).1
  · have := close i ci si
    have eq : v = l := Fin.ext (by simp [l]; omega)
    exact List.mem_cons.mpr (Or.inl (congrArg (col p) eq))
  · have sj : (p j).1 = (p v).1 := by
      cases e : (p i).1 <;> cases f : (p j).1 <;> cases g : (p v).1 <;> simp_all
    have := close j cj sj
    have eq : v = r := Fin.ext (by simp [r,Nat.mod_eq_of_lt (show j.val+1<52 by omega)]; omega)
    simp [eq]

def cutsOf (a b c d e : Nat) (len : a+b+c+d+e=47) (hb : 2≤b) (hc : 2≤c) (hd : 2≤d) :
    Cuts := ⟨a,a+b+1,a+b+c+2,a+b+c+d+3,by omega,by omega,by omega,by omega⟩

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem port_double {a b c d e : Nat} {len : a+b+c+d+e=47} {hb : 2≤b} {hc : 2≤c} {hd : 2≤d}
    (h : Trace (cutsOf a b c d e len hb hc hd) p) (x : Nat)
    (hx : x ∈ Ports p a b c d e len) : Double p x := by
  simp only [Ports,List.mem_cons,List.not_mem_nil,or_false] at hx
  have after : ∀ i : Fin 52, i.val = a+1+b+1 ∨ i.val = a+1+b+1+c+1+d+1 → Double p (col p i) := by
    intro i e1
    let j : Fin 52 := ⟨i.val-1,by omega⟩
    have cr : (cutsOf a b c d e len hb hc hd).cross j.val := by
      simp only [Cuts.cross,cutsOf,j]
      rcases e1 with e1|e1
      · right; left; omega
      · right; right; right; omega
    rcases step _ _ h.ord h.sh j i (by simp [j]; omega) with g|g
    · rw [← g.2.2.1]; exact h.doubled j cr
    · exact (g.1 cr).elim
  rcases hx with rfl|rfl|rfl|rfl
  · exact h.doubled _ (Or.inl rfl)
  · exact after _ (Or.inl rfl)
  · apply h.doubled; right; right; left; simp [cutsOf]; omega
  · exact after _ (Or.inr rfl)

end Q7.Orbit012556
namespace Cert012556
def Valid (f : Nat → Bool) (c : Nat) : Prop :=
  ∃ k, c.testBit k ∧ f (k / 2) = (k % 2 == 0)

def pos (i : Nat) := 2^(2*i)
def neg (i : Nat) := 2^(2*i+1)

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem resolve (f : Nat → Bool) (a b i : Nat) (u : Valid f a) (v : Valid f b) :
    Valid f ((a ^^^ pos i) ||| (b ^^^ neg i)) := by
  obtain ⟨x,hx,ex⟩ := u
  obtain ⟨y,hy,ey⟩ := v
  by_cases h : 2*i=x
  · by_cases g : 2*i+1=y
    · subst x y
      rw [show 2*i/2=i by omega,show 2*i%2=0 by omega] at ex
      rw [show (2*i+1)/2=i by omega,show (2*i+1)%2=1 by omega] at ey
      simp_all
    · exact ⟨y,by simp [Nat.testBit_or,Nat.testBit_xor,neg,g,hy],ey⟩
  · exact ⟨x,by simp [Nat.testBit_or,Nat.testBit_xor,pos,h,hx],ex⟩

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem empty (f : Nat → Bool) (h : Valid f 0) : False := by
  obtain ⟨k,hk,_⟩ := h
  simp at hk
end Cert012556
namespace Cert012556
open Q7.Orbit012556
abbrev Assignment := Nat → Bool
def slot (x s : Nat) := 1+x+64*s
def endpoint (x : Nat) := 129+x
def digit (x i : Nat) := 193+12*(odd6 x).toNat + 2*i + (x.testBit i).toNat
def ports : List Nat := [0,26,36,56]
def pin (x : Nat) := ports.contains x
def goodNs (x : Nat) (ns : List Nat) : Prop :=
  ns.Nodup ∧ ∀ y ∈ ns, adjacent x y = true
instance (x ns) : Decidable (goodNs x ns) := by unfold goodNs; infer_instance

def present (f : Assignment) (x : Nat) := f (slot x 0) = true ∨ f (slot x 1) = true

structure Model (f : Assignment) : Prop where
  port : ∀ x s, x ∈ ports → s < 2 → f (slot x s) = true
  sep : ∀ x, x < 64 → x ∉ ports → f (slot x 0) = true → f (slot x 1) = true → False
  upper : ∀ x s ns, x < 64 → s < 2 → goodNs x ns →
    ns.length = (if pin x then 2 else 3) → f (slot x s) = true →
    (∀ y ∈ ns, f (slot y s) = true) → False
  lower : ∀ x s ns, x < 64 → s < 2 → goodNs x ns →
    ns.length = (if pin x then 6 else 5) → f (slot x s) = true →
    (s = 0 ∧ f (endpoint x) = true) ∨ ∃ y ∈ ns, f (slot y s) = true
  bit : ∀ x i, x < 64 → i < 6 → f (endpoint x) = true → f (digit x i) = true
  conflict : ∀ k, k < 12 → f (193+2*k) = true → f (194+2*k) = true → False
  limit : ∀ b xs cs, xs.Nodup → cs.Nodup → xs ⊆ outside b → cs ⊆ common b →
    xs.length + cs.length = 3 → (∀ y ∈ cs, present f y) → ∃ x ∈ xs, present f x

def lits (g : Nat → Nat) : List Nat → Nat
  | [] => 0
  | x::xs => g x ||| lits g xs

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem left {f : Assignment} {a b} (h : Valid f a) : Valid f (a ||| b) := by
  obtain ⟨k,t,e⟩ := h
  exact ⟨k,by simp [Nat.testBit_or,t],e⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem right {f : Assignment} {a b} (h : Valid f b) : Valid f (a ||| b) := by
  rw [Nat.or_comm]; exact left h
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem posOk {f : Assignment} {i} (h : f i = true) : Valid f (pos i) :=
  ⟨2*i,by simp [pos],by rw [show 2*i/2=i by omega,show 2*i%2=0 by omega];exact h⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem negOk {f : Assignment} {i} (h : f i ≠ true) : Valid f (neg i) :=
  ⟨2*i+1,by simp [neg],by rw [show (2*i+1)/2=i by omega,show (2*i+1)%2=1 by omega];exact Bool.eq_false_iff.mpr h⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem anyOk {f : Assignment} {g xs x} (mem : x ∈ xs) (h : Valid f (g x)) : Valid f (lits g xs) := by
  induction xs with
  | nil => contradiction
  | cons y ys ih =>
    rw [lits]
    rcases List.mem_cons.mp mem with rfl|m
    · exact left h
    · exact right (ih m)

namespace Model
variable {f : Assignment} (m : Model f)
include m
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem pinC (x s : Nat) (h : x ∈ ports ∧ s < 2) : Valid f (pos (slot x s)) :=
  posOk (m.port x s h.1 h.2)
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem sepC (x : Nat) (h : x < 64 ∧ x ∉ ports) : Valid f (neg (slot x 0) ||| neg (slot x 1)) := by
  by_cases a : f (slot x 0)
  · exact right (negOk (m.sep x h.1 h.2 a))
  exact left (negOk a)

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem upC (x s : Nat) (ns : List Nat)
    (h : x < 64 ∧ s < 2 ∧ goodNs x ns ∧ ns.length = (if pin x then 2 else 3)) :
    Valid f (neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) := by
  by_cases a : f (slot x s)
  · apply right
    apply Classical.byContradiction
    intro no
    apply m.upper x s ns h.1 h.2.1 h.2.2.1 h.2.2.2 a
    intro y hy
    exact Classical.byContradiction (fun ne => no (anyOk (g:=fun z => neg (slot z s)) hy (negOk ne)))
  exact left (negOk a)
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem lowC (x s : Nat) (ns : List Nat)
    (h : x < 64 ∧ s < 2 ∧ goodNs x ns ∧ ns.length = (if pin x then 6 else 5)) :
    Valid f (neg (slot x s) ||| (if s = 0 then pos (endpoint x) else 0) |||
      lits (fun y => pos (slot y s)) ns) := by
  by_cases a : f (slot x s)
  · rcases m.lower x s ns h.1 h.2.1 h.2.2.1 h.2.2.2 a with ⟨rfl,b⟩|⟨y,hy,b⟩
    · exact left (right (posOk b))
    · exact right (anyOk (g:=fun z => pos (slot z s)) hy (posOk b))
  exact left (left (negOk a))
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem bitC (x i : Nat) (h : x < 64 ∧ i < 6) : Valid f (neg (endpoint x) ||| pos (digit x i)) := by
  by_cases a : f (endpoint x)
  · exact right (posOk (m.bit x i h.1 h.2 a))
  exact left (negOk a)
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem conC (k : Nat) (h : k < 12) : Valid f (neg (193+2*k) ||| neg (194+2*k)) := by
  by_cases a : f (193+2*k)
  · exact right (negOk (m.conflict k h a))
  exact left (negOk a)
def both (x : Nat) := pos (slot x 0) ||| pos (slot x 1)
def regionList (b : Bool) : List Nat :=
  if b then [7,11,13,14,19,21,22,25,28,31,35,41,42,47,49,50,55,59,61,62]
  else [3,5,6,9,12,15,17,20,23,29,33,34,39,43,45,46,51,53,54,63]
def which (s t x : Nat) := if x = 4 ∨ x = 24 then s else t
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem poolC (b : Bool) (xs cs : List Nat) (s t : Nat)
    (h : xs.Nodup ∧ cs.Nodup ∧ xs ⊆ regionList b ∧ cs ⊆ common b ∧
      xs.length + cs.length = 3 ∧ s<2 ∧ t<2) :
    Valid f (lits both xs ||| lits (fun y => neg (slot y (which s t y))) cs) := by
  obtain ⟨nx,nc,xo,cc,len,hs,ht⟩ := h
  have sub : regionList b ⊆ outside b := by cases b <;> decide
  by_cases a : ∀ y ∈ cs, f (slot y (which s t y)) = true
  · have pc : ∀ y ∈ cs, present f y := by
      intro y hy
      have e := a y hy
      have dy : which s t y < 2 := by unfold which; split <;> assumption
      rcases (show which s t y = 0 ∨ which s t y = 1 by omega) with g|g
      · rw [g] at e; exact Or.inl e
      · rw [g] at e; exact Or.inr e
    obtain ⟨x,hx,p⟩ := m.limit b xs cs nx nc (fun _ h => sub (xo h)) cc len pc
    apply left
    apply anyOk hx
    exact p.elim (fun u => left (posOk u)) (fun u => right (posOk u))
  · apply right
    apply Classical.byContradiction
    intro no
    apply a
    intro y hy
    exact Classical.byContradiction (fun ne =>
      no (anyOk (g:=fun z => neg (slot z (which s t z))) hy (negOk ne)))
end Model
end Cert012556
namespace Q7.Orbit012556
open Cert012556
def layer (p : Path) (i : Fin 52) : Nat := if (p i).1 = (p 0).1 then 0 else 1
def Seen (p : Path) (x s : Nat) := ∃ i, col p i = x ∧ layer p i = s
def EndAt (p : Path) (x : Nat) := col p 0 = x ∨ col p 51 = x

structure Physical (t : Cuts) (p : Path) : Prop extends Trace t p where
  dbl : ∀ x ∈ ports, Double p x
  only : ∀ i : Fin 52, t.cross i.val → col p i ∈ ports

variable {p : Path} {t : Cuts}

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem physical {a b c d e : Nat} (len : a+b+c+d+e=47) (ord : Good p) (sh : Shape p a b c d e)
    (hb : 2≤b) (hc : 2≤c) (hd : 2≤d) (portsEq : Ports p a b c d e len = ports) :
    Physical (cutsOf a b c d e len hb hc hd) p := by
  have h : Trace (cutsOf a b c d e len hb hc hd) p := ⟨ord,sides p a b c d e len sh⟩
  refine ⟨h, fun x hx => port_double h x (portsEq.symm ▸ hx), ?_⟩
  intro i cr
  have hit : ∀ j : Fin 52, i.val+1=j.val → col p i = col p j := by
    intro j e1
    rcases step _ _ ord h.sh i j e1 with g|g
    · exact g.2.2.1
    · exact (g.1 cr).elim
  rw [←portsEq]
  simp only [Ports,List.mem_cons,List.not_mem_nil,or_false]
  simp only [Cuts.cross,cutsOf] at cr
  rcases cr with f|f|f|f
  · left; exact congrArg (col p) (Fin.ext f)
  · right; left; apply hit; simp; omega
  · right; right; left; apply congrArg (col p); apply Fin.ext; simp; omega
  · right; right; right; apply hit; simp; omega

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem layer_eq (p : Path) (i j : Fin 52) : layer p i = layer p j ↔ (p i).1 = (p j).1 := by
  unfold layer
  cases (p i).1 <;> cases (p j).1 <;> cases (p 0).1 <;> decide

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem layer_lt (p : Path) (i : Fin 52) : layer p i < 2 := by unfold layer; split <;> decide

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem col_lt (p : Path) (i : Fin 52) : col p i < 64 := pack_lt (p i).2

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Physical.endLayer (h : Physical t p) : layer p 51 = 0 := by
  have e := h.sh 51
  rw [side,if_pos (by right; right; exact t.hi)] at e
  exact if_pos e

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Physical.both (h : Physical t p) (x s : Nat) (hx : x ∈ ports) (hs : s < 2) :
    Seen p x s := by
  obtain ⟨i,j,_,a,b,c⟩ := h.dbl x hx
  have ne := mt (layer_eq p i j).mp c
  have := layer_lt p i
  have := layer_lt p j
  by_cases g : layer p i = s
  · exact ⟨i,a,g⟩
  exact ⟨j,b,by omega⟩

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Physical.sameCol (h : Physical t p) (i j : Fin 52) (eq : col p i = col p j) (ne : i ≠ j) :
    col p i ∈ ports := by
  have dif : (p i).1 ≠ (p j).1 := fun e => ne (h.ord.1 (Prod.ext e (pack_injective eq)))
  have cross : ∀ u v : Fin 52, u.val+1=v.val → col p u = col p v → col p u ∈ ports := by
    intro u v uv e
    rcases step _ _ h.ord h.sh u v uv with g|g
    · exact h.only u g.1
    · have := (h.toTrace.same u v).mp e
      have := g.2.1
      omega
  rcases (h.ord.2 i j).mp (Or.inr ⟨dif,pack_injective eq⟩) with a|a
  · exact cross i j a eq
  · rw [eq]; exact cross j i a eq.symm

def color (p : Path) (i : Fin 52) : Bool := odd6 (col p i) != (p i).1

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
private theorem flipSix (x y : Nat) (hx : x < 64) (a : adjacent x y) :
    odd6 x != odd6 y := by
  have all : ∀ i : Fin 64, [1,2,4,8,16,32].all
      (fun k => odd6 i.val != odd6 (i.val ^^^ k)) = true := by decide
  have t := List.all_eq_true.mp (all ⟨x,hx⟩) (x ^^^ y) (List.contains_iff_mem.mp a)
  simp only [← Nat.xor_assoc, Nat.xor_self, Nat.zero_xor] at t
  exact t

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Physical.opp (h : Physical t p) : odd6 (col p 0) ≠ odd6 (col p 51) := by
  have flip : ∀ i j : Fin 52, i.val+1=j.val → color p j = !(color p i) := by
    intro i j ij
    unfold color
    rcases (h.ord.2 i j).mpr (Or.inl ij) with ⟨s,a⟩|⟨s,a⟩
    · have e := flipSix _ _ (col_lt p i) ((adj_pack _ _).mpr a)
      rw [s]
      revert e
      change (odd6 (col p i) != odd6 (col p j)) = true → _
      cases odd6 (col p i) <;> cases odd6 (col p j) <;> cases (p j).1 <;> decide
    · rw [show col p i = col p j from congrArg pack a,Bool.eq_not_of_ne s]
      cases odd6 (col p j) <;> cases (p j).1 <;> decide
  have parity : ∀ n (hn : n < 52), color p ⟨n,hn⟩ =
      if n%2=0 then color p 0 else !(color p 0) := by
    intro n
    induction n with
    | zero => intro; rfl
    | succ n ih =>
      intro hn
      rw [flip ⟨n,by omega⟩ ⟨n+1,hn⟩ rfl,ih]
      split <;> split <;> first | omega | simp
  have e : color p 51 = !(color p 0) := parity 51 (by decide)
  have s : (p 51).1 = (p 0).1 := (layer_eq p 51 0).mp (by rw [h.endLayer];simp [layer])
  intro eq
  unfold color at e
  rw [eq,s] at e
  exact (Bool.not_eq_self _).mp e.symm

open scoped Classical
noncomputable def assign (p : Path) (n : Nat) : Bool := by
  classical
  exact decide (if n ≤ 128 then Seen p ((n-1)%64) ((n-1)/64)
                else if n ≤ 192 then EndAt p (n-129)
                else ∃ x i, EndAt p x ∧ i < 6 ∧ digit x i = n)

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem cell {x s : Nat} (hx : x < 64) (hs : s < 2) :
    assign p (slot x s) = true ↔ Seen p x s := by
  unfold assign slot
  rw [decide_eq_true_eq,if_pos (by omega),show (1+x+64*s-1)%64 = x by omega,
    show (1+x+64*s-1)/64 = s by omega]

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem atEnd {x : Nat} (hx : x < 64) : assign p (endpoint x) = true ↔ EndAt p x := by
  unfold assign endpoint
  rw [decide_eq_true_eq,if_neg (by omega),if_pos (by omega),show 129+x-129=x by omega]

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem bits {x i : Nat} (hx : x < 64) (hi : i < 6) (a : assign p (endpoint x) = true) :
    assign p (digit x i) = true := by
  have lo : 192 < digit x i := by unfold digit; omega
  unfold assign
  rw [decide_eq_true_eq,if_neg (by omega),if_neg (by omega)]
  exact ⟨x,i,(atEnd hx).mp a,hi,rfl⟩

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Physical.conflict (h : Physical t p) (k : Nat) (_ : k < 12)
    (a : assign p (193+2*k) = true) (b : assign p (194+2*k) = true) : False := by
  unfold assign at a b
  rw [decide_eq_true_eq,if_neg (by omega),if_neg (by omega)] at a b
  obtain ⟨x,i,ex,hi,dx⟩ := a
  obtain ⟨y,j,ey,hj,dy⟩ := b
  unfold digit at dx dy
  have eq : odd6 x = odd6 y ∧ i = j := by
    cases px : odd6 x <;> cases py : odd6 y <;>
      cases bx : x.testBit i <;> cases byy : y.testBit j <;>
      simp only [px,py,bx,byy,Bool.toNat_false,Bool.toNat_true] at dx dy <;> simp <;> omega
  have xy : x = y := by
    have neq := h.opp
    rcases ex with rfl|rfl <;> rcases ey with rfl|rfl <;> first | rfl | exact (neq eq.1).elim | exact (neq eq.1.symm).elim
  rw [xy,eq.2] at dx
  omega

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Physical.present_iff (h : Physical t p) {x : Nat} (hx : x<64) :
    present (assign p) x ↔ x ∈ walk t p := by
  rw [present, cell hx (by decide),cell hx (by decide), h.toTrace.mem]
  constructor
  · rintro (⟨i,e,_⟩ | ⟨i,e,_⟩) <;> exact ⟨i,e⟩
  · rintro ⟨i,e⟩
    have := layer_lt p i
    by_cases a : layer p i = 0
    · exact Or.inl ⟨i,e,a⟩
    · exact Or.inr ⟨i,e,by omega⟩
end Q7.Orbit012556
namespace Q7.Orbit012556
open Cert012556
variable {p : Path} {t : Cuts}

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem adjBound {x y : Nat} (bx : x < 64) (a : adjacent x y) : y < 64 := by
  have all : ∀ i : Fin 64, [1,2,4,8,16,32].all
      (fun k => decide ((i.val ^^^ k) < 64)) = true := by decide
  have g := List.all_eq_true.mp (all ⟨x,bx⟩) (x ^^^ y) (List.contains_iff_mem.mp a)
  simp [← Nat.xor_assoc] at g
  exact g

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem sixCap {x : Nat} {ys : List Nat} (nd : ys.Nodup) (ad : ∀ y ∈ ys, adjacent x y) :
    ys.length ≤ 6 := by
  apply List.Nodup.length_le_of_subset nd (l₂:=[1,2,4,8,16,32].map (fun z => x ^^^ z))
  intro y hy
  exact List.mem_map.mpr ⟨x ^^^ y,List.contains_iff_mem.mp (ad y hy),
    by rw [← Nat.xor_assoc,Nat.xor_self,Nat.zero_xor]⟩

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Physical.upper (h : Physical t p) (x s : Nat) (ns : List Nat)
    (bx : x<64) (bs : s<2) (n : goodNs x ns) (sz : ns.length = if pin x then 2 else 3)
    (a : assign p (slot x s)) (all : ∀ y ∈ ns, assign p (slot y s) = true) : False := by
  obtain ⟨i,ci,li⟩ := (cell bx bs).mp a
  let l : Fin 52 := ⟨i.val-1,by omega⟩
  let r : Fin 52 := ⟨(i.val+1)%52,by omega⟩
  have close : ∀ j : Fin 52, (i.val+1=j.val ∨ j.val+1=i.val) →
      col p j ∈ [col p l,col p r] := by
    intro j e
    rcases e with e|e
    · have g : j=r := Fin.ext (by simp [r,Nat.mod_eq_of_lt (show i.val+1<52 by omega)]; omega)
      simp [g]
    · have g : j=l := Fin.ext (by simp [l]; omega)
      simp [g]
  have sub : ns ⊆ [col p l,col p r] := by
    intro y hy
    have adj := n.2 y hy
    obtain ⟨j,cj,lj⟩ := (cell (adjBound bx adj) bs).mp (all y hy)
    rw [← ci,← cj] at adj
    rw [← cj]
    exact close j ((h.ord.2 i j).mp (Or.inl ⟨(layer_eq p i j).mp (li.trans lj.symm),
      (adj_pack _ _).mp adj⟩))
  split at sz
  · rename_i hit
    have hp : x ∈ ports := List.contains_iff_mem.mp hit
    have xx : x ∉ ns := by
      intro hx
      have ad := n.2 x hx
      rw [adjacent,Nat.xor_self] at ad; contradiction
    have ox : x ∈ [col p l,col p r] := by
      obtain ⟨j,cj,lj⟩ := h.both x (1-s) hp (by omega)
      have dif : (p i).1 ≠ (p j).1 := by
        intro e
        have := (layer_eq p i j).mpr e
        omega
      rw [← cj]
      exact close j ((h.ord.2 i j).mp (Or.inr ⟨dif,pack_injective (ci.trans cj.symm)⟩))
    have b := (List.nodup_cons.mpr ⟨xx,n.1⟩).length_le_of_subset (List.cons_subset.mpr ⟨ox,sub⟩)
    simp [sz] at b
  · have b := n.1.length_le_of_subset sub
    simp [sz] at b

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Physical.lower (h : Physical t p) (x s : Nat) (ns : List Nat)
    (bx : x<64) (bs : s<2) (n : goodNs x ns) (sz : ns.length = if pin x then 6 else 5)
    (a : assign p (slot x s)) :
    (s = 0 ∧ assign p (endpoint x) = true) ∨ ∃ y ∈ ns, assign p (slot y s) = true := by
  obtain ⟨i,ci,li⟩ := (cell bx bs).mp a
  by_cases lo : i = 0
  · subst i
    exact Or.inl ⟨by simpa [layer] using li.symm,(atEnd bx).mpr (Or.inl ci)⟩
  by_cases hi : i = 51
  · subst i
    exact Or.inl ⟨li.symm.trans h.endLayer,(atEnd bx).mpr (Or.inr ci)⟩
  right
  let l : Fin 52 := ⟨i.val-1,by omega⟩
  let r : Fin 52 := ⟨i.val+1,by omega⟩
  have le : l.val+1=i.val := by simp [l]; omega
  have re : i.val+1=r.val := rfl
  have lr : col p l ≠ col p r := by
    intro eq
    have := t.fiber l r (by omega) ((h.toTrace.same l r).mp eq)
    omega
  apply Classical.byContradiction
  intro no
  have near : ∀ j : Fin 52, i.val+1=j.val ∨ j.val+1=i.val →
      (col p j = x ∧ x ∈ ports) ∨ (adjacent x (col p j) = true ∧ col p j ∉ ns) := by
    intro j ij
    rcases (h.ord.2 i j).mpr ij with ⟨sl,adj⟩|⟨dif,eq⟩
    · right
      refine ⟨ci ▸ (adj_pack _ _).mpr adj,?_⟩
      intro mem
      exact no ⟨_,mem,(cell (col_lt p j) bs).mpr ⟨j,rfl,((layer_eq p i j).mpr sl).symm.trans li⟩⟩
    · have same : col p i = col p j := congrArg pack eq
      exact Or.inl ⟨same.symm.trans ci,ci ▸ h.sameCol i j same (by omega)⟩
  have six : ∀ y, adjacent x y → y ∉ ns → ns.length ≤ 5 := by
    intro y ad ny
    have b := sixCap (x:=x) (List.nodup_cons.mpr ⟨ny,n.1⟩) (by
      intro z hz
      rcases List.mem_cons.mp hz with rfl|m
      · exact ad
      exact n.2 _ m)
    simp at b
    omega
  have u := near l (Or.inr le)
  have v := near r (Or.inl re)
  simp only [pin,List.contains_iff_mem] at sz
  rcases u with ⟨u,hp⟩|⟨u,nu⟩ <;> rcases v with ⟨v,hq⟩|⟨v,nv⟩
  · exact lr (u.trans v.symm)
  · rw [if_pos hp] at sz; have := six _ v nv; omega
  · rw [if_pos hq] at sz; have := six _ u nu; omega
  · have nd : (col p l :: col p r :: ns).Nodup :=
      List.nodup_cons.mpr ⟨by simp [lr,nu],List.nodup_cons.mpr ⟨nv,n.1⟩⟩
    have b := sixCap (x:=x) nd (by
      intro z hz
      simp only [List.mem_cons] at hz
      rcases hz with rfl|rfl|m
      · exact u
      · exact v
      exact n.2 _ m)
    simp at b
    split at sz <;> omega
end Q7.Orbit012556
namespace Q7.Orbit012556
open Cert012556
variable {p : Path} {t : Cuts}

-- Three nonzero words supply bits 1, 2 and 4 of each column mask.
def encode (v x y : Nat) : List Nat :=
  (List.range 6).map fun i => (v.testBit i).toNat + 2*(x.testBit i).toNat + 4*(y.testBit i).toNat

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem tuple_digits : encode 26 36 56 = [0,1,2,5,5,6] := by decide

-- A pair of ports has a two-column intersection. If k of these are occupied,
-- at most 2-k columns can be missing outside the two neighborhoods.
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Physical.limit (h : Physical t p) (cut : ∀ b, PoolCut (walk t p) b)
    (b : Bool) (xs cs : List Nat) (nx : xs.Nodup) (nc : cs.Nodup)
    (xo : xs ⊆ outside b) (cc : cs ⊆ common b)
    (len : xs.length + cs.length = 3) (pc : ∀ y ∈ cs, present (assign p) y) :
    ∃ x ∈ xs, present (assign p) x := by
  apply Classical.byContradiction
  intro no
  let w := walk t p
  have xm : xs.length ≤ missing w (outside b) := by
    apply nx.length_le_of_subset
    intro x hx
    have o := xo hx
    have bx := List.mem_range.mp (List.mem_filter.mp (List.mem_filter.mp o).1).1
    have nw : x ∉ w := fun yes => no ⟨x,hx,(h.present_iff bx).mpr yes⟩
    exact List.mem_filter.mpr ⟨o,by simp [nw]⟩
  let vacant := (common b).filter (fun x => !w.contains x)
  have nd : (common b).Nodup := by cases b <;> decide
  have both : (cs ++ vacant).Nodup := by
    refine List.nodup_append.mpr ⟨nc,nd.sublist List.filter_sublist,?_⟩
    intro x hx y hy e
    subst y
    have bx : x<64 := List.mem_range.mp ((show common b ⊆ List.range 64 by cases b <;> decide) (cc hx))
    have mem : x ∈ w := (h.present_iff bx).mp (pc x hx)
    have miss := (List.mem_filter.mp hy).2
    simp [mem] at miss
  have sub : cs ++ vacant ⊆ common b := by
    intro x hx
    exact (List.mem_append.mp hx).elim (fun u => cc u) (fun u => (List.mem_filter.mp u).1)
  have sum := both.length_le_of_subset sub
  rw [List.length_append,show (common b).length = 2 by cases b <;> decide] at sum
  change cs.length + missing w (common b) ≤ 2 at sum
  have bound : missing w (outside b) ≤ missing w (common b) := (cut b).outer
  omega

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Physical.model (h : Physical t p) (cut : ∀ b, PoolCut (walk t p) b) :
    Model (assign p) := by
  refine ⟨?_,?_,h.upper,h.lower,fun _ _ => bits,h.conflict,h.limit cut⟩
  · intro x s hx hs
    have bx : x<64 := by
      simp [ports] at hx;omega
    exact (cell bx hs).mpr (h.both x s hx hs)
  · intro x bx out a b
    obtain ⟨i,ci,li⟩ := (cell bx (by decide)).mp a
    obtain ⟨j,cj,lj⟩ := (cell bx (by decide)).mp b
    apply out
    rw [← ci]
    exact h.sameCol i j (ci.trans cj.symm) (by intro e; subst j;omega)
end Q7.Orbit012556
namespace Q7.Orbit012556
open Cert012556
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem physicalSet {p : Path} {a b c d e : Nat} (len : a+b+c+d+e=47) (ord : Good p) (sh : Shape p a b c d e)
    (hb : 2≤b) (hc : 2≤c) (hd : 2≤d) (portsEq : ∀ x, x ∈ Ports p a b c d e len ↔ x ∈ ports) :
    Physical (cutsOf a b c d e len hb hc hd) p := by
  have h : Trace (cutsOf a b c d e len hb hc hd) p := ⟨ord,sides p a b c d e len sh⟩
  refine ⟨h, fun x hx => port_double h x ((portsEq x).mpr hx), ?_⟩
  intro i cr
  have hit : ∀ j : Fin 52, i.val+1=j.val → col p i = col p j := by
    intro j e1
    rcases step _ _ ord h.sh i j e1 with g|g
    · exact g.2.2.1
    · exact (g.1 cr).elim
  apply (portsEq _).mp
  simp only [Ports,List.mem_cons,List.not_mem_nil,or_false]
  simp only [Cuts.cross,cutsOf] at cr
  rcases cr with f|f|f|f
  · left; exact congrArg (col p) (Fin.ext f)
  · right; left; apply hit; simp; omega
  · right; right; left; apply congrArg (col p); apply Fin.ext; simp; omega
  · right; right; right; apply hit; simp; omega


set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem bridgeSet (p : Path) (a b c d e : Nat) (len : a+b+c+d+e=47)
    (ord : Good p) (sh : Shape p a b c d e) (hb : 2≤b) (hc : 2≤c) (hd : 2≤d)
    (ports : ∀ x, x ∈ Ports p a b c d e len ↔ x ∈ [0,26,36,56]) :
    let w := walk (cutsOf a b c d e len hb hc hd) p
    (∀ x, x ∈ w ↔ ∃ i, col p i = x) ∧ ∀ color : Bool, PoolCut w color := by
  have h : Trace (cutsOf a b c d e len hb hc hd) p := ⟨ord,sides p a b c d e len sh⟩
  refine ⟨h.mem,geometry _ ?_ h.nd List.length_ofFn h.pairs ?_⟩
  · intro x hx
    obtain ⟨i,rfl⟩ := (h.mem x).mp hx
    exact pack_lt (p i).2
  · intro x hx
    exact h.degree x (port_double h x ((ports x).mpr hx))
end Q7.Orbit012556
open Q7.Orbit012556 Cert012556



namespace ReplayFast

def Sat (f : Nat → Bool) (m : Nat) : Prop :=
  ∃ i, m.testBit i = true ∧ f (i / 2) = (i % 2 == 0)

def merge (x y k : Nat) : Nat :=
  (x ^^^ (2 ^ (2 * k))) ||| (y ^^^ (2 ^ (2 * k + 1)))

theorem merge_sound {f : Nat → Bool} {x y : Nat} (a : Sat f x) (b : Sat f y) (k : Nat) :
    Sat f (merge x y k) := by
  obtain ⟨i, h, e⟩ := a
  obtain ⟨j, g, d⟩ := b
  by_cases u : 2 * k = i
  · by_cases v : 2 * k + 1 = j
    · subst i j
      have e' : f k = true := by simpa [Nat.mul_div_cancel_left _ (by decide : 0 < 2)] using e
      have d' : f k = false := by
        have h1 : (2 * k + 1) / 2 = k := by omega
        have h2 : (2 * k + 1) % 2 = 1 := by omega
        rw [h1, h2] at d
        exact d
      rw [e'] at d'; cases d'
    · refine ⟨j, ?_, d⟩
      simp [merge, Nat.testBit_or, Nat.testBit_xor, Nat.testBit_two_pow, v, g]
  · refine ⟨i, ?_, e⟩
    simp [merge, Nat.testBit_or, Nat.testBit_xor, Nat.testBit_two_pow, u, h]

theorem or_sound {f : Nat → Bool} {x y : Nat} (a : Sat f x) : Sat f (x ||| y) := by
  obtain ⟨i, h, e⟩ := a
  exact ⟨i, by simp [Nat.testBit_or, h], e⟩

theorem refute {f : Nat → Bool} (h : Sat f 0) : False := by
  obtain ⟨i, a, _⟩ := h
  simp at a

def evenMask (n : Nat) : Nat := (4 ^ n - 1) / 3

theorem evenMask_succ (n : Nat) : evenMask (n + 1) = 1 + 4 * evenMask n := by
  have hdiv : ∀ t, 3 ∣ (4 ^ t - 1) := by
    intro t
    induction t with
    | zero => exact ⟨0, rfl⟩
    | succ k ih =>
      obtain ⟨q, hq⟩ := ih
      have hgk : 1 ≤ 4 ^ k := Nat.one_le_pow k 4 (by decide)
      refine ⟨4 * q + 1, ?_⟩
      rw [Nat.pow_succ, Nat.mul_comm]
      omega
  unfold evenMask
  have h4 : 4 ^ (n + 1) = 4 * 4 ^ n := by rw [Nat.pow_succ, Nat.mul_comm]
  have hge : 1 ≤ 4 ^ n := Nat.one_le_pow n 4 (by decide)
  obtain ⟨q, hq⟩ := hdiv n
  omega

theorem evenMask_even (n : Nat) : ∀ k, (evenMask n).testBit k = true → k % 2 = 0 := by
  induction n with
  | zero => intro k hk; simp [evenMask] at hk
  | succ n ih =>
    intro k hk
    rw [evenMask_succ] at hk
    match k with
    | 0 => rfl
    | 1 =>
      have : (1 + 4 * evenMask n).testBit 1 = false := by
        rw [Nat.testBit_succ]
        have h1 : (1 + 4 * evenMask n) / 2 = 2 * evenMask n := by omega
        rw [h1, Nat.testBit_zero]
        have h2 : (2 * evenMask n) % 2 = 0 := by omega
        simp [h2]
      rw [this] at hk; cases hk
    | k + 2 =>
      rw [Nat.testBit_succ, Nat.testBit_succ] at hk
      have hdiv : (1 + 4 * evenMask n) / 2 / 2 = evenMask n := by omega
      rw [hdiv] at hk
      have := ih k hk
      omega

def res (mask x y : Nat) : Nat :=
  let m := (x &&& (y >>> 1)) &&& mask
  if m != 0 then
    let p := m ^^^ (m &&& (m - 1))
    (x ^^^ p) ||| (y ^^^ (p * 2))
  else
    let m2 := ((x >>> 1) &&& y) &&& mask
    if m2 != 0 then
      let p := m2 ^^^ (m2 &&& (m2 - 1))
      (y ^^^ p) ||| (x ^^^ (p * 2))
    else
      x ||| y

theorem res_sound {f : Nat → Bool} {n x y : Nat} (a : Sat f x) (b : Sat f y) :
    Sat f (res (evenMask n) x y) := by
  unfold res; dsimp only; split
  · rename_i hm
    have hm0 : ((x &&& (y >>> 1)) &&& evenMask n) ≠ 0 := by intro h; simp [h] at hm
    obtain ⟨j, hj_bit, hj_eq⟩ := lsb_pow2 _ hm0
    have hmask : (evenMask n).testBit j = true := by simp [Nat.testBit_and] at hj_bit; exact hj_bit.2
    have hev : j % 2 = 0 := evenMask_even n j hmask
    have hj2 : j = 2 * (j / 2) := by omega
    rw [hj_eq, hj2, show 2 ^ (2 * (j / 2)) * 2 = 2 ^ (2 * (j / 2) + 1) by rw [Nat.pow_succ]]
    exact merge_sound a b (j / 2)
  · split
    · rename_i hm2
      have hm0 : (((x >>> 1) &&& y) &&& evenMask n) ≠ 0 := by intro h; simp [h] at hm2
      obtain ⟨j, hj_bit, hj_eq⟩ := lsb_pow2 _ hm0
      have hmask : (evenMask n).testBit j = true := by simp [Nat.testBit_and] at hj_bit; exact hj_bit.2
      have hev : j % 2 = 0 := evenMask_even n j hmask
      have hj2 : j = 2 * (j / 2) := by omega
      rw [hj_eq, hj2, show 2 ^ (2 * (j / 2)) * 2 = 2 ^ (2 * (j / 2) + 1) by rw [Nat.pow_succ]]
      exact merge_sound b a (j / 2)
    · exact or_sound a

/-- Compact sparse clause decoder: packs 13-bit literal indices (supports up to 4,096 vars). -/
def mkLits : Nat → Nat → Nat
  | 0, _ => 0
  | n + 1, v => if v == 0 then 0 else (1 <<< (v &&& 8191)) ||| mkLits n (v >>> 13)

inductive Store4 where
  | tip : Nat → Store4
  | node : Store4 → Store4 → Store4 → Store4 → Store4

def lf (v : Nat) : Store4 := .tip (mkLits 64 v)

def get4 : Store4 → Nat → Nat
  | .tip v, _ => v
  | .node a b c d, i =>
    let r := i % 4; let q := i / 4
    if r < 2 then if r == 0 then get4 a q else get4 b q
    else if r == 2 then get4 c q else get4 d q

def put4 : Nat → Store4 → Nat → Nat → Store4
  | 0, _, _, x => .tip x
  | n + 1, .tip v, i, x =>
    let t := Store4.tip v; let r := i % 4; let q := i / 4
    if r < 2 then
      if r == 0 then .node (put4 n t q x) t t t else .node t (put4 n t q x) t t
    else
      if r == 2 then .node t t (put4 n t q x) t else .node t t t (put4 n t q x)
  | n + 1, .node a b c d, i, x =>
    let r := i % 4; let q := i / 4
    if r < 2 then
      if r == 0 then .node (put4 n a q x) b c d else .node a (put4 n b q x) c d
    else
      if r == 2 then .node a b (put4 n c q x) d else .node a b c (put4 n d q x)

def Good4 (f : Nat → Bool) (s : Store4) : Prop := ∀ i, Sat f (get4 s i)

theorem put4_sound {f : Nat → Bool} (n : Nat) {s : Store4} (h : Good4 f s) (i : Nat) {x : Nat} (hx : Sat f x) :
    Good4 f (put4 n s i x) := by
  induction n generalizing s i with
  | zero => intro _; exact hx
  | succ n ih =>
    cases s with
    | tip v =>
      have hv : Good4 f (.tip v) := h
      have t := ih hv (i / 4)
      intro k; simp only [put4]
      split <;> split <;> (rw [get4]; split <;> split <;> first | exact t (k / 4) | exact hv 0)
    | node a b c d =>
      have ha : Good4 f a := fun j => by
        have := h (4 * j); simpa [get4, show (4 * j) % 4 = 0 by omega, show (4 * j) / 4 = j by omega] using this
      have hb : Good4 f b := fun j => by
        have := h (4 * j + 1); simpa [get4, show (4 * j + 1) % 4 = 1 by omega, show (4 * j + 1) / 4 = j by omega] using this
      have hc : Good4 f c := fun j => by
        have := h (4 * j + 2); simpa [get4, show (4 * j + 2) % 4 = 2 by omega, show (4 * j + 2) / 4 = j by omega] using this
      have hd : Good4 f d := fun j => by
        have := h (4 * j + 3); simpa [get4, show (4 * j + 3) % 4 = 3 by omega, show (4 * j + 3) / 4 = j by omega] using this
      intro k; simp only [put4]
      split <;> split <;> (rw [get4]; split <;> split <;> first
        | exact ih ha (i / 4) (k / 4) | exact ih hb (i / 4) (k / 4)
        | exact ih hc (i / 4) (k / 4) | exact ih hd (i / 4) (k / 4)
        | exact ha (k / 4) | exact hb (k / 4) | exact hc (k / 4) | exact hd (k / 4))

def Claims4 (f : Nat → Bool) : Store4 → Prop
  | .tip m => Sat f m
  | .node a b c d => Claims4 f a ∧ Claims4 f b ∧ Claims4 f c ∧ Claims4 f d

theorem init4 {s : Store4} {f : Nat → Bool} (h : Claims4 f s) : Good4 f s := by
  induction s with
  | tip m => exact fun _ => h
  | node a b c d iha ihb ihc ihd =>
    obtain ⟨ha, hb, hc, hd⟩ := h; intro i; rw [get4]
    split <;> split
    · exact iha ha _
    · exact ihb hb _
    · exact ihc hc _
    · exact ihd hd _

inductive Prog where
  | w4 : Nat → Nat → Nat → Nat → Prog
  | seq : Prog → Prog → Prog

def stepTok (depth : Nat) (mask : Nat) (st : Store4 × Nat) (tok : Nat) : Store4 × Nat :=
  let tag := tok &&& 3
  let slot := tok >>> 2
  if tag == 0 then st
  else if tag == 1 then (st.1, get4 st.1 slot)
  else if tag == 2 then (st.1, res mask st.2 (get4 st.1 slot))
  else (put4 depth st.1 slot st.2, st.2)

def stepWord (depth : Nat) (mask : Nat) (st : Store4 × Nat) (w : Nat) : Store4 × Nat :=
  let st := stepTok depth mask st (w &&& 32767)
  let w := w >>> 15
  let st := stepTok depth mask st (w &&& 32767)
  let w := w >>> 15
  let st := stepTok depth mask st (w &&& 32767)
  stepTok depth mask st (w >>> 15)

def runProg (depth : Nat) (mask : Nat) : Store4 × Nat → Prog → Store4 × Nat
  | st, .w4 a b c d =>
    let st := stepWord depth mask st a
    let st := stepWord depth mask st b
    let st := stepWord depth mask st c
    stepWord depth mask st d
  | st, .seq p q => runProg depth mask (runProg depth mask st p) q

theorem stepTok_sound {f : Nat → Bool} (depth n : Nat) {st : Store4 × Nat}
    (hs : Good4 f st.1) (ha : Sat f st.2) (tok : Nat) :
    Good4 f (stepTok depth (evenMask n) st tok).1 ∧ Sat f (stepTok depth (evenMask n) st tok).2 := by
  unfold stepTok; dsimp only; split
  · exact ⟨hs, ha⟩
  · split
    · exact ⟨hs, hs _⟩
    · split
      · exact ⟨hs, res_sound ha (hs _)⟩
      · exact ⟨put4_sound depth hs _ ha, ha⟩

theorem stepWord_sound {f : Nat → Bool} (depth n : Nat) {st : Store4 × Nat}
    (hs : Good4 f st.1) (ha : Sat f st.2) (w : Nat) :
    Good4 f (stepWord depth (evenMask n) st w).1 ∧ Sat f (stepWord depth (evenMask n) st w).2 := by
  unfold stepWord; dsimp only
  have h1 := stepTok_sound depth n hs ha (w &&& 32767)
  have h2 := stepTok_sound depth n h1.1 h1.2 ((w >>> 15) &&& 32767)
  have h3 := stepTok_sound depth n h2.1 h2.2 (((w >>> 15) >>> 15) &&& 32767)
  exact stepTok_sound depth n h3.1 h3.2 (((w >>> 15) >>> 15) >>> 15)

theorem runProg_sound {f : Nat → Bool} (depth n : Nat) {st : Store4 × Nat}
    (hs : Good4 f st.1) (ha : Sat f st.2) (p : Prog) :
    Good4 f (runProg depth (evenMask n) st p).1 ∧ Sat f (runProg depth (evenMask n) st p).2 := by
  induction p generalizing st with
  | w4 a b c d =>
    unfold runProg; dsimp only
    have h1 := stepWord_sound depth n hs ha a
    have h2 := stepWord_sound depth n h1.1 h1.2 b
    have h3 := stepWord_sound depth n h2.1 h2.2 c
    exact stepWord_sound depth n h3.1 h3.2 d
  | seq p q ihp ihq =>
    unfold runProg
    have h1 := ihp hs ha
    exact ihq h1.1 h1.2

/-- Chunked splice: transfers ONLY the changed live slots between independent kernel theorems,
    resetting Lean's WHNF cache so peak RAM stays flat across arbitrary numbers of chunks! -/
def fits4 (s : Store4) : List (Nat × Nat) → Bool
  | [] => true
  | (i, v) :: t => (get4 s i == mkLits 64 v) && fits4 s t

def carry4 (depth : Nat) (s : Store4) : List (Nat × Nat) → Store4
  | [] => s
  | (i, v) :: t => put4 depth (carry4 depth s t) i (mkLits 64 v)

theorem splice4 {f : Nat → Bool} {depth n : Nat} {s : Store4} (hs : Good4 f s)
    {p : Prog} {a : List (Nat × Nat)}
    (ok : fits4 (runProg depth (evenMask n) (s, get4 s 0) p).1 a = true) :
    Good4 f (carry4 depth s a) := by
  have r := (runProg_sound (st := (s, get4 s 0)) depth n hs (hs 0) p).1
  induction a with
  | nil => exact hs
  | cons hd tl ih =>
    rcases hd with ⟨i, v⟩
    simp only [fits4, Bool.and_eq_true, beq_iff_eq] at ok
    apply put4_sound depth (ih ok.2) i
    rw [← ok.1]
    exact r i

theorem finish_prog {f : Nat → Bool} (depth n : Nat) {s : Store4} (hs : Good4 f s) (p : Prog)
    (he : (runProg depth (evenMask n) (s, get4 s 0) p).2 = 0) : False := by
  have h := (runProg_sound (st := (s, get4 s 0)) depth n hs (hs 0) p).2
  rw [he] at h
  exact refute h

theorem finish_target {f : Nat → Bool} (depth n : Nat) {s : Store4} (hs : Good4 f s) (p : Prog)
    {m : Nat} (he : (runProg depth (evenMask n) (s, get4 s 0) p).2 = m) : Sat f m := by
  have h := (runProg_sound (st := (s, get4 s 0)) depth n hs (hs 0) p).2
  rw [he] at h
  exact h


-- A source-format decoder only: returns the existing certified Prog, preserving each w4.
def packedGroup : Nat → Nat → Prog
  | 0, x =>
    let mask : Nat := 1152921504606846975
    .w4 (x &&& mask) ((x >>> 60) &&& mask)
      ((x >>> 120) &&& mask) (x >>> 180)
  | d + 1, x =>
    let n := 240 * 2 ^ d
    .seq (packedGroup d (x &&& ((1 <<< n) - 1))) (packedGroup d (x >>> n))

end ReplayFast

open ReplayFast ReplayFast.Store4
private abbrev w := ReplayFast.Prog.w4
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 524288 in
private def s26491 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 9298023799943902789678) (lf 57349) (lf 57349)) (node (lf 130304812916909) (lf 1153011673688178696) (lf 130304812916909) (lf 130304812916909)) (node (lf 8255152219) (lf 9445723842328297963546) (lf 8255152219) (lf 8255152219)) (lf 1157564759124213952)) (node (node (lf 11745353871) (lf 891789700019830796) (lf 11745353871) (lf 11745353871)) (node (lf 974905) (lf 999889286625738764) (lf 974905) (lf 974905)) (node (lf 141302345375905) (lf 8117459201921619902512) (lf 141302345375905) (lf 141302345375905)) (lf 3522881)) (node (node (lf 990895282853224602) (lf 1112511164086730778) (lf 990895282853224602) (lf 990895282853224602)) (node (lf 106115557138605) (lf 8781370833098833657870) (lf 106115557138605) (lf 106115557138605)) (lf 1639378441399517228) (lf 3539315)) (node (node (lf 125906229502117) (lf 1071978769118249054) (lf 125906229502117) (lf 125906229502117)) (node (lf 14027382921) (lf 17181212800) (lf 14027382921) (lf 14027382921)) (lf 1153058410315284712) (lf 138551351017536))) (node (node (node (lf 73733) (lf 9150548947436481200212) (lf 73733) (lf 73733)) (node (lf 7449468943) (lf 9445669789237164769288) (lf 7449468943) (lf 7449468943)) (node (lf 12839492374438441861148) (lf 8191147090228696973344) (lf 12839492374438441861148) (lf 12839492374438441861148)) (lf 3178765)) (node (node (lf 18143619768329) (lf 846775145766289422) (lf 18143619768329) (lf 18143619768329)) (node (lf 1368215) (lf 8781541968785162420236) (lf 1368215) (lf 1368215)) (node (lf 13134604257418583777378) (lf 8781695110963702595632) (lf 13134604257418583777378) (lf 13134604257418583777378)) (lf 3244363)) (node (node (lf 105014166282383) (lf 98418103189552) (lf 105014166282383) (lf 105014166282383)) (node (lf 4228243487) (lf 7674737325460087685134) (lf 4228243487) (lf 4228243487)) (lf 139654017630382) (lf 3277185)) (node (node (lf 8486285992611741450374) (lf 8707493781512778776584) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 1630351) (lf 130854501072956) (lf 1630351) (lf 1630351)) (lf 70926889492541) (lf 1884262))) (node (node (node (lf 11208302727) (lf 2023475) (lf 11208302727) (lf 11208302727)) (node (lf 35737416622121) (lf 8559928838321111941132) (lf 35737416622121) (lf 35737416622121)) (node (lf 12913288357932669026390) (lf 9445723845626832846880) (lf 12913288357932669026390) (lf 12913288357932669026390)) (lf 3326235)) (node (node (lf 10404369013426501156891) (lf 16577331248) (lf 10404369013426501156891) (lf 10404369013426501156891)) (node (lf 16711688377) (lf 8707908114877520871436) (lf 16711688377) (lf 16711688377)) (node (lf 108203214755541699262988326) (lf 8781695123058330501190) (lf 108203214755541699262988326) (lf 108203214755541699262988326)) (lf 3244381)) (node (node (lf 10625612834976808796184) (lf 1112503468981616688) (lf 10625612834976808796184) (lf 10625612834976808796184)) (node (lf 70922862469153) (lf 8781713106670514438158) (lf 70922862469153) (lf 70922862469153)) (lf 2056371) (lf 117658348077086)) (node (node (lf 101716168319113) (lf 87970057289736) (lf 101716168319113) (lf 101716168319113)) (node (lf 14295916691) (lf 127558113624156) (lf 14295916691) (lf 14295916691)) (lf 139104127525053) (lf 9150539907251877609496))) (node (node (node (lf 147336437276676) (lf 990866692798906376) (lf 147336437276676) (lf 147336437276676)) (node (lf 483379) (lf 140746884644876) (lf 483379) (lf 483379)) (node (lf 70925010329633) (lf 990900780679266374) (lf 70925010329633) (lf 70925010329633)) (lf 3178801)) (node (node (lf 33537319477261) (lf 15838576691) (lf 33537319477261) (lf 33537319477261)) (node (lf 35738221977645) (lf 129751902421006) (lf 35738221977645) (lf 35738221977645)) (node (lf 15638257833) (lf 8781713149551467921500) (lf 15638257833) (lf 15638257833)) (lf 3178861)) (node (node (lf 8265006124671624773784) (lf 1044943973187911750) (lf 8265006124671624773784) (lf 8265006124671624773784)) (node (lf 9445602264933595545776) (lf 114359947362336) (lf 9445602264933595545776) (lf 9445602264933595545776)) (lf 16443547861) (lf 117659421818926)) (node (node (lf 1342130966965370914) (lf 8191047997842755108872) (lf 1342130966965370914) (lf 1342130966965370914)) (node (lf 9076798001593970114710) (lf 891802896508174362) (lf 9076798001593970114710) (lf 9076798001593970114710)) (lf 70927023841377) (lf 7822257249148155150376)))) (node (node (node (node (lf 286727) (lf 138550143057966) (lf 286727) (lf 286727)) (node (lf 130303739076749) (lf 8707655911099364409352) (lf 130303739076749) (lf 130303739076749)) (node (lf 6376087579) (lf 846766900637040672) (lf 6376087579) (lf 6376087579)) (lf 3227907)) (node (node (lf 14161240211) (lf 990868891822161932) (lf 14161240211) (lf 14161240211)) (node (lf 93696104730989123072213014) (lf 7674638245168773726220) (lf 93696104730989123072213014) (lf 93696104730989123072213014)) (node (lf 1153045214564843680) (lf 8781541988576371720240) (lf 1153045214564843680) (lf 1153045214564843680)) (lf 3227973)) (node (node (lf 18144022454287) (lf 98417297850400) (lf 18144022454287) (lf 18144022454287)) (node (lf 139100905971885) (lf 891802895702867982) (lf 139100905971885) (lf 139100905971885)) (lf 138554371768492) (lf 3449251)) (node (node (lf 8412490009117514285188) (lf 5239505895649074839560) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 13960265864) (lf 120958090969136) (lf 13960265864) (lf 13960265864)) (lf 1153058410315186360) (lf 1736788))) (node (node (node (lf 11074117765) (lf 9150593984532266614870) (lf 11074117765) (lf 11074117765)) (node (lf 97318524477583) (lf 8707863076682223829000) (lf 97318524477583) (lf 97318524477583)) (node (lf 138553499295956) (lf 8781496943784004911136) (lf 138553499295956) (lf 138553499295956)) (lf 3293453)) (node (node (lf 3825410057) (lf 1062947927880466446) (lf 3825410057) (lf 3825410057)) (node (lf 1515577) (lf 8560226075896518934540) (lf 1515577) (lf 1515577)) (node (lf 130307766132901) (lf 8560280145480326545468) (lf 130307766132901) (lf 130307766132901)) (lf 3178833)) (node (node (lf 8191075032088930599054) (lf 108862657577011) (lf 8191075032088930599054) (lf 8191075032088930599054)) (node (lf 12953575583) (lf 8781541969884674048014) (lf 12953575583) (lf 12953575583)) (lf 111830139851395718072385586) (lf 125354526933016)) (node (node (lf 57727649128457) (lf 5682236760618164142088) (lf 57727649128457) (lf 57727649128457)) (node (lf 1712209) (lf 122059079008326) (lf 1712209) (lf 1712209)) (lf 114852675792889672658288700) (lf 2080894))) (node (node (node (lf 1188963496369373188) (lf 135802974158899) (lf 1188963496369373188) (lf 1188963496369373188)) (node (lf 1369129474381414440) (lf 84671790792716) (lf 1369129474381414440) (lf 1369129474381414440)) (node (lf 140202833862815) (lf 9445777888822361391136) (lf 140202833862815) (lf 140202833862815)) (lf 3211553)) (node (node (lf 837756402579759250) (lf 13289021510) (lf 837756402579759250) (lf 837756402579759250)) (node (lf 1531963) (lf 9445795892225754628108) (lf 1531963) (lf 1531963)) (node (lf 131407277777063) (lf 8781641085360360095824) (lf 131407277777063) (lf 131407277777063)) (lf 3162463)) (node (node (lf 10625756967207516209176) (lf 1071955129416925232) (lf 10625756967207516209176) (lf 10625756967207516209176)) (node (lf 106115691323553) (lf 96767358402586) (lf 106115691323553) (lf 106115691323553)) (lf 9224480056518695862450) (lf 138549069316126)) (node (node (lf 128105521225897) (lf 108860778528776) (lf 128105521225897) (lf 128105521225897)) (node (lf 696403) (lf 127558247841886) (lf 696403) (lf 696403)) (lf 9335178535360133824700) (lf 9371657643955939688476))) (node (node (node (lf 94568470126724) (lf 9396215820) (lf 94568470126724) (lf 94568470126724)) (node (lf 1532083) (lf 738678309214486540) (lf 1532083) (lf 1532083)) (node (lf 70925010313297) (lf 990906278237405264) (lf 70925010313297) (lf 70925010313297)) (lf 3326257)) (node (node (lf 10478164998020239958042) (lf 15972810803) (lf 10478164998020239958042) (lf 10478164998020239958042)) (node (lf 33538661785629) (lf 6493947546356924235790) (lf 33538661785629) (lf 33538661785629)) (node (lf 16712016041) (lf 9445795937305731367006) (lf 16712016041) (lf 16712016041)) (lf 3309933)) (node (node (lf 1335331) (lf 999913478498795600) (lf 1335331) (lf 1335331)) (node (lf 9445602263833815416992) (lf 129753110380576) (lf 9445602263833815416992) (lf 9445602263833815416992)) (lf 1040503) (lf 105565196386356)) (node (node (lf 7315267629) (lf 6936696422425988169736) (lf 7315267629) (lf 7315267629)) (node (lf 8120967255) (lf 1062939682348564506) (lf 8120967255) (lf 8120967255)) (lf 70927023611969) (lf 136350717116456)))) (node (node (node (node (lf 1204357) (lf 9150539925943575281722) (lf 1204357) (lf 1204357)) (node (lf 1062952877965025420) (lf 8560136001704948105224) (lf 1062952877965025420) (lf 1062952877965025420)) (node (lf 68725718605909) (lf 999889287967916064) (lf 68725718605909) (lf 68725718605909)) (lf 3547567)) (node (node (lf 10671562903) (lf 1153019920293822476) (lf 10671562903) (lf 10671562903)) (node (lf 1515671) (lf 8707655913298387664908) (lf 1515671) (lf 1515671)) (node (lf 15504007331) (lf 8707800048277673082928) (lf 15504007331) (lf 15504007331)) (lf 3162439)) (node (node (lf 34636696870927) (lf 936836688792412192) (lf 34636696870927) (lf 34636696870927)) (node (lf 9298023808194401697948) (lf 1071946880798015502) (lf 9298023808194401697948) (lf 9298023808194401697948)) (lf 1957999) (lf 3391869)) (node (node (lf 3154452519) (lf 738667313829609480) (lf 3154452519) (lf 3154452519)) (node (lf 876635) (lf 130853695766576) (lf 876635) (lf 876635)) (lf 8523833403) (lf 1753174))) (node (node (node (lf 4764803079) (lf 126459138850916) (lf 4764803079) (lf 4764803079)) (node (lf 855780697969049742) (lf 78074720927756) (lf 855780697969049742) (lf 855780697969049742)) (node (lf 138553297895580) (lf 9445624766435030515744) (lf 138553297895580) (lf 138553297895580)) (lf 3244303)) (node (node (lf 101165808427158) (lf 10737836064) (lf 101165808427158) (lf 101165808427158)) (node (lf 8120639529) (lf 8191345237617185357836) (lf 8120639529) (lf 8120639529)) (node (lf 1062977070778040484) (lf 8781587036667273412678) (lf 1062977070778040484) (lf 1062977070778040484)) (lf 3293521)) (node (node (lf 8191210140077751713934) (lf 135803646017616) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 17114325179) (lf 8781587005880947834894) (lf 17114325179) (lf 17114325179)) (lf 2007251) (lf 123155772080156)) (node (node (lf 97318121824421) (lf 6936615357632695353352) (lf 97318121824421) (lf 97318121824421)) (node (lf 22549364817) (lf 140750776959046) (lf 22549364817) (lf 22549364817)) (lf 139105067180221) (lf 7822194189957278826520))) (node (node (node (lf 1188972293469052932) (lf 630578718045208584) (lf 1188972293469052932) (lf 1188972293469052932)) (node (lf 864788446912544936) (lf 103363488743436) (lf 864788446912544936) (lf 864788446912544936)) (node (lf 53332690051153) (lf 990888686051360816) (lf 53332690051153) (lf 53332690051153)) (lf 3408169)) (node (node (lf 102265185853586) (lf 16577593424) (lf 102265185853586) (lf 102265185853586)) (node (lf 1126004373065261234) (lf 11007016974) (lf 1126004373065261234) (lf 1126004373065261234)) (node (lf 9076870067985174806694) (lf 9445732879214366670928) (lf 9076870067985174806694) (lf 9076870067985174806694)) (lf 3318163)) (node (node (lf 123705863954585) (lf 1071960072789655603) (lf 123705863954585) (lf 123705863954585)) (node (lf 106115557105825) (lf 122056126218266) (lf 106115557105825) (lf 106115557105825)) (lf 8389566549) (lf 136350717116456)) (node (node (lf 8560118005452542083208) (lf 127552476479496) (lf 8560118005452542083208) (lf 8560118005452542083208)) (node (lf 14765695186) (lf 130857453863016) (lf 14765695186) (lf 14765695186)) (lf 115457138711704186634616894) (lf 7822176178857304195102))) (node (node (node (lf 94568470126724) (lf 90169349136396) (lf 94568470126724) (lf 94568470126724)) (node (lf 11363716799950966136882) (lf 8191075021639542636556) (lf 11363716799950966136882) (lf 11363716799950966136882)) (node (lf 70925010214945) (lf 1071971071530221648) (lf 70925010214945) (lf 70925010214945)) (lf 3424567)) (node (node (lf 103914386186381) (lf 720660606197432346) (lf 103914386186381) (lf 103914386186381)) (node (lf 95509714816837451367415836) (lf 738678309348704270) (lf 95509714816837451367415836) (lf 95509714816837451367415836)) (lf 7449960547) (lf 3244399)) (node (node (lf 15235063971) (lf 1112518864292118608) (lf 15235063971) (lf 15235063971)) (node (lf 21744091140) (lf 12617809980) (lf 21744091140) (lf 21744091140)) (lf 2089207) (lf 123157785346106)) (node (node (lf 33538393350157) (lf 792723703497883656) (lf 33538393350157) (lf 33538393350157)) (node (lf 6510256153) (lf 8191147086930162090010) (lf 6510256153) (lf 6510256153)) (lf 14167680482238421467232) (lf 8265096202707324796972)))) (node (node (node (node (lf 1335443) (lf 136352327729216) (lf 1335443) (lf 1335443)) (node (lf 7449485359) (lf 8117504215927661133832) (lf 7449485359) (lf 7449485359)) (node (lf 68725987057693) (lf 1153011675298791456) (lf 68725987057693) (lf 68725987057693)) (lf 3227913)) (node (node (lf 10671546503) (lf 806229005224329230) (lf 10671546503) (lf 10671546503)) (node (lf 1466519) (lf 7674737324360576057356) (lf 1466519) (lf 1466519)) (node (lf 7315693667) (lf 8781641067768174051376) (lf 7315693667) (lf 7315693667)) (lf 3293511)) (node (node (lf 88521357615247) (lf 999887086193197088) (lf 88521357615247) (lf 88521357615247)) (node (lf 4362592315) (lf 8117360104038119899150) (lf 4362592315) (lf 4362592315)) (lf 1648378493627318318) (lf 3359103)) (node (node (lf 15503532199) (lf 7674476113383164837896) (lf 15503532199) (lf 15503532199)) (node (lf 1958097) (lf 120958896275516) (lf 1958097) (lf 1958097)) (lf 17114816699) (lf 136354475212896))) (node (node (node (lf 4764917767) (lf 138555109113976) (lf 4764917767) (lf 4764917767)) (node (lf 8781505959783715618958) (lf 7305550241306580729868) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 69825498701855) (lf 8781587015776552484896) (lf 69825498701855) (lf 69825498701855)) (lf 3162395)) (node (node (lf 32437673631771) (lf 1466532) (lf 32437673631771) (lf 32437673631771)) (node (lf 12416622745) (lf 8560289126291302236172) (lf 12416622745) (lf 12416622745)) (node (lf 1892455) (lf 8781641079862801956934) (lf 1892455) (lf 1892455)) (lf 3227993)) (node (node (lf 53328528793629) (lf 130852890460211) (lf 53328528793629) (lf 53328528793629)) (node (lf 1581121) (lf 8707854072781503954958) (lf 1581121) (lf 1581121)) (lf 2023635) (lf 95668115193886)) (node (node (lf 128104447402121) (lf 8707502788712033533960) (lf 128104447402121) (lf 128104447402121)) (node (lf 6107603027) (lf 129756331606096) (lf 6107603027) (lf 6107603027)) (lf 141304224653501) (lf 7896161310237346398232))) (node (node (node (lf 11342520453) (lf 9127780360) (lf 11342520453) (lf 11342520453)) (node (lf 105564995961000) (lf 122055186694156) (lf 105564995961000) (lf 105564995961000)) (node (lf 8657838175) (lf 891816091318796348) (lf 8657838175) (lf 8657838175)) (lf 3244331)) (node (node (lf 51129505521691) (lf 14899634270) (lf 51129505521691) (lf 51129505521691)) (node (lf 68723839311931) (lf 114358739402766) (lf 68723839311931) (lf 68723839311931)) (node (lf 66527500754985) (lf 8781650099156684619868) (lf 66527500754985) (lf 66527500754985)) (lf 3359079)) (node (node (lf 123708011454621) (lf 990900781685899334) (lf 123708011454621) (lf 123708011454621)) (node (lf 141300197695665) (lf 11007164448) (lf 141300197695665) (lf 141300197695665)) (lf 16712114389) (lf 136350985551916)) (node (node (lf 1342104577880981538) (lf 6493947543058389352456) (lf 1342104577880981538) (lf 1342104577880981538)) (node (lf 6376054855) (lf 140753461313646) (lf 6376054855) (lf 6376054855)) (lf 9445881518900173848766) (lf 9150539910550412492830))) (node (node (node (lf 148437156880390) (lf 792710508217499660) (lf 148437156880390) (lf 148437156880390)) (node (lf 9002857885867424759972) (lf 846766899294863372) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 141302345490641) (lf 1071978768111616094) (lf 141302345490641) (lf 141302345490641)) (lf 3522875)) (node (node (lf 121506840682637) (lf 846761396367941658) (lf 121506840682637) (lf 121506840682637)) (node (lf 139101174472891) (lf 8117288046444081840142) (lf 139101174472891) (lf 139101174472891)) (lf 1941613) (lf 3482023)) (node (node (lf 125906229436579) (lf 1153035862406725683) (lf 125906229436579) (lf 125906229436579)) (node (lf 179226167271430) (lf 14899511390) (lf 179226167271430) (lf 179226167271430)) (lf 8658034793) (lf 116561118134336)) (node (node (lf 103915728511141) (lf 990882087102545928) (lf 103915728511141) (lf 103915728511141)) (node (lf 1549291054145634328) (lf 8781541976481743814682) (lf 1549291054145634328) (lf 1549291054145634328)) (lf 141304359002337) (lf 7822284274044454305838))))) (node (node (node (node (node (lf 155653) (lf 9371810776238875213870) (lf 155653) (lf 155653)) (node (lf 130304007577741) (lf 7674638242969750470664) (lf 130304007577741) (lf 130304007577741)) (node (lf 6241869851) (lf 8707863086577828479002) (lf 6241869851) (lf 6241869851)) (lf 1157564758855778496)) (node (node (lf 95668115988614) (lf 936847138179645452) (lf 95668115988614) (lf 95668115988614)) (node (lf 516147) (lf 1071946880663797772) (lf 516147) (lf 516147)) (node (lf 1153045214564942032) (lf 8191246178216592326704) (lf 1153045214564942032) (lf 1153045214564942032)) (lf 3547567)) (node (node (lf 990895282651873420) (lf 1071941381091909658) (lf 990895282651873420) (lf 990895282651873420)) (node (lf 106115557138589) (lf 9445453619753585475598) (lf 106115557138589) (lf 106115557138589)) (lf 13429788191944845590572) (lf 3252619)) (node (node (lf 125906229436549) (lf 1153057309192093790) (lf 125906229436549) (lf 125906229436549)) (node (lf 15637995657) (lf 103365904662576) (lf 15637995657) (lf 15637995657)) (lf 9445854497302812360888) (lf 139650862661696))) (node (node (node (lf 106501) (lf 9150593983432754987092) (lf 106501) (lf 106501)) (node (lf 61026049777679) (lf 8191345235418162102280) (lf 61026049777679) (lf 61026049777679)) (node (lf 12839492372788973043740) (lf 8560081971703559094304) (lf 12839492372788973043740) (lf 12839492372788973043740)) (lf 3195149)) (node (node (lf 1677910025) (lf 891811142040076302) (lf 1677910025) (lf 1677910025)) (node (lf 2023591) (lf 9445624755439914237964) (lf 2023591) (lf 2023591)) (node (lf 130307766132963) (lf 8117459208518689669180) (lf 130307766132963) (lf 130307766132963)) (lf 3260747)) (node (node (lf 87421577519247) (lf 96768030072880) (lf 87421577519247) (lf 87421577519247)) (node (lf 8523341855) (lf 8117459183229922230286) (lf 8523341855) (lf 8523341855)) (lf 958515) (lf 3309953)) (node (node (lf 1384489) (lf 8781280757807751200776) (lf 1384489) (lf 1384489)) (node (lf 1958111) (lf 140750105870396) (lf 1958111) (lf 1958111)) (lf 70926889361469) (lf 136354877866086))) (node (node (node (lf 13355786375) (lf 135800021213210) (lf 13355786375) (lf 13355786375)) (node (lf 1369121227842879528) (lf 8707502790911056789516) (lf 1369121227842879528) (lf 1369121227842879528)) (node (lf 12913153249393756520478) (lf 8781650066171335786528) (lf 12913153249393756520478) (lf 12913153249393756520478)) (lf 3490077)) (node (node (lf 10404369013426366930962) (lf 12616958003) (lf 10404369013426366930962) (lf 10404369013426366930962)) (node (lf 16711622825) (lf 8781695091172493295628) (lf 16711622825) (lf 16711622825)) (node (lf 131407277777123) (lf 8781713137456840015942) (lf 131407277777123) (lf 131407277777123)) (lf 3277149)) (node (node (lf 10625756950164884652056) (lf 990888681219186736) (lf 10625756950164884652056) (lf 10625756950164884652056)) (node (lf 96718788228421268288241696) (lf 9445795893325266255886) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (lf 1859795) (lf 123155906297886)) (node (node (lf 128105521160357) (lf 11006967816) (lf 128105521160357) (lf 128105521160357)) (node (lf 14430134419) (lf 129757136912476) (lf 14430134419) (lf 14430134419)) (lf 9445872513900345131196) (lf 8265105198911463276568))) (node (node (node (lf 147337511018500) (lf 806222408020246540) (lf 147337511018500) (lf 147337511018500)) (node (lf 417827) (lf 7305604284502109274124) (lf 417827) (lf 417827)) (node (lf 6510321745) (lf 1044943976207810630) (lf 6510321745) (lf 6510321745)) (lf 3211569)) (node (node (lf 51129505521677) (lf 15839158380) (lf 51129505521677) (lf 51129505521677)) (node (lf 35738221912093) (lf 130851414065166) (lf 35738221912093) (lf 35738221912093)) (node (lf 16712016101) (lf 8707908159957497610334) (lf 16712016101) (lf 16712016101)) (lf 3195245)) (node (node (lf 1008911880453079196) (lf 1062958375723958342) (lf 1008911880453079196) (lf 1008911880453079196)) (node (lf 9445602264933595545760) (lf 120957017227296) (lf 9445602264933595545760) (lf 9445602264933595545760)) (lf 16443547829) (lf 123156980039726)) (node (node (lf 1417261) (lf 8559982879317617229832) (lf 1417261) (lf 1417261)) (node (lf 6510272597) (lf 936838892781961242) (lf 6510272597) (lf 6510272597)) (lf 70927023841345) (lf 9298122875837170237480)))) (node (node (node (node (lf 286739) (lf 139649654702126) (lf 286739) (lf 286739)) (node (lf 130304812884109) (lf 8781442887394336833544) (lf 130304812884109) (lf 130304812884109)) (node (lf 8255135771) (lf 891802896910827552) (lf 8255135771) (lf 8255135771)) (lf 3252619)) (node (node (lf 945853788618670227) (lf 1044912086343639052) (lf 945853788618670227) (lf 945853788618670227)) (node (lf 1515699) (lf 8117360102938608271372) (lf 1515699) (lf 1515699)) (node (lf 6913040483) (lf 8117504237917893689392) (lf 6913040483) (lf 6913040483)) (lf 3260741)) (node (node (lf 52229017165851) (lf 792721503333777440) (lf 52229017165851) (lf 52229017165851)) (node (lf 139100905971869) (lf 936838891976654862) (lf 139100905971869) (lf 139100905971869)) (lf 15906668716) (lf 3187075)) (node (node (lf 8412526037914533249156) (lf 76974940848136) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 127557309087880) (lf 122057602613296) (lf 127557309087880) (lf 127557309087880)) (lf 8523849851) (lf 138552693194836))) (node (node (node (lf 90169349832837) (lf 136354475212896) (lf 90169349832837) (lf 90169349832837)) (node (lf 131403519221927) (lf 8781650052977196253192) (lf 131403519221927) (lf 131403519221927)) (node (lf 123160135106716) (lf 7674737335355692335136) (lf 123160135106716) (lf 123160135106716)) (lf 3326221)) (node (node (lf 88520954929289) (lf 1071955127135223822) (lf 88520954929289) (lf 88520954929289)) (node (lf 8120639541) (lf 8707800028486463782924) (lf 8120639541) (lf 8120639541)) (node (lf 134705812644005) (lf 8781641074365243818044) (lf 134705812644005) (lf 134705812644005)) (lf 3211601)) (node (node (lf 8191210140627843104918) (lf 108863664980038) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 17114341567) (lf 9445624756539425865742) (lf 17114341567) (lf 17114341567)) (lf 2023669) (lf 1245208)) (node (node (lf 10920940896786848227366) (lf 5903597689503081414664) (lf 10920940896786848227366) (lf 10920940896786848227366)) (node (lf 22549364817) (lf 127556637229126) (lf 22549364817) (lf 22549364817)) (lf 141304224768237) (lf 138555109113976))) (node (node (node (lf 1188972292462395396) (lf 135804450734131) (lf 1188972292462395396) (lf 1188972292462395396)) (node (lf 106114751783085) (lf 87970325725196) (lf 106114751783085) (lf 106114751783085)) (node (lf 1144037465621446814) (lf 8781713116566119088160) (lf 1144037465621446814) (lf 1144037465621446814)) (lf 3277089)) (node (node (lf 86871888846994) (lf 13959299123) (lf 86871888846994) (lf 86871888846994)) (node (lf 4094124059) (lf 9445804899425009385484) (lf 4094124059) (lf 4094124059)) (node (lf 9076870068535266394310) (lf 9445723872015111913552) (lf 9076870068535266394310) (lf 9076870068535266394310)) (lf 3211615)) (node (node (lf 88521357631641) (lf 891816092325429308) (lf 88521357631641) (lf 88521357631641)) (node (lf 141300197744817) (lf 103364428267546) (lf 141300197744817) (lf 141300197744817)) (lf 2007157) (lf 139648580960286)) (node (node (lf 128104984289417) (lf 114358336749576) (lf 128104984289417) (lf 128104984289417)) (node (lf 6241820755) (lf 129757271130206) (lf 6241820755) (lf 6241820755)) (lf 9445872510601273245884) (lf 9371810766343270563868))) (node (node (node (lf 10470137988) (lf 16577036300) (lf 10470137988) (lf 10470137988)) (node (lf 1466531) (lf 6493974566855176880140) (lf 1466531) (lf 1466531)) (node (lf 53332555735073) (lf 999913477492162640) (lf 53332555735073) (lf 53332555735073)) (lf 3506485)) (node (node (lf 88521223397517) (lf 15973376110) (lf 88521223397517) (lf 88521223397517)) (node (lf 95507501207548606221221916) (lf 6936669404126758780942) (lf 95507501207548606221221916) (lf 95507501207548606221221916)) (node (lf 1117020816129425576) (lf 9445804944504986124382) (lf 1117020816129425576) (lf 1117020816129425576)) (lf 3342701)) (node (node (lf 319523) (lf 1044949469739221043) (lf 319523) (lf 319523)) (node (lf 6778691589) (lf 130852622024736) (lf 6778691589) (lf 6778691589)) (lf 974951) (lf 1474612)) (node (node (lf 4094009357) (lf 7674566185375712411656) (lf 4094009357) (lf 4094009357)) (node (lf 6510272537) (lf 1071946881603321882) (lf 6510272537) (lf 6510272537)) (lf 70926889590881) (lf 7822203208151649861676)))) (node (node (node (node (lf 1335429) (lf 8265096213702441074752) (lf 1335429) (lf 1335429)) (node (lf 1062952877763625100) (lf 8781496930589865377800) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 51133398294557) (lf 1044925284241702944) (lf 51133398294557) (lf 51133398294557)) (lf 3383707)) (node (node (lf 14429659287) (lf 9529876494) (lf 14429659287) (lf 14429659287)) (node (lf 2023609) (lf 8781442889593360089100) (lf 2023609) (lf 2023609)) (node (lf 126459139874978) (lf 8781587024572645507120) (lf 126459139874978) (lf 126459139874978)) (lf 3211591)) (node (node (lf 52228882915343) (lf 936847139521822752) (lf 52228882915343) (lf 52228882915343)) (node (lf 9298023808194401632412) (lf 1153011674090831886) (lf 9298023808194401632412) (lf 9298023808194401632412)) (lf 69826438324327) (lf 3416479)) (node (node (lf 6912548903) (lf 6493884492663606050824) (lf 6912548903) (lf 6912548903)) (node (lf 22146793562) (lf 140749300564016) (lf 22146793562) (lf 22146793562)) (lf 8255135803) (lf 136353804124246))) (node (node (node (lf 1543626759) (lf 136354743648356) (lf 1543626759) (lf 1543626759)) (node (lf 1071961176731410598) (lf 738668413609689100) (lf 1071961176731410598) (lf 1071961176731410598)) (node (lf 1826911) (lf 8191291205416773091360) (lf 1826911) (lf 1826911)) (lf 3260687)) (node (node (lf 101165338640520) (lf 12013797408) (lf 101165338640520) (lf 101165338640520)) (node (lf 8120639513) (lf 8560280119092047478796) (lf 8120639513) (lf 8120639513)) (node (lf 1099005867797004452) (lf 9445669823322025230406) (lf 1099005867797004452) (lf 1099005867797004452)) (lf 3342673)) (node (node (lf 1318945) (lf 120958292885596) (lf 1318945) (lf 1318945)) (node (lf 12819226783) (lf 9445669792535699652622) (lf 12819226783) (lf 12819226783)) (lf 2007219) (lf 1277980)) (node (node (lf 92919941079177) (lf 7674485120582419595272) (lf 92919941079177) (lf 92919941079177)) (node (lf 22549364817) (lf 120960238452816) (lf 22549364817) (lf 22549364817)) (lf 141304224719085) (lf 7084333434206809341976))) (node (node (node (lf 10268778631) (lf 630578722608611336) (lf 10268778631) (lf 10268778631)) (node (lf 864788446912544936) (lf 108861046964236) (lf 864788446912544936) (lf 864788446912544936)) (node (lf 70925010329693) (lf 999895885306118192) (lf 70925010329693) (lf 70925010329693)) (lf 3457321)) (node (node (lf 1286173) (lf 14764703795) (lf 1286173) (lf 1286173)) (node (lf 1126003273486450842) (lf 96766553096206) (lf 1126003273486450842) (lf 1126003273486450842)) (node (lf 1908841) (lf 9445804936808404729936) (lf 1908841) (lf 1908841)) (lf 3514795)) (node (node (lf 123708011454623) (lf 936857579513495603) (lf 123708011454623) (lf 123708011454623)) (node (lf 141300197728433) (lf 129752707727386) (lf 141300197728433) (lf 141300197728433)) (lf 7852564565) (lf 116559775957036)) (node (node (lf 8560118009301034123400) (lf 129751499767816) (lf 8560118009301034123400) (lf 8560118009301034123400)) (node (lf 16376307922) (lf 140753058660456) (lf 16376307922) (lf 16376307922)) (lf 9445881521099734106334) (lf 8264898036627138740254))) (node (node (node (lf 1171471) (lf 90169349693452) (lf 1171471) (lf 1171471)) (node (lf 103916265447589) (lf 8560009903114404757516) (lf 103916265447589) (lf 103916265447589)) (node (lf 123710025212113) (lf 999920074561929308) (lf 123710025212113) (lf 123710025212113)) (lf 3473719)) (node (node (lf 121506572230797) (lf 90170288660506) (lf 121506572230797) (lf 121506572230797)) (node (lf 106115557187765) (lf 6493974567954688507918) (lf 106115557187765) (lf 106115557187765)) (lf 8255299691) (lf 3285391)) (node (node (lf 1017911383462019235) (lf 1071971067906097203) (lf 1017911383462019235) (lf 1017911383462019235)) (node (lf 178127595274244) (lf 13288898630) (lf 178127595274244) (lf 178127595274244)) (lf 2023655) (lf 1523770)) (node (node (lf 59927477755949) (lf 846766899026427912) (lf 59927477755949) (lf 59927477755949)) (node (lf 8120868889) (lf 8560081968405024210970) (lf 8120868889) (lf 8120868889)) (lf 14167680482238421270592) (lf 123156845821996)))) (node (node (node (node (lf 89070240841860) (lf 139650862661696) (lf 89070240841860) (lf 89070240841860)) (node (lf 61026184060943) (lf 8191291192222633558024) (lf 61026184060943) (lf 61026184060943)) (node (lf 68725718556701) (lf 7305703374689027883040) (lf 68725718556701) (lf 68725718556701)) (lf 3260681)) (node (node (lf 14429708439) (lf 806232303759261710) (lf 14429708439) (lf 14429708439)) (node (lf 1564839) (lf 8117459182130410602508) (lf 1564839) (lf 1564839)) (node (lf 7315726437) (lf 8560289146082511536176) (lf 7315726437) (lf 7315726437)) (lf 3342663)) (node (node (lf 105014166282395) (lf 1044923081459916832) (lf 105014166282395) (lf 105014166282395)) (node (lf 8523358271) (lf 8560081961807954444302) (lf 8523358271) (lf 8523358271)) (lf 1648386740300103726) (lf 3383707)) (node (node (lf 11745419427) (lf 8117197971152999383048) (lf 11745419427) (lf 11745419427)) (node (lf 1712271) (lf 122058407919676) (lf 1712271) (lf 1712271)) (lf 2072701) (lf 138553498501216))) (node (node (node (lf 4765048839) (lf 139654620758136) (lf 4765048839) (lf 4765048839)) (node (lf 1071961176664227982) (lf 7674485122781442850828) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 69825364451415) (lf 8191345248612301635616) (lf 69825364451415) (lf 69825364451415)) (lf 3195163)) (node (node (lf 50031738740763) (lf 11811577904) (lf 50031738740763) (lf 50031738740763)) (node (lf 16711622837) (lf 8707863078881247084556) (lf 16711622837) (lf 16711622837)) (node (lf 61029942616135) (lf 8560289158177139441734) (lf 61029942616135) (lf 61029942616135)) (lf 3277145)) (node (node (lf 35736342749209) (lf 140748495257651) (lf 35736342749209) (lf 35736342749209)) (node (lf 35738221944865) (lf 8560289127390813863950) (lf 35738221944865) (lf 35738221944865)) (lf 2023603) (lf 98966650126366)) (node (node (lf 101716705222821) (lf 8781289765007005958152) (lf 101716705222821) (lf 101716705222821)) (node (lf 6107619411) (lf 130855843250256) (lf 6107619411) (lf 6107619411)) (lf 141304224522429) (lf 8265096191712208519192))) (node (node (node (lf 11342651529) (lf 720650710592782344) (lf 11342651529) (lf 11342651529)) (node (lf 105564995944616) (lf 127552744914956) (lf 105564995944616) (lf 105564995944616)) (node (lf 6510338081) (lf 990895283121127484) (lf 6510338081) (lf 6510338081)) (lf 3309867)) (node (node (lf 33537051025421) (lf 15570722920) (lf 33537051025421) (lf 33537051025421)) (node (lf 33539064504349) (lf 120955809267726) (lf 33539064504349) (lf 33539064504349)) (node (lf 66527500738601) (lf 9445732885811436437596) (lf 66527500738601) (lf 66527500738601)) (lf 3408231)) (node (node (lf 123708011454617) (lf 990900777659367494) (lf 123708011454617) (lf 123708011454617)) (node (lf 141300197695649) (lf 96767761055776) (lf 141300197695649) (lf 141300197695649)) (lf 16712114357) (lf 98967723868206)) (node (node (lf 1342130966160048162) (lf 6936669400828223897608) (lf 1342130966160048162) (lf 1342130966160048162)) (node (lf 1108007568553951430) (lf 7674566195271317061658) (lf 1108007568553951430) (lf 1108007568553951430)) (lf 9408965512754617893054) (lf 8412724190796216795166))) (node (node (node (lf 148437157003279) (lf 846775145632071692) (lf 148437157003279) (lf 148437157003279)) (node (lf 1098981675520925874) (lf 891802895568650252) (lf 1098981675520925874) (lf 1098981675520925874)) (node (lf 141302345474257) (lf 1153043561404432478) (lf 141302345474257) (lf 141302345474257)) (lf 3195197)) (node (node (lf 121508719763613) (lf 891811142845382682) (lf 121508719763613) (lf 121508719763613)) (node (lf 139100906021045) (lf 8191075022739054264334) (lf 139100906021045) (lf 139100906021045)) (lf 68726792478821) (lf 3359091)) (node (node (lf 125905692598437) (lf 1071977664975962163) (lf 125905692598437) (lf 125905692598437)) (node (lf 179227241013254) (lf 15570600040) (lf 179227241013254) (lf 179227241013254)) (lf 113643749955258445950943288) (lf 123158187999296)) (node (node (lf 97318390243469) (lf 999889286357303304) (lf 97318390243469) (lf 97318390243469)) (node (lf 1549304248956272664) (lf 8117504225823265783834) (lf 1549304248956272664) (lf 1549304248956272664)) (lf 141304224751809) (lf 7896071250339426730030))))) (node (node (node (node (node (lf 286725) (lf 8265096203806836424750) (lf 286725) (lf 286725)) (node (lf 103915460010125) (lf 8117360100739585015816) (lf 103915460010125) (lf 103915460010125)) (node (lf 6376087635) (lf 8781650062872800903194) (lf 6376087635) (lf 6376087635)) (lf 1157563659344150720)) (node (node (lf 10403111059) (lf 990868890009886732) (lf 10403111059) (lf 10403111059)) (node (lf 417831) (lf 1153011673956614156) (lf 417831) (lf 417831)) (node (lf 1013431976714698912) (lf 8560181059691454447664) (lf 1013431976714698912) (lf 1013431976714698912)) (lf 3178821)) (node (node (lf 990895282853224588) (lf 1071955127940530202) (lf 990895282853224588) (lf 990895282853224588)) (node (lf 139101174472885) (lf 792723703900536846) (lf 139101174472885) (lf 139101174472885)) (lf 139104127590573) (lf 3408249)) (node (node (lf 6641602578041397330052) (lf 1153052358504087662) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 15638077577) (lf 108863462883376) (lf 15638077577) (lf 15638077577)) (lf 1153058410315284664) (lf 123159530176596))) (node (node (node (lf 9463472261) (lf 9298167936022699835476) (lf 9463472261) (lf 9463472261)) (node (lf 61027123585039) (lf 8707854069482969071624) (lf 61027123585039) (lf 61027123585039)) (node (lf 12839492374438441811996) (lf 8707655924293503942688) (lf 12839492374438441811996) (lf 12839492374438441811996)) (lf 3244301)) (node (node (lf 31338296188937) (lf 936847138313863182) (lf 31338296188937) (lf 31338296188937)) (node (lf 2023575) (lf 8117504218126684389388) (lf 2023575) (lf 2023575)) (node (lf 128108474425509) (lf 8560181066288524214332) (lf 128108474425509) (lf 128108474425509)) (lf 3293515)) (node (node (lf 122606218076311) (lf 103365099356211) (lf 122606218076311) (lf 122606218076311)) (node (lf 12953575611) (lf 8191246159524894654478) (lf 12953575611) (lf 12953575611)) (lf 974947) (lf 86871619387416)) (node (node (lf 26940786663433) (lf 9445363544462503018504) (lf 26940786663433) (lf 26940786663433)) (node (lf 1826959) (lf 114362497499206) (lf 1826959) (lf 1826959)) (lf 68726792364093) (lf 2031736))) (node (node (node (lf 10134610055) (lf 135800423866400) (lf 10134610055) (lf 10134610055)) (node (lf 1369129474381430828) (lf 8781289767206029213708) (lf 1369129474381430828) (lf 1369129474381430828)) (node (lf 12913288357932669026334) (lf 9445732852826087604256) (lf 12913288357932669026334) (lf 12913288357932669026334)) (lf 3440927)) (node (node (lf 10404369013426501148690) (lf 12617932860) (lf 10404369013426501148690) (lf 10404369013426501148690)) (node (lf 16711622809) (lf 9445777877827245113356) (lf 16711622809) (lf 16711622809)) (node (lf 128108608643271) (lf 9445795924111591833670) (lf 128108608643271) (lf 128108608643271)) (lf 3293533)) (node (node (lf 10625756967207516225564) (lf 990888683031461936) (lf 10625756967207516225564) (lf 10625756967207516225564)) (node (lf 106115691421873) (lf 87971265249306) (lf 106115691421873) (lf 106115691421873)) (lf 1859763) (lf 1294366)) (node (node (lf 128104447385737) (lf 96766150443016) (lf 128104447385737) (lf 128104447385737)) (node (lf 117661972979858) (lf 130856648556636) (lf 117661972979858) (lf 117661972979858)) (lf 9445872513900345000124) (lf 9150548914451132366872))) (node (node (node (lf 147337511141389) (lf 9395658764) (lf 147337511141389) (lf 147337511141389)) (node (lf 417811) (lf 7674539165976971395084) (lf 417811) (lf 417811)) (node (lf 8657838173) (lf 1062958374717325382) (lf 8657838173) (lf 8657838173)) (lf 3244337)) (node (node (lf 51131384602653) (lf 15838666860) (lf 51131384602653) (lf 51131384602653)) (node (lf 68723839311917) (lf 140747018862606) (lf 68723839311917) (lf 68723839311917)) (node (lf 136904835899561) (lf 8781695136252470034526) (lf 136904835899561) (lf 136904835899561)) (lf 3244397)) (node (node (lf 1008911880453079192) (lf 990906273405468723) (lf 1008911880453079192) (lf 1008911880453079192)) (node (lf 9445602264933595480224) (lf 122056528871456) (lf 9445602264933595480224) (lf 9445602264933595480224)) (lf 16443416757) (lf 1425454)) (node (node (lf 4094042157) (lf 8707556831907562078216) (lf 4094042157) (lf 4094042157)) (node (lf 8120885333) (lf 990882088310505498) (lf 8120885333) (lf 8120885333)) (lf 70927023808609) (lf 125355600674856)))) (node (node (node (node (lf 1161947396767268868) (lf 9371810779537410097204) (lf 1161947396767268868) (lf 1161947396767268868)) (node (lf 846773498580074636) (lf 7305757404690416893960) (lf 846773498580074636) (lf 846773498580074636)) (node (lf 1810525) (lf 936838893184614432) (lf 1810525) (lf 1810525)) (lf 3318163)) (node (node (lf 2080579607) (lf 1112516660705427468) (lf 2080579607) (lf 2080579607)) (node (lf 1564857) (lf 8191147079233580695564) (lf 1564857) (lf 1564857)) (node (lf 7181492323) (lf 8191291214212866113584) (lf 7181492323) (lf 7181492323)) (lf 3293509)) (node (node (lf 34636831121423) (lf 891800691847618592) (lf 34636831121423) (lf 34636831121423)) (node (lf 7084401006900703232156) (lf 999889286759956494) (lf 7084401006900703232156) (lf 7084401006900703232156)) (lf 16913375404) (lf 3219847)) (node (node (lf 8412526040113556504708) (lf 5682227753418909384712) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 15570878600) (lf 127555160834096) (lf 15570878600) (lf 15570878600)) (lf 8389615675) (lf 123159664394326))) (node (node (node (lf 1105927) (lf 138553498501216) (lf 1105927) (lf 1105927)) (node (lf 105015240155279) (lf 8707908112678497615880) (lf 105015240155279) (lf 105015240155279)) (node (lf 1135030266232471708) (lf 8117459193125526880288) (lf 1135030266232471708) (lf 1135030266232471708)) (lf 3162383)) (node (node (lf 101715631349897) (lf 10335182874) (lf 101715631349897) (lf 101715631349897)) (node (lf 4362543145) (lf 8781587004781436207116) (lf 4362543145) (lf 4362543145)) (node (lf 134706081079461) (lf 8117504250012521594950) (lf 134706081079461) (lf 134706081079461)) (lf 3244369)) (node (node (lf 8191210140627843104910) (lf 114360215797811) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 12819325103) (lf 8117504219226196017166) (lf 12819325103) (lf 12819325103)) (lf 2056437) (lf 86871887822876)) (node (node (lf 10920940896786378440712) (lf 738668413341253640) (lf 10920940896786378440712) (lf 10920940896786378440712)) (node (lf 22549364817) (lf 129755660517446) (lf 22549364817) (lf 22549364817)) (lf 141304224768221) (lf 139654620758136))) (node (node (node (lf 9740061028098481635332) (lf 135805256138803) (lf 9740061028098481635332) (lf 9740061028098481635332)) (node (lf 106114751783081) (lf 11007000588) (lf 106114751783081) (lf 106114751783081)) (node (lf 1843297) (lf 891809494249029680) (lf 1843297) (lf 1843297)) (lf 3326241)) (node (node (lf 102265185861787) (lf 13960110160) (lf 102265185861787) (lf 102265185861787)) (node (lf 94905178124558541550665754) (lf 84671925010446) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 9076870068535266394278) (lf 8707863116264642429008) (lf 9076870068535266394278) (lf 9076870068535266394278)) (lf 3244383)) (node (node (lf 106113677910173) (lf 990895278289027123) (lf 106113677910173) (lf 106113677910173)) (node (lf 141300197744801) (lf 114359544709146) (lf 141300197744801) (lf 141300197744801)) (lf 8389599349) (lf 117659019165736)) (node (node (lf 128105521160329) (lf 120955406614536) (lf 128105521160329) (lf 128105521160329)) (node (lf 761941) (lf 130856782774366) (lf 761941) (lf 761941)) (lf 2089087) (lf 8265096193911231774748))) (node (node (node (lf 11543879812) (lf 720652909616037900) (lf 11543879812) (lf 11543879812)) (node (lf 1466515) (lf 7674566187574735667212) (lf 1466515) (lf 1466515)) (node (lf 8657838161) (lf 1044949473765949520) (lf 8657838161) (lf 8657838161)) (lf 3359031)) (node (node (lf 103914654638235) (lf 17180917811) (lf 103914654638235) (lf 103914654638235)) (node (lf 95509714830349899919687724) (lf 7674539167076483022862) (lf 95509714830349899919687724) (lf 95509714830349899919687724)) (node (lf 7449976939) (lf 9445795942803289505896) (lf 7449976939) (lf 7449976939)) (lf 3162479)) (node (node (lf 811043) (lf 1112516665268830288) (lf 811043) (lf 811043)) (node (lf 21744091220) (lf 140748226822176) (lf 21744091220) (lf 21744091220)) (lf 974935) (lf 105565599039546)) (node (node (lf 7315365933) (lf 8191075019440519381000) (lf 7315365933) (lf 7315365933)) (node (lf 8120885273) (lf 1153011674896138266) (lf 8120885273) (lf 8120885273)) (lf 70926889590849) (lf 95669054717996)))) (node (node (node (node (lf 1204359) (lf 123158187999296) (lf 1204359) (lf 1204359)) (node (lf 1433647) (lf 8117459179931387346952) (lf 1433647) (lf 1433647)) (node (lf 68725987057749) (lf 1062939682751217696) (lf 68725987057749) (lf 68725987057749)) (lf 3178761)) (node (node (lf 10671546515) (lf 12013649934) (lf 10671546515) (lf 10671546515)) (node (lf 1564851) (lf 7305757406889440149516) (lf 1564851) (lf 1564851)) (node (lf 1876069) (lf 8191345257408394657840) (lf 1876069) (lf 1876069)) (lf 3227975)) (node (node (lf 86441664369572614550798358) (lf 990879885126164512) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (node (lf 9298010295745849426076) (lf 7305703364793423233038) (lf 9298010295745849426076) (lf 9298010295745849426076)) (lf 69826438324271) (lf 3441021)) (node (node (lf 6912598055) (lf 6936606350433440595976) (lf 6912598055) (lf 6912598055)) (node (lf 1712327) (lf 108864268189756) (lf 1712327) (lf 1712327)) (lf 17114833147) (lf 139652339056726))) (node (node (node (lf 2617368583) (lf 136354877866086) (lf 2617368583) (lf 2617368583)) (node (lf 1071953480082833550) (lf 6493893502061884063756) (lf 1071953480082833550) (lf 1071953480082833550)) (node (lf 69825498701911) (lf 8560226086891635212320) (lf 69825498701911) (lf 69825498701911)) (lf 3293455)) (node (node (lf 101165808427144) (lf 10738393120) (lf 101165808427144) (lf 101165808427144)) (node (lf 12953526453) (lf 8707854071681992327180) (lf 12953526453) (lf 12953526453)) (node (lf 1099008066820260004) (lf 8191345269503022563398) (lf 1099008066820260004) (lf 1099008066820260004)) (lf 3162451)) (node (node (lf 18144022470681) (lf 122057804513374) (lf 18144022470681) (lf 18144022470681)) (node (lf 17114325167) (lf 8191345238716696985614) (lf 17114325167) (lf 17114325167)) (lf 2056439) (lf 136349911810076)) (node (node (lf 97318121824393) (lf 8117206978352254140424) (lf 97318121824393) (lf 97318121824393)) (node (lf 22549364817) (lf 122059750096976) (lf 22549364817) (lf 22549364817)) (lf 141304224719069) (lf 105563317338136))) (node (node (node (lf 11342520455) (lf 9127223304) (lf 11342520455) (lf 11342520455)) (node (lf 97318457409704) (lf 114358605185036) (lf 97318457409704) (lf 97318457409704)) (node (lf 53332690051105) (lf 1062946280089419824) (lf 53332690051105) (lf 53332690051105)) (lf 3162411)) (node (node (lf 18143888236557) (lf 14765416540) (lf 18143888236557) (lf 18143888236557)) (node (lf 1126004372998078618) (lf 103363622961166) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 66527500755045) (lf 8560289170271767347292) (lf 66527500755045) (lf 66527500755045)) (lf 3391845)) (node (node (lf 106113677893785) (lf 936857586157355078) (lf 106113677893785) (lf 106113677893785)) (node (lf 141300197728417) (lf 130852219371546) (lf 141300197728417) (lf 141300197728417)) (lf 16980582645) (lf 123156845821996)) (node (node (lf 3959808045) (lf 130851011411976) (lf 3959808045) (lf 3959808045)) (node (lf 134155184283858) (lf 130857722298476) (lf 134155184283858) (lf 134155184283858)) (lf 9445881521099734106302) (lf 8265006123018195828766))) (node (node (node (lf 1215997190170861574) (lf 792710503654096908) (lf 1215997190170861574) (lf 1215997190170861574)) (node (lf 134702859460773) (lf 8781370831999322030092) (lf 134702859460773) (lf 134702859460773)) (node (lf 141302345490653) (lf 1062970469345230940) (lf 141302345490653) (lf 141302345490653)) (lf 3522871)) (node (node (lf 121508719730843) (lf 98417297801242) (lf 121508719730843) (lf 121508719730843)) (node (lf 106115557187757) (lf 6936696425724523053070) (lf 106115557187757) (lf 106115557187757)) (lf 909419) (lf 3309935)) (node (node (lf 125905424130211) (lf 1071971072536854608) (lf 125905424130211) (lf 125905424130211)) (node (lf 1630279) (lf 13959987280) (lf 1630279) (lf 1630279)) (lf 2023639) (lf 136351925076026)) (node (node (lf 59926672416781) (lf 891802895300214792) (lf 59926672416781) (lf 59926672416781)) (node (lf 8120967193) (lf 8707655920994969059354) (lf 8120967193) (lf 8120967193)) (lf 14167680482238152835136) (lf 139649520484396)))) (node (node (node (node (lf 1089541) (lf 8265105231896812109908) (lf 1089541) (lf 1089541)) (node (lf 3154436111) (lf 8707800026287440527368) (lf 3154436111) (lf 3154436111)) (node (lf 12839492374438441861204) (lf 7674638256163890004000) (lf 12839492374438441861204) (lf 12839492374438441861204)) (lf 3293449)) (node (node (lf 7895918115861830975622) (lf 98417297702926) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 1564823) (lf 8191246158425383026700) (lf 1564823) (lf 1564823)) (node (lf 7852597349) (lf 8707863098672456384560) (lf 7852597349) (lf 7852597349)) (lf 3162443)) (node (node (lf 122606352326811) (lf 1071944679626792992) (lf 122606352326811) (lf 122606352326811)) (node (lf 4228341791) (lf 8707655914397899292686) (lf 4228341791) (lf 4228341791)) (lf 1648386740300070958) (lf 3441023)) (node (node (lf 15503515811) (lf 8190984947447971807240) (lf 15503515811) (lf 15503515811)) (node (lf 1827015) (lf 127555966140476) (lf 1827015) (lf 1827015)) (lf 68727732019261) (lf 139653010145376))) (node (node (node (lf 9597689991) (lf 139654889193596) (lf 9597689991) (lf 9597689991)) (node (lf 1450033) (lf 8117206980551277395980) (lf 1450033) (lf 1450033)) (node (lf 69825364451359) (lf 8707854082677108604960) (lf 69825364451359) (lf 69825364451359)) (lf 3277083)) (node (node (lf 10404224882845128286226) (lf 12013928496) (lf 10404224882845128286226) (lf 10404224882845128286226)) (node (lf 12953526441) (lf 8781650055176219508748) (lf 12953526441) (lf 12953526441)) (node (lf 61029808365639) (lf 8707863110767084290118) (lf 61029808365639) (lf 61029808365639)) (lf 3178845)) (node (node (lf 53330676293663) (lf 140749502185600) (lf 53330676293663) (lf 53330676293663)) (node (lf 70922862567473) (lf 8707863079980758712334) (lf 70922862567473) (lf 70922862567473)) (lf 2056419) (lf 102265185058846)) (node (node (lf 97318121808009) (lf 9445372551661757775880) (lf 97318121808009) (lf 97318121808009)) (node (lf 12470404365078758055954) (lf 140751448047696) (lf 12470404365078758055954) (lf 12470404365078758055954)) (lf 139104664527069) (lf 8412670144302153367576))) (node (node (node (lf 756688309476966532) (lf 936823494652878856) (lf 756688309476966532) (lf 756688309476966532)) (node (lf 1466419) (lf 129751768203276) (lf 1466419) (lf 1466419)) (node (lf 70925010329681) (lf 1071960076413943868) (lf 70925010329681) (lf 70925010329681)) (lf 3326251)) (node (node (lf 51129237069837) (lf 15570231400) (lf 51129237069837) (lf 51129237069837)) (node (lf 68723570860085) (lf 122055320911886) (lf 68723570860085) (lf 68723570860085)) (node (lf 15638257893) (lf 8707908158857985982556) (lf 15638257893) (lf 15638257893)) (lf 3424615)) (node (node (lf 864779649745649816) (lf 999907980940656710) (lf 864779649745649816) (lf 864779649745649816)) (node (lf 141300197630113) (lf 103364830920736) (lf 141300197630113) (lf 141300197630113)) (lf 16980549845) (lf 102266258800686)) (node (node (lf 1342130966965370924) (lf 7674539163777948139528) (lf 1342130966965370924) (lf 1342130966965370924)) (node (lf 1108007568553951382) (lf 792723704705843226) (lf 1108007568553951382) (lf 1108007568553951382)) (lf 2105473) (lf 9371954882630858309662))) (node (node (node (lf 1215997190170861574) (lf 891789696731340812) (lf 1215997190170861574) (lf 1215997190170861574)) (node (lf 1098979476296319140) (lf 936838891842437132) (lf 1098979476296319140) (lf 1098979476296319140)) (node (lf 123709890896033) (lf 1153052357497454702) (lf 123709890896033) (lf 123709890896033)) (lf 3309885)) (node (node (lf 121508719730829) (lf 936833390257528858) (lf 121508719730829) (lf 121508719730829)) (node (lf 103916399599773) (lf 8560009904213916385294) (lf 103916399599773) (lf 103916399599773)) (lf 1639378441399517284) (lf 3391859)) (node (node (lf 125906229469349) (lf 1071977669606621276) (lf 125906229469349) (lf 125906229469349)) (node (lf 15503909063) (lf 15839035500) (lf 15503909063) (lf 15503909063)) (lf 141303956283625) (lf 1572928)) (node (node (lf 130304007577765) (lf 1062939681140604936) (lf 130304007577765) (lf 130304007577765)) (node (lf 6376104027) (lf 8191291202118238208026) (lf 6376104027) (lf 6376104027)) (lf 141304224555201) (lf 8265006131814288850990))))) (node (node (node (node (node (lf 155655) (lf 116559910174766) (lf 155655) (lf 155655)) (node (lf 130304812884133) (lf 8560081958509419560968) (lf 130304812884133) (lf 130304812884133)) (node (lf 8255168603) (lf 792723705108496416) (lf 8255168603) (lf 8255168603)) (lf 3162371)) (node (node (lf 14161207443) (lf 990890333708189708) (lf 14161207443) (lf 14161207443)) (node (lf 974887) (lf 7305703363693911605260) (lf 974887) (lf 974887)) (node (lf 9445746397716005126304) (lf 8707755012281399296048) (lf 9445746397716005126304) (lf 9445746397716005126304)) (lf 3195205)) (node (node (lf 1302559) (lf 90170691313696) (lf 1302559) (lf 1302559)) (node (lf 106115557073053) (lf 846766899429081102) (lf 106115557073053) (lf 106115557073053)) (lf 16913375460) (lf 3424633)) (node (node (lf 8412526040113757855906) (lf 1153057310265835630) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 15570960582) (lf 114361021104176) (lf 15570960582) (lf 15570960582)) (lf 1121531563521933496) (lf 125358553464916))) (node (node (node (lf 11074084997) (lf 125358553464916) (lf 11074084997) (lf 11074084997)) (node (lf 91277957943850287122137102) (lf 8781641045777941495816) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 139103322218653) (lf 8781442900588476366880) (lf 139103322218653) (lf 139103322218653)) (lf 3260685)) (node (node (lf 2214797321) (lf 990869989521514510) (lf 2214797321) (lf 2214797321)) (node (lf 9076653869361316282518) (lf 8191291194421656813580) (lf 9076653869361316282518) (lf 9076653869361316282518)) (node (lf 130307497681061) (lf 8781541995173441486908) (lf 130307497681061) (lf 130307497681061)) (lf 3342667)) (node (node (lf 7010483411371519295630) (lf 103365099839548) (lf 7010483411371519295630) (lf 7010483411371519295630)) (node (lf 12953575599) (lf 8707754993589701623822) (lf 12953575599) (lf 12953575599)) (lf 1007667) (lf 98966247473176)) (node (node (lf 57727112241161) (lf 78074452492296) (lf 57727112241161) (lf 57727112241161)) (node (lf 1958031) (lf 120959567364166) (lf 1958031) (lf 1958031)) (lf 114852675792889672658419804) (lf 2064508))) (node (node (node (lf 1122313) (lf 16577232947) (lf 1122313) (lf 1122313)) (node (lf 1369129474381430824) (lf 9445372553860781031436) (lf 1369129474381430824) (lf 1369129474381430824)) (node (lf 12913288357382577635358) (lf 8707908125872637149216) (lf 12913288357382577635358) (lf 12913288357382577635358)) (lf 3178785)) (node (node (lf 87421711769747) (lf 13288128563) (lf 87421711769747) (lf 87421711769747)) (node (lf 9150449853405299277976) (lf 8781713105571002810380) (lf 9150449853405299277976) (lf 9150449853405299277976)) (node (lf 131407277777095) (lf 8191345275000580702288) (lf 131407277777095) (lf 131407277777095)) (lf 3342685)) (node (node (lf 10625756967207516225560) (lf 999895882286219312) (lf 10625756967207516225560) (lf 10625756967207516225560)) (node (lf 106115691421857) (lf 11007115290) (lf 106115691421857) (lf 106115691421857)) (lf 1728691) (lf 136350046027806)) (node (node (lf 101716705222793) (lf 103363220307976) (lf 101716705222793) (lf 101716705222793)) (node (lf 1744981) (lf 140752253354076) (lf 1744981) (lf 1744981)) (lf 9445872513899808129212) (lf 9150593950447406153752))) (node (node (node (lf 1206988891270258692) (lf 12013633548) (lf 1206988891270258692) (lf 1206988891270258692)) (node (lf 1482931) (lf 8191048000041778364428) (lf 1482931) (lf 1482931)) (node (lf 6510321697) (lf 1071965573972082758) (lf 6510321697) (lf 6510321697)) (lf 3309873)) (node (node (lf 51131384569869) (lf 16577822828) (lf 51131384569869) (lf 51131384569869)) (node (lf 68723839311901) (lf 738675010813771790) (lf 68723839311901) (lf 68723839311901)) (node (lf 15638241449) (lf 8781713150650979549278) (lf 15638241449) (lf 15638241449)) (lf 3260781)) (node (node (lf 1008911880453062808) (lf 999913472794427443) (lf 1008911880453062808) (lf 1008911880453062808)) (node (lf 9445602264933327044768) (lf 127554087092256) (lf 9445602264933327044768) (lf 9445602264933327044768)) (lf 991351) (lf 102266661453876)) (node (node (lf 3288702989) (lf 738678308946051080) (lf 3288702989) (lf 3288702989)) (node (lf 5839167513) (lf 999889287565262874) (lf 5839167513) (lf 5839167513)) (lf 70927023808577) (lf 126455112319016)))) (node (node (node (node (lf 1106053) (lf 139650057355316) (lf 1106053) (lf 1106053)) (node (lf 1062952877965025444) (lf 8191201120230085984264) (lf 1062952877965025444) (lf 1062952877965025444)) (node (lf 53332555817045) (lf 990882088713158688) (lf 53332555817045) (lf 53332555817045)) (lf 3326211)) (node (node (lf 10268893331) (lf 1071955127001006092) (lf 10268893331) (lf 10268893331)) (node (lf 1515687) (lf 8560081960708442816524) (lf 1515687) (lf 1515687)) (node (lf 15504023779) (lf 8560226095687728234544) (lf 15504023779) (lf 15504023779)) (lf 3342661)) (node (node (lf 52229017165839) (lf 891811143248035872) (lf 52229017165839) (lf 52229017165839)) (node (lf 9298023808194401697964) (lf 1062939681543258126) (lf 9298023808194401697964) (lf 9298023808194401697964)) (lf 138554371768492) (lf 3375485)) (node (node (lf 8412526040113757855876) (lf 5903588682303826657288) (lf 8412526040113757855876) (lf 8412526040113757855876)) (node (lf 15570960520) (lf 129754184122416) (lf 15570960520) (lf 15570960520)) (lf 8523833435) (lf 125358687682646))) (node (node (node (lf 1006706695) (lf 139653010145376) (lf 1006706695) (lf 1006706695)) (node (lf 131404458762415) (lf 9445795890026731372552) (lf 131404458762415) (lf 131404458762415)) (node (lf 138553499295900) (lf 8707755003485306273824) (lf 138553499295900) (lf 138553499295900)) (lf 3211535)) (node (node (lf 87971199107208) (lf 12013748250) (lf 87971199107208) (lf 87971199107208)) (node (lf 3825541145) (lf 9445669791436188024844) (lf 3825541145) (lf 3825541145)) (node (lf 1099008067021611234) (lf 8191291226307494019142) (lf 1099008067021611234) (lf 1099008067021611234)) (lf 3260753)) (node (node (lf 8191210140627843072142) (lf 114361223118928) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 12819325087) (lf 8191291195521168441358) (lf 12819325087) (lf 12819325087)) (lf 2007267) (lf 116558702215196)) (node (node (lf 10920940896786848227336) (lf 6493893499862860808200) (lf 10920940896786848227336) (lf 10920940896786848227336)) (node (lf 2752593) (lf 130855172161606) (lf 2752593) (lf 2752593)) (lf 139105067180253) (lf 139654889193596))) (node (node (node (lf 1188972293469052934) (lf 135805658841139) (lf 1188972293469052934) (lf 1188972293469052934)) (node (lf 106114751766697) (lf 96766418878476) (lf 106114751766697) (lf 106114751766697)) (node (lf 6510338141) (lf 936845490522816560) (lf 6510338141) (lf 6510338141)) (lf 3375401)) (node (node (lf 102265051635858) (lf 13959618640) (lf 102265051635858) (lf 102265051635858)) (node (lf 138001394393243) (lf 87970459942926) (lf 138001394393243) (lf 138001394393243)) (node (lf 9076870068535266164902) (lf 8781650092559614853200) (lf 9076870068535266164902) (lf 9076870068535266164902)) (lf 3277151)) (node (node (lf 106113677910169) (lf 1112518862949941308) (lf 106113677910169) (lf 106113677910169)) (node (lf 106115557171377) (lf 120956614574106) (lf 106115557171377) (lf 106115557171377)) (lf 8121131109) (lf 1376296)) (node (node (lf 6789194545579406164104) (lf 122054918258696) (lf 6789194545579406164104) (lf 6789194545579406164104)) (node (lf 134155184283858) (lf 129757942218856) (lf 134155184283858) (lf 134155184283858)) (lf 70927023726687) (lf 9298113862040845713436))) (node (node (node (lf 11544002701) (lf 720652914179440652) (lf 11544002701) (lf 11544002701)) (node (lf 1482805) (lf 8117288045344570212364) (lf 1482805) (lf 1482805)) (node (lf 6510223393) (lf 1062963872275464272) (lf 6510223393) (lf 6510223393)) (lf 3408183)) (node (node (lf 121506840682651) (lf 17181335680) (lf 121506840682651) (lf 121506840682651)) (node (lf 95509714830349899919622172) (lf 9445426598155821203470) (lf 95509714830349899919622172) (lf 95509714830349899919622172)) (node (lf 893035) (lf 9445804952201567518828) (lf 893035) (lf 893035)) (lf 3211631)) (node (node (lf 11208532131) (lf 1062963873282097232) (lf 11208532131) (lf 11208532131)) (node (lf 21743960068) (lf 11812503600) (lf 21743960068) (lf 21743960068)) (lf 2040055) (lf 116560715481146)) (node (node (lf 7315234829) (lf 8707583853505326350344) (lf 7315234829) (lf 7315234829)) (node (lf 8120967253) (lf 7674638252865355120666) (lf 8120967253) (lf 8120967253)) (lf 70926889394241) (lf 9371810775139363586092)))) (node (node (node (node (lf 1335431) (lf 9371954901322555981888) (lf 1335431) (lf 1335431)) (node (lf 3288719375) (lf 8191246156226359771144) (lf 3288719375) (lf 3288719375)) (node (lf 53332555767837) (lf 1071946882005975072) (lf 53332555767837) (lf 53332555767837)) (lf 3211529)) (node (node (lf 14429642899) (lf 9530433550) (lf 14429642899) (lf 14429642899)) (node (lf 1466535) (lf 8781496932788888633356) (lf 1466535) (lf 1466535)) (node (lf 7047258211) (lf 8707854091473201627184) (lf 7047258211) (lf 7047258211)) (lf 3260743)) (node (node (lf 88521357615255) (lf 999887084515123232) (lf 88521357615255) (lf 88521357615255)) (node (lf 9298023808193998979228) (lf 7674638246268285353998) (lf 9298023808193998979228) (lf 9298023808193998979228)) (lf 1648386740300103782) (lf 3539325)) (node (node (lf 11745435815) (lf 7305541231908302716936) (lf 11745435815) (lf 11745435815)) (node (lf 1827025) (lf 114361826410556) (lf 1827025) (lf 1827025)) (lf 16980598971) (lf 1835104))) (node (node (node (lf 4764852231) (lf 139653412798566) (lf 4764852231) (lf 4764852231)) (node (lf 1071961176731410574) (lf 6936615359831718608908) (lf 1071961176731410574) (lf 1071961176731410574)) (node (lf 53332690001951) (lf 8707800039481580060704) (lf 53332690001951) (lf 53332690001951)) (lf 3326223)) (node (node (lf 1269787) (lf 1343539) (lf 1269787) (lf 1269787)) (node (lf 12416622761) (lf 8781641047976964751372) (lf 12416622761) (lf 12416622761)) (node (lf 1099008067021611172) (lf 8707854103567829532742) (lf 1099008067021611172) (lf 1099008067021611172)) (lf 3211609)) (node (node (lf 35736342749213) (lf 129754385907820) (lf 35736342749213) (lf 35736342749213)) (node (lf 17114325151) (lf 8560280120191559106574) (lf 17114325151) (lf 17114325151)) (lf 2023651) (lf 138548935098396)) (node (node (lf 128104984289447) (lf 8190993954647226564616) (lf 128104984289447) (lf 128104984289447)) (node (lf 1843409) (lf 127557308317776) (lf 1843409) (lf 1843409)) (lf 141304224653533) (lf 9371810764144247308312))) (node (node (node (lf 10268778629) (lf 12013600776) (lf 10268778629) (lf 10268778629)) (node (lf 105564995961004) (lf 120955675049996) (lf 105564995961004) (lf 105564995961004)) (node (lf 6510338129) (lf 1071953479344177200) (lf 6510338129) (lf 6510338129)) (lf 3195179)) (node (node (lf 33537319477275) (lf 14764925020) (lf 33537319477275) (lf 33537319477275)) (node (lf 35738222026805) (lf 108861181181966) (lf 35738222026805) (lf 35738222026805)) (node (lf 57731273498665) (lf 8707863122861712195676) (lf 57731273498665) (lf 57731273498665)) (lf 3457381)) (node (node (lf 123705863938201) (lf 990900775847247923) (lf 123705863938201) (lf 123705863938201)) (node (lf 106115288670369) (lf 140747824168986) (lf 106115288670369) (lf 106115288670369)) (lf 16712114405) (lf 1409068)) (node (node (lf 7181033517) (lf 140746616209416) (lf 7181033517) (lf 7181033517)) (node (lf 16376365269) (lf 140753327095916) (lf 16376365269) (lf 16376365269)) (lf 9445881521099733975230) (lf 105563719991326))) (node (node (node (lf 148436083138566) (lf 806241099718197260) (lf 148436083138566) (lf 148436083138566)) (node (lf 846777897163571364) (lf 792723703766319116) (lf 846777897163571364) (lf 846777897163571364)) (node (lf 123710025212065) (lf 1071977668599988316) (lf 123710025212065) (lf 123710025212065)) (lf 3359035)) (node (node (lf 103914654638221) (lf 792718204798894106) (lf 103914654638221) (lf 103914654638221)) (node (lf 106115557187741) (lf 7674566188674247294990) (lf 106115557187741) (lf 106115557187741)) (lf 1007723) (lf 3342703)) (node (node (lf 99517413499043) (lf 1112519963803762768) (lf 99517413499043) (lf 99517413499043)) (node (lf 179227241136199) (lf 14765293660) (lf 179227241136199) (lf 179227241136199)) (lf 2039929) (lf 138550948364346)) (node (node (lf 59927477723149) (lf 936838891574001672) (lf 59927477723149) (lf 59927477723149)) (node (lf 1549304248956272724) (lf 7674737332057157451802) (lf 1549304248956272724) (lf 1549304248956272724)) (lf 14167680481138641207360) (lf 7084387489496965791790)))) (node (node (node (node (lf 872488965) (lf 117661971955796) (lf 872488965) (lf 872488965)) (node (lf 4228243471) (lf 8781587002582412951560) (lf 4228243471) (lf 4228243471)) (node (lf 12839366271999406669852) (lf 8117360113933724549152) (lf 12839366271999406669852) (lf 12839366271999406669852)) (lf 3326217)) (node (node (lf 1253401) (lf 846754799298174990) (lf 1253401) (lf 1253401)) (node (lf 2023615) (lf 8560181039900245147660) (lf 2023615) (lf 2023615)) (node (lf 7852630117) (lf 8781650074967428808752) (lf 7852630117) (lf 7852630117)) (lf 3195211)) (node (node (lf 88521357582479) (lf 1071955128343183392) (lf 88521357582479) (lf 88521357582479)) (node (lf 8523341883) (lf 7305757407988951777294) (lf 8523341883) (lf 8523341883)) (lf 17114718439) (lf 3211649)) (node (node (lf 15503581351) (lf 8559919828922833928200) (lf 15503581351) (lf 15503581351)) (node (lf 1958087) (lf 129754989428796) (lf 1958087) (lf 1958087)) (lf 70926889492573) (lf 1867876))) (node (node (node (lf 10134560903) (lf 135798813253640) (lf 10134560903) (lf 10134560903)) (node (lf 26941189365801) (lf 8190993956846249820172) (lf 26941189365801) (lf 26941189365801)) (node (lf 69825364418591) (lf 8781641058972081029152) (lf 69825364418591) (lf 69825364418591)) (lf 3293467)) (node (node (lf 10404368998033204142098) (lf 11812134960) (lf 10404368998033204142098) (lf 10404368998033204142098)) (node (lf 12953526425) (lf 9445732841830971326476) (lf 12953526425) (lf 12953526425)) (node (lf 108203214782563847118798886) (lf 9445732873716808532038) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (lf 3195229)) (node (node (lf 53328528777241) (lf 140748495257719) (lf 53328528777241) (lf 53328528777241)) (node (lf 70922862567457) (lf 9445732842930482954254) (lf 70922862567457) (lf 70922862567457)) (lf 2056403) (lf 105563719991326)) (node (node (lf 128104984289445) (lf 84671522357256) (lf 128104984289445) (lf 128104984289445)) (node (lf 14430150867) (lf 122060555403356) (lf 14430150867) (lf 14430150867)) (lf 139104664527037) (lf 116558433779736))) (node (node (node (lf 1155085) (lf 990866690986631176) (lf 1155085) (lf 1155085)) (node (lf 434227) (lf 130851279847436) (lf 434227) (lf 434227)) (node (lf 53332689952801) (lf 936857585150722118) (lf 53332689952801) (lf 53332689952801)) (lf 3408175)) (node (node (lf 51131384569883) (lf 16577790056) (lf 51131384569883) (lf 51131384569883)) (node (lf 68723570860061) (lf 127552879132686) (lf 68723570860061) (lf 68723570860061)) (node (lf 16712016103) (lf 8781695135152958406748) (lf 16712016103) (lf 16712016103)) (lf 3457383)) (node (node (lf 1008894837821505688) (lf 1044943972181000243) (lf 1008894837821505688) (lf 1008894837821505688)) (node (lf 7121298999747529801888) (lf 108862389141536) (lf 7121298999747529801888) (lf 7121298999747529801888)) (lf 16980549813) (lf 105564793733166)) (node (node (lf 1342130966965354530) (lf 8117261021547782684680) (lf 1342130966965354530) (lf 1342130966965354530)) (node (lf 1108007568553853078) (lf 846766900234387482) (lf 1108007568553853078) (lf 1108007568553853078)) (lf 70927023841401) (lf 139648580960286))) (node (node (node (lf 11745222791) (lf 891811141905858572) (lf 11745222791) (lf 11745222791)) (node (lf 1098981675319574692) (lf 990882087370981388) (lf 1098981675319574692) (lf 1098981675319574692)) (node (lf 141302345474209) (lf 7674737344151785357360) (lf 141302345474209) (lf 141302345474209)) (lf 3350935)) (node (node (lf 990879889489084556) (lf 990876586591281178) (lf 990879889489084556) (lf 990879889489084556)) (node (lf 139100906021021) (lf 8707583856803861233678) (lf 139100906021021) (lf 139100906021021)) (lf 1639370194860933164) (lf 3473779)) (node (node (lf 125905424130181) (lf 1153042462899437660) (lf 125905424130181) (lf 125905424130181)) (node (lf 15638077639) (lf 15973253230) (lf 15638077639) (lf 15638077639)) (lf 141303956185273) (lf 136352327729216)) (node (node (lf 103915728511117) (lf 1071946880395362312) (lf 103915728511117) (lf 103915728511117)) (node (lf 6241869907) (lf 8707854079378573721626) (lf 6241869907) (lf 6241869907)) (lf 1157564759124410560) (lf 105564793733166))))))
set_option maxRecDepth 524288 in
private def p26491 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x1c0429446a18dfe14a21dec6b507790e4e35183928d3f1a841c9469d8d3e0e4a339c6a5072519c634e8392851319cc144466f8ce20a22307c66f05110036307800c8c13182400646078c0e0032695c0eb00d513962b78d6485870b0c2724d298ade34a2693c56f1a4d176e2b78d2a833315cc0cc45d38ae2174a16ac26905a917662b885da8bab15c42ea45878ade161a2c1c56f0b0516062b785808a7715c42ec408b84da022a13dc26704f513462b984d0899715cc265417384d605ca1edc57507b50f862ba83e087bb15d41ee43df8aea0f7a266c53b0999380e1e3842a8d9f1bcc3674e018d0e185a6ffc5790f491bd636886f49bfb173c28d4dfb86ae00fa6fbc6170c5e012403b809f020e057a01fc03f1bed37e61a4822f04b137de02082a69beb364c0248df3855e19126f8c5cb035537be1b88d2f09fd37b607c8db29bd70f9c0244de9804618aa6f3c01f0c55187e33f861e8c570184315867f0d660eba6f2c5a5084137260188d928293029c2338148831f00c43bf4187831e004c0c34bdb804634720e6c1cd054d29b653680e11b9129b653680db17b518fe306863e8ceb0a2434186748c771c3431d4d3d82921afe69e86be8afb15f43024de38352013a6f0c6170c471c343114ddf815e1caa6eec34117451b0e36186f30d1536f62d285008cab36f432a4ddb851a08ca691cd2304893766002836e9baf0d943be4dd581c229626e9c3291ba604ba3bfc0a700911dee3c1877b0bca1dfa6e9c29106bd3746058828f0465373e19d82448cd319fc33446fd8dfa14a26e6c0c30016077a6e5c0170309372606b8a649b8f035c5a64dc5892a13fa6e1c023093634726e0c467083d1b8e6d186aa8c331b8c38686aa80a31c0c30c804f80a200040274dbf879a3542332c6190e0619926abcd1b0936355a6dec70b0d0936ee343864885a309a416846398c721c2c3234db98d66193633f864c9b6f168c65b4db5867605122cbc59705a136ce012806a9b63116c6d7c0a7029136b610b82448cf71c3433d4dab857e0d7a6d4cd210dc1369e33f862a8c971bcc3254da58cc609126d1c70d0d7d1b7636e87090e39368623783b49b3f11c41da4d9d81ca10826cdc46d0769366607c806a9b2f007c03144cd852e15142664d9581f6059a137c26f0315364e00f804a8c7b1bcc31e4d9182fe018a1adc1f904a10d361a6835b054d363e136826b003505fe0bf85009b1b118c2378c3a99a3118c5584cc78b361402333c6d10ccd11962328cc708ae118c66d4cc788ca332c2278cd088cb11642368465198d362e00880709b13047c09082a69b0f064c6784d8588d60ed2374c6d10dd134ee2b883311a75175e2b885d69b07099c15c827a9b030124316c62d0e161852098c291051a04c26bfc477085d35f601780630c461c3430b80488d4f1a9c1c94d7b804635e61d68d7786de35d634386aa9ae7008c6b8c0631adf0eb46b6c62b0cfe1aca2c2c56f0b0935ae38186188b1315bc2c44d69878e10a26b3c70d0dc534362b78d0c9acb0b1468642cd84c202e41664d6384c20b3238dc28d01611c6638d87189ac315bc16185829abf102408980be9abb0a741b34d5b879a0dba6accd4b00c51a1e38686869aaf34bc1b84d558b8210ba6a9ccf90c4135460118d4d00c1353e0318d4d86de352e315867f0d1d352634a87030c6134e6364870b0d5119de38d8676832f0c9c0cb4d098ade0b0c69c4197832e093411844e58ade13942c147c78ade34e2322c1ab051234243274115822a0a243e386449a8f039c5ce427184be09c26a2c5710b2a174a6a1c267060a0ad42af827a9a83044c5a246538df2194a383c7090e0d09fe133827e969703545a5412d968a036c5ae412982520a740964d3f8c4634f638686488d032d2c06e8b988c23184434046df8df21b7a37dc56f0ab60aec2c146138c261bec2944d3b8b32175a336c6130cda0a2236cc71b0db134e62aa85829a6f038c5a245418a820a9a69ac56304f920e611582a68f87037406a8b6284f3099c13c427d84ce09f22e5c6d90e36193a11bc1ef09de140211ac235053608da2e3c16f034112de13482d10a6a0a9a13bc26704ed12c62e5852d0b8d0b4e134859705a512462b787c2833b15cc0ce849109990da6258852f096d02d61e68ada815f02d414880ae86cb0da414683649033206441c85e3107534ce104802900d934c668d8d1f1a5f1b94344c7030d1134b614d83609a570b042c446b78d0e1c3435b47c78e1219c2267c56f058616221ebc4cf053a17621e8c3d10a620f5a3e2c52d0a7e0f3a3e0c1fb00d9133e2b883dd0a7e174a0ccc199099d1ee63dc87c10f8a0f8c3e34d29858a16223e1c2c50b0d1ee61f487c307ca1eea1f4c3e907de1ee2693c5570b0134961218d238c461c343314d218e16195268fc49b00420dc268ec0630c171894305868906e1346e24d84fe8cb71bcc361460d8c1a196a68cc2bd039d195e38686569a2f00dc68ac21b00f1344e03c8cf599ea195a688c0310095343e27a821903b534362aa85848d231c2c3484d0b89de13fa684c71b0cd9341e193823a9a0b085412a4d038caa1c2c3104d01806e01e267fc62119fb1c2c3164cfb81560a9a67cc70b0c7133de31d8cf58e1a18ba0bfc6e90da218a20bac17502fe006a3f4c83509ae1fa2679c1c9036e0a9a678c48b097d) (q (ReplayFast.packedGroup 6 0xfc441443e987e60fa41f6881c9edb13b43384f6b9de20ec27b4c0e31aa13d9e38080be9ecb1aac1d74f63879a10727b0c3fd0d393d7e20180d91b813d7631286230d121aac1b783ad078e11342164f5b806e0dea7acc46307593d5e06a81f500c93c460118f109eab196c2124f53804a3ab27a8c0fd1e9f07fc037417f82fe019a7a6c35104ad3d2e07780ca836b33ec0da4f498d86108a7a3c36f0d86107a716ce2d019508fe00f802f0e1a01dc6c980490642023411f81910cfd3d160f381d89e8718a431a8063000201da7a0c4ef03bd3cfe01883789af3118c1e68d789e7b0374350c02300c1194e32986a09e77064c26b81ac9e7314ec2e9828d0a5a161279bc01b1b1e066c1534f3584320772799c0f9085516462c88d628687178c18d83429e6314ac29c83d29e5f0c2c6c14f2d875e3bcc03c45d78b2a175a764c11308123b2403b4e998c4a188c3448e9906e13cae0188f299c0e3c9e77283ae9e4b0cdc2ec4f2381a6078c0334f218b36143278fc6710dc2140278ec0290f813c6e0b5819503b53a6601886170d260124025837b055e3a6278cc1ab0ca21282207c40f06dd1b46077842a8ca31b443284f179de60eb278ac46f1e1a1dfa789cf131ada3612789c01f1e23038c0304f0f88de063c786cee907593c2e07c8e869e1304740af4e319c621852783c3930cb61072782c56f09d53c0e0df81fd04b53c0630486249d57389c1fe8eaa9cfb16dc73e4efd8c463bf477fc6ab07593bf601886210c4a1a446b5804907d60de277dc35d04b53be62358ef782123bd677783ac9de718dc3594ef18ce21aa2777c6a919fa1c82776c10900ed3bae35483aa9dd3187c3594ed59daa0dea773c5b708513b9634a86ac9dc735b40304ee18dc6109276fc6e91dbb1ac41d74edb803e3b661d78d6d00c53b5e201869c9dab135c6884137826e0912769ccfd0cc13b4610b8cfd1a423454767c0091d6d3b3615c80b09ab700846ad4d1383d2344a765c68706dd3b2631b86a68303158c0c04e0b9c1619ca763c3d908853a9e0f48ea69d8b00841e68dc10d860dba761c1a304a93b0627781e909fe1ba43394ebf806e01da75ec6950d3d3aee31b8e948303060413c4eb9843601ea75bc4ef03d2076a75ac4ef03b53a4e0678e9301953ace079806a9d6308846804655854208ca2eac65506e1166627a81e08663166419885d49d5f0ce412c4ead840601b2755c65b07253aa61f183789b830f346e046b789da13fa0e6c36f0d6e0fe20dcc1b903993a9e2778d1a9d4b0f142a44ea381c636fa750c03d1b0d38760c7803107b2387274fc6170c46359274ec6790a513a6e0858409017d3a660c98df107e9005e00b818a8c67192c3194e978c2a33f474ac10f00ed33fe03b8cff00c13a4e19785969d2307bc6e14e8f814e37d2746c60b00c13a2e10b80789d13082401480709d0f080c0374e85843639fa741c5b71a1939ae2ad8e6a9cf339e46804e35804e38d2740c55b04f539ee1ec8e7a9cff044c03d4e7d88fe10ba73dc4bb06ed39e6317862300c539de0c28189095a09ea73ac5b70a1939ce1ec83789ce313d434e4e6f892a0dc2736c69d0d95124e0b884c5092539ae15d85849cd300640c44de19bc23722733c2bb04f51b6e36d86d1094139960fe850a9bc337846cb4e63822601da730ccfd1c99397e28c86ef0de2195c34a8d0f1cbb00241bd41b5836a017272dc5b70a0d1b4e31486210c1a33f43694e59801201e2389c1fd0e25395e6908e558c42019a729c4b906f5394630286030b2a1762727c3310b32176236bc4a10dae1a82726c2171a011b7e110870c85131b7c1444e4b892a142a700c1a9009638041b74e498aca360a723c40301851c4e01381bd04aa37e412d822b0e2633ee0568cfa9c4f0ff47134e459b4e0182721c36f1c831a443424e3f888638f636786969c771a4430a4e3980421a246ad4e37805207ec0344e35838a0172719c68906dd38c667e80769c5f0f1c1b74e2d8236033c715c2d10b2e14fc714c52d07a610c2713c44f083d3896021801a9c47085c70f8e218c5e01e270fc4ef0d39387630a869106f1344e10b8d130e11386e70d81da807f00fc02e4e1b8cba1a9a70cc1bf04b5385e0178d148e2305c43884e1586ba0572709c35d02c9384637686da9c1f072c12c4e0d8046356a308c6110a51382e37a85189c13100c3384e0789760dea702c37b0a3237ee37a86989b0f009c6c34df5805e01226c3c1bd00b9359600f806099e3008c1b7472387b21bf2390c02f00ed1c4e6fd805c8e231294261c4c309251c3601780788e17018c00080788e1313bc10b81dc8e07044c6af8701800e01da37fc4ed0436146a0e3c1e304b506d60da81c7054d1bf601b83788df300bc31086f399fa01e2369c0790012076a341c6db0daa16a233fc01f1be90fd62b58d8687af15c41eb43e987ea0fa22bdc56b19e113062b584c0897f15ac25f45678ace15ea2e8c5690ba1165e13485968cf31a0c33c466f8e1219ba006c67f0019197633f865c8c8319fc32046378cfe18da34ec70d0d39190e36986428daf1be436b46ed8e261bf236ac7130e211b4638986d48d931b44391467d8da219f235dc6f30e411ae637986ba8c131c0c30446b58e061ae234ac7030d290ef638583bc8ce31c2c33846078e16181a352c70b0dd91a8e38586c88a53) (ReplayFast.packedGroup 6 0x419e833906b8b32224a833c39b0a16143424a9067037a41a6496902f804641624bdd0670a19229e011894d114e0e9c4bd905f03d640ba833c26104be096c17c83050ecd3f560fb8fd4a01b07948064fd981ba3f62689c0371a254096010877e9fc3100c7f04fcb83d23f2a384c1e90e113f6e0138fda9fa30c6c8124f7989ae3f422c8c47f1ef10c7e18f859087eb135c1fa4f6f85723dba797c55f1e5d0b0e2ab82c2a0cb098413184f503bd1e0e3d687830f5f17b43d7506386a2096a830c27b030d417e27a88c6a0bb340c0ef4fe58c5213d47f2505789523992829c4f50c1a231e130826303d6077a461c1e30a1f125428748ad81de10ba304c3410489166630488c70b320e544654239864e08e22ccc5991162414c469905d115a22de3558da0915b008c31186870d420dbc07080d5078e230c45688418b82412a2ccd05710aa1824463905d116e210412e826104c60e54465905f11761c4c47483af0d56195c1108598a0bf1824463839511963eb60118f45875e19667d686aa8c13008c1328263006e182432c86070c42414c469905d116e018c7a281eb1176230c2e08f82a0bb23840f7802304c2098c03186290c1a3d0282dc8cb20b333dc1b85057916e415c45d802304ca098c01786070c42365c82988d320b207bc47050599f0617040f588c2a0af008c1328263005e182432c8f44a0a73834011826504c61a143038037118e0e548295055882213f269cc3fd08a214541d98d390889413e3428e0c9e7b07c48274e47840e142a6a9c0dd1e7a354c72350539af2232a723c26504c2391a780c26504c6008c78086a0a057009c815411b82360d240b14f4584c2098c10b8f449c0733c470186a0a0a3030c481400d84ca098c0178021075e0034359502f8c1a40ba827c26104be038419d82eaa09b00c47be504b81ea10c217fc2f905fe0572824c20b00d93b1e22d8ec6a08f041c10a807ca01f00dc8078d16a08b008c6bc4ecf8d5233f43558657042e3b3c7454eeb9eda3baa821c3cd1c4d37de0178df69c7338e43125041805e3a5281fc3fd084140f60fa8dc29d2f00bc74b877ea07700846bc50398412143a2acc5590b013b0e10a8ec2a06f00c47394f9d883e196c7ce4eef9dde361281ac11d01990efe1df83daa0670ff433845a98b1a16a2818c54f09b6159e1588566a05f18a4031502d865a08c213cc55f04f117ee2fd82c11a1940ae0de8188a05315542c05027866a14ea812c5e30ba3162c2e850239a4233e40ee81d90722002c0614fd988063f646a98064a04310c424a83c706e5407e150823a9d3f007c0178e9f0095407615b856302fa09f280dc4951d19405e2ad90168cdf00cc01a866ea0330ca41b150178576161a80ac21504b11c6638c864ea027170428650118ab21242807cd491c0d403620182cb1fc218fc79a500b80f63b4c1225009867a168c2f9500787fa3b1a802c0251fb90ab612182ad0489400e07e8ff6a00303cc0384fe7805e06a47f34ffb9c2e086c7fd4fff9d163dde67e8f769ffb3a2c7fdced304853fde0148ff69ff300a4102806c82930cec07281489fef08140384f3589ea3cd27fac6ad1b413fa60188fe884ef0ae413b4ff3806e381a704c4f51c111b8e37184209fe3156c6c14fef805e027c0838e319c6201227f6c5e90a35132e01b8e070d3618dc03c448f891e132a7f5c02f1fd30ebc774804a9fcf0ebc7748d929b930ebc7748dc89c7700940364d118062344471d8e069b2b0d446ca4fe58c1a077a7f1c0f703fe01a27f0c2cb01be030a7efc0f31b65045e042811701953f7607b80689fb706cc0b781849fb3037405f44ad837a096a253c4ad094e15221d9c451076536061108d809faf0e3c1ca838c9fab1694276817e9fa70ae40594fd183263f3e24584c09dab008435586a90d5a1a1c3488d6b1daa0dc27e6c46f014e3e527e5c4ef1a613f2627684f30dad1c7638e85d09f8f33dc7b94fc5895208242854fc38312061c0b882750a9118f627781ed05960e4c339863d0c1a030c7e0c00b1e813efe105806e9f7b0cec1244ebb8e4600dc75d869a9f77100c06c80be9bcb039422a83fd1bc93ee60f484ef0762186427f4fb780420dba7dacf1b0af53ece018837a9f6307d40314faf86de380e0698e029f5b188c7d5c1e700c51b0e1b786c30839391625485088d8f108472286c69f531b047d3c68906d93e9667982a7069e094a7d1c5b90a113e861a781bb04b53b9e23a8ee69f3f03cc2154e8f80423a3a7cec6af07593e6e67e8e8a9f3300bc390862d1ef93e5e06a86a09f2b00bc00bcf0d0091003e00780168f47136c26b87a29f271cd41f787309f2300640c54f8f88be0eb27c6c01700b93e2e22683ac9f13044c390444981f201ba19bc449066e14ea7c3c0fd00e10f761ee83e89f0b1dac3be82d70ee53e0e0fe850c9f0300bc718804a8afb16d42be4f7f86e235d66ba83ac9efb00840244f7b8046018a6c0c02f1b0201e27bcc0fb0b7610b27bbc6a9075d1c0e67c8cfd0e053dd631e86ae9ee7126c1b84d4b9a96019a746c0231d193dc601b8f2c805700ac00d4f6f8aca09f2700c02f00e9357e01b807c9a9f115c1d94cf79aea0eba414c1a913f9208633b870e903b008c6a747b9805e012a1f9c0211c010fb612286671db90fae67b8d5e87d31ee41f483ed07d60f9c41143ed9042))) (q (q (ReplayFast.packedGroup 6 0x34461ec84429a070e9c5fe80471a05342e52c82611491340e1d786ab03d21aa434886570d62297c687871919e700247394cdb83e6373a622c6670e32117c2e54bfd8742294a5a5c6911c0d25ee76f8ea692f3042c488443b88760de24a6c49b09de07a44a680051bdd25ce24d8da10d56359c481496b89da37ba4a9c40312a3037c31e494d9d4e36a475b49398f2e24b622f8d8c923b126c7dc491b9ee624563448ff49177079445d485b89ea216a061cf750185244606b8db4921b07cc6de49078b421402481c1e91a151c6627686f50cce1ba40f482190d6e140428d8519048609141568fd10e323cea47cc40311f123fe10c851a91fb13b478f48f981b2107a479c4031b0a227e7b686a88b9707a410c889f1f72090c1568f790b963cea478c0f30861171e13086a8899313242e348ed83ca035c1658f350c7e089a221c10b0812110a474cd670cc5231e06b863c91770cec06b82cb048a408c33047f786760b2c3fb48a781e6033244fc21903d213b47058519080a101c37786f71ace195c33484ff1a1e0ab4121849f093205ac32981ac90bb12ac2a4485b84321462427c12b018e006a35fc0e508aa379435f8db4909b0cfc0a2484b81c22d82424c03d004e363a3e1c7c31a6e2d3a423c1871a86096a422c0111cd120fe0708b4a8ecf0464066473b96c6039c5ae472781b626fa32fc11901de032c06680150112166416885971c5117566a680668b7f008c06d82cb1fca019a2d3c1eb18b916661168121010514f61a8835d1745149e1e688d48a47080417fc5c10a110bc60118ed885db118c5b142d588a211a462242858402404a139c0311da90986204867084bf0ff427a8670837700c4703404583760112126c40307fa2ff2113c409021603020dbc26d04d2033a0bec45f08e2336a015d06b07360a1416a88cb0056078c01180630c5219f430681b702fa089c832824c844f16dc2cd826104be0bb419e88ec82fb00ac0f1802300c6188467c86290cfa18340db826504c205f48328391049a3cf411382f104e6036c06142f181de10c421783c7089a35ea16ac8bb074e00ac0fe81e30046018c314860d20ca24e2142c1b7050a03ec2e0802b03c6008c03186290c1a41947ae83a712e50a1616a81b70056081c0f1826504c2008c031862119f205f41c882f101860a1447942f18056078c0118063036e170406982851eba244406a88fc850b00ac0f1802300c6189434485c120960f1c1b98283892a141a0dbc39b036d07461e6881c836f07440db4273874e240a113c3a7123906de11382d51176008c132802b03c6018c3108cf90c52183413081fd074e24940db8273118e417c1c89050836f008c131826500c61884303802d0c5218341308119036e020a113c2d50b3200ac0f1802300c618a41139045074e229a113c67d0c1a078c29382850506148c130826304be13e44a6891501c20bc4175905f03b20cfc11385a70daa197a16ac02b040222ea0e0c1c100b909ce1398d5301ce23e2139c94d01b623fa015c50b092a00ac01188bb0c1609760118faa849b0e9c4a841d182fa13d41d388e882fb0984131802303ce41747d5417583ce35ca09dc6ab076500ae015906a8133157c13d40958cba1aca047cd6f00c101161398186805700ac022408781da0b5203fc52d0a7a12ca015c087074e00ac44f802300fe0e8412a825703460d4448e891b10b63444486407f810e01fc12d8351116101fe44f802b04ba0e9c043850b04520254116826104be008c0d1817d03761d9c04083a1107e01fc153850d02ea22c404782fe812b241c1a881d104b5021e04c804584ba0e9c015889f04c2097c01180870a1612542ea82150742095412b81a3036205f40dd883f0ece0c9404a82a7008a020a04cc25d074e00ac44f80230a16125404c83a1073641a409d825504ae020c0d181bb03620d14022883f054d04ee04c850b092a0e9c015889f004641a44bd822d04520e8412e825f034609340be81bb107e1da439d82a702760114393808f02e902662858495074e00ac44f802301020e8412a825703460af41a2883f012a24e41cd85be812b09740d882a7013202520e8c25f03a20adc3b54095812a05d241fc83f109a213c68888488bab008c13082631a0613d42ea48438aea026c15345bf804640bc42e896b1a22254a251c5731e0906de10a81d8805700ac1d38261010e12a40df850904aa08b42cb8772810f008c4bc402b9cae24b40159013108500ae72b892d04ba00ac12a8257010606dc1a28351008a21147d2402b9cae24b412e889f00be08a41168907108e0d4412d8e5719e60114286850b0b7e16c4251854902e6021c015484384ba210c12a8257068a0d44422891519e6354c09188f090870974116890706a2047c08c825b19e6210c6a9884a9caf12a478181bf0a120c140c3492d873624b24bcc92503d6018c3149053127124b628685c112f237a4496497981c6234a4b3c5c101f635fa4b2c6a50d5120de25d85cf106d229e0118b9712e6259448881eb20be038c72b45d58baa078244fc59911260e6c1d3889f00460e94285850d092a16bc2db85d3114e40bc4bc896720b7173c3d44d0384c2098c011895103d6018c68181d8914f41644b9489f914e419c2cc905b113e41be0738dbea0b7008c1cd850b092a416a453d0670b32229a836c48302c5) (ReplayFast.packedGroup 6 0x294c1f3814a833f102470f414b8296262a0abc3cd08c6353c35586111ec105463568d4e8297052c52e83a5074e29646a786ab14be13b47b08a568297293452e80a10c36067c7608867004e00f40e283a510d602ac0e083a70296020c108815119f63cdc7ed88450ac609ea0a8c327066a0cb40a8844d02ae0eac3b3886082a3058c0a8818709c61e5c301845708da2afa0a8ce491e5e10a20a5c03d038236240a8814b04ea08447ed42759c9209ec2af842c833f219c7608027014200f40e280fb074a186c43580ab038229741d387b70106342c67d8f3702de067c13a844d08fe0eac3558d6714be13b421d8e6b1a6e13aa13ac42b04ea15841e083d29a170d1c19681630ece11341d588618d52297c2768d0a8f6f02841d2861b02a2296431cc4570f2d0c262dd860484eb06240c58275061210b41e983c10035186e01e83a11ba1070601380ad038105061d28a58818f0c9c11940a1818e02844308141170d140e1b88d2f0a0509be0b4826e828305045b045f98d2240da0a0c3a513962ee45ba80a7015e18e45cb833b176a050469e8bb2828302bc31c8b97176a0cec05380211bca185c30a861b0d0e192c1b783c702822d340798f9f0862113424485f90bfa051c3db84ef087a19c20a0c10b02813796010818f0f630e845d24639814e400c1e887b082d7035c0b5863912f134f622a8de501ca34f26f8c63b1d351ec61028bb3079a07a43d8414181ae0502663cd5b176531160c78ba494eb03644f6c4031d89263e33384be92ef07cc2d288fc90c3028452a4319865614ea050c0c7063202845b780a1074e0e941d786a910c22e445c4825f1715218643080a1074e27141d280290d561aa46b386871f6e0f1c5c884ed12ee21b6079807110da10c24bbc4ed171609845a443f580423f1a052c3f5032602946f8490789de07b4483497189de241a4b6cd79190125367aa868a9283042c204844490c302845c7422781ae05ae1658226814305ac0508b5887cf0f9c1d7416b875e05ac05086ab10c21a1c6ad8b6290c305ac050886120061aac3438fb7078e1aa46b384ef10b2166c218842901e62d745a285a104c22db423a8b6492630ebc5af83e78d561a1c7db86ad1ad61aa43488f3f07ce4132437c6871ab521860508b6890bf356c63040a19b4205ac42f80a110c121b60f18cc690c31ab46b580210efe0024355865703d20e9c6878b7e90bf02845be476183e63ef2050cda1074e1d840b583a100421aac343837109323edc2a986ad1ad61ac437a8667014217fc5d7485989de07a4280476182d60e9c42c8761075d21661d786b10cce400c5ea8b9f10ab0cec25f484f83ca343a3fec21911751fe60d1818a8ec31aac343871b9ab62f0a376c1a506850eee1dd8e1082d705ac4e0465588a227b20b5c9c313a60e9c0b58da08b9713b4280416b8d561ac4354869102d613bc2e58f610e3227522e5cd671d4e289c430885f0e3505ae80186ab0d0e195c0f4816b078e0dbc0028d0f13a905ae27786ab1ace07a4280859b1d4e1aa434886b10cce10a422689d50caa215442c816b0b951b6e1e689cc8cab166c4e389cf0b42275c23a84288c230e443438da309f70db427d841c8c1f400c4e344bf84320794122434389161b6c25f4319949e0e9c18c8a75018e263c52e886d10de0ebc35486ab1ace195c35886670dea1a1c7db802106e2154c24c84ed03d2086479a86710a020914156851b0b1a0b641dc861106850c661d38a5d0caa008452f83af0d561ac435686870cce1bd46b58fb706e2154c24c80a189da1a1c7db86571ace07a410c90651d6e077442d869d0a020ab41228f1b0012163418c856b07723df437680a10c1d19561d38a5d018e195238dc16b188919564d183af0d521a4435886ab074205ac4cb45ff80423c3a152c6871f6d031e32a80c7126225c41d3897712820a4c152803d043225344b680b11c6917262e485fe82d7359c10c8ea702d519560638b87018e395c5ba8ec1074e00f471a86551d820e0c01e8e35074e020c1d2809107be1c6c61c8c3318560f6410c87608e373fe45cb833b004a3b0401e8e35010602441c183a507be36cc4278d8f074e1c6c3fc47fb881218f23fcc091054e04ac15f8fdf07a2121476a87fb0ff20f8c3fe4ed584322eea427c2a1053605bc4274ec187420e1a734c16f0315376670d86851bb1395e0638a5492730ff4760437b800633e47dd40c787420dec49c80c716b538a62018f6c9c17118c2018eea9bb713b45b54dc587a20fa2063c0c712722d62063c939007a37441d380c70cab3714058829d0ca9031e012803d1b66020c1d2809100da078c0588091004a0a340958fdf018e376c00d81691a1e2daa6edc60d0d620bb41d54dd19c6a0e1a609c49b1825373e1e68b889b8b0a3c6ed4939807a0e9449c8da11b9e1c6c359864d013e00f41d38db31b8a37440414dcf853a0a8404883a70466020a6e2c0d3020e04ac0a180f3125924e61d28387007a38d46a989389b6b099c135818a9b5311ac64a4939890a24e26a9c0251b6601b407e820e9a0712ec42d46d984ce09ac2998545095e062a1bdc37b14b910ee0b780271fb6062c0f18dc486f7340c527416b8dea199c32b8d6709de3adc0b5869d00121c6421d851a82d713bc0f489031d6e090c156800902d606b41bd864f0db23ed269bc4951205)) (q (ReplayFast.packedGroup 6 0x34c2ec8066892312040b38163066612422eccedf0b3616b631486e9046d12466bb83970b6a16b42ec84910c05140e026850303de31b40118fc716f5140e708804d06ba008c0de84ad04b2078c0fc821505e22e5c2818bb68abf06f401380ef02ce046c0568cfb04ea39a2281c49b09de0dc4281868d0d1e18346d3855e9cb30b7c28140759e5e078c12d82570346085403a467f805e18843128cfd1ad601dc03c867f0091360e6c181669c2301347eb4e019c02094a6bbcd77085901d60178e9f1b26034c30a816319fa01d241ccdf91071360e04881629aef40443024a1f83de0bc20c5c18b0d1e369c0f78f7a831701340118f7315bd01360c5804d143e0e145ba4a1f86ba01340e5825b03c60bc250ac5cd0c0101360c5804d1385283611086d38da6018a0e3c0630c5218843068cfd1445062e0df835d038e062a2bfc58f1c2115f66bb83ae8317283479b857f070a0d7425681f91c1e08540df838308fe15f41788b9706ba008c184818b00ce034c0b18ba5169a041c08e8d5f176a283e31886950e45062e01380230c521884312860d19fa1a2475a837102d22e9424a818b1abe360c0838e128aff283423f81bf009a0d740118a15143e096c12c81f9042a0e5c76f857f01a603bc0338621137e13bc1848261141d287e0268f37142a008c031862119fa18a430682f1143e0884511ce591d6928561cc82f1139528360df835d038e3cdc0df804d06ba3cec12d825906fe0e140fc82150902008c50a83cd06de1a143478cfd1b4e019c06980e702c628340838d5e942b08542408397142a288c39186930d36188c31b80671abe034c08381629e7707441788bb29e6f06fc026835d00463c14240825b04b20e140f181f9042a26c418489a91e6a26d407783991dbe0e5c2bf4f3580463c7a782c1ef1e093c7e1e680e70ba93c6e0fc825a998f039c7ea455f83ba0b7c033404d9e6a01342af81ef005e008c6cb86251ad6012431186ab0d12207478f8cc68abf07bc78d44ab8956157c0c34f3583de3cd2765c3c71d953cd678d835d08fe3cbe01180630c4233f43128d6b005e012404f804b0346059412c8e01820e08547004f25820e058233fc08d0642088c33f4f1f87e20eb274cc0231d313c6e0268f058046018c31186ab075e2b622fcc5f90d090c2616580db20463952026c35d0902013418484e90b2b188c3438e0289d300bc30b862f1b261c340d1901486130134240835d0b2a078c0fb825b037e13a41848b068b2b01341cb848106fe0cd619a869315ae00c47398adc8aff16b41ae816302ce3c9404886030afe02ca19ac0230c461a1c7d78066809b0e64240835d009a078c12b825b09d2180c30283350b2a0e5c2ec404d89020d740118063009a1884312802f19fa35ac6c980490346027c12c904702c901d60838074809b008c02680b506dd01361bf8ad709020d74011868f1b4e019c0698167013e187c018804d034612041ae80d302c6096419981670122011c11d8eeb851e02ca76fc023085210bc1e380d30ba93a6e1e68b62880b15a42b5851682db03d421740a182da2e3c05081ef1d361012762cb8b09e70e8c5c84405970e05b67628bb9074e028477580a1080a3b1424d849f177607d44e58d97103a13cc314862107920dd437a860d1196233c0b644f383ea008c7d8881d0c4218944e58ba50d2235ac6f544059dbe028476281f517b6008c7d886210c5207d424c849f074a011c5da88cb119e0e9c5dd8f6d09e610126f5cf3f006237aa775c1f517b53b7e7628bb89dab115481f4ec58142079c74dc2f10141395e0fa8ed89c5307d41784def88ae35ca6f2c46f1ae534962768d1a8e33008c7b9465381de033217cc32505f2165a202c6e90d6e1bd4333821910b61c6412182ad1e7610143294c6d98da2f6a0b8c171003531b624d8c6c89e713cc20386708b2734947d8416d89ea343c42d8f351e3619c40b684c10b2638426ecc0231f8d13c62788fc89ba30ad41534d0b83de018a47ec0d516d1112e22f8d72829700a422540a191fa052c0508d0b169a1ede3db8d2a91fb342c47e802902962dd269ec59b10b123f60508d0b0296366469e88fd074e31a42018c4f18e213b41e68f6d03d208646ec4d89879a362247ec3a702960284685844b172e34f46cc8bb30806169447e4d899e92356a4a8c40912a134f60a58bb89a6f1a146ad4d0b82962952515cf6d0d0923f65c38bbb03e623f2505c2cb1e69277e27685188297277c0a545c789de171a4efc04713b30e841c447b78022046407580ca887713bc6f7419f892a13aa0a5c0a102960e9c515819f0876282c3db802913e11ede6958d9913b2382c502443b9456067c21d8029138510ee51583a7033e34ac6cc87b7074a055c21d47b79b3234ac51583a7033e289c4ef84ed074a171c511419f804a34ac0cf846302ae0e943db8c0388062d420cfc0251a5637b46018d4f0d56067c5a74c039bda0e945df4a2b874e274c0128d2b1bda0e945158c0308a20eac354825f17a9300e6018ce70806118c5ffc4f51ed528ae66b8ce117fe1024430c4f51de2353a3dbce1f1dfd171e2e38d4e8c23353c7728e72837333ec0dc805c8ac30da43cf444b840a3f7221dca2b13c2288c2768219080638a40f48e1b0d0a1aa447e8005075610541b7432d8aea15c422542118d3a1bba0a5ca4f0742) (ReplayFast.packedGroup 6 0x383a2e4c35d1c1d084e26481cb02fe13e402f82131c1d05fe26481cb002a00f42cc83a7074a13e41148cc71c6a17640bf835d12d6394423f85c9109233ea2e4c52b0a6a15c42e4496b804e15bc2718db519f505fe2648015198e00f471a817f045207bc0118849039600f42cc83a719f624944c3849512d5331e00a839b198e2dd20aec0ed02b9331e00a83a716fe05fc00a84c9039607bc5c0802312d612540408cc711722492663c35d1c26057422680d31cd1319e1d08c6699570e841c54bfb81ce036c5fd4c6d89da355a264c015073613225edc26d04d203425ecc25f1a6d2ec61ae825682ff00541cd817e927f166c76f417f82fe3b0400a493b89362eda493c1ef0c05232e13983ae8c3716842e5404583f201122fcc9df0dea3b720bfc17f0736005221dc5f91ab505fe21d8015074e07bc0bf9045177505fe2cf802309da172c0bf86e10dca19c4344841306dd10ee00a839b03de008c21d88cb037e005424a84c90c36009c6da8925807a16642518cfb0452383c0a7808286b70d441ad48cb802a0e6c00a83a703de13245bf8015074a2de4465842316e9232e2e7802309da005401e86ab0d621aa43118d670d0e1bd413080670b960dbc28d80d30b360f1c10a8083023210c45f244c987120e8400a442388ba0eaa1c9c6e90b9501361c9865b084500560f78dc3124a0e6449288cb03de00540268bd300462f445ce85a1198e13245e0492583de0054011893e919707bc6e188cb03f20d4400a893b124a034c49384ad13a1249646581f906a212b401181ef06a2232c0fc893b124a00544e849bb83f20d44256493f9db22eda49dc01515bd249e74f81a30bb124966cb86210c4a33f46b587e2899311f426448d189da13f2467c47d085d232e00a81ef113f1b9c5ed48399a8e2f023f1c02f1bea364c04f81a31c020572373c49b16f519f60178e308c2715c429045ad87fa10722afc107017913a644f83ae880f0bec06742a98d521ab467e8d6b047d08de30b862f047d00560f7823709a6013411e8023002a0aa42038399070a280449f893b1a3a31f2203c23d07320e14203855f06a2008c5bf84ed09d227e42d6859f06de34bc28044e99b2e188c274455f89a613e401184b10abe0f944f98927124a3472203c23d080d16b61e689f8855335dc00ac237009a00541548399070a275c6cb862117b233f436f42a9802a08dc02683850551157e2af81d11955157e269855f1b2e189474c837f0d12356c65c455f80463c7c51342a9873206fc2ec823d09f2101c25883e5138e365c3108cfd0dbe0aa2203c4d308fa0e541c28edf0b36101c264c02309da14040bf86e501a61a24717842a880f27546cb8e99175d0f962d087a68553134c15489c71b2e3a643d3859f06fe328a154c4d30552365c74c881d06fe0bbe1e68ba685533cd44e641af9a423ad200ac1bf0bb208dc02685ad0cfa00540df8383137617640118ed9172e16840d7868d0dd2172c5dd41af80463b645cb85a106e20dbc24a8bbb174a234446684ed006e140463686e10dce2d3434886bb0dfa1c8c75483e5176a17dc23b83390abd00560df85d900463b645cb867d002a1a1434786911b4e019c06980db07062e9446888cd169a1c8c08b8bb5099211dc7844015937606fc2ec80231db22e5c2d0867d06de005423b81bf078e17645cb8df9004606bc17786d1169906be23b8b9701a6036c2168b4d0b2e40d200ac1bf004e0e0c6fc802306e212542518ba506de0f2424c849f0bb22e5c02384d3047a2ed439183d90d26188c03380d301b6232c46788cd169a387c08b840707be184c32784c900ba00fc00a82a9019e06bc2cb87e2899306fc6fc80ad00a633ec41c84c89377008c6ac838300460dbc5de802300c618846b9869107c61bf45d8467d80463b645cb8f1f1765116606d82ee866b018c01b86211ae620743488ea8846f2b440f78237009a0cd433e847d072e0e641c28edf136e35144dd89bd08b22c4e2e7882e8cfb08dc0df85d9066a39644d880231e3e26d2177c0670c5219f418482cb042a3abc177423783de2c4c2d681cb009a08dc2ec8ad49e37195c0ed423795ca2b642d0846d07561aac6b382369cb3072c01180b506de1a3c6d380670bb23962734cd6f00cd0cd60df85d9009a13e40118e6900ce189434483349cd3034c72c847d0b8710ac217855d0b8614fc1e94e5995aa38460738ada866b008c1b780b508fa0e541cb83348b5b07bc2d68d7785e22dd2589c04d16262c2a109c25506a2084a589c603162516b602682f1177a272c0df85d9172e16842d68d969a3b19fc6cb4c6d8b42036c0bf4c638d56359c2e5460388da35ca2ecc3511e35140e34486ad1b35124624a8d1c8317034c033404d9c220134281818b03de0d742408381004612442ec849b06e21a143478cfd1b4e019c069816702c6016c0838259042a357c5b945d989220e04240835d0046176402d8259042a018c3108cfd1a02318a2ecc35d0046059c70980d3020e019c3108cfd1d7e318a248c38109020d7401181bd095a09640fc82150922176424d83710d0a1a3c67e8da700ce034c0738163020e357c5ca45d99e6a2e72248c35d037a096410a84ad03f20e0424080230732176424d83710d1a1a14347860d19fa369c03380d302c612440838d5f09de077472c8ca28bb312040118bc10922)))) (q (q (q (ReplayFast.packedGroup 6 0x8c03186251ad61884348881d1d8628341cc8395175d37ae11b81e320261cec2548dbf83d62dc246bc237026a008c46b80630c4a35ac3108691103a269c1ca8deb15ad235e39d84a915a11cee0f1850a880f07ac58341358e76272c203873b004604d403186251ad61884348881d1d86235c5d249d7879a2eca46bca0d073e2eea39dc135046e101c37c873b0df2211e0118d7913991cee01180630c461aac312868906e2125428385b71b36275a203c135046e008c03186250d120dc424a850b03fa2b42143c1bf0952211c722428184a604e61478edc826b37e411b8407026a2d846b281391d462eca09cc1e30b8239145ba413580560a0409a828702721b4c45a873b047d04d60f180231c06370c1b884950a1216dc7848525026a367a292c1eb16b90a061428281050f270436989cc8503078c142802b031e008c11e8dc306e20dbc24a85531d1e0a041d681390da611a45b6413991ae04e45b1428180461ab41548d6b0a4a0a041438f190f71101e78084071b7e2e5c8378bb29b7f008c6bc8bc783d62e62203cf0103c6008c5e389cb1766356c6df868f01a6037430f8b4d0f72068c5ba84a91c8a061c42284069e1b227c1b74bc786a200ac0118d79139a235c1548d9b178e3a3c24a83711d1a034c44f4f01850a35940f18f01075a366c2268e6f0b6e3c22737c5091cde10ba784c1eb17453c060f180230d521ab467e8d6b1276380e0f589c69bf32b6411b870d1af90f2e2a983cb09e135f68228ada8e1b1c34470c1eb15a91c360f185c11c8a2b4211bc237070a08dc782870d11c135960f58b9691c3063c5b48bb90da62f0c6d081cb031e008c35586a90c461a1c67e806106e2038406a8495173e2d4c4708b7d17aa331c1cf81071d7e2eb2470c22116fa3c2403d470d846e3c140c78bb90e1a0cd41c18bac8e1b063c0e581e320c625aa11bc18f13a608dc782818f00461c344708d7d11cb029c5b448e1831e2da447080e31aca2f0a470c8e511c208fa6b2c02f031e008c4c3c77f0c2e1854311868719fa380c74a847317951c360c7870d0df22ee2386c18f16d223845dc88e5027304e411fcdf91ac908de0c782371e0a08fc4e98d970c42189440e86911ad63b0c1ca8bac847f063c4e981e3031e008c11f8bc30e3636fc342868f01a638c467e861f06a21f8a11fc18f004611f41ca8397175a370c5e58e03130e1c8a11bc2371e0a063c5dc818f0df2274a11bcf05031e1c344e98bb9005e063c011823f00c23c0431188e5046d08fe0c7823f06a238c65cf80e7178508fe0698023113e0dbc01188e111ca2f0c71884171e1a08fa386c70d1e3f063c4b5c1eb173d1c360c7870d1771227e01786850d1e1a2467e861f0d5a25aa386c18f13a60d440f1818f00462384472823716fa1a1c0df836f04a60f1c10a85910e1a227c5eb4f09820e331a782c18f15c1312628385b70046018c31186ab1bca366c62444e589ca17ec0b34edd851a08ea761c0231bd5217e6cb86250d12217a757c2a304753aa60e5820120c52bb60858aec9d33148c2cb85069d1f08047d1433580460cd2506c4f514191be640e80230df235f2737c0d3203522de06a88b6980336141d6807b08e2042460048b7916e0182718c62f19fa1a1c354836f082e0eb26fcc623046d04e6011813502720eb209fc68f0c3e1dfa09cc139027e19f26e1c6850d1e33f430f893a92d737d41d68077013e1134792493b805e1ee47618078879f14e41e7489f99fa1aa46cd484981c22e820c7c18f073624ea0c7c1ef1b8607bc0c7893b1092227c011896b07022e7407080670c4237e47188cfd1d6239a61cc8bd09c6321245d54df990922b7a697c10f1d7d25ae4248d2e927707bc424889f004625ac6fc8b9701c2019c312868912760dc26fcc4c912d521260c78385031e37e40e5889f002a008c7188ea10706027c50f822f172e07dc03386210c4a1a4434486b506e212545d28b61074a2ed422d83d906ee0fec25c88488c33186c30c8d9a9c63005450f8e311e0a2d841cf8ba51d7639661d18bb49c63227c50f8b9703ee2b647188bba9ca333d40ee4e3189da2832717c3e30df9212e0708ad4845f212c5cb422b845608ba700c3a716fd227e0f7889f03f21d5a45bc623116d227e0f7889f1bf3063c1c28b7503de37946fc4a0d804628326fcc01516b137461a9825a9b6b099c13581849adb0d4c70c422f845e0a9a369cd851ada3c42109c0e1138d063e109839b03de084c0c789a70da608846c9c39913a91b4e27780230da535de0448548831f3a440c74d4b8e76352a6a3c34f04b1063e109839b031e07bc697802300c618946b58e8f15bd063e109839b042607bc6a383950046063a6a3c02300c618946b586210d22207400a837f1a8d063e03186251ad6029c0c78d7d15ad351e6f58b5e9a6f099c6e84d2f802a2d9a68ec135075d084e50f82131395331e0fc80f5108a032a622c6891cdd084e109896b03de287c1d0802300c618946b58c44930f1a44310496b943e00545b048498aee13aa3ccc2cb1e82002c05e477b814e35f237cc3f11ae504d635586a90d5a188c67e8d6b1aca1c8409a8df48b9b1be46cb44c983de3792109ca1f1396005401181ef15b235f40538b6082ff17343bd85e70bd21e6200ac01502fe0e841cd838682ff0054264803d02fe020c1098e35029e) (ReplayFast.packedGroup 6 0x8c1f483c706de1a3c3448da70d5a019c6cd853d01b62d5a116c5470a660f4c2c283e8825b15bc79883e881373b04096818f17720d6411b81e3050e04b404d822d031e0e9c4b58d6d074a14ec2448bd517962f5c2378b12846f04b40c7823706b304b40c78b68850f095c096c12d050e0d621b1c0230d0e0bea096c3a516ea04b41b1892d075a1aac3118f1116ed04b61ee835903c63b042e081cb025a122473743dd9b7e0d661ac844b06c50a1e0f182871d810d8e5ac8359a0ae3b02117c4750a1d04b61008dd082470204068409b8742048c04d412b81c62efa04dc09b03c6095204dc3a10136048e0e5838681370e841c383a1007a0e9420380830046017c048825504b20174100801100261374096809b05220d6416083df0912379411780670c4a1a241b783c707d1026e19483a500460d8c3808123025620fc04d80670c4a1a241b8836f092a0f1c28385fb0bfa0fa2096c03d00be020c1d2825904aa0804048805d0022004c26e83a1074e04b414883590582122425b84eb09a2150c29783d307b912de01184950a0a0dc476f8d4a825b0ca41d2802306c61c04091812b013612dc283849506e21a3c6d3812d00cd12de2fd85b70bfa3712091c123096e033a380c02300be034c08280670b6e1894622850689bb0ca4150828f034204ac1b184dd0a0e165c2db8105019d1be601e8083029e09422a0c0d1019603b41684525807a020c0a78258880f063c203416d8b8205b2287c5b71dbd112e6f28b74880f2ee45b4844b17950bf62dd816c85ef034406582f705fa096a0bec46b02f90c2e0718bb2857f14d42a04091807a020c12c8091057e02c2109c21313810bb60f589e882c324240718932826b1c9c4e3404580ea0114782813502c1030605e80c100160e440ef41358046018c3108691031e0e541cc8135072e1bf47f983d919cd05860228160846f37945dc41618046063c76c8bb8826b28346614045826a3c140b080450046018431186ab0c4233f40c7823716d10aa61e68bc2846f063c1d78bb907022eb401b83971d2a2f2a022c18f008a2da40708b9e808b063c47e80d303c62da45a980e317862df40228bb907022eb41cb8ebb179501160c788e311ce06f401380231b4211bc3558d7b0d0e0f1c1b88495198e40ac022884502de033c167832f1f86210c1e24161826a095c0c789bb12d504d60c782571e0a04d40b089d3004601843128d6b031e00bc3bf8b6882c3095c7828135031e274c0b0802f00462ee45b480e3130e2f0a0b0c18f04ae3c1409a89d3046e2da209ac18f13a604d40f18f1f1d3e068c8314135831e274c78f81e306a2058415480d3031e008c09a871a8553034c1a8818f00462ee423e81671fde058a0b0c0d3031e008c0b08d79178505860118351113e0dc424a802f031e3fac1d781a30d521ab467e8d6b00ee37d4083809f198e05845a9847702262f2a12bc18f16f908fe08487011f7508de0118d1c826b1a143478cfd0c3e1f8a03ac13500ea08dc40e83cd178108de1858075046e04d45e082ed047e2edc15489d11782078c011850f06a20f3412b836f042a1a141c08cfd1a022eaa176cea316cd0aa65e081e30046370c6ad423f8a1e2f043698b67005608fc0f18351095a2dea11fcbc10da62d9c46e802313a2101c11f83ad01a620e420b83511e1901d603a830b046e04d417682a9176e283473442a98552078c29284951d1a2d9c070901317391496291850e85db04d411b830b00ea0aa401182ed00c618943448371092a3122176c237026a0a1428742a98046237c46d82ed173a07ac03186250d120dc424a8a0d17a21c4c1cc850716ea16dc6b9846d17a501d609a8237061601d401189d116ce1dec0f190130a1d01d61548bb7072e0e6423e89d117922f4403a834906ba14ec82d8bd28a1f07ac5ce42a98056274446e86f90552366c0f183ad11ae2f4a203c9d111ba0aa2185c13515bd0bee287837085db03ec1a882010b820c5c291901d20c508de09a818f179d04d609a8385026a08dc203870d0e760bb440e89d7103a379474d42ed85da2ecc5b080e313ae3542176c1e303962db42548e45030e21146a18253042a0bb429286d3178d0bb60118e8f06160bec06787c300c218843118cfd0d560eb460082ec96db008c5b68d938da62dda5b6cd7916c5235e22685b71cdd1cee11b90570e1a101c011873b00c6188467e88d716c228345dd839f174a00dc74a8e5891af008c03186250d120dc424a85070b6e008c03186230d5637946cd8b6c8e770a146df470d846e04d4203870d20ae2dd419a8a0d16e60e7c5bf470da0ae072c01181e30e76096c24a835d06e21a243568b7508b3366c5c04407826a08dc22c840715b22b3c3698ada880f3aa40118ad915b62b541e68e1108c60dbc345868f0cb6369c2128067080e166c0f18e4488b308dc09a802308b212541b8868f1b4e008c386806288b3415c2918459080e2b646f28ace88b3148c82b84070396116242fc0071ce51b6e04483d288b3148c40e83c700462b6456a8def15ba11dc76f842b0b3603bc22c8acc826b364c11b813511ae207436d802300c618943448371092a35ac3108691103a3b0c28581fd072a217a46bc23711ae1cec25489c291af235c0118deb092a0dc401181e31b8537ae0f1850b046d364e46b81351bd637e45068d929bf3)) (q (ReplayFast.packedGroup 6 0x3614238897e82c309ac257818502c203d2378cdb90289058611e806501a6058410381d284670a5c07a823d052a08cc1d382308d77008c746806301a63d7229ec3cd11f112be07a88b3118a0cec11e829505160d7c3be42d7805e3a2a0c2c18504d700b4433418583ce03d2016c02d0d9a03d435d8185121e08fc44d4185830a063669988b8830b03d411e802d0d761b340128295051606340c2835f04d608f414b8295046209a44b188a31296085c76787f71b0a23ec29e895884d709ac13382d7115222841d786ab0d62359c33389030ec212543fc418d926e18fc44e4185804a1514299826b04ce08140c68185038a12ba35dc0250b7300f46c74315804a412216bc55f1c9900b601688b883a70a54145826904ce0c3418a85b906cd00b669980f5047a0ea414b8295014208c40148d8f1a6600b40e980f5047a0ea4050829505160d7c16b82171136228419d877c85af09a4133875b0eba1d7c16b8f2d114118fe76783ae89cf0ea405041d38052099c1358205030a063414b828b01ea08f427381d28b3306a47f442dd8ed21db416e87808a833b4c66d423f842e3dc207fc5450a6609ac13381fb005208fc257818c81eb22f42a088b301ea03fa2bbce530a4103fe07f8894847f07ec014857681ff011407f8867047e1664012863f005a363a31fccfd00ee041c2fb8bdb11e917de0fd81a08b3308fc2fb8599005e215a2ccccfd04d209b42cc80768bef03fc457423f8d76219c31f80ff81fe17dc4438127847e049a366c0250a7d17de084826b04da17dc012801b005a01dc67e86bb8d52361446a45f791aa3be442b455f99fa1aa46d0435399fa049e3548d8481ff0a5414c80b7024e219c07f9003117103fe2af81090de103d64598541117a0a5414c826904ce17dc07a80b7024e1b34431810901fe1be410085c1062a0c3c069833906a6224423881450c8e33f435d46f990f60b2c37840ff821202dc44380d901fe1cb2378c2690e791b3601188b6847f33f467c823e81eb17dc459854101e91aee03d8ebf044221fc1cf888e8d0307ac50645fd83fa068207ac5fd04d209b44338895115e06dc06980f501a2231408381eb00ca188467e8ebf00f62324110839f11d517f643386d311a917de2a088b3117a080c7a988570bee17f446a863f8a7a22ba2fec5fd004209ac133889502123e040d18185117117f601488b88bef17dc4578ef9112917de134826d112a3bbc2ccc10701a115de0df8db4834306f40d0455f859623122a0c8bd07520e841f488c88a7f09ac1368e248a7b03cc0db453981ea06da29bc20b00e114be67c8fe08207040c54042d98c423c42125c0e50495077616c81dc8a4b1ba43588f5889c719c482744dd98da34940008b4b0dc106660cc848f033a062225cc5f70d761aba22cc1ed08b112de6b59024865f03cc75980110196033c1978e2a87270e4c346413b9ec204ea22cc46b0b4a318c1d5444b8bfe270a221c1bb186d09d615c827482e705cc31244078c1a3ad21f4c01307bb0dd41c443db8b3610921acc1f91ad90c260118f0e85ef17fc4c5409b813640da163c5b70a110afe00989c0854f3af481b41bb9a3e39040dd42878b3e234212bc00b03c1092e2d28424846f097c35e8ed4845313b428c86ef0de2195c34a8e5d1d69062e0008e7282a3109c28640bf9cf6026e34a81508127024c1ef409187b2042c221840901ae1b2c366863b0d2a217c05f401381223c74009823681233804009c0131e3a024400987b7004a3f8c6f683a503162df45bc8b4716ee25445b840138122026c750803d0b32004c114886b10ce33ea114c1bd1d4208a42924091873602420cfc6ef0de21a1c34a83710002381a048c091033e3c745ba419f81223c740cf8b5908de0eac354824b074a2de2125c4ed02ae09845bb8fdf168d08b631f80bc833f3c740c58b7c8123004c52a822d00260244525846f1d8208541d586b10dea277c25c86ad0d6a1aa434886ab0d0e004c5268ea1013e06f41c18a5302820f6473983fb000215dc0cf83708123004c52681bd01223a8211bc3a70026297a116c18b002629720c5c39b03163b020dcc4f504c106860138db483173d4c0099057149905ce344837282bb0bdc08280ca82470f3452b41038b9e2a1204dca4d00270e6c760818f0026026c081835116fa07e470c4103831e004c0818e3112d6008c03382a91a99040e009803d013616640c781031d42009c0de80ab07420e1c09181e31b6a1be411481b903d6253a091c09b0cbe004c0c783a717aa063c0098023007a2d4c5cf80db059616fc184806700160854310808319f2157a081c01304ad02b608c815c8027004c760409d9b36020612f86a88027026c82b8ea91b7e415c5ba809b1d52415c0e5803d0b32004c05680ab00ae149411482bf05a2072c2928229015600f42cc80231b1e33ec49285370a7212540b9837100361a3c0458da703161d9a009c09b1d52415c00980810452072c01e805d00223aa41c190570b320e9408c81230a82165c29f852d0a1a141c1ed827f0496138c04e82c7057d0206011805f16e2068404081028343068403386230d561162081ce151c2611fc08141a181b62d1a096c35d08fe059a08fc68101b6039c5a74013839600f402e801301360e941c185990106172412c811f02320d5c0a983df025a08b415381a109be) (ReplayFast.packedGroup 6 0x47c0458277036602ca045cd4305723a0415b827b11ce1dd415c808b023e0a6c1af815b11ce0fbc3b8427b856e0ae4045811f05360d7c0ad834d06c217740a784190836154416f858d0a621c5438787070cee09ec2b182cd063a0fbc3e990310fb50c7604582b9023e0a6c1af814f0e8d0b3618e82cc88330ae4045811f05360d7c0ad879b086e0ade724878b0572022c08f829b06be056c7248785069a0ae4045811f05360d842ee835f029e239c7248419056e1f64408831d01720b7c2c68d630cf21c5c13d854b0a610ade1a684190572022c08f829b06c217741af814f11ce39242a682b70ace136c13d8563104d159e2ee84190a9a159c38286d50ede14c616f85a8856f1f443f0831d01720b7c2c682b70b510d367f8808b023e0ae414d835f02aa056c724834d0e61020e01e8082869b14c4397411f823e022c724834d06ca056c0aa872f1cd63e4a298c3ef0e690d3615c82670a620a7c1a680b08e9711542288c1c823f0ae4419811e8e8308643f6441788ae363213ac45111a1047e06985310652239c06680d304ea09dc471811e864b034c1928416887f2e5c06f8b4c886f0fbc3d54435887e10dc3a584350e8110e65d18b9b08ba2e5a21bc43708721e52298c2b911de34da0bbc2b91065022e15c80b311ea0ae413d85310116158c13b805700a602c41a487e902ee006a47ac2b90162239c0a78155019920ce0ad80b082df05bc0c4411f823e20cc528479d94da2e5a21fc79d0f1a10fc3a145718ae20cac69b48ef8a5609ea419c11f1492037c52b47e98572099c13d80b30a5633ec0b7902a89b313643f48832864b106c20c878485a30c9416848e785720c9413d852d05a1105620b8731082a1cba20bc7370f16105c3cd41f791ce07c40fb8c9c91cf2a340f98aba91c700a403548df875e3b9437e4271821e11541fe827091bb35e4000889491af00dc794460b8042182c6cb45818b02349c2aa850691a33b3c1d8435382120d4c03b48a1821e3ae2418c5b71dce10bc1e388a08fcf11ac7708d848f3318ec32b87988f0308843c0476788b610240858d110ece1b2c0038df08fcb304c4688c46884b0f347d4842489b3136426ac7e509aa1f9a26cc4db09b220c2468c49b182922de14d828d039d22ce0008d789043354431188211dfd22a678b8ebe9143034c6a8489f88ae3bd244dc0d5113522760008fc691371c0c3108f969087007c70e40178062005a410c8430c410f061e080ce856f20846b14279856e09e244cc037112b3a54447cef31f1d221e0d48b7a90ff04cc49642d588d60b5243bc1f91f4121be23b8f3282c303dc0b040ff9a6603fa431c1fd1c89217e016891290af03d44b7437b8212119c1e684031b823d1c1bd86bc90871a44717483f88f22e6a41cc0011d15206669982328ff3086c79647f7875e3ba46fa47e39c2e21bc3174115864204523e1cfc700023cb23d7c59f0b4a2e8a3c1c1f11e691e067f98dfb0eff12ec4ef477b802601123b6c1f518e90596193833302c91c363c188190e1a179c3d74173804605cc03344b7896e18c23b4c6250d1238323b3ce731c7a3b1a3afc457075a3b94391475d80423f320e3c1f5042e071a3adc20b1f0d1cf603f85068e7733f468a40618046100c338862100c119fe3108cfd1c2e19fa396c4ed121904fe6ad8021005e04fa38dc0f11fed19ae0848ebe8c87004c03a427187b238fc37e40e984e203a4321866a8e1b177c3c0417f82fe1e72385c2a11dd50f0e0f78a0c80c3037403040978786025c04547018c8219746e6462b9e4e3eca186c02d002a03d2117c0051a1d03d647180f5061a231447180f5045e07ac178822e8c3f07ac76c430d845e008c016830d01a618aa186c26904ce0c32117c22f0e150c361a88201061908be24a8867005a080c7a98f0b0e0208bc1b886850d1e1a2467e861f0d5a1c341d2893b11291c3646a83b311b11c2e285820310cd0476134826d02391c067a988568df307f40df84a9030d14e60d48fea831b3bcc75840f5831a03d429c885707ce23222dcc0f71f7d14e61d088570a7222ac13589488a7f3bcc7454539875e1aa467e86df112912be1d78ef31c2d0d9e0f38a0c831b0e7c0c6426b805e3ffa117c02110ad063646480f507ce215a07ac8e304d60074013818d01ea018c31186ab1af2366c6f788d511de08bc46c418d831a219a135c26b0b722252135c8e3031a14fc13580231e8a22f2135c877047e21fa119c01301410586134826703fe05820dbc0eb1b65061611d825082c30d44186411d823a034207ac1e7124100b607a823d02c20ea4050802d01ea06140db821710c506de0b080f50466226c45481f504d61aac31180651eae034c0db889884d708cc6d0889a846703d410b818483a71aac354862319fa1c2a0c2c0f5047a0a5c14a82310ec905860b086230d561c0445980f503a606141d88471043226120c2c0f5047a0a54145836702c2188c35586290cce12bc0c288b304d2099c30486f9127a1704103830e83a708cc0b0c26b095e061445980f5047a01940b080d301aa14e40e9820711e908ce3808233116603d431186ab0eca1c346c2821912f91c3607a88b3030a12bc11987010c461aac7c7870d08ea22cc23787968e1b260410c87ed040e24d2380c3a701ea12bc1198701030a1d5c103889c8e03085c3b246f98762))) (q (q (ReplayFast.packedGroup 6 0x8e2302c3550c091c3e087807a8e0f11444544705879a2dda375c0210fed020604083b28db306347ac46d581ae2d42366c0370a611b0e5cb8d7314a11abe07885368d1f32ec6728ce319362cec55c81f50cff086c0118e788cf30b2c5f7467783e62da2336c1eb170518f610c8221162d18660f28a0a8a4f038c29345f78026271a252c02306e1124e25284928bd7007c33f437b81b20dea2dfc1eb0b7d17a62fe87128b93263c35845c5851e34b22d4c1e70046085c73c459390421a82185c1a90615163607b806a8b0f0a446ae45758d5233f42b8c22100f5159e1e883c48123116c04844a79eee345a136c26d0112129a1f9c02f07e5158e2548a5a8ab7009c2548fd68a8f0ff42a344d587fa13522a8c3fd08a61b0a2a5c1e7170d151e22986c68a8b2e8c0f88b928a6701d458d453187fa388a0bcc1f502f2086c0008592888b18fc57e4293983e118c60e428b83ce2e220dac28d051e0a2c149829103690d7e7d3869e860339b422242bd82aa36aa127c2bd049e0d7a074c2c30a1102e605c80e8856b0ad418083608a4f039452841db83fe38ea0e3c1f5042e071c27780050002076c67a8e8a8a27100c5f844d588a60f3436144cd80461da47d844b580463ec2248c82b105a17b440a448f88ae35bc7d8408b878e022a21bc1631b0604c609880b2886b3e6c310442d802a2e7a212c6ab03c60d8a20dc291051a04ba20cc3750976123c41a4415804241621f7c39109f90f8e01185c12026141c0f1849086530ca409743e187fa3c1a1eacda31e4210821e7c3a317350dce0fa86b70dc21bac67e8da71a2a00047d8427b8dbe18d437a84f5044209ec28c4095812a0eba1a6c8451e950d1e7bb8ebe865b1ab47c5432586c61aaa190c47510610c760d48ffa845312ec10c822885cf0ff471382e708390c362d28d5b079a2532185c02f0f7218b468a417784361b8437586e902ee1a9433486b10dfe09142f483b0860b13bc0f68dbc86071bd46fe422f83ce08bc7d542f3879a33c43478da700463eac5ad42c1804603742018f4685770e8c24242b98582160a14cc55b1ccd09f62ad82bb04f90a5e6a2850c852b03f46aa41a181fa3efa0c1c391089e3d8a0b7c3d90722115c0b786cf0882144c6a78ee506ed05be3578d4e812f1714286405980b2025c433405980b222f402a816180ea134c7eb405987360162045c49502dd016602c808a823b13d43534059917a016445e818f10cd03fe27686a6812f22f402cc0ff1171015645e8297052a004c08e851100aa08ec02c81610bfa068404b885703c607e40c1802d061a172415c418380aa22f40b085fd10ae016408e8013114a0f0c441416180aa058407a892e82c322f400984f9008a219c02cc055023a144445e80130a8a14cc14b85f71ea61b3425a84d11c76078c02c8183125d016614a8511052e004c11d85330516072c27585850b9200b4497405582c2016402a8d8e82c304742888385099a1514299816109660a2c2c384d916f505861c28096823b047407a8161119909a6269807482c30e5c134411d84d20e5c1348303117a047400a8867117a00940b08d99119a235445788c501be0bca134c269060a22f414c8867002a022a14cc0251b321b34299854707aa0a641f08527103e0c2c46c431b8b4a1092185c3d911910c161cc88ea84d300b4182826912d20e544ae4269860a2324016830504d20e5444186cd12a909a6182802d04d225d41cf8954812f22f42fe81bd012d09a618588bd0532004c14a812f04d209b406883991156226c482430b860a217c1ca890e860b0c1442f8399123d0c1646c802d1d7622f400988a5073222aa181c02d11990bce20180f50c7a2312166c69d1c4109ee01086df0c5e18c43438d6b04f60dc215cc87b0c3222420c1c6cd11b603d424d86b70dc21a440c18ff312550a6e0118c6c84f7135c3dc418389ba228a0bcc21b1ff905de27686e10d4a1014375866919fa086c37f8d1500f60914156831b1eda10f4337858f0e39053e01b873a812f009c36c408b81ea233202dc4d50ea1015e01783af1e5a1fdc7f486a903220abc67e81ab00ee193c029c321011a19b200dcfd302ee022c1818305085e0f44045805700b605dc76682b91a6a05e40c1814f06060bcc02987890f2e0f8c1f787930036033404b427798421d2c60f426783d21d020b7c0231ab20dca02bcfd301160c0402b8f6f0aca09ec15c8267023e02c41a383cf19f5047e013830a80d3009403440c986520c9c041405b8ab6022c15c805a80af022c15c80570ab6016e192858480af015c04583010ead015e7e9805b02ee032413d811f01160c04181805700d205bc64b81ef151505be15c82cc8193022c18183050535016e15c80b301163b341a3814f02b60cb4180830305e60c1402d8057063a21140b780c90ae209dc69b431d81160c04766900502b609ec08f8303060a0c7414d876d14fd0cb604582b9064b0d54058431d8eaa1d641f7875284f705dc7e9808b06060c142168f6f0602009c13d830b836605ba13dc08b06060c1417982670ae23b340a7834719f60d543298277865a15bc2ba84351202260c13d8276859b022c1a880b0856f0c2c5b0429b864a105213dc27b053602e439885eb0e6d0a6e3bb85eb0ee109ee3a185eb0e9109de39a877501721d1a08fc08b060a0c04284408b8572) (ReplayFast.packedGroup 6 0x11d2210c44b0842295a2a0c3a907d10fbe2d283ef0a8110860ee83a9103210842ff89d088430ea440c81dd08de17fc6d084750d561ac482b84a91b46199c21087d90e3627144ea8855138d108674480d3072240e42cd842109ea289a3ecc9bf1dae2732225ca4d037306e40ee844b074600dc44a8b788fa718ec32b80c08f3317fc4e9477780262b423b1c0a115c1112e1d38ad085e7035c17941b9889606e22afc7631b41112e5bf840b0895015e25384ed075e1ac437a84050042003402b444b875213e423a8ad0837306e45be436b8abe345a0dcc36b0372112c5bf84a716de3d4c4e147639de619aa0dcc1b916f911d61f480a082d7117c0b543798ede2e4c19f8b82865b0a5419687da837307740dc877708ea368435586a90d0e1a441bc8371092a396a1bcc00106f20f645bc4475840611d41d28b11046a2c1423782190ec51dde16384951b421aac3438371003a01b20dcc1dd08961e64101877703723f7c4e147999c76270a225c5ff03b9093e064824e83731e641d686ab0d621aa435986870cce19343ed844b18ae314c0dc8bdc88971e643e987d908962fb23ecc3410fb11f6e2e0820b0eb6007417d47d98fb225e413084f518b91f665f584bf17bd1f4e4fd8c7918f638ec10c81e30c111e66238845f18f5112e63e87fd17450dae1b58a4d16fa07745bb844b0f321f443e94305860a36123e9c03706a611ac6c286ab1b462d1c5b787530f362dc23e8c1dd0f5711ac468479b879a092a3ccc3a904662b423a9c1ff01e201a2179c66b02120bca2a0c5a51b3913de68b821b0a810f3e10c8eb6814b13dc34e404b8062008400b8fb3009602941b8436b86d60f3c3a081dd00263d4c3a980131ea636143548cfd15063ac4519471d831a36121e7c36b03ba1c747a98013147a00dc1e78ab70f1706346d0471d83ba17fc4e643db8bfe26d21e7c3a70f1628f21b5c71d07b629341d4836b062a0e221b5c1dd1b0a1aa434886ab0d0e368c2358d79079a00041b68e7306d603941e743db87b61c723c5c89507462ac21edc1dd1b420e9c1ed8b888e3b112c38e831514991c760ee871d16de361435486911af200047398b7f16f2129c3bbc3a515a11c760ee8b891b421ac4333871d18ed112e22581dc8edf0cec6ee4759806e22541d18cd48ea728cc01b889507462a021edc6a919fa393456d436b892a0dac1ed85068e972154583471d90aa316a35dcfed0489184e0fc8dd08b3b00dc2ce41dd83ba287c30942f38f3218ba176c23b0542006c7ed41dd92620ea430981dd0e3a184c0ee82ed0046080417942bf85aa31020eecb6903ba0bb430982bf050717043a581e305061aea3a5c3630d560eb42268e6e8dfb1aac117c6230cae08ba176c61305da1bf238ec9ef04660112176c2ed0c861c0626983a9070d0bb649882ed05e11bf60118f450cef2e0c337c1eb05e10afe0118f45057e307a309c1dd1495167611084f51c0915ee0f2821909ea397a08fc1bd002607f42548f0304aa047c68343bb879a0db2179ce4b20b10afe1798a6a83bb1cdc5af83bb0ea607743bb8db301fa13e415f8fdf168a0b2c6898b5a857f1e6c5c141dd87761d4c6d980fd1fbe2d1401282bf03ba15ec56743eb87d6398a2bdc06d03c60e8c5ae8b5b16ca13fe10b81d883bb0eec3a98db301fa07743a543bb8ea60eec71d81fb16b10eee1dd877709fe1eac60d44ff96b61dbc1ddcd3318162d6c30984f90e960afc3c58701183d087620584ef03da00dc1d78f2d0d561aa410e8d671c3e1a4427f85011a363d6c37e8499093e15ec2ce83ba88173ddc75841d9859610240898e7f0c5e18ec32b81d9018904460f284f5043618643068d210cae18d433986610dde3ae468a8e7f08160914156851b022219bc19e871c865b1a2419641dd847e0afc3ac8b010fa219dc0ee8afe8fa32c041d786ab0cae1d640128619168a2bc410490008edf1dbc3c5c78b0eed1eae31f8c2e8f3718fc5cf43058d56359c18246138eee2d7c1d186130f360ecc6c683ac8f37398435447958d561aa432b8cfd1a2a0024427478b9c9a33f43548f588e031c046164777857e2b3a3bac4631f391dc638186a88edf0afc57c863f18791c1e08987068edb13d410c81e500174034201800b1c351da610b8e4d0c5e18ec32b8fe103b3002c0ec475995ea129c614470195f2129c61f42bf92620afc38045258a4a0c123aace1f1ec91c061d387008ea724c44e0470187521c0427c80a08ea30f342318f468e0324c43a883a90e0220646d980fd1fbe2d145b58b5b012a1864604475192620ea438088190ea2303c27a813b074a3042380c9ef1a66279a0eec21909da0ebc1f686ab1ace195c0ee85ca839307246a3411d89ea100c165870102391d4660b8d3318951d2e6128d33180d184e3af8c3a8ae715cc309474983fe3e1a3a3c60715e91d061d483888e6f3c745ac440f80423ac410f862f081e0eb239ad0590afa0ebc465862b1fd2122c2a986ad032635ac78c82af2099181e27781ed09fd092619e824889270ebc7678af8881f1a1c2078e70843f00bc35486ad19fa35ac03c80770f7237d410f821d011a37ca108c4f5043208446fe426589260832131c26304ca181a398c5b70e5f39bc0f18ede8e2f32b42278cae8e2b3bcc45047139dc6367a16dc7730e660b6c3b5433186620e8c69d42398b8a)) (q (ReplayFast.packedGroup 6 0x13bc09d84f2812b2ddc1a9809500ae017c1ba834703ba03346c28ad1002609ca1a9c09506a6015c1ba83ef036e07746c286ab0cae2b4471d83a703c62dfc79480091a1e2dba1f7c05706ea0fbc3db81dd1b0a09ce13989c287df232c4d6435380ae017c1ba80cd0f6e025456843478f6e2b4204ac05f06ea025406681dd006e3ca401b88950ed10bce1d786ab0d0e0d4a0dcc40b1721025604a8b77008e0fba04ac057036e0fbc4e6405780ae3c7404a405780ae2d1a04ac057012a2d2202bc0570abe015c0dc809501862dbc8018b8305e613e4175c3a905d5015e061837503ba03e404a8411006e015c794834702261da471b8ec48823030c07c81b909f202541d482eb1c6e2b441d285c716f10bae0508ad280af030c1ba81dd01f237b402b8d991c6e00744e1841116f211dc4378df7078e0a9202bc0c306ea07746f681b9012a2714175805717210bae1ba81dd0a22030c6f68095138a104476241b983720bac2afc3750266017c78e844a85d706e4099837500be112c04a83a905d634cc13742eb8abe06e2137c0a1163906e6061837503ba37b43a0416b9e16274a04ac16b075e1aa467e86b10cce1aac33d86571ace025406181b904de05ac11e87ec84df400c014837503ba08f433582eb06761d8406b81a303e609ba175c4f90752028456a426f92060b2c24a8f4104de0baa408c0fd1b6505ae0dc816b1a662d4a0dcc095037115ee25d857a82d7204404a837503ba030c0dc9003047a0ea440f8ad502d622ec56e821907462b8a40fcd33014106e61ba805f037120461ba809503ba19ac67e86a90c5e195c31d80370186017c225900301823e3c3fc8b9b07462e82060c1e501811da65bf83a316f102561f380950ed213e40618ded047a0ea4050863f13511da604a8b53018603e47448095168d17de1ba838a812b030c04a80291b31025611e83a90bee02842fb85b9074e2dc45bf80950c3117de11f8ad08b3b12ec2ce453d992e14de6998c5089f717dc4d8410181ee14da061c4fb0202017c1ba80c3019a07741d48b4f11960ebc4e686a9103233f43358ada89f7040478e84fa86a7126c1a9836c89f70dd406183a9020207746c284fb0d56368c2358769103214f4566476980be0dd406180cd03ba361413986ab1b463d7c4df44fb9b0a1aa467e81271a02085c5a4410196ee017c1ba80c3019a07741d48d8504e62d1c4e18127004a2b441199049020201aa061c7691e3a13ec06184f9075202843ac8ada8ed32ddc27dc0c309f61da478e87ed89f20ea40508b490c7e2b323b4c0c308060ebc3558da30d0e0b3c76b44fba07613ec3b48b468f371ddc4e14769938600944a98fe316e113ee3b484fb168d1da627c83a90e0f028456844fb9c16100c01b87071c463b12279c3a31715030e27987f7018513ce0618d3316a6052c5cf82a909e5030e5bb903b06ea030c0c583a9071200947a98fe305522e7c5f484f38806037c3ba43eb806e0faa0c5cbc31ea62732061c0c3138a2d24012818b09e62e220c5cb8903162e2a061c9c3018613ec1d28769159913ee5a7818b16a1030e0618b77074a2b445be80250b7201b40f184fb16e1030e3cd8bc3177e16e422b84090c2236cc5cc83ad000e034c16580c28f37062c5bc44f3971e16e40368b8303c604742794769894e0e8c5aa44fb85961da2208cf771f11030608482cb01ae03021f7d03b13850f6e24d83ee87771fb457143539ace0d4a1b5c05f06ea03340ee836b1b0a09cc4e9436b91960ea40508a05136a18fc512435389de415470f430589360eea0c5c18b07650bde05089ae859f118c1e684fa823b037c08e42bb894e2f52066c1dd019a0dac1d4846b05761e5a016c44b03ba0dac01682f6819b112c1b58a57005b3c741ed81dd08220c14235802d009723445c6402d805a012c7ac86a919fa3afc08386ab1b4611ac468803706a603343cd8b82819b07143888205169203c446080cd01960b3c044885d10891e6631f8b82809711ac2888d850d561aa435686870d2235ac767804b13890c1678e83db03ba3614355841109f213bc1828ed70db30ea405086d887b710441ed8f1d0eb318fc5c442f383da0bca2ffc0211fd50f6e0ee85ff07b51c760098ada8bff0ea440c8ada87b70e9c1ed4411882234cc5e744218d5233f438e44119f8a077421084110f323f146c286a919fa340410a85ff0e3b39345c745ff838a207a208c4110eb110861d38adf1f8a2b82208cfc517850dae22581dd08420dac2088a310bfe1c7452f45ff88162ada208c1dd08222b7c2ff846b10422f422ffc40b19bd10460ee8411102211ac2ff8821831a0ec22ffc411102217fc0e28d850d5233f468082151c9a2e4440fc1fb04a917fe2ff89d4902310442058bc488232b6c2358ae311e60ec43558da30fb210442358acd0ea61e6c56a441188d60ec43558ad30cae359c1e78e1f10b20014208857c8fb340ec4d346d98fd22b321b5c421089607743ec836b15662b0c38e8a4086d70dac5638ab50db2290a1b5c1dd20ae0dac6c286a919fa28c47588e4d15250dae55b8a3d06d62a2a3fbcd3317851f663ec81dd1a662f546c286a919fa3ac457047ed959a21543f4c71b15a91f8642a8aea8fb307746998ce10f162ce2210c1dd0842112c1d287d914b236140c5c6a90d22062c6bc47db90aa2e6a3ecc3a91a66) (ReplayFast.packedGroup 6 0x9fc2b285bd08610c0e0878d4085ef16f42d78d771d250b9e06d8b4c8117141c0458428856f15e43c9428b878e1b42141c28d0bad025e2fb8283032a005c145809716e90a2e00b828b03fa2dd2145c017056e392c7464283802e2dd400b8d3314a908fe07b8e86832b065400b8b8683af113c1734195832a075c2d4818c83af34cc00b8b74832b0e9c1cc801715b1063600b8a548063271c07389cc802f0f9c00b402d874e011200bc1d7002e0ebc0c6802d066a008c1d7857d205e1aa42a98cfd0d2234047ad819503de0d0a00bc02d03ae01cc00b80450062376411f8a0883af00b4018801703ae00b40c7803113a5075e01183a905160a0a00bc01703ad0a2e72b82f6850702844dc41d7806200b47d689c4837306f41ad4031805a00c40c781b9006200b40f78334837300c427c802d0752008c0508e5715a500c601681b90ef606e40188b8e837306e414581d7002600b4141864311ae2384178428b8606075e0dc828b002600b432188d703ae2b6a145c02d06120a2c1784309a08a00b20ebc8b31e5106e60dc802d0026011400bc0171cca1254817802c83a7085c0e941b983ae0c240dc802d050608fc33b430983ae0ea41818308868f07c41784303805a0a0c018867683af0c0c11f8b89005a164c01183af1ee20bc42be86a90826075c3384303860600c45c84309806209ba181c3a7005a0bc401181e707b50b3e0f38de480630ebc35586230061069e6e78d7a80630974016c303005a1e2c01840cd931640dc52c402d805a28c42a083a908ea069c18180cd075e1ac43338031005a293c42a8a50819b005c25481ad0199069e1d786b10dea069c01682cf14b50c0e0d38346859f297c6818a4e834f0e8c018802d034e00dc44a8a588563126c30342638bba122210ec3791bad06b610382fe819b0dd401881330e020332018c0310ebe06b204bc1fd0bd206f429585351df6176404b4031806200b41df41ad8062069e01683ba80d311442d64031805a297c018854108161082018c031005a139c0d6405780120f3a018c34700d2069c018801720ae108400b84a9094e3ac467e86a91b36396c5c94031834e01a427c8057006208f40108734806301a40d38057006200b4269821d0ff22a2c43a8879081d0876016903b1479015e00b821d023e015a10ec02d035b108401b87f9149d069e1d48375070d01a61f3806881530f1404c809380223e42034c4f906ea077400b802d034e158c03483a5007a02a40e28e35013e024c52c802d14be353c35486ad0d221ad41ec861108ae0fe41fd874d0f1e0ddc01d8553056212f425086510359050627a88fe81530e94054802d06ea2b0c1b58ab880d302a401689a300d200b400b899f20ae264c10c856308ae05bc1da8e5b0d620c0c4d240a9805a050401680a9005a295a0d3c3750e0104562c48dfe80d30e944ce4017802e01a2052c401014902a610e8a5e8147403c527409b9346004c522401787ae0b3c2af83091bce0374789801f0062026c2318f59002e1aa405480a319fa098c6e4862b1ee23afc0d3856b02290c26167801f07ae166476d856d01360c2431c83a318e60a140f58b9a8c730e8c629430986ea0b3c1eb8f2b1db615b418481dd013631dc63c89670b4d15b6167801f1dfa342c5be455f859e0f5c795855f07460b3c1eb8f2b0abe026c1d38b0c8abf2c4404d83a518f10b3e2af83a3059d157e5bc875f0abd0b3e1eb82cf0abf1e6c7d68b6e89e7036c5cd44c3892a12921ebc3d700d1112e6bc899a884300b451843d787ae190c1d483dc8823004474943f5961a004c4fd43ef84023d321ebc3d716dd0f6e6bc8b1887af3eb403443d588fe18e21dfc3a314b10eee1d38a30872335e455b40e388d6038c047436b87b2115c1b58ac50b9e1e441eb87a886d711fc2db878d077e10a21a3c02d14bd08760b7813a80d300b45264057931600b6016806900ae00a410e42cf806e3ca45bf4057859e00b40798056859f017c1ba844b00d200b402b82bb9b3200447a88e2c843b07ec800805680d300b402b8fdf005a015c07988e300d2015c02f837508961edc10e42738af62e7a10ec3e7134d01a611f802d00ae03cc0348e8916dd082600c84c2837310841d7406983722e3c0dc82bb00d206e41d18375005a37b40ee8899179506e60dc83a3005a01a41ba8ded03ba00dc44a80c38c7e2e2a04ac6db1d2501a6016805701e6238c1f389c2805b01a401687f7012901a6016806904121c7402f8375012a030c03480b7019a134c1d4838a8413017c1ba8095018601a405b80cd005a237c2b683f5139a234c3a9821d173102de0758e3680d313e41d480a1005a2b6c3ac802d812a00a43e08069005a025402f83a906ea030c05b881904e60774066846b1b0a1aac35886a90cce33f434882cf15c22b4c1048e8901a60eec1d18add07fa0f52167cd2f1fe639347624273818606dc016406980be0dd403482f3019901a604a802d0296030c3db834701d601a40f1814b0f3216941d786ab1b46359c343850107220b3a016c0951e3a09cc01680951a660daa139c095018603ac744802d2076274a016c09500be0dd4139802d01860fbc05b837503ba36143558d671b4613e436c846b07b50fbe31f88cb138909ce06187b70fb209cc0dcc63f037109ce31f827286a70ff422886e307650d1e2928ad484e7))))) (q (q (q (ReplayFast.packedGroup 6 0x65c0e28d0d1cd6177a0cbcd090589065601384a90a0a0b0c3e386fb032d026604485e30b8200fc007823501322e4c25e809302f62b2c6f78cea813302242f185c1001e351404c81e3032a350c17c85fb01a2109c16d8438832b02641c780890bc6170401f800f046a35142978299032a02ac0e18d0c832b003c0448d45007e14bc2b781e30952178c2e08b83032a099417b82d31f0902661c784a90112178c2e0800f1a8a02646a182f90bda034421382db17361ea42e78ba0813317b42974093955e334c1b38b32807f0224007803f0df2024c6a181fd095217040df84ab0481024e044803f03fa06fc37c800f1a86094c09c8099011207f401f84a90df2350c04981bf108a128c25584d30b6209b42f485ed09d613141be85670a9109b600b8269155d024e01f81fd0952003c0448d450bda05fa01fc1fd0a16156c0fe800f007e07f4049403f871e0d240de803f1d5e0952120c253027241820d9c5c10b5e0b4c0d9859683ab1d943ab81d50ee500fe1a48357007d05c66a281708463342414087c6841333242298cce82ff1194241817e832b082400b819484132a1c58a8a0d191106565448c93141a2c5a0bdc2190ec9056e0ca8cb0811315dc04440ab8e9e1df412087648113178c04480f91d1102261c380890bc614341c78043004e02ac02e815502b610ba055c17b0a0d022604480ab17463e0c007850d03c605360a68b9305e22b2c5238795075d02ae055852a83670a7c13641979b9607020cacaad0b522cc201fc1bd007d05c624180d0829b334c5998a0d155d02ae69385068153086c3b240978a76174c146852d0b05024e256838e8113081c286403f815600fa007c3a7074602242c983e70952141c0d98e5b0656065c1f385930952022428590570366396c283839f09f2025c2f085bd0b5e1c441188549035a0d940ca8fc503c617dc01382a3078e02a41b082b50522003c04983df02e103463cb87a50bca1ea2044c3a30506164c1f38fc5095206cc2c08e47073e025c17c814d09f2178411885b30e2216ac2a482bf011203441df8208829b16040d982f90506164c1f38fc50952391c1cf809706ca17dc0e282bf1a86024c068814d0411065e0cb84e10a410cae19585d6857703ac15d422983d208a21f5cd270ac90f162888418877f05346e942a3903a1552141c1b307ce164c4318d430df108c6151857283670e8c04b839f07ce164c2fb8fc5077e415c25481ad0366396c0e284a30e2213e42f0823109d60a0c17b851f07890a0e0d681b305061552054c29d051a0f7c05443c58a5e32cc61883eb09bd0a0e7bd86230d562e946f783c484630f9c2c984a90a0e396c82b823105063a0a15fc1b3057e15540e88cad08ae32d22aac1b30aa90afe0d985551ef635cc3108caf16422fdc15f87028aab16b454a44df996635cc55143bf8b260f9c04b839f1f8a0efc2cc42318aaa1614147828d0462137c29045ad953a28e42d68a86877f0f9c2c98097073e17dc7e283be886b3dec01784348ae70a7c11885728bef0e7c1c445818b02164a2f6ce6b1a1a070c0c345e980ea2a8a2f3c3fd0046114407386c68b332e14529859905de20722f1c48308ca1e5a162c0270df61f1c00782c500b9178607a89548bbf003c0e045d583ba30aa0b8c1711d4916b627f8a628b33079c52941b38b322e0c0f38a948037009c150828f03663f6c00d803e85bb0cf416e459983ca07ac5434593873e0e1a2c0c3e70aef12a4283443988721b0a16ac8010bc2200a0bec2d502f915b61818aed15ed02ae055801b1fb633ea2b2c6fb099e061a2b1c0210046262a2afcd090a5d0b5616a855f17690b5623882d508ba30ea2afc453176509de13b845f1b5115063d287a90bbe1e9a29ac82f105a178c40a417d82fa2ef2297c77d0f4a179c3d4452b8f4e1e942f6877c89cf008c36344c388d211741788ab0897b2e4c0f28ba2866b008c2ea42bf972e2fec19a8aa482fb05f415f44a78042085c01787b9094318b403c447583ca13fa113cf8f1eea089a1d9c0210a7101a603483b2885303944e0442188d6195215bc10f01c20ada20fc0c5000e01f2209caa90af22aba207c6490c8e18ec67e8f668817001c67f4401883640621fdc2170e1d0fae238845f197d074e1da81e703a50f9e1cf809716e50f7601182f1118641621edc0e7011d0f5e62681f118b10f3e261850a878b366c65f420d841a14221dfc4d30c86294a1ddc0df06d509b6136837486d7100c1e684630ea20dac20f40698d56368c034437581de38b2104ce930a0d0656077819504123a4a17bc1ad032b03bc17b8506812f025c0ca8f5307b906365da82271699025e04b818c81b701cc03a4097832a036c142809709a60e9c03a40db802e29541ba80db012e005c0ca83a709a60efa1bac0db032a025c198c07304d1036e06d818c856f118442640db874e0e8c00b80db1aca2b641dd8037002e33f45b08e951769036e06d833106ea03bc73e81170746005c1ef8581176e2ed45de83d9056d0cc606d83310c42005c6b28f7a8663134c1d38195002e0efc01b80ef1cfa33f43488ebf1a02041c10a8653066215da06dc01701b62d321ddc6211ef5036e1d183a7002e2b6400b8a55002e2e5c06d8d6507762ed21dfc07514750eee1f58703000639521b5c6bd000614ba1adc3650e7d0cd606f8a6484ff) (q (ReplayFast.packedGroup 6 0x6560118f7b0d42078c06990210a1106062448294823301842ee8489023105fe19b87d682e31f7c200881a82b3003c52f415386ca0de440a411988ba1e5a076c01707422e1205cc1e31ef5020e1d081dc80ff12240b6406181062ed4041807f001e02e4076806117360cf45e68b9b0b920eba030c0831716020c03080b900fe004c78583a10716415c54040ed8b72005c1d08a9c8173020c05c83e300c3020c5da807f00c2020c07687b714b103b604180b9001e01fc041806101da41140a98c9481db03b408c85dd06a241b2030c083176a020c03080b902b22ac46998c7282b3020c03080b908d2003c5e681591a662de20acc15914cd0186041800f0b7201845588a67157a11a40acc40317fd0186041800f00c2054e01181e71f5618a431186670dea1aac0a984f504321aec1da415383a23362030c153010613d40308b7881370fd462940618106026c64a806117e1026e03f80130135054e041807f001e327c009809b18f104866a2828d05ba0604283409d847a08640b890270139031e2e785dd001e079c10880970812081c5f1409d9036171411e8219018e202a044c25f209d020e03f85dd001e022404189d88113416c044409b80fe415c6554097852e1fd2041c53b204e04840414089810e022403f800f08ba05d45bf8d33002e0e845504089801e2eec03f800f0112025c5c8800f1e16297c22e83ad1ae61aac0f18687079d025e007809719322e0c62b809b1a662a4a04dc5a30bcd025e039809702a6027404d41539e3a2dfa04ec021156e2a5c2d184d4812f117400b8d73074207ac653408981120a140078b90811301fc00780970b722a4c0118088812f16e403985dd001e08041a883ef04b6409c04b84d308461aac343809d0136356c55b409d8bba129424a855f0a11025e04b8c770612319a04bd0570742337c1848cc080ff025c03f85dd12d200fc635407f812e01fc0ac809d02a6173c31e85dd001e16e45cb833d02e2409c11c881a82e3202c18c87fe82b3025c04e815902a505360f8814c82b317740ac88a5007e2c2a0acc15906ce29f20acc03f06ce220a0a9c07f012e177402c803f189d02760438097812e177427c80f5007e2c3404e800f00fe177427c80f5007e025c63c821b046a1d9204ec07f0bba13e407a803f18a6025e04b85dd09f203d401f845d02a616e404e81710b9e117410d83b10d621bd427a851a813b01fc569807f0bba13e407a803f012e02740a98ded08ba0ec43548cfd0dbe27c204ec153012e177427c80f5007e02740ac85b908ba05c61d886b10cce2c1c19e84be82b3173c22e821b0b720ec435886a90d9233f470b8e7f02b240245f281b713f105664f981b717bd027603f85dd09f203d401f8153013a31420a9c5dd09f203d401f80d1801e2dfa04bc5dd09f203d401f80d1150201fc2ee84f901ea00fc068800f18f2025c629414d9a463dea073c82f06322052068c00f00fe177427c80f5007e03445b78a4d08ba1bf41d840d188ba315c54181d31621025e1b38b0c811335e464c407f8bba08f402c803f16ea01fc2ee800f04060a5c743823f047a016401f8b7116f211745bf85cf105e1fd40ac881b01120b9441e407f80fe177411e8059007e293203fc26900fd021e0078bba80ff003c2ee823d00b200fc04c807f18e231ac5bd85cf0af220ec2ed8589099e025a03fc269001e01fc14285dd047a016401f838f010e02e63378b9a810f11740118285010e169c6b840998ba6351439e40878b9e02e203fc5dd047a016401f808714fa021c2ee823d00b200fc63580870bba08f402c803f00fe2e5c04c8c68817302e43d4409980460262043c0870bba08f402c803f001e034407340898fea096c044881a81cf02e4540905b1505034604385dd047a016401f800f00fe02e40688b9b004631cc23483da81a3416c8228c768173177418c85d31a8a409c707852d0a56358412c407f810e08f402c85dd1d5201fa044c2e104f2203a043c089001e021c4cc8aa514762ab455383fd005e13d411082cc810f09a40434089810e134c2ee823d00b200fc007808900ea26445408a7f10e621c4010813b0afa0f2c82c408980ea2a0a043c5dd047a016401f807f01120ce405c800f010e2dec1da86ab0d621ab431186870d9235ac0688a3314f226445418a8114fe00843dc90590b9e168c26d85f081a33dec35084a503c61254284859b0be603440738c730b9e31da068cb9b0b9e3172044c23d00b2177403f803f011202e65cb89f718d629f463480210133039c2d18546811317740078089032e14aa04bc28f051a08ec12c4089801e177404b823d00b200fc04380890bba40a2044c5dd013101fe03f808906a2003c6a2817e81130d44100807f001e08c2043c45d08d231ca03fc5b9001e01fc29583190a8101fe2ed800f007e022403f81e3012e021c04cc4830a69021e11a84c3041218f440485ef05a901fe37d850900fe155c2c182b9051a0c3c04383168113003c10083510a1201fc2e98d270e1900fe699803f013202242f185c1097a2e8c007814c813306cc0448171013206540078d450386350c17c840d0266034421381530e661e943b587730f3e0b6c3a2854f055602e20d9c08902e200fc00782350a0a06cc0ea4171811202640ca800f02e1070e00780891a8a02640ca852e832f35142974195832a) (ReplayFast.packedGroup 6 0x4ec59081710baa07de0878e1f042e18bc03d417187fa317c0a58b970b4a1c5c1e684ef1e0d04ee09080a10d9a2b62095c12b024205c40508193002e2a6c228813a825705c409080a103ee07d4050817102423dec3108691099a04aa0b8c237014205c40908265147a09b622b88d084cb05c4131c157024108de0b881210327008c247417182e20e0c0c941d5846e3db20c9c121014205145548aa5093624e20b8c121014205c40ea899882e3008c7d886250d1205c46ad819284bf005c5d6425399da2b245178fe7168509064438829145908fe4688b088277005c27788d102762c8a11cc1290e8908de37f843d1d7108c600b8a52841711fc07d8355040e1644808816683672ecc0d98ad883ab28ec01781d48413393c188420788fe16ec30241f794762a6401b81d5954a14c451d417182e22a920e9c14514a9032606482bc83a3043c35f41c587fa113c2d2841c836700bc2984193838e26ca056c355015905c60e38b2c828b071c56c412b995a1c8c5964121971604845da812b028a338c0d98a28828b04ac0908bb5032602847e5817082572ed40a28121025637b40e28cd701422cf46bc8f59000214fa0e2c19302a2052c6f68017038a0e8431f82f3166905f66ba830482572ed40958fad157504ae5da812102fa40f409541c59736149465a41c380123c6a0a2c145179506ce05080210a722cf20cbc109122105165da8197014205120cbcbb512e62ed40908193814218fc59d417d9c522ae20a8c6e70ac104ae31f815082432e2c090812b176a005c0be8ce9197a028459e81931bda28a4257839f19cd064e55d80231db215f40fb8181878e16445cf417d976a0484095817d014218fc6f68b3f136e11fc0bfc17f078e3cca0bfc0210af905f65da8e2914b104865e580a1176a04840be863f166905f681d81718c7e26da0a9cd7900021fe2090c383002e04820a8c0a1147d04ae5c58bcb01422ed409581458c7e2bea095c12b070602bc39580a7139d04ae0508bb5002e32f4090c63f1649046610d89de81d31eac66c40e7890a07a43f940c7873e327a04ec485082e1e5a019c1f509da086c1b981791a2a1bfc68b8eb9055a14640c98f7900660c8c14440878c6e03fa03fc087176a031c03f85dd00c2022c04e8471032d027606380610bba121c2388796811701fc0438061001e022c6678c33154e323404cc341012f08640f3822f1b49022e03f80610bba025c238808b0912054a045c087012e022c2e08d9f0d56188c343819514b1025e030807f010e29c47d68c2080ff021c5da807f012e080c04380c7013a3d4c1428b9b067e1b5423880171b3e1acc32681450132278450b8109074226da04ccb5117523bdc1d08adc80ff021c5da8097010e01842ee8099018e01fc5cd8dd5010e031c0738a58818f021c0308b648133025c04380610132031c5cd80e901c2035c53340e997360cfc23880e714ce046451f801301d2267208cc47102121bc46cf40e9875a1acc3268dae81cf008c38940c7850a025a04cca71168a11b4011828509e6023a04bc0610bba05f424387968117021c52c80870116008c0958712811701840438a711866411461d408780c2177400781190366070c04b808701162e5c1b28379013202745dd85cf01ce2e1a04ec0f300dd02662ee8379172e1184007809903c62eec2e780e717de19e406b810b12821f4c36540998bba003c14b8bbb0b9e206a045c5dd0301021e04b81c30366118408c80610bba003c04385cf013202745cb836506f2031c073808b1511039e2ee881b0a76393c090408b83c617741bc836504c6003c04540c78bba003c14b881a813b098c0b6409980c204640d981c3012e021c2e784610bba003c063809906ca0de404e8a650216039c0bf881a813b046403081b30386025c04380c701321e742ee837903c6173c230800f0046019c31086a3128202745f74099840e29f427a8098818f021c2e785dd001e0a5c809836506f2206a04cc5cf08c207440638bee8117205c6a2808a812f070c0d98461023201842ee800f01d22e5c19f80971776173c04c800f04060a5c5cb815101e638dc6c5827f0196106c80c87cb0fde0ba44064151972e003c6e3856d025205440e940978232025c04cc3e90f61025e0078119036601840748b971776173c19f85dd03aa134c04b81fd013207140b84097972e003c14b809702e2043c0f58a3a83ab098c0ea4151852e05443e441d583aa07f403a8a7c83a715b409481d306321f520eac00f01d22e5c5dd85cf067e11842ee8297102e01d40ea8a3a83a715b409487dc81d317740078461010e173c24480e883a31024085830081d3080407441c38366118403085dd090e070c0a981b3023201842ee848703a607420eac10f08021f720e9c2030bba003c14b84611626021a0e8c1b30232070c5cb833f03a22a9407081d30026286435086270c9636c20e9caa501c22cb43508d3f056d07460e880e50b4608da0e8c461001e332455683fd01ca168c27341c380c2177424381b308c2046400780870b9e070c1058297105d070e08c81b300c2177424381d1001e021c2e7846101ce0d0464581c31511074603085dd090e06cc2308119001e080407485cf010d03a62ee80e7105e0ce46a29027092203a412941c5821e2b620e1c25f05b106ce030811916c1065e244829502a5))) (q (q (ReplayFast.packedGroup 6 0x37b41e8801705de1e2206ec00b01ba29847d68b9281bb040400580dd01020e7400b8a8700460c840b9410181020e7400582311f5a002a06ec0dd171e03740058081149e0e94569810107862e42080c39f030100ce4ad803281bb002c04080dd073a097a06ec081001603741d2863f14610376714800a800703747ec8003081500ce0198cb880172e1c0b7818d004a04040db800f1bda2ecc5cb81e5169a002c5dd418d82de06340a58b74831b05bc6f68bb3172e06dc5dc89531699053e0a7868482b7003c0ad416f82de2e1a026c3cd009905be52a808102de081c1d28ad882df0e8c040c069001e02040db8d331b6600946f680f700da078c0b78b7701a60734069818d168e2dc4005c4f50432002a0c6c18d174102fe5c58b91171a02fc5c241cd97060dac5a4418d86d62d520b7c069010234cc5ba4095802e2a82049c017175d022673d86990dea340a040c089012602041c18230810302245278ec10112024c034800f03b2020423f85b7012a2af451f87f9000235a42be40958b6e11fc4568457075a1aa467e8a5f14623a1452440818112024c034800f01022af45588153147d020603480890126003c52f808114ad024e52a808980d2003c044809501262e4c0b7847f1cfa03ec336850e82df2e2c1d08b85172205bc5c483fd09c505ce00b896c815b0e845d34095812a022403484f901ea02b4105803f18f502b603484571bde0eb40f186ab06c617042db8544812b02240c680939f5a02265c38237011201a45de80930952396a049c47f0b6e22b40078095041a2e5c24a81f105ce35a40b94089976a02245de809307422e945d983d900460f342278783039a2e5c04f80ac846f3b04044409397662d341e6844f05810226034800f0112024c5c94089970e0224105c47f0e6106563118687032902260078bbb04122cb40448b2e8413003c103c36717750766448803f1509075e7208ff283a71a6c31b8d5e810f324422f81d304dd01a60348087171d04861cf8b9080d304840438069170e2d6c22b81d701422b4c08781d91dea27120ecc13b07062e320bfc0211d2d01a60908087172605fc0348b8702ae27145c380a11a9e00847e386ab0d0e3edc1e381d908fe3cca0ecc9451286087c58c41d783022e1a034c121010e05fc5c382371bda2e245c18ded0b4a373c03441d3821e3bd20e1cdd9171906368228b888303005c5c2417f810e04840c0817f149d0606090808701422c5c54481ef1ef618840c0839f0786324a0c0c6910e4631fa0bfc1ef1bdd05d62d28352819f070c35540ab8cce1bd467e8032812b03ec23f85bb06aa081c300827d0411021e050809515c202540c080cf010e04840bf817501560c0c44f89d282eb06040bf80cf012a04840c689ef1342117c0ba418d805e22545b4417f8242021c0678095030205fc269801707aa28bc66284af19de131c67b802106e23edc2a984af0bfe1bb43d0417f82fe063451783b319d9063607c847f031a400c0148b9f00e2078c0e983af0d5233f41d98217107207642be828b13c9074e1358a2c831b090425389fc82ff0284129820b173e06340bf83b3134106361a38ac0830302540508ae10242021c06780950302115c1d886a919fa0fec5b441819bda115c1d586ab0c46097452e417f85e2008c0f881810af904be22f81d6812b033c05080870242063411f812f03a6025405581290e8a05fc057872b014e2b3a0bfc9ab021626a204ac029014202544de802109de1d541d7857d08121aac1e38aef1ace21b204ac47f02fe400c05080950b8e26a211fc12f019e06340438121014208fc00b826507062b5a132cf8f0d56359c7538ade847f37b456742398936400c1d786ab1ace1d1a0e9c12f0e0d073e22f88d08327005c11f4077860601da0c6c0cf024202840c9812f1461060e7538a40828b005c51c412f8c7e033a055c0a10155033e5dc80cf030502ae75980290155033e0a281d3010e04845ba8263200600a45cb8eb303e62d8413290410c5e18ec0c640ab9d6603cc008806f019e032c20d812f0542073c10782f5205a02aa097c12f065222dc13341d3828a021c09081d3004a028411c806a84cf0ccc05541d38142074a11cc0f30ada08e20a2cbbd028a060e0508ad8828b021c0a2812104c603e45ba8029200601c45cb81e3012a0994017802108fe085c0c1807884cb13fc4ee409581f211fc7cf88ad0b6a0252131c1c714a9060e3178ecb1e650516043812b01420512095cded14a9021e0438bc30142021c5708183024204ac04388dd16d107de00b8c6483af1c541da4183824204ac04381f704c6052c5cf845107fa0ebc7b586ab1b460f343ba818303ae1e2416f877d0f8a0b443b94263810e2df20fbc12b010e411452e41b3879a390c391412b9772021e09580a1010e04840d9826d136a008405a857c8367005c0d9838304da2c8a0d9c26d166e115c48e41718c7e2c8a09dc89d112904ae1318087976602840438121025606cc4d9412b82420ff427781e9042e386c004853081cf08d44034087976604ec050812b024205c40438265172e07dc57b8455040a039a0fbc265172e08141fe839f046a07dc1338c3884cb2b641fe81d112ee0e7c61c4087961605c41fe839f181a31c404388a082e305c45cb823781ee36ca0b8c3fd073e25dc5dd413b97660284095812107fa) (ReplayFast.packedGroup 6 0x254c4df410b9c1626fa076c3bb13c9021e018802d001a021c064c5631af10236216899481170e841034087933600545124031806200b427c800d03163ab400e8e8701d6034c0fb875080d308ec14e80b302c900c60068563089600c46f4405380ea267a016c9c5001b00b401083a90116023403480871f8e0ebc3548cfd05d600bc00685ff0dd61c847968191055e06ac32780531e2a242a034c02d011602340348b93075202841318021019203e45c78fc70afa0ebc1e386ab0d52359c67e80ed005e00342ff86eb0e423cb40c882af0356193c0298947124613bc7c4802910da23da076cb050052400c0388b8303c625c2064c02d011602340348263004203b47e383af0d561aa43118cfd021600bc00685ff0dd61c847968191055e06ac064864e82170ebc3558623075202840108d0b146903b65c98a91193a11746b983af0d5233f40f18415092a0ea41378c9d1f121c842ff8bf5020e068c1a68c548193014c6858878810f30940438c9c811b0e8c016808b011901a62ee802d0752022c03483a3011b0e741d480a1002e321c58a808d1911022e01683a90192099401680c9044a022c131821f0b6e23c407680c9025200b4010820d015e2e2c1298f950e4a2ba40858af284cb01fc5c940ed805a03b2112c3c71f6e1a2435682530759087e07c8e7c811700b406482630752087c0458b92843f087c52740c984c60324196802d044a0834057826504ce0d941bc87b484cf3b9c1e389151f6d09965ad822581f221bc73e83c71726140c7db40c98752003c131802d04ca03245498c2706422e4c2388224819309940168021074a03247e68ad28193032457942658752003c0168b9104c600b41d28967170600841328681149d099630f8a3484c740ec5c4802d87522764016422781e63acc208842e844b0ea40078d73075a078c355822386c6188c2e088490d41087e2db8731089a0eb42128d7283ff0ebc27a8ef0805b07fc1118263005a088c11281ff043e2b44014900320022b7456a82271599087e10f826383f62b4210fc449159d07fe1128223005a00840ff8fcd04063c2c10f802920022d141d4800f005e2d945b584f51d91087e7858b5883ff1d741128223005a087c0fd8b59057607fc5a3811316f1087e13180211f8e11245b288b51162115c10f426388922da2112c225002e0e7456b4225875200b4111822504c6003c064824084c700b41118263044a0e8c120c0210481098e0468225004223946c042259e1603e4437847700de38dc6bf83c703c6166c7db868d0d0e1ba411283a31622172c5874225804237da111c22304490976244859482e70b8c0b9423f89a60e3a112ca310752089400780c914bd08961128231073e297a112c08d14b9088e03a84d307520e3a0ffcef51f320974390408d89da0ebc35886f5080a1aa467e80211f8e00bc2ff86eb001a3cb4390808d055e08941118644815b07b451b402da07602b401640f783fe03dc037402d804235e4131802d15b60ea40078bc3005e00847e38b7703f62f040df8255042a3cb2016c3a904ca003c0168265074e099c81d83a904ca003c0108889110a28f455a8fc7047e087e10f83ac84cf0e8c132c263207602b600b80ac84c7098c81d8bc484c700842be80c9016909761f882a50c5d094e22b8b8a849f088465040bb844213b41d78f2d0d561aa4004865719fa3db40f080bb00f509067e68b6a847f115c668423782e62e0208ec11d17e1082620683a9041108360538b5a841311ac149419399fa064a103c017139107de20189be83b30ea400789d2839b10a44e341c1973628a44a989e08327043c8198d3900f506365aa89531741056e1d4807f174503267bb86de807b00f412780c900b904062ee8068806700cc59140dd8812044c20f40ab864a0eba031cdfd12ca108a019ccb71f62188467e86290dea199c4ab8033196d01860fa80630c5202ac310400b82020374005839d00c104060808181170e040606e800f001601840c6815b1bda259c1d28017020228e45948b1f067a025a080cded02020d9c1184101802e37b44b38aa1194e0cf4080814c82b7002c06e8061031a259c5cb833d1bda0e94007815b1476025c598415b80160374030818d12ce2e5c19e8ded074a056c10d81931a2e263c31a4193829a2a620c6c0dd001e002c03083a5031a005c11a876502020864594418d81ba002c03083a515b203740c68d33041229520c6c0dd0016018400783a5161631c410d83d118d20f34073416f9a5239ac2678d271f19054600b8a7a822b005c5b940dd81ba2e3c00580dd031a37b42ee8115029612c4005814b07ca2e0a08acb6f01bb03740b7800b031a04540a58b9f067a37b42ee814b09622e7c3d3877d02a2168c1c18cdd0bb637fa0a8c5dd09622e7c00b8db70f4d045606e816f001606346f685dd03ee0e0c63a83cd0f122dec2ac8dfe81bb0634005815102de37b42ee814b09621e9c0e680dd0b42010c1c18ca9038204520a8c16f001608cc0a8838308da064a0e6c0170bba12c406e87a70b42328a0c6c18d171e0634527816f124e002a0c6c18d02de3eb452e418d831a08cc518863f02dd06360b7800b03ea180a0b9c46d0af212e41d7416f970e05bc6f683d113ae1e220b7cbb904c608cc56c410184362eba06ec7af0f4d020600b8ad6801702041ce800b01ba)) (q (ReplayFast.packedGroup 6 0x2ea067ccfd1a42288a05dc22109da0ebc0678f2c801302f40ee800d002605440128fdf00da36cc0f180d30176005c2778b2917f200241658ca6817700347ef800d0026005c58480bb17c102f61ce80bc83230a7480f418b80162da20bdc3a9001a05ae0058b5a82c7005c64184ef2065000e0848002817b005c05e4135971602445a44131846a05ea06bcc4d03e6316205ec00d1bda294a045c46308de29ba043cd4f0d621aa437a8cfd03a9019e0f98b9480af08641f640319b06058c0988166805b029c5b5400d801a062c09a400d801a035c00b8057006200b40338073010e01144cb900313e9015e1cf803100ce02f4801805716fd019e00689cd01ae019c31f813480cf035c045800d0062019c4e0812702d61c6c4df416b801a270a045c1350316022a09ac00d0269019e033816b031718fc06b416b801a021c4d090451449035e0068017139200341d089a6801b003413580d682cb11bc0fa8d7281af003404383a9047a028400b8ad700ae003404383a9047a02841cf8ae280af05941d480d7047a021c0508057134d05960b2863f01ad042e0f487ea81e31fe4000857c81af00c406b802d021603c471b80571385042e06b802d00623d440b28057021627320b2c057026b021c4e9405781ae021c1d48021001a0ebc11e86ab014215f46b383c7026a05ac02b816501e623c4037859b03c6172a0b2c0d70752003411e8087026a02840b5805709da0ebc35886670d56195c35484af02ca400c0c587e104c21f6c1ce838883172bd430c8b4482cb0ea4006823d010e02842578ad080af0ebc3558d67095e015c56d872d0fd22b4202bc3af00421aac32b84af02ca2be402b8f1482cb12bc0b2416b875208f405084af15c104d6010857d078e0ebc3558d67075208f405084af026a05ac07c84310b36172c0f1819300e105ae010857d095e02d20b2ce0b159904d611e876281af035c04383a9017a08f405081351342214c4288989029b086c3e18017075e1fe427485f90d62000401a86f520b215f437f849f09323f3c1dc857e826b02f40118e57010e0ea405e823d0142035c1b389b881db0cec0a640d7810e0ea400684af047a028451883a9047a02840108e5715c1021e06b801713920ea400780d713aa03b404381a1010e03b406b8031074234cc09a8227089a05ac1da41358062035c10c813502ca22ec4e3416581ae26fa09ac16501da021c01884f91b32112400e81e3075e04d482c416b93e61e544d640878742021c06b89cd02a6269a043c0d7073a022c076802d09f205941d080870315059606b89c081db03b406b898a81db3eb405e40d781ae1d0206ec00f175d035e1d080ed01ae0ea4007816481af0ea400783a101ba03b406b800d01f23a241d786a919fa0b5c588416584822b8a0acc3a902b103761d4800f01da037452f40ed801a105424a80d702ca13e407681e305fd0596006816b1a6605940f28b7081db10541d786b10dea199c355802101da15f20b5c00d01ba05ac0f28a5081af037406b81910346412401480d1875203420d1c0210752003c1c84191801a12bc06b83a1032241240c9c02915a1064600684af0742037451840d78742035c0c883a9001e00340f28ba08323003425781e515a9035e06b816b801a059601084f9075e105409ac57d0d561ac433386f501db154c27a80ed07721a72076c6570432419442d824309ae032206ecfad0019035e81d83a9001e2f12064c0c909e21a7428d85190b1e122c36b40c98ad215ac28e40bd806200b40068067017a262c0c789d2817b262c2e082010155019e0068066811700341038031001a022c0a589c2811700c4016800d01160e8406e408b8402019c2e083af0d561a1c2b182fa80cf211c064899a8063019c018802d011600340798e37138500c6018800d01ae26544e082130179035e4e080bd01c2262a05ecda10d56188c350898a811700c400680bd026a271c4df808b1382035c07683a9001e26e44db8409118d04d61d180bc801304243e9862f1dda0024003822d03bd03b66d08771139d02f6006802d006226fc05e89e909f6284c08485751b4102f604589c101ae0b2c4d38109017a2752033c00d139a003401880ed138207344e3806703b103b600689d5001a00c404589c11b0a269c062c6a904420312043c087134e273c0c986a8817b13d411085710c5e18ec32b82570179019e2d28066818b33f44598078810f10841d64067879a1f9a018c02d001a0164018808700ce0aec062865f01bb01144c540c58cbe03bc73e83a9007e270a031c4f50442018a033c02d0062019c07c8e37001a270a033c087006200b400680c5011a26541d4800f14262e6c4ed84f504c21aa434286210046129424a80dd026a019a06ec1e3058e108c5d140c5810e00341d480ed131a2674165840902ca262408980dd1346003c4d081ed09de1a9c320865d1f82031206ec40909ea088435386370c8203720b2c98d133a10241658165134207b42778e1f0d4e1a4c32e83a11e8233cc4cb4165933a10241d4800f10c2268a076c7271bd1021e018802d001a021c07684491b3203e443783a31e3a078c6bf801d078e166c4ff839306dd03b60168087001a00544c54087806200b4006816b005a00341d283a9131608fc03a4031801a271c0168087001a00c405b89c28063003401889cd01da) (ReplayFast.packedGroup 6 0xea4004800f00ee31da04ac00d00123d4c0ac8087810201dc6c98077001a00247a9808114fe03146c2407780ee008c0408073010e11bc6b8808f00ea078c00480ab0b36170404a4087801216dc23783b1032a1aaa03bc07700190206040808701863eb460340c3810201cc13480870102008c76c80c3208a303a061c00916f637a40f1802320b2125405582c70a46166c60c81731811021e040808707520034198800a810f0204043904516ed02ee03a800a810f021c01183a9001a002c0048b7b20b20ebc6f48ed9092a1aac0f183630a46166c04acb7105c608da043c20b0011020604380810176030c04a8c1100120034012875b0752003c6038c171812115c063c7950755030e0408a688177020400680091ea6292a043c39d010d02561d48009001e301c60b8153181d021e04081dc80ef01dc0044081801200341d4800b00ef3d4c5264009812a021c1678009001a0ea41198ae10102025403b800d0752021c11e8009018e02ec119839f046a400c06182a907a2086c40340c7818e002404382a901e2030e00480c30175031e0048b9f010e0cec0068027001211bc6d086b10d66199c326819716a640040f18dac81870e7c5ea40bb8012097a04ac087001a0ea4004823d0315021e0048b8f001a0ea4119804501023c7403b408180122df203bc00914b9015e0128fe28013015c03b81650011015e004800d075208cc02b80810706005c0c78b148103002403b800d075208cc02b8023123614ca03bc00900ee00341d4823300ae07740408af3207a0e0c57e4081801a1dec0044077801a0ea400a800a80af00240e38009001a01dc02b8383038501de0048057001a0ea400580170992306a02bc009009701cc022400980960254004800d075208cc0404009801a0ea406b800b001202ec02b80770186073c0618087073e03a2061c1dd073e30fc13a8c4280ef01dc43f88d0810f005c3e88cb480ef021c00683a90016246448b814c80af02ec061800901ae01dc06380cf039e033c8018056819f400c1d4800d001607741cf8c29188607a423a821711a2033c5a2844d0dc234f408c40c780ee030c80180bb0012031c0978057973607cc02b40c780ee030c80180bb0012035c1d4800d0016021c0f48919122e2e6c0bb88d102222164226813a8177030c00480d700ee051405d80c70242002406b83a9001a002c05d827707621aa400b81631901031e1d4800d001609dc1d886a919fa055464a812717e2116438d8b9a8177051400b80c30012035c03b9003170602ec0638f8f0d56359c00480d7075204044838b92818f031c64140bb81ae01dc05d80c282ab043c2b8413b8b3604ea0a2c00d01ae0ea40b5413b82322d1206bc0771e3a030e0258017001a0e0c5b940958706003203bc00d0012012c1d4823314b20e0c0a2804b001a0e0c3af8a528097002400683a9046602540aa80c300ee035c56f8077001202540aa80c30752003411980d702aa030c22f804a81af3e3c3558d670936240c09d8ad280ef002404a80c302ae0ea40068155046601dc00683a9046605540058afd0c7e308a03bc3a9001a002c03b823901ad01de06b849b0752003400581dd004a3f1c1d780010d561aa46b3868719fa0db403b83c7073e376c43640c3801a0ea4119815501862b720abcb7b16f21b9c0aa800d075208cc0ab845f02763ee45824157875200340058b5882ab3c745bd8f1d02aa00341d4823316f22d6409d8ad082ab055400680251fc637b40be8e37016e034c0ba8157173105d60ba87fb169d05f60aa800d1bda055c5bb4155979200340128fe307522de471b81fb070e00340de8b9b0086361c0aa84ef056207b41288d570dc2085400281ae812b00341d482330012025411e800b14b225ec52081cf14e5025600683a90466002404a800b151a29ac547813b146905c655c83051561025604a800914b2296c00683a90466292c09d8a30812b296c04a800d149a06f42ec845707561aac6b382b114a1025652c8009812a0ea4050817d030200241ce87ab010100260c0809507520024050839d002e05c20c0c095073a06020bec095075200340058151873a077206bc15101ae0ea4006800b05e611120a8c0d707520034005849281af0ea4006800b183e08240be8c22812b025478e800d01ae0e0c08a40d780122ddc1b486e707a20f343c340bd879a0fe2058c305153d025600b800d012a0e0c52940958012048c52d849b19ee0db202bc21701ad00261d180bd0752002404a8057014202c431f8ae281af336c06786608163015c00b839d1911015e1ce80d70162015c0ee413d994a019e09e885480af0ea40508067002e400c31f8b1f0676015a09eced10cc1019e00b900300cd035e1ce80b10752028400b8b15017702ec80181ed170502c60588811001902c61d480a1073a005c0ee80d701610466079842e8163005c08c8b09016215ac00b89290299046600b8c4c8163086c08c86f70dea19a431b86b1048a3ae409e83b0812b003404a838314be0ea400484ed01420ebc35586b11ace1bd42028a4f0306086c3e180b0812b002404a40b1951e222c0a640958752025400b8a8710fa2204050814d147100260068009016200943a440b1873a08c202ec1bd004e017405881f9037a004c147828d069e0612004c39d00123c740068013012a005c51c8a9503da)))) (q (q (q (ReplayFast.packedGroup 6 0x6452b8bc1072a02545d38b89201e2b6a006c019001a0e545b38a4b159e028c11e80830102021a051cb5f201e2d6a006c019001a0e54031400d94b600640068a31072a028c529400d801a3f5a052c61500e30884379400d94b600641ca823d010600641ca8a5300320e5411e800c8033023c0498009002e2edc004801901f202ac014807115b200240f180a5001237b44e540ab80122dd2052c31d170d027600489ca803308f400c40959e3a2dda00cc00900323c2c5c34019801211240f18d990052007400c8b7a811f00245d940838106023c04a80631835023e0418a528037006c11d4083811e0254041409b80122e1a04acf530719024e0048b60811f293c52d8017071a29341cb8a590a2207f40138e75052e066441b8a60810f018c5af408380c62d6a040cf1d00c62da426e81bb03c638ec4f340639bda0e32006c00d14ba12ec27684dd03c6016c3bf8517042a2ec41cb810303721e04056405b8936067a006c009002e2e94004800d00b6280c64781bb1921016e78e8b7b0012016c22189ea80b700246cc8449003a078c00ccc6d177100360048ded0019005e0048a54801b2bdc61b87811869002603183a10102020c7d68019001a0024009801708de069c041401981063eb400b800d0012004c05f8082802f0ea400680090026002c06280828013006400680870706005c02d83a90012003c0988b14810f020c134801881070ea400680630026002c04183a50139020e1d4800d00c6004c0048083010e009440c83a10eb63f7c1d2808f002e010a047cb83011704d45c240878136018a041c08300c700640068383002e016c56b40198032021c045806307520024007800d0026023c011846f01263a8c64c406381160064043800d0026023c0118062812719641da408f875200340058009001e3eb46134087803200241d4800f001a022c043881914bd020e1d4800d0026020a045c01907520024007805b15c5010e62c87fd17c1006600c8fad0032010c0478093012a00341d48819047a002c04583af0d56368c35886f50cce1a1c32b812314b615f41b6886910ca295c0028497093a13d410c814110aa07fc05288f903c20ffc74e831e812b00340498027011e0064021809500b611bc1d886b10cce1aac6d18009016a2b6c47c8855159a1abc56a409387523b0402d8ad0811f023c049800d0752206404dc01717f9024e006808f004e0064021805b00120ebc3588667012a1d6c42a8ad4811f0ea476080190086016c004800d075e1ac433380b9004a1d6c3a540438752003400c823d0016010c04788191495023e02d8ace8087006402183a9001a08f4041c00b0105010e1d4800d003208f4005805b15e1006600c8043015611bc0d3804300b600341d4808f018e030a047c019008602ac237800d011e024c1d28db301a6016c00484f9001a011c1d586ab1b4614f4821809a8157010c00c80ab017e030a055c0ab0086016c00683a9018f206456940c38086293a05fc00908de37941d681e30d560d8c2e0866c8157023c00480430752003c1d283a1017d024e0218a76811f010c02d8b048087016c0068013011e35f4021408f8012006404981fd001a016c009846f0086008c055808f0b82212a021c00d0026016c0048f53146100660bd8019008502e602d8a32808700340048f530026016c6be80948033003402d8013159e00240068093037a07f477d8f5300b6004c04a80230032170417d850315c90066006801300123d4c04981bd03fa0254013805b07520e1c02181b51cee00640b4837515aa16fc566409580b628c2049c00d00b61dda03bc5790b9e1eb202dc09500b60ea4004800f00ee1b4c5e28077012a368435586230172025402d83a90012003c1114077812601dc00480950046016c1d4800f1af22f1203bc05b075200240078b6b001201dc04a807309f203d41d4820b073a00fa049c3a90012003c02d8092812b002403b8d330012016c0ac406388de37941d78f7f03c61aac24a80c280b7018c02d809500460ebc82c857d1db21aac24a81e301860d9c6e740c3826600241b182ff0b6e0872054c5530191025603b80091a66018c03983a90012003c11a80a9149e018e039806304d2018c039807500c6008c004807703fa00340de83a9001e416424a902b030e067480b84d880b7016c0618095018b008c76c81e716b5030e04a802300b615f474d8077001207f404a83af0d56016c1d480c3015616dc12e40c382a2016e04a802300120ea4006800b00ee07f40de8efb001e047c013807307d601d482c8495031206743d1805a812b0ea40068063001601dc0048d331495018e04a839d00c5025600480770752415c1c34063801201dc699800d00860254530806314b1025600680771b0e00240fe81bd00e60ea4007825504b60d2c176407780ee021e06880088103005c1d480dd001101de04080770e0a03c203bc07716dd02060408087012a008c00483af1db21aac0f1862306c61a842db85c101c2056a04ac08100ee021c061800d07060252061c017001237941ee85c107ad0256011800916f60ebc76c83210d56078c1b185c1205237fc25e408780ee0204004800d012a030c012875b010e04bc5cd846f018d021e03b808118a6223c04340c3810229dc0978a80812b0e7408a4087810205546294077812a008c04080e3010e) (ReplayFast.packedGroup 6 0x556039813301de017c00684ed025a356c34286710806033a0a9c19b047504b605d809c8123008c10d8e17061618bc31a86870dea0dc40488cf081df03bc1b3812c829f0f0c64b412d80e603bc05d812c819b0f0c08840bb80e602ec06683971e3a002a01ec307007904060078100827b009c0b7412d872e026c03a827b0139045e0a78e0c80c3008c1b981f5093619fc4af896100c102ee0778117072e134c05d411b83de0a6a08bc397073a0e1a089c7e3026101c66ad80710d0901a65d88613036201a2029c3cd06be19c424d86851ab6014a077c397002d01a609c806881532f0c5d387811781027e005809c80db02ac054806d06ce027c00d87e3070a2642036c06d015602a40668a771712314c01181b3072a313204fcb6f01de027c5b7410787a2039a04fc381013e2dea079cc9b1fe6320a077c36700360f345bd83f3132103361cb80aa8183079c2e640a9815601b45268269015102ce2bc85cf0f4a3ce43d440a996ee2dec1ca83cd19e21a143488ff316e502461e480a880db103400c806d0121029608983c70da22d22048c36716dd020e00a812680db01b4269840d00ea0062036cfd700da2dec0598b59072a002a036c40d00322d6403680ef015611f446786d10236157402283d30a860f042598e9880db2dec0558395072e2d1c5b98b790e46044c20483d90d2e1a5403b869f0d9e145422340558732003a021c00d0036010c03680a500a901f61cb8b8a80db010c036807d00ab270c02a8b6e80fb0e541cb8f5100f226fc4e389c90122273a036c079013901ae053809c8093029c4e1404380020e1405540018086000456f80011e3a021c0248d3315a6400c0358b9f13720cec10c81a9014e378c332824680d713b40358d31134d01ae0f98ad48093400c71d8d33072a078c024806b04e62c9a035c22915ad012658a84dd163900060248f1d0002400c288806d01e63a2403580551422019c516406da00601b402a8a1113c6042475c862f0c76195c060406d940e01b45f9400180923c74014807d01e6400474481e3020e015400089d280fb3c74801807d043601544e388bb137d01f65a4813302122714010820d0cf901b6053802100f901268018f1d00da38ec699839503c6020c5c68bcf009204f2041c083201e00045d64083970a13745c7406d8256400c09d8f1d0136086c0368e8901e622ec067406d9e3a026c801813b019a0452024cbcf09ee2e72021c06d008601245bd404f814e269a024c049135a2c140538887009e185c30e86870cce347c587885503422c1a024cadf010636cc1ca80fd160a2c242bd8b06808701b4021804880d7281c127806a820f01e44e24049820e01244e1410780f227c2024c0a7110e012470b40cd83e60002021c06d004a03343ad80ab1fbe0e545bd8b6f201e010a066c06d1aa502ce5b7809fa01e2dca036c06d1ea63f5a036c06d013d02967a8832e813f04cc05783691386029c39486e716f901f6084867c80db009403681e301560e545bd8b7d09ba2dca03bc1d31fe501ae01784a120490156017806a8037295c00680170036293201bc45b006d006e518801b072e262c017805519fa410452c406b896e385a02ac615204a262a00dca31072a015400d405b88f60bf202ac39714a602cc52c401b803601aa01bc3410af2173c2fa400189da355c68d80010e761b8200dc0270a2206f41c0838500b607f41cb825b04aa066473a85db0632085400d8037147228fc41b8a46803707f40de825504b60c9c11e8055111a006a01bc4d9006e2a7403b8aa2806f00dc7f9869b0c6e01f40878abf0af20f1202dc385070206f404f8a41148628e426e805b03c634143bf409f870a0e04040ca5b0b3a294a03cc02f014a4092035c397151a3aec5434051872a294a024c0510c61003600c8b63001a0064024808f15b62ddc0148ff91a6634ac1c289cd17322f0c5a7802f00f1012652b8019803201241ca8092809301245678093072e2d6c5af80b316c9012639b8a4a803300342888019010203e408b847d00d6238c1ca8397089200440248f0b1cfa16e41ba80318856233c2ae850509ca0f4c2a180310b8a134468c84ea809303e44718ad10892078c07c806b003a11f4066821b025a00bc70b86311ad6012404f815f02ce041c19c900a825b03e447189c2819b03e41cb80cd11c62dba066c47d01f23d4415d80cd0b85045e07c88e30155033607c835d086e04b2040c00d0102005a059ca0f1a2d020600c808114620e5c4c5839514a6293c0668d491c2d020623e80190a220dfc1cb80b3149a415c040898b14b229242048a5314ba13b41534081a0ae03bc08b80810b8502ce1a880fb1b2a360c38580b3051a08ec0e440098012275a0a8c009049905360048412828b00242a54141801210fa09dc009172d04d60048aaa826300244cc412f80122aba095c009176d049e0048a1c8243002463741198012333208ac009177104460048c908207002464540f58012332a078c009154d03a60048a1a81c700245da40dd80122eea06bc009177903460048c8c819f00245a640c980122e92063c009144103160048a028187002463540bf801227da05cc00918d102b60048a8881470024554408780122b62041c009161501e6276822103da0b2c7288078810306fc1ae812d04b204e40594019870a0024095400d801a)) (q (ReplayFast.packedGroup 6 0x9ec00e807300ea00ac01f806907022702034c02b16be018401589c1003a017c039806d03fa06f412a821509950186025801d803a01a409f80611e3a01cc0218b7680d3018478e802b16b1018600e806100e604fc00d40618056292a002c24b00c21b040028e32803b01a400e8f1d131501a6034838500ed009e1938139004d01de00e806907023c740404071827601be3a980ce80d3005c78e801c80c3092c0f684070d89007600e80ab070a270a024c83f174500760558a4d00c201a4024820300de034c756801d079a0dbc345865b1c4e0e5c4fd4049805602bc20683d1079a01c41b4804913fa1b9c3de40718056279a034c39503b63d4c71d8db303c6034c034846716e2015c5be406980561f945b383cd00560db434686850dd21a4435b8ff3185d01860558a4d00e6010c4e683951ea602a202bc6e7063500fe049802b80e600ac20683d1079a00fc288822101cd01360398056807f1444026803f026601cc02f806100d900fe034802b17b200ac01f806901761f8c5c54069809a01a469980bb14b200ac227840d00e60f440918071007e144411a8221076e2012034c071007e00ac20680730a2201dc1fe844f046a01a41e88221138a0f34108880509022802034c073026601b40158db301a60f3403440778176273c01f8073009a04cc03685b901762e6c0158e3b036e078c08e876d17cd01c6038803f00561f8c04d4071813e00fe01f802f00e200aa01fc04d00e6144401f8061a0ae014c7eb403f8056013401f80bb026601cc0368f531d5a00741ca89fb0366272201fc02b081a013405d813300e614441e6803f00da03c409881fd089e06f408f8efb029a04f424183d1104500fe7a981568057013427c813300e60034015806100ee00fc0488b8880ef00fc0398133001a017c036804d005613e40488061117e01dc26984a90bd606b43368d9680ef00fc0398133001a013401584f90122018413d8b8c807f018401f813300e600341b389c480c301340998073001a017c036803f00c1015e13d8074807f1444026813300e6003402f806d010600fc1b38b88807f04cc039800d06ce00fc288804d026601cc006805f00da020c1ca8b85009a04cc039800d00be01b4288803f00ae020c110838508fa1c8c3498b8d0d0e01dc0528cf0810701cc029405780ae04cc039800d01760d9c5c54057809a04cc039800d00be015c0364041808208ea01fc13300e6003402f806d009a02ec00585fd03fa06f477d803e80c3415c7eb40578a22014e0fe81bd095a176412a83570692009e0de81fd004e054c73b404d80e604cc029805f001a020c026806100ae0e544e9843b1759020e041804d80c201cc099805300be00341e6805709da01341fe8eab20661a7406986850d26238c6ad8723072a27d2026c06100e604cc029805f001a02ec046802911c63c747fc8d2b01a62e6c0e0804d0fc6144a046c0bb16f10186039813300a6017c00683cd017600946d981b70b1a034c0308bcb00d313d475540619b66034c1e684ed1d562e6c601804c80a7014c02b80bb00c201a40468023072a028c0d98bac8147327408b8cbc811b014c52e406980c2014c0998073001a0d9c5c7406180a601cc0228a5c80a70f0c030805300d20f342768057017602341fe844f206619cc78386850dea166c2cf85a51ab626944ca899309020d5450a86fe811b26743f18a8c80d301cc09983c30019014e03084ed026601cc0368015001a0f3402981bf0bb201a4227903307c21a142d28d5b011901a600a80bb14b1014e0398133002a0034206806109da01b402b80bb0a22014c1fe8ab902e2126c34686e9050e13f455f85a500d22e6a030c057017602c405f8385081a13b41ca80a307fa40cc34f86850d2a0c143918a9f00c23212051c0c5014502fe02b838500e604cc00680b100ae02ec1ca80c500e604cc0068061017e046c64240bf8e461a4c05f8b8c818b018403985110d1e03cc34980bf8d0e1c62058c4ed026601cc02b80bb070200541c2800d081a028c1fe90330d3e1a1434a87230161028e54e8ab903ae05c2034c1f9090201a2041c0bb1795015e09980730106017c00680570146033405f81270fc6044205fc0730266017c00680bb017e113c1fe83cd09da03fc81983e10cba1a1435e859b0b3e16946ad9043018e04ec06280d306aa081418982c90e11033604180a30052015c039813300be00341e680bb016e38dc7f1815101a604ec0268119024e113c0108f46817f03443f180e88147015c03981330106017c00680bb014604645ec8126814701cc099805f001a02ec27680c320661a146ad80be80af01cc099808300be003405d800b00ae04ec0518e37016e034c0a88115009b13b42d2804c8147002c0418057027601cc099805f001a02ec09083cd09da1694061844f07c1020e0998073010608f4005836702260032041c083019a02b2041c0a3026601cc05d8083008a03c4006813507fa28ac6ad4083810604c2051c13300e601b405d800b01de03c4006813507fa113c1e684ed0ce20f84342859f0b4a0c14097813b06b2028a077c045001502ee1cb8073026603bc02f800d025a01cc09980ef00be00340aa80bb02ae356c3428e09019e03ac743809a82af34cc05f4155872e0554039813301de017c006812d8fc604b20aac11501de055404d80b70155) (ReplayFast.packedGroup 6 0x14200ac035003a0e5401f8015072e0044019403f803600445ea401580060054008801b005e12d431086910e462eba01ac01100850076008801c805f0044020402d807e004602a8399022a0e64008402b8806037c6c44011874600ac008802d020200bc23284830156012c09d84b1009a015a017c011005e00ac01680350276026c067847501c500be008802b005a0404017813b0092013425884650906015e1e88009104901362d085a501e901260178011005600b4001804901d6083c6c583748093004400180eb11c500be008802b005a0124080848308ca012c0618021005e013429880b8809b040c5c983cd0b3e1542025c20501360f4400481e90fe101260088035a00602aa016c03500960124016404b8006052c0554049800603e471b80aa806b000c15d80b7006a04ec05c83cd1ab61a2c32d81c5018500d60758f4e805b04ec04781410b4a05446c4402b80220274001804d001500461cc8017002204540e3809a8023012c00b40038006006c5b583990006024a002c5b708f610ba001c003003a0e5c00d8bcd00360e5475d8bae80070154002802d067600440248003005608f400d805707a22f1423383cd0f0a00d43bc40578056006c5ea80110056001400d8bc503a22f32008c049072e00440158005003600b419d8bcd00b62752016c01b0056000c5d0401180920e5c002802b0092000c02c8fdf003601cc0948057005a004202dc0a708b6043c8208633028d00b622d8bcc802308f43a1847b0ede0d6a001c0110056006c02d8003178a2d542338109080603642078143005a38ec1028b7e800700ac002801b178a2f5452f8b5503ea000a02dc02b0036016438d8b7e802301241cb801100b203f46d980af003600ac01680730252015c392401180920e5c024805b00b203f4002823d00e601742c38329114e032c17a80111f0d0176002801b00560164801804901fa36cc016805b18fa0d04057823d00e608d410b87b280b300ac002801b14be071c5ea40578212043c602404980360374015c399073e032475d83a301c5001600d802b17220e8c0158005138a05fc5c54005874600ac002804900ae36cc07e8b83072a3f7c04540578056026a024c05d005700ac0248f1d00a3006c5bf402b809200ac021404987320124026cf1d015501260158399002d00160028041000a0e6404d40058056006c0028049156e3c7463b40498732023a002c02b009a006c024800517aa119c00d80dd00363c740ed8db3070a034c02b8ba0800b00141cc8114800b119c1cc83cd06f6001409583050d16196c1258070800b0e640e583cd08ce01bc09d80ab000a07ec68240498056010c0158017009200ac52c827100a101260158a5d08660f441e6846700b2041429387cd08f2012425887ce80b300ac1bd8a49005601640268a4d037a21dc0fc825510d608ac042812502b90136026809514ad013600d813f13aa0e8c1e68467015e0f44026806b090a1eea026c395027e013202ec02b149d01364e48271139d01262d2859f0091010e00d8a5e805700ac0258043073e0e5c03040438096010600d8b90807f006c5e2403380362f32016c02d13a900ae03980450135007606e801b80e6006c026800d06ce007400d802b16b5006e0398033009a006c02f8041003601340198d3316ed006e01f804d00e60d9c00d403f809a00cc00e8073007e006c29b80419a66010a01fc01d007e0174350862119fa0884020807a80bb03545a4403f8066007401f8d51078e373c4208681170500fe00e803f009a00cc0708b83171205b4239839500c1013620683d1079a0884288801d00e6039a020c109169100ce039803300ba01340008041070a0452026c033009a2f0a020c0330082274a02ec03314ba0d9c02e403588f20d92019c05d04360074015851100e600cc02f8065081a000402184d3200600d4033813b1fbe0e5c11a81291736043c39c406780ba00cc0398065081a000426980350082017c3078042806b13b410d833b03e613dc66d900b0cc61984087810d1ace33f435285010c361adc68a89df0dfe126401a85d10dba1302032c03300ba013403280671c760e545d38b7709ee08145cc4067809a01044e6406587a2086c00e851100e6002405c80670276081411a810a809b017410d801d0a2201cc1e6810680670174276821b00e600cc206801b004612d41b981f502f203b46c8867f009a18a424f89df0dfe199c7bc858b0c121a0a019c05d0a2201cc032801b011e008c0fa867f006501961e883cd0f1100ce1ca803280bb00745c7806500e601a4000803f070a0172034c01d17120194020801d00d2034c6d989c480d313b400e8dcf007e3aac03e4065803a2e3c0398065081a0f0c00d4065803a293c00e814f003a373c7b4406197163aec5c2405d808200744e2404d8dde1bdc37a86230cd23d0c09b806480830074015807916b601cc10d87e30182003201fc09b003b01a41cb8073003a00fc020804d00ba011403081fd04421a044e385c106c618bc03d810f139d01a6020823f00d10176026804100da2732026c04d00390106030801d005601cc2888045004f06f40fe825504b6009c0c8834500820172036c01d1d4600fa030c06100d3036c00e406180c20e54055406180c2007401f859d1d463182030c061050a00746df8a0d003900fe00e807300ea))) (q (q (ReplayFast.packedGroup 5 0x122009c00d00260004032806300361694015800e8037018407b801c802701247fc8061001a000439686e10dca1a247048d5b00a50036000800f00be003405381331bbe000601683970002006c6d980d309da01bc7558066800300b402f840d001a0e14000400787b20f3422783fd0d0a1a2c34886a30d72196c7398377200e11041fb80bd083a001c01c803b0646162c2a682b320660ef433a848d0a51002e04e802d003e004c00583c7028a207200fc09d003e04ec0048811002d007e04e80ab003e01c40168013009d007e038801f001501c640c802c809f07ac0f280ac803f0f1c00f80168007000c027406f800602d2036c003146101ae00189ae80d3000c572406780062b72032c0031599018e0018ace80c3000c56a405d8006224a02dc003112d01660018b2880af000c5744053800626a2028c00315cd01360018ad68097000c4d6404980062b42021c003160500fe0018ade807b000c571403580062c02019c003164900c60018afa805f000c595402580062d02007c003134d002e016800f005a004c04d80dd0016035c0128099005d002e0168233001200c4012802d0026002c420813b01260cec04b80dc806300240188ee7004a03740f38f7b0c42033c27a826101c500c6119802c804b005c0168013013600c406e802d04660c5409d80250026002c0048eb3074a024c06788ed01c500c6016800f801e08ca017c02d0026002c049402d8006021a010c00315c1007e0708334803b000c569401b802a0e6c004c003001100560018ada8013021c00483a10023004c1c44009811e0044050801b012600540048315002d002600483d1015e01ac3df401b9d46024a00ac09b002a04ec04984670676006c00b8e3b004a0e946d9803d090a0f4400488128037024c09d809d029236ec6ad401581361e0c09d4011811e028400880150b72005a00ac09b0016027400f8e391f55004605080ab1a66005c047906f0275001639688e910a9000e00e8397000600cc01083950091000e0028033005a007400a80110006006c0178bc500822e840f88434805b0014019804700e60582002c043006600fc0238015003a00440018073005a11f40258035009a03e422481a1044e0e5c0028030809b004400d8a82806b012c00180630069012e1ca801c8087006c0088bc500060054008801b1e16297a019c04300650126008801b175e06cc5e640438022006c4ea8003002a0074699801100e6014c1ca80350022006c5d785a9172101062e080fb119d00fe00a8d3300690056008801b17aa00fc00a802d0022006c5bf80030022006c0148ff91a56063201fc015000603e447180338022) (ReplayFast.packedGroup 4 0xfc044803c801f00b4001806308fa0074002806d004613e40078027072a013439785c100c207c47d5881d0c1637843148621078e154c0d2860d0d221b447d980650c320d0a013c00500da0074007800300c600b40d4804100c207c46cb860b0c52125433382491cb601a2001c03900ce000c0368027001e210c015c04d072a00b2013c02d070a00ec010800300da00e40338133005a00fc02a8049007a009c00e802b045e01a438f803680870e6401e403b800601b401d8e91007d00ee1c2802c800700e4033802d00063f7c6d9839500ca034c3b3804c800704cc05780030e5500ce03a800500da0e5c011847d00761a4c0338e7b007900be02c800500da01d401c802b006602cc0174031806201d401580b3008500ee3118687094a33c424a83c70a163c8c2154039872e00b200fc4ed003d00ae23d8730801f003c1cd809c80530e5c1d2802c803f07d449f8d90800f001c706401b9a6602aa009c047015d003603f80d6800b34cc02440018026003400080050036007c0148a7500a100a600f8001000a006c009800d1e3a29d402b401f8002001400d8013001a012478e871b17060394233830c800b007c0308013000a003200fc013001a000400f80491fee034c00789ed00c9007e38d8048803701ac78e804a8027018c0098d2b0052)) (q (ReplayFast.packedGroup 3 0x4c3954005800a000c003400580060014219809308fe0032002c0030036005c39785b70006035c014800300fd00060018001000a0282003c02901c50016002800100060042002c3a10001000e1cd8001805200b4001806d000a000401040038006019c02d805d000e00aa001c0150032003c0168003000a01b401b8395006600ba001c037001e00640018039005a00d4002803100d9006601b800f0006103402280190079003e00e8003001e0094010803700c600f4016847d0046007a012c003001e10340368027006e00640124037873200b2013c02d00030004021400f807200b4033801d001e0e541c28055009a) (ReplayFast.packedGroup 0 0xc0048001000a04cc001800b014e))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok26491 : (runProg 6 (evenMask 217) (s26491,get4 s26491 0) p26491).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012556.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H2_R1_H1_R1_H4_R1.H1 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z3 := (m.upC 0 0 [1, 2] (by decide))
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z324 := (m.lowC 6 0 [7, 4, 14, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z570 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z582 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z583 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z673 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z674 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z675 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z685 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z686 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z687 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z699 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z726 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z728 := (m.upC 14 0 [15, 12, 46] (by decide))
  have Z732 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z733 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z738 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z754 := (m.upC 14 1 [15, 12, 46] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z763 := (m.upC 14 1 [12, 10, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z798 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z799 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z801 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z802 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z803 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z830 := (m.sepC 16 (by decide))
  have Z842 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z859 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z878 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z913 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z914 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z918 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z935 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z973 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z977 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1032 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1033 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1046 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1066 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1097 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1098 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1099 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1103 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1104 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1109 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1110 := (m.upC 21 0 [23, 29, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1115 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1132 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1135 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1136 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1141 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1152 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1162 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1168 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1182 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1183 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1202 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1225 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1226 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1248 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1249 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1258 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1269 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1270 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1284 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1295 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1296 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.pinC 26 0 (by decide))
  have Z1361 := (m.pinC 26 1 (by decide))
  have Z1366 := (m.upC 26 0 [27, 58] (by decide))
  have Z1367 := (m.upC 26 0 [24, 30] (by decide))
  have Z1368 := (m.upC 26 0 [24, 18] (by decide))
  have Z1375 := (m.upC 26 0 [18, 58] (by decide))
  have Z1377 := (m.lowC 26 0 [27, 24, 30, 18, 10, 58] (by decide))
  have Z1378 := (m.upC 26 1 [27, 24] (by decide))
  have Z1379 := (m.upC 26 1 [27, 30] (by decide))
  have Z1380 := (m.upC 26 1 [27, 18] (by decide))
  have Z1381 := (m.upC 26 1 [27, 10] (by decide))
  have Z1382 := (m.upC 26 1 [27, 58] (by decide))
  have Z1383 := (m.upC 26 1 [24, 30] (by decide))
  have Z1384 := (m.upC 26 1 [24, 18] (by decide))
  have Z1385 := (m.upC 26 1 [24, 10] (by decide))
  have Z1387 := (m.upC 26 1 [30, 18] (by decide))
  have Z1388 := (m.upC 26 1 [30, 10] (by decide))
  have Z1389 := (m.upC 26 1 [30, 58] (by decide))
  have Z1390 := (m.upC 26 1 [18, 10] (by decide))
  have Z1391 := (m.upC 26 1 [18, 58] (by decide))
  have Z1392 := (m.upC 26 1 [10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [27, 24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1483 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1522 := (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1570 := (m.upC 30 0 [26, 22, 14] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1596 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1621 := (m.upC 31 0 [29, 23, 63] (by decide))
  have Z1622 := (m.upC 31 0 [29, 15, 63] (by decide))
  have Z1626 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1885 := (m.upC 36 0 [44, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1894 := (m.upC 36 1 [38, 32] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1896 := (m.upC 36 1 [38, 52] (by decide))
  have Z1897 := (m.upC 36 1 [38, 4] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1986 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2032 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2036 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2037 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2175 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2244 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2245 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2248 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2296 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2350 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2355 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2403 := (m.lowC 46 0 [47, 44, 42, 38, 62] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2431 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2436 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2438 := (m.upC 47 0 [46, 45, 63] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2440 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2441 := (m.upC 47 0 [46, 43, 63] (by decide))
  have Z2442 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2443 := (m.upC 47 0 [46, 39, 63] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2445 := (m.upC 47 0 [46, 63, 15] (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2447 := (m.upC 47 0 [45, 43, 63] (by decide))
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2449 := (m.upC 47 0 [45, 39, 63] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2452 := (m.upC 47 0 [43, 39, 63] (by decide))
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2455 := (m.upC 47 0 [39, 63, 15] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2544 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2555 := (m.upC 49 0 [51, 57, 33] (by decide))
  have Z2558 := (m.upC 49 0 [53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2582 := (m.upC 49 1 [51, 57, 17] (by decide))
  have Z2585 := (m.upC 49 1 [53, 57, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2714 := (m.upC 52 0 [54, 60, 36] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2720 := (m.upC 52 0 [60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2827 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2831 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2854 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
  have Z2920 := (m.upC 56 0 [58, 48] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2948 := (m.upC 57 0 [56, 59, 49] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2954 := (m.upC 57 0 [56, 49, 41] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2974 := (m.upC 57 1 [56, 59, 49] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2980 := (m.upC 57 1 [56, 49, 41] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3069 := (m.upC 59 0 [63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3167 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3174 := (m.upC 61 0 [63, 45, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3187 := (m.upC 61 1 [60, 63, 45] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3196 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3219 := (m.upC 62 0 [63, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3276 := (m.upC 63 0 [61, 59, 47] (by decide))
  have Z3277 := (m.upC 63 0 [61, 59, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3285 := (m.lowC 63 0 [62, 61, 59, 55, 47] (by decide))
  have Z3288 := (m.lowC 63 0 [62, 61, 55, 47, 31] (by decide))
  have Z3289 := (m.lowC 63 0 [62, 59, 55, 47, 31] (by decide))
  have Z3290 := (m.lowC 63 0 [61, 59, 55, 47, 31] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3888 := (m.bitC 63 1 (by decide))
  have Z3890 := (m.bitC 63 3 (by decide))
  have Z3891 := (m.bitC 63 4 (by decide))
  have Z4033 := (m.poolC true [7, 55] [4] 0 0 (by decide))
  have Z4035 := (m.poolC true [7, 55] [32] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 49] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 28] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 28, 41] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 28, 55] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 28, 59] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 41, 49] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 42, 49] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 42, 62] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 49, 55] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 50, 55] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 50, 59] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 47, 49] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [19, 42, 61] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5874 := (m.poolC false [3] [24, 58] 0 1 (by decide))
  have Z5886 := (m.poolC false [9] [24, 58] 0 1 (by decide))
  have Z5890 := (m.poolC false [12] [24, 58] 0 1 (by decide))
  have Z5894 := (m.poolC false [15] [24, 58] 0 1 (by decide))
  have Z5898 := (m.poolC false [17] [24, 58] 0 1 (by decide))
  have Z5918 := (m.poolC false [34] [24, 58] 0 1 (by decide))
  have Z5930 := (m.poolC false [45] [24, 58] 0 1 (by decide))
  have Z5938 := (m.poolC false [51] [24, 58] 0 1 (by decide))
  have Z5946 := (m.poolC false [54] [24, 58] 0 1 (by decide))
  have Z5953 := (m.poolC false [3, 5] [24] 0 0 (by decide))
  have Z5955 := (m.poolC false [3, 5] [58] 0 0 (by decide))
  have Z5961 := (m.poolC false [3, 9] [24] 0 0 (by decide))
  have Z5962 := (m.poolC false [3, 9] [24] 1 0 (by decide))
  have Z5963 := (m.poolC false [3, 9] [58] 0 0 (by decide))
  have Z5969 := (m.poolC false [3, 15] [24] 0 0 (by decide))
  have Z5997 := (m.poolC false [3, 39] [24] 0 0 (by decide))
  have Z6005 := (m.poolC false [3, 45] [24] 0 0 (by decide))
  have Z6007 := (m.poolC false [3, 45] [58] 0 0 (by decide))
  have Z6030 := (m.poolC false [5, 6] [24] 1 0 (by decide))
  have Z6033 := (m.poolC false [5, 9] [24] 0 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [24] 1 0 (by decide))
  have Z6035 := (m.poolC false [5, 9] [58] 0 0 (by decide))
  have Z6036 := (m.poolC false [5, 9] [58] 0 1 (by decide))
  have Z6041 := (m.poolC false [5, 15] [24] 0 0 (by decide))
  have Z6043 := (m.poolC false [5, 15] [58] 0 0 (by decide))
  have Z6045 := (m.poolC false [5, 17] [24] 0 0 (by decide))
  have Z6047 := (m.poolC false [5, 17] [58] 0 0 (by decide))
  have Z6053 := (m.poolC false [5, 23] [24] 0 0 (by decide))
  have Z6054 := (m.poolC false [5, 23] [24] 1 0 (by decide))
  have Z6055 := (m.poolC false [5, 23] [58] 0 0 (by decide))
  have Z6058 := (m.poolC false [5, 29] [24] 1 0 (by decide))
  have Z6065 := (m.poolC false [5, 34] [24] 0 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [24] 1 0 (by decide))
  have Z6067 := (m.poolC false [5, 34] [58] 0 0 (by decide))
  have Z6070 := (m.poolC false [5, 39] [24] 1 0 (by decide))
  have Z6077 := (m.poolC false [5, 45] [24] 0 0 (by decide))
  have Z6078 := (m.poolC false [5, 45] [24] 1 0 (by decide))
  have Z6079 := (m.poolC false [5, 45] [58] 0 0 (by decide))
  have Z6085 := (m.poolC false [5, 51] [24] 0 0 (by decide))
  have Z6088 := (m.poolC false [5, 51] [58] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 54] [24] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 63] [24] 1 0 (by decide))
  have Z6101 := (m.poolC false [6, 9] [24] 0 0 (by decide))
  have Z6102 := (m.poolC false [6, 9] [24] 1 0 (by decide))
  have Z6103 := (m.poolC false [6, 9] [58] 0 0 (by decide))
  have Z6106 := (m.poolC false [6, 12] [24] 1 0 (by decide))
  have Z6110 := (m.poolC false [6, 15] [24] 1 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [24] 1 0 (by decide))
  have Z6125 := (m.poolC false [6, 29] [24] 0 0 (by decide))
  have Z6126 := (m.poolC false [6, 29] [24] 1 0 (by decide))
  have Z6134 := (m.poolC false [6, 34] [24] 1 0 (by decide))
  have Z6138 := (m.poolC false [6, 39] [24] 1 0 (by decide))
  have Z6145 := (m.poolC false [6, 45] [24] 0 0 (by decide))
  have Z6158 := (m.poolC false [6, 53] [24] 1 0 (by decide))
  have Z6162 := (m.poolC false [6, 54] [24] 1 0 (by decide))
  have Z6169 := (m.poolC false [9, 12] [24] 0 0 (by decide))
  have Z6170 := (m.poolC false [9, 12] [24] 1 0 (by decide))
  have Z6173 := (m.poolC false [9, 15] [24] 0 0 (by decide))
  have Z6174 := (m.poolC false [9, 15] [24] 1 0 (by decide))
  have Z6175 := (m.poolC false [9, 15] [58] 0 0 (by decide))
  have Z6177 := (m.poolC false [9, 17] [24] 0 0 (by decide))
  have Z6178 := (m.poolC false [9, 17] [24] 1 0 (by decide))
  have Z6185 := (m.poolC false [9, 23] [24] 0 0 (by decide))
  have Z6186 := (m.poolC false [9, 23] [24] 1 0 (by decide))
  have Z6187 := (m.poolC false [9, 23] [58] 0 0 (by decide))
  have Z6188 := (m.poolC false [9, 23] [58] 0 1 (by decide))
  have Z6189 := (m.poolC false [9, 29] [24] 0 0 (by decide))
  have Z6190 := (m.poolC false [9, 29] [24] 1 0 (by decide))
  have Z6197 := (m.poolC false [9, 34] [24] 0 0 (by decide))
  have Z6198 := (m.poolC false [9, 34] [24] 1 0 (by decide))
  have Z6201 := (m.poolC false [9, 39] [24] 0 0 (by decide))
  have Z6202 := (m.poolC false [9, 39] [24] 1 0 (by decide))
  have Z6203 := (m.poolC false [9, 39] [58] 0 0 (by decide))
  have Z6204 := (m.poolC false [9, 39] [58] 0 1 (by decide))
  have Z6209 := (m.poolC false [9, 45] [24] 0 0 (by decide))
  have Z6210 := (m.poolC false [9, 45] [24] 1 0 (by decide))
  have Z6211 := (m.poolC false [9, 45] [58] 0 0 (by decide))
  have Z6214 := (m.poolC false [9, 46] [24] 1 0 (by decide))
  have Z6218 := (m.poolC false [9, 51] [24] 1 0 (by decide))
  have Z6219 := (m.poolC false [9, 51] [58] 0 0 (by decide))
  have Z6220 := (m.poolC false [9, 51] [58] 0 1 (by decide))
  have Z6221 := (m.poolC false [9, 53] [24] 0 0 (by decide))
  have Z6222 := (m.poolC false [9, 53] [24] 1 0 (by decide))
  have Z6223 := (m.poolC false [9, 53] [58] 0 0 (by decide))
  have Z6224 := (m.poolC false [9, 53] [58] 0 1 (by decide))
  have Z6225 := (m.poolC false [9, 54] [24] 0 0 (by decide))
  have Z6226 := (m.poolC false [9, 54] [24] 1 0 (by decide))
  have Z6229 := (m.poolC false [9, 63] [24] 0 0 (by decide))
  have Z6230 := (m.poolC false [9, 63] [24] 1 0 (by decide))
  have Z6233 := (m.poolC false [12, 15] [24] 0 0 (by decide))
  have Z6237 := (m.poolC false [12, 17] [24] 0 0 (by decide))
  have Z6238 := (m.poolC false [12, 17] [24] 1 0 (by decide))
  have Z6247 := (m.poolC false [12, 23] [58] 0 0 (by decide))
  have Z6249 := (m.poolC false [12, 29] [24] 0 0 (by decide))
  have Z6258 := (m.poolC false [12, 34] [24] 1 0 (by decide))
  have Z6261 := (m.poolC false [12, 39] [24] 0 0 (by decide))
  have Z6269 := (m.poolC false [12, 45] [24] 0 0 (by decide))
  have Z6276 := (m.poolC false [12, 46] [58] 0 1 (by decide))
  have Z6285 := (m.poolC false [12, 54] [24] 0 0 (by decide))
  have Z6286 := (m.poolC false [12, 54] [24] 1 0 (by decide))
  have Z6293 := (m.poolC false [15, 17] [24] 0 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [24] 1 0 (by decide))
  have Z6303 := (m.poolC false [15, 23] [58] 0 0 (by decide))
  have Z6313 := (m.poolC false [15, 34] [24] 0 0 (by decide))
  have Z6314 := (m.poolC false [15, 34] [24] 1 0 (by decide))
  have Z6317 := (m.poolC false [15, 39] [24] 0 0 (by decide))
  have Z6318 := (m.poolC false [15, 39] [24] 1 0 (by decide))
  have Z6325 := (m.poolC false [15, 45] [24] 0 0 (by decide))
  have Z6329 := (m.poolC false [15, 46] [24] 0 0 (by decide))
  have Z6331 := (m.poolC false [15, 46] [58] 0 0 (by decide))
  have Z6333 := (m.poolC false [15, 51] [24] 0 0 (by decide))
  have Z6341 := (m.poolC false [15, 54] [24] 0 0 (by decide))
  have Z6342 := (m.poolC false [15, 54] [24] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [24] 1 0 (by decide))
  have Z6355 := (m.poolC false [17, 23] [58] 0 0 (by decide))
  have Z6357 := (m.poolC false [17, 29] [24] 0 0 (by decide))
  have Z6359 := (m.poolC false [17, 29] [58] 0 0 (by decide))
  have Z6365 := (m.poolC false [17, 34] [24] 0 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [24] 1 0 (by decide))
  have Z6369 := (m.poolC false [17, 39] [24] 0 0 (by decide))
  have Z6370 := (m.poolC false [17, 39] [24] 1 0 (by decide))
  have Z6372 := (m.poolC false [17, 39] [58] 0 1 (by decide))
  have Z6378 := (m.poolC false [17, 45] [24] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 46] [24] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 53] [24] 1 0 (by decide))
  have Z6393 := (m.poolC false [17, 54] [24] 0 0 (by decide))
  have Z6397 := (m.poolC false [17, 63] [24] 0 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [24] 1 0 (by decide))
  have Z6399 := (m.poolC false [17, 63] [58] 0 0 (by decide))
  have Z6464 := (m.poolC false [23, 39] [58] 0 1 (by decide))
  have Z6469 := (m.poolC false [23, 45] [24] 0 0 (by decide))
  have Z6471 := (m.poolC false [23, 45] [58] 0 0 (by decide))
  have Z6475 := (m.poolC false [23, 46] [58] 0 0 (by decide))
  have Z6486 := (m.poolC false [23, 54] [24] 1 0 (by decide))
  have Z6498 := (m.poolC false [29, 34] [24] 1 0 (by decide))
  have Z6509 := (m.poolC false [29, 45] [24] 0 0 (by decide))
  have Z6524 := (m.poolC false [29, 53] [58] 0 1 (by decide))
  have Z6525 := (m.poolC false [29, 54] [24] 0 0 (by decide))
  have Z6569 := (m.poolC false [34, 39] [24] 0 0 (by decide))
  have Z6570 := (m.poolC false [34, 39] [24] 1 0 (by decide))
  have Z6577 := (m.poolC false [34, 45] [24] 0 0 (by decide))
  have Z6578 := (m.poolC false [34, 45] [24] 1 0 (by decide))
  have Z6579 := (m.poolC false [34, 45] [58] 0 0 (by decide))
  have Z6582 := (m.poolC false [34, 46] [24] 1 0 (by decide))
  have Z6585 := (m.poolC false [34, 51] [24] 0 0 (by decide))
  have Z6587 := (m.poolC false [34, 51] [58] 0 0 (by decide))
  have Z6590 := (m.poolC false [34, 53] [24] 1 0 (by decide))
  have Z6605 := (m.poolC false [39, 45] [24] 0 0 (by decide))
  have Z6609 := (m.poolC false [39, 46] [24] 0 0 (by decide))
  have Z6610 := (m.poolC false [39, 46] [24] 1 0 (by decide))
  have Z6613 := (m.poolC false [39, 51] [24] 0 0 (by decide))
  have Z6616 := (m.poolC false [39, 51] [58] 0 1 (by decide))
  have Z6618 := (m.poolC false [39, 53] [24] 1 0 (by decide))
  have Z6620 := (m.poolC false [39, 53] [58] 0 1 (by decide))
  have Z6621 := (m.poolC false [39, 54] [24] 0 0 (by decide))
  have Z6622 := (m.poolC false [39, 54] [24] 1 0 (by decide))
  have Z6624 := (m.poolC false [39, 54] [58] 0 1 (by decide))
  have Z6625 := (m.poolC false [39, 63] [24] 0 0 (by decide))
  have Z6665 := (m.poolC false [45, 54] [24] 0 0 (by decide))
  have Z6666 := (m.poolC false [45, 54] [24] 1 0 (by decide))
  have Z6670 := (m.poolC false [45, 63] [24] 1 0 (by decide))
  have Z6682 := (m.poolC false [46, 54] [24] 1 0 (by decide))
  have Z6688 := (m.poolC false [46, 63] [58] 0 1 (by decide))
  have Z6710 := (m.poolC false [54, 63] [24] 1 0 (by decide))
  have Z6712 := (m.poolC false [54, 63] [58] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 46] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 6, 9] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 29] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 45] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 46] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 63] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 23] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 12, 29] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 45] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 46] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 12, 53] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 29] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 45] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 29, 46] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 54] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 45] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 45] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 45, 46] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 45, 53] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 45, 54] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 46, 53] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 46, 54] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 6, 9] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 45] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 46] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 46] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 29, 34] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 54] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 45] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 45, 46] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 45, 54] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 46, 51] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 46, 53] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 46, 54] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 46, 63] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 53, 54] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 54, 63] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [6, 9, 12] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [6, 9, 23] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [6, 9, 29] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [6, 9, 34] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [6, 9, 39] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [6, 9, 45] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [6, 9, 46] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [6, 9, 51] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [6, 9, 53] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [6, 9, 54] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 12, 17] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 12, 23] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 12, 29] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 12, 39] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 12, 63] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [6, 15, 46] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 15, 53] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 17, 46] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 45] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 23, 53] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 29, 34] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 39] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 45] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 34, 46] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 34, 53] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 54] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 39, 45] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 39, 46] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 45, 46] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 45, 51] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 45, 53] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [6, 46, 51] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [6, 46, 53] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 46, 63] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [6, 53, 54] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [6, 53, 63] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 12, 29] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 12, 45] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [9, 12, 46] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [9, 12, 53] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 12, 54] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 12, 63] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 15, 45] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [9, 17, 46] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [9, 17, 54] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 23, 46] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [9, 23, 54] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 29, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [9, 29, 46] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 29, 54] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 45] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 34, 54] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 34, 63] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 45, 46] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 45, 53] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [9, 45, 54] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 45, 63] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [9, 46, 53] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 46, 54] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [9, 53, 54] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 53, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [9, 54, 63] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [12, 17, 29] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [12, 17, 39] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 45] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [12, 17, 46] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [12, 17, 53] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [12, 17, 54] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [12, 17, 63] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 23, 46] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 23, 51] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 23, 53] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [12, 34, 54] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [12, 39, 45] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 45, 53] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 45, 63] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [12, 46, 53] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 46, 54] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 45] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 46] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 54] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 29, 54] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 34, 45] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 34, 53] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 45, 53] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 45, 54] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 45, 63] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 46, 54] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 46, 63] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 53, 54] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 46] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 29, 34] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 29, 54] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 45] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 39, 46] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 45, 46] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 45, 54] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 46, 54] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 46, 63] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 54, 63] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 45] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 45, 46] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 45, 53] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 45, 54] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 46, 51] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 46, 53] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 46, 54] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [29, 34, 54] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [29, 45, 54] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 45, 46] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 45, 53] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 45, 54] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 46, 53] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 46, 63] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 53, 54] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 53, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 45, 46] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [39, 45, 54] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 45, 63] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [39, 46, 53] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 46, 54] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 46, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [45, 46, 51] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [45, 46, 53] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [45, 46, 54] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [45, 46, 63] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [45, 51, 53] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [45, 51, 54] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [45, 53, 54] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [46, 51, 53] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [46, 51, 54] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [46, 53, 54] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [46, 53, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [46, 54, 63] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  intro h8 h10 h18 h21 h34 h36 h38 h44 h56 h72 h74 h85 h98 h103 h108 h120
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u10 := negOk (f:=f) (i:=10) (fun eq => h10 ((cell (p:=z) (x:=9) (s:=0) (by decide) (by decide)).mp eq))
  have u18 := negOk (f:=f) (i:=18) (fun eq => h18 ((cell (p:=z) (x:=17) (s:=0) (by decide) (by decide)).mp eq))
  have u21 := posOk (f:=f) (i:=21) ((cell (p:=z) (x:=20) (s:=0) (by decide) (by decide)).mpr h21)
  have u34 := posOk (f:=f) (i:=34) ((cell (p:=z) (x:=33) (s:=0) (by decide) (by decide)).mpr h34)
  have u36 := negOk (f:=f) (i:=36) (fun eq => h36 ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u98 := negOk (f:=f) (i:=98) (fun eq => h98 ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u27 := Z1360
  have u91 := Z1361
  have u37 := Z1871
  have u101 := Z1872
  have u102 := (R u103 (R u101 Z1889 101) 103)
  have u97 := (R u103 (R u101 Z1894 101) 103)
  have u109 := (R u103 (R u101 Z1895 101) 103)
  have u117 := (R u103 (R u101 Z1896 101) 103)
  have u69 := (R u103 (R u101 Z1897 101) 103)
  have u39 := (R u103 Z1958 103)
  have u57 := Z2912
  have u121 := Z2913
  have u5 := (R (R (R (R Z4033 u8 8) u56 56) u72 72) u120 120)
  have u33 := (R (R (R (R Z4035 u8 8) u56 56) u72 72) u120 120)
  have u100 := (R (R (R (R (R Z4864 u8 8) u36 36) u56 56) u72 72) u120 120)
  have good : Claims4 f s26491 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z5540,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z1136,(R Z6805 u18 18),Z1136,Z1136⟩,⟨(R u37 Z2284 37),Z7387,(R u37 Z2284 37),(R u37 Z2284 37)⟩,(R Z3314 u120 120)⟩,⟨⟨(R u103 Z346 103),Z6067,(R u103 Z346 103),(R u103 Z346 103)⟩,⟨(R u27 Z1366 27),(R Z6954 u18 18),(R u27 Z1366 27),(R u27 Z1366 27)⟩,⟨Z2481,Z7654,Z2481,Z2481⟩,Z3619⟩,⟨⟨(R Z720 u74 74),Z6276,(R Z720 u74 74),(R Z720 u74 74)⟩,⟨Z1537,Z7080,Z1537,Z1537⟩,(R (R Z2777 u38 38) u56 56),Z3841⟩,⟨⟨Z927,Z6682,Z927,Z927⟩,⟨(R u100 Z1851 100),(R (R (R Z7214 u10 10) u18 18) u74 74),(R u100 Z1851 100),(R u100 Z1851 100)⟩,(R Z3099 u108 108),(R (R Z4857 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u34 (R u1 Z39 1) 34),Z5793,(R u34 (R u1 Z39 1) 34),(R u34 (R u1 Z39 1) 34)⟩,⟨(R u21 Z1164 21),Z6862,(R u21 Z1164 21),(R u21 Z1164 21)⟩,⟨(R Z2353 u38 38),Z7429,(R Z2353 u38 38),(R Z2353 u38 38)⟩,Z3372⟩,⟨⟨Z570,Z6126,Z570,Z570⟩,⟨(R u91 Z1390 91),Z7007,(R u91 Z1390 91),(R u91 Z1390 91)⟩,⟨(R Z2563 u18 18),Z7683,(R Z2563 u18 18),(R Z2563 u18 18)⟩,Z3665⟩,⟨⟨Z758,(R Z6354 u18 18),Z758,Z758⟩,⟨(R u27 Z1570 27),Z7137,(R u27 Z1570 27),(R u27 Z1570 27)⟩,(R (R Z2854 u117 117) u120 120),Z3890⟩,⟨⟨Z985,Z6728,Z985,Z985⟩,⟨(R u103 (R u101 Z1997 101) 103),(R (R Z7246 u10 10) u74 74),(R u103 (R u101 Z1997 101) 103),(R u103 (R u101 Z1997 101) 103)⟩,Z3173,(R (R (R (R Z4894 u8 8) u56 56) u72 72) u120 120)⟩⟩,⟨⟨⟨(R u65 Z117 65),(R (R Z5886 u10 10) u74 74),(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1206,Z6897,Z1206,Z1206⟩,⟨(R Z2403 u39 39),Z7478,(R Z2403 u39 39),(R Z2403 u39 39)⟩,Z3449⟩,⟨⟨(R Z642 u5 5),(R (R Z6188 u10 10) u74 74),(R Z642 u5 5),(R Z642 u5 5)⟩,⟨(R u91 Z1427 91),Z7031,(R u91 Z1427 91),(R u91 Z1427 91)⟩,⟨Z2618,Z7792,Z2618,Z2618⟩,Z3745⟩,⟨⟨(R Z798 u8 8),Z6464,(R Z798 u8 8),(R Z798 u8 8)⟩,⟨Z1626,Z7170,Z1626,Z1626⟩,(R u121 Z2941 121),(R (R Z4776 u8 8) u72 72)⟩,⟨⟨Z1029,(R (R Z6749 u10 10) u74 74),Z1029,Z1029⟩,⟨(R u121 Z2100 121),(R (R Z7279 u10 10) u74 74),(R u121 Z2100 121),(R u121 Z2100 121)⟩,Z3204,Z5026⟩⟩,⟨⟨⟨(R (R (R Z269 u5 5) u8 8) u38 38),Z6007,(R (R (R Z269 u5 5) u8 8) u38 38),(R (R (R Z269 u5 5) u8 8) u38 38)⟩,⟨(R u57 (R u27 Z1267 27) 57),(R (R Z6916 u10 10) u74 74),(R u57 (R u27 Z1267 27) 57),(R u57 (R u27 Z1267 27) 57)⟩,⟨Z2445,(R Z7533 u18 18),Z2445,Z2445⟩,Z3545⟩,⟨⟨Z685,(R (R Z6221 u10 10) u74 74),Z685,Z685⟩,⟨Z1511,(R (R Z7050 u10 10) u74 74),Z1511,Z1511⟩,⟨(R u100 Z2683 100),Z7840,(R u100 Z2683 100),(R u100 Z2683 100)⟩,Z3810⟩,⟨⟨Z826,Z6587,Z826,Z826⟩,⟨Z1654,(R (R Z7194 u10 10) u74 74),Z1654,Z1654⟩,(R u121 Z2980 121),(R (R Z4818 u8 8) u72 72)⟩,⟨⟨(R u21 (R Z1068 u5 5) 21),Z6774,(R u21 (R Z1068 u5 5) 21),(R u21 (R Z1068 u5 5) 21)⟩,⟨Z2222,(R Z7311 u18 18),Z2222,Z2222⟩,Z3267,Z5354⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),(R (R Z5582 u56 56) u120 120),(R u1 Z10 1),(R u1 Z10 1)⟩,⟨Z1140,Z6826,Z1140,Z1140⟩,⟨(R u37 Z2291 37),(R Z7400 u18 18),(R u37 Z2291 37),(R u37 Z2291 37)⟩,Z3321⟩,⟨⟨(R u65 Z450 65),Z6079,(R u65 Z450 65),(R u65 Z450 65)⟩,⟨(R u27 Z1377 27),Z6974,(R u27 Z1377 27),(R u27 Z1377 27)⟩,⟨(R Z2486 u108 108),Z7658,(R Z2486 u108 108),(R Z2486 u108 108)⟩,Z3635⟩,⟨⟨Z726,(R Z6294 u18 18),Z726,Z726⟩,⟨Z1544,(R Z7086 u18 18),Z1544,Z1544⟩,(R (R Z2801 u117 117) u120 120),Z3861⟩,⟨⟨Z932,Z6713,Z932,Z932⟩,⟨(R (R u100 (R Z1866 u98 98) 100) u108 108),(R (R Z7232 u10 10) u74 74),(R (R u100 (R Z1866 u98 98) 100) u108 108),(R (R u100 (R Z1866 u98 98) 100) u108 108)⟩,(R Z3103 u108 108),(R (R (R (R Z4872 u8 8) u56 56) u72 72) u120 120)⟩⟩,⟨⟨⟨(R u65 Z67 65),Z5820,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1180,Z6875,Z1180,Z1180⟩,⟨(R (R Z2376 u102 102) u109 109),Z7442,(R (R Z2376 u102 102) u109 109),(R (R Z2376 u102 102) u109 109)⟩,Z3378⟩,⟨⟨(R u44 Z585 44),Z6158,(R u44 Z585 44),(R u44 Z585 44)⟩,⟨Z1394,Z7012,Z1394,Z1394⟩,⟨Z2580,Z7719,Z2580,Z2580⟩,Z3689⟩,⟨⟨Z772,(R Z6365 u18 18),Z772,Z772⟩,⟨(R u91 Z1585 91),Z7143,(R u91 Z1585 91),(R u91 Z1585 91)⟩,(R u57 Z2929 57),(R (R Z4745 u8 8) u72 72)⟩,⟨⟨Z1008,Z6732,Z1008,Z1008⟩,⟨Z2011,(R (R Z7260 u10 10) u74 74),Z2011,Z2011⟩,Z3181,(R (R (R (R Z4900 u8 8) u56 56) u72 72) u120 120)⟩⟩,⟨⟨⟨(R (R Z163 u8 8) u36 36),Z5918,(R (R Z163 u8 8) u36 36),(R (R Z163 u8 8) u36 36)⟩,⟨(R (R Z1227 u8 8) u56 56),(R (R Z6901 u10 10) u74 74),(R (R Z1227 u8 8) u56 56),(R (R Z1227 u8 8) u56 56)⟩,⟨Z2418,Z7485,Z2418,Z2418⟩,Z3470⟩,⟨⟨(R Z665 u69 69),(R (R Z6198 u10 10) u74 74),(R Z665 u69 69),(R Z665 u69 69)⟩,⟨Z1447,Z7035,Z1447,Z1447⟩,⟨Z2627,Z7806,Z2627,Z2627⟩,Z3750⟩,⟨⟨(R Z803 u8 8),Z6486,(R Z803 u8 8),(R Z803 u8 8)⟩,⟨Z1640,(R (R Z7176 u10 10) u74 74),Z1640,Z1640⟩,(R u121 Z2945 121),(R (R Z4782 u8 8) u72 72)⟩,⟨⟨Z1033,(R (R Z6755 u10 10) u74 74),Z1033,Z1033⟩,⟨(R u44 (R u34 Z2119 34) 44),(R (R Z7283 u10 10) u74 74),(R u44 (R u34 Z2119 34) 44),(R u44 (R u34 Z2119 34) 44)⟩,Z3209,Z5072⟩⟩,⟨⟨⟨(R (R Z294 u69 69) u72 72),(R (R Z6035 u10 10) u74 74),(R (R Z294 u69 69) u72 72),(R (R Z294 u69 69) u72 72)⟩,⟨(R u121 (R u91 Z1293 91) 121),(R Z6932 u18 18),(R u121 (R u91 Z1293 91) 121),(R u121 (R u91 Z1293 91) 121)⟩,⟨Z2449,(R Z7540 u18 18),Z2449,Z2449⟩,Z3551⟩,⟨⟨(R Z694 u10 10),(R (R Z6225 u10 10) u74 74),(R Z694 u10 10),(R Z694 u10 10)⟩,⟨Z1517,Z7056,Z1517,Z1517⟩,⟨(R u100 Z2693 100),Z7847,(R u100 Z2693 100),(R u100 Z2693 100)⟩,Z3816⟩,⟨⟨Z830,Z6610,Z830,Z830⟩,⟨Z1658,(R (R Z7199 u10 10) u74 74),Z1658,Z1658⟩,(R u57 (R u27 Z3012 27) 57),(R (R Z4827 u8 8) u72 72)⟩,⟨⟨(R u21 Z1099 21),Z6782,(R u21 Z1099 21),(R u21 Z1099 21)⟩,⟨(R u44 Z2229 44),(R Z7317 u18 18),(R u44 Z2229 44),(R u44 Z2229 44)⟩,Z3274,(R (R Z5412 u56 56) u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z5677,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R Z1145 u85 85),Z6835,(R Z1145 u85 85),(R Z1145 u85 85)⟩,⟨Z2335,(R Z7406 u18 18),Z2335,Z2335⟩,Z3339⟩,⟨⟨(R u91 Z544 91),Z6098,(R u91 Z544 91),(R u91 Z544 91)⟩,⟨(R u91 Z1381 91),Z6979,(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨(R u121 Z2529 121),Z7664,(R u121 Z2529 121),(R u121 Z2529 121)⟩,Z3642⟩,⟨⟨Z738,Z6317,Z738,Z738⟩,⟨Z1549,(R Z7093 u18 18),Z1549,Z1549⟩,Z2806,Z3874⟩,⟨⟨(R u27 Z941 27),(R Z6717 u18 18),(R u27 Z941 27),(R u27 Z941 27)⟩,⟨(R u37 Z1885 37),(R (R Z7236 u10 10) u74 74),(R u37 Z1885 37),(R u37 Z1885 37)⟩,(R u57 Z3118 57),(R (R (R (R Z4879 u8 8) u56 56) u72 72) u120 120)⟩⟩,⟨⟨⟨(R u1 Z92 1),(R (R Z5853 u56 56) u120 120),(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R Z1195 u85 85),(R (R Z6884 u10 10) u74 74),(R Z1195 u85 85),(R Z1195 u85 85)⟩,⟨(R (R Z2380 u102 102) u109 109),Z7460,(R (R Z2380 u102 102) u109 109),(R (R Z2380 u102 102) u109 109)⟩,Z3385⟩,⟨⟨(R (R Z614 u74 74) u108 108),(R (R Z6173 u10 10) u74 74),(R (R Z614 u74 74) u108 108),(R (R Z614 u74 74) u108 108)⟩,⟨(R u27 Z1403 27),Z7022,(R u27 Z1403 27),(R u27 Z1403 27)⟩,⟨(R Z2590 u98 98),Z7774,(R Z2590 u98 98),(R Z2590 u98 98)⟩,Z3694⟩,⟨⟨Z776,(R Z6372 u18 18),Z776,Z776⟩,⟨(R u91 Z1592 91),Z7150,(R u91 Z1592 91),(R u91 Z1592 91)⟩,(R u121 Z2933 121),(R (R Z4761 u8 8) u72 72)⟩,⟨⟨Z1016,Z6737,Z1016,Z1016⟩,⟨(R (R (R (R Z2035 u8 8) u38 38) u39 39) u56 56),(R (R Z7264 u10 10) u74 74),(R (R (R (R Z2035 u8 8) u38 38) u39 39) u56 56),(R (R (R (R Z2035 u8 8) u38 38) u39 39) u56 56)⟩,Z3193,Z4957⟩⟩,⟨⟨⟨(R (R Z167 u8 8) u36 36),Z5953,(R (R Z167 u8 8) u36 36),(R (R Z167 u8 8) u36 36)⟩,⟨(R Z1248 u72 72),(R (R Z6906 u10 10) u74 74),(R Z1248 u72 72),(R Z1248 u72 72)⟩,⟨Z2437,(R Z7506 u18 18),Z2437,Z2437⟩,Z3509⟩,⟨⟨(R (R Z670 u69 69) u109 109),(R (R Z6204 u10 10) u74 74),(R (R Z670 u69 69) u109 109),(R (R Z670 u69 69) u109 109)⟩,⟨(R Z1495 u85 85),(R (R (R Z7039 u10 10) u18 18) u74 74),(R Z1495 u85 85),(R Z1495 u85 85)⟩,⟨Z2646,Z7811,Z2646,Z2646⟩,Z3756⟩,⟨⟨Z810,Z6525,Z810,Z810⟩,⟨Z1646,(R (R Z7183 u10 10) u74 74),Z1646,Z1646⟩,(R u57 Z2952 57),(R (R Z4796 u8 8) u72 72)⟩,⟨⟨Z1039,(R (R Z6760 u10 10) u74 74),Z1039,Z1039⟩,⟨(R (R (R Z2165 u74 74) u98 98) u108 108),(R (R Z7288 u10 10) u74 74),(R (R (R Z2165 u74 74) u98 98) u108 108),(R (R (R Z2165 u74 74) u98 98) u108 108)⟩,Z3234,Z5199⟩⟩,⟨⟨⟨(R (R Z298 u69 69) u102 102),(R Z6045 u18 18),(R (R Z298 u69 69) u102 102),(R (R Z298 u69 69) u102 102)⟩,⟨(R Z1330 u10 10),Z6941,(R Z1330 u10 10),(R Z1330 u10 10)⟩,⟨Z2455,(R Z7544 u18 18),Z2455,Z2455⟩,Z3575⟩,⟨⟨Z705,Z6233,Z705,Z705⟩,⟨Z1525,(R Z7068 u18 18),Z1525,Z1525⟩,(R u37 Z2712 37),Z3821⟩,⟨⟨(R u65 Z866 65),Z6620,(R u65 Z866 65),(R u65 Z866 65)⟩,⟨(R (R (R u34 (R Z1735 u33 33) 34) u36 36) u38 38),(R (R (R Z7204 u10 10) u18 18) u74 74),(R (R (R u34 (R Z1735 u33 33) 34) u36 36) u38 38),(R (R (R u34 (R Z1735 u33 33) 34) u36 36) u38 38)⟩,(R u121 (R u91 Z3038 91) 121),(R (R Z4842 u8 8) u72 72)⟩,⟨⟨Z1109,(R Z6794 u18 18),Z1109,Z1109⟩,⟨(R u44 Z2236 44),Z7338,(R u44 Z2236 44),(R u44 Z2236 44)⟩,(R Z3285 u56 56),Z5474⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R (R Z5747 u56 56) u120 120),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u21 Z1152 21),Z6857,(R u21 Z1152 21),(R u21 Z1152 21)⟩,⟨Z2345,(R Z7410 u18 18),Z2345,Z2345⟩,Z3353⟩,⟨⟨(R u91 Z555 91),Z6106,(R u91 Z555 91),(R u91 Z555 91)⟩,⟨(R u91 Z1385 91),Z7001,(R u91 Z1385 91),(R u91 Z1385 91)⟩,⟨(R u34 Z2547 34),Z7676,(R u34 Z2547 34),(R u34 Z2547 34)⟩,Z3649⟩,⟨⟨Z752,Z6331,Z752,Z752⟩,⟨(R u27 Z1554 27),Z7112,(R u27 Z1554 27),(R u27 Z1554 27)⟩,(R (R Z2829 u39 39) u56 56),Z3880⟩,⟨⟨(R u91 Z971 91),Z6723,(R u91 Z971 91),(R u91 Z971 91)⟩,⟨(R u103 (R u101 Z1987 101) 103),(R (R Z7242 u10 10) u74 74),(R u103 (R u101 Z1987 101) 103),(R u103 (R u101 Z1987 101) 103)⟩,(R u121 Z3144 121),(R (R Z4886 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u1 Z103 1),(R (R Z5869 u56 56) u120 120),(R u1 Z103 1),(R u1 Z103 1)⟩,⟨Z1199,Z6892,Z1199,Z1199⟩,⟨Z2392,Z7466,Z2392,Z2392⟩,Z3441⟩,⟨⟨Z621,(R (R (R Z6178 u10 10) u18 18) u74 74),Z621,Z621⟩,⟨(R u91 Z1423 91),Z7027,(R u91 Z1423 91),(R u91 Z1423 91)⟩,⟨Z2594,Z7785,Z2594,Z2594⟩,Z3727⟩,⟨⟨Z781,(R Z6393 u18 18),Z781,Z781⟩,⟨Z1606,Z7160,Z1606,Z1606⟩,(R u121 Z2937 121),(R (R Z4770 u8 8) u72 72)⟩,⟨⟨Z1025,Z6745,Z1025,Z1025⟩,⟨(R u57 Z2070 57),(R (R Z7269 u10 10) u74 74),(R u57 Z2070 57),(R u57 Z2070 57)⟩,Z3199,Z5021⟩⟩,⟨⟨⟨(R u100 Z183 100),(R (R Z5963 u10 10) u74 74),(R u100 Z183 100),(R u100 Z183 100)⟩,⟨(R (R Z1252 u72 72) u120 120),(R (R Z6912 u10 10) u74 74),(R (R Z1252 u72 72) u120 120),(R (R Z1252 u72 72) u120 120)⟩,⟨(R u44 Z2441 44),(R Z7513 u18 18),(R u44 Z2441 44),(R u44 Z2441 44)⟩,Z3521⟩,⟨⟨Z675,(R (R Z6214 u10 10) u74 74),Z675,Z675⟩,⟨Z1504,(R (R Z7045 u10 10) u74 74),Z1504,Z1504⟩,⟨Z2656,Z7835,Z2656,Z2656⟩,Z3784⟩,⟨⟨Z819,Z6578,Z819,Z819⟩,⟨Z1650,(R (R (R Z7188 u10 10) u18 18) u74 74),Z1650,Z1650⟩,(R u121 Z2975 121),(R (R Z4810 u8 8) u72 72)⟩,⟨⟨(R u21 (R Z1063 u5 5) 21),Z6767,(R u21 (R Z1063 u5 5) 21),(R u21 (R Z1063 u5 5) 21)⟩,⟨(R u44 Z2175 44),(R (R Z7292 u10 10) u74 74),(R u44 Z2175 44),(R u44 Z2175 44)⟩,Z3262,Z5282⟩⟩,⟨⟨⟨(R (R (R Z323 u5 5) u8 8) u39 39),Z6055,(R (R (R Z323 u5 5) u8 8) u39 39),(R (R (R Z323 u5 5) u8 8) u39 39)⟩,⟨Z1355,(R Z6948 u18 18),Z1355,Z1355⟩,⟨Z2469,(R Z7559 u18 18),Z2469,Z2469⟩,Z3596⟩,⟨⟨Z712,Z6249,Z712,Z712⟩,⟨Z1530,Z7076,Z1530,Z1530⟩,Z2753,Z3830⟩,⟨⟨Z918,Z6625,Z918,Z918⟩,⟨(R (R (R Z1787 u33 33) u36 36) u39 39),(R (R (R Z7210 u10 10) u18 18) u74 74),(R (R (R Z1787 u33 33) u36 36) u39 39),(R (R (R Z1787 u33 33) u36 36) u39 39)⟩,(R u44 Z3069 44),(R (R Z4850 u8 8) u72 72)⟩,⟨⟨Z1132,(R Z6800 u18 18),Z1132,Z1132⟩,⟨(R u44 (R Z2245 u36 36) 44),Z7368,(R u44 (R Z2245 u36 36) 44),(R u44 (R Z2245 u36 36) 44)⟩,Z3293,Z5533⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z5541,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z1137,Z6821,Z1137,Z1137⟩,⟨(R u37 Z2285 37),Z7389,(R u37 Z2285 37),(R u37 Z2285 37)⟩,(R Z3315 u120 120)⟩,⟨⟨(R (R Z347 u69 69) u72 72),Z6070,(R (R Z347 u69 69) u72 72),(R (R Z347 u69 69) u72 72)⟩,⟨(R u27 Z1367 27),(R Z6957 u18 18),(R u27 Z1367 27),(R u27 Z1367 27)⟩,⟨(R Z2482 u108 108),Z7655,(R Z2482 u108 108),(R Z2482 u108 108)⟩,Z3620⟩,⟨⟨(R Z722 u74 74),Z6285,(R Z722 u74 74),(R Z722 u74 74)⟩,⟨Z1538,Z7081,Z1538,Z1538⟩,(R Z2778 u38 38),Z3854⟩,⟨⟨Z929,Z6688,Z929,Z929⟩,⟨(R u100 Z1854 100),(R (R Z7227 u10 10) u74 74),(R u100 Z1854 100),(R u100 Z1854 100)⟩,Z3100,(R (R Z4858 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u34 (R u1 Z42 1) 34),Z5799,(R u34 (R u1 Z42 1) 34),(R u34 (R u1 Z42 1) 34)⟩,⟨Z1167,Z6869,Z1167,Z1167⟩,⟨(R Z2354 u38 38),Z7430,(R Z2354 u38 38),(R Z2354 u38 38)⟩,Z3373⟩,⟨⟨(R u44 Z574 44),Z6134,(R u44 Z574 44),(R u44 Z574 44)⟩,⟨(R u91 Z1391 91),Z7008,(R u91 Z1391 91),(R u91 Z1391 91)⟩,⟨Z2568,Z7699,Z2568,Z2568⟩,Z3666⟩,⟨⟨Z761,(R Z6355 u18 18),Z761,Z761⟩,⟨(R u27 Z1572 27),Z7139,(R u27 Z1572 27),(R u27 Z1572 27)⟩,(R u57 Z2918 57),Z3891⟩,⟨⟨Z989,Z6729,Z989,Z989⟩,⟨(R u103 (R u101 Z1998 101) 103),(R (R Z7247 u10 10) u74 74),(R u103 (R u101 Z1998 101) 103),(R u103 (R u101 Z1998 101) 103)⟩,Z3174,(R (R Z4895 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u65 Z118 65),Z5890,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R (R Z1224 u8 8) u56 56),Z6898,(R (R Z1224 u8 8) u56 56),(R (R Z1224 u8 8) u56 56)⟩,⟨(R Z2404 u39 39),Z7481,(R Z2404 u39 39),(R Z2404 u39 39)⟩,Z3456⟩,⟨⟨(R Z643 u5 5),(R (R Z6189 u10 10) u74 74),(R Z643 u5 5),(R Z643 u5 5)⟩,⟨(R u91 Z1429 91),Z7032,(R u91 Z1429 91),(R u91 Z1429 91)⟩,⟨Z2621,Z7794,Z2621,Z2621⟩,Z3746⟩,⟨⟨(R Z799 u8 8),Z6469,(R Z799 u8 8),(R Z799 u8 8)⟩,⟨Z1629,Z7171,Z1629,Z1629⟩,(R u121 Z2942 121),(R (R Z4777 u8 8) u72 72)⟩,⟨⟨Z1030,(R (R (R Z6750 u10 10) u18 18) u74 74),Z1030,Z1030⟩,⟨(R u121 Z2106 121),(R (R Z7280 u10 10) u74 74),(R u121 Z2106 121),(R u121 Z2106 121)⟩,Z3206,Z5029⟩⟩,⟨⟨⟨(R (R (R Z270 u5 5) u8 8) u38 38),Z6030,(R (R (R Z270 u5 5) u8 8) u38 38),(R (R (R Z270 u5 5) u8 8) u38 38)⟩,⟨(R u57 (R u27 Z1269 27) 57),Z6923,(R u57 (R u27 Z1269 27) 57),(R u57 (R u27 Z1269 27) 57)⟩,⟨(R u44 Z2446 44),(R Z7535 u18 18),(R u44 Z2446 44),(R u44 Z2446 44)⟩,Z3546⟩,⟨⟨Z686,(R (R Z6222 u10 10) u74 74),Z686,Z686⟩,⟨Z1514,(R (R Z7051 u10 10) u74 74),Z1514,Z1514⟩,⟨(R u100 Z2687 100),Z7843,(R u100 Z2687 100),(R u100 Z2687 100)⟩,Z3811⟩,⟨⟨(R Z827 u72 72),Z6590,(R Z827 u72 72),(R Z827 u72 72)⟩,⟨Z1655,(R (R Z7196 u10 10) u74 74),Z1655,Z1655⟩,(R u121 Z2981 121),(R (R Z4819 u8 8) u72 72)⟩,⟨⟨Z1095,Z6775,Z1095,Z1095⟩,⟨(R u44 Z2224 44),(R Z7312 u18 18),(R u44 Z2224 44),(R u44 Z2224 44)⟩,Z3268,Z5395⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R (R Z5583 u56 56) u120 120),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z1141,Z6827,Z1141,Z1141⟩,⟨(R u37 Z2296 37),(R Z7402 u18 18),(R u37 Z2296 37),(R u37 Z2296 37)⟩,Z3322⟩,⟨⟨(R Z455 u74 74),Z6085,(R Z455 u74 74),(R Z455 u74 74)⟩,⟨(R u91 Z1378 91),Z6976,(R u91 Z1378 91),(R u91 Z1378 91)⟩,⟨(R u57 Z2490 57),Z7661,(R u57 Z2490 57),(R u57 Z2490 57)⟩,Z3637⟩,⟨⟨Z728,Z6303,Z728,Z728⟩,⟨Z1545,(R Z7087 u18 18),Z1545,Z1545⟩,(R (R (R Z2802 u102 102) u117 117) u120 120),Z3866⟩,⟨⟨Z933,(R (R Z6714 u10 10) u74 74),Z933,Z933⟩,⟨(R u100 (R Z1867 u98 98) 100),(R (R Z7233 u10 10) u74 74),(R u100 (R Z1867 u98 98) 100),(R u100 (R Z1867 u98 98) 100)⟩,(R u57 Z3106 57),(R (R Z4874 u8 8) u72 72)⟩⟩,⟨⟨⟨(R (R Z87 u74 74) u98 98),(R (R Z5847 u56 56) u120 120),(R (R Z87 u74 74) u98 98),(R (R Z87 u74 74) u98 98)⟩,⟨Z1181,Z6876,Z1181,Z1181⟩,⟨(R (R Z2377 u102 102) u109 109),Z7453,(R (R Z2377 u102 102) u109 109),(R (R Z2377 u102 102) u109 109)⟩,Z3380⟩,⟨⟨Z596,Z6162,Z596,Z596⟩,⟨(R u27 Z1398 27),Z7013,(R u27 Z1398 27),(R u27 Z1398 27)⟩,⟨Z2582,Z7721,Z2582,Z2582⟩,Z3690⟩,⟨⟨Z773,(R Z6366 u18 18),Z773,Z773⟩,⟨(R u91 Z1586 91),Z7144,(R u91 Z1586 91),(R u91 Z1586 91)⟩,(R u121 Z2930 121),(R (R (R (R Z4747 u8 8) u56 56) u72 72) u120 120)⟩,⟨⟨(R Z1011 u18 18),Z6733,(R Z1011 u18 18),(R Z1011 u18 18)⟩,⟨(R (R (R (R Z2032 u36 36) u38 38) u39 39) u56 56),(R (R Z7261 u10 10) u74 74),(R (R (R (R Z2032 u36 36) u38 38) u39 39) u56 56),(R (R (R (R Z2032 u36 36) u38 38) u39 39) u56 56)⟩,Z3186,(R (R Z4901 u8 8) u72 72)⟩⟩,⟨⟨⟨(R (R Z164 u8 8) u36 36),Z5930,(R (R Z164 u8 8) u36 36),(R (R Z164 u8 8) u36 36)⟩,⟨Z1229,(R (R Z6902 u10 10) u74 74),Z1229,Z1229⟩,⟨(R Z2431 u109 109),Z7486,(R Z2431 u109 109),(R Z2431 u109 109)⟩,Z3472⟩,⟨⟨(R (R Z666 u69 69) u109 109),(R (R Z6201 u10 10) u74 74),(R (R Z666 u69 69) u109 109),(R (R Z666 u69 69) u109 109)⟩,⟨(R u21 Z1455 21),Z7036,(R u21 Z1455 21),(R u21 Z1455 21)⟩,⟨Z2641,Z7807,Z2641,Z2641⟩,Z3752⟩,⟨⟨Z804,Z6498,Z804,Z804⟩,⟨Z1641,(R (R Z7177 u10 10) u74 74),Z1641,Z1641⟩,Z2946,(R (R Z4783 u8 8) u72 72)⟩,⟨⟨Z1034,(R (R Z6756 u10 10) u74 74),Z1034,Z1034⟩,⟨(R u34 Z2122 34),(R (R Z7284 u10 10) u74 74),(R u34 Z2122 34),(R u34 Z2122 34)⟩,Z3210,Z5147⟩⟩,⟨⟨⟨(R (R (R Z295 u69 69) u72 72) u102 102),(R (R Z6036 u10 10) u74 74),(R (R (R Z295 u69 69) u72 72) u102 102),(R (R (R Z295 u69 69) u72 72) u102 102)⟩,⟨(R u121 (R u91 Z1295 91) 121),Z6934,(R u121 (R u91 Z1295 91) 121),(R u121 (R u91 Z1295 91) 121)⟩,⟨Z2450,(R Z7541 u18 18),Z2450,Z2450⟩,Z3569⟩,⟨⟨Z699,(R (R Z6226 u10 10) u74 74),Z699,Z699⟩,⟨Z1521,Z7057,Z1521,Z1521⟩,⟨(R Z2695 u120 120),Z7848,(R Z2695 u120 120),(R Z2695 u120 120)⟩,Z3817⟩,⟨⟨(R u21 (R u1 Z842 1) 21),Z6613,(R u21 (R u1 Z842 1) 21),(R u21 (R u1 Z842 1) 21)⟩,⟨(R u34 Z1732 34),(R (R Z7200 u10 10) u74 74),(R u34 Z1732 34),(R u34 Z1732 34)⟩,(R u57 (R u27 Z3014 27) 57),(R (R (R (R Z4834 u8 8) u56 56) u72 72) u120 120)⟩,⟨⟨(R u21 Z1103 21),Z6785,(R u21 Z1103 21),(R u21 Z1103 21)⟩,⟨(R u44 Z2230 44),(R Z7318 u18 18),(R u44 Z2230 44),(R u44 Z2230 44)⟩,Z3276,Z5422⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z5718,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R Z1146 u85 85),Z6837,(R Z1146 u85 85),(R Z1146 u85 85)⟩,⟨Z2336,(R Z7407 u18 18),Z2336,Z2336⟩,Z3341⟩,⟨⟨(R u91 Z548 91),(R (R Z6101 u10 10) u74 74),(R u91 Z548 91),(R u91 Z548 91)⟩,⟨(R u91 Z1382 91),Z6980,(R u91 Z1382 91),(R u91 Z1382 91)⟩,⟨(R (R Z2537 u97 97) u117 117),Z7665,(R (R Z2537 u97 97) u117 117),(R (R Z2537 u97 97) u117 117)⟩,Z3644⟩,⟨⟨Z739,Z6318,Z739,Z739⟩,⟨Z1550,(R Z7094 u18 18),Z1550,Z1550⟩,Z2817,Z3875⟩,⟨⟨(R u27 Z945 27),Z6719,(R u27 Z945 27),(R u27 Z945 27)⟩,⟨(R (R (R u37 (R (R Z1888 u5 5) u33 33) 37) u38 38) u39 39),(R (R Z7237 u10 10) u74 74),(R (R (R u37 (R (R Z1888 u5 5) u33 33) 37) u38 38) u39 39),(R (R (R u37 (R (R Z1888 u5 5) u33 33) 37) u38 38) u39 39)⟩,(R u57 Z3124 57),(R (R Z4880 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u1 Z99 1),(R (R Z5857 u56 56) u120 120),(R u1 Z99 1),(R u1 Z99 1)⟩,⟨(R Z1196 u85 85),(R Z6887 u18 18),(R Z1196 u85 85),(R Z1196 u85 85)⟩,⟨Z2382,Z7463,Z2382,Z2382⟩,Z3386⟩,⟨⟨(R (R Z615 u74 74) u108 108),(R (R Z6174 u10 10) u74 74),(R (R Z615 u74 74) u108 108),(R (R Z615 u74 74) u108 108)⟩,⟨(R u27 Z1404 27),Z7023,(R u27 Z1404 27),(R u27 Z1404 27)⟩,⟨(R Z2591 u98 98),Z7775,(R Z2591 u98 98),(R Z2591 u98 98)⟩,Z3696⟩,⟨⟨Z777,(R Z6378 u18 18),Z777,Z777⟩,⟨(R u91 Z1596 91),Z7151,(R u91 Z1596 91),(R u91 Z1596 91)⟩,(R u121 Z2934 121),(R (R (R (R Z4764 u8 8) u56 56) u72 72) u120 120)⟩,⟨⟨Z1018,Z6740,Z1018,Z1018⟩,⟨(R (R (R (R Z2036 u8 8) u36 36) u39 39) u56 56),(R (R Z7266 u10 10) u74 74),(R (R (R (R Z2036 u8 8) u36 36) u39 39) u56 56),(R (R (R (R Z2036 u8 8) u36 36) u39 39) u56 56)⟩,Z3195,Z4968⟩⟩,⟨⟨⟨(R u100 Z176 100),Z5955,(R u100 Z176 100),(R u100 Z176 100)⟩,⟨(R Z1249 u120 120),(R (R Z6908 u10 10) u74 74),(R Z1249 u120 120),(R Z1249 u120 120)⟩,⟨Z2438,(R Z7507 u18 18),Z2438,Z2438⟩,Z3512⟩,⟨⟨Z671,(R (R Z6209 u10 10) u74 74),Z671,Z671⟩,⟨(R Z1498 u85 85),(R (R Z7041 u10 10) u74 74),(R Z1498 u85 85),(R Z1498 u85 85)⟩,⟨Z2647,Z7817,Z2647,Z2647⟩,Z3763⟩,⟨⟨Z813,Z6569,Z813,Z813⟩,⟨Z1647,(R (R Z7185 u10 10) u74 74),Z1647,Z1647⟩,(R u57 Z2954 57),(R (R Z4804 u8 8) u72 72)⟩,⟨⟨Z1040,(R (R Z6761 u10 10) u74 74),Z1040,Z1040⟩,⟨(R (R (R Z2167 u74 74) u98 98) u108 108),(R (R Z7289 u10 10) u74 74),(R (R (R Z2167 u74 74) u98 98) u108 108),(R (R (R Z2167 u74 74) u98 98) u108 108)⟩,Z3258,Z5201⟩⟩,⟨⟨⟨Z300,(R Z6047 u18 18),Z300,Z300⟩,⟨Z1344,Z6942,Z1344,Z1344⟩,⟨Z2463,(R Z7552 u18 18),Z2463,Z2463⟩,Z3577⟩,⟨⟨Z706,(R Z6237 u18 18),Z706,Z706⟩,⟨Z1527,Z7070,Z1527,Z1527⟩,(R u37 Z2714 37),Z3823⟩,⟨⟨(R Z878 u85 85),Z6621,(R Z878 u85 85),(R Z878 u85 85)⟩,⟨(R (R u34 (R Z1737 u33 33) 34) u38 38),(R (R (R Z7206 u10 10) u18 18) u74 74),(R (R u34 (R Z1737 u33 33) 34) u38 38),(R (R u34 (R Z1737 u33 33) 34) u38 38)⟩,(R u121 (R u91 Z3040 91) 121),(R (R (R (R Z4845 u8 8) u56 56) u72 72) u120 120)⟩,⟨⟨Z1110,(R Z6795 u18 18),Z1110,Z1110⟩,⟨(R u44 Z2239 44),Z7339,(R u44 Z2239 44),(R u44 Z2239 44)⟩,(R Z3288 u56 56),(R (R Z5490 u56 56) u120 120)⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u69 69) u97 97),(R (R Z5749 u56 56) u120 120),(R (R (R u65 Z34 65) u69 69) u97 97),(R (R (R u65 Z34 65) u69 69) u97 97)⟩,⟨Z1158,Z6858,Z1158,Z1158⟩,⟨Z2348,Z7425,Z2348,Z2348⟩,Z3355⟩,⟨⟨(R u91 Z557 91),Z6110,(R u91 Z557 91),(R u91 Z557 91)⟩,⟨(R u91 Z1387 91),Z7003,(R u91 Z1387 91),(R u91 Z1387 91)⟩,⟨(R u34 Z2553 34),Z7678,(R u34 Z2553 34),(R u34 Z2553 34)⟩,Z3651⟩,⟨⟨Z753,Z6333,Z753,Z753⟩,⟨(R u27 Z1560 27),Z7114,(R u27 Z1560 27),(R u27 Z1560 27)⟩,(R (R Z2830 u39 39) u56 56),Z3881⟩,⟨⟨(R u91 Z973 91),Z6725,(R u91 Z973 91),(R u91 Z973 91)⟩,⟨(R u103 (R u101 Z1988 101) 103),(R (R Z7243 u10 10) u74 74),(R u103 (R u101 Z1988 101) 103),(R u103 (R u101 Z1988 101) 103)⟩,Z3158,(R (R Z4887 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u1 Z104 1),(R (R Z5870 u56 56) u120 120),(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R Z1200 u85 85),Z6893,(R Z1200 u85 85),(R Z1200 u85 85)⟩,⟨Z2394,Z7474,Z2394,Z2394⟩,Z3443⟩,⟨⟨Z634,(R (R Z6185 u10 10) u74 74),Z634,Z634⟩,⟨(R u91 Z1424 91),Z7028,(R u91 Z1424 91),(R u91 Z1424 91)⟩,⟨Z2600,Z7787,Z2600,Z2600⟩,Z3729⟩,⟨⟨Z783,(R Z6397 u18 18),Z783,Z783⟩,⟨Z1620,Z7163,Z1620,Z1620⟩,(R u121 Z2938 121),(R (R Z4771 u8 8) u72 72)⟩,⟨⟨Z1026,Z6746,Z1026,Z1026⟩,⟨(R u57 Z2076 57),(R (R Z7270 u10 10) u74 74),(R u57 Z2076 57),(R u57 Z2076 57)⟩,Z3200,Z5022⟩⟩,⟨⟨⟨(R u100 Z187 100),Z5969,(R u100 Z187 100),(R u100 Z187 100)⟩,⟨(R (R Z1253 u72 72) u120 120),(R (R Z6913 u10 10) u74 74),(R (R Z1253 u72 72) u120 120),(R (R Z1253 u72 72) u120 120)⟩,⟨(R u44 Z2442 44),(R Z7516 u18 18),(R u44 Z2442 44),(R u44 Z2442 44)⟩,Z3524⟩,⟨⟨Z679,(R (R Z6218 u10 10) u74 74),Z679,Z679⟩,⟨Z1506,(R (R Z7047 u10 10) u74 74),Z1506,Z1506⟩,⟨Z2662,Z7836,Z2662,Z2662⟩,Z3786⟩,⟨⟨Z822,Z6579,Z822,Z822⟩,⟨Z1651,(R (R Z7190 u10 10) u74 74),Z1651,Z1651⟩,(R u121 Z2976 121),(R (R Z4813 u8 8) u72 72)⟩,⟨⟨(R u21 (R Z1065 u5 5) 21),Z6768,(R u21 (R Z1065 u5 5) 21),(R u21 (R Z1065 u5 5) 21)⟩,⟨(R Z2217 u108 108),Z7299,(R Z2217 u108 108),(R Z2217 u108 108)⟩,Z3263,Z5292⟩⟩,⟨⟨⟨(R (R (R Z324 u5 5) u8 8) u39 39),Z6058,(R (R (R Z324 u5 5) u8 8) u39 39),(R (R (R Z324 u5 5) u8 8) u39 39)⟩,⟨(R Z1356 u74 74),(R Z6950 u18 18),(R Z1356 u74 74),(R Z1356 u74 74)⟩,⟨Z2475,(R Z7560 u18 18),Z2475,Z2475⟩,Z3599⟩,⟨⟨Z713,Z6258,Z713,Z713⟩,⟨Z1533,Z7077,Z1533,Z1533⟩,Z2758,Z3833⟩,⟨⟨Z922,Z6665,Z922,Z922⟩,⟨(R (R (R Z1788 u33 33) u36 36) u39 39),(R (R (R Z7211 u10 10) u18 18) u74 74),(R (R (R Z1788 u33 33) u36 36) u39 39),(R (R (R Z1788 u33 33) u36 36) u39 39)⟩,Z3074,(R (R Z4852 u8 8) u72 72)⟩,⟨⟨Z1133,(R Z6801 u18 18),Z1133,Z1133⟩,⟨(R u44 (R Z2248 u36 36) 44),Z7371,(R u44 (R Z2248 u36 36) 44),(R u44 (R Z2248 u36 36) 44)⟩,Z3303,Z5534⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z5552,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z1138,Z6823,Z1138,Z1138⟩,⟨(R u37 Z2287 37),Z7390,(R u37 Z2287 37),(R u37 Z2287 37)⟩,(R Z3316 u120 120)⟩,⟨⟨(R u65 Z443 65),Z6077,(R u65 Z443 65),(R u65 Z443 65)⟩,⟨(R u27 Z1368 27),(R Z6958 u18 18),(R u27 Z1368 27),(R u27 Z1368 27)⟩,⟨(R Z2483 u108 108),Z7656,(R Z2483 u108 108),(R Z2483 u108 108)⟩,Z3632⟩,⟨⟨(R Z723 u74 74),Z6286,(R Z723 u74 74),(R Z723 u74 74)⟩,⟨Z1539,(R Z7083 u18 18),Z1539,Z1539⟩,Z2797,Z3859⟩,⟨⟨Z930,Z6710,Z930,Z930⟩,⟨(R u100 Z1863 100),(R (R Z7229 u10 10) u74 74),(R u100 Z1863 100),(R u100 Z1863 100)⟩,(R Z3101 u108 108),(R (R Z4869 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u65 Z62 65),Z5800,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1168,Z6871,Z1168,Z1168⟩,⟨(R Z2355 u38 38),Z7431,(R Z2355 u38 38),(R Z2355 u38 38)⟩,Z3375⟩,⟨⟨Z582,Z6138,Z582,Z582⟩,⟨(R u91 Z1392 91),Z7010,(R u91 Z1392 91),(R u91 Z1392 91)⟩,⟨Z2571,Z7701,Z2571,Z2571⟩,Z3668⟩,⟨⟨Z763,(R Z6357 u18 18),Z763,Z763⟩,⟨(R u91 Z1580 91),Z7140,(R u91 Z1580 91),(R u91 Z1580 91)⟩,(R u57 Z2920 57),(R (R Z4734 u8 8) u72 72)⟩,⟨⟨Z995,Z6730,Z995,Z995⟩,⟨(R u103 (R u101 Z1999 101) 103),(R (R Z7257 u10 10) u74 74),(R u103 (R u101 Z1999 101) 103),(R u103 (R u101 Z1999 101) 103)⟩,Z3178,(R (R (R (R Z4898 u8 8) u56 56) u72 72) u120 120)⟩⟩,⟨⟨⟨(R u65 Z125 65),Z5894,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨(R (R Z1225 u8 8) u56 56),Z6899,(R (R Z1225 u8 8) u56 56),(R (R Z1225 u8 8) u56 56)⟩,⟨(R Z2406 u39 39),Z7482,(R Z2406 u39 39),(R Z2406 u39 39)⟩,Z3463⟩,⟨⟨(R Z644 u5 5),(R (R Z6190 u10 10) u74 74),(R Z644 u5 5),(R Z644 u5 5)⟩,⟨(R u91 Z1430 91),Z7033,(R u91 Z1430 91),(R u91 Z1430 91)⟩,⟨Z2623,Z7795,Z2623,Z2623⟩,Z3747⟩,⟨⟨(R Z801 u8 8),Z6471,(R Z801 u8 8),(R Z801 u8 8)⟩,⟨Z1634,(R (R Z7173 u10 10) u74 74),Z1634,Z1634⟩,(R u121 Z2943 121),(R (R (R (R Z4780 u8 8) u56 56) u72 72) u120 120)⟩,⟨⟨Z1031,(R (R Z6752 u10 10) u74 74),Z1031,Z1031⟩,⟨(R (R Z2112 u97 97) u109 109),(R (R Z7281 u10 10) u74 74),(R (R Z2112 u97 97) u109 109),(R (R Z2112 u97 97) u109 109)⟩,Z3207,Z5033⟩⟩,⟨⟨⟨(R (R (R Z271 u5 5) u8 8) u38 38),(R (R Z6033 u10 10) u74 74),(R (R (R Z271 u5 5) u8 8) u38 38),(R (R (R Z271 u5 5) u8 8) u38 38)⟩,⟨(R u57 (R u27 Z1270 27) 57),Z6924,(R u57 (R u27 Z1270 27) 57),(R u57 (R u27 Z1270 27) 57)⟩,⟨(R u44 Z2447 44),(R Z7536 u18 18),(R u44 Z2447 44),(R u44 Z2447 44)⟩,Z3547⟩,⟨⟨Z687,(R (R Z6223 u10 10) u74 74),Z687,Z687⟩,⟨Z1515,(R (R Z7052 u10 10) u74 74),Z1515,Z1515⟩,⟨Z2688,Z7844,Z2688,Z2688⟩,Z3813⟩,⟨⟨(R Z828 u72 72),Z6605,(R Z828 u72 72),(R Z828 u72 72)⟩,⟨Z1656,(R (R Z7197 u10 10) u74 74),Z1656,Z1656⟩,(R u121 Z2982 121),(R (R (R (R Z4822 u8 8) u56 56) u72 72) u120 120)⟩,⟨⟨(R u21 Z1097 21),Z6776,(R u21 Z1097 21),(R u21 Z1097 21)⟩,⟨(R u44 Z2226 44),(R Z7314 u18 18),(R u44 Z2226 44),(R u44 Z2226 44)⟩,Z3270,(R (R Z5404 u56 56) u120 120)⟩⟩⟩,⟨⟨⟨⟨(R (R (R u1 Z18 1) u5 5) u33 33),Z5607,(R (R (R u1 Z18 1) u5 5) u33 33),(R (R (R u1 Z18 1) u5 5) u33 33)⟩,⟨(R Z1142 u85 85),Z6830,(R Z1142 u85 85),(R Z1142 u85 85)⟩,⟨Z2329,(R Z7403 u18 18),Z2329,Z2329⟩,Z3326⟩,⟨⟨(R u27 Z518 27),Z6088,(R u27 Z518 27),(R u27 Z518 27)⟩,⟨(R u91 Z1379 91),Z6977,(R u91 Z1379 91),(R u91 Z1379 91)⟩,⟨(R u57 Z2499 57),Z7662,(R u57 Z2499 57),(R u57 Z2499 57)⟩,Z3639⟩,⟨⟨Z732,Z6313,Z732,Z732⟩,⟨Z1547,(R Z7090 u18 18),Z1547,Z1547⟩,(R (R (R Z2803 u102 102) u117 117) u120 120),Z3868⟩,⟨⟨Z934,Z6715,Z934,Z934⟩,⟨(R (R u100 (R Z1868 u98 98) 100) u108 108),(R (R Z7234 u10 10) u74 74),(R (R u100 (R Z1868 u98 98) 100) u108 108),(R (R u100 (R Z1868 u98 98) 100) u108 108)⟩,(R u57 Z3112 57),(R (R Z4876 u8 8) u72 72)⟩⟩,⟨⟨⟨Z88,(R (R Z5848 u56 56) u120 120),Z88,Z88⟩,⟨Z1182,Z6878,Z1182,Z1182⟩,⟨(R Z2378 u109 109),Z7455,(R Z2378 u109 109),(R Z2378 u109 109)⟩,Z3382⟩,⟨⟨Z608,(R (R Z6169 u10 10) u74 74),Z608,Z608⟩,⟨(R u27 Z1399 27),Z7014,(R u27 Z1399 27),(R u27 Z1399 27)⟩,⟨Z2585,Z7770,Z2585,Z2585⟩,Z3691⟩,⟨⟨Z774,(R Z6369 u18 18),Z774,Z774⟩,⟨(R u91 Z1590 91),Z7146,(R u91 Z1590 91),(R u91 Z1590 91)⟩,(R u121 Z2931 121),(R (R Z4751 u8 8) u72 72)⟩,⟨⟨(R Z1013 u18 18),(R Z6734 u18 18),(R Z1013 u18 18),(R Z1013 u18 18)⟩,⟨(R (R (R (R Z2033 u8 8) u36 36) u38 38) u39 39),(R (R Z7262 u10 10) u74 74),(R (R (R (R Z2033 u8 8) u36 36) u38 38) u39 39),(R (R (R (R Z2033 u8 8) u36 36) u38 38) u39 39)⟩,Z3187,(R (R Z4902 u8 8) u72 72)⟩⟩,⟨⟨⟨(R Z165 u36 36),Z5938,(R Z165 u36 36),(R Z165 u36 36)⟩,⟨Z1232,(R (R (R Z6903 u10 10) u18 18) u74 74),Z1232,Z1232⟩,⟨Z2435,(R Z7503 u18 18),Z2435,Z2435⟩,Z3475⟩,⟨⟨(R (R Z668 u69 69) u109 109),(R (R Z6202 u10 10) u74 74),(R (R Z668 u69 69) u109 109),(R (R Z668 u69 69) u109 109)⟩,⟨Z1470,(R (R Z7037 u10 10) u74 74),Z1470,Z1470⟩,⟨Z2642,Z7809,Z2642,Z2642⟩,Z3753⟩,⟨⟨Z806,Z6509,Z806,Z806⟩,⟨Z1642,(R (R Z7180 u10 10) u74 74),Z1642,Z1642⟩,(R u57 Z2947 57),(R (R Z4791 u8 8) u72 72)⟩,⟨⟨Z1035,(R (R Z6758 u10 10) u74 74),Z1035,Z1035⟩,⟨(R u44 (R u34 Z2128 34) 44),(R (R Z7285 u10 10) u74 74),(R u44 (R u34 Z2128 34) 44),(R u44 (R u34 Z2128 34) 44)⟩,Z3211,Z5158⟩⟩,⟨⟨⟨(R (R (R Z296 u69 69) u72 72) u102 102),Z6041,(R (R (R Z296 u69 69) u72 72) u102 102),(R (R (R Z296 u69 69) u72 72) u102 102)⟩,⟨(R u121 (R u91 Z1296 91) 121),Z6938,(R u121 (R u91 Z1296 91) 121),(R u121 (R u91 Z1296 91) 121)⟩,⟨(R u44 Z2452 44),(R Z7542 u18 18),(R u44 Z2452 44),(R u44 Z2452 44)⟩,Z3572⟩,⟨⟨Z700,(R (R Z6229 u10 10) u74 74),Z700,Z700⟩,⟨Z1522,Z7060,Z1522,Z1522⟩,⟨(R u37 Z2703 37),Z7850,(R u37 Z2703 37),(R u37 Z2703 37)⟩,Z3818⟩,⟨⟨(R u21 (R u1 Z849 1) 21),Z6616,(R u21 (R u1 Z849 1) 21),(R u21 (R u1 Z849 1) 21)⟩,⟨(R (R (R u34 (R Z1733 u33 33) 34) u36 36) u38 38),(R (R Z7201 u10 10) u74 74),(R (R (R u34 (R Z1733 u33 33) 34) u36 36) u38 38),(R (R (R u34 (R Z1733 u33 33) 34) u36 36) u38 38)⟩,(R u57 (R u27 Z3015 27) 57),(R (R Z4838 u8 8) u72 72)⟩,⟨⟨(R u21 Z1104 21),Z6788,(R u21 Z1104 21),(R u21 Z1104 21)⟩,⟨(R u44 Z2233 44),(R Z7319 u18 18),(R u44 Z2233 44),(R u44 Z2233 44)⟩,Z3277,(R (R Z5427 u56 56) u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R Z5734 u56 56) u120 120),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1148,Z6850,Z1148,Z1148⟩,⟨Z2341,(R Z7408 u18 18),Z2341,Z2341⟩,Z3351⟩,⟨⟨(R u91 Z550 91),(R (R Z6102 u10 10) u74 74),(R u91 Z550 91),(R u91 Z550 91)⟩,⟨(R u91 Z1383 91),Z6983,(R u91 Z1383 91),(R u91 Z1383 91)⟩,⟨Z2541,Z7673,Z2541,Z2541⟩,Z3645⟩,⟨⟨Z747,Z6325,Z747,Z747⟩,⟨Z1551,Z7109,Z1551,Z1551⟩,Z2821,Z3876⟩,⟨⟨(R u27 Z954 27),Z6720,(R u27 Z954 27),(R u27 Z954 27)⟩,⟨(R u103 (R u101 Z1985 101) 103),(R (R Z7239 u10 10) u74 74),(R u103 (R u101 Z1985 101) 103),(R u103 (R u101 Z1985 101) 103)⟩,(R u121 Z3132 121),(R (R Z4882 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u1 Z100 1),(R (R Z5863 u56 56) u120 120),(R u1 Z100 1),(R u1 Z100 1)⟩,⟨(R Z1197 u85 85),Z6889,(R Z1197 u85 85),(R Z1197 u85 85)⟩,⟨Z2388,Z7464,Z2388,Z2388⟩,Z3388⟩,⟨⟨(R (R Z617 u74 74) u108 108),(R (R Z6175 u10 10) u74 74),(R (R Z617 u74 74) u108 108),(R (R Z617 u74 74) u108 108)⟩,⟨(R u91 Z1421 91),Z7024,(R u91 Z1421 91),(R u91 Z1421 91)⟩,⟨(R Z2592 u98 98),Z7782,(R Z2592 u98 98),(R Z2592 u98 98)⟩,Z3697⟩,⟨⟨Z778,(R Z6382 u18 18),Z778,Z778⟩,⟨(R u91 Z1597 91),Z7158,(R u91 Z1597 91),(R u91 Z1597 91)⟩,(R u121 Z2935 121),(R (R Z4765 u8 8) u72 72)⟩,⟨⟨Z1021,Z6742,Z1021,Z1021⟩,⟨(R (R (R (R Z2037 u8 8) u36 36) u38 38) u56 56),(R (R Z7267 u10 10) u74 74),(R (R (R (R Z2037 u8 8) u36 36) u38 38) u56 56),(R (R (R (R Z2037 u8 8) u36 36) u38 38) u56 56)⟩,Z3196,(R (R Z5008 u56 56) u120 120)⟩⟩,⟨⟨⟨(R u100 Z177 100),(R (R Z5961 u10 10) u74 74),(R u100 Z177 100),(R u100 Z177 100)⟩,⟨(R (R Z1250 u72 72) u120 120),(R (R Z6909 u10 10) u74 74),(R (R Z1250 u72 72) u120 120),(R (R Z1250 u72 72) u120 120)⟩,⟨Z2439,(R Z7509 u18 18),Z2439,Z2439⟩,Z3517⟩,⟨⟨Z673,(R (R Z6210 u10 10) u74 74),Z673,Z673⟩,⟨(R Z1499 u85 85),(R (R Z7042 u10 10) u74 74),(R Z1499 u85 85),(R Z1499 u85 85)⟩,⟨Z2649,Z7833,Z2649,Z2649⟩,Z3776⟩,⟨⟨Z815,Z6570,Z815,Z815⟩,⟨Z1648,(R (R Z7186 u10 10) u74 74),Z1648,Z1648⟩,(R u121 Z2973 121),(R (R Z4806 u8 8) u72 72)⟩,⟨⟨(R u21 Z1044 21),(R (R Z6762 u10 10) u74 74),(R u21 Z1044 21),(R u21 Z1044 21)⟩,⟨(R (R Z2168 u74 74) u98 98),(R (R Z7290 u10 10) u74 74),(R (R Z2168 u74 74) u98 98),(R (R Z2168 u74 74) u98 98)⟩,Z3259,Z5261⟩⟩,⟨⟨⟨(R (R Z321 u5 5) u8 8),Z6053,(R (R Z321 u5 5) u8 8),(R (R Z321 u5 5) u8 8)⟩,⟨Z1351,Z6944,Z1351,Z1351⟩,⟨Z2464,(R Z7554 u18 18),Z2464,Z2464⟩,Z3579⟩,⟨⟨Z707,(R Z6238 u18 18),Z707,Z707⟩,⟨Z1528,Z7071,Z1528,Z1528⟩,(R u37 (R u21 Z2716 21) 37),Z3824⟩,⟨⟨Z913,Z6622,Z913,Z913⟩,⟨Z1765,(R (R (R Z7207 u10 10) u18 18) u74 74),Z1765,Z1765⟩,(R u121 (R u91 Z3041 91) 121),(R (R Z4846 u8 8) u72 72)⟩,⟨⟨Z1111,(R Z6797 u18 18),Z1111,Z1111⟩,⟨(R u44 Z2242 44),Z7340,(R u44 Z2242 44),(R u44 Z2242 44)⟩,(R Z3289 u56 56),(R (R Z5505 u56 56) u120 120)⟩⟩⟩,⟨⟨⟨⟨Z35,Z5789,Z35,Z35⟩,⟨(R u21 Z1160 21),Z6860,(R u21 Z1160 21),(R u21 Z1160 21)⟩,⟨(R Z2350 u38 38),Z7426,(R Z2350 u38 38),(R Z2350 u38 38)⟩,Z3357⟩,⟨⟨Z560,(R Z6114 u18 18),Z560,Z560⟩,⟨(R u91 Z1388 91),Z7004,(R u91 Z1388 91),(R u91 Z1388 91)⟩,⟨(R u34 Z2555 34),Z7679,(R u34 Z2555 34),(R u34 Z2555 34)⟩,Z3661⟩,⟨⟨Z754,Z6341,Z754,Z754⟩,⟨(R u27 Z1565 27),Z7115,(R u27 Z1565 27),(R u27 Z1565 27)⟩,(R (R Z2831 u39 39) u56 56),Z3883⟩,⟨⟨(R u91 Z977 91),Z6726,(R u91 Z977 91),(R u91 Z977 91)⟩,⟨(R u103 (R u101 Z1995 101) 103),(R (R Z7244 u10 10) u74 74),(R u103 (R u101 Z1995 101) 103),(R u103 (R u101 Z1995 101) 103)⟩,Z3167,(R (R Z4888 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u65 Z115 65),(R (R Z5871 u56 56) u120 120),(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1201,Z6895,Z1201,Z1201⟩,⟨Z2398,Z7476,Z2398,Z2398⟩,Z3446⟩,⟨⟨(R Z639 u5 5),(R (R Z6186 u10 10) u74 74),(R Z639 u5 5),(R Z639 u5 5)⟩,⟨(R u91 Z1425 91),Z7029,(R u91 Z1425 91),(R u91 Z1425 91)⟩,⟨Z2606,Z7788,Z2606,Z2606⟩,Z3742⟩,⟨⟨Z787,(R Z6398 u18 18),Z787,Z787⟩,⟨Z1621,Z7164,Z1621,Z1621⟩,(R u121 Z2939 121),(R (R Z4772 u8 8) u72 72)⟩,⟨⟨Z1027,Z6747,Z1027,Z1027⟩,⟨(R Z2086 u33 33),(R (R Z7271 u10 10) u74 74),(R Z2086 u33 33),(R Z2086 u33 33)⟩,Z3201,Z5023⟩⟩,⟨⟨⟨(R Z188 u72 72),Z5997,(R Z188 u72 72),(R Z188 u72 72)⟩,⟨Z1254,(R (R Z6914 u10 10) u74 74),Z1254,Z1254⟩,⟨Z2443,(R Z7520 u18 18),Z2443,Z2443⟩,Z3525⟩,⟨⟨Z680,(R (R Z6219 u10 10) u74 74),Z680,Z680⟩,⟨Z1507,(R (R Z7048 u10 10) u74 74),Z1507,Z1507⟩,⟨(R u100 Z2676 100),Z7837,(R u100 Z2676 100),(R u100 Z2676 100)⟩,Z3787⟩,⟨⟨(R Z824 u72 72),Z6582,(R Z824 u72 72),(R Z824 u72 72)⟩,⟨Z1652,(R (R Z7191 u10 10) u74 74),Z1652,Z1652⟩,(R u121 Z2978 121),(R (R Z4814 u8 8) u72 72)⟩,⟨⟨(R u21 (R Z1066 u5 5) 21),Z6771,(R u21 (R Z1066 u5 5) 21),(R u21 (R Z1066 u5 5) 21)⟩,⟨(R Z2219 u108 108),(R Z7308 u18 18),(R Z2219 u108 108),(R Z2219 u108 108)⟩,Z3264,Z5297⟩⟩,⟨⟨⟨(R (R Z326 u5 5) u39 39),Z6065,(R (R Z326 u5 5) u39 39),(R (R Z326 u5 5) u39 39)⟩,⟨(R Z1357 u74 74),(R Z6951 u18 18),(R Z1357 u74 74),(R Z1357 u74 74)⟩,⟨Z2476,(R Z7566 u18 18),Z2476,Z2476⟩,Z3603⟩,⟨⟨Z717,Z6261,Z717,Z717⟩,⟨Z1534,Z7078,Z1534,Z1534⟩,(R (R Z2774 u38 38) u56 56),Z3835⟩,⟨⟨Z924,Z6666,Z924,Z924⟩,⟨(R u100 Z1799 100),(R (R (R Z7212 u10 10) u18 18) u74 74),(R u100 Z1799 100),(R u100 Z1799 100)⟩,Z3089,(R (R (R (R Z4855 u8 8) u56 56) u72 72) u120 120)⟩,⟨⟨Z1134,(R Z6803 u18 18),Z1134,Z1134⟩,⟨(R u37 Z2278 37),Z7372,(R u37 Z2278 37),(R u37 Z2278 37)⟩,Z3306,Z5535⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),(R (R Z5555 u56 56) u120 120),(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z1139,Z6825,Z1139,Z1139⟩,⟨(R u37 Z2290 37),(R Z7399 u18 18),(R u37 Z2290 37),(R u37 Z2290 37)⟩,Z3317⟩,⟨⟨(R u65 Z447 65),Z6078,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R u27 Z1375 27),Z6973,(R u27 Z1375 27),(R u27 Z1375 27)⟩,⟨Z2485,Z7657,Z2485,Z2485⟩,Z3633⟩,⟨⟨Z724,(R Z6293 u18 18),Z724,Z724⟩,⟨Z1540,(R Z7084 u18 18),Z1540,Z1540⟩,(R (R (R Z2800 u102 102) u117 117) u120 120),Z3860⟩,⟨⟨Z931,Z6712,Z931,Z931⟩,⟨(R (R u100 (R Z1865 u98 98) 100) u108 108),(R (R Z7230 u10 10) u74 74),(R (R u100 (R Z1865 u98 98) 100) u108 108),(R (R u100 (R Z1865 u98 98) 100) u108 108)⟩,(R Z3102 u108 108),(R (R Z4870 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u65 Z64 65),(R (R Z5803 u56 56) u120 120),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1173,Z6872,Z1173,Z1173⟩,⟨Z2371,Z7432,Z2371,Z2371⟩,Z3376⟩,⟨⟨(R u44 Z583 44),Z6145,(R u44 Z583 44),(R u44 Z583 44)⟩,⟨(R u91 Z1393 91),Z7011,(R u91 Z1393 91),(R u91 Z1393 91)⟩,⟨Z2574,Z7703,Z2574,Z2574⟩,Z3670⟩,⟨⟨Z771,(R Z6359 u18 18),Z771,Z771⟩,⟨(R u91 Z1584 91),Z7142,(R u91 Z1584 91),(R u91 Z1584 91)⟩,(R u57 Z2925 57),(R (R Z4738 u8 8) u72 72)⟩,⟨⟨Z999,(R (R Z6731 u10 10) u74 74),Z999,Z999⟩,⟨(R u103 (R u101 Z2000 101) 103),(R (R Z7259 u10 10) u74 74),(R u103 (R u101 Z2000 101) 103),(R u103 (R u101 Z2000 101) 103)⟩,Z3179,(R (R (R (R Z4899 u8 8) u56 56) u72 72) u120 120)⟩⟩,⟨⟨⟨Z141,(R Z5898 u18 18),Z141,Z141⟩,⟨(R (R Z1226 u8 8) u56 56),Z6900,(R (R Z1226 u8 8) u56 56),(R (R Z1226 u8 8) u56 56)⟩,⟨(R Z2408 u39 39),Z7483,(R Z2408 u39 39),(R Z2408 u39 39)⟩,Z3469⟩,⟨⟨Z645,(R (R Z6197 u10 10) u74 74),Z645,Z645⟩,⟨Z1446,Z7034,Z1446,Z1446⟩,⟨Z2626,Z7803,Z2626,Z2626⟩,Z3749⟩,⟨⟨(R Z802 u8 8),Z6475,(R Z802 u8 8),(R Z802 u8 8)⟩,⟨Z1635,(R (R (R Z7174 u10 10) u18 18) u74 74),Z1635,Z1635⟩,(R u121 Z2944 121),(R (R Z4781 u8 8) u72 72)⟩,⟨⟨Z1032,(R (R Z6753 u10 10) u74 74),Z1032,Z1032⟩,⟨Z2117,(R (R Z7282 u10 10) u74 74),Z2117,Z2117⟩,Z3208,Z5039⟩⟩,⟨⟨⟨(R (R Z272 u5 5) u38 38),(R (R Z6034 u10 10) u74 74),(R (R Z272 u5 5) u38 38),(R (R Z272 u5 5) u38 38)⟩,⟨(R u121 (R u91 Z1284 91) 121),Z6927,(R u121 (R u91 Z1284 91) 121),(R u121 (R u91 Z1284 91) 121)⟩,⟨(R u44 Z2448 44),(R Z7537 u18 18),(R u44 Z2448 44),(R u44 Z2448 44)⟩,Z3550⟩,⟨⟨Z691,(R (R Z6224 u10 10) u74 74),Z691,Z691⟩,⟨Z1516,(R Z7054 u18 18),Z1516,Z1516⟩,⟨(R u100 Z2689 100),Z7846,(R u100 Z2689 100),(R u100 Z2689 100)⟩,Z3814⟩,⟨⟨(R Z829 u72 72),Z6609,(R Z829 u72 72),(R Z829 u72 72)⟩,⟨Z1657,(R (R Z7198 u10 10) u74 74),Z1657,Z1657⟩,(R u57 (R u27 Z3003 27) 57),(R (R Z4826 u8 8) u72 72)⟩,⟨⟨(R u21 Z1098 21),(R Z6779 u18 18),(R u21 Z1098 21),(R u21 Z1098 21)⟩,⟨(R u44 Z2227 44),(R Z7315 u18 18),(R u44 Z2227 44),(R u44 Z2227 44)⟩,Z3271,(R (R Z5408 u56 56) u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R (R Z5649 u56 56) u120 120),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R Z1143 u85 85),Z6834,(R Z1143 u85 85),(R Z1143 u85 85)⟩,⟨Z2330,(R Z7405 u18 18),Z2330,Z2330⟩,Z3327⟩,⟨⟨(R u91 Z541 91),Z6094,(R u91 Z541 91),(R u91 Z541 91)⟩,⟨(R u91 Z1380 91),Z6978,(R u91 Z1380 91),(R u91 Z1380 91)⟩,⟨(R u121 Z2516 121),Z7663,(R u121 Z2516 121),(R u121 Z2516 121)⟩,Z3641⟩,⟨⟨Z733,Z6314,Z733,Z733⟩,⟨Z1548,(R Z7092 u18 18),Z1548,Z1548⟩,(R (R Z2804 u102 102) u117 117),Z3873⟩,⟨⟨Z935,Z6716,Z935,Z935⟩,⟨(R (R u100 (R Z1870 u98 98) 100) u108 108),(R (R Z7235 u10 10) u74 74),(R (R u100 (R Z1870 u98 98) 100) u108 108),(R (R u100 (R Z1870 u98 98) 100) u108 108)⟩,(R u57 Z3117 57),(R (R Z4877 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u1 Z89 1),(R (R Z5849 u56 56) u120 120),(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z1183,Z6882,Z1183,Z1183⟩,⟨(R (R Z2379 u102 102) u109 109),Z7458,(R (R Z2379 u102 102) u109 109),(R (R Z2379 u102 102) u109 109)⟩,Z3384⟩,⟨⟨(R (R Z613 u74 74) u108 108),(R (R Z6170 u10 10) u74 74),(R (R Z613 u74 74) u108 108),(R (R Z613 u74 74) u108 108)⟩,⟨(R u27 Z1402 27),Z7015,(R u27 Z1402 27),(R u27 Z1402 27)⟩,⟨(R Z2588 u98 98),Z7771,(R Z2588 u98 98),(R Z2588 u98 98)⟩,Z3692⟩,⟨⟨Z775,(R Z6370 u18 18),Z775,Z775⟩,⟨(R u91 Z1591 91),Z7147,(R u91 Z1591 91),(R u91 Z1591 91)⟩,(R u121 Z2932 121),(R (R Z4759 u8 8) u72 72)⟩,⟨⟨(R Z1015 u18 18),Z6736,(R Z1015 u18 18),(R Z1015 u18 18)⟩,⟨(R (R (R (R (R Z2034 u8 8) u36 36) u38 38) u39 39) u56 56),(R (R Z7263 u10 10) u74 74),(R (R (R (R (R Z2034 u8 8) u36 36) u38 38) u39 39) u56 56),(R (R (R (R (R Z2034 u8 8) u36 36) u38 38) u39 39) u56 56)⟩,Z3192,(R (R Z4903 u8 8) u72 72)⟩⟩,⟨⟨⟨(R (R Z166 u8 8) u36 36),Z5946,(R (R Z166 u8 8) u36 36),(R (R Z166 u8 8) u36 36)⟩,⟨Z1238,(R (R Z6905 u10 10) u74 74),Z1238,Z1238⟩,⟨(R u44 Z2436 44),(R Z7504 u18 18),(R u44 Z2436 44),(R u44 Z2436 44)⟩,Z3508⟩,⟨⟨(R (R Z669 u69 69) u109 109),(R (R Z6203 u10 10) u74 74),(R (R Z669 u69 69) u109 109),(R (R Z669 u69 69) u109 109)⟩,⟨Z1483,(R (R Z7038 u10 10) u74 74),Z1483,Z1483⟩,⟨Z2645,Z7810,Z2645,Z2645⟩,Z3754⟩,⟨⟨Z809,Z6524,Z809,Z809⟩,⟨Z1643,(R (R Z7182 u10 10) u74 74),Z1643,Z1643⟩,(R u57 Z2948 57),(R (R (R (R Z4795 u8 8) u56 56) u72 72) u120 120)⟩,⟨⟨Z1036,(R (R Z6759 u10 10) u74 74),Z1036,Z1036⟩,⟨(R (R Z2164 u98 98) u108 108),(R (R Z7287 u10 10) u74 74),(R (R Z2164 u98 98) u108 108),(R (R Z2164 u98 98) u108 108)⟩,Z3219,Z5163⟩⟩,⟨⟨⟨(R (R (R Z297 u69 69) u72 72) u102 102),Z6043,(R (R (R Z297 u69 69) u72 72) u102 102),(R (R (R Z297 u69 69) u72 72) u102 102)⟩,⟨Z1307,Z6940,Z1307,Z1307⟩,⟨(R u44 Z2453 44),(R Z7543 u18 18),(R u44 Z2453 44),(R u44 Z2453 44)⟩,Z3574⟩,⟨⟨Z701,(R (R Z6230 u10 10) u74 74),Z701,Z701⟩,⟨Z1524,Z7067,Z1524,Z1524⟩,⟨(R u37 (R u21 Z2710 21) 37),Z7852,(R u37 (R u21 Z2710 21) 37),(R u37 (R u21 Z2710 21) 37)⟩,Z3820⟩,⟨⟨(R u65 Z859 65),Z6618,(R u65 Z859 65),(R u65 Z859 65)⟩,⟨(R (R (R u34 (R Z1734 u33 33) 34) u36 36) u38 38),(R (R (R Z7203 u10 10) u18 18) u74 74),(R (R (R u34 (R Z1734 u33 33) 34) u36 36) u38 38),(R (R (R u34 (R Z1734 u33 33) 34) u36 36) u38 38)⟩,(R u121 (R u91 Z3029 91) 121),(R (R Z4840 u8 8) u72 72)⟩,⟨⟨(R u21 Z1105 21),Z6790,(R u21 Z1105 21),(R u21 Z1105 21)⟩,⟨(R u44 Z2235 44),Z7335,(R u44 Z2235 44),(R u44 Z2235 44)⟩,Z3280,Z5463⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z5737,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u21 Z1151 21),Z6851,(R u21 Z1151 21),(R u21 Z1151 21)⟩,⟨Z2342,(R Z7409 u18 18),Z2342,Z2342⟩,Z3352⟩,⟨⟨(R u91 Z554 91),(R (R Z6103 u10 10) u74 74),(R u91 Z554 91),(R u91 Z554 91)⟩,⟨(R u91 Z1384 91),Z6990,(R u91 Z1384 91),(R u91 Z1384 91)⟩,⟨(R u34 Z2544 34),Z7675,(R u34 Z2544 34),(R u34 Z2544 34)⟩,Z3647⟩,⟨⟨Z751,Z6329,Z751,Z751⟩,⟨Z1552,Z7110,Z1552,Z1552⟩,(R (R Z2827 u39 39) u56 56),Z3879⟩,⟨⟨(R u91 Z967 91),Z6722,(R u91 Z967 91),(R u91 Z967 91)⟩,⟨(R u103 (R u101 Z1986 101) 103),(R (R Z7240 u10 10) u74 74),(R u103 (R u101 Z1986 101) 103),(R u103 (R u101 Z1986 101) 103)⟩,(R u121 Z3138 121),(R (R (R (R Z4885 u8 8) u56 56) u72 72) u120 120)⟩⟩,⟨⟨⟨(R u1 Z101 1),(R (R Z5865 u56 56) u120 120),(R u1 Z101 1),(R u1 Z101 1)⟩,⟨(R Z1198 u85 85),Z6890,(R Z1198 u85 85),(R Z1198 u85 85)⟩,⟨Z2389,Z7465,Z2389,Z2389⟩,Z3390⟩,⟨⟨Z618,(R (R (R Z6177 u10 10) u18 18) u74 74),Z618,Z618⟩,⟨(R u91 Z1422 91),Z7025,(R u91 Z1422 91),(R u91 Z1422 91)⟩,⟨(R Z2593 u98 98),Z7784,(R Z2593 u98 98),(R Z2593 u98 98)⟩,Z3726⟩,⟨⟨Z780,(R Z6390 u18 18),Z780,Z780⟩,⟨(R u91 Z1598 91),Z7159,(R u91 Z1598 91),(R u91 Z1598 91)⟩,(R u121 Z2936 121),(R (R Z4766 u8 8) u72 72)⟩,⟨⟨Z1022,Z6743,Z1022,Z1022⟩,⟨(R u103 (R u100 Z2042 100) 103),(R (R Z7268 u10 10) u74 74),(R u103 (R u100 Z2042 100) 103),(R u103 (R u100 Z2042 100) 103)⟩,Z3198,Z5011⟩⟩,⟨⟨⟨(R u100 Z182 100),(R (R Z5962 u10 10) u74 74),(R u100 Z182 100),(R u100 Z182 100)⟩,⟨(R (R Z1251 u72 72) u120 120),(R (R Z6911 u10 10) u74 74),(R (R Z1251 u72 72) u120 120),(R (R Z1251 u72 72) u120 120)⟩,⟨(R u44 Z2440 44),(R Z7510 u18 18),(R u44 Z2440 44),(R u44 Z2440 44)⟩,Z3519⟩,⟨⟨Z674,(R (R Z6211 u10 10) u74 74),Z674,Z674⟩,⟨Z1501,(R (R Z7044 u10 10) u74 74),Z1501,Z1501⟩,⟨Z2651,Z7834,Z2651,Z2651⟩,Z3780⟩,⟨⟨Z816,Z6577,Z816,Z816⟩,⟨Z1649,(R (R Z7187 u10 10) u74 74),Z1649,Z1649⟩,(R u121 Z2974 121),(R (R (R (R Z4809 u8 8) u56 56) u72 72) u120 120)⟩,⟨⟨(R u21 Z1046 21),(R (R Z6763 u10 10) u74 74),(R u21 Z1046 21),(R u21 Z1046 21)⟩,⟨(R (R (R Z2169 u74 74) u98 98) u108 108),(R (R Z7291 u10 10) u74 74),(R (R (R Z2169 u74 74) u98 98) u108 108),(R (R (R Z2169 u74 74) u98 98) u108 108)⟩,Z3260,(R (R Z5264 u56 56) u120 120)⟩⟩,⟨⟨⟨(R (R (R Z322 u5 5) u8 8) u39 39),Z6054,(R (R (R Z322 u5 5) u8 8) u39 39),(R (R (R Z322 u5 5) u8 8) u39 39)⟩,⟨(R Z1354 u74 74),(R Z6947 u18 18),(R Z1354 u74 74),(R Z1354 u74 74)⟩,⟨Z2465,(R Z7555 u18 18),Z2465,Z2465⟩,Z3589⟩,⟨⟨Z711,Z6247,Z711,Z711⟩,⟨Z1529,Z7074,Z1529,Z1529⟩,(R u37 (R u21 Z2720 21) 37),Z3825⟩,⟨⟨Z914,Z6624,Z914,Z914⟩,⟨(R (R (R Z1786 u33 33) u36 36) u39 39),(R (R (R Z7209 u10 10) u18 18) u74 74),(R (R (R Z1786 u33 33) u36 36) u39 39),(R (R (R Z1786 u33 33) u36 36) u39 39)⟩,Z3052,(R (R Z4847 u8 8) u72 72)⟩,⟨⟨Z1115,(R Z6798 u18 18),Z1115,Z1115⟩,⟨(R u44 (R Z2244 u36 36) 44),Z7362,(R u44 (R Z2244 u36 36) 44),(R u44 (R Z2244 u36 36) 44)⟩,(R Z3290 u56 56),Z5521⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),(R (R Z5792 u56 56) u120 120),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u21 Z1162 21),Z6861,(R u21 Z1162 21),(R u21 Z1162 21)⟩,⟨(R Z2351 u38 38),Z7428,(R Z2351 u38 38),(R Z2351 u38 38)⟩,Z3359⟩,⟨⟨Z565,Z6125,Z565,Z565⟩,⟨(R u91 Z1389 91),Z7005,(R u91 Z1389 91),(R u91 Z1389 91)⟩,⟨(R u34 Z2558 34),Z7680,(R u34 Z2558 34),(R u34 Z2558 34)⟩,Z3663⟩,⟨⟨Z755,Z6342,Z755,Z755⟩,⟨(R u27 Z1566 27),Z7119,(R u27 Z1566 27),(R u27 Z1566 27)⟩,(R u103 Z2849 103),Z3888⟩,⟨⟨(R u91 Z980 91),Z6727,(R u91 Z980 91),(R u91 Z980 91)⟩,⟨(R u103 (R u101 Z1996 101) 103),(R (R Z7245 u10 10) u74 74),(R u103 (R u101 Z1996 101) 103),(R u103 (R u101 Z1996 101) 103)⟩,Z3172,(R (R (R (R Z4890 u8 8) u56 56) u72 72) u120 120)⟩⟩,⟨⟨⟨(R u65 Z116 65),Z5874,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1202,Z6896,Z1202,Z1202⟩,⟨Z2401,Z7477,Z2401,Z2401⟩,Z3447⟩,⟨⟨(R Z640 u5 5),(R (R Z6187 u10 10) u74 74),(R Z640 u5 5),(R Z640 u5 5)⟩,⟨(R u91 Z1426 91),Z7030,(R u91 Z1426 91),(R u91 Z1426 91)⟩,⟨Z2616,Z7790,Z2616,Z2616⟩,Z3743⟩,⟨⟨Z790,(R Z6399 u18 18),Z790,Z790⟩,⟨Z1622,Z7166,Z1622,Z1622⟩,(R u121 Z2940 121),(R (R Z4773 u8 8) u72 72)⟩,⟨⟨Z1028,(R (R Z6748 u10 10) u74 74),Z1028,Z1028⟩,⟨(R u121 Z2093 121),(R (R Z7278 u10 10) u74 74),(R u121 Z2093 121),(R u121 Z2093 121)⟩,Z3202,(R (R Z5025 u56 56) u120 120)⟩⟩,⟨⟨⟨Z247,Z6005,Z247,Z247⟩,⟨(R u57 (R u27 Z1258 27) 57),(R (R Z6915 u10 10) u74 74),(R u57 (R u27 Z1258 27) 57),(R u57 (R u27 Z1258 27) 57)⟩,⟨Z2444,(R Z7531 u18 18),Z2444,Z2444⟩,Z3538⟩,⟨⟨Z681,(R (R Z6220 u10 10) u74 74),Z681,Z681⟩,⟨Z1510,(R (R Z7049 u10 10) u74 74),Z1510,Z1510⟩,⟨(R u100 Z2681 100),Z7838,(R u100 Z2681 100),(R u100 Z2681 100)⟩,Z3789⟩,⟨⟨(R Z825 u72 72),Z6585,(R Z825 u72 72),(R Z825 u72 72)⟩,⟨Z1653,(R (R Z7193 u10 10) u74 74),Z1653,Z1653⟩,(R u121 Z2979 121),(R (R Z4815 u8 8) u72 72)⟩,⟨⟨(R u21 (R Z1067 u5 5) 21),Z6773,(R u21 (R Z1067 u5 5) 21),(R u21 (R Z1067 u5 5) 21)⟩,⟨(R Z2221 u108 108),(R Z7309 u18 18),(R Z2221 u108 108),(R Z2221 u108 108)⟩,Z3265,(R (R Z5309 u56 56) u120 120)⟩⟩,⟨⟨⟨(R u103 Z345 103),Z6066,(R u103 Z345 103),(R u103 Z345 103)⟩,⟨(R Z1358 u74 74),(R Z6953 u18 18),(R Z1358 u74 74),(R Z1358 u74 74)⟩,⟨Z2477,Z7652,Z2477,Z2477⟩,Z3613⟩,⟨⟨(R Z719 u74 74),Z6269,(R Z719 u74 74),(R Z719 u74 74)⟩,⟨Z1536,Z7079,Z1536,Z1536⟩,(R (R Z2776 u38 38) u56 56),Z3839⟩,⟨⟨Z925,Z6670,Z925,Z925⟩,⟨(R u100 Z1850 100),(R (R (R Z7213 u10 10) u18 18) u74 74),(R u100 Z1850 100),(R u100 Z1850 100)⟩,Z3096,(R (R Z4856 u8 8) u72 72)⟩,⟨⟨Z1135,(R Z6804 u18 18),Z1135,Z1135⟩,⟨(R u37 Z2281 37),Z7385,(R u37 Z2281 37),(R u37 Z2281 37)⟩,(R Z3312 u120 120),(R (R Z5538 u56 56) u120 120)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p26491 ok26491)
