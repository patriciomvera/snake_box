import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H4_R1_H1_R1_H3_R1_H1_R1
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
private def s25213 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3490139) (lf 57349) (lf 57349)) (node (lf 125906229436549) (lf 9150611991234194735176) (lf 125906229436549) (lf 125906229436549)) (node (lf 14430150867) (lf 130852890460196) (lf 14430150867) (lf 14430150867)) (lf 139104127590573)) (node (node (lf 9740205152082650513412) (lf 1135014318682636312) (lf 9740205152082650513412) (lf 9740205152082650513412)) (node (lf 1433647) (lf 8560289124092278980616) (lf 1433647) (lf 1433647)) (node (lf 68725987057749) (lf 130857453863016) (lf 68725987057749) (lf 68725987057749)) (lf 2039929)) (node (node (lf 1237015) (lf 1144021519816441908) (lf 1237015) (lf 1237015)) (node (lf 12416524441) (lf 7231817309306648477710) (lf 12416524441) (lf 12416524441)) (lf 106993846205060452603936802) (lf 2105473)) (node (node (lf 120956816408716) (lf 1080956280014962716) (lf 120956816408716) (lf 120956816408716)) (node (lf 7896134315035445444742) (lf 8117450179329202356244) (lf 7896134315035445444742) (lf 7896134315035445444742)) (lf 1908841) (lf 3522841))) (node (node (node (lf 1335431) (lf 3457383) (lf 1335431) (lf 1335431)) (node (lf 15503581351) (lf 8117206978352254140424) (lf 15503581351) (lf 15503581351)) (node (lf 121510330785989) (lf 1933420) (lf 121510330785989) (lf 121510330785989)) (lf 140203907735727)) (node (node (lf 11611119757) (lf 878296495940796446) (lf 11611119757) (lf 11611119757)) (node (lf 1071961176664227982) (lf 7231862344203410636812) (lf 1071961176664227982) (lf 1071961176664227982)) (lf 139103053717661) (lf 8389615675)) (node (node (lf 1677910037) (lf 1008916280780783688) (lf 1677910037) (lf 1677910037)) (node (lf 4228341807) (lf 1163278) (lf 4228341807) (lf 4228341807)) (lf 57731139018789) (lf 141304358969537)) (node (node (lf 122608365592719) (lf 1117024659453181980) (lf 122608365592719) (lf 122608365592719)) (node (lf 110514274869385) (lf 7231862351899992031258) (lf 110514274869385) (lf 110514274869385)) (lf 136905372803303) (lf 3326251))) (node (node (node (lf 4630618117) (lf 3424627) (lf 4630618117) (lf 4630618117)) (node (lf 128105521160357) (lf 8707556831907562078216) (lf 128105521160357) (lf 128105521160357)) (node (lf 1540282755446259734) (lf 140750642741316) (lf 1540282755446259734) (lf 1540282755446259734)) (lf 1007733)) (node (node (lf 5570207763) (lf 954870334661230632) (lf 5570207763) (lf 5570207763)) (node (lf 134152768102548) (lf 108861046964236) (lf 134152768102548) (lf 134152768102548)) (lf 105785658228184424395685918) (lf 70926889492573)) (node (node (lf 50031738740763) (lf 1026938375871692886) (lf 50031738740763) (lf 50031738740763)) (node (lf 1581121) (lf 127552879132686) (lf 1581121) (lf 1581121)) (lf 130307766132901) (lf 9482770506747171569856)) (node (node (lf 1297089471254331416) (lf 8486403086197690269736) (lf 1297089471254331416) (lf 1297089471254331416)) (node (lf 1794243) (lf 8191237158922709663770) (lf 1794243) (lf 1794243)) (lf 9150634525732254580904) (lf 3391803))) (node (node (node (lf 1543577607) (lf 3416479) (lf 1543577607) (lf 1543577607)) (node (lf 368677) (lf 7305793433487435923464) (lf 368677) (lf 368677)) (node (lf 6376087579) (lf 140750776959046) (lf 6376087579) (lf 6376087579)) (lf 8389566565)) (node (node (lf 83418980840616371656237060) (lf 1135014320024813612) (lf 83418980840616371656237060) (lf 83418980840616371656237060)) (node (lf 3825639465) (lf 8781650055176219508748) (lf 3825639465) (lf 3825639465)) (lf 1843297) (lf 1153060609204256988)) (node (node (lf 1946378253) (lf 136355549569144) (lf 1946378253) (lf 1946378253)) (node (lf 11953940565910847266882) (lf 8781343814799604269076) (lf 11953940565910847266882) (lf 11953940565910847266882)) (lf 57731273482279) (lf 3195149)) (node (node (lf 55528894341157) (lf 1080980470344876076) (lf 55528894341157) (lf 55528894341157)) (node (lf 7449731087) (lf 107763145932836) (lf 7449731087) (lf 7449731087)) (lf 16846282987) (lf 3342667)))) (node (node (node (node (lf 155655) (lf 3342685) (lf 155655) (lf 155655)) (node (lf 8412526037914533249156) (lf 1144046261780856928) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 14430134419) (lf 108864805060676) (lf 14430134419) (lf 14430134419)) (lf 1135037413930598572)) (node (node (lf 13490135177) (lf 878300893853155356) (lf 13490135177) (lf 13490135177)) (node (lf 909359) (lf 7305550241306580729868) (lf 909359) (lf 909359)) (node (lf 12839492374438441861204) (lf 8560289170271767347292) (lf 12839492374438441861204) (lf 12839492374438441861204)) (lf 1693419988130267192)) (node (node (lf 84023517438318590189256710) (lf 900827140743299136) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 1531963) (lf 8707556835206096961550) (lf 1531963) (lf 1531963)) (lf 15504007331) (lf 70927023808609)) (node (node (lf 2080595991) (lf 8265042150715703230492) (lf 2080595991) (lf 2080595991)) (node (lf 1646665) (lf 8560181044298291658772) (lf 1646665) (lf 1646665)) (lf 66527500755017) (lf 3178785))) (node (node (node (lf 1597579) (lf 3178861) (lf 1597579) (lf 1597579)) (node (lf 7046766631) (lf 81372987424776) (lf 7046766631) (lf 7046766631)) (node (lf 121510330671253) (lf 130856648556636) (lf 121510330671253) (lf 121510330671253)) (lf 8855513644349823500462)) (node (node (lf 1216014783430647814) (lf 954870333990141982) (lf 1216014783430647814) (lf 1216014783430647814)) (node (lf 4362444841) (lf 8191093036038052151308) (lf 4362444841) (lf 4362444841)) (lf 1135028616763703452) (lf 8255135803)) (node (node (lf 3825410057) (lf 1117002671837872200) (lf 3825410057) (lf 3825410057)) (node (lf 8523341871) (lf 7305793436785970806798) (lf 8523341871) (lf 8523341871)) (lf 64328208785445) (lf 141304224751857)) (node (node (lf 999903581552459918) (lf 9372080982320913285148) (lf 999903581552459918) (lf 999903581552459918)) (node (lf 110514207752328) (lf 8191093043734633545754) (lf 110514207752328) (lf 110514207752328)) (lf 136905372803301) (lf 3326257))) (node (node (node (lf 9463472261) (lf 3252619) (lf 9463472261) (lf 9463472261)) (node (lf 1044928033423917192) (lf 90169080578056) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 122060220809414) (lf 8781641078763290329156) (lf 122060220809414) (lf 122060220809414)) (lf 1666398940121808978)) (node (node (lf 10403094675) (lf 1116999921246863400) (lf 10403094675) (lf 10403094675)) (node (lf 466967) (lf 8781541968785162420236) (lf 466967) (lf 466967)) (lf 123710025097375) (lf 14020088513050675347548)) (node (node (lf 10404369013426501156891) (lf 131956428505155) (lf 10404369013426501156891) (lf 10404369013426501156891)) (node (lf 140750441922744) (lf 8560280120191559106574) (lf 140750441922744) (lf 140750441922744)) (lf 134706081079493) (lf 3195139)) (node (node (lf 1335331) (lf 1080980470076440616) (lf 1335331) (lf 1335331)) (node (lf 1925259) (lf 9445615755937240875034) (lf 1925259) (lf 1925259)) (lf 7315742819) (lf 3547567))) (node (node (node (lf 9597689991) (lf 3383707) (lf 9597689991) (lf 9597689991)) (node (lf 7315234853) (lf 8707745983091911983112) (lf 7315234853) (lf 7315234853)) (node (lf 16846135515) (lf 8781650087062056714310) (lf 16846135515) (lf 16846135515)) (lf 7852433461)) (node (node (lf 117110136283283) (lf 954870335063883822) (lf 117110136283283) (lf 117110136283283)) (node (lf 4362543129) (lf 5682263785514463297550) (lf 4362543129) (lf 4362543129)) (lf 794719) (lf 14093889002893577404478)) (node (node (lf 51129237069837) (lf 1144050657881211000) (lf 51129237069837) (lf 51129237069837)) (node (lf 125908377215173) (lf 90169885884436) (lf 125908377215173) (lf 125908377215173)) (lf 13208337187768711561254) (lf 3326221)) (node (node (lf 88255274414894044227608580) (lf 1080969475362652206) (lf 88255274414894044227608580) (lf 88255274414894044227608580)) (node (lf 16040845519) (lf 130852890460196) (lf 16040845519) (lf 16040845519)) (lf 68726792429613) (lf 3260753)))) (node (node (node (node (lf 548899) (lf 3342687) (lf 548899) (lf 548899)) (node (lf 3154452519) (lf 9150621013826612281444) (lf 3154452519) (lf 3154452519)) (node (lf 51132995625029) (lf 130855037943876) (lf 51132995625029) (lf 51132995625029)) (lf 13503584176538450182222)) (node (node (lf 1171595) (lf 954870333855924252) (lf 1171595) (lf 1171595)) (node (lf 7449468943) (lf 81373255860236) (lf 7449468943) (lf 7449468943)) (node (lf 12839492374438441811996) (lf 8707908158857985982556) (lf 12839492374438441811996) (lf 12839492374438441811996)) (lf 1153058410180968632)) (node (node (lf 14429659287) (lf 1026927930309902400) (lf 14429659287) (lf 14429659287)) (node (lf 12752216218) (lf 7305649321597894688782) (lf 12752216218) (lf 12752216218)) (lf 57731139264581) (lf 70926889590849)) (node (node (lf 4228112399) (lf 9371909845535072895004) (lf 4228112399) (lf 4228112399)) (node (lf 7047028807) (lf 129752305074196) (lf 7047028807) (lf 7047028807)) (lf 66527500738601) (lf 3195173))) (node (node (node (lf 7158066364012550996100) (lf 3211631) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 57727112224777) (lf 8191020976244990836744) (lf 57727112224777) (lf 57727112224777)) (node (lf 990909030104334484) (lf 8117459212916736180292) (lf 990909030104334484) (lf 990909030104334484)) (lf 132507192107241)) (node (node (lf 7600842271574514024582) (lf 131954482855966) (lf 7600842271574514024582) (lf 7600842271574514024582)) (node (lf 167130062749736) (lf 120955675049996) (lf 167130062749736) (lf 167130062749736)) (lf 69825498701911) (lf 16980598971)) (node (node (lf 828746454143238280) (lf 1008922877850550356) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 12953575583) (lf 8560172033800502018062) (lf 12953575583) (lf 12953575583)) (lf 130307766132963) (lf 141304224686273)) (node (node (lf 6509813789) (lf 9150368779262130241576) (lf 6509813789) (lf 6509813789)) (node (lf 745551) (lf 108861986488346) (lf 745551) (lf 745551)) (lf 136904835899561) (lf 3473717))) (node (node (node (lf 10000375941) (lf 3449251) (lf 10000375941) (lf 10000375941)) (node (lf 7181131821) (lf 8781388844198808289288) (lf 7181131821) (lf 7181131821)) (node (lf 999917328870719638) (lf 8707908145663846449220) (lf 999917328870719638) (lf 999917328870719638)) (lf 2056419)) (node (node (lf 945840594210685075) (lf 878307491996762156) (lf 945840594210685075) (lf 945840594210685075)) (node (lf 1515687) (lf 127552744914956) (lf 1515687) (lf 1515687)) (lf 140202699612319) (lf 141304224719085)) (node (node (lf 120407194820755) (lf 1144037463741677664) (lf 120407194820755) (lf 120407194820755)) (node (lf 581699) (lf 8707908115977032499214) (lf 581699) (lf 581699)) (lf 9003074085041039229124) (lf 3326211)) (node (node (lf 11208532131) (lf 1080989266169593896) (lf 11208532131) (lf 11208532131)) (node (lf 778319) (lf 122056126218266) (lf 778319) (lf 778319)) (lf 8255299691) (lf 3260741))) (node (node (node (lf 10134610055) (lf 878287699444989976) (lf 10134610055) (lf 10134610055)) (node (lf 7315234829) (lf 122054918258696) (lf 7315234829) (lf 7315234829)) (node (lf 14967070875) (lf 129757136912476) (lf 14967070875) (lf 14967070875)) (lf 16712114357)) (node (node (lf 117110136316053) (lf 1135014320159031342) (lf 117110136316053) (lf 117110136316053)) (node (lf 8120639513) (lf 81373390077966) (lf 8120639513) (lf 8120639513)) (lf 1056865) (lf 141304358887647)) (node (node (lf 51129237020685) (lf 9371756720948718764056) (lf 51129237020685) (lf 51129237020685)) (node (lf 1026937276495052932) (lf 8781388850795878055956) (lf 1026937276495052932) (lf 1026937276495052932)) (lf 131407277777063) (lf 3293455)) (node (node (lf 125905692565667) (lf 1080987068756918336) (lf 125905692565667) (lf 125905692565667)) (node (lf 184724396556360) (lf 8191237164420267802660) (lf 184724396556360) (lf 184724396556360)) (lf 13429788191944845590572) (lf 3473749)))) (node (node (node (node (lf 1204357) (lf 3391845) (lf 1204357) (lf 1204357)) (node (lf 15503532199) (lf 76974940848136) (lf 15503532199) (lf 15503532199)) (node (lf 51132995510293) (lf 130855172161606) (lf 51132995510293) (lf 51132995510293)) (lf 140203907735787)) (node (node (lf 147337511018500) (lf 131954482839580) (lf 147337511018500) (lf 147337511018500)) (node (lf 104465350049934) (lf 84671790792716) (lf 104465350049934) (lf 104465350049934)) (node (lf 121510733455517) (lf 8707908159957497610334) (lf 121510733455517) (lf 121510733455517)) (lf 2056315)) (node (node (lf 14429708439) (lf 1135014321366990912) (lf 14429708439) (lf 14429708439)) (node (lf 4362592315) (lf 8560027918612425900046) (lf 4362592315) (lf 4362592315)) (lf 64328745951333) (lf 141304359002353)) (node (node (lf 105014032031887) (lf 9371954881531346681884) (lf 105014032031887) (lf 105014032031887)) (node (lf 4899512329) (lf 8560289130689348747284) (lf 4899512329) (lf 4899512329)) (lf 13282196222757233557544) (lf 3162411))) (node (node (node (lf 2483101701) (lf 3342703) (lf 2483101701) (lf 2483101701)) (node (lf 92919941079177) (lf 6051225685288554807304) (lf 92919941079177) (lf 92919941079177)) (node (lf 1098999269653250196) (lf 122058944790596) (lf 1098999269653250196) (lf 1098999269653250196)) (lf 132507124990184)) (node (node (lf 1163400) (lf 878296496611885096) (lf 1163400) (lf 1163400)) (node (lf 11363716797751741415444) (lf 8191237151226128269324) (lf 11363716797751741415444) (lf 11363716797751741415444)) (lf 69825364418591) (lf 16846250171)) (node (node (lf 101165338624136) (lf 1117009268907638868) (lf 101165338624136) (lf 101165338624136)) (node (lf 17114325179) (lf 8117459183229922230286) (lf 17114325179) (lf 17114325179)) (lf 130307497681061) (lf 141303956119745)) (node (node (lf 6509797401) (lf 9371810772940340330536) (lf 6509797401) (lf 6509797401)) (node (lf 1695939) (lf 130852219371546) (lf 1695939) (lf 1695939)) (lf 132506789159081) (lf 3473719))) (node (node (node (lf 13221666949) (lf 3187075) (lf 13221666949) (lf 13221666949)) (node (lf 1342130966965370924) (lf 120955406614536) (lf 1342130966965370924) (lf 1342130966965370924)) (node (lf 8255152219) (lf 122059079008326) (lf 8255152219) (lf 8255152219)) (lf 8389599349)) (node (node (lf 46732801155093) (lf 1008913530458210348) (lf 46732801155093) (lf 46732801155093)) (node (lf 1368215) (lf 8191345237617185357836) (lf 1368215) (lf 1368215)) (lf 9371954918371161194654) (lf 1153060609606975724)) (node (node (lf 8043618171440365453450) (lf 1135032463510175844) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 1728707) (lf 84672327663636) (lf 1728707) (lf 1728707)) (lf 9003074083391570215076) (lf 3211529)) (node (node (lf 1351717) (lf 1135039058768003112) (lf 1351717) (lf 1351717)) (node (lf 7449731143) (lf 8560280126788628873242) (lf 7449731143) (lf 7449731143)) (lf 16040960235) (lf 3227975))) (node (node (node (lf 13356032135) (lf 954870333587488792) (lf 13356032135) (lf 13356032135)) (node (lf 15839109284) (lf 8191345235418162102280) (lf 15839109284) (lf 15839109284)) (node (lf 1810525) (lf 129757271130206) (lf 1810525) (lf 1810525)) (lf 16443547861)) (node (node (lf 7822230220957885309074) (lf 1008913530995081268) (lf 7822230220957885309074) (lf 7822230220957885309074)) (node (lf 16711622837) (lf 8707529813608332689422) (lf 16711622837) (lf 16711622837)) (lf 140752589668572) (lf 1153061709118554302)) (node (node (lf 121506572181645) (lf 7084306414808068325404) (lf 121506572181645) (lf 121506572181645)) (node (lf 98531217785703672605851654) (lf 120956211920916) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (lf 1071984270166999238) (lf 3227925)) (node (node (lf 125906229469349) (lf 1117024661869101120) (lf 125906229469349) (lf 125906229469349)) (node (lf 22549364808) (lf 120957285662756) (lf 22549364808) (lf 22549364808)) (lf 139104127639781) (lf 3424599))))) (node (node (node (node (node (lf 155653) (lf 3178845) (lf 155653) (lf 155653)) (node (lf 6641602578041397330052) (lf 9150620998433449492552) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 14698586323) (lf 8191345250811324891172) (lf 14698586323) (lf 14698586323)) (lf 1135039063399416036)) (node (node (lf 9740205152083657170950) (lf 878288799225069596) (lf 9740205152083657170950) (lf 9740205152083657170950)) (node (lf 385063) (lf 8707863076682223829000) (lf 385063) (lf 385063)) (node (lf 53332555767837) (lf 140753058660456) (lf 53332555767837) (lf 53332555767837)) (lf 1693423836756607080)) (node (node (lf 2080579607) (lf 878307492936286266) (lf 2080579607) (lf 2080579607)) (node (lf 16711622825) (lf 84671925010446) (lf 16711622825) (lf 16711622825)) (lf 15504023779) (lf 70927023841401)) (node (node (lf 990878240020267148) (lf 1080958479038251036) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 8486430125394151096454) (lf 8191237155624174780436) (lf 8486430125394151096454) (lf 8486430125394151096454)) (lf 66527500755045) (lf 3162395))) (node (node (node (lf 1597575) (lf 3506535) (lf 1597575) (lf 1597575)) (node (lf 8486285992611741450374) (lf 8707502788712033533960) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 121510330785941) (lf 1949806) (lf 121510330785941) (lf 121510330785941)) (lf 140203773452463)) (node (node (lf 774704907278172292) (lf 878304192522305566) (lf 774704907278172292) (lf 774704907278172292)) (node (lf 3154485289) (lf 7305649320498383061004) (lf 3154485289) (lf 3154485289)) (lf 1135030266232520916) (lf 8523833435)) (node (node (lf 1677910025) (lf 1026930679290298440) (lf 1677910025) (lf 1677910025)) (node (lf 4228341791) (lf 120955809267726) (lf 4228341791) (lf 4228341791)) (lf 64328745918533) (lf 141304358904033)) (node (node (lf 855771350710796430) (lf 1135039057962696732) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 128106595147913) (lf 7305649328194964455450) (lf 128106595147913) (lf 128106595147913)) (lf 132506789404873) (lf 3178801))) (node (node (node (lf 2483200005) (lf 3473779) (lf 2483200005) (lf 2483200005)) (node (lf 128104447385737) (lf 8781343808202534502408) (lf 128104447385737) (lf 128104447385737)) (node (lf 122609976631495) (lf 8191345268403510935620) (lf 122609976631495) (lf 122609976631495)) (lf 1007715)) (node (node (lf 1812127763) (lf 1008913530189774888) (lf 1812127763) (lf 1812127763)) (node (lf 1098979476296204436) (lf 8117459182130410602508) (lf 1098979476296204436) (lf 1098979476296204436)) (lf 123710025195735) (lf 68727329366109)) (node (node (lf 50031738707987) (lf 131955758227542) (lf 50031738707987) (lf 50031738707987)) (node (lf 532543) (lf 129751902421006) (lf 532543) (lf 532543)) (lf 134705812644037) (lf 9482770506746634698944)) (node (node (lf 1297089473536049180) (lf 1080973873006575656) (lf 1297089473536049180) (lf 1297089473536049180)) (node (lf 1925315) (lf 8560172040397571784730) (lf 1925315) (lf 1925315)) (lf 9150666052578913616040) (lf 3440955))) (node (node (node (lf 4764803079) (lf 3441021) (lf 4764803079) (lf 4764803079)) (node (lf 368653) (lf 107761266884616) (lf 368653) (lf 368653)) (node (lf 104576584825608357357961242) (lf 8191345269503022563398) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (lf 8389566549)) (node (node (lf 99516071190675) (lf 1144021519279570988) (lf 99516071190675) (lf 99516071190675)) (node (lf 3825639449) (lf 8707908114877520871436) (lf 3825639449) (lf 3825639449)) (lf 6510338141) (lf 2089087)) (node (node (lf 6241361947) (lf 138554572824700) (lf 6241361947) (lf 6241361947)) (node (lf 11953868501719538221060) (lf 90169885884436) (lf 11953868501719538221060) (lf 11953868501719538221060)) (lf 61029942616135) (lf 3244301)) (node (node (lf 88255274414894044227608610) (lf 1080987067414741036) (lf 88255274414894044227608610) (lf 88255274414894044227608610)) (node (lf 14966972615) (lf 108862657576996) (lf 14966972615) (lf 14966972615)) (lf 1941613) (lf 3178833)))) (node (node (node (node (lf 286727) (lf 3162463) (lf 286727) (lf 286727)) (node (lf 8412526040113556504708) (lf 9298276029010826690656) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 14698569875) (lf 1605700) (lf 14698569875) (lf 14698569875)) (lf 1135039063399366828)) (node (node (lf 13490266249) (lf 878307490923020316) (lf 13490266249) (lf 13490266249)) (node (lf 3154436111) (lf 78074720927756) (lf 3154436111) (lf 3154436111)) (node (lf 12839366271999406669852) (lf 8707863122861712195676) (lf 12839366271999406669852) (lf 12839366271999406669852)) (lf 141303956283625)) (node (node (lf 10268893331) (lf 954870336271843392) (lf 10268893331) (lf 10268893331)) (node (lf 4228341787) (lf 8781343811501069385742) (lf 4228341787) (lf 4228341787)) (lf 15772442787) (lf 70927023808577)) (node (node (lf 2080595983) (lf 1080973872201269276) (lf 2080595983) (lf 2080595983)) (node (lf 4899528773) (lf 8781541973183208931348) (lf 4899528773) (lf 4899528773)) (lf 66527500754985) (lf 3211553))) (node (node (node (lf 1335443) (lf 3195245) (lf 1335443) (lf 1335443)) (node (lf 2751766537) (lf 7231790284410349322248) (lf 2751766537) (lf 2751766537)) (node (lf 134705007206549) (lf 129757271130206) (lf 134705007206549) (lf 134705007206549)) (lf 9372026984762365821102)) (node (node (lf 1216014783430770703) (lf 963877533244899358) (lf 1216014783430770703) (lf 1216014783430770703)) (node (lf 167128854790184) (lf 8781388846397831544844) (lf 167128854790184) (lf 167128854790184)) (lf 1135030266232471708) (lf 17114833147)) (node (node (lf 10330428896601853558792) (lf 1135017070347386952) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 8523341855) (lf 107761669537806) (lf 8523341855) (lf 8523341855)) (lf 107598678076773038304280644) (lf 141304224751841)) (node (node (lf 999903581552427150) (lf 1080959578684112926) (lf 999903581552427150) (lf 999903581552427150)) (node (lf 1044945627757707400) (lf 8707601877799440515098) (lf 1044945627757707400) (lf 1044945627757707400)) (lf 132506789388489) (lf 3375413))) (node (node (node (lf 10000343173) (lf 3375481) (lf 10000343173) (lf 10000343173)) (node (lf 1044936279962468488) (lf 8117306057544056471560) (lf 1044936279962468488) (lf 1044936279962468488)) (node (lf 122060220809366) (lf 8560289157077627813956) (lf 122060220809366) (lf 122060220809366)) (lf 2056437)) (node (node (lf 14161191059) (lf 1135014319756378152) (lf 14161191059) (lf 14161191059)) (node (lf 516119) (lf 9445624755439914237964) (lf 516119) (lf 516119)) (lf 140202833862815) (lf 141304224768237)) (node (node (lf 10404369013426366930962) (lf 131956429316192) (lf 10404369013426366930962) (lf 10404369013426366930962)) (node (lf 17181450430) (lf 8707854072781503954958) (lf 17181450430) (lf 17181450430)) (lf 134706081079461) (lf 3227907)) (node (node (lf 303139) (lf 1080987067146305576) (lf 303139) (lf 303139)) (node (lf 1053962173398139018) (lf 108861986488346) (lf 1053962173398139018) (lf 1053962173398139018)) (lf 8255283307) (lf 3178821))) (node (node (node (lf 10134560903) (lf 3408255) (lf 10134560903) (lf 10134560903)) (node (lf 7315234829) (lf 8781532959386884407304) (lf 7315234829) (lf 7315234829)) (node (lf 14832853147) (lf 9445732873716808532038) (lf 14832853147) (lf 14832853147)) (lf 16980582645)) (node (node (lf 99516339658901) (lf 1026927929101942830) (lf 99516339658901) (lf 99516339658901)) (node (lf 8120705081) (lf 6051198666989325418510) (lf 8120705081) (lf 8120705081)) (lf 8657838173) (lf 14093889002893577273406)) (node (node (lf 1946329101) (lf 1144052856904466556) (lf 1946329101) (lf 1946329101)) (node (lf 954873085387358340) (lf 8117306064141126238228) (lf 954873085387358340) (lf 954873085387358340)) (lf 131407277777123) (lf 3162383)) (node (node (lf 95119098552483) (lf 8265042160611307880494) (lf 95119098552483) (lf 95119098552483)) (node (lf 14966972559) (lf 7305793448880598712356) (lf 14966972559) (lf 14966972559)) (lf 1639378441399517284) (lf 3293521)))) (node (node (node (node (lf 9518817198302440767492) (lf 3514795) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 6912548903) (lf 1117024664285020260) (lf 6912548903) (lf 6912548903)) (node (lf 51132995624981) (lf 1622086) (lf 51132995624981) (lf 51132995624981)) (lf 13503516619794991923246)) (node (node (lf 1269899) (lf 963877533110681628) (lf 1269899) (lf 1269899)) (node (lf 7449468943) (lf 81373255860236) (lf 7449468943) (lf 7449468943)) (node (lf 123709890978005) (lf 8781695135152958406748) (lf 123709890978005) (lf 123709890978005)) (lf 140754200461496)) (node (node (lf 10671546515) (lf 1035935129564659776) (lf 10671546515) (lf 10671546515)) (node (lf 16778772667) (lf 90169483231246) (lf 16778772667) (lf 16778772667)) (lf 59930162520133) (lf 70926889394241)) (node (node (lf 6375596047) (lf 1080987066340999196) (lf 6375596047) (lf 6375596047)) (node (lf 4899528713) (lf 130851816718356) (lf 4899528713) (lf 4899528713)) (lf 57731139051561) (lf 3309861))) (node (node (node (lf 1089541) (lf 3244399) (lf 1089541) (lf 1089541)) (node (lf 3825541129) (lf 8559955857719852957704) (lf 3825541129) (lf 3825541129)) (node (lf 1098999269653364884) (lf 8191246189211708604484) (lf 1098999269653364884) (lf 1098999269653364884)) (lf 141303419363565)) (node (node (lf 9597722761) (lf 1116999920575774750) (lf 9597722761) (lf 9597722761)) (node (lf 1482805) (lf 7305793435686459179020) (lf 1482805) (lf 1482805)) (lf 53332690001951) (lf 17114816747)) (node (node (lf 84122707067016) (lf 1026937276360065108) (lf 84122707067016) (lf 84122707067016)) (node (lf 17114341567) (lf 8707745986390446866446) (lf 17114341567) (lf 17114341567)) (lf 128108474425541) (lf 141304224555201)) (node (node (lf 4362330137) (lf 1080962877890134056) (lf 4362330137) (lf 4362330137)) (node (lf 876623) (lf 1261594) (lf 876623) (lf 876623)) (lf 128108474212521) (lf 3506485))) (node (node (node (lf 11074117765) (lf 3473785) (lf 11074117765) (lf 11074117765)) (node (lf 7181131823) (lf 107761266884616) (lf 7181131823) (lf 7181131823)) (node (lf 1794139) (lf 8781695121958818873412) (lf 1794139) (lf 1794139)) (lf 2056403)) (node (node (lf 1220629) (lf 900827139401121836) (lf 1220629) (lf 1220629)) (node (lf 1515671) (lf 129751768203276) (lf 1515671) (lf 1515671)) (lf 140202699579551) (lf 141304224719069)) (node (node (lf 6862900449933387776138) (lf 1035953271707844708) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 811075) (lf 8781695092272004923406) (lf 811075) (lf 811075)) (lf 9003074085041039229092) (lf 3514795)) (node (node (lf 15235063971) (lf 9150611973642008690728) (lf 15235063971) (lf 15235063971)) (node (lf 909391) (lf 127553684439066) (lf 909391) (lf 909391)) (lf 909419) (lf 3293509))) (node (node (node (lf 11208351879) (lf 878300893584719896) (lf 11208351879) (lf 11208351879)) (node (lf 59926403915789) (lf 127552476479496) (lf 59926403915789) (lf 59926403915789)) (node (lf 14698569883) (lf 130856648556636) (lf 14698569883) (lf 14698569883)) (lf 16980549861)) (node (node (lf 117110136348821) (lf 878307492533633076) (lf 117110136348821) (lf 117110136348821)) (node (lf 12953526453) (lf 8117234003248553295886) (lf 12953526453) (lf 12953526453)) (lf 141302345490653) (lf 141304358887615)) (node (node (lf 86322065875085) (lf 7895918118056491204636) (lf 86322065875085) (lf 86322065875085)) (node (lf 1630279) (lf 107762072190996) (lf 1630279) (lf 1630279)) (lf 128108608413863) (lf 3326223)) (node (node (lf 125906229436579) (lf 9150593972437638709312) (lf 125906229436579) (lf 125906229436579)) (node (lf 184724396556360) (lf 108862657576996) (lf 184724396556360) (lf 184724396556360)) (lf 1639378441399468076) (lf 3490133)))) (node (node (node (node (lf 1335429) (lf 3457381) (lf 1335429) (lf 1335429)) (node (lf 11745419427) (lf 6051171642093026263048) (lf 11745419427) (lf 11745419427)) (node (lf 64327672045589) (lf 1802332) (lf 64327672045589) (lf 64327672045589)) (lf 140203907735783)) (node (node (lf 147337511141389) (lf 1116999920441557020) (lf 147337511141389) (lf 147337511141389)) (node (lf 130854635823270) (lf 7231817308207136849932) (lf 130854635823270) (lf 130854635823270)) (node (lf 139103322218709) (lf 8781713150650979549278) (lf 139103322218709) (lf 139103322218709)) (lf 8523849851)) (node (node (lf 14429642887) (lf 1144021520621748288) (lf 14429642887) (lf 14429642887)) (node (lf 4362592303) (lf 8707601871202370748430) (lf 4362592303) (lf 4362592303)) (lf 59930430971973) (lf 141304359002337)) (node (node (lf 122606218076303) (lf 8486529180390187106332) (lf 122606218076303) (lf 122606218076303)) (node (lf 57729259970569) (lf 8781650059574266019860) (lf 57729259970569) (lf 57729259970569)) (lf 132506789404901) (lf 3195179))) (node (node (node (lf 4630585349) (lf 3482023) (lf 4630585349) (lf 4630585349)) (node (lf 128104447402149) (lf 84671522357256) (lf 128104447402149) (lf 128104447402149)) (node (lf 1761367) (lf 127556503011396) (lf 1761367) (lf 1761367)) (lf 140753663541484)) (node (node (lf 1147016) (lf 878300894658461736) (lf 1147016) (lf 1147016)) (node (lf 101716973625493) (lf 8560172032700990390284) (lf 101716973625493) (lf 101716973625493)) (lf 105785658228184424664186958) (lf 9372081034554964132026)) (node (node (lf 1269787) (lf 1135023667417153620) (lf 1269787) (lf 1269787)) (node (lf 12819226783) (lf 8191246159524894654478) (lf 12819226783) (lf 12819226783)) (lf 125909316706469) (lf 141303419248833)) (node (node (lf 6510092317) (lf 7822320299542938452008) (lf 6510092317) (lf 6510092317)) (node (lf 1794255) (lf 7305793443383040573466) (lf 1794255) (lf 1794255)) (lf 136904835670185) (lf 3506487))) (node (node (node (lf 13221798021) (lf 3219847) (lf 13221798021) (lf 13221798021)) (node (lf 1342130966965354530) (lf 122054918258696) (lf 1342130966965354530) (lf 1342130966965354530)) (node (lf 6241869851) (lf 127556637229126) (lf 6241869851) (lf 6241869851)) (lf 8121131109)) (node (node (lf 46732801187861) (lf 1026927928967725100) (lf 46732801187861) (lf 46732801187861)) (node (lf 104465954029718) (lf 8560280119092047478796) (lf 104465954029718) (lf 104465954029718)) (lf 9371954918371161129118) (lf 1153060609606975708)) (node (node (lf 8043618172539877081226) (lf 131956831969382) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 1859779) (lf 7231817312605183361044) (lf 1859779) (lf 1859779)) (lf 9003074085041038983332) (lf 3227913)) (node (node (lf 29140078370853) (lf 9298275998224501112872) (lf 29140078370853) (lf 29140078370853)) (node (lf 5302181903) (lf 8781641055673546145818) (lf 5302181903) (lf 5302181903)) (lf 15906726115) (lf 3162443))) (node (node (node (lf 1122313) (lf 1008913529116033048) (lf 1122313) (lf 1122313)) (node (lf 129753983254668) (lf 8560280116893024223240) (lf 129753983254668) (lf 129753983254668)) (node (lf 68725987057755) (lf 130856782774366) (lf 68725987057755) (lf 68725987057755)) (lf 16443547829)) (node (node (lf 7822230218758660702340) (lf 1026927929504596020) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 12953526441) (lf 8781316789903305113614) (lf 12953526441) (lf 12953526441)) (lf 17181712606) (lf 1153061709118423230)) (node (node (lf 86321998758028) (lf 7379454319987958022172) (lf 86321998758028) (lf 86321998758028)) (node (lf 127008023060679) (lf 127553281785876) (lf 127008023060679) (lf 127008023060679)) (lf 1071984270166999206) (lf 3326229)) (node (node (lf 125905424130181) (lf 1144046259633373248) (lf 125905424130181) (lf 125905424130181)) (node (lf 5839167571) (lf 122056797306916) (lf 5839167571) (lf 5839167571)) (lf 139104396091621) (lf 3473751))))) (node (node (node (node (node (lf 286725) (lf 3195229) (lf 286725) (lf 286725)) (node (lf 8412526040113757855906) (lf 1117024662405972040) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 14295916691) (lf 8781641061171104284708) (lf 14295916691) (lf 14295916691)) (lf 1080994218402152620)) (node (node (lf 9740205152083657170948) (lf 878294296783290396) (lf 9740205152083657170948) (lf 9740205152083657170948)) (node (lf 516143) (lf 8781695088973470040072) (lf 516143) (lf 516143)) (node (lf 68725987057693) (lf 130857722298476) (lf 68725987057693) (lf 68725987057693)) (lf 13872528070710125199416)) (node (node (lf 5838675991) (lf 900827140340645946) (lf 5838675991) (lf 5838675991)) (node (lf 16711622809) (lf 8191048001141289992206) (lf 16711622809) (lf 16711622809)) (lf 15772459235) (lf 70927023841377)) (node (node (lf 120956816359564) (lf 1080962877084827676) (lf 120956816359564) (lf 120956816359564)) (node (lf 8486466154191170060422) (lf 8560172037099036901396) (lf 8486466154191170060422) (lf 8486466154191170060422)) (lf 57731273498697) (lf 3195163))) (node (node (node (lf 1204363) (lf 3539303) (lf 1204363) (lf 1204363)) (node (lf 1384489) (lf 5682263782215928414216) (lf 1384489) (lf 1384489)) (node (lf 117112149942421) (lf 2097280) (lf 117112149942421) (lf 117112149942421)) (lf 9372026984762366017742)) (node (node (lf 1171471) (lf 878307491057238046) (lf 1171471) (lf 1171471)) (node (lf 4362461229) (lf 90169349013516) (lf 4362461229) (lf 4362461229)) (lf 1008927827197329564) (lf 8523833403)) (node (node (lf 1677893641) (lf 1035937878545055816) (lf 1677893641) (lf 1677893641)) (node (lf 8523341883) (lf 127552879132686) (lf 8523341883) (lf 8523341883)) (lf 64328745918501) (lf 141304358904001)) (node (node (lf 999886538786652302) (lf 9298275991627431346204) (lf 999886538786652302) (lf 999886538786652302)) (node (lf 128106595131529) (lf 90170288537626) (lf 128106595131529) (lf 128106595131529)) (lf 132506789404841) (lf 3211569))) (node (node (node (lf 4630683653) (lf 3506547) (lf 4630683653) (lf 4630683653)) (node (lf 128105521160329) (lf 90169080578056) (lf 128105521160329) (lf 128105521160329)) (node (lf 118211661586583) (lf 8560280149878373056580) (lf 118211661586583) (lf 118211661586583)) (lf 1007699)) (node (node (lf 5570256915) (lf 1026927928699289640) (lf 5570256915) (lf 5570256915)) (node (lf 134152566636692) (lf 8191246158425383026700) (lf 134152566636692) (lf 134152566636692)) (lf 140202833862871) (lf 14020102025499227619436)) (node (node (lf 10404224882845128286226) (lf 1144031966183538774) (lf 10404224882845128286226) (lf 10404224882845128286226)) (node (lf 1056833) (lf 130851414065166) (lf 1056833) (lf 1056833)) (lf 134705812644005) (lf 9482770504547611443392)) (node (node (lf 1297089473536049176) (lf 9150485872852442087464) (lf 1297089473536049176) (lf 1297089473536049176)) (node (lf 1925339) (lf 8707745992987516633114) (lf 1925339) (lf 1925339)) (lf 1925227) (lf 3522875))) (node (node (node (lf 1543626759) (lf 3539325) (lf 1543626759) (lf 1543626759)) (node (lf 892973) (lf 8117450172732132589576) (lf 892973) (lf 892973)) (node (lf 14967087323) (lf 8560280150977884684358) (lf 14967087323) (lf 14967087323)) (lf 8389566517)) (node (node (lf 117108257235091) (lf 878307492130979886) (lf 117108257235091) (lf 117108257235091)) (node (lf 8120639541) (lf 8781695091172493295628) (lf 8120639541) (lf 8120639541)) (lf 6510338141) (lf 70927023726687)) (node (node (lf 15944730714125) (lf 139654084452478) (lf 15944730714125) (lf 15944730714125)) (node (lf 11953940559313576148996) (lf 7231862348601457147924) (lf 11953940559313576148996) (lf 11953940559313576148996)) (lf 57731273252903) (lf 3260685)) (node (node (lf 88255274378863047984037892) (lf 1144046258291195948) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 16040714439) (lf 1343524) (lf 16040714439) (lf 16040714439)) (lf 68726792478821) (lf 3211601)))) (node (node (node (node (lf 286739) (lf 3277151) (lf 286739) (lf 286739)) (node (lf 8412526040113757855876) (lf 9372063005305799114848) (lf 8412526040113757855876) (lf 8412526040113757855876)) (node (lf 8043744303020015894674) (lf 120959433146436) (lf 8043744303020015894674) (lf 8043744303020015894674)) (lf 1957999)) (node (node (lf 7379454317793297612932) (lf 900805696709787676) (lf 7379454317793297612932) (lf 7379454317793297612932)) (node (lf 7449468967) (lf 8559928838321111941132) (lf 7449468967) (lf 7449468967)) (node (lf 12839492374438441861148) (lf 8781650099156684619868) (lf 12839492374438441861148) (lf 12839492374438441861148)) (lf 141303956185273)) (node (node (lf 10671562903) (lf 963877535526600768) (lf 10671562903) (lf 10671562903)) (node (lf 8254873627) (lf 90169483231246) (lf 8254873627) (lf 8254873627)) (lf 8634112179769926238370) (lf 70927023611969)) (node (node (lf 6375596059) (lf 1080980469271134236) (lf 6375596059) (lf 6375596059)) (node (lf 57729259987013) (lf 120956211920916) (lf 57729259987013) (lf 57729259987013)) (lf 57731273269289) (lf 3277089))) (node (node (node (lf 1597587) (lf 3244397) (lf 1597587) (lf 1597587)) (node (lf 7046766629) (lf 81372987424776) (lf 7046766629) (lf 7046766629)) (node (lf 134704470204565) (lf 130857453863016) (lf 134704470204565) (lf 134704470204565)) (lf 9372026984762097385646)) (node (node (lf 11745353871) (lf 1008913529518686238) (lf 11745353871) (lf 11745353871)) (node (lf 167130062766124) (lf 107761535320076) (lf 167130062766124) (lf 167130062766124)) (lf 1826911) (lf 16980599019)) (node (node (lf 84122774184073) (lf 1144024269602144328) (lf 84122774184073) (lf 84122774184073)) (node (lf 12953575611) (lf 8117450176030667472910) (lf 12953575611) (lf 12953575611)) (lf 107598678076773038304280612) (lf 141304224751809)) (node (node (lf 8191210140077751713934) (lf 8265006123018195828766) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 127556839325832) (lf 8781388854094412939290) (lf 127556839325832) (lf 127556839325832)) (lf 132506789388457) (lf 3391797))) (node (node (node (lf 11074084997) (lf 3408249) (lf 11074084997) (lf 11074084997)) (node (lf 1044936279962452104) (lf 8191093033839028895752) (lf 1044936279962452104) (lf 1044936279962452104)) (node (lf 118211594469526) (lf 8707863109667572662340) (lf 118211594469526) (lf 118211594469526)) (lf 2007267)) (node (node (lf 10403111059) (lf 878297596391964716) (lf 10403111059) (lf 10403111059)) (node (lf 1396149973103722518) (lf 120955675049996) (lf 1396149973103722518) (lf 1396149973103722518)) (lf 140202699612375) (lf 141304224768221)) (node (node (lf 102815008792731) (lf 1117015865977405536) (lf 102815008792731) (lf 102815008792731)) (node (lf 17181450424) (lf 8781641049076476379150) (lf 17181450424) (lf 17181450424)) (lf 130307497435301) (lf 3252619)) (node (node (lf 319523) (lf 9298167911833444024360) (lf 319523) (lf 319523)) (node (lf 1695823) (lf 8560181047596826542106) (lf 1695823) (lf 1695823)) (lf 893035) (lf 3195205))) (node (node (node (lf 11208302727) (lf 3441023) (lf 11208302727) (lf 11208302727)) (node (lf 3020201997) (lf 108860778528776) (lf 3020201997) (lf 3020201997)) (node (lf 14967070931) (lf 122060555403356) (lf 14967070931) (lf 14967070931)) (lf 16712114405)) (node (node (lf 117108525703317) (lf 131954482987054) (lf 117108525703317) (lf 117108525703317)) (node (lf 3825541145) (lf 81373390077966) (lf 3825541145) (lf 3825541145)) (lf 794717) (lf 141304358985967)) (node (node (lf 6241361941) (lf 1080949682676662296) (lf 6241361941) (lf 6241361941)) (node (lf 1026930679425286276) (lf 8191093040436098662420) (lf 1026930679425286276) (lf 1026930679425286276)) (lf 128108608643271) (lf 3211535)) (node (node (lf 125905424130211) (lf 1080987067548958766) (lf 125905424130211) (lf 125905424130211)) (node (lf 16040714383) (lf 107763145932836) (lf 16040714383) (lf 16040714383)) (lf 1639370194860933164) (lf 3342673)))) (node (node (node (node (lf 1106053) (lf 3309923) (lf 1106053) (lf 1106053)) (node (lf 6912598055) (lf 1144046262183510118) (lf 6912598055) (lf 6912598055)) (node (lf 46734814781461) (lf 120959567364166) (lf 46734814781461) (lf 46734814781461)) (lf 13503584176538449985582)) (node (node (lf 1155085) (lf 1008913529384468508) (lf 1155085) (lf 1155085)) (node (lf 131403384938639) (lf 8559955859918876213260) (lf 131403384938639) (lf 131403384938639)) (node (lf 139103322218715) (lf 9445777921807710224476) (lf 139103322218715) (lf 139103322218715)) (lf 136905574121656)) (node (node (lf 14429642899) (lf 131954483134528) (lf 14429642899) (lf 14429642899)) (node (lf 137451705688218) (lf 8117306060842591354894) (lf 137451705688218) (lf 137451705688218)) (lf 59930162520101) (lf 70926620958785)) (node (node (lf 6375858207) (lf 9150593952646429409308) (lf 6375858207) (lf 6375858207)) (node (lf 57729259986953) (lf 8560280123490093989908) (lf 57729259986953) (lf 57729259986953)) (lf 66527500509225) (lf 3375401))) (node (node (node (lf 872488965) (lf 3285391) (lf 872488965) (lf 872488965)) (node (lf 7046766601) (lf 8707529810309797806088) (lf 7046766601) (lf 7046766601)) (node (lf 1098995421161226388) (lf 8560181070686570725444) (lf 1098995421161226388) (lf 1098995421161226388)) (lf 141303419363561)) (node (node (lf 9530605704) (lf 1135014319085289502) (lf 9530605704) (lf 9530605704)) (node (lf 1387172460663054372) (lf 107761535320076) (lf 1387172460663054372) (lf 1387172460663054372)) (lf 69825498701855) (lf 17114816731)) (node (node (lf 101165338640532) (lf 1035944475614822484) (lf 101165338640532) (lf 101165338640532)) (node (lf 12819325103) (lf 8781532962685419290638) (lf 12819325103) (lf 12819325103)) (lf 128108474425509) (lf 141303956250849)) (node (node (lf 6510092319) (lf 8265006128515753967656) (lf 6510092319) (lf 6510092319)) (node (lf 876635) (lf 120956614574106) (lf 876635) (lf 876635)) (lf 136905372803273) (lf 3359031))) (node (node (node (lf 13221601413) (lf 3506553) (lf 13221601413) (lf 13221601413)) (node (lf 1342104577880981538) (lf 108860778528776) (lf 1342104577880981538) (lf 1342104577880981538)) (node (lf 6376104027) (lf 8781713136357328388164) (lf 6376104027) (lf 6376104027)) (lf 1859795)) (node (node (lf 29139004497941) (lf 954870334929666092) (lf 29139004497941) (lf 29139004497941)) (node (lf 1564839) (lf 130851279847436) (lf 1564839) (lf 1564839)) (lf 9371954918371161194702) (lf 141304224653533)) (node (node (lf 8043492070650799079562) (lf 131956697751652) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 1614019) (lf 8781713106670514438158) (lf 1614019) (lf 1614019)) (lf 8707908163813707907236) (lf 3383707)) (node (node (lf 15235080355) (lf 9150620980841263448104) (lf 15235080355) (lf 15235080355)) (node (lf 647183) (lf 129752707727386) (lf 647183) (lf 647183)) (lf 876643) (lf 3342661))) (node (node (node (lf 13355835527) (lf 878307490654584856) (lf 13355835527) (lf 13355835527)) (node (lf 130303739076749) (lf 129751499767816) (lf 130303739076749) (lf 130303739076749)) (node (lf 16846119067) (lf 140752253354076) (lf 16846119067) (lf 16846119067)) (lf 16980549845)) (node (node (lf 6641530511650192507012) (lf 900827139937992756) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 12416622761) (lf 8191020979543525720078) (lf 12416622761) (lf 12416622761)) (lf 140752589668572) (lf 141304358756543)) (node (node (lf 121506572230805) (lf 8264852999531353325596) (lf 121506572230805) (lf 121506572230805)) (node (lf 56630687899719) (lf 108861583835156) (lf 56630687899719) (lf 56630687899719)) (lf 131407143526599) (lf 3178773)) (node (node (lf 95119098552453) (lf 9298167925027583557696) (lf 95119098552453) (lf 95119098552453)) (node (lf 22549217352) (lf 8117459195324550135844) (lf 22549217352) (lf 22549217352)) (lf 139104396091627) (lf 3359063)))) (node (node (node (node (lf 1597573) (lf 3359079) (lf 1597573) (lf 1597573)) (node (lf 15503515811) (lf 78074452492296) (lf 15503515811) (lf 15503515811)) (node (lf 64327135043605) (lf 1818718) (lf 64327135043605) (lf 64327135043605)) (lf 132507192058031)) (node (node (lf 1206988891270258692) (lf 1135014318951071772) (lf 1206988891270258692) (lf 1206988891270258692)) (node (lf 130853629116558) (lf 84671790792716) (lf 130853629116558) (lf 130853629116558)) (node (lf 123709890928797) (lf 8781713156148537688168) (lf 123709890928797) (lf 123709890928797)) (lf 8389615723)) (node (node (lf 7895918115861830975622) (lf 954873085252239432) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 4362592287) (lf 8781388847497343172622) (lf 4362592287) (lf 4362592287)) (lf 59930430971941) (lf 141304359002305)) (node (node (lf 122608365592731) (lf 1080989265364287516) (lf 122608365592731) (lf 122608365592731)) (node (lf 7047028745) (lf 8781695095570539806740) (lf 7047028745) (lf 7047028745)) (lf 128108608659657) (lf 3244331))) (node (node (node (lf 1409392645) (lf 3359091) (lf 1409392645) (lf 1409392645)) (node (lf 128104447402121) (lf 7231817306008113594376) (lf 128104447402121) (lf 128104447402121)) (node (lf 52232641470535) (lf 129755526299716) (lf 52232641470535) (lf 52232641470535)) (lf 140753663541480)) (node (node (lf 1204243) (lf 878307491728326696) (lf 1204243) (lf 1204243)) (node (lf 134702322458773) (lf 8781532961585907662860) (lf 134702322458773) (lf 134702322458773)) (lf 105784551419033653416149022) (lf 2072701)) (node (node (lf 32437673631771) (lf 1144030866671910996) (lf 32437673631771) (lf 32437673631771)) (node (lf 17114325167) (lf 120955809267726) (lf 17114325167) (lf 17114325167)) (lf 134706081112293) (lf 9482770506747171700960)) (node (node (lf 6510092313) (lf 8265042157312772997160) (lf 6510092313) (lf 6510092313)) (node (lf 1925327) (lf 107762474844186) (lf 1925327) (lf 1925327)) (lf 9150666052579048063144) (lf 3522871))) (node (node (node (lf 1105927) (lf 3375485) (lf 1105927) (lf 1105927)) (node (lf 1342130966965370914) (lf 127552476479496) (lf 1342130966965370914) (lf 1342130966965370914)) (node (lf 6376087635) (lf 129755660517446) (lf 6376087635) (lf 6376087635)) (lf 8121131093)) (node (node (lf 83417800140907063963435012) (lf 131952939196460) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 1515577) (lf 8781641047976964751372) (lf 1515577) (lf 1515577)) (lf 9371954918370892693662) (lf 1153060609606910172)) (node (node (lf 1286173) (lf 1117019164512288870) (lf 1286173) (lf 1286173)) (node (lf 1613893) (lf 8117261028144852451348) (lf 1613893) (lf 1613893)) (lf 1892455) (lf 3326217)) (node (node (lf 55528357437477) (lf 9372080988917983051816) (lf 55528357437477) (lf 55528357437477)) (node (lf 7449862223) (lf 8560289133987883630618) (lf 7449862223) (lf 7449862223)) (lf 16846266603) (lf 3195211))) (node (node (node (lf 40134926082057) (lf 1026927927625547800) (lf 40134926082057) (lf 40134926082057)) (node (lf 15839109260) (lf 8707854069482969071624) (lf 15839109260) (lf 15839109260)) (node (lf 68725718605909) (lf 140752387571806) (lf 68725718605909) (lf 68725718605909)) (lf 16443416757)) (node (node (lf 7822230220957683957892) (lf 131954483036212) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 12953526425) (lf 6051225688587089690638) (lf 12953526425) (lf 12953526425)) (lf 17181712604) (lf 1153061708313116862)) (node (node (lf 990878240020267148) (lf 8412471988117571960860) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 127008023044231) (lf 130851816718356) (lf 127008023044231) (lf 127008023044231)) (lf 1044962122311188646) (lf 3326231)) (node (node (lf 99517413499013) (lf 8486529204579442917448) (lf 99517413499013) (lf 99517413499013)) (node (lf 6107603027) (lf 127554355527716) (lf 6107603027) (lf 6107603027)) (lf 132507057823917) (lf 3490135))))) (node (node (node (node (node (lf 548869) (lf 3277149) (lf 548869) (lf 548869)) (node (lf 8412490009117514285188) (lf 1117024664016584800) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 14698602707) (lf 9445732855025110859812) (lf 14698602707) (lf 14698602707)) (lf 1135039063399415980)) (node (node (lf 11342651529) (lf 878297595318222876) (lf 11342651529) (lf 11342651529)) (node (lf 385039) (lf 6051171644292049518604) (lf 385039) (lf 385039)) (node (lf 68725718556701) (lf 140753461313646) (lf 68725718556701) (lf 68725718556701)) (lf 1693423836756607032)) (node (node (lf 5838725143) (lf 131954483085370) (lf 5838725143) (lf 5838725143)) (node (lf 9150449853405299277976) (lf 8559982882616152113166) (lf 9150449853405299277976) (lf 9150449853405299277976)) (lf 15369789603) (lf 70927023841345)) (node (node (lf 1302559) (lf 8265006121918684200988) (lf 1302559) (lf 1302559)) (node (lf 8486466157489704943750) (lf 108861583835156) (lf 8486466157489704943750) (lf 8486466157489704943750)) (lf 57731273498665) (lf 3277083))) (node (node (node (lf 1335435) (lf 3309929) (lf 1335435) (lf 1335435)) (node (lf 2751782921) (lf 6051198663690790535176) (lf 2751782921) (lf 2751782921)) (node (lf 134705007206597) (lf 127558113624156) (lf 134705007206597) (lf 134705007206597)) (lf 9372026984762366017710)) (node (node (lf 1216014782356905990) (lf 900827138461597726) (lf 1216014782356905990) (lf 1216014782356905990)) (node (lf 4362461225) (lf 8117306059743079727116) (lf 4362461225) (lf 4362461225)) (lf 1135030266232520860) (lf 8255266875)) (node (node (lf 3825410069) (lf 131954818703432) (lf 3825410069) (lf 3825410069)) (node (lf 4228243487) (lf 130851414065166) (lf 4228243487) (lf 4228243487)) (lf 59930162274341) (lf 141304358772929)) (node (node (lf 999903581552459926) (lf 9372062967922403770396) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 127556839325892) (lf 8117306067439661121562) (lf 127556839325892) (lf 127556839325892)) (lf 136904835915977) (lf 3309873))) (node (node (node (lf 4630814725) (lf 3539315) (lf 4630814725) (lf 4630814725)) (node (lf 1044936279962468516) (lf 7231862342004387381256) (lf 1044936279962468516) (lf 1044936279962468516)) (node (lf 122609976533143) (lf 8707854102468317904964) (lf 122609976533143) (lf 122609976533143)) (lf 811091)) (node (node (lf 10134659219) (lf 131954482937896) (lf 10134659219) (lf 10134659219)) (node (lf 516153) (lf 8560181039900245147660) (lf 516153) (lf 516153)) (lf 123710025162911) (lf 14020102025499227619420)) (node (node (lf 10404368998033204142098) (lf 1026943873429831776) (lf 10404368998033204142098) (lf 10404368998033204142098)) (node (lf 12953567416) (lf 8191345238716696985614) (lf 12953567416) (lf 12953567416)) (lf 128108474179749) (lf 9482761497348356702400)) (node (node (lf 1297089473536032792) (lf 9298059825442386935848) (lf 1297089473536032792) (lf 1297089473536032792)) (node (lf 1794187) (lf 8781532969282489057306) (lf 1794187) (lf 1794187)) (lf 7449976939) (lf 3350935))) (node (node (node (lf 4764852231) (lf 3359103) (lf 4764852231) (lf 4764852231)) (node (lf 3020201997) (lf 8560172030501967134728) (lf 3020201997) (lf 3020201997)) (node (lf 14832853203) (lf 8560289158177139441734) (lf 14832853203) (lf 14832853203)) (lf 7852564565)) (node (node (lf 99516339626131) (lf 900827139535339566) (lf 99516339626131) (lf 99516339626131)) (node (lf 4362543145) (lf 8781713105571002810380) (lf 4362543145) (lf 4362543145)) (lf 8657838175) (lf 14093889002893577404510)) (node (node (lf 51129237069845) (lf 1135043458626453624) (lf 51129237069845) (lf 51129237069845)) (node (lf 11953940565910645915652) (lf 7305649324896429572116) (lf 11953940565910645915652) (lf 11953940565910645915652)) (lf 13208364209916567371814) (lf 3293453)) (node (node (lf 88255274414894044026257412) (lf 8265006131814288850990) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 13893165199) (lf 120957285662756) (lf 13893165199) (lf 13893165199)) (lf 68726792478765) (lf 3244369)))) (node (node (node (node (lf 548883) (lf 3318163) (lf 548883) (lf 548883)) (node (lf 1368103) (lf 9372081019704308629600) (lf 1368103) (lf 1368103)) (node (lf 1744981) (lf 127556503011396) (lf 1744981) (lf 1744981)) (lf 69826438291503)) (node (node (lf 1155211) (lf 900827138327379996) (lf 1155211) (lf 1155211)) (node (lf 7449600047) (lf 8781289767206029213708) (lf 7449600047) (lf 7449600047)) (node (lf 12839492372788973043740) (lf 9445732885811436437596) (lf 12839492372788973043740) (lf 12839492372788973043740)) (lf 140754200461544)) (node (node (lf 10268893319) (lf 1008913531800387648) (lf 10268893319) (lf 10268893319)) (node (lf 1414197357364863002) (lf 7231862345302922264590) (lf 1414197357364863002) (lf 1414197357364863002)) (lf 1876069) (lf 70926889590881)) (node (node (lf 2080563215) (lf 8265105201110486532124) (lf 2080563215) (lf 2080563215)) (node (lf 40136939708425) (lf 127553281785876) (lf 40136939708425) (lf 40136939708425)) (lf 66527500738633) (lf 3326241))) (node (node (node (lf 1597603) (lf 3309933) (lf 1597603) (lf 1597603)) (node (lf 31338833158153) (lf 8117233999950018412552) (lf 31338833158153) (lf 31338833158153)) (node (lf 1098999269653364932) (lf 108864805060676) (lf 1098999269653364932) (lf 1098999269653364932)) (lf 9372022478413690945710)) (node (node (lf 13892837519) (lf 1026927928028200990) (lf 13892837519) (lf 13892837519)) (node (lf 167130062766120) (lf 1146892) (lf 167130062766120) (lf 167130062766120)) (lf 69825498701915) (lf 16980599003)) (node (node (lf 101715094446217) (lf 963886881576763476) (lf 101715094446217) (lf 101715094446217)) (node (lf 12953575599) (lf 8191237152325639897102) (lf 12953575599) (lf 12953575599)) (lf 107598678058756990325784612) (lf 141304224686305)) (node (node (lf 2080612377) (lf 7379472340983537303592) (lf 2080612377) (lf 2080612377)) (node (lf 127556839309448) (lf 107762474844186) (lf 127556839309448) (lf 127556839309448)) (lf 136904835899593) (lf 3424565))) (node (node (node (lf 13221568645) (lf 3424633) (lf 13221568645) (lf 13221568645)) (node (lf 7181033517) (lf 8707601867903835865096) (lf 7181033517) (lf 7181033517)) (node (lf 122060220711062) (lf 8781650085962545086532) (lf 122060220711062) (lf 122060220711062)) (lf 2007251)) (node (node (lf 14161240211) (lf 878300894926897196) (lf 14161240211) (lf 14161240211)) (node (lf 1564857) (lf 122055186694156) (lf 1564857) (lf 1564857)) (lf 122610245099679) (lf 139105067180253)) (node (node (lf 120407194837147) (lf 1135030264486920288) (lf 120407194837147) (lf 120407194837147)) (node (lf 565315) (lf 8781650056275731136526) (lf 565315) (lf 565315)) (lf 134705543946405) (lf 3318163)) (node (node (lf 811043) (lf 8486529186987256873000) (lf 811043) (lf 811043)) (node (lf 647239) (lf 120956614574106) (lf 647239) (lf 647239)) (lf 7449960547) (lf 3227973))) (node (node (node (lf 13355786375) (lf 3506559) (lf 13355786375) (lf 13355786375)) (node (lf 7315234853) (lf 120955406614536) (lf 7315234853) (lf 7315234853)) (node (lf 16846151899) (lf 127558113624156) (lf 16846151899) (lf 16846151899)) (lf 16712114389)) (node (node (lf 117108257235077) (lf 1116999921649516590) (lf 117108257235077) (lf 117108257235077)) (node (lf 8120639529) (lf 7231790287708884205582) (lf 8120639529) (lf 8120639529)) (lf 8657838173) (lf 141304358985951)) (node (node (lf 6241361933) (lf 1080956279746527256) (lf 6241361933) (lf 6241361933)) (node (lf 8412670170696942895236) (lf 8707601874500905631764) (lf 8412670170696942895236) (lf 8412670170696942895236)) (lf 131407277777095) (lf 3244303)) (node (node (lf 99517413499043) (lf 8265042170506912530496) (lf 99517413499043) (lf 99517413499043)) (node (lf 6510207049) (lf 8117450188125295378468) (lf 6510207049) (lf 6510207049)) (lf 1639378441399517228) (lf 3391829)))) (node (node (node (node (lf 1138821) (lf 3375461) (lf 1138821) (lf 1138821)) (node (lf 11745435815) (lf 1144050660901109880) (lf 11745435815) (lf 11745435815)) (node (lf 64327672045637) (lf 127556637229126) (lf 64327672045637) (lf 64327672045637)) (lf 13503584176538181550126)) (node (node (lf 147336437276676) (lf 1026927927893983260) (lf 147336437276676) (lf 147336437276676)) (node (lf 131404458745999) (lf 6051225687487578062860) (lf 131404458745999) (lf 131404458745999)) (node (lf 139103053766869) (lf 8781713149551467921500) (lf 139103053766869) (lf 139103053766869)) (lf 140754200363192)) (node (node (lf 10671546503) (lf 1116999922857476160) (lf 10671546503) (lf 10671546503)) (node (lf 1564735) (lf 8191093037137563779086) (lf 1564735) (lf 1564735)) (lf 55531981545509) (lf 141304359002361)) (node (node (lf 87421577519247) (lf 9298167905236374257692) (lf 87421577519247) (lf 87421577519247)) (node (lf 7047028805) (lf 8707854076080038838292) (lf 7047028805) (lf 7047028805)) (lf 13282128667113555558440) (lf 3457321))) (node (node (node (lf 1409359877) (lf 3309935) (lf 1409359877) (lf 1409359877)) (node (lf 89464347826474012186542088) (lf 8781316786604770230280) (lf 89464347826474012186542088) (lf 89464347826474012186542088)) (node (lf 9003002017000365523092) (lf 120959433146436) (lf 9003002017000365523092) (lf 9003002017000365523092)) (lf 141303419347177)) (node (node (lf 1163404) (lf 1144021518340046878) (lf 1163404) (lf 1163404)) (node (lf 1387172460663054356) (lf 8117450174931155845132) (lf 1387172460663054356) (lf 1387172460663054356)) (lf 69825364451415) (lf 17114816699)) (node (node (lf 101165338640520) (lf 131955624009812) (lf 101165338640520) (lf 101165338640520)) (node (lf 12819325087) (lf 108861181181966) (lf 12819325087) (lf 12819325087)) (lf 130307497681093) (lf 141303956250817)) (node (node (lf 4362313753) (lf 9150449844055423057960) (lf 4362313753) (lf 4362313753)) (node (lf 1486246157188972610) (lf 127553684439066) (lf 1486246157188972610) (lf 1486246157188972610)) (lf 136905372803241) (lf 3408183))) (node (node (node (lf 11074183301) (lf 3539321) (lf 11074183301) (lf 11074183301)) (node (lf 1342130966160048162) (lf 1114120) (lf 1342130966160048162) (lf 1342130966160048162)) (node (lf 6241869907) (lf 120959567364166) (lf 6241869907) (lf 6241869907)) (lf 137455329886418)) (node (node (lf 46731190542357) (lf 963877534184423468) (lf 46731190542357) (lf 46731190542357)) (node (lf 1564823) (lf 140746884644876) (lf 1564823) (lf 1564823)) (lf 8265145767599913156766) (lf 139104664527069)) (node (node (lf 8043618172539944263818) (lf 1117018065000661092) (lf 8043618172539944263818) (lf 8043618172539944263818)) (node (lf 1630403) (lf 6051225691885624573972) (lf 1630403) (lf 1630403)) (lf 9003056068993060733092) (lf 3178761)) (node (node (lf 124255955353763) (lf 1117024660258488360) (lf 124255955353763) (lf 124255955353763)) (node (lf 6375989319) (lf 130852219371546) (lf 6375989319) (lf 6375989319)) (lf 1007723) (lf 3162439))) (node (node (node (lf 13355901063) (lf 900827138058944536) (lf 13355901063) (lf 13355901063)) (node (lf 11611177100) (lf 130851011411976) (lf 11611177100) (lf 11611177100)) (node (lf 9224371956933029675162) (lf 127558247841886) (lf 9224371956933029675162) (lf 9224371956933029675162)) (lf 16980549813)) (node (node (lf 7822122132367603810436) (lf 954870335466537012) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 12416622745) (lf 8559955861018387841038) (lf 12416622745) (lf 12416622745)) (lf 15101313244) (lf 1153061709118554334)) (node (node (lf 121506572230797) (lf 9371657643955939688476) (lf 121506572230797) (lf 121506572230797)) (node (lf 98530627489893313900199942) (lf 1212436) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (lf 131407143297191) (lf 3195157)) (node (node (lf 125905692598437) (lf 9371954901322555981888) (lf 125905692598437) (lf 125905692598437)) (node (lf 22549364814) (lf 8781541981979301953572) (lf 22549364814) (lf 22549364814)) (lf 132507057873069) (lf 3408215)))) (node (node (node (node (lf 1204359) (lf 3408231) (lf 1204359) (lf 1204359)) (node (lf 11745419399) (lf 78074452492296) (lf 11745419399) (lf 11745419399)) (node (lf 12544308438262509879316) (lf 1900648) (lf 12544308438262509879316) (lf 12544308438262509879316)) (lf 140203907735759)) (node (node (lf 11610988677) (lf 878294296917508126) (lf 11610988677) (lf 11610988677)) (node (lf 130854635823246) (lf 90169349013516) (lf 130854635823246) (lf 130854635823246)) (lf 139103322218653) (lf 8389615707)) (node (node (lf 1253401) (lf 963880284506996808) (lf 1253401) (lf 1253401)) (node (lf 8523358271) (lf 107761669537806) (lf 8523358271) (lf 8523358271)) (lf 64328477483077) (lf 141304358969585)) (node (node (lf 122606218043535) (lf 1080990364875931676) (lf 122606218043535) (lf 122606218043535)) (node (lf 128106595147973) (lf 90170288537626) (lf 128106595147973) (lf 128106595147973)) (lf 128108608659625) (lf 3309867))) (node (node (node (lf 2483134469) (lf 3391859) (lf 2483134469) (lf 2483134469)) (node (lf 101716168319113) (lf 84671522357256) (lf 101716168319113) (lf 101716168319113)) (node (lf 1540282755446358038) (lf 130855037943876) (lf 1540282755446358038) (lf 1540282755446358038)) (lf 140753663525096)) (node (node (lf 1812111379) (lf 900827139132686376) (lf 1812111379) (lf 1812111379)) (node (lf 134152768102564) (lf 9445615748240659480588) (lf 134152768102564) (lf 134152768102564)) (lf 105785658228184424664121374) (lf 68727732019293)) (node (node (lf 50031738724379) (lf 1008923977362178134) (lf 50031738724379) (lf 50031738724379)) (node (lf 17114325151) (lf 122055320911886) (lf 17114325151) (lf 17114325151)) (lf 130307766132933) (lf 9482770506747171700928)) (node (node (lf 1297071879068287000) (lf 8412616109902717845544) (lf 1297071879068287000) (lf 1297071879068287000)) (node (lf 1695883) (lf 8117450182627737239578) (lf 1695883) (lf 1695883)) (lf 8855486620552901755048) (lf 3359035))) (node (node (node (lf 1006706695) (lf 3391869) (lf 1006706695) (lf 1006706695)) (node (lf 1417261) (lf 130851011411976) (lf 1417261) (lf 1417261)) (node (lf 8255168603) (lf 130855172161606) (lf 8255168603) (lf 8255168603)) (lf 8121131061)) (node (node (lf 83418980732527781374738436) (lf 131954482970668) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 4362543157) (lf 8707863078881247084556) (lf 4362543157) (lf 4362543157)) (lf 9371950412022486253726) (lf 1139548161054703836)) (node (node (lf 1946378261) (lf 1135033563021803622) (lf 1946378261) (lf 1946378261)) (node (lf 55531042054213) (lf 8707556838504631844884) (lf 55531042054213) (lf 55531042054213)) (lf 57731273482311) (lf 3178765)) (node (node (lf 55528894308389) (lf 8265042159511796252716) (lf 55528894308389) (lf 55528894308389)) (node (lf 6375989263) (lf 8781695098869074690074) (lf 6375989263) (lf 6375989263)) (lf 16040943843) (lf 3293515))) (node (node (node (lf 9740205143286557491204) (lf 131954482806808) (lf 9740205143286557491204) (lf 9740205143286557491204)) (node (lf 129753983254668) (lf 8781641045777941495816) (lf 129753983254668) (lf 129753983254668)) (node (lf 68725718605853) (lf 129757942218856) (lf 68725718605853) (lf 68725718605853)) (lf 9298276040562678857908)) (node (node (lf 7822230220957885309060) (lf 1135014320561684532) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 16711688377) (lf 84671925010446) (lf 16711688377) (lf 16711688377)) (lf 6913040483) (lf 1148555359906676926)) (node (node (lf 120956816408724) (lf 8486258964412544385052) (lf 120956816408724) (lf 120956816408724)) (node (lf 8486466157489772093634) (lf 107762072190996) (lf 8486466157489772093634) (lf 8486466157489772093634)) (lf 1071983720075411622) (lf 3490073)) (node (node (lf 125906229502117) (lf 1080989268317077576) (lf 125906229502117) (lf 125906229502117)) (node (lf 6107619411) (lf 129753378816036) (lf 6107619411) (lf 6107619411)) (lf 139104396091565) (lf 3539287))))))
set_option maxRecDepth 524288 in
private def p25213 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0xdb26fac6e50c2937c60358df09be715742df4df180da0b6a6f7c5c70c2937b61b2882d905a17b26f5c38b008237a41fa475d8f8e1d726f4c7e50ec2025a6f3c39107e937961c983f49bc719cc36c4d8580c63612664c2cd0c9233243db4de184820b6a106c27d040b083400d8204832f065c16d4ddf88ce195a3dec2cd0f921ef26eec4fd09b51e1642d87849bb700ac07d436b86aa0daa6eccdd71532058c5584dd782c205bc5da4dd58eb21d8642d87609ba707dc1244dd186b20f2a6e7c35500b60db26e6c3451849363e0498d8e93bb243c48d8709122d201e40388350fa1276e35a86fa939b276c4e6870913b9372e167829a99e333c415646f38de60a5c31548d18662372c0d54315866e0c52466c8b911a20a9c4664dcb85a60d1a6e4c6571b620d6c1e54dc7846a0ac23d4c7c70f51371620086569b870f3c609483f907e19226e0c05102e6032407e4dbf86aa0e946b6482b89161dde40287e48e8720ac42d87e486831d0c1a0862a810b216c3bb4083810a00040414dbd85ae0d1a6a3cceb0a36351a6dcc3551b72128a6ddc427084236c2654c10d195136e621384211b6936de3a1873d05fe0d1a3bcc8490ef11fe605f814a8f1321443fc47838f0621643c4478f8f8e1e3a6dacdb1079536ce18886ba9b6317842ef86569b3b02446ce4daf85e60d1a634c3d307a231a26d6c11f01ed36ae378862a9b531ac41894da786b6195a6d2c2fd068d368e67788289b4304bc16d4d49876235221a0c28106820ab23b4c7c70ed11e3641a878c8f331e6442c87a2900b216c4024d9f80f602ea6cec0b11b3701a405d4d9788ca1bc46cb4d9988ca365e27984da9b2b0d5402a854706d9364e04980c90dc136461a282ac9b1f032423881549b1b00d404c4d8b87f20ac43d387ea9b130ecc6bc4d87847e02326c2c03501011e1e41a87869b0713b46394d8189da2b326bfc04f011935f603783a1070535ee14c862e99e708b46794d79813232dc2f74d7789da31b26bac56f073e0e0a6b9c6bd0bdd1e9e40787a69ae31fb440483f30762122a6a0c0411a8135be122812f011935b602c842906d535ae10981f49ad313b41fc482f901e20ba26ec05b06dd136626e83bb09b1359e1de83c509ad359608a844a9a330ce468c4d6385820afc188805703de03240184d6181d6357e17b82c0835b0b4c16781ac8fc31f841db4d5d8f9a1f926adc04101320fcc696c7690f8e1fb23adc8490eb51a5e17f85b50d2d088614c82210c49219e69688669ab31db46abc85b105535561828ccc9aa703b409a4d51827a0c3a6a7c2d3059e068a434c86910cd35360478d4b812202da6a4c0bf028d1f3642d87cc9a8f20b41b24d4599761d7a6a0cd41012d16ee2dd8d049a870464200844c9a830d8c69fc7690f8e1f5269ec7d910921dba3d7c8510f5d34ee06c82b68f7f21a43df4d398b4a086610c857c9a6f14c432b4d15860634522d8c5b10d21347e1728d1e9a6b0c0c33585b70d2134ce19e86288feb197465886891a5a1fd2660c2cd19821e523f7c8610fdd349e693812a9a630bcc697c67705810096049808f004a005c0c080f68f6b0b3434487b51a5b21a4425479790761e5a695c5ff0db9213e428884e9a5319cc36d4d278ea62152692c6210539348e17982c096b305845ac4d2185de197c0ed8d1f8d120ad40d4c7ad109906960d282d703511e2e0e0876110b61e2a68ec6770db5346e5ec816115b51fee3fd88219076208241ec67105f21a423aac755107a19223d6c8610f59346635b86fa9a2f1d543da82cc903b21a440e4d158cd61a423bfc6ab0cad1d4e3a9877e9a271adc32b4d11903a21a43ca4d0f84d617342f74d0d90d21fd214fc6ab0df10a7614e82d5053d342e0e882229373100421a46e188d6055236ec6e10c961b72326c1110ab710042254555843a14242bd434d8c96194c21941398aaa19342ad413382720b4c099434b869a0b3c1a549b7937226d438489b6904f0c04125474f8e9e209a416c82d0f9f21243e74d0985fe1a5a683c05506d90e0e1ab83829a0b0c0c34b424d849a0b5c37e46198c320f2c20384cd0d6a10e622582d70df510c6218864f0871340e3258653085d093622586530ded092612482d104993406078843499ff0c1434b4cfd860a1a5267dc22119f3140c2bd4cf78cda1a3a67ac11909a60cfc22586530df533ce01f826d01320aac678c76110b61e921cac39519a133be42c879899db0d3c28d803b06c933ae28d85ec99d31d94673c835100d33961a78527008e0d92671c039046202023cfc74f0f3d33862ec83ca8e9b1d343e74cdf8fa61e4e407879299bb11b432b4cdb815232e412b479b90b61e6a66cc06719af0a440544cb999721e6a66ac4710795334e023822b071e33460318080999f174c1448256999b19ac3494ccb887e19243fb8cc990c220fa3a6c74d0ec602623ebc8590fad331e3c8885b0eb133162e685ec99870b343d58cc190d21ed265fc067015132be19f86ab195d32f605483b304ad1dae42c876a997721643c14cb990b61db265bc82f101e1d9a65ac51d0bd932ce24086630d8d32c61fd843e995f132c38d86fa995b086416d4cab87da02c20fdc1ed03f600c2654c2fd026d329e3118ca5844215fa651c2190af53286050818484ff028413f4c9f8222112a0fac4ff0acd07ae0f581f50061) (q (ReplayFast.packedGroup 6 0xa047574f07875a20d2782c3130d720f2a663ccc703c93c0e287883499bf337c0f24ec584ca3b12780c50f1c61398e1ec8e629d5b03cc7398eac9dff140c32b4efd88de11b476b4efb80ce0f6c0534dad80760d8c6d6807e9df3179c2464dad881e36b2706c0c91b8238340514ef78b9a0eda77ac503043a07c40eb4e79874a39e2779c6f10c493bc625e843b07013bbe1f28db49ddb0a440554eeb8b9a099412b4ee98b9a095a773c30904b53a2e0ac8e8b02a9335e1f08cd69dcb0b943424ee19dc2037a771c4a7094a19d435686569dc3002403f4edf817e3a9a19cc6b706721be276ec33702b138fe0228e3e9db7202c3624ed988ea11cc76bc5370a92195a76ace05197232fa74cc05f1d313b4e01b805f1d061d643ab87850ed63a62768c21d0a12075a767c5271d8d3b361d08d349d97012c2148d6f01ee03f433d812f057d3b2608c844e9d8f171c2f64ec58b9a33aa761c3dd0f6d34fe69f809c9d8300ac05e82090566037275fc295052e0b6a75ec19f1d77068416d4eb988121132716c4e51c593ade0ba8eb581920562759c3cb02b21ae41894eb188ca128a757c18701613ab610285b90c093aae0f980309d530c3c3e2c7c50c913a9e0c68461028d3a962e9825680e301c403982da9b2f0f646cb41978332065a751c41f0fe61f723f8c3fb09fe107c29688150fe11e0e1fd843f083e1fbc3fb41c18f060702750c02104113a7e6d88cd49cff0d5c73f4e9d825a0b6a74dc07905b53a5e1ef8e969d33062c6a480a69d2f064c0534e95866e0c4a749c35b1ba93a4636b842b09513a3e2ec8cd581263352746c4a902b23a2e19b8da89d1315346b74e8784620e52742cd3f012d3a0e092807e8be3143c2f8484387ca210a664c287039632f2186c30b061a3322740c27500a6028a73fc5d91bf939f62b983849cf709b404c4e5b8ce2396a73cc53f1ac939de07a867d01ed39d6020826d0a42026469fcd3f06c939ce2ee8e718bb6195a737c0f501ee19f415f4e6d8daa181a735c379050215743144e698d7a1222702c5d303963812733cddf0cae17741e54e658ba61eda72cc09107da18c42ec85411cb1398e2e983b69cc30d541e54e5f8c0a182436a863c9cbb08940404c698bb20f943188c689cb70be43494d8d8a9a373a6c2c26d045636346c240ff86f234f465f40f981fe006407c4e598a6a375272bc5370a920da46ef84a90bf317e41e54e5588e6195a729c81f100214b26eac6031ba31b5c3678ddf1ba2195a6c6cdd51b1939463af8e4f8ed638da726c38d1c81392e00583789c931b4432b4e478daa180a30fc7670ebe1e7c3b5861e9c8b002c0544e43874215346b24e418a420d9271fc41906c538f671b876d0ec2026a71dc05b0a9a0dc237fc3390d6e1bfa69bc53d1a6d38e629688150f7538de1438cbe9c6b1c5c36d4e338d7a123a718c5d90c621812717c45b029538b622a848a9c57111c08e47698ed2025a714c52107360d92713c1dd06c938963eb83789c471524304867506e1388633a86da9c3f0e241c14e1d800a095a70dc6f109a9386605f8167028d385e3b580a68be31af42f846c18d8217ca70ac1cb04ad0dfe2b7837e99ab0fa466a4e1386d6384633c85529c1f103c1b847e18d8217ba3a8c5cd03961d443f04e0d81ee19ec0ff8e0b85ee0afa704c2570f421f8229ac1d30a69381e407881e9c0b0a4c12b4e0383a200c2700c4250cad37fe02c83708a9f14ec2a786569bcf20dc309400f9976116c00781469bcb103c245400f801e1eda3fcc45b0ff1365e2b183789aeb03240aa4d6f80b210a41b84d1f873e34d2680c3e518d315bc314486180be029a42fc3e5070114d629a856b0a19216e1f3807501612166044838090a31adc19c831290930a4465f48478012029a422c5c705221852421c56f0705187e054800b04ad186630f861890830f3c6f3483f879e379241dc65f1a3d1bce1f686f29037012c6b748198cfa34021b1c34f06c50d9e1a7836686c30d3c1b04365869e0d921bcc35106f10dde1a8837690270f3c63447db87ca35d23e4c3e91b2d1f163e487c48f031f243c047c790a21f6a084c7c702111d463e387508f431f1c3d0477b8f8e1dea3b9c7c70ee50ede42d83b68027216c009479190b61e42231c81308c51ff640987fc8fe7204c3f948159076206a407c861107d202e430885e9003218440c47c190c21f02280c80f0a011d2e424874a8fb321243ec47b790b21eda3efc8591015192642386488fbb211432447db908219223ddc8430c91140640a850088c7200423143b78fba0eda3dcc7df076d1ede3ed83b6859b1eec166477d8f720b323a4c7b7059904263be810880271d2400947518ea2004a3a5c74b002537b61a7839b0a3600ec6f64cbf87b632fa6b2c04f06d91a5e39b86968b6310246b24303860616c226ec35509b91b8604986e082af024c0ab41538126054a0acc09302b1056e049815a99db0e6c676438786ae0e1a1bfc35706fd32ae0488caa81630244058415581260552206c3590819028e04780a2870b0d5c1c2438186ae0e02286c35b0a190dc61aa837086df0d541b7436d86aa0db26b6c3551bfd34d61aa8d6c9a0f1ca469a483586aa341a406c835101937fe02d84270a9e0dc26fec3e50795377e2348dde906f203c41b4dfb88d2119c6fcc5330a86195a6fbc355075a) (ReplayFast.packedGroup 6 0xfda81bc3c30c5d40d60cc80c91d653dce2e98f72a04b018c1c99025107d40ce1e883f70fca1d843c2809700063a9a6c3c04d1b0d40ae0eb8030a037184c81582568c2301d43f5901b106e0ed430847778eee123279bc3c30061385e79b83f080cb01940c780a680ff385c03f50319cee10bc07b502f804215541c14e8780723a1a816c61320571e8441c502980de0e0a813c3d500be0fd4812cf2f0101210e03a8842a04708e40e88202a043031c09680faa03f0a1c054501d8a9614e432b4f819f0e3e0280dc3e70fd61f8c41b87df097e12ec0c3843b01620e1c140855d0c2d4066271901787a20fda80ac04f06dd404e19187bc9f93084c2b4c4ff0ad121860c98fc883230644430501187da01d42ba8382872b00ec3f287e30fce1f343eb875b072a0d92807c3d307ed135e1ed84d69bdb17346f6500d84c602622e8c5c70ba238e2805c3971f563eda718c54104ea38c2735c0670ed61f5c73580a8a013116c0b18146a00f09942e683f7200b1d0c2f6500380760e641b14f8b874a3592778c4550fbe1dac2728e970326017477844d78fae1dac0338f8b014e10ec26b50019eb207d27ffc06306f13ff6138809884e70ecc13985ec9b1309c46c44ffb86c6201c2444ff98232112a404c5410c151da6246876910113fde33a84329a8b351404b4f2d88ca13cc7964f979f2e026a7fac39f1b9d3fce0838cb08dcf1a6c3734f5585ca1a1a73ec0791cf93a6e03b8e9a860305dc7aa4131810e0c04098485790ae1a227f8c05506e13d0e7a1807e803700ac00d80fa9bb7015c6ed820a9fdf028413e4fed87f6107a7f5c31302b13fa63f483f29fc33f8461e4dfd86ae37f27f3c125038d3f960b08e989fc701d41f3838086ff0f941bf4fe1873229d27efc11108993f7616b82cf026d3f6e1c083e309f53f6610482789d4300547504fd783520ae274ac1591d2a05527eac05701f63f4e01582089fa3013c1b84fcf87b63e2a7e6c3d507e53f2e32e86869e23132c19f86fc96333c445878b190a362c6a788cf110a42149c5a84f119666147459840ef889a3c4422540e581de0394018405b80b60dc27e4c05f1c2e02027e3cc5d1f8b0e2c61e410f87260e64617410b821e042c0184fc3873200ec03f4fc1808202627dfc3d501513ef60ae84aa9f771f8c1fa47878f0e1fa27dcc7610fca0fd27dbc51b072e0d927dac6331ed53a160208e849f6704540184fb18aea0e1a4e2c69b138a1b1c405886a9f5f12c46584fad87aa02aa4dfc51d137d29861cb8391073a29827d5cd5d07e927fe022836293a327444ff4fa9878a3e9e31986029dcb197c772499f8b16267a3dfc7bf10b91d36020874d06c53e961e783f49f4700e47d0c05f0101284e02b80f4940b0e4c53949d7872e0e4461749d193a2275c2c98a1293a316542c789d093ff270c4ff859114093e7e2e383d30f6d3e761fc85ed0712143c1b744c1830e10ec2604f9b84e217ba26bc18709ad3e660b88f811f2f33a42454f959f0a0e2c7c9c7e50f9a38fa7c8c45507a20eda7c7c06706f13b4e0af8ed2862b1ac418a4f8d80823d127c5c06706ed386622d8e18891f201c2474f8986c6201c2454f879a5a0fda7c2c38b1e613e0e2e6825a9f0300f40b880969eff018c1bb4f7d9aba0d8a74cc041012d1dd6092815f017e037c3ba876b19763a623ddc7970f753dee1098587046d1abe10182070b5220f210dc03104360b6a356c6ad0d5e0f2a7bcc0ad03553dde19486e89eeb160c0fa4f73851209627b8c3a300de210a501c38b07e5280632f868893fb1a9418749c58d361ba2174c66305d234ea14fc719067a188414f44398c96193c2628438862b053418a49c193fa27144e08583137d27f650085910b1627f2500ca030b0e28027b7c3b30fce0fd27b6c3d507ea3ce40544f6b8bb2181a7b4c6ab0df53d9e23283e907953cae02d8f2a9ecb0f4c1fa4f639e7232fa7b0c4e307e13d7e0318d971ebb3ca441f4f5b894a12ac22986bd0f6e20a42f74d67877a359c26a833f0df13d660e6821504ad3b762ec86029d27176474983ca9b5b1d6c6d647b18f2e1ec26bacedd1ae93d5e1e286049eab11ac2524f53878a12927a8c05102f2028a741c0371d053d3e2168e009e9b11c47a5c1731ae93d260b9848b08b62eca7a3cf471a5a3cc27a3c0351e8b05bc04b4f439e5e0fca7a0c46b02b1386e1f48e1a9c2f385c3ab4ee78f361d842e6826b076e026422980051dce056209fc79b0ec2173413583b70136026409f800504b539c630586050d5a39c279fc53f1add3cf629f8e309e7717742ed84270842195a79ac4ed03160f5479a83f29e731dcc3f64f378f6e1f8a79ac7e30ed62182799c18b014d3cc627683f29e5f1d743f64395872a0de2796c6d509453cae2a68df683cb072c0f24f298fb21f9a248c77709213c9e1f584d69e4b355c2f64f2390823c8669680989e3f116c1db4f1d807a02621cac58707293c6e15580ab0f471dac3d1450786ae141c2818031070a0e0c1f185b09b0f04bc6c34f1989e6129a78bc00b1dd53c561f1864c9ddf0d5c7774f138ae60b6a788c3e30705351e1a78d469e1f11c40d54f0d8a8e09e2785c1ff01f13c262ec862a9b1f066c6c74e0d877602bc6ba4de780aa38323eac23f047207ac06382da8f73379c3dc47d386ca1f4c3ea87930eba079400580809d5f))) (q (ReplayFast.packedGroup 6 0x149c13787cf1ede20b2892c0b3155d35de2748d76a2471d0c7624f138746206c789838285370cd414d510d8ba64432071c3e7070204441c1857306ae02442e68265222217bc28786bd224604d416d81a110b60a0477581c90062038c1045123859e0c1417e829b0b86216c31d84c709a61d0288ac04d047e4452890c1a1223f0a5c42d511d867a0cbc3a0511b905e444288cc5b1006144461328cc4a09b171c41b87a7105e09941448ec70bde185430982ab055a0b9c7c7904d1ef51b8622d86e08d830d1488886c0a22f0a2430a46e182c6122a066c10d019a1b82070c2b301c1378622d90391f3e1f8a688c23b1bc1003e81c800f0fc5342e1c58ac082130e2c1cc81091a1629b23dcc26505121ee480382ab05ce3f246888f7a9a1702cc1c58109158115c62b88d0aa22b0aec1014da3851209946d15113831a118425e51118562355c3d2501b82da406a863c0c902e603da80dc4191c59055e0bb846b02ad368e7528da31a791eee23890c68f730a2413285c7069e0f743dc861308ba117c41888391aae1e6c3d48d3d0bda333c17382ab0a46144c0e687bb046d0426084901aa21f149c881c26f0bd9406e1cc8a5699833b8c1e54109a2060e241f380b300ea0e0c2ae88430212330457381cb04c20f4c2e98289203533061378ad5039634f46d18cce821302cc56980b3154a0e241f380b3073201d41c1855d070210ec4218581009a090c046811f15aa09942e683d30512184c4188839106e1e6c3d487eb199e3dcc15582ad05ce0fdc005800d039a0c6411b81b502123302886c2890c25442e1c58c5aa2130cc41a35107868a0ac2882d005202d440e87f80b3073244061cb8a72a1ff0e5c568503588d640d275bc46b1d6d3aae0b0816f16b908061008eaa99d304940414b5982d62d620b4c185218e060204ec04102d243f4674809ca1fb116c0b4848ca1f7066c655801f02b543e61e28606a1ef100421750f587a60f4464650f39e420fd2878c52121df072c66f4ea583963a92876c16f1c5943ae1ec8f7ea16b42d484250e988c21eda761c4550ba63b0a06ec1251d06002406e50e787a62e4a089c113021a284a647c4e909e2323a872c38b07e9438e1cb83f4a1c30e2c7d250df8c561b8c25f50dd85020aba72ac4751ca9405e2749016a1b70d8c86ccd5d07f1435e020900ca1ab0f1430450d39a5a4032868c7e5203140d60488d9302ea40d23d0c7a10fd9433e7c38096a19b0ebc1c150cb803a00bc10150c987d602c2863c0c902b543161de8608a187192c3288556a107046416d507b8a4242c26fac3dd1be941be6ae8f60a063043409a4f85822a40c266fc04719bd32f61308cbc90c3198483d43df87be21827bcc3cf1f093d7e1ce8f5e9bcf379c7f84e4d85ca420a6f6c2651bd928161c88a048eeb00dc3ba4e2b86763de2714c0471c99140601c8e2880ef01dc715435386a61402810c04b20414186172906ea04701348114f8f863e4182192c3db1f1d0bd619282f49f93161c7e44fb187ca3ec2500c2e5140127f619289fc8ff3059c3fc4d6b8b0e35aa416c82d06c943061f581a1067a02c285fc72b1aa942f602a836aa17719dc6b045358bbe14d2181c66d060542e685a83f4a16f024c2358dfca16b35741b250b3865e0a82858c39706ca42be6ae8f64a15b0e5c7b245eb88fa17aa855c455097940c60888445206134ce69986249947140c2cf8ca2a15313ac1fb4d41869e3502853c0550145364e0ba8d92a14b0e846b250a380c63f0a7c9cf931e613b3e1e783931ffd34f61378ece99b3019c1ed8d3d19b142861828692a13f09c484ed0391a5a410a6a4c15f1a911e1e84287871dbd426e1f183ca9e2f1f8c3b587e50f360a1c78b901e9ec30f447b0508587a2421284cc4550919425e22e86c78eaa217436350958796369e1ac8da69d1b05e4064846b1d1a3d2a76fc15f1dbd424e13a86089dc30ec41f9477b89da0e6401d8419024a05b46b8875d0ef63b826c7c1731b1d4246802883ea11f00e411590249b6b19bc347449386aa10842498db49b9f151c6e743d786a211541eb87b6a11b132c37d4df780b237da845c0f304093fa624583d119ce3fa2778c3df1de1422602783a106d5337e66f8364a10f08ac130805f007232f4040508589d20fca664c3d51e6132f63ab876b0eb21e6c664462d850e32f2313c62d077a189a841d06f03523b92701c35700f2380a840c111026941fe35086c6a0fb19f40788d5ea0f717a436250798cb6164483bc2ef0d0941d61788fca84430f241df809104420a72839c84f0d0d41c633282b69a0b16dc682506f8cbe0ad2836c2f320d719dc15f4ccd8e5a0bfc6665069893e13f27aac65f1ea9419e335868ea0cb1a841875063867a1bf2830c70720bf1a6c375505d866a18aa82dc08f016d41661348aa4a0af099c1358bfe85eb1a9437542c383262f420fcc2f50cf607e416150538ce2414a82ac2f90581414e17c8694a0a30be433882be9cd70f6c735504f8cfa03cc691504d90d21e52825c18b031a2cfa71ec2631c793f7e1ab83591fbd41260bb81a49a7b34f46cb504785ae112a822c4d70fc5410e0b7809a9ec73d8c42042e785560b9c156504182ee028a81fc1cb199d39ee01f8e7a8187030c08181469f77407c3b58fbaa07b0a1c3d1d01f0f460aaa81dc6571b620d6c7b3503989da) (q (ReplayFast.packedGroup 6 0x1047fe87610fca405c1cc876707de13b4060904d18e50306278802107de13840308fb7033e037c070838907ce01d41c0844703b201047fe87610fca405c1cc876708ca030482683e700ea321c53b8b931e26068437a84da818313b401080611f6e067c06f80e1071207640208ffd0ec21f9480b83990ec61f3c3af87670f3e20bc1388581069e04241b385230a2609f40608f9e84fb01d4071ca7704860134071808c82130d7c7638c2281c307640208ffd07160e643b385810f72317a06fc0411ffa1d843f2901707160e243b387a7105e09c41f6884318b2037c5f98527221e17cc13985c50d7a0fdc27084f118c218d4378834081bf16041c5839907123aec03480411ffa1d843f29017108631643b187790ece1e7c4178271048601346c3808d170e047c0b5911106be038406f81c9017e3e0c7748bcb06120a0423890fa804301840cf804104e243cc6c486bd0e9a3ff43b087e507f21204270840f07a23d947b78c2300422fec7588bf8804301847db8095021201847db819f04fa01047fe87610fca0fe4278827121e636243a684810ba21d8c3e79141170e31840108c5684fb01047fe87610fca0fe4278827121e636243a684810ba21d7c65d8095021245046308c570f92061c0cd8d491795067e0308263033e0e247db8f9b108632141e983e706ba3f8403483830aba01840208d170131067e03082631f6e018402080990ec21f9404a8f65190a44f4084cf710175008602b804106ca143c04a87c9033e0684688827d004204227dbc061184201047fe87630f9e3edc60f42b3844a0acc1024f9b86ba3f1a113c0c7044d3c861968da881c3143c1af80e1041135160cb885a9a2f44a43b344ab82c2351414641c7868a071a231c35b03a600c20bdc17b09550a3e2c8899c851b058475341278ce61562090c3d31fd903062e38ffd0ece20bc7cd869f0ec61de43d3827102d6030406f81bd024e048415682b1051e0a3468b40c1818202fc23145d19e423e922e7c5cf0ba116962d28638a2931f3467250ef9f723c72873c3d11935437627883f8a077032c2174fff8c42188c2de4fed8b8e184a75dca73108629b2403ce3f100e3822751c43b030e42aa704c45b0832059c2454ded889a137a6b9c2890ba6072c7044ced8a4209848774ccb8ac6165a3f9cfed0fe635aa1a4c32f0691285633c842e9427171c1ec87b6905b105c2088cca841b1cec1a541099d760aec1064061a24a04240308a128fc3138c1f88f910fc9118e23187dc8c4f1f946b445df9dee1f9220ac4551ded0abe36686d3207509661c083870ade0eba119c577070d089e06481a6838b061c0d98ffe80c301846108f6f17c906fe7a88f5904be35ca030ca57184201840df81c51eca35a463941c580761734132882d0a26148c3f287eb0fce1e9c41b875b18460f4c12c41bf80c206fc7b28c22837f01846108a5700761f943e683650a26400c333840f0fda1e3c3f3875b0fd620dc3d3879b1aae3ef435e81c5037e355c7de86bd0f9a400c207834f044e43747ac83d307a2119463d42279726439c12c41c580761f943e683650a26400c33387e70eb61fac41b87a708f2370c12c822718bd06fe0928e830106002c7758281054e06fc42d40619842295c01d83ed038a018441f908507ea0fe46b48c6d076613c462b912118ea01d41328ded0de220b4637850f0ade18d41c38627088e0a5468885df05b5018601d87e50f9a0d9428990030cce33b43cd8d57038a18341a785cd04ca3ef40308c1b08223e443f086bf183a309460f880f0de218d42b7886b103e1b9c8008a1480c31f946ab8fbd0b9a00ec3e683650a26400c333834f1b8601841db847d0d3e0ff475140618fca355c7de826500761f341b285132006199c3f3875b0f36049474184150106002c03082331dd63e0c14186a1101d07160e2908507ea0fe41d982af1b85177e34685bc855f0d5c27884e10076024460e8c2508ca44847b387c91c3609946f685e10bbe067c221882d183e195c688850f0ade18d415741c5869e1f943f387ed1aae1e6c3e6875b0f1e400c20781c522922ddc60e83d121b945263f28d5722921af47de514988ca3d645bb41c5824a3a0c041800b00ba071286ecd570b9a3ef41db86bd08a63d62113c3cf00c6089a7dec5cd04ca17ba0e2c5cd04ca3bac2f78281054e1af465581bf830e07140df84e11f793ffe86e885a855f1a2c2de424f849e0aba7e1c3ff1c0d3c662328f189eb305e42544eb582e63ad2729c4ff1ca6159a12cc5c70f9a400c3cd8d57069e09941448eeb04b244341db85ef05ce0ab47ac800b0d420c641fe8fc3101e048c3a44a13a24a02ea113c03b107e40943f287e30fce0e5411387cd0fae1d6c1b183651ffe3dfc741866703ea3fb43f9c7f3104504be0978a129b0f01341218069011a361c0968ebb9d7e32ac2b88ebaa28f116c7cf514599de3baa8a1c6f109e61d128a0d08507ea0f3c62c513f808e149c137882ca27b0fd41e78c5ca277158c8865139808e390289bc04b025a031c07b5135908235747145133847e08e416d428385060a143a44d179a2e1e5411b427d84fa081a509c2bb14251ee63d383d3209a13a43dc4e258fc600047125131825a031c08e512f87fe381c800512d8b9a09a470a512b8fd644a641b910ca24f065c6c941a983523d527b7cce5008e) (ReplayFast.packedGroup 6 0x46628dcce371e7220fa8dbce971e72405a668c039045633428dac04f074201bc0465101a20244c6115910b846a2ff2880ca5d045a29120afc18d02bd27d638589f48477442c8804073847601ca6f3c1731bcd398e1a88e62908b0f84422503f84c240fa2edc5390bb535d60648d74857319a415c40c18baa0302035c06b226146ce33790f69c570434715455b8232156a75cc1151d713ace0498eb29caf0d5472b461187ba18421cac39b07293b0600c8ec09dc70f14771507d8d660f2a1b7c04f0a8e090c1b7820520fa35fa8d8c6ed0c4946be3f283f8a29f0f3c8a78848a35b1dac8c641c180ce1bc41f480ff8c561894140855d01fd057e76f84e902be04940e04f1380de3c4a509c35114253e767cb87670ec2103c41787e51f3918b600080050c5946ae020838b0ba146a62a390a4a2e745cc8bb51a7874a3652423c7e5108e1f8a6aec3971aba438a8d2c047072e148452d513d8a6244f28b3c05522cd176e0e985750bb53e8e1158fa29c4f00ec3ad87cf1c4e3e827a1c3cf07263d0a8d1cd33053146862b78e7f233f189469989da99ef33dc6da8dfe9ddb0f84776455b898e156a37cc62505390cf6310833d0df1467619d82a093eb1c0c38489f4a33710a47465199a14a0e840378507231d3b2e06481751d95465e27184550916339c3f49018a32b3fc48538601095139a67f88603081e39a28c9ced71069154e0278d6506d619e42828552821309c41438108a13711c404983572135453e3b5914e908f1e143b58846a323066c26d4eff88da11bc1e283e90de218cc7da86050c4a1b4477f4dbb811e42f46dd9184a31f42947089088a1933bf4730450980d2432210ec21d0a1215f28c6c18b1df535ce1308d7290af040c80988568d270bfc33687390d2539363888e4c85730b8c06c82b8a31716a467b4feb8862032409780931a0601346f88feb01e204b416d913303a2082401886791b4d3fae21880c91a0639dc21784031fd531f62738c7c95332ac45488167153131f663e84eb18d9176e2ed850ca313018c1e78399072a438a8c3ced72149350e2328e1b1a861f228c2c3551ecd460e66b8f3907f146068c08adb02d62e528c0c16d02de2a52277c6d51f69071e27781c6a2ff102408a80d0a2fb19bc349517b84c6410a8bcc11f019201440b980f70146103c12f8e2d036e371a7aecf5d1d9d04fe3b08ffd000e04fa8bbc07507ce0e0a8bac83722e715748864cbd845632f28b8cf650fca43cc3cd916f800a333a65ec05f197a3e82676c22d19d945b679c8848883b1074729516b8bb23d9a8b4c263007e43ca8b3c53f073e0db28b2c39d19c5458e0e5826104561e6666782890f320aaa8b0c0a5016d366e6cd8caaa2bf14fc3014f93829e06027c4c4ed008a3e4c20c83b11f1145761c58f6e9f2b0f3c7ca515b8ed61f8c87251598716455e03382871ed945562769006a2a732e48965151872642628a7c7e32071453601b914b846a40928a3c3931d05450628790069ec70a1c7b1502b8d7a123209bc13701e9037e03a83e706ae024406f83830b6215cc815513d8a7a399a65bccb71d8d442e1cc910aa2034404531511980ea0f9c1ab8091223109ce1398a58a233037c8179118801f058c0074d798d7a35e289cc39f1b9d44a633d8656a21f0cfc42d510b873a30ea848c50f212143ee8a387e2a1b30e2c53150918b8e4242206c43b081942be2878f06a133018c83dc83f1e5e3a0a826c38b0726298a816c40f217940160cd80b09e4f117c21f4e4b88e2066c79348338daa182a3ddc19b0f750f662e383d90c2620c4419879b0fb2392c7744fe184d23f827f6c50f03c93f862e6851d200a0fc27dbc7610fca405a7cfc4f107ed3a962e9902d1d49365e1c883d321e60004665cfa51e52365a4cec3911995236e4ce898103be2612467c8cf03be236a7cdc7431d8d3df6023907a9e1f42bc6724d5d9aba44e275dc39722152ed61e983d115c105960b28bb49d6304347374c8f82d605bc5bc46f58dea3de24cbc4ed191d05264c389970e0e26620a2c16f164500360a28149001a0ed412d4e459e1e0562705c41918e1037628780dc908f062c423900894070f3c5014b4f969e3dc459d421b8436087c16d4df381fa382c07b4d8989e230926c3c3c5095135261e98b4e9a5b143c6f94d1787460e0252dd0d906c91ee636586568f07396c349866d04111d36199862a8deb34b47c646eb9ee22c4230fc159019e195a159c1050f05037609280dc832f380c0cb40dd81060acc06e45f390d21baa2b8c68d1d7901ce039857087df1cac72d438f88ee0f2a1c2c385071e0e34536438f94e60e161cd838f18b50d9e037838486a73a6c223838680ff017c03f434188aa122213ec5270a362ff2139c45514b5026630f8098834339540ad419f87162cda084c0990ece1d7c3cf876b1c8a3ba2071cf7d07e9037e03a83808183073c1a9406189ca4262010c02100c201040cf8ffd0ec21f943b3882f1f6e037c06080e3201e0fdc600852704e5038e0208ffd0ece20bc06f87610fca405c1cc83ef01c634f482640e3980203862939110818301847db819f0042037c0208ffd0ec21f9480b83990ece07640608c7b07a64132060c021071201847db819f01be038403a80411ffa1d843f283990ece1e7c41780c1201e038a060c0611f6e067c01080df03b2)))) (q (q (ReplayFast.packedGroup 6 0x355c2148d6f1bf606fa24ac259155e02146058495072602146058259155e42645bb8d6f1e1a3d4224ac3550a7e17643188ce11fe2125c30143cd810a302c03d8c130726018c2c083ad1a6a41ec5bb43118726361212cc0951b3d03761d79010810b367c7808b21012201ec010808518360f3412c877b06ae0f9c03a8bb316ee363c028817301923a040188e6f1da23acc1888387080e3fe40a940859e022c84010809107320d7403d849517ca014c7408275208205740bc8bb316ee04cc0af8125183a02147b28c231cb245ac1d78876810b00ec3f287e7010a1f343ad80dd06c912561ae8f01164200841cc807b0456072c676826119be307c2878495184640fc3d08f64892b02441f685d90c623a4c3018e47092a36246924f0180be0f541cc8fba9b5b1f8c3b5901e84b30e6412c8f35164126361ea83991f551bd63788c1c84b30d7412c43cd86ba01ec8e583cd1766096612c8020879b304c1e686f5155d0f361cc8c1300c61dec7bc8b770fca1f9c064817300a236b212ccd9f08b6302c01d8399079a09644c685c50ba6308c7808be51d0238c40ae8c1f21c613b452d87e50a1e201481586089e0333b411581cb04c2307c7808cde84b3302c1cc83cd131a174c61183ed0b8a01ec23c813b011e097c13a8be519da08ac0e58c1f19be18c428786031fba304c1ab8dfd0d5a09627eec39919a61d6c3f38f3084b30fb403a856f04b218944c4c407099a11da1e6cc0b073201ec04783cd07a20f4c1e78c1d1846304c2ec8e7f00ea09642768163098613346928eff0c660284312837b13113496612834b068a27bc4f88631075d263622d834f0f6e1f8c7984985815a34924b6c98d130a03644b649a7881e0fc24ccc443070d26564cc89a70e1a26524ccc70b0e2a26627dfc4f31fb9389e1cc805f1c4e1dbc7df482b811e01241be407980f215dc1c143f190560fc282ac2891d490f662b1828907b112661f684989cdb18dc736410b821604d26e7c3a51b9d126624e8499094236e2249c427092540b6131916f20193ece1d78fe29e77176427b84fd1b570fa43198daa9e4b1c5c7b449d385fe1ce48be46458cba0fec40746418cde428220fc6410c8a107a437c4b90656274c82f87fd10dd19c633890548237046c7d94f17820a04aa077c40101dd1e761ce8f648eeb3a042a68e3b1e7612848494751893a10ba24dc49b085d099e149803f04ce02623a5c45509c61da20a1ced3205a1dd20a0c26903961d440a1874b0eda1e7405381411f05273603a83e7219926de4db89cd0e0e1c443898a0c89cb13948554771a07e1e7c3b88848900313fc297c81f100214ba6acc82919de40fa65cd1111ab2407a3d2ccb91f7d1e8e3d182ab07663c943d2498b8f3638523a1d1110e8621024abc58912ad194e1ea8f1707e9134e14391531c6d0dfe269833f02321bec3298450802b1f6c00a839f06fe17841b5836d080237e20a1c79b03963bdc00981431f0516564d089810b2a262a82bd05720b1268e4c989a31341475e35d8da693b3272424389d8954f0bbc2ca868894c3098c5534a11809a28421c2ca6107093cde01080b69aa3213434443c987923cda508c2391421346e68d816317a52a9e1308aa693370b541a3497f86463542447c4b50656417a446c88d111e00c24bec99b12fa160c4bf499b8b1616444cd5037877240da8eac7330695473638491cca3a721a417a51d18e1e1c144d351cf84f2028a8e6c68310ce0bd2755c021017139166068163175d2a6627491c693531c244d44887910e0844442423380f20f9411949a38e1e268a508c1d1040d27561e084a482e3058c57f416595323aac0b8816493a712e47f949cf86ce0e041f285548b8715042e149c1976e058c613499f9c0615ea4c8c9a1133e260226cc4d912e630724bac4a909f9164e4ba81a28b1f27044c885850b26163c4ea4991932216242c689d29323273c2ca8a10931f05845cf497789d6306a4bace4502a512162438485126125ce4b98975131e12e44cc4975896a12cc4c8497392ea25cc2588976a3972c8460991b9a372295a8cec4e32305085e10b80ad23391a96352886905123dda816c38920593d662f083ca9bc711941aa808f02f235bc2149195094a3d6427986ad1bc547266998f6881ff019c1ed80fea38f0f5478b83f6a38b1e6c77b828900230044775510b83263bb2825c49b08613f7623286d51e5a129c207815d1a813d2e1a78ec29dcb10647cc41e98c6e07a276dc4550bbd338604883ed19c1124627684911e6132de65b809a8587412c1618b028f73197c7728edb109907a60f48e730da214f430541e98c0a181c29e85310f71078e0f4800503c539be1678fdd1cdd3b26764910b14953b26116822b14f519562168ff0898f131c76446518caa194423b450b8c9619442ac438f805e075c32a86510a160e3a782c10d0996069a227c19303162f721c2c38518750df62d8803106fa046c227431186220c4c06484751d6506762388f4b1d6a067478250f187aa211c6645095846243c2367cefb1e72280a2fac6cf0bea1b5c84a51c38bb20fa47304dad8f9a36b202cc0591dae0db23c5c18d02c21e2c7f251c18776395a8dfc0671d2d3e6e7cd900e9e87018c7a151bd9b6246128ddc297195514067d087590f9a14023dfc6a10d8a1efc1874e97a10a3ce474b5199809e) (q (ReplayFast.packedGroup 6 0x17a44b14fe981ea10d2652cca51fd22544381894e9fd31c24387896a994b259c4b487051299233e033918283bb0d6c1ab861d1949076e46781db03ba23ea7eec9091fba16bc7804fdd8b5616a47a447138e2625ac386894e8e271c4c38389509f770d546054fb9805e00742a08208893719d424d4f11984a246448b87030e1e246c788890e917b424c05d45798c3615e210cc35b06ae244c10c88bc9f5713142244f598d56369a4abc9170b0624422c2c58512ae248a2c2c5851eb116362c5858d12513e1e24088949c370d541ab808b075523be1448e1a91cb23bc47247118e22232a357c35b06aa00bc00e86af0cda155a7acc583125125764b0895b0b16231a464c95d12bd1c4645e8711119125764ae871112253d2648489290e2224aa79ac96512c21c2c48a4f0d918e077c47e4f0192c625843888914872b018c1ca4deb879e37aa77ec67704113bbe15489270b66231a774c49d01da10c2771c26511bd28362768a0c9dc3098c8d5450186ae0d541d3439b87d602442378f5883fb08c41cd850083df07bc0fe80309a4f04141788d270d0d345e0378d169d2b024c2358e7e9cb3396474a4ed5805a3a2a749c0f9207603d2737c8491e723d9272cc0cf20393876236901c9c370a1c59a4dfb8b3e0db2430c4ff0f8d2056355866b0e2e1b62150c2cf05a202b43ae82a1095a1834373464383ba17a4330859120f2214c4268815101614b4321886091df23c438888ee9b934454015812e8afb323c2be8ab09b8f11c41f591909b3f09ac70e8ffc8f630da433c8eef19790ae617682370f620ae26c2c6590e1e1a1a6a3c0a104ed34ae24f872f1a55347e0568298834705f405981a29a03084c2c6823699d311942534ce39f72026a66dce9b070d01c603880b099970b8c83840d781b6035c4394cc5833e2caa44bc8851112077c44b4cc18e4a0d2a65ec5ab074d2ece6a79108941f1534302457d82da2a4210ec21d0afa0d6c0184a0d87aa211c1fb49f78bb218c4312496f884610ac6e448338c6e20ca084c271050e04242e680050002336a421cda71bbe33823edc61719c1141e7c38e7a878f42242108427214a01bc1d0804f078e11a428386568fa73e1c7fe47c188421e8e6ef8cc08f3b2834507871113ed1dee6ef84211b6239823aec2d3059e06aa360c0db056d189e32e84b12399185e23383c7077644f22cfcefd2385151623284f31a86128a24ac5cd220512261e1835b06b20ee42a2859d2362195a1ebc6cb0da2369a1e6c39900761f4a1cfc26120a90d0e1e783931e610c3e2678ff8855f1b946fa8617076a157425d843b06cd029e1ea80a71e723322141c7d10f9e339c3f38ee1091109a61cb8d468283010c05f814084b3138c22a8fe8838b339c3f48f6082bf0a4c1348ed482871d8431341238fca1d848bd408580de0e8c04640158722332a004c143183613b400a8c1f073a02145f28039046200245908fcd1e5e3e82004c015183e02145f2823102be0e740a18c1b09da096455783f90fca1fac3f388050f0a1e9c3ad8ce3010600240928b7702462ecc0e290088247363c8bc8c1c810b048c6108015183e0e740a18c1b09da0964557808518163a0471d815d081e35c43ae823507f2020c3f28125100a3d245bb4123802a307c1ce8143183635a43f3875b046a020c09181290fd61e9c3f2879b0f0a355c157800b001209947de8ee91f06371c35f8285050606cc3e09009061d0abe00a8c1f0286306c1ce8d690fce1d6c3f587a70fca1e6c3c28d57046a09947de808101060ac41558005000604a4091834303663e0c14190090f8241920afc015183e0e740a18c1b09da09645578085181601ec60991cb075a0f3c03183f30fca1f8c3f3875b1d0e3a0c5f28b771b1a0aba00ac15f002a2f920afc143183613b40428c0b04b22abc03d85471b2a3fc47fa83891826472c1e7806307e61f943f187e70eb63a0c5bb84250caa057c157cc2106a23bdc2e683d708b630746c78bb282bf3a0413a8eac802b08ac01c8143183613b412c8aaf010a302c8128c13073e459c41a8c210a1e09bc3608f9b184a308c31a87db002a210c680805d16420a043d14143810a302c12c8aaf00aa023c1aa8143183e0e741578c210eea2f9411883cd04be3d448208b77176604940af8083183a1d648b5879b207e308a1e6c143183e0964557808518160abc610877517ca08c401c839d079a023c1aa8cbd03961e645908c230bb233848b590b708d2119c60e8bb31dae057c6b78b76855f050c60f839d010a302c12c8aaf055e1f943f38d570eb6167c12f8cc50a1e35bc24a459f9ea212565bb823519d10abe1e6849516420f9c0a18c1f073a02146058259155e023c3ce908521ba0fe46118c1d184a13842328e1b1b72110c15744958286307c1ce83cd04b22abc0428c0b07aa017c8db83f5183a1f9c1f1875b1bc63a0c5bb4143879a096455780851816459c610808f073e42f441a8679084214cc6ef8eef1846143c89c8be51a3e2ddc02a807b024a04cc24a8b2100be050c8db8bb3183a05dc820909b1dc6097c2708f9a892b45dc2cd859f045625ba1e6c08518160964557807b1826472c0318393079a307c24a8c230ef630843ba8be5007208ac04087591a4b1e6c81f477b982601ec8e583cd183e12546118259155e021460583930b8e3d9484c87e516ee) (ReplayFast.packedGroup 6 0x183e4b2860f12b519061aa83570c6e0e9a31ec35506b219f421745a983fe16a22ddc0411a7d131632f84c48b530d6c1aa90108b430d6c1ac91288b130c643df456187820d641dc83570892113408c84da898b0b947eb8f5489670d641ab811908a11106178868687b7183c7bb43c59b9a040448c42b582020ad44b5438d896625121bfc3c51acd0dd619985ba85c70b8c69d436f80de273a1a9c70118f90d260208364867b1c14447433985fa40c214ac051218d01ce14a8072861f101c187407987ca01e2080c6bd020107061ed81c0864f0b4c1a942e1874a0dba166c4f31a8508460b68f88841f0f4c7cf41e186ae0d540edc089075104061a58100827b076c46288bb03c222e2080cdcd184a0404278890e820304046e6891505f2242c3208fba820337340808c25122e1c3c27d890e8203373461289170e1e243c08088f305ca199415a891b095a1314265890d114a041c16689030d4204f41708875041e3d241088cb11216127427e4211984a3c046e6891705ca3eec1e0835900521fdc3ff87fd0f5a404c42a90611a7618f4500852112161ec4488420f9b9a245c17282cd1206041c612820f0ffe1ff48098855042228042c085890431083e6e68917020e309478082b512363eec2208375071a244c42b861b041d0b360838dcd122e309478082b512360d6c1ac86b71a260ce419e860d0c3623944648327042a1df416688210ffa3dd465889110cf2242a170cdcd056a246c61289170e1e243c262890d0996229408384ad020223cc1728f0106aa04f4774890b19621fd43fb87ff0b02191480985790ac2232209ec02d07820c240ad8dcd114a309448b870f020223cc17286651f760d5c445813d12fe2ec43e187af20c21b04023838b21b5040615a8dcd123630941ad83591cb6245c32c870f121e0b8444583491b4e344c34c890306fe243408084ad099622944bf8107035e1f0c43a87890b4232c448541019b9a0d641ad82b512360d2468989031cb6245c32c8c250e1e243c1708da70d32237c7808fbb0b522294788833f1e0a0694310861b034e21d447288c902020bc419082150f7a13e443284790d92178c01045a99b9a396c48b8659184a1c3c48782e111160f040d788750b4241c21bfc359056a373448d8e5b122e1964612870f121e0b844458357098a0dfc64f88a5035e21d21a4cdcd1cb6245c32c8c250e1e243c17083c10cfa25d2170cdcd184a0ad448d835506ae1a4c48582e11e923eac48683490c9619ec8468911114a041c1d38dcd122e309478082b5123616042dc871105de1a243fa884b095a20742d486f68693245c7a48fab121a3c046d386990a0216047ee85b90b46244438888c909fe0bbc3228d5085c33734349890b1f760b841a4469386aa0d64079849d21310b866e68917184a3c0415a891b1f760d6c1ac835f122219ec2d68da71a261c444818aa710a61e5c1708d6110e90b866128f010b5a1c441088dcd122e0bbc2c0835500fa215c11b88a503b23c44318850a856b0ad46e68c2505c21c0c1a589168b770f0c1e0832d23ad16861aa835910310d261ab8eba85c30ad46e68919184a1b8c7fc820d19490ad67dd8c25005e007435783490b420be449b8e5b05c223fc3348d090d2625641af82b512550b8661283490b420be449b86630d5e3eec017801d1a121a4c84d8927056b16ec2d3820912c61a6c47e8955118e256c17081df09fe1a5c7ef894307f61d543d582b48d2f23f4207801d005a03ec43f85b781b22da22d0c9630e0a252a1a4c6af0d2e0c0c1a489590d5e0bfc7dd892b06be45f449d434986061abc17f86e3184a0f0c1dc83570e0a1c4c4a3901f1cb6248c2db8cff06923f7c2d088eb0c5e25044a9860f06ea317a2dbc30311f6407c49182f912660074011802d10fa03ec06c8d090b6e0234462807d14591c4e3578697184a1c1435782ff0e26330c3c1917d12611e0e35782ff0dc600bc00e835705f2396c47b887919fe0d246828fdf0f06168481b88e9118224bc49a860f03be0dd45fb487985f20bfc47b8879005e00740118d050f06230404681df00fa2922661c92105f22472389c6af184a1c147dd835f041a2482357c6e31b9a3eec612871305f2245448586418606407c488835f121118f66128f0104221c442dc863c841f30941ad8357041e15fc464821506ea239422084ad20c516a6780860d0c42186c47288c9042a07d2108cf010426084446481dd11c90be61aa801d06b200b4320866f22fa3ff417c8fe8863716d46da4303a0aa0c0a174c93311d622bc4a988fb10fa0c6c10a82df05d2040c6614303860616a435750a1854e231a82ac5fd20a93ff61aa8359093a3ff269cc35b06ae249469c88be9e0b0cfc782508d867e423284dc95506be24da84cc67d086d035e06b88f701aa21e2389c71312362464382890ea05740ac48a507b96e605ac55649dd8cd63d624b4c96913b941c625484f491bf0f04016815911be055282cc67506aa0d6421740db81b62dca82ac35b06aa19b42d48550a077252c38a896092d325a44a8870b129925a638a870d12d140ae4b2870d1295407e1aa83570b6a0e9a7d5c35906ae3eaa808c67b0ab13ff6337842e9ff325844b2870312c53fd638489609dfb00bc00e86731df934661e183b90e9b0cbc3a648df899634622bcc35b06ae15e22f4c8df12aa))) (q (ReplayFast.packedGroup 6 0x386a15cc35b06aa1a5a10cd0690e5e1ccc48a90690e661cbc07f8677093e0aa407e838906aa00bc00e835906ae0f5c1d383a909ee022c0108f370432113416982d705b20afc14c82b9040d08660178389078200741dc84df0432081c244829d05733bbc46642198cee0b1483581731a9d03fe154835506ae0ea410c849f0552078407e838907860d6c1aa801d077200b41ab808b074e416427e84f701f61cbc39581851942432c15c80b309620f5c16c81270b7a04f42bf8bf301fe2c4a15cc219093e00b415481e1003a416407d818709ee13841ab817f03362c843678c1284330aa40f08355003a00b41ab91d501ea086482588911112222c438866905be0b8c06c87b30ea60a7c03d81b31e2e220c2638892843347542508355055200b400e80f52096475407e872f203e309415c8345122e23cc43a865d05ca0b8c3d6884d0d12160410c85fb0c7d128648a81b710fd0ae649e89390e16242a0eec02f003a082409e8b6283b700842c984b109ed04c61e08ed481fb0aa407e808b03b63aaa07ec0fd03b620540988500824f0d6c1aa812682631aac17a85810262128207ec0fd0a02160435582f5055216e438c85b5184a077427888d911f2230c690894c83bb03f438c81db003a1b7424f81dc81fb076c28086ab05ea0aa4017801d01fa16e42d58fd881fb03f40ed8fee81fb142c38b871d0a02160435582f505520d6c1aa801d005a0d5c25286750ce603f41d4807b0112022c2de8ca7054e16a444b88851112221c15c88708b53035c5bb44a58e36076c35582f505520f041aa801d06b200b436f84a503c23fa2285c1db0552163404586ab0db23bf413c44a192c223f4285883a83b70aa41aa835703b6022c1d441db8942076a2c6c2a9053f0d5c1aa83a883b70aa41aa835703b604c414f86ab05ea04f42ff850b9e1a255214fc6ab053e369a141c4191c7e13ac141429f805a1aac17a801d01f614047dc866b0da21b5c61284fd069619ec5fc8b69053e142a280c501055116162ff863e8a17106415344b9a09213da25ac8e311c2235c450886f11a912ce1ba834689630f041ac83b906ae37b2153c8c112160a9c47444419152220c24388b488730b444cd443781ae25b220fc34b1e690e36612834b12d10cf63328964865719ec3a28c2486530ca44a8838d116d0ca619488ad096222aa194c4b5097224fa18ec0f508610c5e22a8d72862b02e431b8020860b158426a42f9827a2f9217ac35b06b21a4a154c2a901e10b261aa835914290aa61ab838b18250a86393834a842f245485088ec83f3430c31b850a837b06f443841a381423cda098c6731eb103c649380f1055207e4098871f13ba0f12098c2a901e2249c0fc8909124224a438a8c250e320a840d1802f003a008c01681bb036a223445380ed021a04c445f82a7042d068e494892b0cb2242417589210e2a0f04017801d004600b448e84a309023f2c42687ef101606ec0da888d114e32cc83f833f021a107c48280d3029a068c09942a192120a844904217930a239a0fcc909124224b43868c2503f224a43a08217054306f443b4217924224b4017801d004600b410b891d086e06ec446421785d61c34017801d004600b47e581bb1096223443481b5114e0c5448286a505ea239c2568e2a83f31c346128729125607e4435880b0d3600bc00e8023005a32cc48e81bb036a06f444688a710ee0c140868d5283f33e3c19e84ad0962229c259891e81e303c4660892681e303c41548921125a249c3988c250e12333449441dd81463cda078c92b020203c4392892681e324ac080870105522484496869b01e222fc2b0891f0962077449281f91252163432c8683109621a41ed82f920be239c453831705420d1a0eec561125604040ee81f98e6e249a0eec92d1242247c258892b0d36040438089290e7a0bbc0ee8d8511ce212c19485f281e324ac49681010552248411289270e6e34e42b089290cb20404380891f0962085c436884f0f1236143418f5508820b242c288f510ee3ebc0fc80f11239085e34d81010e020f6c17c86e711ce229c306821685530aa449342f9865612e482f42a9855222fc69c86af12520be4380873b0e5e1c8c484892b125a0bac34d85b707b616a447342f9855222fc35789291a723094080892b0d320be449185851212196c175870b125a32bc14f8f59114e239c21c831d042a247c08387b48d5f1cd468245b782021c0432c907310d916a618f869b02021c041ac83571f1e1ba4256860d0892085c48f84b9114d0be6397834a85530be449482a90b5224ac3978c250b6e1c2c153892d053e239a2d4c2f91252248c32d835906ae0404380873b0e4641e4484892d10960a9c34d881d10d2239c7c781dd095a249422484ff1f92247c21e875485531a6449581010cb21c0439d8723121224b415382a90d360c7c47388d303ba17f449285a90b1623d483b87b91c9a212c89f88690b8e1ba2350c35506b219e43a846998e5e19cc6128f59125a1c2c2dbc34b12110be611284e1005e0074016873505f20c0c72d8cc30202248c47a82091256077c85f80fb0b6e21da34bc5fb0b56154210cc581122e255c488859104311a4e33b86568d0f1aac3358e348cf740ec48a46659fea252a24dc35506b2126a21bc0ed0cea10da250c6751eb110de1aa8359094210da322cd0d1961) (q (ReplayFast.packedGroup 6 0xf04253904f11fe06b47aa8a01194a16042c5857912bd06b607e8023078202c4253904f11fe0aa40a682bf11960bbc1aa835710a61e5c1d383a90b4616ac03d895f12b2077c7bd40d58782413c253863c8163083401189d312c203f401182a903c20d541ab83a70b0202c415a87010752022c03d838909c2053432c8683109621544348753035a06e40d7889910fe035447e41b981fa008c33e83751b5d06be07e83c306aa00bc00e8359005a0d5c07a8435170e19e4501860304121f945c8914916d106b615a870107860d54827849d0d4210c427b860301a612b40d682c705e20b9482f8970835b06b42628fef027906b6480887320be0b2c09540b18e4e040427e84fb110212742658899035e22d2011c0230542008c1998da503b603f40d683c10946008c19981bd1b5e328407e83c1094607e4058894f110206e444e41f9886e2e320edc0fd035a0f0c3038ee3184106b66608022829b03f44b140ff816224ec44e8483129d02c62428f871121008e1aa83570552008c1d34029a3023a1456d82111529008e01180fd056a0aa439d802901623aac79b8021011605340d681e1056a1cec39c83c3077203fc2f4859d0df106f600e802d1b5e03ea0d6c0a1113105360148c208263382c5c840ff856a1c042f489610b3a03644768965126e21fc4ad869b07b6219c83a40d9919623c415188e081630f0407e815d0952008c27b80b11b5e0b5c19884b0816303f415480291d56022c01083c102ba12a401681e1003a03dc1c4802f01ae02c4104859d01b22bcc3298b9681630574014801d239e3cda014c02301fa0ad415481e107121cec27083c30782007401686030c0e1504287853d0b3a0dd46d780fb0b1a02c4254889901ae00a406cc02301fa0ad439d83c30772189421c857d016642cc5c9860f11e2121c47440b18a82351a014c02d003a03ec07e83c102ba035c2548b6b008e296a011c2a903c203f415a80ff0e7a0d541ab8023062a0eaa011c0fd0782128c07f813101620dd415a873d057e0e241e183b9005a348c1a38da705a60b4435d814d004602cc0148155060a1d72014c3c109460d641dc83571766136c22881ac804700bc00e8029004600b41ab8f370afa036431b889b112e082410e897d17f905361e08355005e00741ac83b906ae06140bf80a1029a080c26d81f908a204f40ed4131878200741ac83b9005a0d5c07d82f322120d1c26d82d7058902c607e80ff02620bcc15a83c109460d6401183b9005a0d5c1a382d706620cb488e84db02b602c4228817f035b0ca4161844118d904c607e82b501fe1cf41aa8357197a19fa093c2d31b790366287857d030a21c444888891d0a036454840ff81fa0ad41aa835701fe1a2c1d340ff81fa0bfc25940fd8d7a0f041aa802f003a00a41dc802d06ae0aa41c480fd01fe06b40938c2512d240ac68385b506060c6c1d5883d0b0a0824044813d01f618fc2fa8be705062d8a093c3d701fe03f40d681bd065604c4154829f0116049c00e802f0cd609e47f7820684f30d6c1aa85af0aa1049e07f80fd035a06f419582a9053e022c0988389024e414410cc27f027a30840108653161906f607f80fd07820ee41828c1d055203fc320802101fa15840de875d065106f615480ff0c82008415f80fd07820d541dc8357074e15842d584d5037a03fc1e080fd0772158426a8131005e00740d28f3702e60284697820705f106b60d682a901163aac1eb834a835b0d2c1eb8131069603fc07e835b06aa3cdc01080a1035a08643398559219634c4179817322120bd41e083b90ac2135436682c31aee22b210cc3c1005e00741dc82070ac2077626a88d103b70ca45fd41bb948229f48788a22835b0764093906d027904c607f80fd03ba06ec19582190552076c755808b0112007479b80a300420d6c1aa835705be0b541968d19026215fc4ae82791dfa369c3668899138206b482c8e930b510b7e07f80fd03ba06ec195834705a6076c0108f2107820d641dc802d06ae164c26d82c588a206f61948c1c8377086439681dd01fe06f44a581bb122906f610c872d03b603fc154889511163aac04481bc8433077407f80fd184a0cf4666902a83bb076c15481dd0b6a1ca431f41dd81fe03f41c681db01fe03f4154835506ae3aac01081dd05ea1ac436683a7035b02241e0802d02b200741dc858120b2158407b84d51a5e06b416188a9115a22cc45b88a30c4e22aa0eec0ff05520d5400e8359005a022407a81dd13aa1b4c21a41dd8552022407f80fd0e6207741e083b90ac213546bb41dd912a21ec0db890e83b70f5c0ed80ff01fa0e320edc2a903b60afc2ff801d005e17ec10383890d7a0f041aa8029077200b41ab85b50e5217d41d58db5107a309404480f7027a07741418be683b703fc07e83d7184a0d2c81540ff805a086407f82a90cee126c0f0801d01ee0b0417a86b1058a1b341eb82cf05a603f40ed421981fe0fbc10c80a1058a0f5c79b42c581fe0aa41f782190936078407e801d005a30941628d2f01ee34ac20f42c5984a03fc15483ef043203f41e183b905a20b3c1798f350b0a17fc2d180211af618ea15ccd5b155d086615480fd01fe086415c802d03c2007424d80f71a62028c1e08f35184a0bd435886cd02b2059444c42b9805a078400e849b01ee19dc01782b9057e081c16242bf8b72) (ReplayFast.packedGroup 6 0x42e407190250fca1f8c3f384ff0a4635ac77b87d70eb6207c41183fd1efe428c40787fd020a3c9a038cebd00e108de01d839300f61f943f187cd0fae0d9476783a91a5908767a8842902f23c2c6b7421989fe14bc8004217907e3d743f287e31aae1e6c3eb82650b9a3ef48888ef720023dfc34f866109fe3f0a106c2771ead07e669a842902f235bc8e0919483c342e407186671ca5077e13285cd1dee3ef4888900108b2115c36184ff1c0d07761e7839321c242e40718f5d0fc61f9c33384ff04261f5c3ad852d1ca643ac8518817020a19120edcf2f1ec106f600e85d907da02443ed8dd483730a4c3d28e048363193c23b41af84c643ca0d6c2751b1a3cf41d641ab97fe2a9465b8c008347384c6b241758012295a0aac407081239fc4cf414d8cf2371208cc1791ea2023c23580fe822f45dc2b680de821b3e041d88f9881ff007406480511d6a05546ba81ab0eba043408b8e771ac603d207ecf39221503de00e817508d603247458d751b26014475984a71c1a13243ae8eb1035503c66f4820e81b3367405b40d7803a276c83e86fa81ab0e4c668407d879e03dc420406d80da088a017c3a11fc500b67d28e250ba1008e69287e4803b3eec00e858d01160aa200ec01d01fa0f0c06a802d0c06308200ec01d03c20aa200ec0d5005a03f42f4835906ae140401183c5029a01f422682d907860f043458da708921bbc35d83b90552169c312829b053e0d5408c8d99085e180c017801d1e6e028406c91370ce2082406b80f112220ba44ac40f181fa0aa41c483c301aa00b43018527126e03fc5b5407d805a03f42808023078a0534345887f0346231c2938915128603c403e821312b6169c15440f186b60d6418f831912ca344c483407d820a0bb428085810efa1e5c11b807b00fa0a7c07841a381aa00b44aa414d86ae0d6c01680fd00460f1439f850101aa16f46538216826300845a14101879e280c07bcf2906f1036644c802d8a0200b42da82a8805b0d541ab82a9074e0aa415f80fd00460f1438083c106b20d5c31b802102020364016872308923cdc27b84a902ee028425c84b50586035407e8023078a1c0445788b51166190c44f402d81fa008c1e2863501b2040431b80fd0782128c1ab881300420aa41c480f707ea2c843f58837004603f41e287410dfe1b8c1ab802d108a317a016c7e30ed60f040168efb030e056c16140f798e22d0c62e8c8518f2019c8ce40d9855203dc01180fd078a053431b863502020afc0d182a90712008407e83c1094606b414e80d5003a00bc10382a90712008c07e82a701b2120409841ad87820ee41ab8c73167a315c8228f64829b03dc256810101fa008c1e282a90c6e008431a8581057e0e2406a802f003a138439184f3035a068c103814d02633cdc01083f901fe05cc3f1876b0fca1f341ab8dc3026233945a1884717a904c61ab8bf31626212460040ff883204c47b78b6881ef12b408080fd00460f141548637004218d42c0838907820074016835709523aac04480f701fe1384391814d035a10645c98af1229e2e1a0d6c0d501fa008c1e287011276242c4998939127a1984175868510ce3e3a0a6c35718e62cf44678c5681ff0f0407e84a905520e241dc835701fe2cf462b84d70fc64382080c2a903c203f401183c50c6e0afc1c480d506aa00bc00e8359005a0404217863d0862082410c8e7682030aa407e8023078a04043a084e1093a13cc00e838901fa008c1e286370042103c31a835710263cdc051825f07e6436c3f287e3000a1e6c3b5862d199e2d1209ed1b71e662ea2080c35501fa008c1e28637057e0e2406a83c1005e00741ac8723094e040421a867d04120862080c1791e6d035628080d50b560aa206ac50106aa0d6406a8679086a04f4069810101fa258c01183c50e020d541ab82a90e8e25840f08fab0752196443f894300f6349a09ec50101fa008c1e2873f020316bc15440d581fa008c1e28501055216bc39f80d50b421bbc1ab86ed10261d1c0f084e10712143c00e802d07e61f943e6834906ca01145bb80f709ee05e455740d5805a0aa40f0801d01f6035415480fd00460f1428085af0e8e138439f85b30712143c610813d0fca1f341b28101008a432c12f84891f362df209ec0fd00460f141ab8f6507e6280c1e886f5183104061b28ce5008a2d8a06ac02d01fa0aa401183c50a0216bc3a381e1003a03ec270873f0b660e24287835906ae3ee469b86ef0dda204c1f987e50f9a0d94022804716c502c67a587e280470d541ab81ad055232f4154835506ae0e9c01182a903c202c407e81010782129c1aa801d005a035418e4101835a053408082a90c6e00840588023057e1c941e0802f003a0ee482781a30412158409e81dc835b03f405882a900460f041aa801d005a03540d684a7086203d40448ca91132252c0d888b0835b0f0c07e8023035e19e430180b101aa053408081ad0e7a0ccc7f785e91fde0074017820b068e0bec09e8bfe835f03f401180b105520e2420783c106aa0d642178435094e05e40ae8d41155d06b60a681010162008c07e83c307820d541ac866f0e420dd42178435094e05d46d98da6829b03f40a6896712c6008c17f873722f9053601182a9029a0afc0d682c90c7a03f446589590b2223fc0ef883a835b03f405880230d020aa40a682bf1196))))) (q (q (q (ReplayFast.packedGroup 6 0x25bc7a9408188c2120c23c860d058602041968a5c81030204180c4e918ed0b0e023838b093e0b0c0bb846b167e42143f287cd06c6103c18084a909f61b545a142c3808e0e2c24f81a5167e13a485a850f168617643188e4709f637341a582c31359127e0de8020893b17647234483811e0c0c098446197fa2ffc0de8b12889b0f3c1a88b1715fa421423085de83bb00ec0ee902487b73aac0de80b882bf029c226848307b6057c5f2448f81662bc21edc48f09060f6c24d826f207e1e7c67787eb10523d9476383891e05126e8478a63092702cc59543db8906123c1ed915117da2da47a88d6f04be4242241c48309a63002241cc01211e120c53b448f8716123c737838b0bc600847878b12891f4574600444d889a123c642877117fd123e226848f1816077c73c8c1e891f113415480a71802011c1c580671d2e123c36a8c7b1e5a3c64207817706c62f5c8d687ca891f063c244c4f1190d085679c918c831f0e2c0338e97008e1b3c5018101031e1f943f187cd0ed61f5c1b18365197e3f3c28b821519621fec2b34485816629d2150c3cf0541120e0598b44890313a463d4451963e39e4592444d82ea11260598b208883023c23283eb05d110fe0598b1287b72c4c11bc0b31491020601c806307260f3c7a18101140604943f287e30fce08dc3e687d70eb642d48018f7f010214a43f943d782e2291a142c4f109d2301a0c8c06307260f3c01d8a0302023d0c3f287e3024a1f343eb900306ca0ddc33387f080cb019441f40a787b60f5c053819109da0a14552441f830e437a1edc0a703222b321ebc0a703222b4a0adc6f104aa137c1848eb902b5064620f83db07ae064416483cf17fa3e2c2879154883f0f6c1eb8191083e10e627691c6883f13b41e783f70fca107c1e7822e886f02cc580443186a20f3c2768edb07ed10be5f88021162d107e0b883ef80422c321edc3d707de0f6a204c261050e262c3b643ef879e0afc81c43db83220f660598b4287af0f5c63884d317f103fe07f90a687af0f140c843cb81662d221e2c0b316790f0e0598b2c877302cc58a4285879e0a120c8c19103bf029405c4191877206440ef8a4905930f3c276828587ee1f94117c3510f36355c13781cb0b9a44447de912d1dee3e0c78f85150a4a1afc14284571d51077e1dc8a7503230d240c883430fc61f5c76787e5045e1e6c6ab83cf06a2077a117c06307260d0c3f3875b1d061f8c1a882c906a22c4c5b48ba51b1e3b0c5fd419186922ffa032c39300ce3a5c01c83cf0fc61f9c3b587d70eb632fc03281911d9e3dfc7d08215045e1ef441287ff087e191c1ff8a130acd0ee61dc8bf88783392c0bf43b9a11e29ba1d4cff10caa38021d3c2891dd50e6e2eb83b686b30574207838906b10ace1f482f506b508de01d806307160f3c3f287e30fce1f343eb875b20060d947bf90a31d0614a415940a7814e08da1c6c31908a6024473c859f060a3f4468d8de4867b2ad473c8ad0846f05d460f8e79181505c60598b0e814f08dc60d8aaf1ef21f943e6860d071605c45fe804706ca0d8c053833d065b02cc5a041718c6205d40598f790fca1f3440287e309da3e542ec860d07160cb4023836506c6143c2078603014e05c2196cb1300ce3a5c73583e917f508de60f8237065a2abc5f280b31ef21f943e6838b008e0d941b1879b207e029c5a2432d86fa1f943cd8be7207e31ca11bc35d07520e347bc84ed07160e6c31b8237065a292211bc7e70eb60e2c1ae80630076397411b439b89fa0d2c6e689ee871b2fe41be87e50fce1e6c3ad8cd3207e29fa1bec38b1eca31ca1bac16d16f50d6e1f48cdd05d10d6635e849086af04947a143559da200c21a4c3431e5e03520b8c6bd011e05c414a8aec82e305c4246845308b60ba41f4806116090cf65fe833d1ef21f9c3ad8cd314b90cf653d8ec920490cce0b18a3a852b0a546e082f720d50cc6402816308b63c7c246869d0eaa217436281f584c2441a053cf790fc61f5c3b5838b00ce3a5c0538cbf064a07d47e7432d9ef21f943cd832ba07e297a18ec3971c8109166b2836b0a8614cc210849909260c7211ec3eb044a091411e82ab1d7a0a0406c41ef85c61f9200ec01d03dd0ca600e839a863f00742fc431d803a1e8a10dc01d0435046e00e811a82170074085431b803a20aa0cec01d03390c6600e8ce0862b00741be4305803a3a3a181c01d22d50bee00e913c8403007410042f9803a399a072c01d01c90bd600e86ac85e700747b342f1803a1f52177c01d1d3d0bb600e8cd485d7007430c41fb803a07ea174c01d079507ae00e81ea8063007401842e39aae0fb40488ef722223ef4229850f0d7a0dc42498db885bf1bc427b40d789a2035a135c26b2355083600e863119c2185c10640af803a40d40578d928597123c1b042c9a1f63d92154c3d505510b1e21385431fe10b161488f6c8517019c1e7903c83eb3fcc14587fb03e90afe72787e2856b1f943f1879b0ed6333c0058cd68383176431981c08553456c42442a7803a33840de846708d23b5c78342a384ca0e441ec42a1a07e1e84872429f8c6e391a14dc40b20390a4e00e8d6d07da02441b6836b0a76126424987c0837b00742ec8ce10c620fb4047916b037a185c2b586031c8e47244fb42839c220eb485e427f8f9215c48a14279879e0e4c1a8883f1eba) (q (ReplayFast.packedGroup 6 0xd447ca8f790fca1f8c0a0876b1c6e2bec0b98b0a80ff01fc59e80b1855230da03fcb4d189238dc3b587e306f9016e03f8065024a016c56a8c1d08aa13b40f0900e80ff01940928acd00b7067402d807f01620fc48d38a5681630d0c3f283cf06a2105460e407f89da0d4403f81dd201e02c43f141dd8bc600840598a6a80ff0d441a187e300fe02c67618c1c80ff0d0c3f285e3079e0d440108415189d016e0ce84ed00fe02c40ee805b067a3264807845503c3398c3f2405ba34e29d42a3805b081e36541c491a71d02057412c8a7083bb02c403f81dd067a32720eed1a714ed02c603f819d06a201ec1a187e3016207747958ec3193107761a187e307260d440ee8ec3185507762a3805b081e3a040ae8259183902c603183430fce1d6c8a3807b01623cac64e40b1872632142a3805b081e3a04204815d04b22e6a03fc19d03c2077403f82a101663de40588a8080ff078403f80a7804230f203fc4ed1d02150412280b31f2a3de43f287e3100a029c03f81731e9628c20eec1d906a20d0c3f183c104263b0c0ee8c4a87830d440108ec31899084e1c983cf0686018c3f3875b228e1f9440284ed03b20d44740854102ba050410980610d7a424c2e287e0842707745e08173170507860f0840d042602cc542421389da0f3c1a88e810a8209140598f951ef228dc3f281730282290a0f0c3430fc61f5c76781d9081a0f04629803b07260f3c812821303c10f0603183430fce1d6c8a3854107822e4a206c02118a90f061a187e509da0f3c1a88e81028205cc5eb419d878206742068461016629ea206cc7307260f3c41f87e30fae3dfc3f588370fca0d442068c1c833b06741e0440d85123bdc25b8dee878307641e08c91191213a40598a7b0726018c0c883f9188a1f9c2a68df70eb6451c5ca43c198e60f042068461a34e29ba206c3cf06a202cc5328a790ba60e2c27482731c2d0f061e08c71081235dc031839307f21f9c3ad91471719102674082750a8e016c6ca8655084a3ab21e0c1d90782064460643c189d20774621437f8042311a092c065155e04941bf83c106fe0fc60598a5c878345446138b7b1b1e0f3c1a88c2d1bc22eda1bfc37f234e05d21bfc5e3004209140ce91510bc600845b985e300420f3c1a88d8f182237845d7419d8bc60084606418f8c6e396a092c125031e06741508c7f067b10346c642a18166299a0cec07b033a3cac610419d80c60fac0488c53188a0d0c3f287e71cc61d6c22d9147178606745c2418f831e13c427684e1186e151c02d8c7118ea09d474081e9084a10041e0418f831e0fac1e78351048a151c0598d9500b629bc53b8a750712103c13a8e811e6205743f287eb09220fc42e98289028220dc35e8453147e1854404819b0dc618dc6ee42458166294a0c7c06307260fac04883cf031e151c02d840f048a31c479887e50fce20143ad86e1228e2f540ce8b90848b0e4c1e782751d02057460d8f3109221f8c35e87d7212620247bf85dd0c6e10ec27e837e831f30842a0806307260fac04883cf06a20fe43f287e70eb6451c6068141177a06745b94141900a3a040ae8f1f08b6171424686bd2125049609280b3095a07640c784ed0281063e0ee8a7a828302cc25681d9140607743f28a8514f63e545198d8f0ba601fa092c0b3024a13b453784ad03b20772092c0b307d612b404881d914061f9440281dd00421504053807f033a28a47ca8a58814f3a040ae83b50b8a424c35e848d0ba629fa03fc3cf06a228ec78f8a5880cb020456880a7010202f403f818f154a049455a8a8b00ce01948db8ace80cb019c1e7835100ca286402783a51b7e3e2c1b58a930a8610840a082ef1539049604883ed156a423c50c804f074a091203fc18f154a0a845688ad3079e2a2c19e8ab5159e057c79f8193072600e403f812515250cf65458305156a057c54e8f3f07263b4c54942a195a20834569418f831e4574552418f95a20e2c0c784f109d22b3c1508a8b15a6070456b42a181220c0c569418f954a18340c78a8b041a00820f7c0910606008205ec081017a07bc56a8aa515a2171c55a826f211e28647c5850f1ab217b20f7c38b03de39bc56a41ef8716178c56a80211e1e2a1a0afc33d143102f60408aa5017a2b4c56a833d22c6286205ec2a115a90206053815f017a102404084d300ce46dc5fd4081810202f4204846109360f3c0f780b3167e2d0427491411f1507be02a83cf06a2423c5388a1f09d207bc1fb4461881202045f68b13046e015423044098102102460541f9811e07e2204cc21183e0d8e0de8e79017102f604080bd06c6134c03383cf17fa2fb405280b91f160f5e2878cb886c702f404782f30b8a0d8c2048e36817b020405e83d7211e126c2518a1f09422d02251c055079e0d446dd8389093f07bc1fa43d797fa127c1eb8a4909430e946dd449f80f62fb402a84610171120e2e281791ea210a46b78d8704be17c2230c3cf06a207bc41f40bd811e0c0c0408363017a31445a88dbb081b02cc1d640bd88c202f2163cb33016629a205ec08f060611941e78351172230f402181cb1b760b1c1c483a5237a29d42108063228e1d643ab80130fae02f42068f7e88c30fa404783031bc630f21f7c7850f360032040d15901010d8e047830317fd0206040915d0bc60fba161c3e908ca023c17985e102f2) (ReplayFast.packedGroup 6 0x4e613c807d22ae041c0db813903c602cc08383cf04f201f48ab81b702723cc43f5874f0f4e1f943c880d305460a84610851d03510a8e6ab8051079e0d4458d82a30b9a444458e87e11e3e143c58b8afd06e2195421282ee83c70dcc6fb850f079e0d4442087e5100a13b40f1825f214e05740b982a118422e7c22d8ef91e3d0a861378c2083c721043f5874f0f4e1f943c88d5701a606a48888bfe835308b40f185990562197c17282b7068a06a209cc13910821f946ab80b3028f2ccc58c911082730dcc1d58249027213b40a38a47046a3d744e189bd0aba18fc39a858e828f0dcc1168349028d06de13c807d22ae041c1ae8449011e0dcc6fb81b702ba05cc1e78f310fca1e141508a451ebe452c0018be9173e167c7538c1c86670fac86442a1879e3cc43f187df0fd61d3c3d387e5100a13b428785e306a208b41a4899d0b2e297c51d855f0b3e116c3708c1d091a198c889843d066106de1b98df700a2028c2fe825f079e3cc43f3875b0fd61e9c1248333054208d40418981036e0ac2199c22d069226044e1833306d2379a1aec3cf1e621f9c3ad849306b32f847438a52869b3a0413a854d1b1a38ec6fb808b2115051e1d58a69027226fa03ec07d028e0cb61e2819d812a0dcc7b1805a80fb041c1e783511e621f943e6832d035a01f40984107812a0dcc02d407d879e051c1b98f310fca1e1404a805b0f9a06b41a680b31d0205743f188050fae13b4069835106b2067422d8f1f02821b84246869d0a1e0d94000800300fa0ddc083900886b33a040ae80b31e621f943e6878509da034c0ce81411d4e143c0018364869b0f3c79887e50f9a38a40d6843e865b146c1b08d570659051e0a38eaa83770f3c04a837300b60d34798839500420d7451181bb00ce3a5c541434da3120084510865314f90d0e3298b48865b17342f58ef6828f051c190c09506e6016c8c48a58857f18cc1a54147812a0dcc02d83cf1e621f943e68e29072a0a840ae8173057e28ec1e78f310fc61f5c3f287cd0f0a2014276835108b61b8478f8141091a1a7428783650002000c08083771d4e051c083c55f020d0afe3e68e2914890a867408a4484f302541b9858100b509168af865504330fa40c882b30db615ac779419187d2064210bc46f05d1084e1f5900483c328748a88aec80ff2dcc8a88a5280b7019402d807f155d07266e689868163019402d80bb00ff02c403f84390392077e0ba91a7065907260e4838b092641320e4c0b100fe07242498351079e3cc43f28ef708ae11642e68f1f0fc61f5c3cd8d5709da44447de82650a4611f486d800500023e0c12b83790642419443087c283bb0f3c79887e30fae1f943e68785100a13b41a8816308b63c7c3708431091a17242e585e506ca000400183772012062441641c981620f3c798807f0bc63aac30681d914a60d441e787e51dee17346ab91111f7a0994361847d0fc61f5c3f287cd0f363b3c8018218820f041c41640b180fe0f3c0588067039207741c483d71069077603f865301610726329838b186d02c603f80b103920e241c98d95079629ea0e4cc6f234e07740e48b3c83bb29bc8a88b8c8393151c29a85cd1fe2109432a83ed011e0f3c1a883a91b620ca41748d7708a6385a058c0b107160e4c59680b314c902c603f83c501610706029808f02e6032475a812f1aea0c246f88f83039200c2058c60d079e0d44058821714c902c62f18021144200ec13c407f879e01fc05881c103ba02d463f41dd838201fc05881ad0716303a0e0c07f0382469c0ef41c19c6201fc0588fc5035b0f3c15f8f30816302940588c910bb209d474081ad188a15346c68e3b141e182405c863301160814079834d1a3906b6033838b1d2e322418281c117b232540c584f10d9d064623785e105d102d62ec8e810a9a363471d8359212501fe03f8b251c622d0a03fc07f09da0f3c05a819118fe0c647408d8d1c76114c0ae8389134d06467188c20816b01fc05a80b307560e141e78f310fca201427680a70bb20c6413a8e8108a6057424686bd21263ed42768319069637344f784f9024b0ca470e40b59c62029a03fc07f169638c45a4407f816601fc05881ad192102c67188c7080ff0dfc05981d9063238c413a8a7b188a064427884e9192a3bfc644405b80ca016c03f80b115162b348a78ad4816302c45928c6f09da078461640b1824a02d405884ed03ba07868b6900e83bb02d40588c3f057e3de2058c0b5016231ca05acb3d164e2c7c276900f0fca0e2c3cd8d57079e0d441d38ef71f7a001423e80e280ff016c03283cf00fe077405a8ae315b62b945468d8d071245b479840b595a639e405a41dd80ca016c03f8acd1516453c03383cf157a36b47bc407f80fe077409281e109da3a046c68e3b02ba0e242078d710ee6084c4248b40842738dc5a941dd80fe31bc092d1a7017101fe03f812503ba078664e914f16a1077674081dd229e2c920eecc5316a60e2c7ca90f1173a05cc5ef4125824a30820ddc4ed144629a4367838b1f2a061c0dd8f4d146904960298275017215041218a11040e074c2bf812503ba453c58f41dd89da0f3c1a88f951ef21f943f181410ed621240cece8115da05cc57f412584ea15041028e8109da0f3c1a88125166a23bc65f876d0ed605043f18bc71e6205cc1c486710b81049674084ed079e))) (q (ReplayFast.packedGroup 6 0x21043f587a70fca1e144028083079e0d4478f8e190ff20c8c27686e10312104c20d86a70baa094412982ab05ce203c11487488087010c740807d02fd00de01b84ed06ad010e0838083015e010c069810102522eac32980b315f904a642087e5079e3d8c11780b316110406080845b079e0d440988bfe820321043f287850ff20d441e78f1f0fd61e9c11680d584c20352069d14d10821f946ab80d30202290451c851d222104068a683cf06a2116c0808131149d040642087e506a20f3c3f5874f0f4e201411684ed0dc2103c209841b1fe2143c2cb855f05920cc2021c107010602bc02181290202051e42087e30ed605060598e3715fd040608090f1087d04a602188410fc61dac09480b31c6e2c02094c04321e2124a021d14d10821f943c8858106e6034c0948a39008608b413090af03c904a68a688410fca1e14402808f079e0d4478f85c5020213b487886e11dbe286c2078a4d06663fc2080c8410fca0d441e785e30fd61d3c3d38805045a13b4370840f0826106c7f8850f0b2e157c19840d584a60aaa069c5810492453451e8a4702ce16041b983ab045a25ec0508261135d020e083808301a602bc03e8f63020221043f2880500fa0f3c1a8845b1e3e171406a81411dee02d60598af88107041c2c080d3015e01f41e7837301062d6c5128f5f16c202d45af8105a15e1d0a041c10710821f9440280d3015e01f41e7835108b63c7c2e28139028213b43708163091a198c42087e70eb61f8c3eb87e50f0a0f3c1a88ef70baa28d48a582351eba3dfc00180830aca0fec0a5810502520c320a0ce811c7615340ae840f1c66424a09cc07d16e504c62ef83f481a702bc04a8373035a016c069807d091d03560598aee81a70f3c79887e70eb601f406a80d316ae0d2451240d3879e3cc43f3875b0fd61e9c3f28785100a13b403e835108b6058c78f86e1091a103c7f8850f01a604c45138b6f229608d42f3800301060ac40d9900882630f3c79887eb0e9e1e9c3f28791069206a41378a3481a701f41e78f310fd61d3c3f2880509da1b842078ff10a1e034c7af899d045a289a069c3cf1e621f9440284ed0dc2103c7f8850f02c61f9c3ad878500fa023c0988a2716e2452c2cf80031d4e034a098c3cf1e621fac3a787a70fca1e4413081a881ab2d9406a8a2a820302cc57440d3946233445b640af81a602bc04a837300b601f41e78131008a402c0ce8139016604045a5413981a60c82098c07d079e2d748c490e3145e1f8c059876b231a2bca069cf9501a6077406140d380fa02bc7ca81ad01a602cc57c810182fe3a02069c09506e6016c03e80af1f2a0f3c79883950fc61f5c3f28785100a13b41a88a250376116c0b18f1f0dc2050424684170822143c34e90b90baa1f7400080030ffa0ddc8048ea71fe502be069809506e6016c2c0807d079e02bc022810101a602541b9805b079e42e48c485210772292a080c0d3012a0dcc02d83cf226a2e9c10a90e281a702541b9805b00fa0f3c7988f950fca0e543e68e2916ae289c87880b315d5030e2f1807d0042194c57440af96d635745ca4013808a0aa403383cf06a238dc3b6876f0ed61f3400987d90fc627fc1b281cb039a0c94871841c80fb01f40578389071634d460540af80fa030c069807b015e02e2069c07d0186364c0c383cf07ea1f8c3b58efb0fca1e6c746842308563adc184919b02023d4412f80d3016604641778f731669034e03e81010186466c53140c38012040403e83cf027205e41fa80c301a602cc0988b2a81a71f946ab807d2222143c6b78a5281870f3c0bc83f50fd61d3c3d387e50f22355c1b9807d0186040409c8f5104be034c047809500ca16040db80b3028e35bc241850f1d8e06a458e82f3089906de1b9809500ca16041e783f50fca355c080807d1ea2097c2e69111196a143c7838a4682f301f40618101027205e40db80b302622cca0dbc485017105e61b98101018601f404a8065058e34d41ec858106e60eb209cc65301863082098cd3501120872080c07d01863d4412f8179079e0d4409c81310b9a43843f287e31aae1e6c77b87d71d8a44447de84530d3e144c29186bd037e129c20784e101c6001400083a7020244bc1bb413980fa030c03382a91d2e38dc329876b0fc6280c2708c1d05863212061c00900fa030c09c80b303f2294a09cc07d02f23a04061813922ae07e4587413980fa030c09c81f9165504e603e81791d020dcc04a8065045a3d4412f828a818701f40bc8e81012a0dcc032918900fa05e47408373012a019403e81791d020f3c87191350fc61dac11b81791d0238dc586407d812a0dcc03e80a78722016a03ec0c3016609e403e83731bee143c053810702720d343a18c708273030c059807d014e041c13c8ec904f20dcc6fb80638a1e2f9c52c81cb00c6459401c8261198d030e0539157167901f603e8c0d014f09e409c807d22ae041c05380c301660dcc1a68df70a1e1d0c61040c390821f941b9834d079e0d4405c8b430f3617341328ef71e3e114c0e08afe814f124c06180b9014e21043f2879b079e0d44529914b000a17341328ef71f063c7c22983091d6a2eba061ce8102e6124c2768e8102ba21043f3875b0fc61f5c3f28785100a0f3c5298baf046a452c7bf8ecf08b61b8404180030aca157c246866307f6030c094830d1c5d) (q (ReplayFast.packedGroup 6 0x2b4a009c00915a9003601b8009079e0dcc0318013016a00fc73d826d0ece1d7c3b0882f0f3e32ec3f2808308f2183461d820d187a1f4c80b8c3909e2310431a87c9059a1bc40c3819b177a09ec0b0800d061627944f08d0f0cc62712041c063006e004c05a831104da298c0348e7b0ec21f943b28ce70ece1e7c1f68091079e30ec61b90a91882427c61e80d318721bc405389f705023cc4276816f1da2020c1c48b7f0096206c01880c71d7d034e01b80b5018739ec3b090d0816b00dc0318bed00270f3c05a80c3020a09b401f80d300260c6423484671dae35941c490f28027024463f80130fa60e242a991850601034e02783a501a504161368311007e0fb40488009079e29cc1068a750fa613840828a7108ca0bcc6dc85c51af104167db8e7a81a70fb4048836b01a60db2061c0b5062200241e78a57018631bc136909c818709b473c80c3213a31c2061c3a51cf201a40278e7b0ece1e9c136803f0fa642742708d7709e208f463a808d0c6a1bc46e3827b1bae260c88d817d0a1e03b480a40b587da02440048bfd016a0834061804f074a3e2c1b580d38a8614cc3bd40c3949201f45ff40b5879e02d473c80bd97f2427c5ff40b5879e29245fc83931e8d018e0318b2b006e018c05a8b131cf61d9c417845116822d0c7c5850f092902d65898311143d02c63688602815f00248478a188107072c01f82551c2a1a9c1da85d50ed2122c33184130f8e218c362407d879e0e4c01a801280c7018c041806300122b42031d1b900fa46e40048ab5001239e456980631f15029e2ec8daa8107020c5fe407d80fa020c5f6407d9cf201f45ff80839ca239ea03ec3cf0211016e0048aa4802709c48794009801202040098009072202541b9805b00fa019202dc389072202541b98a051b2a02f2009c00907220e2c04a837300b6019403e80b3002638c4607401380120e4402d8373012a019403e8fc706e63314009837307160f3c03391b7183a38dc3b6876b1aae1f8c1fb8fbd09e21af42a28c4081030e2c605407da34e307a02dc009072643641c88389012a0dcc5028d9500c900de1b98064801305d40598b211ec6004c004817700b63a0401b405b8ca6308201bc373012a0192009c013006e0cb2009c03700260c846064037812a0dcc053803700fa0f3c02d80b31e6208443f1876b1c6e2bb202dc037010202541b9805b1ec6124a01bc08100fa02541e78373016213b41c883f3006e08441ca8a28806f04e401b8a52810302541b9801300b611241c881ac80870e4463f40138026010c1b9827901720cf461040138026112404a83730102016a009c373012a004c05840818722194a03fc45509c61ddc80c4043808602541b980a680c7019c28783cf1971010e60d8043033a041c031807f01660f3c79887e50f9a38a458f407f80c60f3c79887e50fce1f343ad8e2906b1018e03e83cf00c63cc43f287cd01662c3c71f8aea80c701f41e78f3100c600dc7ca8a4680c7289c1ca8b648087067422480630086041c004807d079e3cc43f287e7100a1e6c3ad8e870172308402a84ed145205b41958305063209cc239847500fe122a031c19d020e010c21f83cf00fa3cc43f5883700c6020489d8a5081033d7c01b8b7080c70f3c03e80091e621f94402805500c6293c50d8a27060a0c640b68a4d08e611d4716807f9dae383a031c07d006e2d8a021c107079e13b47f08107033a10fc05740138b020412004c0130012010c8a8806300fe0204057407f86e602540328a3f234e2f4a031c00900260f3c1fa87e30ed646340318449015d018e1b9809503be0192021c07d16ed004e1e7800907ea1f8c3b5804300f6004c004804322a201f40314043879e00241fa87e30ed6010c03f8081816600243298b0280ff00241e783f50fc61dac021918d0891018e0618b5a808728ec009c07d231a178c03f802103c1002600480430026018c040877517a902060098bd506e602540408a3b0296010c047806719b23a5c5e8830317ad018e0098063028e28ea031c063002630840ba80b315fe010c04182751772019c1549183178613c42a088331791020e04783031c622c1c8df8bdc80c7004c04a83cf06e602040318083178a35745d5408386e602540408043011e0f3c04180b31602357457e4083879e019c66c8e9701060c0c5e38d5d1759020e5e08d5d1751004e021801301061dd4610408380260dcc02180950102160404180d3016a1e1c5a180b315063c1c2208505050502d603e80b51469034e0218b2106e6025404080b3079e0dcc1538a4514be158c1cf4013817e004c59040bf816605d2009c043011e034c033918d0eda1e141628edf017e004c6108c1102030c0c60e40d3a31a1dac3f18067008601f40478c21210a0b1460e830316f9018e51e8d5d1471010e0218bcf012a0dcc02d806300860f14041d18d0ed61f8c4204063812a0dcc02d808300c602be2c083730209018e041804300c602541b9805b0b0201f405c80af01a6453453e40d386e60cf2057c58106e60cf45cb4063812a0dcc02d858100863b2404180631e0d020e02180af00fa02541b98b81177e016c8a68a6510821f8c3b5918d0785010e04181070086034c057914d020221043f1876b028204a20a5c0b3160504a642087e51aae16041b98a41215e4442080cbc5147a194c21b40d3820e) (ReplayFast.packedGroup 6 0xc1410e838910be10ec60e83d5045220343f490391819087605b81c30bb2023c6fe804907ca01bc10e422987aa064c27484bc843b0c1427b8d7707f21f8c3b587df183a05461ea8453011e17640c98fad097e0a043718f090c6618bc6e6834b135a05441aa41af811e01240d78217874237ea0d7c5d9011e37f47b8806f21120e8420181af10bd08561e884e9210a444c1c4843b10bd079e02580f083c7012c0f141e5989607745ee41e39da203c20f0cc1d072e41bc18e41df9ee201bc84483a110be01e420081ac83bb018c85241c98ed6071e1438fac8387001460941c184c22f8a0dfc34b09f607220ddc9d71d7630d20dbc6330bb237f41f281230c061b2c092c12508ee101c11941b3850e3c6a0d8c0a7188106be03c81ad8c9a46d412382d3089506ae80c8c5881031764730859f010106a606984ef0a1e097c2dd419d8bb20fa477f82e8810311b4040837083130bd468e418788d60c620bec6ed0e7905e618c846901a614e42a5884282bf057c6ff416782de39ec3b2878d0ece1e7c3c981cb007e098c70a85d50bae1d543d5881710ba14ac36281e71996071a0afc2f51e9d052e0c8835a828b14fc7f884030a7e457c7fb8ff0806b0fb40c380ad006a12fa016c5d91c4600b4302414182de410c3b387650f4e1e34098c345055a3abc0e1412b8c4213442844123a186048a092c477071e102c01841238ca211dc32785568213032c064847681e3024c064803081d31c6c7b440d1a34618a2040cff70c0501ce301806785ea06c436d406381263b6417440159fe2180c33a801480b700c420580d0808744c44c04033860a1bec0cc91bb003e054a016c6090c66005617a86da801b049418c40098bb23a043198fb50d96181480e847302fd001609180050012373c00640098066002413891ab1815001600a805b008600b4019815d001209c41e78351000a309c2e68d6f0852143c7ad84e1200d00b6019800904e246ac6078005806609c41e78351072221043a18f23005a04c43f287eb0fc613fc28c8587000a00046ab879b0f4e1f5c1588f831f7a0ddc1a286a907fe1b1a00ac05b0066002413891ab00860f3c00a8389072231bc69a8c3a80b70f3c019909f0011010e00680431b9e016a016c033079e00b202dc03300120f3c084805b006605ac021806300660024138800d009a0f3c1a88b8f15e20e446cb849f1725018e647803280b7010c00483cf006600541c482710136016c3b340438086018c019816b16fd018e004826b0065010e0198e3d00120f3c01980430716019c006806306a22cac1c4807b03b20504026824300d20234138809b0ec21f947cf83f709d230fc61c8c4100e61f2431a833904fd019e021838b001200cc1e78271213a30da021c0430011018e0048067008700cc1e7801584e2338a004c00d002a373c0044015802a010c0954015801a00540318e890013002404080f080c703a400480f1071605140318c36828b01ec019800d03b20f3c1a881418ba6098c144809b0ece1d7c3b087a7106e1e7c3db87e505560b9c156910d0c2a3dcc8078d010e1a12bc8e9879480cf0e2c03340e9806600346c6838901d2002200ac00d002a36341c4812b801203c601980e9879e025a00ac033002a05ac0958b7e812f098c8b84015828200cc004803d06e603c40068015012e1d843f287630ef21d7c3b580e90c1a21247b28389198a1504121804d012201a4046811f1d8200c423181d10afe16fc31b8c40802b00240748015187505060748b7e802b00cc1c880151eca00046f4412984c64272074cdeb0065019e1c88c3a80c705bc0194009828230840048067001a36341c483cf1b5a3e92004c3cf001a00cc0318e890a9a38ec6c683890012098c8778b92801300cc00483cf0bb204a4235849716b2052a031c00d1b1a0e2401983cf00c6098c671816f1851018e0068033079e176471d840f1b1a0e242a680e9028a052c35e8063164503a62ec8d8d071238ec2a6804d0632100c0af80e90bb20e240a5816f183503a671d842d00d20fb404885d90a9a013417a86db1e9e18cc37981d308c6283c17880e90411052e0a5860882bf323c2198e230297097c6714147932a261a0a0c12b181504e63f2876121ad04ae770803282530c6405b4123801202ea083c5d90c661892081c6490eaa1e0442e86c5068a071c0e181030255041622f839a81a718cc24e40bd89c60d0200cc0191fa502d62ee8216815f174c88b4083849e0ac2032c3ed04c20aac140841f19550036006803380122aba006c033001a048c420403380ca00345fc88410fc61dac71b800d10821f943cd876100ca0f3c1a88b13012240b4131900d18023c748d5809b00660fb45b48bed02ba34d46b782e31cae2ffa032c00d079e0e448b4406382de124201ac6e31e1100361b980651dc20032009cf9121a100360098035001a39ec3b3879f207d0036031800d187d01f6365873e80c7004c01a8e7b0ece1e7c81f8013006a0034640831114ee39e464283111cf61d9c53b83a500b73594287911a806b00d45f640378ec21e6c816403597fa004c0068037079e2ffc73c8a49072600d40d7403797fa00242f1827100fa00dc5248dbf074a35945b4850f02d606aa01bc5e3079e02f2009c009156a016c0068009002600dc004826f015e2b447c5850f1ab23b1a01bd08f02be)))) (q (q (ReplayFast.packedGroup 6 0x2cb45988b2f073a0714030413b80720e641b287d119ce1af41658061081e106414a8b9903fa2bd2081c53d0a62030e72a8e7e8183057c30140b180c602c472a40a7875e270a03dc43b0975019601a80ba808f076c7d14035827a02cc01a813d012201947b88bfd008e0e5c03d818706062a7c0538ba902c23f940d48761050a46ba053c04107a213a44c790ce80f700d40328f7117fa04f40238397154a00fc5fc40478122011c0c38e7f06060f1c5508ba117e20f440b0901709d20302023c091008e040c5f74047812201ec053804717d9029e053816f09da040c5d0903317e1030686787e500061e1414640a795422a5c844804702c6103c8cb8aa880f70fb42ec81dd17d90196002803517e500fe0a18f8c806b04f4059813d00ca00d4061813b007e3dc403480911cf61d7c3b187610fbe1f3c3f2831d02820c0c68d8bd318de00fc73d87630f9e0c743b28ce70f1a1d9c3cf826d0bc601a41f6809100f6176427690fd08b603547cb8ee51906105c2088b8f0c66029c378804b018218920a0cbd3042a31da09dc0c3027a00d47b88091020630ec73d87610fca1d9c3d3826d19e608b41409017220e06c461c4103808e077a061c0c3006a3dc40d78ad0818700d409e80910186011c55a40c3827a019401a80c30206024473f83c71569040e0ef8ab681873dc406181df1575030e0ef8a9b157208b4130800e808f013c10b4035827a001401a80c303de315c01a8047017a001409e8065018639ec3b187cf063a1d94673878d0ece1e7c136806907da13b406280d51796027470486e1082e10441f6826d00d2024403d85e3170e318402580a70de227dc060ced1039600c406380c081ab13b40a040c5800a316a060c16f05023afc12a825705ba1a9c2ea8102806b04f40488005006a0c0c62b8005158239ec3b28ce709da030410e809106060e3461a40c19cf61d9c3d3826d000a33cc11691070502029c6304035800a04f40328ac11cf61d94673875f0fbe32ec01f85e3018216043188e79041a2eec6198c3102c2116c1e884e909563b7c876874b006a0314331828102cd030673d87610fca1d7c65d83ed0122176406080d5186a2f346338c651cc23b7c842846908ce2e241c4805881ab39ec3b087e50ece1e4c3d3826d007e08b4883901718d6318c7f680d2818339ec3b087e50355003e0c683d102c6003c81c87e50fd60fbc3d380d480cb04f4002818700ca011c060819b1b360a0409d8f7102b606545308fc10ec61f3c18e8c6e832b011c2768f450ece1d8c3cf87cf063a09b40e5825704aa0ed41848ee50f762e3a0adc18721fe056c6768ada82b713b48d28ad082770a041308ac11cf61d9c3d3879f1b220a040cd83ed08e231840e5815a8183019409e818701863dc409d8c6f1ee2011c0e48e7b0ece1d7c3b2876119ce1f9463b87df02de13b41a7806907da18341e884550e9643b484287b721521a7420b841106be0e24814885f0aba10ec27284bb032a1ba443580c1101d07267b88ad08277011c2908397063a1f3c3f38e75216a35a456c40c3818602f201ac0351b35030e0028e7b0ec21f9480b8c58817b001456040658bb20bb409e8187027601a41f685d9017a3dc40ee8065157607940618c4480cb061c09d85e3045a019401f8e7b04da1d9c3b287610f4e1e7c67387e50562441c80b8c4309da05bc84e83b107661da424581cb0cc6162412d4065830e08b42ec8ab7157213b41e8845520321fac3f187a70fbe019431981f5157d02f60c383ed000a176405e81c9043b39e461741c9958e31946338c3504da13b40b78455009e018c7078f96817b061c05e8e7b0ec21f9480b81ab18c502f6116818707da02442ec8ab3158a2b0c0278e6100c640641b882610fca1fac20788050f4e02f488386bd1f522b2a0d7c39719d904f60e18f71016e023c0d7813d03920c0c5928b0d03c70e5c0238521216a30720e4c13d03863dc45a081af027a05448d28b1282a313b459e413d835e070c2ec80b7011e37f42298f7102a23a5418181a5027a2ff422781c9011e0c0c7b88c768393011c181806f03920e2442f843b045220343f49016839313a485a850f01a637341a581c8827b070c0a88e95016e023c18181a507aa06bc1cb8d5d21c61f8c3b5813d000242e428780d31b9a0d2c14281c90316064c5d441c989f626b20a8c1c3043a05447b88c27141a2f4a0a8c1c31ee208742ec80b7011e37f4229806f060a0724644819309d205447e6838910be10ec11a4151816e0c140e18f71043a072464484e90bb2023c6fe804907ca01bc3f1876b0fbe05420e4c1c3043a3dc41828c77038606bc10e8f7107ca01bc0e48cc9071240a477888032036078c5bd41c983921f8a10ec3d5035e08746ae8bf907aa35741cb90f1174908761ea81af0386176405b808f1bfa01241f2806f060a357487187e30ed61f7c10e8c0309d2054210ec1af07aa0c1487187e3183a072627687df0ed602dc18281c30bb2023c6fe804907ca01bc0a8c4f702a106be0e180b7039206bc59541c9838602dc10e85d9011e37f41e383031d2a114c03781c90712217c21d8baf183a062c11ac22910221dcc0e341c98bb2023c6fe83c706063a545d7818b046a07243f1423587f208be2748c38843b070c05b81af043a2ef45068c36843b070c05b81af0bb2023c6fe845300de) (q (ReplayFast.packedGroup 6 0xd14041401580ca003c01a801514ba023c73f846708d200b41c483972326294a016c08f0606176485b8ced183a28ec52981f90f0e28a200ac0d100ca023c73f800f08ce11a400a838907320e748c98c0e802b01940478e7f001e119c2348303002a015476b837101a61264051825f045600b200ac01500ca023c007830304560984016cc1d09d2014200ac00f006a092431980150462029a00acc0f09de097c069850f00c1003e007800517c6019400a8305005a00cc023402d81a2003c01a8a45002a0204032808f1cfe11b40c883e5001e018c04f808f00aa3b5c016409f801e005403280810bb2023c0c88e7f006a018c0a0810280c7018c5f3408180ca023c73f846d03220f942ec86330de2027c31280551dae15d41d4808080c7097c5fe913109da37340314033811e39fc03a8033027502a61f285d90c6215bc8cf400f801e0342021cc330732421c59d400f800a010c01a8a5500ca02a402a800f0632010c04780350bb2167c6fd83ad0c6209140a240a980ca003c00280430382023c2ec8c1518120e6411581cb19da337c60b850f0c62180c10c86d1184a13ac028cdcd1b15003e0218035000a2954021800500a2003a031c39d1b15003e0e08c15183a2ec4115800e80a3014402180650632114c1f68035000a176460a8c1d09da018c7f88835081e0e247b082590fca05b44028b751cd218c46fb4051800a010c01a8a5501b60014021806503820c641f680350bb20374318822b08a6023c60a8c09183a2ec41cc83cd09c63d8428788070fca180c5ba88050d7a0144246815d015103761248385075608ac4d780a112f639140f189c081b70014021803514da010c032831908e611d400284530bb200e406d86311a6e180c35e8c15181213b41cc82111ff62dd4207829481b700e40218005182a30240f08c16808700d40218a56813f18cc06e407984c206ca023c08f1cfe0f942ec8c690c62011a00ac01501a101ce319806680bf214482e8312802b019403a808f1cfe0f9401a80150276092403c805500e61ad417a910109ee35dc02f85d90c661bcc6db407980ca023c73f807502760f9401a8123075e01e47f19177071e101c187831508ee216c325809f0c3a39c200ac065006a13dc6bb80330492042400a86332202017a019c08f1cfe11cc23a83e50bb231a4318856f1a6e0a5c7ab860313ee0c4c05080db006504266bb84f7049208ec1d791011379036e0478e7f014218cc2ec86010da204f2021c04301a300d405c40a985ea019c23b81090da2100c6f940478ade04ec10f80d0808700d4032808f1cfe011c03a813b04920f942ec804300aa036c890859f08da3fc40548081086604cc319867d0cde0d2c1838107070e0c9c266917f043618ba083d12107ca15dc30e80708153010c032808f07ca015406d859f005a011c19480351cfe01d409d82490bb20ea42ba8fb1099a130c31281070bfe0d2c67b80a1015227041188125936e309206dc065011e39fc0238075006a04ec12484f71aee049431980da824b35dc11589ca80e70f940924043808600d4032808f1cfe011c03a813b00e605064e6861d10b6133c7d940a9a2620d2c6e6897880e7010c3198065006a023c73f804700ea04ec12480a8808700d4032808f1cfe011c03a813b0bb2010c0478e7f00ea04ec0918073013e3d5a09dc3e50ade27dc1c386b51311010e19480dd0206097c0218e4513820e6484a41038c0a34a487c40438492010a06ec065011e39fc1f280350bb21bc4083857502961b44301866d0e7a130c7d9407380ea023c73f83e50bb2048c0db807281b744c402fc34b00bd02c602881730145011e01a80470c6209243198065011e39fc23880a989f20d2c898899700bf37344da404780ca00542ec808f1cfe11cc23a803500be011c2878d37049202a405886730cf2181c12f80612262303c1ce80db210e2cb206dc3af138e121c4dd40b1815201940478e7f008e3954281808f1cfe11c41f285d908e6034416c844b046502a601a8065011e39fc23a85d908e6011c69b82490a1e005402f80a90ce619e4303825f00c244c44ec8c0c8153019401a808f1cfe11d423980471a6e005406e8e54808f019400a805f07ca17640478e7f08e200d43018f5704be02a40a08e550da219d433b82952342092402391311392036c4d9404780720e6403085210456011c8138b48808f0e640238e3f131a2c92023caf7008e2e62054c5d900ca180c0ae808f1cfe11c41f28035027a1b4433a8295028613e412480a9046236244e540a986ea309a00ac3e50bb2023c73f847300aa018c1b880150c0619d40588433028205cc09e405f87ca1764032808f1cfe11cc23a847108a600d4054860521f2143c69b86730d7a395428186290502037402f813b00c2389c59140a980ca023c01a80a90206374c021c0a1008502a6054806507ca17640478e7f08e200d430181411caa1b4433b91a10492028446d414187ca15d428681d501a102a6032808f1cfe11c41f280350bb202840548601027a1b4433b8141028731a42b7829713b627da0a0c24911b504f61f284750db6395437985750a1a36a4314802b015a054a054c065011e02842ec80350c06040c6e9804280c344c41e6405f8bb2018c2398e551a6e140c3148281027a0f5402f80a90eda1dbc402875b22ca312c0308c44827b) (ReplayFast.packedGroup 6 0x2ec00780150a96016c31985fd1b921a44021c00f0bb6152c0168633016e3764048800d003613e4021405b802a02ec007854d00b6408c6e4800f00c2176416d8065016d016e1f2800f009a152c2a681f11d26022405b90291fc60244006831480ab1d1c16f873e808f024403a805b063100b604980c2803701bc1f2861b05d60e1a00cc5ff0312081200bc5b110bd005600d800f002e005405d8087003217fc10282f71a5d006600b80550036005405d808919fe13f41f290290c3606142be834b005a309200ac0170176021c00d800f002a0614026801902ca01546aa8046802b015400d80170176022427e808719fe274400a8c8280ab005c00d800f0bb60f9402a86d10d96357c05d804d00de021c04482092052217c32b802702a901562ec8fa6803b18cc00785db00bd005e00d81850bb2015400e85ff001e005c05d804d003608fc697820b004e37f404583e5205218cc0358067020e02da035c01d07ca003c00b80bb047e022c814861d0472351405b401d802e015400d806b1a2a02ec05b806f0116217c1f29029001e08fc11c85d900ca32b4841834b0afa111c08a801d1ed2010a035c01700aa003c2ed83e50bb21b4436580bb00de022c814885f016e08fc0328657088a32b202fc3e500ed005e02a83e5001e017c31985ff040a347417a8017004e081a02fc05500d6419c00d800f00aa02ec026801900bd01ae00d800f0176013402a801902ca01ac338804680d7003c05d83e50bb2015436885db0d96195c026801900360594104802703a237f4203805f0d0e1cac34a862b059e0a6405684d880bf0594023c047183d00662ed83e5012601dc0c4809307ca176400c8e8b1c060bd402f815300d6035c68f862a80ef176436886cb1caa017c30f40558036061402a407193de0a944f54057a2fe00c202acedd0c660d2c00d80570ce23b7431980bb07ca309403880550afa0364310802c80ab01542be802c80e318cc27e4057801e02ec76e863300360f941a5857d016e015c11f808b2052186c08384f9184a25dc0a44057803615f4319834b001e01340378e43040a023412f8389063213f46128977029204ac02b406587ca01ac88f4057983a0f441f987e50ec2026c15c8aac8073176427b8f3b0de202b401c402d805a052202ac06f07ca186c67a8386806b307c1cb8c0a805b47444d489a4805730944bb8032803b01dc27a401b817601bc015801b030202dc0cc91ba803700ac007801d0c66006c2ed802d057a0cdc0328dd900da448405b402b801e006c15e85db0bb200ac0c080931caa37f2019c79d13ea282c38389f2805702ec00e801b001e0aec721802b07ca02dc06c80911d7e031c01a402b801e390c02a8dd90c660aec05b802b047200ca015c0ad057601bc02b802b018e089c16d81070445015e04880ad0576015c1f28e0300e201b64cb81be80ab0aec02b80930192380c16d8feb226d006e00d802d003601b402a818080db006c05d801d00da003c31980551bb20cfc721834b016e022c04391211fc603e427c91b3008501b6037800f00ae0f94104802b004e39fc07a830f10b101560cc80b6803717640078057017601bc721808302ba060404980c903ce380c00d80ed00fa0bb403681eb226601546818675062643540b4406d881e015c0378205011a097c1c4806c80fb003c05d85d9010606040498f931bf900ce045803280cb032472a8158804b01f4724873e803b02ec1f285d9003a01bc0358080803b003c00e85d90bb6019415e82bb01ce03cc07586031b52015c0c08025016e065c0d04065801e015c05d806f003a060404980c903ce380c00d80a30302032472183e50bb2176c681805f00c9028e00e81810126053c73f406d983a0f448cb8ce3156101960d086750c05018e3a386ed1c9100761f285d9003a01ac016d11f016d007605b800f00ca02ec15d801d0056031c16d8ebf226615dc036401d8122003c03282bb07ca018c74d80570bb600747018035005a02b475e8dd91e76027e6bb899280c70f942ec85db1c760304301842500c608843154065813e17641f28064813f003c05d80839c86020c899806180de015c030408380ae082401581d101ea04bc74e406580d60b3c16a82d7001e01940378081a37602da035c33f067618aa032c05704960824015813680c719d43bf4061818e3e1409681130239015687b811c80a32824503870b13e1011e4c0828f1341010e60e8c2509ce051a01dc5d9004e052a01cc3e50c4a0dec26f403580ae380c16d8e9b1f0a0e0403583ae8037006c8108da08067420c74d885e805b032404982bd057639546ba8e8b1d36080430540158afa06144d1400f8066001400a8065001e00b401a803907b62faa019c035002a00145368005002a003c032802d006a00e408780328073003c0328363005900ce01c808f060606f4021822b07b60f7c594402d800a00545f180d1006a0014032800f002a00b41e880331aba0a9c6044033800a005460b402d80ca003c0478100802b0194047800f06060f9473f8467002a02a417d80d2802b034400a8035148a00545fe8065011e39fc2ec800f00ea00d4124846708d20c0c8988c1d005a2f8402a8ed706e2034c27d8427092e36d41a58ddf0c063ec41758124805b0f440478e7f073a114c1a7803b21c642e43f287eb0a1e1e9c06983b7184a))) (q (q (ReplayFast.packedGroup 6 0x1bfc6d4873e80ff405c3f28d571d8a2d0203ec07b183a0f4401084e9202e1f946ab807d00fe3dc45898d3d168901fe0028b11033e3dba03ec27d200d01ee54c8c1c80ef43fc329407584860212039ccb91052002c8a2403d807a3082038c0fd201d01b614380aa80ab000466b403d8006015461b803d183901ae8e38b2880cf02cc7b88b3480ab307402a834f07a213a480b87e51aae401c77b81051f7a144c291909680b70e5c6374055983a11541a783d10bbe406201fc3a31a2e40a4768831a807b40643f284e307a2115401f40039842307402a8175000602cc00284e9007901560ba8c1d07a213a48a090a4807b471c59b4003800600f405e403f9dee13dc4a4403d816e02ec04880670176000c60e803d016e46a41d0804f00aa2b3201ec0b709c611e41d083d120321fac3f187a70fbe01941408265074245dc0178091009e0aac11291b509ee19344f184dd03e20c52001c0bb183a0f441388005007e016c2749017213a141c3e987e517ea000c01e8785051a2d9c7658ba280b702dc138803f00b602ec033c043233100fe05d8c1d007e02dc80b87e504e20f4427487d3000e42740028c1500ce405c3f2876107a213a43e9879b007a001413885cd220a40b42878d6f1715019e02782e2807f02dc05d8c1d005e46a41d08271009e0f4427487d307ee001c3f287610136057401f85b105263b9c6eb40659fc63a8c42d406382e6395407f406180de1014200836f0061016e13d88dc80ab0a4c01f405380de19348bf81fb236900fe05b83a1009e024401783e7007e45da028c64d2029011e148812080870e9402791a9022d00fe817831480770024640403989f600ca00cc7eb0fc620dc3ef801880670d2c6e689f080530f9c03a86e507a2139c3f180290c221f7c140855d10b613041c3402d806e20c2015d03f154500a61f3807509ce0f7437287eb0fc6184441b87df0aba37d41c383b500f5009e5868317164500760048b448037014400d87150e1a285a00dc05113f61c244fc401987ba0aba00bc5e320ad00560048e5e801f17346cf4009800a304c0078009002a0f942b789f70d5618c42ec8d330a82176c00b83270de234442de8e5b0cd63a844cc8656802f18c41f285d90ade34cc4fb854118d2176c7b480e91e4a1c747ff8063048234442228cda802b002431885d9001e15043014009801200546a68302802b0054004800f069605e42778275016d00566a683e5002a003c72180091d2a176c2ec8dd11bfa11a42338ddf203a034c84986090c06006c27d801904be01bc00b84fb184a362401a8033003a36d467f8fd4802f07ac0458016803b30746c483f907a21f9415c8761155a41ec04d40158012003c2ed83e50bb200546a68dd0802b003c00485d9002a22f200cc2bd0cfa05ea00ac00f0bb6152c6ef8e7f0632416a006c00d165e062c5e0400d832606345804009801e176c1f285d9002a023c74082751cfe00340048305033a11b40c8817f0206407432b9093057a19d400c80871bb5002600a800f001a390c740808f1cfe09d42ed83e50bb20074004817f069613e401684750a96040c8498019011640a44cb861d006a00e200ec00f011e39fc13a83e5016200a400e8f6b1f6a006c8c5834b09f200aa00ec3e500de39fc17a801d203a07cc01384070112217a014c275011e176484980730c0900360078029002a023c73f80b9001a00ec31985fb069600fc27c918b184a3624019403f8c42443c4ed403b801e15340478e7f04ea0f942ec860705ea40742038fb2805300540478e7f001e014c13a8e8107ca176484986050d7a0bd431980191c42347410581d1104e376c014403980e2277a014c5d90c0a18cc0ae80b902fe053c176885b0c3a45dc1c48d89183a0fe403f87ed16f229643c78dcd1fcd005602182bf00290076037804d00620a6c73f4015808617641f2874d1b4a016c00780150a96348c05d806f009a153428785db0afa06141a58127068e02dc030823f05fe080c0468389003a00ec27b81a710b600a438e862506f625cc6368acf007e30e2014c1850afa1cf431189910052303a00ec00f016e152c2ed801d1caa396401c817c8087003c00a805b0a96176c0c28043005a01b2021c00f016e016c0c2857d01760054021804d0a960b0416981f30ce201ac05b818500aa0074023404380b602ec00780150a96176c0328633005a060c8c5804280cb016c05d800f002a152c2ec857d030a02dc048806500ce017c67e80870b2a307a033c0b700b606142be801500ce01ae035800e80cf003c05b809100b606142be80150a96176c2ec8067056613dc04f406780b602ec00a808b016e003c0c2857d009a152c2ed80550d2a0b4c03090f9040600e44c9803b1aed0186026854b0bb607c4016804680bf01bc026808d10be07b408d913280b7016c007805f057e0f9415d85d90e9a0d1a02fc05b057e016c1f280bb001e00542a5854d0bb617643a68da500be0134749405b80b602ec007801500de01340f980f100c2019c036c633001e376405b806b801a01b2033c0e700cd018600a800f00b60f94030806b1a52352c17a406b801e005405d806f00b601340f980610d96407406580679a9a00c2030c1ff1ed5009e037804d0a96153406580fb080643dc18f8381004e022c101405b801e016c00a854b0bb6017e016818080b7) (ReplayFast.packedGroup 6 0xc0038009002e306a00dc175224a001a00bc3a11ee2013c1498026800f05d40e18007000602dc1f28d7d0aea01bc1d0885f1ee2013c0478835217a053403081910c9a411c02f4011812a02da003c00302ea0f946be85751ee20e84004804f0345000e00d80030052001c0ba8dcf009e0e840378ecd078e42248528011006610840fb8ca3016e153c8208367011e007c029400382ea000c0038039012a005c002802f183100e60ba8003002e3e2c2878005007202cc6428b4507aa01ca01cc1750006001c564802f805e02da00bc1750006005a00dc01b005100467669089214a46d429d80108053000c0434017804e021a001c0050006006c00380291b1a1dd400b402982ea000c73c801b18b6030c5f9401b82ea39e4003804f074201bc76683c7211242947218033084214dc8c380b7003e00448da8ca306ce020c05140118742013c014801121020444168857b014500460378367070233e41df80108007000c609401787123d943f287610f3640b4560400382ea001c02783a100de3b341e39089214a109c21080171b9e153c31c8033016e007c001870106961a3c27d801b049a1bf40448366803f023c1f182f500ae0ba435c801e806702441f380d72231005e00b8c20805f42941e38ecd00de0e84027809107ce00bc8bb804305d2111c7688ca30ae60f248da917f026a372c1094017800e05d4852850f004e005c0598b2107a601ca00bc175214a422421083a100de37e428783c71d9a013c05b809107ce00bc8bb804305d23b4400b86b307923e6c8bf84e11b8d00a68178f1506dd009e85291990072463a007c271001d001e0e18175009e0e8402c80071cf2446400381751cf2390c02c802721ea00a46468b4d192630140c9822d00f100a600381751cf2390c02c8027005201c45a480c3162900a60ba8e791912030c6014007804e01640038c97191600cc0288028806701640138007192e322c5a580b7221601943b580030fc6083a013c05902ea0e8402780270066016400380b1025100ce02c81750742013c01980279cf244640ba83a11aca152429b9089081e016405b802700aa13b41fb87e5100a1b84042816d1772018c5be402789da05d4844840f00b201541d08d65016e01f472180270bfa429c0ae8085a32e3072013c29d129227b4148802680fb016427b403380b2001c0ba803315ce326c059901700fa2d52019c059000e05d401980b300a200a456f403380b213b405b806500061c0427c803280b3001c02c8c71000e0164642808507a604a2042c09b00b305d41d0806f07c60e0422180db010a016405b80910169026e0ba80db1b020f8c6be855d000e2b9c009c3d300250046168810a801f410c3b087e509da0fdc1d883b3001d001e00880b7000e004402a85e302ea0e8441a850f00ca000c1a9900680cb05d41d090bd106a01bc31c809f0b3635fc326836680a305d41d09177005e01bc31c85a50b3601446bf401182ea02cc003801107620ecc5da90f504e213b4007401182ea0e840598007002209c40ba83a1000e02cc008802d000e05d41d0804f0166004484e8c8d09d2141c06e91a9223100468bb855d00222b740568013a256403a008d1770aba13b41fb87eb106e44341fb87e30fbe1f943cd8ae10b9a004c0088064800f001c1ea83d307660ec40ba80db04ca026c54780b902a2003a04dc175074201bc1f18381088635f40488d65211219e465184331afe03942aa8ed103e20b82007c175009e410c0b78f9c800f05d406d80b704ca05d406d83e31afa1574003800f005a4274639400f8b9a0994007910d1062355c8e285ef08f62b32007c4ed15b9001e2e6826502ea036c1f18d7d0aba01bc1fb87e50fd61d846ab879b106e17bc8868ad50fa604fc04d800f000e0a041db821308fe2f6a06ecaab213a301206dc3a100de0f8c1c084431afa023c41a90bd0cf2328c2198d7f01da039477a90a680230a040084073850e01cc88840d98ca62d0206bd17700ae33ec10940d3a2223ef433083a7221a07344008568818708b406140d187aa09841cf81b9056a157402e8e1f1ec9030e0e582610f3100b601680c2804f30740138b2681870f4c0618096819b3d44820917e819713b42748b4681930f4c162800101c5031e0bb8e8101ed030e1c491728183002461140bd801231ca05dc5cf076e185430986a309fe38e2054c34f015242b205cc3d507a62d32014c0290005007e85e817702ae33a478c8f410ab6007c7ed40b187a6439a056c4e915b100a6014820e8157174c13340a99cca1f8a053c009187d028e1d0806f06ce03bc844409f8b5a429202ac3d100a900ae3f2879b0055026668580050ca62a22049c005166d02361cb8b4080af0e04817805681130b5467c4087800a317a042c04f1cf20e8484490a500de1524219840100c20efc1c0408385b206b202ac3d51a9100de14883e10ba6098c01b80990eda0152031c08f00c500e61df85031af9000e01c800318150206274807fa38e2caa036c1cf0d8d00e601c802100da2d0a03ec7e30ed6064c0e3406d983a0f4427483f70fc61dac0c9806c80e313a4038403980723aaa01ec3890ca500e660e803d09d200e201ec07b1e6e00f40248c1d07a200841a7807d202e00143f1807f166e01d47b880810b9a43a457f408182ee04640668135059e1d7434682fd02ae)) (q (ReplayFast.packedGroup 6 0x240018017088e110c75e8f1310b6098c8608335065e03543dd8c8717ae18dc012800b0139004e00780190006001400b8007001200445c98419021900460018005003d002e34586bd0cae39cc0054003803200140038009001e00340ba80690002070c1d191770ada15cc00180130022012c40d80df224e01d408f8c7b0f162f5a008c003000a004c00780190082001c0048b9318f605ac1e890ce800700040e18175074600348bb85730ada3f8c1f3800f0032001c034809108ca110c17c80030022206c7488ebd02ba216c74c8dcd04c60a046784011800e002400281c300061224006817507ce003c00c804100d22e4c131900d02d61d9c3b287a70f1a04c46434003800e00341f3800f000205d41d191770ada02447f1844305f20254001400b88de1aea002c00f001a00b40e14003800605d40008243000e18dc34585c28007001c000827703d10006001802300060004002800b072e010400b80108017000c0008005072e010400580130023434c1fc400b8006001c0048001000a0e5c7df848902720fe2000c0030002001c00480bf15a900060018001003a001a002c0210007003c0028003001a002c1e98097001f00348928174801b0004590400b805a06ea000c00f02ea00340058243000e150402691611d0209d41028011001a001c005854102ea090c026916104ea081c0e9820514221604004857f003600541c48000802b16fc0c785c0802301d417b80eb217604d486281111a2d002e0528011003200141ea800302ea0054005807100020e240dd805b18ee40e41f187eb22ea40a2000c5d305220d3c00681d907aa001c2f18f6501920b143f287eb00020edc41b90b907fa199c05d400b87aa0e5c85687e50fd61f8c3cd88370ed60a4406482c51dda002c000818b2162144428f85d3015202bc12e83fd13fa1a8c3e2401582ea00340268007002a2b4413a9041004e1f8c3b58eed03162eda013c003006a3d9200ac019000a05d4006804d07aa02940038009072e42b43f587e3106e1dac8b0808f04ea3d44820829d05220b14776805d0002062c8588bb10a1e00541de85c500ae184c04585830b0e081482989b0804700ec003401f817a001a00bc0070012360a009c00700121202006c00d001f0304003400d801e00341ea8be50026008c81c4013800a004c62b400d806e0034007c071183900365f2800d000e0294004817508ca003c00b808f0092070c03783e307460a7468b82e90706110c7398ed10dae00c406685f701423c641a58dcd052227a200bcbe50026003400283d51a1600ac1fa400f801e004e1f180d0801f3df4062400d87aa007c05280070012000c009801b004e003c0148017053a23bc006834b1b9a13ec4f3400d82ea00fc1de83bb0006001c00488ef053a012404783a300de18dc36a8e6d053e14f429880a10952003406389b9086a39f406781d70061003600681a5135500a600180711571003e0ba806f0746001c1ea80a50012000c1f188ef1a2e0e0c2ae8ed1001e023c0248031019a097c75240278006030c61d40218006029c003401f8156004a003cc21000e025479b80198006302a00bc003045d004e0018bec800f000c0ba80070026005c0148021003e3dc41d180b300aa30742e682650196405c88287e51aae3ef4330801900ce2d341a78f9080331f943cd8d571f7a0a248e283a70032115422f845d00d900860148027000e05d400b8013003e3dc40598b2702ea02cc7b8805507460dcc23c81d90b02307427490170fca1fac6ab879b106e0a2480391c51f7a034c00c85230a26117c84b401f802e00a4003801f0042024a013c029000e05d400b8013000a009c0178021169e405c3f28d5701c21bac58e402f800a000c0ba8067005d009e00380170052009c0108033202e1f946ab8d3d162500ce00380170052009c0018da3085d009e01390170fca1e6c81f800302e205d2013c00302ea02cc5974013800e004c0108c1d004e2d04014c00700f5009e1cb91232109007e0ba8003000a30cc2748005000602cc0354013800e003c0ba80b3000602040018c38800f009c0198029004205d400384ed003e01bc1f18f7107460e0c2ae843900262d1200fc00508722cda003c027006600a40108175000e01bc1f18f7107460e0c2ae8b3d18e6099400f4007800a001c01c402982ea00a4276803d0166000c002817515663dc41d18abd22ee0f4c807855d225500f60ba84ed000602dc021806f07c60e8c1c1855d238e004c03340398ca62ce2019c033004200e4276803d238e023201ec021007a036201cc0270066008402d83430072194c0a84043800a000c0354033806605d4059800e8067009c01484ed006500f62768039a2460fe2019c00300fd00a60018c36804f009c0148039004205d401980931ee202341328b41011e0bcc2e28ceb04d220bc02287eb07f213841618af0806705d401981c2807305d401c80b300062caa01cc175003600ce7b88003006a194a017c0b3165100a6013800f0042026454581751ee201da013c017184600a401081c307c609940138b208053000c0ba80b31656006c1f18265004f05d400f855d007a40a200fc3d30522011c41c88370f521dcc3f582ad1dda06d41fb401b800a000c61740179e6e003e0018ab4800f0e2c62b40038006001c0048c20800f006c00781750386) (ReplayFast.packedGroup 1 0x78005000e002400c80111f1a1d843f28001203231ea000c00f003200440008175001a01a40e183a30026206c8bb85730ada3f8c1f38005000e))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok25213 : (runProg 6 (evenMask 217) (s25213,get4 s25213 0) p25213).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012556.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H4_R1_H1_R1_H3_R1_H1_R1.H1 := by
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
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z324 := (m.lowC 6 0 [7, 4, 14, 22, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z566 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z570 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z577 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z582 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z672 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z673 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z675 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z684 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z686 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z725 := (m.upC 14 0 [15, 12, 10] (by decide))
  have Z726 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z728 := (m.upC 14 0 [15, 12, 46] (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z732 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z733 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z734 := (m.upC 14 0 [15, 30, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z766 := (m.upC 14 1 [12, 30, 46] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z770 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z798 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z799 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z801 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z802 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z803 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z830 := (m.sepC 16 (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z842 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z859 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z878 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z909 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z913 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z914 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z916 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z918 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z935 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z973 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z977 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z996 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1003 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1006 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1046 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1051 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1057 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1066 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1098 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1099 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1149 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1150 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1152 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1157 := (m.upC 22 0 [23, 30, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1202 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1225 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1226 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1331 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.pinC 26 0 (by decide))
  have Z1361 := (m.pinC 26 1 (by decide))
  have Z1363 := (m.upC 26 0 [27, 30] (by decide))
  have Z1365 := (m.upC 26 0 [27, 10] (by decide))
  have Z1372 := (m.upC 26 0 [30, 10] (by decide))
  have Z1377 := (m.lowC 26 0 [27, 24, 30, 18, 10, 58] (by decide))
  have Z1379 := (m.upC 26 1 [27, 30] (by decide))
  have Z1380 := (m.upC 26 1 [27, 18] (by decide))
  have Z1381 := (m.upC 26 1 [27, 10] (by decide))
  have Z1387 := (m.upC 26 1 [30, 18] (by decide))
  have Z1388 := (m.upC 26 1 [30, 10] (by decide))
  have Z1390 := (m.upC 26 1 [18, 10] (by decide))
  have Z1393 := (m.lowC 26 1 [27, 24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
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
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1467 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1570 := (m.upC 30 0 [26, 22, 14] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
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
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1626 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
  have Z1885 := (m.upC 36 0 [44, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1894 := (m.upC 36 1 [38, 32] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1896 := (m.upC 36 1 [38, 52] (by decide))
  have Z1897 := (m.upC 36 1 [38, 4] (by decide))
  have Z1898 := (m.upC 36 1 [32, 44] (by decide))
  have Z1899 := (m.upC 36 1 [32, 52] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1902 := (m.upC 36 1 [44, 4] (by decide))
  have Z1903 := (m.upC 36 1 [52, 4] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1960 := (m.upC 38 0 [39, 36, 46] (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2032 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2037 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2136 := (m.upC 41 0 [45, 57, 9] (by decide))
  have Z2137 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2162 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2350 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2355 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2403 := (m.lowC 46 0 [47, 44, 42, 38, 62] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2407 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2417 := (m.upC 46 1 [47, 38, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2431 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2443 := (m.upC 47 0 [46, 39, 63] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2449 := (m.upC 47 0 [45, 39, 63] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2451 := (m.upC 47 0 [45, 63, 15] (by decide))
  have Z2455 := (m.upC 47 0 [39, 63, 15] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2544 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2552 := (m.upC 49 0 [51, 53, 57] (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2555 := (m.upC 49 0 [51, 57, 33] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2558 := (m.upC 49 0 [53, 57, 33] (by decide))
  have Z2559 := (m.upC 49 0 [53, 57, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2561 := (m.upC 49 0 [57, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2578 := (m.upC 49 1 [51, 53, 57] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2581 := (m.upC 49 1 [51, 57, 33] (by decide))
  have Z2582 := (m.upC 49 1 [51, 57, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2584 := (m.upC 49 1 [53, 57, 33] (by decide))
  have Z2585 := (m.upC 49 1 [53, 57, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2587 := (m.upC 49 1 [57, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2708 := (m.upC 52 0 [53, 60, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2714 := (m.upC 52 0 [54, 60, 36] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2720 := (m.upC 52 0 [60, 36, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2734 := (m.upC 52 1 [53, 60, 36] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2740 := (m.upC 52 1 [54, 60, 36] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2827 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2831 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2854 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2915 := (m.upC 56 0 [57, 60] (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2948 := (m.upC 57 0 [56, 59, 49] (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2954 := (m.upC 57 0 [56, 49, 41] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2974 := (m.upC 57 1 [56, 59, 49] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2980 := (m.upC 57 1 [56, 49, 41] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3142 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3175 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3187 := (m.upC 61 1 [60, 63, 45] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3196 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3219 := (m.upC 62 0 [63, 54, 46] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3240 := (m.upC 62 1 [63, 60, 46] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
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
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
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
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4072 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4088 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4096 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4100 := (m.poolC true [11, 49] [32] 0 1 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4128 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4140 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4150 := (m.poolC true [13, 35] [4] 1 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4156 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4160 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4164 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 49] [32] 0 1 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4180 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4192 := (m.poolC true [14, 19] [32] 0 1 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4208 := (m.poolC true [14, 28] [32] 0 1 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4220 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [14, 42] [32] 0 1 (by decide))
  have Z4228 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [14, 49] [32] 0 1 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4264 := (m.poolC true [19, 25] [32] 0 1 (by decide))
  have Z4272 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4280 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4288 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4292 := (m.poolC true [19, 49] [32] 0 1 (by decide))
  have Z4300 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4304 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4320 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4328 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4336 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4340 := (m.poolC true [21, 42] [32] 0 1 (by decide))
  have Z4344 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4348 := (m.poolC true [21, 49] [32] 0 1 (by decide))
  have Z4354 := (m.poolC true [21, 55] [4] 1 0 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4380 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4388 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4400 := (m.poolC true [22, 49] [32] 0 1 (by decide))
  have Z4408 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4412 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4428 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4432 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4436 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4444 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4448 := (m.poolC true [25, 49] [32] 0 1 (by decide))
  have Z4456 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4472 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4476 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4500 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4520 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4524 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4528 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4532 := (m.poolC true [31, 49] [32] 0 1 (by decide))
  have Z4536 := (m.poolC true [31, 50] [32] 0 1 (by decide))
  have Z4540 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4544 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4548 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4552 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4556 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4560 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4564 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 49] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [35, 50] [32] 0 1 (by decide))
  have Z4576 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4580 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [41, 49] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [41, 50] [32] 0 1 (by decide))
  have Z4608 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4612 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [42, 49] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [42, 62] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [47, 49] [32] 0 1 (by decide))
  have Z4659 := (m.poolC true [47, 55] [32] 0 0 (by decide))
  have Z4660 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4664 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [49, 50] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [49, 55] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [49, 59] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [49, 61] [32] 0 1 (by decide))
  have Z4696 := (m.poolC true [50, 55] [32] 0 1 (by decide))
  have Z4700 := (m.poolC true [50, 59] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [50, 61] [32] 0 1 (by decide))
  have Z4712 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4917 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z6505 := (m.poolC false [29, 43] [24] 0 0 (by decide))
  have Z6506 := (m.poolC false [29, 43] [24] 1 0 (by decide))
  have Z6507 := (m.poolC false [29, 43] [58] 0 0 (by decide))
  have Z6508 := (m.poolC false [29, 43] [58] 0 1 (by decide))
  have Z6724 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 29] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 43] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 45] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 12, 29] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 12, 53] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 54] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 29, 43] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 29, 46] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 54] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 45] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 45, 46] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 45, 53] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 45, 54] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 46, 53] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 6, 43] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 29] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 46] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 46] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 54] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 45] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 43, 54] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 45, 46] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 45, 54] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 46, 53] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 46, 54] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 53, 54] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [6, 9, 12] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [6, 9, 29] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [6, 9, 33] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [6, 9, 43] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [6, 9, 45] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [6, 9, 46] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [6, 9, 51] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [6, 9, 53] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [6, 9, 54] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 12, 17] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 12, 29] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [6, 12, 43] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [6, 12, 46] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 12, 51] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 12, 53] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 12, 54] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 43] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 45] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 17, 46] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 29, 33] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [6, 29, 43] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 29, 45] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [6, 29, 51] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 29, 54] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 33, 43] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 45] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [6, 33, 46] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 33, 53] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 43] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 45] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 34, 46] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 43, 45] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [6, 43, 46] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 43, 51] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [6, 43, 53] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [6, 43, 54] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 45, 46] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 45, 51] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 45, 53] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 45, 54] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 46, 54] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [6, 51, 54] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [6, 53, 54] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 12, 29] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 12, 45] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [9, 12, 53] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 12, 54] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [9, 17, 46] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [9, 17, 54] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 29, 34] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 29, 54] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [9, 33, 46] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 34, 54] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [9, 43, 54] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 45, 53] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 46, 54] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [12, 17, 29] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [12, 17, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [12, 17, 43] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 45] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [12, 17, 46] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [12, 17, 53] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [12, 17, 54] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 29, 33] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [12, 29, 34] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [12, 29, 43] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 29, 45] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 29, 51] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [12, 29, 54] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [12, 33, 43] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 33, 45] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 33, 46] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 33, 53] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 33, 54] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 33, 63] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [12, 34, 43] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [12, 43, 45] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [12, 43, 51] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [12, 43, 53] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [12, 43, 54] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 45, 51] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [12, 45, 54] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [12, 46, 51] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 51, 54] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 29, 34] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 29, 43] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 29, 54] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 33, 46] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 45] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 43, 45] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 43, 54] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 45, 46] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 45, 54] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 46, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 54] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [29, 34, 43] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [29, 34, 54] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [29, 39, 43] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [29, 43, 46] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [29, 43, 51] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [29, 43, 53] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [29, 43, 54] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [29, 43, 63] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [29, 45, 54] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [29, 46, 53] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [29, 51, 54] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 45] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 45, 46] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 45, 54] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 46, 53] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 46, 54] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 53, 54] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 45] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 45, 46] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 45, 51] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 46, 63] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [43, 45, 46] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [43, 45, 51] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [43, 45, 53] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [43, 45, 54] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [43, 45, 63] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [43, 46, 53] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [43, 46, 54] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [43, 46, 63] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [43, 51, 63] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [43, 53, 54] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [43, 54, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [45, 46, 51] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [45, 46, 53] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [45, 46, 54] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [45, 46, 63] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [45, 51, 53] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [45, 51, 54] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [45, 51, 63] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [45, 53, 54] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [46, 51, 53] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [46, 53, 54] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  intro h8 h16 h21 h24 h30 h38 h44 h56 h72 h80 h85 h94 h102 h104 h108
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u21 := posOk (f:=f) (i:=21) ((cell (p:=z) (x:=20) (s:=0) (by decide) (by decide)).mpr h21)
  have u24 := posOk (f:=f) (i:=24) ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mpr h24)
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := posOk (f:=f) (i:=72) ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mpr h72)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u88 := (R u24 Z1201 24)
  have u27 := Z1360
  have u91 := Z1361
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have u25 := (R (R (R (R Z6505 u30 30) u44 44) u94 94) u108 108)
  have u89 := (R (R (R (R Z6506 u30 30) u44 44) u94 94) u108 108)
  have u59 := (R (R (R (R Z6507 u30 30) u44 44) u94 94) u108 108)
  have u123 := (R (R (R (R Z6508 u30 30) u44 44) u94 94) u108 108)
  have u40 := (R (R (R (R (R Z7705 u30 30) u44 44) u94 94) u104 104) u108 108)
  have u5 := (R u37 (R u21 (R u1 Z213 1) 21) 37)
  have good : Claims4 f s25213 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3739,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z929,Z5776,Z929,Z929⟩,⟨(R u121 Z2093 121),(R (R Z7550 u44 44) u108 108),(R u121 Z2093 121),(R u121 Z2093 121)⟩,Z2797⟩,⟨⟨(R Z164 u8 8),Z4116,(R Z164 u8 8),(R Z164 u8 8)⟩,⟨Z1148,Z6874,Z1148,Z1148⟩,⟨Z2341,(R (R Z7828 u44 44) u108 108),Z2341,Z2341⟩,Z3052⟩,⟨⟨Z512,Z4468,Z512,Z512⟩,⟨(R u91 Z1428 91),Z7058,(R u91 Z1428 91),(R u91 Z1428 91)⟩,Z2511,Z3264⟩,⟨⟨(R (R Z721 u80 80) u94 94),(R Z5084 u56 56),(R (R Z721 u80 80) u94 94),(R (R Z721 u80 80) u94 94)⟩,⟨Z1813,Z7251,Z1813,Z1813⟩,Z2647,Z3439⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3789,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u91 Z980 91),Z6742,(R u91 Z980 91),(R u91 Z980 91)⟩,⟨Z2148,(R (R (R (R Z7715 u30 30) u44 44) u94 94) u108 108),Z2148,Z2148⟩,Z2841⟩,⟨⟨(R u72 Z287 72),Z4196,(R u72 Z287 72),(R u72 Z287 72)⟩,⟨(R Z1199 u88 88),Z6949,(R Z1199 u88 88),(R Z1199 u88 88)⟩,Z2374,(R u57 Z3112 57)⟩,⟨⟨(R u16 Z566 16),Z4564,(R u16 Z566 16),(R u16 Z566 16)⟩,⟨(R u27 Z1564 27),(R (R (R (R Z7121 u30 30) u44 44) u94 94) u108 108),(R u27 Z1564 27),(R u27 Z1564 27)⟩,Z2557,Z3297⟩,⟨⟨Z770,(R Z5187 u56 56),Z770,Z770⟩,⟨Z1848,Z7310,Z1848,Z1848⟩,Z2678,Z3525⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3837,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1030,Z6776,Z1030,Z1030⟩,⟨(R (R Z2195 u44 44) u59 59),(R (R Z7753 u44 44) u108 108),(R (R Z2195 u44 44) u59 59),(R (R Z2195 u44 44) u59 59)⟩,(R u57 Z2915 57)⟩,⟨⟨(R u1 Z415 1),Z4280,(R u1 Z415 1),(R u1 Z415 1)⟩,⟨(R (R Z1356 u89 89) u94 94),(R (R Z7002 u44 44) u108 108),(R (R Z1356 u89 89) u94 94),(R (R Z1356 u89 89) u94 94)⟩,Z2407,Z3172⟩,⟨⟨Z634,Z4628,Z634,Z634⟩,⟨Z1606,(R (R Z7154 u44 44) u108 108),Z1606,Z1606⟩,Z2580,Z3313⟩,⟨⟨(R u16 (R Z799 u8 8) 16),Z5377,(R u16 (R Z799 u8 8) 16),(R u16 (R Z799 u8 8) 16)⟩,⟨(R u101 Z1898 101),Z7357,(R u101 Z1898 101),(R u101 Z1898 101)⟩,Z2697,Z3591⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3875,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨(R u24 (R u21 Z1096 21) 24),Z6839,(R u24 (R u21 Z1096 21) 24),(R u24 (R u21 Z1096 21) 24)⟩,⟨(R u37 Z2291 37),(R (R Z7781 u44 44) u108 108),(R u37 Z2291 37),(R u37 Z2291 37)⟩,(R u57 Z2951 57)⟩,⟨⟨Z485,Z4364,Z485,Z485⟩,⟨(R u27 Z1396 27),Z7029,(R u27 Z1396 27),(R u27 Z1396 27)⟩,Z2435,(R Z3210 u94 94)⟩,⟨⟨(R u16 Z673 16),(R Z4712 u56 56),(R u16 Z673 16),(R u16 Z673 16)⟩,⟨(R Z1733 u38 38),Z7186,(R Z1733 u38 38),(R Z1733 u38 38)⟩,Z2598,Z3373⟩,⟨⟨Z901,(R Z5477 u56 56),Z901,Z901⟩,⟨(R u37 Z1974 37),(R (R Z7512 u30 30) u94 94),(R u37 Z1974 37),(R u37 Z1974 37)⟩,(R u101 Z2740 101),Z3670⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3749,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z933,(R Z5849 u56 56),Z933,Z933⟩,⟨(R u121 Z2106 121),(R (R Z7688 u30 30) u94 94),(R u121 Z2106 121),(R u121 Z2106 121)⟩,(R Z2804 u102 102)⟩,⟨⟨(R u72 Z185 72),Z4140,(R u72 Z185 72),(R u72 Z185 72)⟩,⟨(R u24 (R u21 Z1152 21) 24),Z6892,(R u24 (R u21 Z1152 21) 24),(R u24 (R u21 Z1152 21) 24)⟩,⟨(R Z2350 u38 38),Z7833,(R Z2350 u38 38),(R Z2350 u38 38)⟩,(R (R Z3076 u44 44) u59 59)⟩,⟨⟨Z534,Z4516,Z534,Z534⟩,⟨Z1447,Z7065,Z1447,Z1447⟩,(R u121 Z2529 121),Z3270⟩,⟨⟨(R u16 Z725 16),Z5150,(R u16 Z725 16),(R u16 Z725 16)⟩,⟨Z1818,Z7261,Z1818,Z1818⟩,Z2655,Z3469⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3810,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u24 Z996 24),(R (R Z6753 u30 30) u94 94),(R u24 Z996 24),(R u24 Z996 24)⟩,⟨Z2161,(R (R Z7721 u30 30) u94 94),Z2161,Z2161⟩,Z2855⟩,⟨⟨(R (R Z323 u5 5) u8 8),Z4220,(R (R Z323 u5 5) u8 8),(R (R Z323 u5 5) u8 8)⟩,⟨(R u24 Z1212 24),Z6954,(R u24 Z1212 24),(R u24 Z1212 24)⟩,(R Z2380 u102 102),(R u57 Z3124 57)⟩,⟨⟨(R u16 Z582 16),Z4580,(R u16 Z582 16),(R u16 Z582 16)⟩,⟨(R u27 Z1571 27),Z7128,(R u27 Z1571 27),(R u27 Z1571 27)⟩,Z2561,Z3301⟩,⟨⟨(R Z774 u80 80),Z5192,(R Z774 u80 80),(R Z774 u80 80)⟩,⟨(R (R Z1866 u104 104) u108 108),Z7315,(R (R Z1866 u104 104) u108 108),(R (R Z1866 u104 104) u108 108)⟩,Z2684,Z3551⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3854,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R Z1038 u88 88),(R (R Z6799 u44 44) u108 108),(R Z1038 u88 88),(R Z1038 u88 88)⟩,⟨(R (R Z2217 u108 108) u123 123),Z7757,(R (R Z2217 u108 108) u123 123),(R (R Z2217 u108 108) u123 123)⟩,(R (R u57 (R Z2929 u25 25) 57) u59 59)⟩,⟨⟨(R u65 Z437 65),Z4304,(R u65 Z437 65),(R u65 Z437 65)⟩,⟨(R u27 Z1365 27),Z7007,(R u27 Z1365 27),(R u27 Z1365 27)⟩,Z2417,(R Z3183 u30 30)⟩,⟨⟨(R Z642 u5 5),(R Z4659 u56 56),(R Z642 u5 5),(R Z642 u5 5)⟩,⟨(R (R Z1654 u88 88) u94 94),Z7159,(R (R Z1654 u88 88) u94 94),(R (R Z1654 u88 88) u94 94)⟩,Z2584,Z3319⟩,⟨⟨Z830,(R Z5386 u56 56),Z830,Z830⟩,⟨(R u101 Z1903 101),Z7361,(R u101 Z1903 101),(R u101 Z1903 101)⟩,(R u37 Z2706 37),Z3620⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3881,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R u21 Z1102 21),Z6845,(R u21 Z1102 21),(R u21 Z1102 21)⟩,⟨(R u101 Z2310 101),Z7789,(R u101 Z2310 101),(R u101 Z2310 101)⟩,(R u57 Z2956 57)⟩,⟨⟨Z495,Z4388,Z495,Z495⟩,⟨(R u27 Z1400 27),Z7037,(R u27 Z1400 27),(R u27 Z1400 27)⟩,(R u40 (R u16 Z2444 16) 40),(R Z3233 u59 59)⟩,⟨⟨Z680,Z4728,Z680,Z680⟩,⟨Z1752,(R (R Z7208 u44 44) u108 108),Z1752,Z1752⟩,(R Z2618 u59 59),Z3380⟩,⟨⟨Z909,(R Z5538 u56 56),Z909,Z909⟩,⟨(R u101 Z1998 101),(R (R Z7520 u30 30) u94 94),(R u101 Z1998 101),(R u101 Z1998 101)⟩,Z2771,Z3692⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3757,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R u27 Z941 27),Z5854,(R u27 Z941 27),(R u27 Z941 27)⟩,⟨Z2122,(R (R Z7695 u30 30) u94 94),Z2122,Z2122⟩,(R Z2827 u56 56)⟩,⟨⟨(R u101 (R u65 Z233 65) 101),Z4156,(R u101 (R u65 Z233 65) 101),(R u101 (R u65 Z233 65) 101)⟩,⟨(R u24 Z1158 24),(R (R Z6906 u30 30) u94 94),(R u24 Z1158 24),(R u24 Z1158 24)⟩,⟨(R Z2355 u38 38),Z7837,(R Z2355 u38 38),(R Z2355 u38 38)⟩,(R Z3100 u123 123)⟩,⟨⟨(R u91 Z548 91),Z4532,(R u91 Z548 91),(R u91 Z548 91)⟩,⟨(R (R (R Z1494 u85 85) u89 89) u94 94),Z7086,(R (R (R Z1494 u85 85) u89 89) u94 94),(R (R (R Z1494 u85 85) u89 89) u94 94)⟩,Z2544,Z3277⟩,⟨⟨(R u16 Z732 16),Z5171,(R u16 Z732 16),(R u16 Z732 16)⟩,⟨(R u40 Z1824 40),(R (R Z7275 u44 44) u108 108),(R u40 Z1824 40),(R u40 Z1824 40)⟩,Z2662,Z3489⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3820,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1005,Z6759,Z1005,Z1005⟩,⟨(R Z2165 u108 108),Z7735,(R Z2165 u108 108),(R Z2165 u108 108)⟩,Z2886⟩,⟨⟨Z352,(R Z4240 u56 56),Z352,Z352⟩,⟨(R (R u24 (R Z1227 u8 8) 24) u56 56),(R (R Z6986 u30 30) u94 94),(R (R u24 (R Z1227 u8 8) 24) u56 56),(R (R u24 (R Z1227 u8 8) 24) u56 56)⟩,Z2388,(R u121 Z3138 121)⟩,⟨⟨(R Z612 u80 80),Z4596,(R Z612 u80 80),(R Z612 u80 80)⟩,⟨(R u91 Z1585 91),Z7133,(R u91 Z1585 91),(R u91 Z1585 91)⟩,Z2568,Z3305⟩,⟨⟨(R u16 Z781 16),Z5337,(R u16 Z781 16),(R u16 Z781 16)⟩,⟨(R u37 Z1879 37),(R (R Z7344 u30 30) u94 94),(R u37 Z1879 37),(R u37 Z1879 37)⟩,Z2688,Z3568⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3861,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u21 Z1051 21),Z6804,(R u21 Z1051 21),(R u21 Z1051 21)⟩,⟨(R Z2222 u123 123),Z7763,(R Z2222 u123 123),(R Z2222 u123 123)⟩,(R u121 Z2939 121)⟩,⟨⟨(R Z455 u89 89),Z4328,(R Z455 u89 89),(R Z455 u89 89)⟩,⟨(R u91 Z1380 91),(R (R Z7018 u44 44) u108 108),(R u91 Z1380 91),(R u91 Z1380 91)⟩,Z2424,Z3195⟩,⟨⟨Z657,Z4672,Z657,Z657⟩,⟨(R u37 (R u1 Z1672 1) 37),Z7167,(R u37 (R u1 Z1672 1) 37),(R u37 (R u1 Z1672 1) 37)⟩,Z2588,Z3327⟩,⟨⟨(R u65 Z859 65),(R Z5404 u56 56),(R u65 Z859 65),(R u65 Z859 65)⟩,⟨(R u40 (R u37 Z1960 37) 40),(R (R Z7378 u44 44) u108 108),(R u40 (R u37 Z1960 37) 40),(R u40 (R u37 Z1960 37) 40)⟩,(R u37 Z2714 37),Z3637⟩⟩,⟨⟨⟨(R u65 Z125 65),Z4052,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨(R u24 Z1111 24),(R (R Z6864 u44 44) u108 108),(R u24 Z1111 24),(R u24 Z1111 24)⟩,⟨(R u101 Z2317 101),(R (R Z7820 u44 44) u108 108),(R u101 Z2317 101),(R u101 Z2317 101)⟩,(R u121 Z2976 121)⟩,⟨⟨Z501,Z4416,Z501,Z501⟩,⟨(R u27 Z1404 27),(R (R Z7046 u44 44) u108 108),(R u27 Z1404 27),(R u27 Z1404 27)⟩,(R u40 (R u16 Z2455 16) 40),Z3245⟩,⟨⟨Z689,Z4990,Z689,Z689⟩,⟨(R Z1763 u102 102),Z7213,(R Z1763 u102 102),(R Z1763 u102 102)⟩,Z2627,Z3388⟩,⟨⟨Z916,(R Z5734 u56 56),Z916,Z916⟩,⟨(R (R u40 (R Z2032 u38 38) 40) u56 56),Z7526,(R (R u40 (R Z2032 u38 38) 40) u56 56),(R (R u40 (R Z2032 u38 38) 40) u56 56)⟩,(R Z2778 u38 38),Z3712⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3776,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u91 Z971 91),(R (R Z6724 u44 44) u108 108),(R u91 Z971 91),(R u91 Z971 91)⟩,⟨Z2135,(R (R Z7703 u30 30) u94 94),Z2135,Z2135⟩,Z2834⟩,⟨⟨(R (R (R Z270 u5 5) u8 8) u38 38),(R Z4176 u56 56),(R (R (R Z270 u5 5) u8 8) u38 38),(R (R (R Z270 u5 5) u8 8) u38 38)⟩,⟨(R (R Z1195 u85 85) u88 88),(R (R Z6921 u30 30) u94 94),(R (R Z1195 u85 85) u88 88),(R (R Z1195 u85 85) u88 88)⟩,⟨Z2362,Z7843,Z2362,Z2362⟩,Z3105⟩,⟨⟨(R u91 Z557 91),Z4548,(R u91 Z557 91),(R u91 Z557 91)⟩,⟨(R u27 Z1554 27),Z7091,(R u27 Z1554 27),(R u27 Z1554 27)⟩,Z2552,Z3292⟩,⟨⟨Z764,Z5177,Z764,Z764⟩,⟨(R u40 Z1831 40),Z7283,(R u40 Z1831 40),(R u40 Z1831 40)⟩,(R Z2673 u56 56),Z3517⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3825,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1018,Z6765,Z1018,Z1018⟩,⟨(R Z2169 u108 108),(R (R Z7749 u44 44) u108 108),(R Z2169 u108 108),(R Z2169 u108 108)⟩,(R (R Z2908 u88 88) u104 104)⟩,⟨⟨(R (R (R (R u72 Z404 72) u80 80) u88 88) u104 104),Z4256,(R (R (R (R u72 Z404 72) u80 80) u88 88) u104 104),(R (R (R (R u72 Z404 72) u80 80) u88 88) u104 104)⟩,⟨(R Z1331 u25 25),Z6996,(R Z1331 u25 25),(R Z1331 u25 25)⟩,Z2401,(R u121 Z3149 121)⟩,⟨⟨(R (R Z617 u80 80) u108 108),Z4612,(R (R Z617 u80 80) u108 108),(R (R Z617 u80 80) u108 108)⟩,⟨(R u91 Z1592 91),Z7139,(R u91 Z1592 91),(R u91 Z1592 91)⟩,Z2574,Z3309⟩,⟨⟨(R u16 Z790 16),Z5372,(R u16 Z790 16),(R u16 Z790 16)⟩,⟨(R u101 Z1894 101),(R (R Z7351 u30 30) u94 94),(R u101 Z1894 101),(R u101 Z1894 101)⟩,Z2692,Z3577⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3866,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u21 (R Z1066 u5 5) 21),(R (R Z6833 u30 30) u94 94),(R u21 (R Z1066 u5 5) 21),(R u21 (R Z1066 u5 5) 21)⟩,⟨(R u37 Z2284 37),(R (R Z7777 u44 44) u108 108),(R u37 Z2284 37),(R u37 Z2284 37)⟩,(R u57 Z2947 57)⟩,⟨⟨Z475,Z4344,Z475,Z475⟩,⟨(R u91 Z1390 91),Z7022,(R u91 Z1390 91),(R u91 Z1390 91)⟩,Z2431,(R Z3206 u94 94)⟩,⟨⟨Z669,Z4688,Z669,Z669⟩,⟨(R u101 (R u65 Z1703 65) 101),(R (R Z7177 u30 30) u94 94),(R u101 (R u65 Z1703 65) 101),(R u101 (R u65 Z1703 65) 101)⟩,Z2592,Z3352⟩,⟨⟨Z883,(R Z5413 u56 56),Z883,Z883⟩,⟨(R u37 Z1970 37),Z7384,(R u37 Z1970 37),(R u37 Z1970 37)⟩,(R u101 Z2729 101),Z3645⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4088,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R (R (R Z1143 u85 85) u88 88) u94 94),Z6869,(R (R (R Z1143 u85 85) u88 88) u94 94),(R (R (R Z1143 u85 85) u88 88) u94 94)⟩,⟨Z2329,(R (R Z7824 u44 44) u108 108),Z2329,Z2329⟩,(R u121 Z2980 121)⟩,⟨⟨Z508,Z4444,Z508,Z508⟩,⟨(R u91 Z1424 91),Z7050,(R u91 Z1424 91),(R u91 Z1424 91)⟩,(R (R Z2485 u80 80) u104 104),(R Z3259 u123 123)⟩,⟨⟨Z715,Z5077,Z715,Z715⟩,⟨Z1788,(R (R Z7242 u30 30) u94 94),Z1788,Z1788⟩,(R Z2641 u123 123),Z3415⟩,⟨⟨Z924,(R Z5747 u56 56),Z924,Z924⟩,⟨(R (R u40 (R (R Z2037 u8 8) u38 38) 40) u56 56),(R (R Z7546 u44 44) u108 108),(R (R u40 (R (R Z2037 u8 8) u38 38) 40) u56 56),(R (R u40 (R (R Z2037 u8 8) u38 38) 40) u56 56)⟩,Z2784,Z3719⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3742,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z930,Z5780,Z930,Z930⟩,⟨(R u121 Z2096 121),Z7552,(R u121 Z2096 121),(R u121 Z2096 121)⟩,(R Z2800 u102 102)⟩,⟨⟨(R Z166 u8 8),Z4124,(R Z166 u8 8),(R Z166 u8 8)⟩,⟨(R u24 (R u21 Z1149 21) 24),Z6875,(R u24 (R u21 Z1149 21) 24),(R u24 (R u21 Z1149 21) 24)⟩,⟨Z2342,(R (R Z7829 u44 44) u108 108),Z2342,Z2342⟩,(R (R Z3073 u44 44) u59 59)⟩,⟨⟨(R u27 Z518 27),Z4472,(R u27 Z518 27),(R u27 Z518 27)⟩,⟨(R u91 Z1429 91),(R (R Z7061 u44 44) u108 108),(R u91 Z1429 91),(R u91 Z1429 91)⟩,(R u121 Z2516 121),Z3265⟩,⟨⟨(R Z722 u94 94),(R Z5098 u56 56),(R Z722 u94 94),(R Z722 u94 94)⟩,⟨Z1814,Z7252,Z1814,Z1814⟩,Z2649,Z3441⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3791,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z985,Z6745,Z985,Z985⟩,⟨Z2150,(R (R (R (R Z7716 u30 30) u44 44) u94 94) u108 108),Z2150,Z2150⟩,Z2850⟩,⟨⟨(R Z298 u102 102),Z4208,(R Z298 u102 102),(R Z298 u102 102)⟩,⟨(R u24 Z1202 24),Z6950,(R u24 Z1202 24),(R u24 Z1202 24)⟩,(R Z2376 u102 102),(R u57 Z3117 57)⟩,⟨⟨(R u16 Z570 16),Z4568,(R u16 Z570 16),(R u16 Z570 16)⟩,⟨(R u27 Z1565 27),(R (R Z7122 u30 30) u94 94),(R u27 Z1565 27),(R u27 Z1565 27)⟩,Z2558,Z3298⟩,⟨⟨(R Z771 u80 80),(R Z5188 u56 56),(R Z771 u80 80),(R Z771 u80 80)⟩,⟨Z1854,Z7311,Z1854,Z1854⟩,Z2679,Z3545⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3839,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1031,Z6777,Z1031,Z1031⟩,⟨Z2207,Z7754,Z2207,Z2207⟩,(R u57 Z2923 57)⟩,⟨⟨(R u1 Z417 1),Z4288,(R u1 Z417 1),(R u1 Z417 1)⟩,⟨(R Z1357 u89 89),Z7003,(R Z1357 u89 89),(R Z1357 u89 89)⟩,Z2409,Z3175⟩,⟨⟨Z637,(R Z4636 u56 56),Z637,Z637⟩,⟨(R u24 (R u16 Z1614 16) 24),(R (R Z7155 u44 44) u108 108),(R u24 (R u16 Z1614 16) 24),(R u24 (R u16 Z1614 16) 24)⟩,Z2581,Z3314⟩,⟨⟨(R u16 (R Z801 u8 8) 16),(R Z5378 u56 56),(R u16 (R Z801 u8 8) 16),(R u16 (R Z801 u8 8) 16)⟩,⟨(R u101 Z1899 101),Z7358,(R u101 Z1899 101),(R u101 Z1899 101)⟩,Z2699,Z3593⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3876,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R u24 (R u21 Z1098 21) 24),(R (R Z6841 u44 44) u108 108),(R u24 (R u21 Z1098 21) 24),(R u24 (R u21 Z1098 21) 24)⟩,⟨Z2299,Z7782,Z2299,Z2299⟩,(R u57 Z2952 57)⟩,⟨⟨Z488,Z4368,Z488,Z488⟩,⟨(R u27 Z1397 27),Z7031,(R u27 Z1397 27),(R u27 Z1397 27)⟩,(R u40 Z2437 40),Z3211⟩,⟨⟨(R u16 Z675 16),(R Z4716 u56 56),(R u16 Z675 16),(R u16 Z675 16)⟩,⟨(R Z1734 u38 38),(R (R Z7204 u30 30) u94 94),(R Z1734 u38 38),(R Z1734 u38 38)⟩,Z2600,Z3375⟩,⟨⟨Z905,(R Z5490 u56 56),Z905,Z905⟩,⟨(R u101 Z1995 101),(R (R Z7513 u30 30) u94 94),(R u101 Z1995 101),(R u101 Z1995 101)⟩,Z2753,Z3689⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z3750,(R u1 Z10 1),(R u1 Z10 1)⟩,⟨Z934,Z5850,Z934,Z934⟩,⟨(R u121 Z2109 121),(R (R (R (R Z7690 u30 30) u44 44) u94 94) u108 108),(R u121 Z2109 121),(R u121 Z2109 121)⟩,(R Z2805 u102 102)⟩,⟨⟨(R u72 Z186 72),Z4148,(R u72 Z186 72),(R u72 Z186 72)⟩,⟨(R u24 Z1154 24),(R (R Z6894 u44 44) u108 108),(R u24 Z1154 24),(R u24 Z1154 24)⟩,⟨(R Z2351 u38 38),Z7834,(R Z2351 u38 38),(R Z2351 u38 38)⟩,Z3089⟩,⟨⟨(R u91 Z541 91),Z4520,(R u91 Z541 91),(R u91 Z541 91)⟩,⟨(R u21 Z1461 21),Z7066,(R u21 Z1461 21),(R u21 Z1461 21)⟩,(R u121 Z2532 121),Z3271⟩,⟨⟨(R u16 Z726 16),(R Z5153 u56 56),(R u16 Z726 16),(R u16 Z726 16)⟩,⟨(R u40 Z1819 40),Z7263,(R u40 Z1819 40),(R u40 Z1819 40)⟩,Z2656,Z3470⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3811,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u24 Z1001 24),Z6754,(R u24 Z1001 24),(R u24 Z1001 24)⟩,⟨Z2162,(R (R Z7724 u30 30) u94 94),Z2162,Z2162⟩,Z2856⟩,⟨⟨(R (R Z324 u5 5) u8 8),Z4224,(R (R Z324 u5 5) u8 8),(R (R Z324 u5 5) u8 8)⟩,⟨(R (R u24 (R Z1224 u8 8) 24) u56 56),Z6957,(R (R u24 (R Z1224 u8 8) 24) u56 56),(R (R u24 (R Z1224 u8 8) 24) u56 56)⟩,(R Z2381 u102 102),(R u121 Z3132 121)⟩,⟨⟨(R Z589 u44 44),Z4584,(R Z589 u44 44),(R Z589 u44 44)⟩,⟨(R u27 Z1572 27),(R (R Z7130 u44 44) u108 108),(R u27 Z1572 27),(R u27 Z1572 27)⟩,Z2562,Z3302⟩,⟨⟨(R Z775 u80 80),(R Z5231 u56 56),(R Z775 u80 80),(R Z775 u80 80)⟩,⟨(R Z1867 u104 104),Z7317,(R Z1867 u104 104),(R Z1867 u104 104)⟩,Z2685,Z3563⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3858,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R Z1040 u88 88),Z6800,(R Z1040 u88 88),(R Z1040 u88 88)⟩,⟨(R (R Z2219 u108 108) u123 123),Z7759,(R (R Z2219 u108 108) u123 123),(R (R Z2219 u108 108) u123 123)⟩,(R u121 Z2931 121)⟩,⟨⟨(R u65 Z441 65),Z4308,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R u27 Z1372 27),Z7008,(R u27 Z1372 27),(R u27 Z1372 27)⟩,Z2418,Z3186⟩,⟨⟨(R Z643 u5 5),(R Z4660 u56 56),(R Z643 u5 5),(R Z643 u5 5)⟩,⟨(R (R (R Z1656 u80 80) u88 88) u94 94),Z7160,(R (R (R Z1656 u80 80) u88 88) u94 94),(R (R (R Z1656 u80 80) u88 88) u94 94)⟩,Z2585,Z3321⟩,⟨⟨(R u21 (R u1 Z836 1) 21),(R Z5399 u56 56),(R u21 (R u1 Z836 1) 21),(R u21 (R u1 Z836 1) 21)⟩,⟨(R (R u101 Z1904 101) u102 102),(R (R Z7363 u44 44) u108 108),(R (R u101 Z1904 101) u102 102),(R (R u101 Z1904 101) u102 102)⟩,(R u37 Z2708 37),Z3632⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3882,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R u21 Z1105 21),Z6846,(R u21 Z1105 21),(R u21 Z1105 21)⟩,⟨(R u101 Z2311 101),Z7790,(R u101 Z2311 101),(R u101 Z2311 101)⟩,(R u121 Z2973 121)⟩,⟨⟨Z497,Z4400,Z497,Z497⟩,⟨(R u27 Z1401 27),Z7039,(R u27 Z1401 27),(R u27 Z1401 27)⟩,(R u40 Z2449 40),(R Z3234 u59 59)⟩,⟨⟨(R u16 Z682 16),Z4732,(R u16 Z682 16),(R u16 Z682 16)⟩,⟨(R Z1760 u102 102),Z7209,(R Z1760 u102 102),(R Z1760 u102 102)⟩,Z2621,Z3382⟩,⟨⟨Z910,Z5544,Z910,Z910⟩,⟨(R u101 Z1999 101),Z7522,(R u101 Z1999 101),(R u101 Z1999 101)⟩,(R (R Z2774 u38 38) u56 56),Z3694⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3763,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨(R u27 Z945 27),(R Z5857 u56 56),(R u27 Z945 27),(R u27 Z945 27)⟩,⟨Z2124,(R (R (R (R Z7698 u30 30) u44 44) u94 94) u108 108),Z2124,Z2124⟩,(R Z2829 u56 56)⟩,⟨⟨(R u101 (R u65 Z238 65) 101),Z4160,(R u101 (R u65 Z238 65) 101),(R u101 (R u65 Z238 65) 101)⟩,⟨(R u21 Z1164 21),(R (R Z6910 u44 44) u108 108),(R u21 Z1164 21),(R u21 Z1164 21)⟩,⟨Z2356,Z7838,Z2356,Z2356⟩,(R (R Z3101 u108 108) u123 123)⟩,⟨⟨(R u91 Z550 91),Z4536,(R u91 Z550 91),(R u91 Z550 91)⟩,⟨(R (R (R Z1495 u85 85) u89 89) u94 94),(R (R Z7088 u44 44) u108 108),(R (R (R Z1495 u85 85) u89 89) u94 94),(R (R (R Z1495 u85 85) u89 89) u94 94)⟩,Z2547,Z3280⟩,⟨⟨(R u16 Z733 16),(R Z5174 u56 56),(R u16 Z733 16),(R u16 Z733 16)⟩,⟨(R u40 Z1825 40),(R (R Z7276 u44 44) u108 108),(R u40 Z1825 40),(R u40 Z1825 40)⟩,Z2663,Z3495⟩⟩,⟨⟨⟨Z35,Z3821,Z35,Z35⟩,⟨(R u24 Z1006 24),Z6760,(R u24 Z1006 24),(R u24 Z1006 24)⟩,⟨(R Z2166 u108 108),Z7736,(R Z2166 u108 108),(R Z2166 u108 108)⟩,Z2887⟩,⟨⟨(R u72 Z380 72),Z4244,(R u72 Z380 72),(R u72 Z380 72)⟩,⟨Z1307,Z6992,Z1307,Z1307⟩,Z2389,(R u121 Z3142 121)⟩,⟨⟨(R (R Z613 u80 80) u108 108),Z4600,(R (R Z613 u80 80) u108 108),(R (R Z613 u80 80) u108 108)⟩,⟨(R u91 Z1586 91),Z7134,(R u91 Z1586 91),(R u91 Z1586 91)⟩,Z2570,Z3306⟩,⟨⟨(R u16 Z783 16),(R Z5348 u56 56),(R u16 Z783 16),(R u16 Z783 16)⟩,⟨(R u37 Z1880 37),(R (R (R (R Z7346 u30 30) u44 44) u94 94) u108 108),(R u37 Z1880 37),(R u37 Z1880 37)⟩,Z2689,Z3569⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3862,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u21 Z1057 21),(R (R Z6829 u30 30) u94 94),(R u21 Z1057 21),(R u21 Z1057 21)⟩,⟨Z2276,Z7764,Z2276,Z2276⟩,(R u121 Z2940 121)⟩,⟨⟨Z459,Z4332,Z459,Z459⟩,⟨(R u91 Z1381 91),(R (R Z7019 u44 44) u108 108),(R u91 Z1381 91),(R u91 Z1381 91)⟩,Z2427,Z3196⟩,⟨⟨Z665,Z4676,Z665,Z665⟩,⟨(R u37 (R u1 Z1678 1) 37),Z7168,(R u37 (R u1 Z1678 1) 37),(R u37 (R u1 Z1678 1) 37)⟩,Z2589,Z3337⟩,⟨⟨(R u65 Z866 65),Z5405,(R u65 Z866 65),(R u65 Z866 65)⟩,⟨(R u40 (R u37 Z1961 37) 40),(R (R Z7379 u44 44) u108 108),(R u40 (R u37 Z1961 37) 40),(R u40 (R u37 Z1961 37) 40)⟩,(R u37 (R u21 Z2716 21) 37),Z3639⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4072,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1114,(R (R Z6865 u44 44) u108 108),Z1114,Z1114⟩,⟨(R u101 Z2320 101),(R (R Z7821 u44 44) u108 108),(R u101 Z2320 101),(R u101 Z2320 101)⟩,(R u121 Z2977 121)⟩,⟨⟨Z504,Z4428,Z504,Z504⟩,⟨(R u91 Z1421 91),Z7047,(R u91 Z1421 91),(R u91 Z1421 91)⟩,Z2464,Z3246⟩,⟨⟨Z702,Z5065,Z702,Z702⟩,⟨Z1765,(R (R Z7238 u30 30) u94 94),Z1765,Z1765⟩,Z2630,Z3390⟩,⟨⟨Z918,Z5735,Z918,Z918⟩,⟨(R u40 (R (R Z2033 u8 8) u38 38) 40),(R (R Z7532 u44 44) u108 108),(R u40 (R (R Z2033 u8 8) u38 38) 40),(R u40 (R (R Z2033 u8 8) u38 38) 40)⟩,(R (R Z2779 u38 38) u56 56),Z3713⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3780,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u91 Z973 91),Z6734,(R u91 Z973 91),(R u91 Z973 91)⟩,⟨Z2136,(R (R (R (R Z7712 u30 30) u44 44) u94 94) u108 108),Z2136,Z2136⟩,Z2837⟩,⟨⟨(R (R (R Z271 u5 5) u8 8) u38 38),Z4180,(R (R (R Z271 u5 5) u8 8) u38 38),(R (R (R Z271 u5 5) u8 8) u38 38)⟩,⟨(R (R Z1196 u85 85) u88 88),Z6922,(R (R Z1196 u85 85) u88 88),(R (R Z1196 u85 85) u88 88)⟩,⟨Z2367,Z7846,Z2367,Z2367⟩,(R u57 Z3106 57)⟩,⟨⟨(R u91 Z558 91),Z4552,(R u91 Z558 91),(R u91 Z558 91)⟩,⟨(R u27 Z1558 27),Z7092,(R u27 Z1558 27),(R u27 Z1558 27)⟩,Z2553,Z3293⟩,⟨⟨Z765,Z5178,Z765,Z765⟩,⟨Z1834,Z7285,Z1834,Z1834⟩,Z2674,Z3519⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3830,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1019,(R (R Z6768 u30 30) u94 94),Z1019,Z1019⟩,⟨Z2170,(R (R Z7750 u44 44) u108 108),Z2170,Z2170⟩,(R (R Z2909 u88 88) u104 104)⟩,⟨⟨(R (R (R (R u72 Z405 72) u80 80) u88 88) u104 104),Z4264,(R (R (R (R u72 Z405 72) u80 80) u88 88) u104 104),(R (R (R (R u72 Z405 72) u80 80) u88 88) u104 104)⟩,⟨Z1347,Z6997,Z1347,Z1347⟩,Z2403,Z3155⟩,⟨⟨Z618,Z4616,Z618,Z618⟩,⟨(R u91 Z1596 91),Z7140,(R u91 Z1596 91),(R u91 Z1596 91)⟩,Z2577,Z3310⟩,⟨⟨(R u16 Z793 16),Z5373,(R u16 Z793 16),(R u16 Z793 16)⟩,⟨(R u101 Z1895 101),Z7353,(R u101 Z1895 101),(R u101 Z1895 101)⟩,Z2693,Z3578⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3868,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u21 (R Z1067 u5 5) 21),(R (R Z6834 u30 30) u94 94),(R u21 (R Z1067 u5 5) 21),(R u21 (R Z1067 u5 5) 21)⟩,⟨(R u37 Z2285 37),(R (R Z7778 u44 44) u108 108),(R u37 Z2285 37),(R u37 Z2285 37)⟩,(R u57 Z2948 57)⟩,⟨⟨Z478,Z4348,Z478,Z478⟩,⟨(R (R u91 (R Z1393 u89 89) 91) u123 123),Z7023,(R (R u91 (R Z1393 u89 89) 91) u123 123),(R (R u91 (R Z1393 u89 89) 91) u123 123)⟩,Z2432,(R Z3207 u94 94)⟩,⟨⟨Z670,(R Z4696 u56 56),Z670,Z670⟩,⟨(R u101 (R u65 Z1704 65) 101),Z7178,(R u101 (R u65 Z1704 65) 101),(R u101 (R u65 Z1704 65) 101)⟩,Z2593,Z3353⟩,⟨⟨Z894,Z5415,Z894,Z894⟩,⟨(R u37 Z1971 37),Z7386,(R u37 Z1971 37),(R u37 Z1971 37)⟩,(R u101 Z2732 101),Z3661⟩⟩,⟨⟨⟨Z141,Z4096,Z141,Z141⟩,⟨(R (R Z1144 u85 85) u88 88),Z6870,(R (R Z1144 u85 85) u88 88),(R (R Z1144 u85 85) u88 88)⟩,⟨Z2332,(R (R Z7825 u44 44) u108 108),Z2332,Z2332⟩,(R u121 Z2981 121)⟩,⟨⟨Z509,Z4448,Z509,Z509⟩,⟨(R u91 Z1425 91),Z7051,(R u91 Z1425 91),(R u91 Z1425 91)⟩,(R (R (R Z2486 u80 80) u104 104) u108 108),(R Z3260 u123 123)⟩,⟨⟨(R (R Z718 u80 80) u94 94),Z5078,(R (R Z718 u80 80) u94 94),(R (R Z718 u80 80) u94 94)⟩,⟨Z1799,(R (R Z7244 u30 30) u94 94),Z1799,Z1799⟩,(R Z2642 u123 123),Z3420⟩,⟨⟨Z925,(R Z5749 u56 56),Z925,Z925⟩,⟨(R u57 Z2067 57),(R (R Z7547 u44 44) u108 108),(R u57 Z2067 57),(R u57 Z2067 57)⟩,Z2790,Z3721⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3743,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z931,(R Z5783 u56 56),Z931,Z931⟩,⟨(R u121 Z2100 121),Z7555,(R u121 Z2100 121),(R u121 Z2100 121)⟩,(R Z2802 u102 102)⟩,⟨⟨(R Z167 u8 8),Z4128,(R Z167 u8 8),(R Z167 u8 8)⟩,⟨(R u24 (R u21 Z1150 21) 24),Z6879,(R u24 (R u21 Z1150 21) 24),(R u24 (R u21 Z1150 21) 24)⟩,⟨Z2345,(R (R Z7830 u44 44) u108 108),Z2345,Z2345⟩,(R Z3074 u59 59)⟩,⟨⟨(R u27 Z522 27),Z4476,(R u27 Z522 27),(R u27 Z522 27)⟩,⟨(R u91 Z1430 91),Z7063,(R u91 Z1430 91),(R u91 Z1430 91)⟩,(R u121 Z2519 121),Z3267⟩,⟨⟨(R (R Z723 u80 80) u94 94),(R Z5123 u56 56),(R (R Z723 u80 80) u94 94),(R (R Z723 u80 80) u94 94)⟩,⟨Z1815,Z7253,Z1815,Z1815⟩,Z2650,Z3443⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3792,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z989,Z6748,Z989,Z989⟩,⟨Z2152,(R (R (R (R Z7717 u30 30) u44 44) u94 94) u108 108),Z2152,Z2152⟩,Z2853⟩,⟨⟨Z300,Z4212,Z300,Z300⟩,⟨(R u24 Z1203 24),(R (R Z6952 u44 44) u108 108),(R u24 Z1203 24),(R u24 Z1203 24)⟩,(R Z2377 u102 102),(R u57 Z3118 57)⟩,⟨⟨(R u16 Z576 16),Z4572,(R u16 Z576 16),(R u16 Z576 16)⟩,⟨(R u27 Z1566 27),(R (R Z7124 u30 30) u94 94),(R u27 Z1566 27),(R u27 Z1566 27)⟩,Z2559,Z3299⟩,⟨⟨(R Z772 u80 80),Z5190,(R Z772 u80 80),(R Z772 u80 80)⟩,⟨Z1860,(R (R Z7313 u44 44) u108 108),Z1860,Z1860⟩,Z2680,Z3546⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3840,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1035,(R (R Z6795 u30 30) u94 94),Z1035,Z1035⟩,⟨Z2211,Z7755,Z2211,Z2211⟩,(R u57 Z2924 57)⟩,⟨⟨(R u1 Z424 1),Z4292,(R u1 Z424 1),(R u1 Z424 1)⟩,⟨(R (R Z1358 u89 89) u94 94),Z7004,(R (R Z1358 u89 89) u94 94),(R (R Z1358 u89 89) u94 94)⟩,Z2414,(R Z3180 u30 30)⟩,⟨⟨(R Z639 u5 5),Z4648,(R Z639 u5 5),(R Z639 u5 5)⟩,⟨(R u24 (R u16 Z1626 16) 24),(R (R Z7156 u44 44) u108 108),(R u24 (R u16 Z1626 16) 24),(R u24 (R u16 Z1626 16) 24)⟩,Z2582,Z3315⟩,⟨⟨(R u16 (R Z802 u8 8) 16),Z5379,(R u16 (R Z802 u8 8) 16),(R u16 (R Z802 u8 8) 16)⟩,⟨(R u101 Z1901 101),Z7359,(R u101 Z1901 101),(R u101 Z1901 101)⟩,Z2700,Z3596⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3879,(R u1 Z99 1),(R u1 Z99 1)⟩,⟨(R u24 (R u21 Z1099 21) 24),Z6842,(R u24 (R u21 Z1099 21) 24),(R u24 (R u21 Z1099 21) 24)⟩,⟨(R u101 Z2304 101),Z7783,(R u101 Z2304 101),(R u101 Z2304 101)⟩,(R u57 Z2953 57)⟩,⟨⟨Z489,Z4380,Z489,Z489⟩,⟨(R u27 Z1398 27),Z7032,(R u27 Z1398 27),(R u27 Z1398 27)⟩,(R u16 Z2439 16),Z3219⟩,⟨⟨Z676,(R Z4720 u56 56),Z676,Z676⟩,⟨(R Z1735 u38 38),Z7205,(R Z1735 u38 38),(R Z1735 u38 38)⟩,Z2604,Z3376⟩,⟨⟨Z906,(R Z5505 u56 56),Z906,Z906⟩,⟨(R u101 Z1996 101),(R (R (R (R Z7515 u30 30) u44 44) u94 94) u108 108),(R u101 Z1996 101),(R u101 Z1996 101)⟩,Z2758,Z3690⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3754,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z935,Z5851,Z935,Z935⟩,⟨Z2112,(R (R Z7691 u30 30) u94 94),Z2112,Z2112⟩,Z2806⟩,⟨⟨Z191,Z4150,Z191,Z191⟩,⟨(R u24 Z1155 24),Z6897,(R u24 Z1155 24),(R u24 Z1155 24)⟩,⟨(R Z2353 u38 38),Z7835,(R Z2353 u38 38),(R Z2353 u38 38)⟩,Z3096⟩,⟨⟨(R u91 Z544 91),Z4524,(R u91 Z544 91),(R u91 Z544 91)⟩,⟨(R u21 Z1467 21),(R (R Z7084 u30 30) u94 94),(R u21 Z1467 21),(R u21 Z1467 21)⟩,Z2537,Z3274⟩,⟨⟨(R u16 Z728 16),(R Z5161 u56 56),(R u16 Z728 16),(R u16 Z728 16)⟩,⟨Z1821,(R (R Z7272 u44 44) u108 108),Z1821,Z1821⟩,Z2657,Z3472⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3813,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u24 Z1002 24),(R (R Z6757 u44 44) u108 108),(R u24 Z1002 24),(R u24 Z1002 24)⟩,⟨Z2163,(R (R Z7728 u30 30) u94 94),Z2163,Z2163⟩,Z2857⟩,⟨⟨(R u72 Z334 72),Z4228,(R u72 Z334 72),(R u72 Z334 72)⟩,⟨(R (R u24 (R Z1225 u8 8) 24) u56 56),(R (R Z6982 u30 30) u94 94),(R (R u24 (R Z1225 u8 8) 24) u56 56),(R (R u24 (R Z1225 u8 8) 24) u56 56)⟩,Z2382,(R u121 Z3136 121)⟩,⟨⟨Z593,Z4588,Z593,Z593⟩,⟨(R u91 Z1580 91),Z7131,(R u91 Z1580 91),(R u91 Z1580 91)⟩,Z2563,Z3303⟩,⟨⟨Z776,Z5261,Z776,Z776⟩,⟨(R (R Z1869 u104 104) u108 108),Z7318,(R (R Z1869 u104 104) u108 108),(R (R Z1869 u104 104) u108 108)⟩,Z2686,Z3564⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3859,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R Z1041 u88 88),Z6801,(R Z1041 u88 88),(R Z1041 u88 88)⟩,⟨(R (R Z2220 u108 108) u123 123),Z7760,(R (R Z2220 u108 108) u123 123),(R (R Z2220 u108 108) u123 123)⟩,(R u121 Z2932 121)⟩,⟨⟨(R u65 Z443 65),Z4316,(R u65 Z443 65),(R u65 Z443 65)⟩,⟨(R (R u27 (R Z1377 u25 25) 27) u59 59),(R (R Z7016 u44 44) u108 108),(R (R u27 (R Z1377 u25 25) 27) u59 59),(R (R u27 (R Z1377 u25 25) 27) u59 59)⟩,Z2420,Z3187⟩,⟨⟨Z647,Z4664,Z647,Z647⟩,⟨(R (R (R Z1658 u80 80) u88 88) u94 94),Z7161,(R (R (R Z1658 u80 80) u88 88) u94 94),(R (R (R Z1658 u80 80) u88 88) u94 94)⟩,Z2586,Z3322⟩,⟨⟨(R u21 (R u1 Z842 1) 21),Z5401,(R u21 (R u1 Z842 1) 21),(R u21 (R u1 Z842 1) 21)⟩,⟨Z1958,Z7366,Z1958,Z1958⟩,(R u37 (R u21 Z2710 21) 37),Z3633⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3883,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R u24 Z1107 24),(R (R Z6849 u44 44) u108 108),(R u24 Z1107 24),(R u24 Z1107 24)⟩,⟨(R u101 Z2313 101),(R (R Z7818 u44 44) u108 108),(R u101 Z2313 101),(R u101 Z2313 101)⟩,(R u121 Z2974 121)⟩,⟨⟨Z498,(R Z4408 u56 56),Z498,Z498⟩,⟨(R u27 Z1402 27),(R (R Z7042 u30 30) u94 94),(R u27 Z1402 27),(R u27 Z1402 27)⟩,(R u40 (R u16 Z2450 16) 40),Z3239⟩,⟨⟨(R u16 Z684 16),(R Z4917 u56 56),(R u16 Z684 16),(R u16 Z684 16)⟩,⟨(R Z1761 u102 102),Z7210,(R Z1761 u102 102),(R Z1761 u102 102)⟩,Z2623,Z3384⟩,⟨⟨Z913,(R Z5568 u56 56),Z913,Z913⟩,⟨(R u101 Z2000 101),(R (R Z7524 u44 44) u108 108),(R u101 Z2000 101),(R u101 Z2000 101)⟩,(R (R Z2776 u38 38) u56 56),Z3696⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3773,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u27 Z954 27),(R Z5865 u56 56),(R u27 Z954 27),(R u27 Z954 27)⟩,⟨Z2126,(R (R Z7699 u30 30) u94 94),Z2126,Z2126⟩,(R Z2830 u56 56)⟩,⟨⟨Z247,Z4164,Z247,Z247⟩,⟨Z1193,Z6913,Z1193,Z1193⟩,⟨Z2358,Z7839,Z2358,Z2358⟩,(R (R Z3102 u108 108) u123 123)⟩,⟨⟨(R u91 Z554 91),(R Z4540 u56 56),(R u91 Z554 91),(R u91 Z554 91)⟩,⟨(R (R Z1496 u89 89) u94 94),Z7089,(R (R Z1496 u89 89) u94 94),(R (R Z1496 u89 89) u94 94)⟩,Z2548,Z3283⟩,⟨⟨(R u16 Z734 16),Z5175,(R u16 Z734 16),(R u16 Z734 16)⟩,⟨Z1828,Z7279,Z1828,Z1828⟩,Z2667,Z3508⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3823,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u24 Z1008 24),Z6761,(R u24 Z1008 24),(R u24 Z1008 24)⟩,⟨(R Z2167 u108 108),Z7737,(R Z2167 u108 108),(R Z2167 u108 108)⟩,Z2890⟩,⟨⟨(R (R (R u72 Z401 72) u80 80) u104 104),Z4248,(R (R (R u72 Z401 72) u80 80) u104 104),(R (R (R u72 Z401 72) u80 80) u104 104)⟩,⟨(R (R Z1329 u25 25) u30 30),(R (R Z6994 u44 44) u108 108),(R (R Z1329 u25 25) u30 30),(R (R Z1329 u25 25) u30 30)⟩,Z2392,(R u121 Z3143 121)⟩,⟨⟨(R (R Z614 u80 80) u108 108),Z4604,(R (R Z614 u80 80) u108 108),(R (R Z614 u80 80) u108 108)⟩,⟨(R u91 Z1590 91),Z7135,(R u91 Z1590 91),(R u91 Z1590 91)⟩,Z2571,Z3307⟩,⟨⟨(R u16 Z787 16),Z5366,(R u16 Z787 16),(R u16 Z787 16)⟩,⟨(R u37 Z1885 37),(R (R Z7347 u30 30) u94 94),(R u37 Z1885 37),(R u37 Z1885 37)⟩,Z2690,Z3572⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3863,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u21 (R Z1063 u5 5) 21),(R (R Z6830 u30 30) u94 94),(R u21 (R Z1063 u5 5) 21),(R u21 (R Z1063 u5 5) 21)⟩,⟨(R u37 Z2278 37),Z7766,(R u37 Z2278 37),(R u37 Z2278 37)⟩,(R u121 Z2942 121)⟩,⟨⟨Z471,Z4336,Z471,Z471⟩,⟨(R u91 Z1387 91),(R (R Z7020 u44 44) u108 108),(R u91 Z1387 91),(R u91 Z1387 91)⟩,Z2429,Z3198⟩,⟨⟨Z666,(R Z4680 u56 56),Z666,Z666⟩,⟨(R u101 (R u65 Z1692 65) 101),Z7170,(R u101 (R u65 Z1692 65) 101),(R u101 (R u65 Z1692 65) 101)⟩,Z2590,Z3341⟩,⟨⟨(R u65 Z872 65),Z5409,(R u65 Z872 65),(R u65 Z872 65)⟩,⟨(R u40 (R u37 Z1962 37) 40),(R (R Z7380 u44 44) u108 108),(R u40 (R u37 Z1962 37) 40),(R u40 (R u37 Z1962 37) 40)⟩,(R u37 (R u21 Z2719 21) 37),Z3641⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4080,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1140,(R (R Z6866 u44 44) u108 108),Z1140,Z1140⟩,⟨(R u101 Z2322 101),(R (R Z7822 u44 44) u108 108),(R u101 Z2322 101),(R u101 Z2322 101)⟩,(R u121 Z2978 121)⟩,⟨⟨Z506,Z4432,Z506,Z506⟩,⟨(R u91 Z1422 91),Z7048,(R u91 Z1422 91),(R u91 Z1422 91)⟩,(R (R Z2482 u104 104) u108 108),Z3247⟩,⟨⟨Z704,Z5066,Z704,Z704⟩,⟨Z1773,(R (R Z7239 u30 30) u94 94),Z1773,Z1773⟩,Z2632,Z3412⟩,⟨⟨Z921,Z5736,Z921,Z921⟩,⟨(R (R u40 (R (R Z2034 u8 8) u38 38) 40) u56 56),Z7533,(R (R u40 (R (R Z2034 u8 8) u38 38) 40) u56 56),(R (R u40 (R (R Z2034 u8 8) u38 38) 40) u56 56)⟩,Z2781,Z3716⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3784,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u91 Z977 91),(R (R Z6737 u30 30) u94 94),(R u91 Z977 91),(R u91 Z977 91)⟩,⟨Z2137,(R (R (R (R Z7713 u30 30) u44 44) u94 94) u108 108),Z2137,Z2137⟩,Z2839⟩,⟨⟨(R (R Z272 u5 5) u38 38),Z4184,(R (R Z272 u5 5) u38 38),(R (R Z272 u5 5) u38 38)⟩,⟨(R (R Z1197 u85 85) u88 88),(R (R Z6925 u44 44) u108 108),(R (R Z1197 u85 85) u88 88),(R (R Z1197 u85 85) u88 88)⟩,⟨Z2368,Z7849,Z2368,Z2368⟩,(R u57 Z3110 57)⟩,⟨⟨Z560,Z4556,Z560,Z560⟩,⟨(R u27 Z1559 27),Z7093,(R u27 Z1559 27),(R u27 Z1559 27)⟩,Z2554,Z3294⟩,⟨⟨Z766,(R Z5179 u56 56),Z766,Z766⟩,⟨(R u40 Z1837 40),Z7288,(R u40 Z1837 40),(R u40 Z1837 40)⟩,Z2676,Z3521⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3833,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1025,Z6769,Z1025,Z1025⟩,⟨Z2181,(R (R Z7751 u44 44) u108 108),Z2181,Z2181⟩,(R (R Z2910 u88 88) u104 104)⟩,⟨⟨Z406,Z4272,Z406,Z406⟩,⟨Z1353,Z6999,Z1353,Z1353⟩,Z2404,Z3158⟩,⟨⟨Z621,Z4620,Z621,Z621⟩,⟨(R u91 Z1597 91),(R (R Z7152 u44 44) u108 108),(R u91 Z1597 91),(R u91 Z1597 91)⟩,Z2578,Z3311⟩,⟨⟨(R u16 Z796 16),Z5375,(R u16 Z796 16),(R u16 Z796 16)⟩,⟨(R u101 Z1896 101),(R (R Z7355 u44 44) u108 108),(R u101 Z1896 101),(R u101 Z1896 101)⟩,Z2695,Z3579⟩⟩,⟨⟨⟨Z88,Z3873,Z88,Z88⟩,⟨(R u21 (R Z1068 u5 5) 21),(R (R Z6835 u30 30) u94 94),(R u21 (R Z1068 u5 5) 21),(R u21 (R Z1068 u5 5) 21)⟩,⟨(R u37 Z2287 37),(R (R Z7779 u44 44) u108 108),(R u37 Z2287 37),(R u37 Z2287 37)⟩,(R u57 Z2949 57)⟩,⟨⟨Z480,(R Z4354 u56 56),Z480,Z480⟩,⟨Z1394,Z7025,Z1394,Z1394⟩,Z2433,(R Z3208 u94 94)⟩,⟨⟨Z671,Z4700,Z671,Z671⟩,⟨Z1712,Z7182,Z1712,Z1712⟩,Z2594,Z3359⟩,⟨⟨Z896,Z5417,Z896,Z896⟩,⟨(R u37 Z1972 37),Z7388,(R u37 Z1972 37),(R u37 Z1972 37)⟩,(R u101 Z2734 101),Z3663⟩⟩,⟨⟨⟨Z161,Z4100,Z161,Z161⟩,⟨(R (R (R Z1145 u85 85) u88 88) u94 94),Z6871,(R (R (R Z1145 u85 85) u88 88) u94 94),(R (R (R Z1145 u85 85) u88 88) u94 94)⟩,⟨Z2335,(R (R Z7826 u44 44) u108 108),Z2335,Z2335⟩,(R u121 Z2982 121)⟩,⟨⟨Z510,(R Z4456 u56 56),Z510,Z510⟩,⟨(R u91 Z1426 91),Z7054,(R u91 Z1426 91),(R u91 Z1426 91)⟩,(R (R (R Z2487 u80 80) u104 104) u108 108),(R Z3262 u123 123)⟩,⟨⟨(R Z719 u80 80),Z5082,(R Z719 u80 80),(R Z719 u80 80)⟩,⟨Z1811,(R (R Z7246 u30 30) u94 94),Z1811,Z1811⟩,(R Z2644 u123 123),Z3430⟩,⟨⟨Z926,Z5774,Z926,Z926⟩,⟨(R u57 Z2070 57),(R (R Z7548 u44 44) u108 108),(R u57 Z2070 57),(R u57 Z2070 57)⟩,Z2792,Z3722⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3746,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z932,(R Z5847 u56 56),Z932,Z932⟩,⟨(R u121 Z2102 121),Z7560,(R u121 Z2102 121),(R u121 Z2102 121)⟩,(R Z2803 u102 102)⟩,⟨⟨(R u72 Z184 72),Z4136,(R u72 Z184 72),(R u72 Z184 72)⟩,⟨(R u24 (R u21 Z1151 21) 24),Z6887,(R u24 (R u21 Z1151 21) 24),(R u24 (R u21 Z1151 21) 24)⟩,⟨Z2348,(R (R Z7832 u44 44) u108 108),Z2348,Z2348⟩,(R (R Z3075 u44 44) u59 59)⟩,⟨⟨(R u27 Z531 27),(R Z4500 u56 56),(R u27 Z531 27),(R u27 Z531 27)⟩,⟨Z1446,Z7064,Z1446,Z1446⟩,(R u121 Z2523 121),Z3268⟩,⟨⟨Z724,Z5141,Z724,Z724⟩,⟨Z1817,(R (R Z7258 u44 44) u108 108),Z1817,Z1817⟩,Z2651,Z3446⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3799,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u24 Z995 24),Z6750,(R u24 Z995 24),(R u24 Z995 24)⟩,⟨Z2160,(R (R Z7719 u30 30) u94 94),Z2160,Z2160⟩,Z2854⟩,⟨⟨(R (R Z322 u5 5) u8 8),Z4216,(R (R Z322 u5 5) u8 8),(R (R Z322 u5 5) u8 8)⟩,⟨(R u24 Z1206 24),Z6953,(R u24 Z1206 24),(R u24 Z1206 24)⟩,(R Z2379 u102 102),(R u57 Z3123 57)⟩,⟨⟨(R u16 Z577 16),(R Z4576 u56 56),(R u16 Z577 16),(R u16 Z577 16)⟩,⟨(R u27 Z1570 27),(R (R Z7126 u30 30) u94 94),(R u27 Z1570 27),(R u27 Z1570 27)⟩,Z2560,Z3300⟩,⟨⟨(R Z773 u80 80),Z5191,(R Z773 u80 80),(R Z773 u80 80)⟩,⟨(R (R Z1865 u104 104) u108 108),Z7314,(R (R Z1865 u104 104) u108 108),(R (R Z1865 u104 104) u108 108)⟩,Z2681,Z3550⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3841,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R Z1037 u88 88),Z6796,(R Z1037 u88 88),(R Z1037 u88 88)⟩,⟨Z2214,Z7756,Z2214,Z2214⟩,(R u57 Z2926 57)⟩,⟨⟨(R u65 Z434 65),(R Z4300 u56 56),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R u27 Z1363 27),Z7005,(R u27 Z1363 27),(R u27 Z1363 27)⟩,Z2415,(R Z3181 u30 30)⟩,⟨⟨(R Z640 u5 5),Z4652,(R Z640 u5 5),(R Z640 u5 5)⟩,⟨(R (R (R Z1653 u80 80) u88 88) u94 94),Z7158,(R (R (R Z1653 u80 80) u88 88) u94 94),(R (R (R Z1653 u80 80) u88 88) u94 94)⟩,Z2583,Z3316⟩,⟨⟨(R u16 (R Z803 u8 8) 16),Z5380,(R u16 (R Z803 u8 8) 16),(R u16 (R Z803 u8 8) 16)⟩,⟨(R u101 Z1902 101),Z7360,(R u101 Z1902 101),(R u101 Z1902 101)⟩,(R u37 Z2703 37),Z3613⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3880,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨(R u21 Z1101 21),Z6844,(R u21 Z1101 21),(R u21 Z1101 21)⟩,⟨(R u101 Z2307 101),Z7787,(R u101 Z2307 101),(R u101 Z2307 101)⟩,(R u57 Z2954 57)⟩,⟨⟨Z491,Z4384,Z491,Z491⟩,⟨(R u27 Z1399 27),Z7034,(R u27 Z1399 27),(R u27 Z1399 27)⟩,(R u40 Z2443 40),(R Z3232 u59 59)⟩,⟨⟨Z678,Z4724,Z678,Z678⟩,⟨(R Z1737 u38 38),Z7206,(R Z1737 u38 38),(R Z1737 u38 38)⟩,(R Z2616 u59 59),Z3378⟩,⟨⟨Z908,Z5535,Z908,Z908⟩,⟨(R u101 Z1997 101),(R (R Z7516 u30 30) u94 94),(R u101 Z1997 101),(R u101 Z1997 101)⟩,Z2762,Z3691⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3756,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z936,Z5852,Z936,Z936⟩,⟨Z2117,(R (R Z7693 u30 30) u94 94),Z2117,Z2117⟩,Z2824⟩,⟨⟨(R u101 (R u65 Z227 65) 101),Z4152,(R u101 (R u65 Z227 65) 101),(R u101 (R u65 Z227 65) 101)⟩,⟨(R u24 Z1157 24),Z6899,(R u24 Z1157 24),(R u24 Z1157 24)⟩,⟨(R Z2354 u38 38),Z7836,(R Z2354 u38 38),(R Z2354 u38 38)⟩,(R (R Z3099 u108 108) u123 123)⟩,⟨⟨(R u91 Z546 91),Z4528,(R u91 Z546 91),(R u91 Z546 91)⟩,⟨(R (R Z1470 u25 25) u30 30),Z7085,(R (R Z1470 u25 25) u30 30),(R (R Z1470 u25 25) u30 30)⟩,Z2541,Z3276⟩,⟨⟨(R u16 Z729 16),Z5165,(R u16 Z729 16),(R u16 Z729 16)⟩,⟨Z1822,(R (R Z7274 u44 44) u108 108),Z1822,Z1822⟩,Z2661,Z3475⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3816,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z1003,Z6758,Z1003,Z1003⟩,⟨(R Z2164 u108 108),(R (R Z7734 u44 44) u108 108),(R Z2164 u108 108),(R Z2164 u108 108)⟩,Z2858⟩,⟨⟨(R u72 Z335 72),Z4232,(R u72 Z335 72),(R u72 Z335 72)⟩,⟨(R (R u24 (R Z1226 u8 8) 24) u56 56),(R (R (R (R Z6985 u30 30) u44 44) u94 94) u108 108),(R (R u24 (R Z1226 u8 8) 24) u56 56),(R (R u24 (R Z1226 u8 8) 24) u56 56)⟩,Z2385,(R u121 Z3137 121)⟩,⟨⟨Z605,Z4592,Z605,Z605⟩,⟨(R u91 Z1584 91),Z7132,(R u91 Z1584 91),(R u91 Z1584 91)⟩,Z2565,Z3304⟩,⟨⟨(R u16 Z778 16),Z5317,(R u16 Z778 16),(R u16 Z778 16)⟩,⟨(R (R Z1870 u104 104) u108 108),(R (R Z7343 u30 30) u94 94),(R (R Z1870 u104 104) u108 108),(R (R Z1870 u104 104) u108 108)⟩,Z2687,Z3566⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3860,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u21 Z1046 21),Z6803,(R u21 Z1046 21),(R u21 Z1046 21)⟩,⟨(R (R Z2221 u108 108) u123 123),Z7761,(R (R Z2221 u108 108) u123 123),(R (R Z2221 u108 108) u123 123)⟩,(R u121 Z2933 121)⟩,⟨⟨(R u65 Z450 65),Z4320,(R u65 Z450 65),(R u65 Z450 65)⟩,⟨(R u91 Z1379 91),(R (R Z7017 u44 44) u108 108),(R u91 Z1379 91),(R u91 Z1379 91)⟩,Z2421,Z3192⟩,⟨⟨Z648,Z4668,Z648,Z648⟩,⟨(R u37 (R u1 Z1666 1) 37),Z7165,(R u37 (R u1 Z1666 1) 37),(R u37 (R u1 Z1666 1) 37)⟩,Z2587,Z3326⟩,⟨⟨(R u21 (R u1 Z849 1) 21),Z5403,(R u21 (R u1 Z849 1) 21),(R u21 (R u1 Z849 1) 21)⟩,⟨(R u40 (R u37 Z1959 37) 40),(R (R Z7377 u44 44) u108 108),(R u40 (R u37 Z1959 37) 40),(R u40 (R u37 Z1959 37) 40)⟩,(R u37 Z2712 37),Z3635⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3885,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R u24 Z1108 24),(R (R Z6863 u44 44) u108 108),(R u24 Z1108 24),(R u24 Z1108 24)⟩,⟨(R u101 Z2316 101),(R (R Z7819 u44 44) u108 108),(R u101 Z2316 101),(R u101 Z2316 101)⟩,(R u121 Z2975 121)⟩,⟨⟨Z500,Z4412,Z500,Z500⟩,⟨(R u27 Z1403 27),Z7043,(R u27 Z1403 27),(R u27 Z1403 27)⟩,(R u16 Z2451 16),Z3240⟩,⟨⟨(R u16 Z686 16),(R Z4948 u56 56),(R u16 Z686 16),(R u16 Z686 16)⟩,⟨Z1762,Z7212,Z1762,Z1762⟩,Z2626,Z3385⟩,⟨⟨Z914,Z5710,Z914,Z914⟩,⟨(R u40 Z2016 40),Z7525,(R u40 Z2016 40),(R u40 Z2016 40)⟩,(R (R Z2777 u38 38) u56 56),Z3708⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3775,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u91 Z967 91),(R Z5870 u56 56),(R u91 Z967 91),(R u91 Z967 91)⟩,⟨Z2134,(R (R Z7701 u30 30) u94 94),Z2134,Z2134⟩,(R Z2831 u56 56)⟩,⟨⟨(R (R (R Z269 u5 5) u8 8) u38 38),Z4168,(R (R (R Z269 u5 5) u8 8) u38 38),(R (R (R Z269 u5 5) u8 8) u38 38)⟩,⟨Z1194,Z6918,Z1194,Z1194⟩,⟨Z2361,Z7840,Z2361,Z2361⟩,(R (R Z3103 u108 108) u123 123)⟩,⟨⟨(R u91 Z555 91),Z4544,(R u91 Z555 91),(R u91 Z555 91)⟩,⟨Z1553,Z7090,Z1553,Z1553⟩,Z2551,Z3291⟩,⟨⟨Z761,Z5176,Z761,Z761⟩,⟨(R u40 Z1830 40),Z7280,(R u40 Z1830 40),(R u40 Z1830 40)⟩,(R Z2670 u56 56),Z3512⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3824,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1013,Z6762,Z1013,Z1013⟩,⟨Z2168,(R (R Z7748 u44 44) u108 108),Z2168,Z2168⟩,Z2896⟩,⟨⟨(R (R (R (R u72 Z403 72) u80 80) u88 88) u104 104),Z4252,(R (R (R (R u72 Z403 72) u80 80) u88 88) u104 104),(R (R (R (R u72 Z403 72) u80 80) u88 88) u104 104)⟩,⟨(R (R Z1330 u25 25) u30 30),Z6995,(R (R Z1330 u25 25) u30 30),(R (R Z1330 u25 25) u30 30)⟩,Z2394,(R u121 Z3144 121)⟩,⟨⟨(R (R Z616 u80 80) u108 108),(R Z4608 u56 56),(R (R Z616 u80 80) u108 108),(R (R Z616 u80 80) u108 108)⟩,⟨(R u91 Z1591 91),(R (R Z7138 u44 44) u108 108),(R u91 Z1591 91),(R u91 Z1591 91)⟩,Z2573,Z3308⟩,⟨⟨(R u16 Z789 16),Z5370,(R u16 Z789 16),(R u16 Z789 16)⟩,⟨(R (R u37 (R Z1888 u5 5) 37) u38 38),(R (R Z7349 u30 30) u94 94),(R (R u37 (R Z1888 u5 5) 37) u38 38),(R (R u37 (R Z1888 u5 5) 37) u38 38)⟩,Z2691,Z3574⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3864,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u21 (R Z1065 u5 5) 21),(R (R (R (R Z6832 u30 30) u44 44) u94 94) u108 108),(R u21 (R Z1065 u5 5) 21),(R u21 (R Z1065 u5 5) 21)⟩,⟨(R u37 Z2281 37),(R (R Z7776 u44 44) u108 108),(R u37 Z2281 37),(R u37 Z2281 37)⟩,(R (R u121 (R Z2945 u89 89) 121) u123 123)⟩,⟨⟨Z472,Z4340,Z472,Z472⟩,⟨(R u91 Z1388 91),(R (R Z7021 u44 44) u108 108),(R u91 Z1388 91),(R u91 Z1388 91)⟩,Z2430,Z3201⟩,⟨⟨Z668,Z4684,Z668,Z668⟩,⟨(R u101 (R u65 Z1698 65) 101),Z7174,(R u101 (R u65 Z1698 65) 101),(R u101 (R u65 Z1698 65) 101)⟩,Z2591,Z3351⟩,⟨⟨(R (R Z878 u85 85) u89 89),(R Z5412 u56 56),(R (R Z878 u85 85) u89 89),(R (R Z878 u85 85) u89 89)⟩,⟨(R u37 Z1969 37),(R (R Z7381 u44 44) u108 108),(R u37 Z1969 37),(R u37 Z1969 37)⟩,(R u37 (R u21 Z2720 21) 37),Z3642⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4084,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R (R (R Z1142 u85 85) u88 88) u94 94),(R (R Z6867 u44 44) u108 108),(R (R (R Z1142 u85 85) u88 88) u94 94),(R (R (R Z1142 u85 85) u88 88) u94 94)⟩,⟨Z2325,(R (R Z7823 u44 44) u108 108),Z2325,Z2325⟩,(R u121 Z2979 121)⟩,⟨⟨Z507,Z4436,Z507,Z507⟩,⟨(R u91 Z1423 91),Z7049,(R u91 Z1423 91),(R u91 Z1423 91)⟩,(R (R (R Z2483 u80 80) u104 104) u108 108),(R Z3258 u123 123)⟩,⟨⟨Z706,Z5072,Z706,Z706⟩,⟨Z1787,(R (R (R (R Z7241 u30 30) u44 44) u94 94) u108 108),Z1787,Z1787⟩,Z2639,Z3413⟩,⟨⟨Z922,Z5737,Z922,Z922⟩,⟨(R (R u40 (R (R Z2035 u8 8) u38 38) 40) u56 56),Z7537,(R (R u40 (R (R Z2035 u8 8) u38 38) 40) u56 56),(R (R u40 (R (R Z2035 u8 8) u38 38) 40) u56 56)⟩,Z2783,Z3718⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3786,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u91 Z979 91),(R (R Z6741 u44 44) u108 108),(R u91 Z979 91),(R u91 Z979 91)⟩,⟨(R Z2140 u44 44),(R (R (R (R Z7714 u30 30) u44 44) u94 94) u108 108),(R Z2140 u44 44),(R Z2140 u44 44)⟩,Z2840⟩,⟨⟨(R u72 Z285 72),Z4192,(R u72 Z285 72),(R u72 Z285 72)⟩,⟨(R (R Z1198 u85 85) u88 88),(R (R Z6948 u30 30) u94 94),(R (R Z1198 u85 85) u88 88),(R (R Z1198 u85 85) u88 88)⟩,Z2371,(R u57 Z3111 57)⟩,⟨⟨Z565,Z4560,Z565,Z565⟩,⟨(R u27 Z1560 27),(R (R Z7118 u30 30) u94 94),(R u27 Z1560 27),(R u27 Z1560 27)⟩,Z2555,Z3295⟩,⟨⟨Z768,(R Z5183 u56 56),Z768,Z768⟩,⟨Z1847,(R (R Z7309 u30 30) u94 94),Z1847,Z1847⟩,Z2677,Z3524⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3835,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1029,(R (R Z6772 u44 44) u108 108),Z1029,Z1029⟩,⟨(R (R Z2193 u44 44) u59 59),(R (R Z7752 u44 44) u108 108),(R (R Z2193 u44 44) u59 59),(R (R Z2193 u44 44) u59 59)⟩,(R (R Z2911 u88 88) u104 104)⟩,⟨⟨(R u1 Z411 1),Z4276,(R u1 Z411 1),(R u1 Z411 1)⟩,⟨(R (R Z1355 u89 89) u94 94),Z7000,(R (R Z1355 u89 89) u94 94),(R (R Z1355 u89 89) u94 94)⟩,Z2406,Z3166⟩,⟨⟨Z628,Z4624,Z628,Z628⟩,⟨(R u91 Z1598 91),(R (R Z7153 u44 44) u108 108),(R u91 Z1598 91),(R u91 Z1598 91)⟩,Z2579,Z3312⟩,⟨⟨(R u16 (R Z798 u8 8) 16),Z5376,(R u16 (R Z798 u8 8) 16),(R u16 (R Z798 u8 8) 16)⟩,⟨(R u101 Z1897 101),Z7356,(R u101 Z1897 101),(R u101 Z1897 101)⟩,Z2696,Z3589⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3874,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z1095,(R (R Z6837 u30 30) u94 94),Z1095,Z1095⟩,⟨(R u37 Z2290 37),(R (R Z7780 u44 44) u108 108),(R u37 Z2290 37),(R u37 Z2290 37)⟩,(R u57 Z2950 57)⟩,⟨⟨Z481,(R Z4356 u56 56),Z481,Z481⟩,⟨(R u27 Z1395 27),Z7028,(R u27 Z1395 27),(R u27 Z1395 27)⟩,Z2434,(R Z3209 u94 94)⟩,⟨⟨(R u16 Z672 16),Z4704,(R u16 Z672 16),(R u16 Z672 16)⟩,⟨Z1726,Z7185,Z1726,Z1726⟩,Z2597,Z3372⟩,⟨⟨Z898,Z5466,Z898,Z898⟩,⟨(R u37 Z1973 37),Z7393,(R u37 Z1973 37),(R u37 Z1973 37)⟩,(R u101 Z2738 101),Z3668⟩⟩,⟨⟨⟨(R Z163 u8 8),(R Z4108 u56 56),(R Z163 u8 8),(R Z163 u8 8)⟩,⟨(R (R Z1147 u88 88) u94 94),Z6872,(R (R Z1147 u88 88) u94 94),(R (R Z1147 u88 88) u94 94)⟩,⟨Z2339,(R (R Z7827 u44 44) u108 108),Z2339,Z2339⟩,Z2998⟩,⟨⟨Z511,Z4464,Z511,Z511⟩,⟨(R u91 Z1427 91),(R (R Z7057 u30 30) u94 94),(R u91 Z1427 91),(R u91 Z1427 91)⟩,(R u57 Z2490 57),(R Z3263 u123 123)⟩,⟨⟨(R (R Z720 u80 80) u94 94),Z5083,(R (R Z720 u80 80) u94 94),(R (R Z720 u80 80) u94 94)⟩,⟨Z1812,(R (R Z7250 u44 44) u108 108),Z1812,Z1812⟩,(R Z2646 u123 123),Z3437⟩,⟨⟨Z927,(R Z5775 u56 56),Z927,Z927⟩,⟨(R u57 Z2076 57),(R (R Z7549 u44 44) u108 108),(R u57 Z2076 57),(R u57 Z2076 57)⟩,Z2794,Z3724⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p25213 ok25213)
