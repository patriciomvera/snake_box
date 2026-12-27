import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H1_R1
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
private def s16209 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 1153042459476590600) (lf 57349) (lf 57349)) (lf 855787295844221082) (lf 16040960235) (lf 109961766223900)) (node (node (lf 29139004497941) (lf 693635711039127572) (lf 29139004497941) (lf 29139004497941)) (lf 8486430125394151096454) (lf 974935) (lf 1135006073687605300)) (node (node (lf 1302681) (lf 11006410788) (lf 1302681) (lf 1302681)) (lf 118211661586583) (lf 70927023611969) (lf 120958292295688)) (node (node (lf 15839109284) (lf 8191345269503022563398) (lf 15839109284) (lf 15839109284)) (lf 70925010329681) (lf 3227973) (lf 135805524607056))) (node (node (node (lf 1335443) (lf 10334978060) (lf 1335443) (lf 1335443)) (lf 106115557187765) (lf 1135037413930401964) (lf 837768490630152220)) (node (node (lf 954862087250813060) (lf 891794095449096212) (lf 954862087250813060) (lf 954862087250813060)) (lf 1794255) (lf 8389615675) (lf 1144050656337707128)) (node (node (lf 10773132748219717271556) (lf 1044938474622844988) (lf 10773132748219717271556) (lf 10773132748219717271556)) (lf 14967070875) (lf 3162371) (lf 122053777408012)) (node (node (lf 1466531) (lf 15972810832) (lf 1466531) (lf 1466531)) (lf 55531981545509) (lf 3359063) (lf 103358119641096))) (node (node (node (lf 1543577607) (lf 129749620391948) (lf 1543577607) (lf 1543577607)) (lf 17114341567) (lf 1144045712428351662) (lf 116561655005212)) (node (node (lf 10404369013426501156891) (lf 9445723839029763080212) (lf 10404369013426501156891) (lf 10404369013426501156891)) (lf 16040845519) (lf 114852675792889672658419772) (lf 139650862661696)) (node (node (lf 8412490009117514285188) (lf 999907975236206660) (lf 8412490009117514285188) (lf 8412490009117514285188)) (lf 139103322218709) (lf 3227925) (lf 12013142084)) (node (node (lf 1515671) (lf 130856648556636) (lf 1515671) (lf 1515671)) (lf 1892455) (lf 3195245) (lf 1153006175592333320))) (node (node (node (lf 147336437276676) (lf 130849266335756) (lf 147336437276676) (lf 147336437276676)) (lf 17248559289) (lf 8389599349) (lf 1135043453861691420)) (node (node (lf 51131384569877) (lf 990876586591518746) (lf 51131384569877) (lf 51131384569877)) (lf 1744981) (lf 115457138711704186634616894) (lf 139653010145376)) (node (node (lf 57727112224777) (lf 1153042459476590660) (lf 57727112224777) (lf 57727112224777)) (lf 105785658228184424664121374) (lf 3244337) (lf 1112516664597741638)) (node (lf 12416622761) (lf 66527500754985) (lf 3187075) (lf 1062958370958917640)))) (node (node (node (node (lf 155655) (lf 693635708220506124) (lf 155655) (lf 155655)) (lf 35738222026805) (lf 16846282987) (lf 1144001175226662940)) (node (node (lf 83417800140907063963435012) (lf 8559982885914686996500) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (lf 15570903238) (lf 2023639) (lf 109964049088576)) (node (node (lf 1581209) (lf 1062939679261327396) (lf 1581209) (lf 1581209)) (lf 1794139) (lf 70926620958785) (lf 98416222961676)) (node (node (lf 16040452263) (lf 9445723866517553774662) (lf 16040452263) (lf 16040452263)) (lf 15101321437) (lf 3162439) (lf 15570722920))) (node (node (node (lf 872488965) (lf 90165322481676) (lf 872488965) (lf 872488965)) (lf 9298023808194401697964) (lf 13503584176538450182222) (lf 12080021532)) (node (node (lf 10268893331) (lf 990873288056635412) (lf 10268893331) (lf 10268893331)) (lf 1053962173398220994) (lf 16980599003) (lf 13423247412)) (node (node (lf 125905692565667) (lf 8560181066288524214332) (lf 125905692565667) (lf 125905692565667)) (lf 1810525) (lf 3547567) (lf 130853897093132)) (node (node (lf 93091568025198314593337364) (lf 1062970465587003472) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (lf 64328745918533) (lf 3342685) (lf 120952453169160))) (node (node (node (lf 1368199) (lf 13288128524) (lf 1368199) (lf 1368199)) (lf 12819226783) (lf 2007267) (lf 138551887888412)) (node (node (lf 119857371898002) (lf 7305757414586021543962) (lf 119857371898002) (lf 119857371898002)) (lf 184724396580942) (lf 139105067180221) (lf 15034024032)) (node (node (lf 6912548903) (lf 655428) (lf 6912548903) (lf 6912548903)) (lf 1135030266232520916) (lf 3162395) (lf 122053777408068)) (node (node (lf 1466519) (lf 130856782774366) (lf 1466519) (lf 1466519)) (lf 131407277777123) (lf 3342701) (lf 12616957960))) (node (node (node (lf 1204243) (lf 15570108428) (lf 1204243) (lf 1204243)) (lf 1630403) (lf 16980582645) (lf 11544100904)) (node (node (lf 1288081174635470870) (lf 1153006175592775706) (lf 1288081174635470870) (lf 1288081174635470870)) (lf 51132995510293) (lf 141304358756543) (lf 138555109113976)) (node (node (lf 128105521160357) (lf 13288210502) (lf 128105521160357) (lf 128105521160357)) (lf 140202833862871) (lf 3522869) (lf 974928)) (node (lf 16711688377) (lf 128108608430249) (lf 3359103) (lf 120952453726216)))) (node (node (node (node (lf 548899) (lf 9932275724) (lf 548899) (lf 548899)) (lf 68723570860085) (lf 139104127639781) (lf 11274616860)) (node (node (lf 117108257235091) (lf 8117414150532183326740) (lf 117108257235091) (lf 117108257235091)) (lf 647235) (lf 136905641238713) (lf 116561655726164)) (node (node (lf 123158188507288) (lf 122056797306916) (lf 123158188507288) (lf 123158188507288)) (lf 8255168603) (lf 141304358969537) (lf 108863664209932)) (node (node (lf 20401471528) (lf 9445732873716808532038) (lf 20401471528) (lf 20401471528)) (lf 6913040483) (lf 3195211) (lf 17181335680))) (node (node (node (lf 1409392645) (lf 12616957964) (lf 1409392645) (lf 1409392645)) (lf 1135012671898681516) (lf 140203773485231) (lf 109963645501468)) (node (node (lf 1253401) (lf 1071938082557263892) (lf 1253401) (lf 1253401)) (lf 6376005711) (lf 17114816699) (lf 8265105217603160948794)) (node (node (lf 125905692598437) (lf 127555966140476) (lf 125905692598437) (lf 125905692598437)) (lf 68725987057693) (lf 3227913) (lf 1112516661242298388)) (node (node (lf 101716973625493) (lf 1062971565098647632) (lf 101716973625493) (lf 101716973625493)) (lf 130307766132963) (lf 3514795) (lf 891794094777597960))) (node (node (node (lf 9740061028098481635332) (lf 1062958370958917644) (lf 9740061028098481635332) (lf 9740061028098481635332)) (lf 4362592317) (lf 2023603) (lf 1144031961552699420)) (node (node (lf 15944730714125) (lf 84667764604954) (lf 15944730714125) (lf 15944730714125)) (lf 5839167571) (lf 141304224522429) (lf 15302459492)) (node (node (lf 15503515811) (lf 140746078945348) (lf 15503515811) (lf 15503515811)) (lf 69825498701911) (lf 3490079) (lf 108863664291910)) (node (node (lf 1515577) (lf 140753058660456) (lf 1515577) (lf 1515577)) (lf 131407143297191) (lf 3482023) (lf 557064))) (node (node (node (lf 10403094675) (lf 999920069864292364) (lf 10403094675) (lf 10403094675)) (lf 1459221259480481796) (lf 16980549861) (lf 13423149096)) (node (node (lf 1302679) (lf 140747824168986) (lf 1302679) (lf 1302679)) (lf 120960574963860) (lf 9445881521099734106302) (lf 16575987720)) (node (node (lf 127555698237604) (lf 1062958370958999622) (lf 127555698237604) (lf 127555698237604)) (lf 8265145767599913156766) (lf 3522871) (lf 122057803939920)) (node (lf 9150449853405299277976) (lf 1117020815994978472) (lf 864774695634042904) (lf 130849266335752)))) (node (node (node (node (lf 1335429) (lf 846761396367736844) (lf 1335429) (lf 1335429)) (lf 68723839311901) (lf 139104127393965) (lf 105564659515420)) (node (node (lf 954846693886673028) (lf 990873288056537108) (lf 954846693886673028) (lf 954846693886673028)) (lf 1486246157188972610) (lf 1153058410315284664) (lf 963886880033259604)) (node (node (lf 11208532131) (lf 140748495257636) (lf 11208532131) (lf 11208532131)) (lf 16846135515) (lf 1157564759124410560) (lf 1466380)) (node (node (lf 483379) (lf 14764703824) (lf 483379) (lf 483379)) (lf 15504007331) (lf 3244369) (lf 1112519965414375528))) (node (node (node (lf 4630814725) (lf 557068) (lf 4630814725) (lf 4630814725)) (lf 8523358271) (lf 1144045712696983758) (lf 954868679756480540)) (node (node (lf 12416393365) (lf 127553281785876) (lf 12416393365) (lf 12416393365)) (lf 7449862223) (lf 70926889492573) (lf 123158187999296)) (node (node (lf 125905692565637) (lf 8781641074365243818044) (lf 125905692565637) (lf 125905692565637)) (lf 12839492374438441861148) (lf 3244301) (lf 1071955128611618852)) (node (node (lf 93696104730989123072213014) (lf 1153051255569743952) (lf 93696104730989123072213014) (lf 93696104730989123072213014)) (lf 130307766132901) (lf 3408231) (lf 84667764260872))) (node (node (node (lf 1188972293469052932) (lf 120952453726220) (lf 1188972293469052932) (lf 1188972293469052932)) (lf 12953575613) (lf 1859795) (lf 15435874332)) (node (node (lf 51129237069837) (lf 8117459189826991996954) (lf 51129237069837) (lf 51129237069837)) (lf 14698602707) (lf 9445872513900345000124) (lf 17047289982)) (node (node (lf 1384489) (lf 15838576708) (lf 1384489) (lf 1384489)) (lf 52232909938719) (lf 3195179) (lf 13288529990)) (node (node (lf 4362543129) (lf 9445777921807710224476) (lf 4362543129) (lf 4362543129)) (lf 9076870067985174806694) (lf 3539315) (lf 13288128520))) (node (node (node (lf 14161240211) (lf 1071978764487606284) (lf 14161240211) (lf 14161240211)) (lf 12027736546106338197510) (lf 16443416757) (lf 126455112319016)) (node (node (lf 14966841503) (lf 8560289133987883630618) (lf 14966841503) (lf 14966841503)) (lf 52232641372183) (lf 70927023841401) (lf 108863664209928)) (node (node (lf 163834346553390) (lf 122059079008326) (lf 163834346553390) (lf 163834346553390)) (lf 9371950412022486253726) (lf 3522881) (lf 135805256138832)) (node (lf 4228341787) (lf 7449960547) (lf 7084360455804573614104) (lf 15838576648))))) (node (node (node (node (node (lf 155653) (lf 1044957166320730120) (lf 155653) (lf 155653)) (lf 1126004373065261234) (lf 15906726115) (lf 963857187447488540)) (node (node (lf 46731190542357) (lf 693635711844433940) (lf 46731190542357) (lf 46731190542357)) (lf 8486466157489704943750) (lf 2040055) (lf 864793394579767354)) (node (node (lf 1581215) (lf 108862657576996) (lf 1581215) (lf 1581215)) (lf 122609976533143) (lf 70926889590881) (lf 122057803939848)) (node (node (lf 15839232173) (lf 8560280150977884684358) (lf 15839232173) (lf 15839232173)) (lf 70925010313297) (lf 3260741) (lf 130849266335795))) (node (node (node (lf 1597587) (lf 990876586591076364) (lf 1597587) (lf 1597587)) (lf 139100906021045) (lf 9298226494919463764140) (lf 864790088797028380)) (node (node (lf 2080579607) (lf 8560181044298291658772) (lf 2080579607) (lf 2080579607)) (lf 1925327) (lf 8523833435) (lf 1144052855360962684)) (node (node (lf 10773348921001831055364) (lf 108864268189756) (lf 10773348921001831055364) (lf 10773348921001831055364)) (lf 14698569883) (lf 3252619) (lf 135804584968204)) (node (node (lf 1466515) (lf 17180917840) (lf 1466515) (lf 1466515)) (lf 64328745951333) (lf 3408215) (lf 108856348868616))) (node (node (node (lf 2617319431) (lf 130849266237452) (lf 2617319431) (lf 2617319431)) (lf 12819325103) (lf 9372022478413690945710) (lf 123158724870172)) (node (node (lf 10404369013426366930962) (lf 8560289130689348747284) (lf 10404369013426366930962) (lf 10404369013426366930962)) (lf 1827023) (lf 114852675792889672658288700) (lf 1008922878186094676)) (node (node (lf 8412526037914533249156) (lf 1044943972181000260) (lf 8412526037914533249156) (lf 8412526037914533249156)) (lf 139103322218701) (lf 3375385) (lf 16576544836)) (node (node (lf 2023609) (lf 140752253354076) (lf 2023609) (lf 2023609)) (lf 61029942616135) (lf 3244397) (lf 90165322481672))) (node (node (node (lf 1433735) (lf 140746078945292) (lf 1433735) (lf 1433735)) (lf 1153027620231151800) (lf 8121131061) (lf 8264898036627138740254)) (node (node (lf 51131384569869) (lf 999883785980477466) (lf 51131384569869) (lf 51131384569869)) (lf 51132995625029) (lf 141304358985967) (lf 126459138850916)) (node (node (lf 3825541129) (lf 1044957166320730180) (lf 3825541129) (lf 3825541129)) (lf 105785658228184424395685918) (lf 3309873) (lf 1153057307581481030)) (node (lf 12416622745) (lf 66527500738601) (lf 3219847) (lf 1071965570347876360)))) (node (node (node (node (lf 286727) (lf 846758097832804364) (lf 286727) (lf 286727)) (lf 35738222026781) (lf 1941613) (lf 810740295393411100)) (node (node (lf 83418980732527781374738436) (lf 9445426601454356086804) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (lf 15570903238) (lf 113643749955258445950943288) (lf 1116998272247857216)) (node (node (lf 1843353) (lf 1071946878650286116) (lf 1843353) (lf 1843353)) (lf 6376104027) (lf 141304359002361) (lf 98416625664012)) (node (node (lf 16040583343) (lf 8560289158177139441734) (lf 16040583343) (lf 16040583343)) (lf 17248821471) (lf 3211591) (lf 15839158380))) (node (node (node (lf 1409359877) (lf 11006148620) (lf 1409359877) (lf 1409359877)) (lf 1135012671898730676) (lf 13503516619794991923246) (lf 1116991671687872540)) (node (node (lf 14429659287) (lf 999880487445594132) (lf 14429659287) (lf 14429659287)) (lf 15906611405) (lf 16980598971) (lf 1135017069340753972)) (node (node (lf 125906229436579) (lf 12617121852) (lf 125906229436579) (lf 125906229436579)) (lf 53332555817045) (lf 3383707) (lf 98416223453204)) (node (node (lf 93091568007182266614972436) (lf 1071977664975962192) (lf 93091568007182266614972436) (lf 93091568007182266614972436)) (lf 59930162274341) (lf 3162463) (lf 122052099014664))) (node (node (node (lf 1630343) (lf 990900775847247884) (lf 1630343) (lf 1630343)) (lf 17114325167) (lf 2007251) (lf 139651399532572)) (node (node (lf 119859250970779) (lf 103364428267546) (lf 119859250970779) (lf 119859250970779)) (lf 22549241934) (lf 141304224719085) (lf 1117015866312949856)) (node (node (lf 6912598055) (lf 120952453726276) (lf 6912598055) (lf 6912598055)) (lf 1135030266232520908) (lf 3195163) (lf 127555362160708)) (node (node (lf 1564839) (lf 140752387571806) (lf 1564839) (lf 1564839)) (lf 131407277777095) (lf 3211631) (lf 990895278289027080))) (node (node (node (lf 1812111379) (lf 15838576652) (lf 1812111379) (lf 1812111379)) (lf 1728707) (lf 16712114405) (lf 8264925063722461151272)) (node (node (lf 10671579287) (lf 120956614574106) (lf 10671579287) (lf 10671579287)) (lf 12544308438262509879316) (lf 140204578824415) (lf 139654620758136)) (node (node (lf 101166412513444) (lf 990900775847329862) (lf 101166412513444) (lf 101166412513444)) (lf 140202833862863) (lf 3359031) (lf 2023504)) (node (lf 12416524441) (lf 1117020816129425608) (lf 3383707) (lf 122052099571720)))) (node (node (node (node (lf 9518817198302440767492) (lf 990873288056143884) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 68723570860061) (lf 139104127590605) (lf 1134999473395925020)) (node (node (lf 117110136283283) (lf 8560136008302017871892) (lf 117110136283283) (lf 117110136283283)) (lf 745551) (lf 141303956185273) (lf 123158725492832)) (node (node (lf 1335331) (lf 127554355527716) (lf 1335331) (lf 1335331)) (lf 6376087579) (lf 141304224751841) (lf 135802974158860)) (node (node (lf 20401618990) (lf 9445777909713082318918) (lf 20401618990) (lf 20401618990)) (lf 7181475939) (lf 3342667) (lf 17180917879))) (node (node (node (lf 2483134469) (lf 990895278289027084) (lf 2483134469) (lf 2483134469)) (lf 4362592315) (lf 140203773452495) (lf 12482723868)) (node (node (lf 31337759285257) (lf 1153002877057892372) (lf 31337759285257) (lf 31337759285257)) (lf 7449747535) (lf 9372081034554964132026) (lf 9371954898024021098554)) (node (node (lf 125905424130181) (lf 130854501072956) (lf 125905424130181) (lf 125905424130181)) (lf 68725718556701) (lf 3326217) (lf 891811143516471332)) (node (node (lf 103915996881045) (lf 1071978764487606352) (lf 103915996881045) (lf 103915996881045)) (lf 128108474425509) (lf 3391845) (lf 81369229328392))) (node (node (node (lf 1188963496369373188) (lf 1071965570347876364) (lf 1188963496369373188) (lf 1188963496369373188)) (lf 4362575929) (lf 2056419) (lf 15033171996)) (node (node (lf 33537051025429) (lf 10335322138) (lf 33537051025429) (lf 33537051025429)) (lf 6107603027) (lf 139104664527069) (lf 15436677222)) (node (node (lf 15503581351) (lf 14764703812) (lf 15503581351) (lf 15503581351)) (lf 53332690001951) (lf 3227941) (lf 108859637760070)) (node (node (lf 3825639449) (lf 130857722298476) (lf 3825639449) (lf 3825639449)) (lf 9076870068535266394310) (lf 3359091) (lf 122052099473416))) (node (node (node (lf 14161191059) (lf 1044956066809085964) (lf 14161191059) (lf 14161191059)) (lf 11953940565910645915652) (lf 16980549845) (lf 8412724196293774934056)) (node (node (lf 14966579351) (lf 8191345245313766752282) (lf 14966579351) (lf 14966579351)) (lf 1098999269653364884) (lf 9445881521099733975230) (lf 98416222961672)) (node (node (lf 7181131823) (lf 1071965570347958342) (lf 7181131823) (lf 7181131823)) (lf 9371954918371161194654) (lf 3277117) (lf 122053777408080)) (node (lf 1531963) (lf 7449976939) (lf 109961363554328) (lf 140746078945288)))) (node (node (node (node (lf 1597573) (lf 84666958954508) (lf 1597573) (lf 1597573)) (lf 68723570810909) (lf 1135037413930598604) (lf 13423181852)) (node (node (lf 954862087250813074) (lf 1044916484390289428) (lf 954862087250813074) (lf 954862087250813074)) (lf 1695949) (lf 1121531563521933496) (lf 15033794656)) (node (node (lf 15235063971) (lf 891816085010546748) (lf 15235063971) (lf 15235063971)) (lf 14832853147) (lf 1157564759124213952) (lf 974860)) (node (node (lf 417827) (lf 14898937936) (lf 417827) (lf 417827)) (lf 8634112179769926238370) (lf 3293521) (lf 81365202731016))) (node (node (node (lf 11074183301) (lf 120952453627916) (lf 11074183301) (lf 11074183301)) (lf 8523341855) (lf 1144045712696983726) (lf 12885426204)) (node (node (lf 101165338640532) (lf 130851816718356) (lf 101165338640532) (lf 101165338640532)) (lf 14966972615) (lf 70926889492541) (lf 9298167925027583557696)) (node (node (lf 125906229436549) (lf 108857020432452) (lf 125906229436549) (lf 125906229436549)) (lf 12839492374438441811996) (lf 3260685) (lf 103366106054716)) (node (node (lf 1515699) (lf 122060555403356) (lf 1515699) (lf 1515699)) (lf 134705812644005) (lf 3457383) (lf 10334978056))) (node (node (node (lf 147336437276676) (lf 122052099571724) (lf 147336437276676) (lf 147336437276676)) (lf 17248559295) (lf 1859763) (lf 16643981340)) (node (node (lf 51131384569883) (lf 8191246166121964421146) (lf 51131384569883) (lf 51131384569883)) (lf 14430134419) (lf 9335178535360133824700) (lf 123159530176596)) (node (node (lf 2751782921) (lf 15972810820) (lf 2751782921) (lf 2751782921)) (lf 69825364418591) (lf 3309867) (lf 1112510067527876678)) (node (lf 8120705081) (lf 1908841) (lf 3252619) (lf 990900775847247880))) (node (node (node (lf 7748434236364146507923) (lf 1153043558988234764) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 12027736550504384708614) (lf 991351) (lf 136350717116456)) (node (node (lf 14966579355) (lf 9445732849527552720922) (lf 14966579355) (lf 14966579355)) (lf 12618104422856248672278) (lf 70927023841345) (lf 135802974158856)) (node (node (lf 163834346553378) (lf 127556637229126) (lf 163834346553378) (lf 163834346553378)) (lf 1843297) (lf 3547567) (lf 129749620490291)) (node (lf 8254873627) (lf 8255299691) (lf 900818891721572376) (lf 15972810760))))) (node (node (node (node (node (lf 286725) (lf 1153043558988234760) (lf 286725) (lf 286725)) (lf 9224227824150620029082) (lf 16846266603) (lf 1008893184392282140)) (node (node (lf 46732801155093) (lf 84672327663636) (lf 46732801155093) (lf 46732801155093)) (lf 15570903238) (lf 2089207) (lf 109963646435386)) (node (node (lf 1843359) (lf 8707755005684329529380) (lf 1843359) (lf 1843359)) (lf 1108007568553951382) (lf 70926889590849) (lf 135805256138760)) (node (node (lf 1433647) (lf 8707854103567829532742) (lf 1433647) (lf 1433647)) (lf 1585337444088922204) (lf 3293509) (lf 130849870561360))) (node (node (node (lf 873787397950718084) (lf 999883785980035084) (lf 873787397950718084) (lf 873787397950718084)) (lf 139101174472885) (lf 1135037413527748780) (lf 109963242799132)) (node (node (lf 5838675991) (lf 9445624759837960749076) (lf 5838675991) (lf 5838675991)) (lf 1794243) (lf 17114833147) (lf 900822192135553076)) (node (node (lf 95119098552483) (lf 8117459208518689669180) (lf 95119098552483) (lf 95119098552483)) (lf 16846119067) (lf 3318163) (lf 127555362160652)) (node (node (lf 1482805) (lf 999920069864292432) (lf 1482805) (lf 1482805)) (lf 59930430971973) (lf 3473751) (lf 5368807432))) (node (node (node (lf 4764803079) (lf 140746078846988) (lf 4764803079) (lf 4764803079)) (lf 12819325087) (lf 111830139851395718072385586) (lf 1638428)) (node (node (lf 10404369013426501148690) (lf 9445777882225291624468) (lf 10404369013426501148690) (lf 10404369013426501148690)) (lf 1958095) (lf 141304224768237) (lf 14228717652)) (node (node (lf 8412526040113556504708) (lf 1062958370958917700) (lf 8412526040113556504708) (lf 8412526040113556504708)) (lf 9298167940976811344076) (lf 3408153) (lf 1466436)) (node (node (lf 1564851) (lf 127558247841886) (lf 1564851) (lf 1564851)) (lf 108203214782563847118798918) (lf 3260781) (lf 11006148616))) (node (node (node (lf 1433759) (lf 14764703756) (lf 1433759) (lf 1433759)) (lf 565315) (lf 8389566517) (lf 11544018974)) (node (node (lf 1302559) (lf 1062934181703188506) (lf 1302559) (lf 1302559)) (lf 46734814781461) (lf 141304358887647) (lf 136354743648356)) (node (node (lf 7046766601) (lf 1153043558988234820) (lf 7046766601) (lf 7046766601)) (lf 123710025195735) (lf 3326257) (lf 655411)) (node (lf 16711622837) (lf 136904835916005) (lf 3416479) (lf 1153030364848504840)))) (node (node (node (node (lf 548871) (lf 81368424022028) (lf 548871) (lf 548871)) (lf 68723839311931) (lf 200118431989860) (lf 837761893560287260)) (node (node (lf 83418980840616371454885892) (lf 7305757411287486660628) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (lf 15570903238) (lf 13872528070710259515448) (lf 1135012670757371968)) (node (node (lf 15101075609) (lf 1153011673150914596) (lf 15101075609) (lf 15101075609)) (lf 8255152219) (lf 141304359002337) (lf 98417296834572)) (node (node (lf 130854635823270) (lf 8707863110767084290118) (lf 130854635823270) (lf 130854635823270)) (lf 17248821469) (lf 3227975) (lf 16577822828))) (node (node (node (lf 2483101701) (lf 103358656905228) (lf 2483101701) (lf 2483101701)) (lf 1135012671898730668) (lf 13503584176538449985582) (lf 1135006070465789980)) (node (node (lf 14429642899) (lf 1044916484390387732) (lf 14429642899) (lf 14429642899)) (lf 1695823) (lf 17114816747) (lf 13423296570)) (node (node (lf 99517413531813) (lf 120958896275516) (lf 99517413531813) (lf 99517413531813)) (lf 68725987057749) (lf 3178761) (lf 12013699092)) (node (node (lf 93091568025196665124454420) (lf 1153042459476590672) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (lf 64328208785445) (lf 3318163) (lf 127550328242184))) (node (node (node (lf 13355901063) (lf 999907975236206604) (lf 13355901063) (lf 13355901063)) (lf 17114325151) (lf 2007219) (lf 1135023662652096540)) (node (node (lf 119859250946194) (lf 8117414153830718210074) (lf 119859250946194) (lf 119859250946194)) (lf 184724396580942) (lf 141304224653533) (lf 1135030264822464608)) (node (node (lf 11745435815) (lf 127550328799300) (lf 11745435815) (lf 11745435815)) (lf 1135030266232471756) (lf 3277083) (lf 135805256138820)) (node (node (lf 1368215) (lf 129757942218856) (lf 1368215) (lf 1368215)) (lf 131407277777063) (lf 3285391) (lf 108856349327368))) (node (node (node (lf 1812127763) (lf 15972810764) (lf 1812127763) (lf 1812127763)) (lf 1859779) (lf 16712114389) (lf 8265006128515753967656)) (node (node (lf 1302683) (lf 122056126218266) (lf 1302683) (lf 1302683)) (lf 134705007206549) (lf 140203773386943) (lf 139654889193596)) (node (node (lf 127554691580068) (lf 999907975236288582) (lf 127554691580068) (lf 127554691580068)) (lf 140202699612375) (lf 3408183) (lf 120958292295760)) (node (lf 16711622825) (lf 1117020816129425576) (lf 1638595) (lf 127550328799240)))) (node (node (node (node (lf 1106053) (lf 1044916484389896204) (lf 1106053) (lf 1106053)) (lf 35738221977629) (lf 139104127590573) (lf 98967589650460)) (node (node (lf 99516071190661) (lf 81369229721620) (lf 99516071190661) (lf 99516071190661)) (lf 876623) (lf 1153058410315284712) (lf 1638572)) (node (node (lf 303139) (lf 129753378816036) (lf 303139) (lf 303139)) (lf 14967087323) (lf 141304224751809) (lf 12013142028)) (node (node (lf 20401618984) (lf 8781713137456840015942) (lf 20401618984) (lf 20401618984)) (lf 6778806307) (lf 3178833) (lf 1044957171353976926))) (node (node (node (lf 4630618117) (lf 1044938474622779404) (lf 4630618117) (lf 4630618117)) (lf 4362592303) (lf 140203773452463) (lf 1135009369000722460)) (node (node (lf 1261038683667218452) (lf 120956211920916) (lf 1261038683667218452) (lf 1261038683667218452)) (lf 6375989319) (lf 2072701) (lf 13423345728)) (node (node (lf 99517413499013) (lf 140750105870396) (lf 99517413499013) (lf 99517413499013)) (lf 12839492374438441861204) (lf 3178765) (lf 999897534573559844)) (node (node (lf 134702859460757) (lf 1153043558988234832) (lf 134702859460757) (lf 134702859460757)) (lf 130307497681061) (lf 3457381) (lf 9932275720))) (node (node (node (lf 1188972292462395396) (lf 1153030364848504844) (lf 1188972292462395396) (lf 1188972292462395396)) (lf 8657575997) (lf 2056403) (lf 1144037459110920220)) (node (node (lf 51129237069845) (lf 999883785980379162) (lf 51129237069845) (lf 51129237069845)) (lf 14430150867) (lf 139104664527037) (lf 16644636792)) (node (node (lf 15503515783) (lf 14898937924) (lf 15503515783) (lf 15503515783)) (lf 69825498701855) (lf 3309861) (lf 135802974240838)) (node (node (lf 8120639541) (lf 140753327095916) (lf 8120639541) (lf 8120639541)) (lf 9076870068535266394278) (lf 3391859) (lf 140746078846984))) (node (node (node (lf 10403111059) (lf 1153042459476590604) (lf 10403111059) (lf 10403111059)) (lf 1630279) (lf 16980549813) (lf 8486511172588747358248)) (node (node (lf 1564831) (lf 8781641055673546145818) (lf 1564831) (lf 1564831)) (lf 134155184283796) (lf 9408965512754617893054) (lf 98417296834568)) (node (node (lf 163831125229602) (lf 1153030364848586822) (lf 163831125229602) (lf 163831125229602)) (lf 9371954918371161129118) (lf 3309885) (lf 135804584968272)) (node (lf 67624193466427) (lf 8255283307) (lf 1134990677302804504) (lf 14764703752)))) (node (node (node (node (lf 1204359) (lf 891797393312530444) (lf 1204359) (lf 1204359)) (lf 11658900736126696767516) (lf 1135037413930598572) (lf 1409052)) (node (node (lf 7822230218758660702340) (lf 1071938082557165588) (lf 7822230218758660702340) (lf 7822230218758660702340)) (lf 1794253) (lf 1153058410315186360) (lf 17047060606)) (node (node (lf 1351717) (lf 12617023548) (lf 1351717) (lf 1351717)) (lf 14967070931) (lf 1157564758855778496) (lf 120958292295692)) (node (node (lf 1482931) (lf 15570108496) (lf 1482931) (lf 1482931)) (lf 1876069) (lf 3342673) (lf 84664140267528))) (node (node (node (lf 11007066245) (lf 122052099473420) (lf 11007066245) (lf 11007066245)) (lf 12953575611) (lf 1076488969238724782) (lf 1116998268757737500)) (node (node (lf 50031738724379) (lf 140747421515796) (lf 50031738724379) (lf 50031738724379)) (lf 16040714439) (lf 70926889361469) (lf 136352327729216)) (node (node (lf 6641602578041397330052) (lf 13288128580) (lf 6641602578041397330052) (lf 6641602578041397330052)) (lf 139103322218715) (lf 3293453) (lf 891816092325429308)) (node (node (lf 1564857) (lf 127558113624156) (lf 1564857) (lf 1564857)) (lf 134706081079461) (lf 3506535) (lf 990876586591076360))) (node (node (node (lf 17985282052) (lf 127550328799244) (lf 17985282052) (lf 17985282052)) (lf 12953559225) (lf 1728691) (lf 16912449564)) (node (node (lf 33537050976269) (lf 8707755000186771390490) (lf 33537050976269) (lf 33537050976269)) (lf 14698569875) (lf 2089087) (lf 136354475212896)) (node (node (lf 2751766537) (lf 17180917828) (lf 2751766537) (lf 2751766537)) (lf 105785658228184424664186958) (lf 3326251) (lf 999907980940656710)) (node (lf 3825541145) (lf 66527500755045) (lf 3408249) (lf 999907975236206600))) (node (node (node (lf 1220629) (lf 1153049056546455564) (lf 1220629) (lf 1220629)) (lf 127008023060679) (lf 1040503) (lf 837768498280611892)) (node (node (lf 14966579351) (lf 9445777885523826507802) (lf 14966579351) (lf 14966579351)) (lf 122609976631495) (lf 70927023808609) (lf 12013142024)) (node (node (lf 130304812884133) (lf 129755660517446) (lf 130304812884133) (lf 130304812884133)) (lf 53332690051153) (lf 3178821) (lf 129754385449040)) (node (lf 138001394393243) (lf 909419) (lf 7822284261949826400280) (lf 17180917768))))) (node (node (node (node (node (lf 548869) (lf 1153049056546455560) (lf 548869) (lf 548869)) (lf 1126004372998078618) (lf 16040943843) (lf 10603446300)) (node (node (lf 46732801187861) (lf 8117261028144852451348) (lf 46732801187861) (lf 46732801187861)) (lf 1646790) (lf 2023655) (lf 1135009372222488634)) (node (node (lf 15101075615) (lf 11006509092) (lf 15101075615) (lf 15101075615)) (lf 1108003719927611542) (lf 70926889394241) (lf 130853897093128)) (node (node (lf 909359) (lf 8781641079862801956934) (lf 909359) (lf 909359)) (lf 141302345490653) (lf 3342661) (lf 14765416540))) (node (node (node (lf 1089541) (lf 1153006175592333324) (lf 1089541) (lf 1089541)) (lf 864795044787683500) (lf 1957999) (lf 1008905279020367900)) (node (node (lf 2080563219) (lf 9932767252) (lf 2080563219) (lf 2080563219)) (lf 1925339) (lf 16980599019) (lf 7822284277342989189172)) (node (node (lf 99517413499043) (lf 8191246184813662093372) (lf 99517413499043) (lf 99517413499043)) (lf 9224371956933029675162) (lf 3514795) (lf 135805256138764)) (node (node (lf 93091568025198314593337380) (lf 1044956066809086032) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (lf 57731139018789) (lf 3277149) (lf 98312))) (node (node (node (lf 1237127) (lf 108857020432396) (lf 1237127) (lf 1237127)) (lf 17114325179) (lf 2056437) (lf 136352864600092)) (node (node (lf 102265185853586) (lf 8191093043734633545754) (lf 102265185853586) (lf 102265185853586)) (lf 184724396580942) (lf 139105067180253) (lf 1135023667752697940)) (node (node (lf 8412526040113757855876) (lf 1153030364848504900) (lf 8412526040113757855876) (lf 8412526040113757855876)) (lf 1008927827197329612) (lf 3490073) (lf 122052099473459)) (node (node (lf 1466535) (lf 129757271130206) (lf 1466535) (lf 1466535)) (lf 108203214782563847118798886) (lf 3309933) (lf 891816085010481160))) (node (node (node (lf 113261375897734) (lf 14898937868) (lf 113261375897734) (lf 113261375897734)) (lf 581699) (lf 7852564565) (lf 8264979101420431556638)) (node (node (lf 52228882915351) (lf 1071941381092147226) (lf 52228882915351) (lf 52228882915351)) (lf 64327672045637) (lf 141304358887615) (lf 136354877866086)) (node (node (lf 128104447402149) (lf 1153049056546455620) (lf 128104447402149) (lf 128104447402149)) (lf 140202833862875) (lf 3391797) (lf 1466448)) (node (lf 12953526441) (lf 136904835915977) (lf 3539325) (lf 655368)))) (node (node (node (node (lf 286739) (lf 81369229328396) (lf 286739) (lf 286739)) (lf 33539064504349) (lf 200119438647402) (lf 1008898681950502940)) (node (node (lf 99516071190675) (lf 103364025614356) (lf 99516071190675) (lf 99516071190675)) (lf 1900745) (lf 141303956283625) (lf 1144019870012129344)) (node (node (lf 1843393) (lf 120957285662756) (lf 1843393) (lf 1843393)) (lf 6241869851) (lf 141304359002305) (lf 103366105989132)) (node (node (lf 167130062766120) (lf 8781650087062056714310) (lf 167130062766120) (lf 167130062766120)) (lf 140752589668572) (lf 3162443) (lf 15972884590))) (node (node (node (lf 4630585349) (lf 891816085010481164) (lf 4630585349) (lf 4630585349)) (lf 1135011022429913260) (lf 13503584176538181550126) (lf 864793387331960860)) (node (node (lf 7895918115861830975622) (lf 1062930883168305172) (lf 7895918115861830975622) (lf 7895918115861830975622)) (lf 5436465223) (lf 17114816731) (lf 1135017069743407162)) (node (node (lf 95119098552453) (lf 122058407919676) (lf 95119098552453) (lf 95119098552453)) (lf 53332555767837) (lf 3211529) (lf 999897533499818004)) (node (node (lf 103916265447589) (lf 1044957166320730192) (lf 103916265447589) (lf 103916265447589)) (lf 107598678076773038304280612) (lf 3375457) (lf 140746078388232))) (node (node (node (lf 13356032135) (lf 1044943972181000204) (lf 13356032135) (lf 13356032135)) (lf 1581121) (lf 2056439) (lf 1008923970718318620)) (node (node (lf 981886983952621714) (lf 8781496940485470027802) (lf 981886983952621714) (lf 981886983952621714)) (lf 22549364817) (lf 141304224653501) (lf 1144037464077221984)) (node (node (lf 15503532199) (lf 129749620490308) (lf 15503532199) (lf 15503532199)) (lf 1826911) (lf 3440927) (lf 108857020432435)) (node (node (lf 9076653869361316282518) (lf 130857453863016) (lf 9076653869361316282518) (lf 9076653869361316282518)) (lf 131407143526599) (lf 3309935) (lf 5369266184))) (node (node (node (lf 10134659219) (lf 17180917772) (lf 10134659219) (lf 10134659219)) (lf 1459212463387459588) (lf 16712114357) (lf 1026930677478359080)) (node (node (lf 14966579355) (lf 130852219371546) (lf 14966579355) (lf 14966579355)) (lf 134155184283858) (lf 9445881521099734106334) (lf 12012584968)) (node (node (lf 127555698237606) (lf 1044943972181082182) (lf 127555698237606) (lf 127555698237606)) (lf 9371954918371161194702) (lf 3424567) (lf 122052099571763)) (node (lf 16711622809) (lf 1049465172316979368) (lf 15033172035) (lf 129749620490248)))) (node (node (node (node (lf 1204357) (lf 1153002877057400844) (lf 1204357) (lf 1204357)) (lf 68723839311925) (lf 130307497500845) (lf 102266124582940)) (node (node (lf 810731505810817156) (lf 9932668948) (lf 810731505810817156) (lf 810731505810817156)) (lf 876635) (lf 9445854497302812360888) (lf 136352865026168)) (node (node (lf 319523) (lf 130852890460196) (lf 319523) (lf 319523)) (lf 14832853203) (lf 1157564759124410592) (lf 417804)) (node (node (lf 434227) (lf 9445795924111591833670) (lf 434227) (lf 434227)) (lf 15504023779) (lf 3211601) (lf 1071978769118249054))) (node (node (node (lf 4630683653) (lf 108856349327372) (lf 4630683653) (lf 4630683653)) (lf 4362592287) (lf 140203773255855) (lf 109964048203804)) (node (node (lf 10268893333) (lf 122055723565076) (lf 10268893333) (lf 10268893333)) (lf 7449731143) (lf 68727732019293) (lf 1117002671636545600)) (node (node (lf 125906229502117) (lf 8560280145480326545468) (lf 125906229502117) (lf 125906229502117)) (lf 12839366271999406669852) (lf 3195149) (lf 1044933530847346724)) (node (node (lf 9002857885867424759956) (lf 1071986461069115472) (lf 9002857885867424759956) (lf 9002857885867424759956)) (lf 134706081112293) (lf 3359079) (lf 891797393312530440))) (node (node (node (lf 1188972293469052934) (lf 655372) (lf 1188972293469052934) (lf 1188972293469052934)) (lf 11806492703664705601592) (lf 2056371) (lf 15301640220)) (node (node (lf 33537051025421) (lf 891797393983979546) (lf 33537051025421) (lf 33537051025421)) (lf 14698586323) (lf 139104127525053) (lf 16913072252)) (node (node (lf 8486285992611741450374) (lf 15570108484) (lf 8486285992611741450374) (lf 8486285992611741450374)) (lf 69825364451415) (lf 3162411) (lf 13289021510)) (node (node (lf 4362543145) (lf 8560289170271767347292) (lf 4362543145) (lf 4362543145)) (lf 9076843046387410583718) (lf 3473779) (lf 108857020432392))) (node (node (node (lf 14161207443) (lf 1044957166320730124) (lf 14161207443) (lf 14161207443)) (lf 12027664488512300269574) (lf 16443547861) (lf 125355600674856)) (node (node (lf 1826975) (lf 9445723842328297963546) (lf 1826975) (lf 1826975)) (lf 1761367) (lf 2105473) (lf 12013043720)) (node (node (lf 163834346455074) (lf 120959567364166) (lf 163834346455074) (lf 163834346455074)) (lf 9371954918370892693662) (lf 3350935) (lf 127555362160720)) (node (lf 4094124059) (lf 893035) (lf 8264898033328603856920) (lf 14898937864)))) (node (node (node (node (lf 1335431) (lf 84667764260876) (lf 1335431) (lf 1335431)) (lf 11658900736126696718364) (lf 1067481769849749676) (lf 138550008840220)) (node (node (lf 954862087049461892) (lf 1153002877057794068) (lf 954862087049461892) (lf 954862087049461892)) (lf 1925325) (lf 8523849851) (lf 1135043457082949752)) (node (node (lf 55528088969251) (lf 990895278289092668) (lf 55528088969251) (lf 55528088969251)) (lf 16846151899) (lf 1157563659344150720) (lf 122057803939852)) (node (node (lf 1532083) (lf 15838576720) (lf 1532083) (lf 1532083)) (lf 59930162520133) (lf 3391829) (lf 90162369495048))) (node (node (node (lf 1105927) (lf 127550328700940) (lf 1105927) (lf 1105927)) (lf 12953575599) (lf 1144045712696787118) (lf 1135012667535654940)) (node (node (lf 10404368998033204142098) (lf 8560280123490093989908) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 1695943) (lf 68726792364093) (lf 138551351017536)) (node (node (lf 8412526040113757855906) (lf 990900775847247940) (lf 8412526040113757855906) (lf 8412526040113757855906)) (lf 123709890928845) (lf 3326221) (lf 135802974158916)) (node (node (lf 1515687) (lf 129757136912476) (lf 1515687) (lf 1515687)) (lf 1099005867797004452) (lf 3178861) (lf 999883785980035080))) (node (node (node (lf 17985404941) (lf 129749620490252) (lf 17985404941) (lf 17985404941)) (lf 17248559293) (lf 9224480056518695862450) (lf 17046683676)) (node (node (lf 51129237020685) (lf 10335420442) (lf 51129237020685) (lf 51129237020685)) (lf 8043744303020015894674) (lf 70927023726687) (lf 138553498501216)) (node (node (lf 7046766629) (lf 1044956066809086020) (lf 7046766629) (lf 7046766629)) (lf 105784551419033653416149022) (lf 3211569) (lf 1044943977214443590)) (node (lf 12953526453) (lf 57731273498665) (lf 3449251) (lf 1044943972181000200))) (node (node (node (lf 46730922074131) (lf 6936669407425293664276) (lf 46730922074131) (lf 46730922074131)) (lf 7896134315035445444742) (lf 974951) (lf 864790096044884020)) (node (node (lf 14966841503) (lf 90165322743844) (lf 14966841503) (lf 14966841503)) (lf 122609976631447) (lf 70927023808577) (lf 1466376)) (node (node (lf 12617883812) (lf 130855172161606) (lf 12617883812) (lf 12617883812)) (lf 70925010329693) (lf 3195205) (lf 129750358917200)) (node (lf 138001528610971) (lf 1007723) (lf 123155503644696) (lf 999920069864292360))))))
set_option maxRecDepth 524288 in
private def p16209 : Prog := (q (q (q (ReplayFast.packedGroup 6 0x248a000c0590002015a183c5490bc215f2101c14d031902360cf82028007000c1568295011a0c1c3a982b30562236c3eb87db108e13943f082a706421e8c014805d0a7a16b42ad885114c21f9446e4851855a23643f2c7e5087d211e14a898c8fc303dc53247d7897612f44c2475392e212fc4b5430790a212fc425408d800602343a9896d14b625c442384bb12ea0e343eb82a7060e24ea3ebc4b506951d4e25a874f862a291a046c003053e02344b68a5b12e2211c49d84bb12ea0e34183c4bb12ea00d43a88755096a0ab414a805d0a7a16b42e385630ab628344b78307087e10f427383cd065207040238a5c8653096c0e784930a3d0c1e14a8185032608340bc408d80060c1c4b88847097625d449d803500ba14f429a85390b5a17842ed85630a9215041c4834f055a03dc3db87d712e6061c0c982190ea61d3c14e8329096a0a4c0c9819104a60834128821702b6029c46b834911420324170806901190c1e15982ad05220c1c4288995128a03dc01a87b70fc201744cb853d0a7e09542d685770ac6161c0c9819504e206140ac815d073a019c48287dd802a007c53f4307800612ec159838906de0d3c14e84b5055a03dc1b887dd150200a4529805d043214f41a485ad05aa158c0c98185060e019a540c85514ca214a529c05f0a7e15dc2ce8003096a294a53fc1830281294e14e8a53059d263e0a181b1039d25b64c78973057225b24c7c2b30562263a001c00312d1008e01182a894cb0e2c5324a7d89da0dd24c6c98d14c226023edc29510aa265c53089888f470a543d187e114c21f6a255c4ab040529c6136845e930f0dfc19c492783ce098a46dc295132a214c53089869143235c4508a7912d51ec62bb853e80071ec407282b1052603dc076892714e2236c42680d7000529ee00a801f03490c1e023830694ef122418347e5852a06140fb81788fc70c541ba47dd8fba1f8c3f287b7862a13941c383748f630a544be840f0b8e16b429e8a770f461f1c52f805f14c2035c01887db0f6e1ec453cc071142d29de4be8849043f00a452f41a5843e06940c1813c94eb01c4539c321019129c614a840f131929be014805c94db29542cd4a5f852a297a535c489090a0de2529c29106f60d2c1a48a5305c228ea1b7c29d05361224242836e94d3071c22d83d494b3016c29a85370bc2178c2a4852f017e002402a4a5394d62964158829514a6255441c804b0536256407b8067030a29a43e84a5394a62572248c49108bd29ae157893c94d300a402e853d0b5a171c2b1840f0a9b141c0c942f580520152060c5cd0a99029e06080c3014e0bd40744a6780be14d42f0854903ee0302532c4e506e9298e0af8a12800716fc2e385e10b5a152429e800294bf297c02e4a61897e038c4f2c40f13ca017a12dc25b04c2073a52fc9e5081d297607a86e694b70ac44bc4a118052284252cca530556254c1c1895c94a70ac4529895494af00a40c28a1182ca284252ac5ad0ac5294e1bd829d0536294c27280f706e9294e159895a94a30ac44aa4a4f81ee0dc251dc035147503d607880f5039d29360a489da86ef16b42e3437386ee0a841b94a4b815a0c12510c485048e2882279c48509e529260f6816e8403067c1004a4787120d2a2c9c593053129162bf859694870174520c2c9147f14fc2bb859c84030914100449989061262298c5db0a6127c62f185c08bd7120c4f845e98bd617a2001c05b000602fa2bfc5e30afd28f605f89e70a6928ee02d826f147314fc2bb85868af315e42bd85e6946f03644404a35829e0f5a519c3b108bd287e24181ed143d28c62418a1e945f115426c4a2d849610f22a7c24104c50bd60dc82f50a9d28ae07188928ad3038441145298a5215a20d4c197035113be24284a509dd167e2f2859e912306740ef81b68bbb159c2ee487f90fe03644484a2988ea1362513c5290af116ee2d285d10b7511ae241846b144606fc24b4a25890611bc0f284968ba7150c05a452b8a56174c2224a23872e0f5a2b3c5e50acd288625884f28ad714ac2b581b88b6f17ac2db4a1f88d2125a22bc457039d151e252845e8a4f149c2a349df833e12c44ef4a1d87ee103a2d0c5eb0b4102ee25284f0815302a405d4a1b815602ea0abc11902ad285e18d80c88dd7067c10046e98906285a35ec6bd0dd213ec37541eb83d605ba2e1c5c30b03176c2c045df83ce05bc2b7c1cb04c512760f4849c85eb177c2b7428184d20a02178c48303da12720b8c2f108960bd20b6c16d037e05c250cc1ef0939285e0f7849a942b11ac24a4a138066284602e8191141f14dc2f1855e8aaf17842ab4a0d874a1032505c53b141317342d34a0784ca0eac01c8270940b059402a4a03805a058402a45258a4a156a500c401055127fe13885238a4616022c2c5850aab16b42aa49fd863a117a4fdc401083d15662f1855893f30c8415445538066154c02e49f7807205744fac04500a927ce1fe818702ed27c6234849893df17942ea45238a4614e402e45898bc216224f6c3f7081927ae2ab85e10a6927a614a817693cf17842a449e58b8e16b429e4553824614e42ed855293c70b4417d49e1890e053c0e749df848e081a102c24709620812373c2c500cd0f66242843502a60f6233dc6e707be19ea1f4c14f07d209f41eb49dd81560c124edc391078d0496092812f0049) (q (ReplayFast.packedGroup 6 0xec2d843c3878609e23b7c07101911d4e014805a8bcb0af41e5843c8b830c4c2e045e3816e02e40e743c9857a09fa1d9c3b307920e6a2f0c2bf0096019a2edc0710131176625882470119175e01080968bab00d44ff45c1806217022a4c2af0a91174615782ca80af099402b4051858a01422e7c2c114c916d616287e08aef11fc526448188fe276a1e2c47f07890f1e23f83c684df0994137427384ca09ca138c26504e10bee24082fa891b12044f1447b88f61232245c47b0915138623e84e084f7099c13d427984ce09e20d6c3dd0da9065e0cb81ac834f065c0d341ab832e06aa13bc26704ed12ae0cf84aa8abb15dc2ae42998bc60a622d9c5d10b6916b62f285d48b5717942d945758b5a15d22c6c5db0b1914862f085208027178400945918bc216aa222c5d90889163e2eb84448533164414c45218b1e0a62009c5210025156e13283a5005e156a2e6c487146911ae16d8a4a8177121405d43e587ca11aa2e4c4871445171e2418a188b8b120c50a449d89061272141c2690505081e0cf820689eb121427a44f1890a13c216fc26b05bd126e241849a892f120c24b44958906125203dc1a300f506de0ce81b687af121c1eb43d3890e0f4a1eac48707a909fe134827e873709b41cd43e989120fa22e1c48913b90c16244830488a31144534434785c20d1a2e0c0d100d628f403045b1839e02e40d880968b4f0af4154453f863214fa2bdc29b05420d1a2b9c5ad0b9d15c626f842c8adb0b0c18a8389149d15961e083ee8ac70fcc216455b84e2152e2e1840c8a9300a42a445338aee14ca2a4c2cb0b2e12fc02d4541808a0bd20dcc1b9088a27bc2b6414782d2073a09fc147003204fa29fc31708bd14de0dc857b0ae114be2f1854a89b714bc25fc5e30a6d12ee098816c865309ac154429180521f92102c19f0409094e2d385cd0b05093e127887101b62092127c0d701c623ca0d2c0ed14f1029e25784f2811712fc20740898052059402e8a0f032901660148a5880a3139c0c5843e8007000c157892b00060ad4157805101ca03dc07688e310b6035c1498a6680a3000c02c82b5055e014404580890f4a035c06e87b914f21eca045c08b134a038c42d408b8116216406d80e1103e29d4407408b81ae037407187da81130224045885b01ae03744718a791155022e0d282ad07120c543db8a6b14fa029c04541a590be035c06e88e514f222ba053c2ad052a12ec207821f0b92029c2bb8564814f1c540c98195030a05640ae80671052007400a801f0092011c06481cf103e060c069813d0362203a045c86301ae03743a94089855a095404487a50fd61fcc07187b70fd1022610c8255055a022c04480a7043e038c4d440a790b2218c06d87e10642207a045c85b043e26c2044c2ad0f6e218c10f89b880a3000c1578059056a0a5402887a50fd61fbc0448a610fd1022615682950f6e1fcc25d89e480a3014400182af056a022c04489a510b626c425f821e8113000c028808b055e016415680a70efa1e044d4885f00be14f42d685630aea064c0ca818502b205740338909002a007c0248047034a12f44dc825b0111029e001805101160abc02c82ad052a029c15782ad052a0a4c25d84bf10b226b402f87e10a7a14d419085ad0bc223843eb855b0a92030c007817a81170abc02c82b5055a022c42d87710eea26c410f805f096a12ec29e89b50b5a0e342b18193032a06140b28067135e0124023825b0a36139c194408b855e016415682910f6e022c42f802900be14f429f85ad0aee158c2c38193032a06140ac815d00ce242400a801f129e09c41ce8a7e81170abc15682950116029e10f840f0b8217142f185cd0abe15cc0c98195030a05640ae806714f620a2045c045055e0ab414884bb10c600a402f853d0a6e25442d685e30ac614bc4ff8055032627dc1ce8159030a24343ee806680a3000c1578059052a014404587a50fd229843f7408b800601641578051056a0a542d8800300b20abc156805104a2094c12a824f056a0a4c044808b0ef61dfc42f89b900521f8402f83210a6a14dc47285e10bc607dc2a4852f014e056c4fa408b80060abc156821f10c60e2c27287e1063e146c26d84690a39022615784b5011212fc03489b881130abc4d680698716139428d405184aa0ad415782ad00a21fac3db87f280a309441298255049e0ad4157808910b626c44da821f00520e3402f84b5041a14d429b85390bc2178c2ed85490a5e150402888e306360d2450b811105c201a403880b1011622aa028c2af056a1dcc3b7804505260142044c255055e0ab41488389062a1edc4dc8863043e00a402f84b50a7e15dc4a8858704de0b841a44059856e0ad41578295136e21844d980f714c226ac04480d701ba0162044c295055e0adc4db8861055a0ad44d980f70fe200a402e853d0b5a171c206839d0a72176c2a085370bc614bc29a85e10a92158c10f8a61135602240c98195030a05640ae80670fba242a3c1c2d508bd022615a82b7055e26cc1c480450f061e14149824f04a60834128821701120146053815b00a202c4088408991ce285c088805900d202c404447e582ca27d22eac5d508891f6e4708a7511511f5e0fb88e08f47007c0a045b1934a216c53089b08aa316c42a84753916629e4474405991ce29e44584057806a0e944ff40038006) (ReplayFast.packedGroup 6 0x27ac0bd4a69948a09c2516c53d07fa29d2472c199033605ea1a5c31b06950d7e185835e860b0c8c18240ab81560c0447248e7945a10e23b9c03b14d10fd601a88e70ee50d1e1a383f49477099451d4a59808a2962538c2af147d1dd615d82a889b7136c000408f811e009219ec33d055117ee1708a3c8aa704541d3855284d709ac5384087810e17ea3b7c29305911776003800d00a91616016857982ba10a2261c3210edd13061e08a3e891716141384441861625aa1e9c2bb05820f4a19fc33f02e110ee22082a30875069e0d385dd0915118603880c6886f09a40278774886310c421b82a884af128426141db83b6118410684a104ae15e426041a788c6069a541c51503d217aa23dc46308f52a06234849482f3090c21f40c38aae279c0bc8175052e003c0614a7f85aa0bba24dc4d106950796237849a836f07940db449b83ca126a53ec37b059929ee06a88208a9f07a4288854e94f311b437441d78322075c0c949ff822a27ca05fc15d032101b603680a3017d17e602085f893eb012c012452d87fa27fa214c0450a5a17421b0c04b0b360d842b982970851239647282ef01311ade28086b68f4700543d14397872e0f4a296c9b100a90f0e02289f50a5a0f0a53ac52502f529ae0fb80db018503ae03a80eb019129a60d9813c94cf0ef41da845e948329043b94361857e166c2ca85730b220d841ae80e505ee019c1418185078210ba532c10500cd29361be82b1059926ce14e89b293530b1402583cf050107f601785970b2a16642bf85890a6226a41384023864a07f4011455b87ee156a1fdc3f307f6163a525c4010556278c05382a88bd3292c2f44481805e09ba1fac03504dd0e961c883a507ea1df4240414b8296120251fc04504f127e61dc829e8fcb0ce42d4c7e50b512416267829e868b0c541c383448d4f074c4fc447b83aa11ea31cc04d120917f651f85d08bf3010c2b545f1855e09da040c6390be2020c040405b9482016a040c0810d4d17c62fc85f08b4f09a42d345f98bf2021c2fe490980960afc13f40238046033233fc015121106ae2ee81aa813b00ec04e867d8042050a31cc5f10c46021431c420f81ba016a060c67d018218541048618818319f4105820f0cfd01ae03580310182030a341c3cb00960c14141467d8c2e19f410a86828d0f067c0ce8a4c8d032994346868104121a1a532ca650d06084433f4a65841a085c33e4a5b948a0b2252cc02f00a5294e01a805c949f13441a44a4d84be134411546af897e165c16545e9874a09c229dc3b10a7d07e601a81f88183030429d80608b5f17a42d7421b8436083c3574a4b948a0b2a523c2a7053a106a245c463091519661f08658947b00d4291826e9473121c2428438946b00ec04b45d584ca17524cbc03b013602640ce8996946719c436883e30da9289e1f982b30a410d8e07282f706c5288e12f81109417036418780be866f037c3b98a0b066d0d3618582b105310d261a4829d06990cee504833a943314940bc47d7864203bc1b84425861e1f5a13bc04504ed1076522826e853f107414f8424942b0c8406544a7894e12a41544a0d802a007c0a249ff830e05e211cc4fb0472095a4fcc085016927de14a8599059527be200842093cb129427949878616261a4f1c31513bb0b0415449db806601724dcc2b3059526de02283c30b1a17424dac24d09e905de1c182c68297045c0a5817693670a9c20f40bd8ab212fc1fb829900be017405e800502f51dbe077876e91b30c8446c41fb805a07ec2e889b18a6616724d4c9a904f1154e0b08552868b13341a24123822a048a2c6c58d0b3126be51f805c93570c3c14c47eb81ee1faa4d4c3df13e92696200843e932f01bc0e74995801601522c2c58502451f863f08270931b0e5c22f498587ee0a624b9c4e5087125c61fb8176848b033412280c8891707542454825806e20924b6c3f3081925ae15c852083c7078c0db494f864a090c04649458312062c0e740fd81fa03fc0e7493b82560092486c27904f60ad417d490b808e01240e743c3856e0f0a2d1c2d105f60bac2cf85a29213007c0a148e984d223a2482c04f039d23ce2008784848b091425541fb82c227d20fcc8dd00b506e60fc81fb037123a620085a691cf28e413948af88de22ba472c09708f20262471c035074e017446eca3904e1236e202840308bd236607780c88b270ff453787b10b25235e29f845f080a0aa2194c2c508020ee419448b182b201522f2c4010bc922be0f28498828300840a0485b82ba028642d85408137028400b809a86530ecc19448ab82ba0bd653784db05e922a6076806691430c8c22f45ab8b7216ac1d743298556106c26984c70a7e0ca422f486181da1dba148c85b0521217e4fb885b89b629ba428c0df05d228ea423c4cb08bd20a6266841a904b0ba4137480f8a6a0182123c247096213d23f9c3b71465163e1d785b30b1d1fc628584d88fdf0b5418247eb85860dd23f4c303015d1f963d8805a8fc316242be47dd874e09c2296c5890a591ece3d987d68eff173c272877e8fb714940bb47d780d6035405f47b9830a05da3dbc47705e51ece18382728f4b04540bb4785858227e23c0c4b9081d1dfe15384388767046c1d9477d8b5a16e23bdc2bf009606140334775823200923b9c0df00620182139c2e904e51dc651384448b63))) (q (q (ReplayFast.packedGroup 6 0x2a4451e84bf05660b842cb89d3059e297c1bd832d096a0d244e04239806a16dc02e8a91147a1c8429e84bf0562297c1708a550b2e0b3c196837b096a0b14429804b13da08e41a489ba84730f2c1bd82c501ee08e407f85e10efe06140c481930a0e1e441dd89c290a70d244bb478d83ee030a2dbc2c5006a1ecc4be804b13da16dc1e5804b0f1a1e2c16280f701fe156c3bf818913aa0eec02e89bf097e066e1c1819a891b1234058803510a6015c54882b3139d214e2468853016121ae0a68a4890a700d44e9884d85662a42246c0b1058a00d4246805d00ae2a4451e8721097e0ac452f897b0b2e271402582cf01ee156c1bd832d051e26f41408315086a0dd2246c035139a12342dbc9c70b3f0ac4548448d81ee1fe43d9897d078f295c2f042eb8b1228fc13b82d1014a02d42a185450b6e16842cf83c7091a26541754533875201142c48295052e09dc16885328caf0c6c46740138026014a2d7c2b515190f0e0b283c284db09b408d802489c30f8c32b438589c216bc1c243a585660e921fdc03f0ab50fe61fc83fa8f6700d4390c9af0ba117a618787b28bb70ae454640b18162215a2d5c07305dd0eee1e583b307120c5418182fd06ea13ac22f83bb0921158e0fb852c8ab70b0c07b80668a9710d41f643a587e610aa1afc2f701ca0d7a1a7c1b101350c1653b837884731224242837282970e9c54740b181620acc43687a701620abc158886b02962124433886501ee156c434856307960ddc3bf859b10de075e1c182ce829702c4159886d01620abc15882ad10d621244fb804b13da23d443380f701fe0e2418a82fd060617841ba8185031210d427582810a960a3c1ce8aa481631e9c017886b0596165c2cd859513e215642bf8a550ae612041388467073e075c0a587a710d60b2c2ca89f7084e0b141d280b1009627b41a7826510562a842d5803b10c202ac18240b1869e0b2c2cb857f09020b842cc85310b2a099438b871b10562124550823914b200ec54680b10bb620821d2c42702961e9c017886b0596165c4f885e9074a158e433886910ca03dc1e5877f10de12e450e43a5805e165c2bf82710902166429885950b1216ec424414b8f4e21ac2b1814b005e0b2c2cb857f04e20e7c24084670b2a166c2b98a550ab227c40ebc2650e2e1c6c0eb886c829700bc16585970afe09c424084670b3214c42ca858904ca109c0a5801d007e2aa450b805504ee09e40ad87170e36208416883a51519052e162834f05961654132814b109227b42358a170b572a6c410414b884e00bc16585970afe09c41cf848108ce16542c485e904ca011413b82790e2e1c6c168814a8ac721ac3d3802f0596165c2bf8271073e1204233859b0ae629542ac89f10b2a09945518aa9154e16ac39082bf01ee0e2418a85e106ea061426e856310d916ae4268853058603dc1c4831507e616ac0334aa980962122553c7a710d60b2c551802f0b2e15fc138839d13ee2124553886694bb02e42f1818b14b92a9e16289ed11ea03dc1c4831501fe0bf418185e106ea0624275843505022a941474491839e051c2484aa58e3220ac0e781470766124624883ec954716542c482771546219a2ddc045005e16ec02a47218e4219bc43c45bb84ee09e452c80a50b752a8e17b856c942f03b450b4aa19022219c432882506fa296a503c23f04c51c8e391871f01e926561f984408efb12d41a4453384ca162429083a504f1122e0108a34875700bc50383ab02ba161c245853313290c4602980550162056404e414b8ab20fdc4c2814b06221df254fc9850b2d0cee19d858293db09fc14183cb051d1dc61e882828cdf23940eb45bb891a16ec2bb45bf851e19ba2dcc15d122908e602282388b570dd426e8185085901fe27584b2802701fc00944a1872216ac1e34239855e00bc2cb85950b3215fc2c48531090209c451f827700aa119c0a482d10749075e1f981870a5a1484207819303ae10b4250820d05a61dc411c45ad8b5a16e42bb4557914e20944cc454b87ee27b42a585bf000a155c4b84a9d833a06840a14a6d859629b40c84a9b87ee2a324fbca0700720eac2c089f70a9524ee1fe893a9533008409e40ff81fe2a5e0c585e091eb0afc47a4a95830e10b20a3c167028d0f36546859482af0f340ab4a2d8636032a49dc187085524e609d893a8283005c0a048f5890e12240258282919f03b40654805900a035c07188f4900b233c06c8938884b00d406b81f7145a0182183c825060e10923c3c37d07062012396c78705d21cb2549c035152326bc1654a8f822a122a46bc2ab11ad0a8e14d82a2856f0adc13b4a8d862614824b5c30b07fa25aa450c19d033e08ba0bdc765006a017425f859702f60a541654325864a2282545c4bf0b39291652282ce8337165c167417b8332066c01a817a8b3b165c526455d8aba1672544c28f05012a1e0d7813e8e9f0aac26b874e8ae30ae42b84a69806a29a42e84a8584e229d65228a4c94d706cc09f40ab815a02aa245c03909151ece01b87b283b714140ed406b81a201aa3bfc2c10efd069e0ea81a68fd30c3c535420f806e083a3eec0390fb9013602687e890a309944284273806e09ca527c38d149d15de1ef85768a97152c1384407858603fc12580668767101c1d9446b891211aa151c2a3084127ae53482ca91cb0ff4472417b80ba) (ReplayFast.packedGroup 6 0x2f625f805d000e02f20eec04b057e0a0201ec03d0e89052e226845d033a068c177809e800b26e42cb8a910ab200144f9403d8f1600f40a5830703ba0be437a41dd860e0adc1ce814b005e09c40ee85230e190c1e15b839d029600ec1dc87650e4a29a43af42b7838e06ec183803b03ee05640b782b70dde00d402e853d14aa06440c281870e0e179439086f8856f00bc21487650e220b1c17a82b70eba00fc0c2855a860f052c22681c7037605ac18387370dea00bc3868a910e420ab415987330e7210041e5862706af12641f6430782960be601c81dd83ba2a44390805d052a0acc158853d0a4a1e940c2830705f209dc3ca43078eba176c37c855b007e0bd217cc5e50f2e09de07b85e083bb1bbc392857902ba0adc0c281870bc21ca407b81dc83ef06840ce803b0285052e0e381bb07b605bc0d0819f033a052c01d813d02861d940be841505121aa435686d704221c3c3d9873c82970f6c22d844d077e052c38686f502ca284416382f5030a0fec39a414b838e06ec1ed816f074e057c2df403d8f1600f413b414982be052a01ec03d02921ca437789b705f21c420a4c03d05f21d5a01ec03d0dfe07dc0e381bb07b605bc0b287570292178407b82c70e5d05260a486ff033a017429c85310b0200041378083010a182a0fbc4010292061450886f310a21c043ab8a91055609a415889e30e0500f60a481c703760f6c0b786ef0e12059421487110eca012c01e81f7030a0ada0fbc19f0dce0394076870b060e1c740fb870f02fa18fa0fbc1f701a6183215bc1910abe158452a85590a62166c02a82cb001627a213bc78b04ee0be40a483cd0eae071c0e2818d04ca06840ce87290dde1c9438882b313720ee40c383fd0852165c2cd8595053205642b98589028610b415b801506ae156c38f43cd82921d5c2bc42f98292071c0e2804b031a17842ad82f900ba12fc2cb82cb13720ac43cb42f981da09940e381bb0e521534391870b079a26e213bc78b0e5a1c620eec2bd08ba07243414149805e00dc379411f855e0b2c2cb857f04de09c423385990a6216542c48265008a10a4538827714b207742dd857702920be42de84a10a4e047c00980b48af31bbc38885790e191cb63968757806a1c843ab472d806a017429c85810dfe12043c482bd04d210040e283cb0c4e10e4525872c8ed3057450947658342068c13489f48eb7100415589e28dab068c063466f87ae10f232bc033152118fe0cf819d09ae08ba317c17d0451189e22e81c9079625cc34145db8df2057439945d7855623a202dc03100b5109631f82110c5d003e01a8061084a14d400789e70fd10ede1db88d68b43003451342fb8a86168417d45c18fc209da2dcc029109914ee1db853a8b5f175c3b945a98b2e166425f857f0a621d4c240808314b1115e15584568acb07cc32b455781a2237a1e6c3fd0799153615982b110f114ce06888cc8897112c517452990fe035c071888688af135c1a5444f889e115a290c2170c3d136e36a86d307c219c2061c13f0282030a25cc2af059112de1578445859211062cb84bf14dd108e10b8624883b1e1c3ff83811001103e01a80e30b5212f44c343bb873a1592038c071012d0eae52282708753135c1558422874b0bfc1b8439f848210fa1acc20704510d1e0ce81a102790336066807908bd048e0b08122862300ec54e801f008e263a0abc04902ad0bae07180d711c10b961d285730b3626e2163c2b1152508e61c082c6844718e41818282832f037449b4117945622fa073c92b01ba22b2061c223019900660108019013d02e606e80e3118102ce4cc82e9114d02c619280ce813b107416540998956176428d406b83ee035c061880e80af15fc1a3405391ea1d6a001c239133e08e400187e70756241a001c0b1047200d40cb82c50ed61da43b387650fce29bc2ea8a3d00ae14f429c83a9073e267429285310b02000c453855705ca026402589ed013a266c2358a1711be170418980e501ce01ac2f0818512e2002c08b8053016606e204ec04b058a03dc07f83bb0ab502663f38a6f0a72229c29885350b1228f42ea87650ed2109c01a826512d20a1c2a0804502b6014c29980830132266c15a85af04ee148446f835901da180204cca6f0a7216042ab83890ada0bdc20740038fce015c4ce8a3d05c217541ce87670ed60b1401d8003009627b404e846b086e297404c409d809603fc181855b128a051c0d880b90139000e03e8a6f0a7214c451e82e10baa0e7c1d4839d0a6a015c01a826512d21504022816302b6014c188800305d50eee0c483ba881f00d402e85390b02155c29a8589147a0b844b482770efa297a001c1b30005065e05882390fce26841f98a6f0a7a0ddc207896d073e0ea429c85810a6a14942b98a550ed2099451e82e1032e155c220899b057219ba220c4b509b5065e1f98265032e266c2ed844111be06944cc419780fa0b8425a87650ed2047426184db11be266417180d9065a298425c84b71256268c22281b3071614a40cb862689b70e241a4448d82ba136c4ed4239847212342a680b08b6f03dc3bf454d8b6e00d42dc805d13ee2a44390853d097e240c1588a5f14aa165c02583cb12220b3c2ad80f70efe06142a689188b7300d448a8a910e420ac44be89c700961fe42ad85b9030a284a11cc48d016208e42dbc03500ba)) (q (ReplayFast.packedGroup 6 0x16a44dc40bb87720a3a058c0dd03f1026609d83b9082a0e7404c819f0176133c266850f0162030439d40bb838a129400d84f301761d6c058865d0ded02c601d865d0dde1bcc1fa8700813302642528485027600ec099801b004e0ed41dc841108261054238839d14ce0aec05881a70612183419182d7040a11bc29f8a21044e1362102c4b5099e133428780d3040a03044978253123e20b42ed892a84a7034c0fc88331032202c12985e905d20d4c34c41a78b4e0a22058c4a5090a00ec00b83cf09de26d427a8247099e133428780b107aa034c06083dd1242069c41a42bb890a149c15d82a8834f133426784a5090a00ec00b89b5048e02c406981f881330e7420582ef082602642528485027604cc1da83b90822105423881a714cd026625283b50822104c238839d0816026427684e50cd20bbe01e8658813310442098133002a0ed41dc847105de0f3c26d8099080e02ea1e7c50b146206f405d42ef890a006c22883d30a4e0aa204cc4e90a1e133426784110826006c177803b07720e741e780990276105406043cf924224dc41a83f51125069e25284850076005c08e8431079e13bc4da84f5048e13dc26784cd0a1e02c41ea80d309b6069a218c03b00361a0c27b84cf099a143c285843108660aa4191868b81a61912218c11d09b61a2c2188323040a034c0d3c6470182069c312468b858a10f2341c4a5002a19a433dc24d08b519e60e583d711cd19de00a82bd04fe0b64474466993ca006c24284f10a4e277232ec1bb038e05bc334865d0e4919a60e381bb02de12543a5865d82ca19a232cc6fd0e2a12543a0460d891212a430643d58396139c1ea40fb86420b0c07d456b814608dc2b5405f8d5e017a04ac1030129195631c82828c7f221c0188822893f127c018863e8ca3242c0334083810622d201cc039013917ee2438153039d16b621c8153087d160e35a86d7041a1ab22abc40108711416108861489f713ec2d6426b88020aac1628a3904d614fc1f0449b836600642c140d18dba1b7c28286b8806300c406887ba86930e3424d406984be01a2018c5570c9e037402b80d100621944469874f09ae19542fd83488cab0dec47682b114851946068800311a5193e06880df11d518fe45a80d9110917c62088413055113ee27d868d09f21a2a27dc4ff09f61a7a2d6c6a30d1e14143504339862e0a8419c458382fa0e6a25bc5ad032110860e581bd02dd094e210841f096a0e741294499840e08aa19ac5830b0228242cc876f066911861be8a4080af015c48e438994ae09da0ebc37d1485015e4188057125a12640eb8851057e012c465888f115203b4430894f08c1015e418802f00ae167c49740579062000c155856d07120c5417b80570b16165c4dc89330bae17c449144998932232c0ebc1d700051266491883110a212dc447837d0931075e41883cd097e165c526892f058617444918277137206144998401142224c41e5843909ca075a0b5c1e7029a05aa313c2fd0505183616c8a66809f013c1e882808c170a3c48443438992117a19ec3430679182628589e48c0b07a424b446f8482029a0dbc46f036d180e2e386e908d2146a2f9c03d0ecd176e185837d0fc916fe02582bf151116ee161838901ee1f8a2d6c55f0ab21e922bcc02915210e9e1d3809512c915de27c86e086ff194c1bf865a8ad309042794527895e27f206ac81b1076035440643318a4e0cc4199832f0d990cc636383310d850aee15d8288854b0a94012456185d22212299c53301b2035440b453390ea0344460449f902229ec4324385819601ea11dc49f06aa08ec1c241ad835a1b42294c7bd0f52035c3e5437585360a741ba424f849e24ba1b5c935125e0e04495430786d60c1a281c04f057a1dc21bfc5030cb9034e069837f0a52037c299437f81a60dfa2a6c893106a037c49b45498906121428b43f187720fc2293c6410c920cb432143dd8cb6196430841ad835a1b4a069c3dd01a6202406d881281a7034c2b443dd81ba14a21a8c3dd0cf61b9204ac09506a2193c1ad865486a30d541a98650812b181430183510c11023e04a808e895b037c2a4433786160df419b440988120aa224ac02f11ba29ba054c4950b8a11a420d4091812202a21f1c26512d50cde174833687c30b14500412388b2114c193402d805a048a1eec3e10cee0f7433c43e187c60f843714087895a020c04344ad8be60214312445b83161b9a214c19d03c2073a1e7c50b09dd08ce11986bd08521b021c9c15d02ca244a119c4dd08b5059e27f839282af059c0ab41db8466076a17cc3b505f10ede2368a7e83730af43414199833206e21b0c2b906c10ec625682a886730ec41db425384e2094c19c42f982360f3c17c45238872239c0534499898624ba22ec4dd06b9116e35e845b085313fc214445b89f21afa214c5050dd90e4e27c84fd0d7500ae1c9858e802700ac00943fb864209a43ba40fb81f60dd2153c31d063e0a9c16084e513de107c21c84cb13190f3606c8752868b0aac1a2439982a20e641eb43bf88fe0e442d643a78cbe196c27e8652873700ec0d9814486ff20cc40580d510310dae1b389c306fa268a1b3c37f07022662183c9cb13360e0c4dd42f988060e6a0fec045055e07f416541d783ae24d2177c36b06ce0aa215bc2ab099a27ba056c0d700c101ee16d80ad00f5) (ReplayFast.packedGroup 6 0x7141368143011e024c1a7428b858a0c2451484d9089211a41a885cd051606b21a8c14307320d421a3c39302be1f0a1a0c5c900c610f2186c02b10ad09d60dd81c702de0d1a102c33901ce0812138c1cb0b92239a131c38f0221065e0be89fa805717f40154117858a148c19c402b822e29bc015411784c61f4206fc11701be065a131c7b3005508f626b817d036608bc118823d040d07f60be83a8823f05f4482402b84c609c4015827503fa0aac200803d023e0ecc1dc841b098e134c13542af85560dea015c02b04c7102c1cb4177948e132c1a0402b83fa0f6c13a8427023e0474157826710ca1c5c41c871b0f4e098c0bb8a4d0972219c437802b0b6e162c26041fd90d220e40fe87a684e3000c4204263805e011408f811d055e099c2cb85990afe0c340158531090209c4131805505ce0b8c1df427586ca1e9c2e88275050e0abc1a988388657005c33e402b805e15fc186848100560cac14c43b1880a0ec21b2c7a710d226dc43641fb87fa2a5208fc11f07c220aa08fc3fb03f6047a186c30d06c90fee1f087a687a706140c842d7871a115a08fc3e110560b5c1e989f707c2047c3d343e393820df44e443e18f660f4a1eec34d0b390f564ed853d0a4a27fa1e9c3d31202216c3e843d3905616143d343cf85ee11721e6c4ed087d0eee54f82ca869f0d3c4cb43b1863e0aa208fc02f023d0e7e0be8a6a872f000c41c42c98f3a0ff44d54245858a0aac200833914720b2429d824486f7100441442d7855e0b5a1b2c3ff05310d4e2cc8531008a00bc45885970b2a15fc2c48271077609e21a0c2c1061209be1608a3913fa0aa2015c27104de119c171802a848b135c20d40c1848a0302073c24501cd0cf612285f08677091419e408f848a023a19cc24507c10cd612288f2863b09143ad4311848a24e2184c245094d0aa612282a8824b09140924025848a0092174c17d13f10b2612282ab07c20ce416442d793fe157416540fd81fa1942164c17f1365095612a8194857726c452642ad88f22242153c0570f91055623b878282a309140a8815500490a8612280a7076213ca139c1d90ad6174a134ca330b92136a131c2af0972163413c425387c616520eac14d0879021604281d4848b17b41348286847f097c28f422788ea117a111c4a508d21fc20eac4630355073624184850a3107260e081cd02dd06ae0ea81ab08f5069e0e481a6841f07bc50d41578312055a04cc4690131013e15e804e83bf0a7415341c580920c420d3c1c10445003e06b800e826b08f40ef822104c5035611f839e8037006c06a4133807a1d02093c1bf0add03be0dd844d092d039e161831f081103060938135004902ee2128209042e18d2058c6150a421862054c31b0bad025e0778a1480b7026c2d58096804f00ec0d9817d0b5d008e0178a848037193c51b8898802b02ec099801b002a0ed41dc84110826008c013805b071602a40dd81c71462136c1e985c905520d9413f40a98266008c013805b07160ee42088413041e02a202dc133004e030402d803b002e0e7407384cf098a02c45338645033f034c1918244815302a426d40e780b60e3c01140b38b5a172421c402780460dec02d803b004e0ee425a839d01ce067c059895f13ae09c41588a5a833f016c01d801707720e740cf40e7804600ec1dc84b5073a039c42e837b115a253406f82e9067609ca073c05b077226f2011c05b00760ee41ce802301ce21744d388ad07ea2532073c02300b600ec013801707720e74073819f90d2067c4ab83f503f2036446c8888833f257c43988bf03f2236432740e7896a02cc4af8873117e275c158827103f2160406e8599126e0b24267838113b102ce0598815107e21dc174827306fa0cd2059c0e712c602cc44d40e787ea09c453a88c28183121c24184da8167037c2ed40998a2a1812011c05b007610540b880230d22021e0598948804710441dc84130046026454186030076016c0b8813b0036009c25a839d018209c42c385810f62166407388b5027602640118a830772180c043805b007605c436240e781ce069c36240c192a6225c0b887d11072037c25685db127a25541fd80c0804700ec02d81710266136c1e08487033e1b140118897038a254a107c48700360ed41dc841108260f4c15484a7040b0c7453341c5881600f400d8027002a0ed41dc8411082612d43e8883901be12b42ed893d12aa0f4c154860d04fd008e02d803b0036009c2088413073a09c42c385810f62166401188b5034f20443da83cd1372158452688bb0f0a22da011c2e9073a009c13885810b32161c3d8857d0b12102c01e805b0822104c43287f5137229c43a9820f138225dc327892d0cee0af40118a66833f05c44a48999114e039e17486c4818300c4043864080b713341dc85c50176131c26b8099007604cc00b839d01820b1416182bf072e02c426d805b0682039c43488b9142e00c2073c6470c86192c27e89d0818313341dc85c50176131c01d8133003600541da8411082611c41ce82a9016209ac306853f04fe121c26d80c08163102c177405b87720a84156803b004e005c1ce80c114ce0b7c17b80e700b624d44b380b11189039e42787ad0b8220fa02dc2ad01ce258c4a6892111360e0406e805a81cf09c42c08599055a07e40738a7d0af50306382874d0ef21c9c39887990ec2)))) (q (q (ReplayFast.packedGroup 6 0x1064239830908bd06d615e84011472002c01d8a9d028605b424540198cfe050c00c828f05c205d4519885d147a2532068c2bd0802002c068815f0369052649a8149032906d60de81cb02de19fc22d415f849a092421f40d18016102c01e82bd080228e401d816d00e228d404d86eb003a00840378073028605d40cd80d10bc206d41478281079210d40af8645046607460a48934836b0af40b587ef01fd034615e817501a1066e51c892704c2096c0ccc9e103a90346205803d057a100451c800b05f2040c082806501ee26940cd851f0332093c0d480d1029306d40a48874836b038c06b88f68353147c49a80d1870203420cdc4730a8d066628f837f126a065605d862b0c4618b40ed862082ff218c4d688b307ea254205ac2eb016a21620b6c28f02d905d61db80fe82e7187c282861682db013c2f1416b89ca0e2c28e4161851e19120afc47314fd056e37086dd09fe1ae20a4c0db104d048630884e10cb502ae01d8437039e18e405580ff851e09fa05cc0b9102e038443a40f994fe0f2205fc0bf03f225944b0889f0562118205fc87b108a21d401187ae815b0e3c36440a38bb205e4046409381f213b41b94045851e0f22019c065018d003612689e48017002c483800d001609aa006c00b10ae00342f28185001600cc3f3805d0a7a295405f402d864a23a2006c0a3001a002c07f80a90e821d0c02282ab06720c7418b802d0062225414789a9121214fc2e181b505da026a016c00d001603fc02287cf129a05b4049815b0a7a29542aa802d0096002c26b82bd055e25440c88195030a299430985070c1d0116005892b006603fc054800d0f9e25344688161015a14f452a8255008a254207fc00b01fe215a016c39d0059045602588a881ff002c006894b001a002c0b6809301fe06a446840ff80160034025894d057a22a40c283408147002c42b400d801600340a4885c801b003400588e30fd9003600585531339002e006882b001a1f14006800b063a00a454882b112210036051800d0f4d028e005840b007a0914005800d063a03fc40188e30fa50036005840b007a09141c9816d051e19c2005c00b0f8a002c487800b1056002c0098903001600a400682b103ad0036006891307120af40b28a570096178445480e501d2231a006c2bd0796155c48884e514de12fc0cd89188017028c3fa800d001603fe15886568017028c4dd800d001609dc0c28a6f0a7a12fc292859701fe0b2a051c00d05220034005840b007a048405187f704ee06140b9838302d60f2c2db87fc81ff0a543d240a38242002c47a800d057a102c01e80a30706057c07f8277030a05ac1e58557034e13944a2879312ba07440ae89db022a21442ea8a3d075a0e8417a853d117a0b8c02080430a4a130c0ba819911e105ae47a80f713a205fc2e7415f82be17842f280ed02da0e4c0d488f88147002c00680a304ee057e0c287688147002c006812102be0614051415f8bc2179408280ed02da0e4c47c80d90c1d0486006800b07b604840b6816b0bc209dc07687bf02be06a606c861082e700cc02e853d097e14942cb87a5052a0b32090c00b001a04840b5c18514c504860b085e104ee039407688ed01d303641878058814700cc08a8a6f1486048429e400d90ca028c185837d05620034005804b057a29342ca859110d20f2c0ef85568147003400580a30706219c434886f079616da051c7a702ba002c006840b007a23d402582bd0026109c43485e50796062c2ab828310ce03dc2db81a709d60da41b682fd128a0ce43f9816b0cc619d41f6867303d207bc1c8866d0bee0f1411b80a30b7a1544074416b82d607b443780d108321a6a006c7a700160f6c0b0816d03520df415a8a4d001200342cb859b0a5e0d3452a83d30616012c15e85e11152299433580e5104205cc06241df879e0a0a0e9c2f706b906a600587a702c2052441e8277030a12dc14a8a6c82430a543ed400b8016004c4bb400b854a00cc00982b703be05ec428826702ba276c2ea848d05ea14f451e83ad0742002c02085550aea0b8c197832d0242074c35385430a8a159c0d487590bf214ac12881f50439099e15282b7052200cc0ae89db05ea14f4521800b007e149414a82670f72156a133c01312f1077e009893c82ff099c0bf81de856f004c3ec42b58576280a152c01310910a4654589da84f7140c0e74279914a0cdc4c8426b802625a2133c4cf00d1058e0be8a8682b7294c030803311fd02d606d881e8027004c18640a58062035c44140a18652091203ec2ab06720c6415783b5077a09aa022c17f056d004e009811d00fa0d44015835310be294c1b285390b021f7412287ec802700ac3f3807d00560d4c00982911339004e02282670816109c1ed8a530142125451e85350a72056c23385890a62128452c827b147e029416882b5121a168c2d280130b660e541d7407d80fa00ac4ed85390a621f9c0ae854080fb0d1c1a9802b0fce01f415283db0816109c022803500ba28f405084950a6a14e417182e702b6058c25085890a6209e413d8a59056a029417d80b486cb1d0442f86fc86a700ac4a44347805625241868851068d09be073826e86a300ac4cc43478056229a1a0ca6311fd0a96015899d061a00ac14887e684db14344f241c584e2029a08dc2a500920d02049c393068e1fb2047c11b0076) (q (ReplayFast.packedGroup 6 0x3cc0e781af0fae104c0be835880430a743f5401b805e00dc01a879a802f05f40d081bb038e037c0b78772802b002c00c817d002e100420f800b003205f400b82bd0802006c264801504ea28e453388e905b2182a00dc017001600640be89ee802f002c00c817d057a100400b84c90826133c00d82250ad204fc2d681e702dd006e00c8017099e100400d80b513c9006e00b8019099e0e3c00d401f853a050419f82de8037006400b82bd0802002c00f80df099e104c14e817d004a28c400d80c3060e056c0108652804b005c209800b003205f40d78a0d057a10040b184cf05f210e418386c907d203fa010c533104e00c4445401b884207240b789e1029a110a00bc01f053a002c00c817d057a100451c829f002e06740d7812b0276006c11080d50c72009407f807b0206032a00dc00b003205f414f8017027604ac0d7819d073a0af42008a39003e0a7400d802109c6139c5338639004a01dc16d827a8043100400c800b02fa0a7400f829f073a005c0d7801b144208b200dc2bd147216b421f801b03ca146200dc19d144a08cc0108533045a05fc12181cf01d6006c31f87c1004623ea022c045003614cc31f882707ea222a00bc00b003205f415e8401003e037c00b802d0461008628c8020802f002c00c817d002e007c06f8401009e096412e825f009a2884117404d857a28e42d681cf00b6041c086804c80b70a3c18386c8809f006401dc00b02fa08c2010c2330089007e01d8019001606cc0be84d508260e6c010801e80770af42008019001606cc0be88a1053e08c41de802d002e007e01d809f051e28d402781eb027a007c07c4045817e05fa00bc017153100b621081e700e10066016800b0032012c02d80df00e601e4022831080f3016c0058019005a037c03980d308020af405d804b147201e4209833d0612299c14782d904fd01e60b981b480e70af42008a39077a0be419280ed119e0cf407580c90bb201e400b802100e606dc44882330a32020430e4073827a07b40f382330a320204058893480b7100405a800b057a28e400c83bd0076052c039816d0362016a016c401057a002c17c8019077a28e420b840b073a0bbc01681390252012c0128085008b01ec022408588020af400c84170672002c09481390096009416e82f9077a28e4205839d05de00b41028327095e10fc0328185087216b405a80bb082a04dc098807302da0d3c170817503e2043c1308085022209f404a837f0156093c0e581d504261b7a04ac10f03a202541d38a3b10f5021649a836b010a15dc36e4081817224d203cc0a3096207fc2d6844e8033020415e84011472006403c800b05f2075c08084ab0bc206240f581348103038400c8079021604042f0818903d6171c147808114660dfc066854c81c301e400c810901c2132c0f180e1098a132c15e84011472002c17c80df0216040402585e108be06240f5813f0dd2106428e85a7086a0b6414140e1857a042c080804b0bc2146c28f8435041e0a0a06fc40b007a04cc38a872b10a21db2066c0df102a0384439407980f20524066801902c2108425585df119e03b41908262833318ec31982090c5105e635482150d69033603c82bd0292006400582f9084212ac0b080cd01da1b52066c4011472132c2628325014603320a4c079057a100400c800b05f228e405a84ab026b058408ec0ed119e031c19184a90346089c195411183ea086c35282130d5502ee2ec81790dd501e6005804b00320af4200841b053e0a7403c81b7018204b405d811d036e02041bf80d301da233c09a8110823b06dc28f8517020617641c280fe8177012c15e810f020a299405d80810466176421a80cb00f60a0a040c9350172048404040bb80960af453281a90a3102161b586de810323144b3887d10a2276203cc19b0802106c14e800b003201e404081030bbe17841958185140e03240f480d302420dfc0cc4081822203dc07680d3040202ec1b5865280f3066c200841b053a0a7c005804b00320af4205810f020a299422d81db024a21ac03c86eb00f605241418435046501e6200841b053a002c08e88cf00f217640518233088e24d417980b9010a18a40ef8465010206ac31e40858c5a193433080850be9077e10b862883bb1924211863683b70cac06481608337100420d829d0b6a014414f800b0096006415e81db03ba04940e4812f034604640cd8a490a3d077600580190802106c14e85b503b613dc0ef81030bc20cac06480d302e20a3c0ee843503dd07d63248631042218920f7c28f0662192430086430476192a0efc11101da0586069816083b70414147890908d6032434540bb81761884316820d0c45075e0808a9683ab1acc333835b0d6101fe18f807e83970e041c1841d10e228444eb404d809a0e3a0dac2a71255050e060829e823306fc08c8071028506660cc8934835310d42df419991fa201c4b3887d005e01aa068c1c701a1065649581a9125d051628f84e3108d03460dd816f03ed006600c8401016b0af40af8a96815702d4495409b839e0a3c02740198032067400581b100e70af42008a39001602ac03781cf128a0f4421e4071839206640b7401980160344038803b057a108400c407180160af42008a39036a0724068892b00760be4205814b02da01c451a809b016a0074010807302ea1bac0a2819b032a) (ReplayFast.packedGroup 6 0xea02dc0f70582194408783a51289014e18e80150016004c1ce8052808b10040164037802e0b0400a800b080200dc272851b0a3202cc2d68439070e079408f83d708a60a140518044806f005414680368047008c06986310c92083431b40378016100402d8017063a0054160801308360a7c14e817d007600dc0ac8421039204b4038812f023207b40d683d708b2114c0468063086a156c01f85830f8e0bd4417406381ee0c1201bc013002a002c18e829f02fa00ec5198a25006d00ee4c98929130612f436b4037802600540058401053e03dc0be841b053a19fc3738185009a0214005817d002a0b0400987eb006e00ea029c2050df61cfc3aa80530ec600bc1c183aa80b7100400583b5002e0ef413784170d29008e4178925123621444464017801602040be8017002a004c200802309761084096841b053600b4038807b03da14642ec801505120442011c00b002a02040be80170026016c011828900f6100420d829b01aa28e452382af04c2040c087865100c6251407586eb0222050c03782ad036e0cc451989828047016c00580150102005c0098401073a0ed41de8139082e0a24162807d067228e40598023095e0c9419382dd0a22136c0a8826880b7004c00a80170102020c144805b03ca28cc4bd405b801619fc00a840108360a2414d817d0026016c28c851f0bb201e202dc00b002600540be807b05120abc02d80858bb2160a02dc0150512002c0be805a81070b1404084170672002c00b81cd002a100405984e314ce020409c812905ba046a040c01505121a52039c32b14690096200829b0165005e00b82ab0802009420d404992de213c4c582c7128500ee33f8078804f25d442a8947058e2642012c00b002a005c00983bd076a0e7415583390a7e1c4c37d84950e7d005e00a828d002d00864b783831305005e013800b004a005c00a80130042090414f817d124e02040394021804e002c0878025002a004c01d817d00e60c1c01040278016009400b80150026009c01d817d00e601240968081946601fe42789831316250c20789288093002c20082c5002a01fc02480630cfe108427984530cdd01fe005817d14420b1400a801300f2160c0ca403b802e0a7a013c025002a004c01d8073071e009a01dc03b0016009400a801302fa06cc27d89751312215413c89468077002c00b8015002600ec01b811100f724ac417892f058e246a03cca65022206140264025802a0a3424e802508020b1400a8079088e112433c84f280f3002c2008a25144218bc16280150026125c0df81bd09e6114c1eb843d030a160c026407392ea262442a8991126a038c02fc2b100bd00960058017004a28940be801500b700dc022404d925220bc50887c6808b002c20082c50906005420d84390b5a10fc14e83d7149201940c5808f0656033c3454037858a100414f84390b5a05f41eb84530145009e36c802102ce1ada010c6cf0d9a13e43654019871e0c1c3494017802600541ce800b004600841448401058a09c40598a2109e6029c1508455082e00640168269002e049a011c96f0fbe260c4c580231285005e144839d021e042401388cf0f6e0114198801706ce260200cc01508020a8c0598a2100260a241ce822d0b060062010c01507ca10040108417022d008600583bd0c0a289400a839d0026100415180b3144200841148018804328943028680803324ac4178925125e246c01a8a84802b002c2058015003217cc15e83cb0aae129420088e714720ee417c8021034e13940a383ed115e11a433f862708bd008615e84010796239c2ab8a390772179417c89e504da1824287854b028a05a40a383010ca9006620585f3002a100400583b9057a0f2c2ab88e714720be400c81a709ca13ac0a383ed115e19fc14182fd02ae124200cc0150802002c1dc89f9057a0f2c2ab88e714720be400c84e3003f0f2c15e804b02ae0a0c235812507da124c24781cf0602117a00cc2bd0796239c2798455088e0af41e5804b050606e423581c1024a0d5a00ac00b00320054157840103fa02a4205801f0376071c01e871501a203bc0b7892b0eee0294090401f8032005420088f50556007c269841a803f002c00a82ab05f214fc19c401980160ef41ce801505f2102c47a801905de14fa00cc5d70029005e0b886db06fe1b7c2ff833301050056005801902fa100401b841f009a0af400582f9003205f401b8017002a008400f804f880228e414f84d50685007e0be82fd0a0605bc1cf801e809b00dc005801902fa06bc50681c3002e005417c82bd053e1354264845f05fa03fa01bc01500160064026800b0042005400c82bd0802104c00b8a39009e035402d803700e5016e12e8018809f0af42008a390016006400b8413053a008400a804f006e016c039c63901fd016e0af84ed06f100de15e84011472002c1b482fd006e10fc533824300fd013e00c8413001605f40d782308043002c00c817d0802008420f800b0032008400a804d802e002c15e84011472081201bc3030135009651282f1027d008600580190042005c00a836f053a05f417c82bd053e1354264845f05fa140c1b8809301e6073c0d78a0d01fd00860058019002e00541b7829d057a008427684eb14ce0bf4281837101e6073c12e80190016005400b802109da0dbc2758a6705fa140c15e829d06e2))) (q (q (ReplayFast.packedGroup 6 0x1c4c2403392120d7c2f0402783061a6a008c559130a00444b881050ef5009628f851b03ca138c24c4023871a134411f40218cca0d5434e401d800620f200dc00312a9006601789ea802b0afc02584df05620e042ca801506c216440c283c10bc20d8c14140178566001200ac2bf00960e0415c84df0b3616541b085730b220f042b88283052e074a009c2531499003600d809c8017004c00a801700160ee41d9840b004a003400c84e508020e2c07b85b506ea05da00cc017001600542058013004a0064200800d003a0ecc1628a390142009c0118419066a09bc234828707e200840a3806f0d15008e013800d0032100400b801d00160b1400a840b0026009451c80a1050e00cc4938021028e01d403786eb004500ce00a80130016005c16284010816009451c80a1001a0ee420d829d050e03dc00c83f107de22bc195867f0ab610d43f581b5021e042c0ee8a7300e6127a013c015050e1a5200ec2c503160f3200cc00b002e00cc14e83b9076600542058013004a05f4162804f05d200342008a3902ae03dc143802707e20fac0b4801909da10d407e4019858a26941bc818b05fe17ea006c0150816004c012803b0032131400b8401058a28e400583b30996117c1dc811f001a0354050815704c2096c07a804700ee042405782d905aa0a1c19c834f0832067c30d40198802005c00583b90076291c00a840b0026009408f82c5001a035451c815704c2096c07a8047021e019c07586eb0032153c21a828707d50066023801700160ee452380150816004c012811f07660b142008a390a2e12cc14381b5091e044422f80770285003600a840b00260094024800d0996005c20082c51472002c1d984c508be0ee408f805101420064111801d08320ce416e8036803b088c0ab82c5076600740b4814701ea011c033828707b20faa00ec22302ae0b140a087a30a96019c07885b1033e187200cc00d002a102c00980250092132c00b8401058a28e400583b3098a117c1dc811f014601440508557134a006420c833905ba0b6400e8037806e00860a380470249007624983e7036a17ec02380c100ca02bc05b819f0089006600b800b002a0ee4006811f058a100402484c501460a1c0da86890d0a082c30d400d80920b1400b800b080200542058013004a28e405083b90032112c01084a513ca17640068a290cf6007450684190672031c1934021802a004c00b840b004a10041628a390142012400583b3077226940c580650956008420c833906120c9c08e80c700ea051a010c00b0092005c16289a5031612ac00a840b002600942008a39014201941dc89b30c3a032c12780210a5202ac42580290b3d006616280170016100400a840b0026009451c80a102fa0a1c00c4049802e002c1748015009a0a1c0da83f102d20122026c0170076002c174801509260a1c0da8049802a102c0098025002e10041628a39007601440058157039e011c1dc841b053a0ba405080eb0dd6008c088806f028500ee00b8401058a00542058013004a28e40508287060e02b201bc28707e100ce1dc8196805b12240aa4027915e17ac0b4813e804300dc0718048802f0054010840b0026009400b80270a1e100416285ad08720f5c00580b31472014404c84cd051200b4029808f1286260c42788511145009e013840b002600540128021002e00cc0b58015004e1004210840b0026009401082c500e2078400b84cf098a028c144807b02f20662019c4210392142c0f68a4913c2053421d4027804e0084019816a804f102c0098015004a005c010803b0066133c26684b500f6009c1428a328093036c40e40338816004c00a8025002e0084285851309061004005803b099e133416280510b5a10e44d284ab07ae0614026808f036e04fc195841906720a2401980fb01a601163188625041218da019c033024500ee00a8285002600542058025002e105434a402792de262c4a1884f13060c2c01a837d01c61f92010c0150816004c012801700420c740228027058a0264200828900a60122010c00b0816004c00a8025002e018c01d802080c700542058013004a005c0228021804e0b1404c840105120084029c02d146500ee20083b5077a104c1374027804e0c74009801505120084005840b00260054012801700a6009c01d82c1080228e451981ad039210840a785cd08521164224845309b205f44d98a0d0582156c21a8062804325bc3ef8993109e008402dc441059d00ee5128a31143e11a40b1813f09b2106407340278816004c00a8025002e016c2008079058a0cec0138a1f051210844f2803a80f3102c0098015004a005c02d8053001601e40be8419025e009c145807e80f3102c0098015004a005c013805b143e0e3c14486930d2e1424344405b80a6004c00a805b051228cc024405b8816004c00a80251502005a029c40b002600540128017001610041da83bd082609bc029403b8db200ec0ad4053802a102c0098025002e01162098401058a0ce40e280b28077140435a4025807a1d4200bc0150802005c160802509ca02cc52385b4806f20bc46480d9124900962008025083600940298016804b002c01282ab002a0a3401b849d002e0b04009804514660a7c0be803a804b002c00b8015004a13ac2428a67058200dc02284ed05560a74146849d0026016c0df825d04d2) (ReplayFast.packedGroup 5 0x22c3c08a1d105a211425a8068800f0054006883f000a102c003801d002f09dc2df818507820b92003c30b000a0ac416585990a62001c2ca4013802a255a008c01300210056006801f001a20e4006801514a215e200ac015000a003413b8a6f0a7a29540c28193097e165c2bc82cf043e141c4ad83cb0b6e257200ac00d0b7220e2009c2b3002a08e2002c00d12b2002c006895b056600340028838801b000c0068019004900360068019004500364dc80190026006c3a780170f560aac15980150f5e293c1a482d705c20c640068039047a1e7a00dc019002e102c01e86f1002600b43d587a1055626e42cb80150ab21ebc266838d0696158c3ce40138032005c3d4801b00261eaa00dc017003209943d489b90b2e0acc2bf88250f36130c16440198032006c0134019805e102c13282b31372006404e85970b3629542b9855913fe119c1fe802105a60a62010c559030e239449d819107be012a00dc01b006200ac005897e803700c447a801b081600f4005802d00422a4a00dc031009200c413b8185008a002c4e0885102f600bc005849514de28f41ce853505c2011c3c789e70986126c477891701b20c3c0ae848d115601b400d80e9008609ca025c04b07f20a64216842b09460e442c7404b88fa11fc2174045808a00c4024c00b13920f8c1588444808b09dc0058045098600c40234045830a0112023c9c110a222ea022c00b006220143a9853500ae1e344774031805e2132016c5bb0ada0c5415582c30552100c1d8800b04ee0bf412588db09e2080c0c6834502a611b401683ed0b7d009e005886c804b00ac3ec402380161fea010c2b11391007e015893c80370184507818e8023000c4ac80450036000c00880210046257441c84d1071a097c28d84dd0562011c00f8247045606cc02f8031113a220405e85cb03f5007e01584d1071a1524343801f0af21f32011c31b01da233c50b81f300461f5442283f70056251c53785e10a7a061450c4023871a293c0118a2314f2124c0484021800620e401080030306187402481b48043011400d82b1000600440d2831b01da233c01087d5108a24d444f8a210052037432f8a4306aa181a010c31b119e03b41c681830bb20084013401f89a20e3412f851b09ce138c1038025045a08ac1d98137003d012606b88d2808f06044ef822c8023004401bc00312b1001e0b283f30b42001c02a4011803600440228003006e0ac4015893f0f9a0df42224037805620da008c003008a006c01b883b149a165c185837d0562261400885ee806f006c022803712a501160018948800f001c1ee403b82ca177201bc2b106fa0c2c5268a430b2e)) (q (ReplayFast.packedGroup 4 0x400c8007057200d4132805d0b2614f41898525003615942964007802e099400a80370002006415c8009000e0c2c2c94001802e00d400a80f7000216ec3a781b50bb2061c035801c8003005400b800901ee00d4000801307860f1c0084001802e0f54006803500ba14f4292852d03e6000404b801a8003005c01a805d0a7a14944f981130772001c00780d9036a05f41cd800114750076516801a80030004043401b8002237a00cc0011335005e0008948802b00044d0401380022672008c00112d100360008906801300043f3400780022662002c857000300343e8800d005600540008837128605942bc8a1105ea0ac40c2803f0ab62502000c005001a001c53785390a6214d44f3853d06ee00a415f801102ca02242bc805b1422281400081d905260a541588a5f030a08d400480410086103428385e104ee04541d180e50e8e1d2446a8059018a14dc50582190bce095a008c00d0025001e00a800d107e059400282bf000e004400b883d05620b2c2cc853114da061408a881b062600ec1dd4017802a09dc2df84350b75004600680050816210c00b80111079005e00a80170009001e00a800d107e059441d8007107a0ac4526837d0b2a16445368185051e00ca003c00d1076001c4218015107e05940028277030a06441fb855f13e2) (ReplayFast.packedGroup 0 0x6002c00280010816000e00180168003005c01b80150012)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok16209 : (runProg 6 (evenMask 217) (s16209,get4 s16209 0) p16209).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012556.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H1_R1.H2 := by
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
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z381 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z387 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z737 := (m.upC 14 0 [12, 10, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z754 := (m.upC 14 1 [15, 12, 46] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z759 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z760 := (m.upC 14 1 [15, 30, 46] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z770 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z830 := (m.sepC 16 (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z842 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z859 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z887 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z914 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z916 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z918 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z935 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z977 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1006 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1057 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1066 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1152 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1225 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1258 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1269 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1284 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1295 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1296 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1331 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1332 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1352 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1360 := (m.pinC 26 0 (by decide))
  have Z1361 := (m.pinC 26 1 (by decide))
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
  have Z1390 := (m.upC 26 1 [18, 10] (by decide))
  have Z1393 := (m.lowC 26 1 [27, 24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1451 := (m.upC 28 0 [29, 30, 60] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1467 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1483 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1489 := (m.upC 28 1 [30, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1596 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1621 := (m.upC 31 0 [29, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1878 := (m.upC 36 0 [38, 32] (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
  have Z1885 := (m.upC 36 0 [44, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1896 := (m.upC 36 1 [38, 52] (by decide))
  have Z1898 := (m.upC 36 1 [32, 44] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1960 := (m.upC 38 0 [39, 36, 46] (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2032 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2037 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2162 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2209 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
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
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2350 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2355 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2403 := (m.lowC 46 0 [47, 44, 42, 38, 62] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2407 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2431 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2438 := (m.upC 47 0 [46, 45, 63] (by decide))
  have Z2443 := (m.upC 47 0 [46, 39, 63] (by decide))
  have Z2449 := (m.upC 47 0 [45, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2497 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2552 := (m.upC 49 0 [51, 53, 57] (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2558 := (m.upC 49 0 [53, 57, 33] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2561 := (m.upC 49 0 [57, 33, 17] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2578 := (m.upC 49 1 [51, 53, 57] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2582 := (m.upC 49 1 [51, 57, 17] (by decide))
  have Z2585 := (m.upC 49 1 [53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2708 := (m.upC 52 0 [53, 60, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2714 := (m.upC 52 0 [54, 60, 36] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2720 := (m.upC 52 0 [60, 36, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2734 := (m.upC 52 1 [53, 60, 36] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2740 := (m.upC 52 1 [54, 60, 36] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2827 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2831 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2854 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2954 := (m.upC 57 0 [56, 49, 41] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2974 := (m.upC 57 1 [56, 59, 49] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2980 := (m.upC 57 1 [56, 49, 41] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3142 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3174 := (m.upC 61 0 [63, 45, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3219 := (m.upC 62 0 [63, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3276 := (m.upC 63 0 [61, 59, 47] (by decide))
  have Z3277 := (m.upC 63 0 [61, 59, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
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
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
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
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z4576 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4659 := (m.poolC true [47, 55] [32] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 47, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [24] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [58] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 9] [24] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [24] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [24] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 34] [24] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [58] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 39] [24] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 43] [24] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 45] [24] 1 0 (by decide))
  have Z6010 := (m.poolC false [3, 46] [24] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 51] [58] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 54] [24] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [24] 1 0 (by decide))
  have Z6038 := (m.poolC false [5, 12] [24] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [24] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 29] [24] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [24] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [58] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 39] [24] 1 0 (by decide))
  have Z6073 := (m.poolC false [5, 43] [24] 0 0 (by decide))
  have Z6074 := (m.poolC false [5, 43] [24] 1 0 (by decide))
  have Z6075 := (m.poolC false [5, 43] [58] 0 0 (by decide))
  have Z6078 := (m.poolC false [5, 45] [24] 1 0 (by decide))
  have Z6082 := (m.poolC false [5, 46] [24] 1 0 (by decide))
  have Z6083 := (m.poolC false [5, 46] [58] 0 0 (by decide))
  have Z6084 := (m.poolC false [5, 46] [58] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 51] [24] 1 0 (by decide))
  have Z6088 := (m.poolC false [5, 51] [58] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 54] [24] 1 0 (by decide))
  have Z6202 := (m.poolC false [9, 39] [24] 1 0 (by decide))
  have Z6206 := (m.poolC false [9, 43] [24] 1 0 (by decide))
  have Z6214 := (m.poolC false [9, 46] [24] 1 0 (by decide))
  have Z6220 := (m.poolC false [9, 51] [58] 0 1 (by decide))
  have Z6366 := (m.poolC false [17, 34] [24] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 46] [24] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 51] [24] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 54] [24] 1 0 (by decide))
  have Z6494 := (m.poolC false [29, 33] [24] 1 0 (by decide))
  have Z6498 := (m.poolC false [29, 34] [24] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [58] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 39] [24] 1 0 (by decide))
  have Z6540 := (m.poolC false [33, 39] [58] 0 1 (by decide))
  have Z6542 := (m.poolC false [33, 43] [24] 1 0 (by decide))
  have Z6549 := (m.poolC false [33, 46] [24] 0 0 (by decide))
  have Z6551 := (m.poolC false [33, 46] [58] 0 0 (by decide))
  have Z6554 := (m.poolC false [33, 51] [24] 1 0 (by decide))
  have Z6556 := (m.poolC false [33, 51] [58] 0 1 (by decide))
  have Z6569 := (m.poolC false [34, 39] [24] 0 0 (by decide))
  have Z6570 := (m.poolC false [34, 39] [24] 1 0 (by decide))
  have Z6571 := (m.poolC false [34, 39] [58] 0 0 (by decide))
  have Z6572 := (m.poolC false [34, 39] [58] 0 1 (by decide))
  have Z6574 := (m.poolC false [34, 43] [24] 1 0 (by decide))
  have Z6575 := (m.poolC false [34, 43] [58] 0 0 (by decide))
  have Z6580 := (m.poolC false [34, 45] [58] 0 1 (by decide))
  have Z6582 := (m.poolC false [34, 46] [24] 1 0 (by decide))
  have Z6586 := (m.poolC false [34, 51] [24] 1 0 (by decide))
  have Z6588 := (m.poolC false [34, 51] [58] 0 1 (by decide))
  have Z6600 := (m.poolC false [34, 63] [58] 0 1 (by decide))
  have Z6601 := (m.poolC false [39, 43] [24] 0 0 (by decide))
  have Z6602 := (m.poolC false [39, 43] [24] 1 0 (by decide))
  have Z6603 := (m.poolC false [39, 43] [58] 0 0 (by decide))
  have Z6604 := (m.poolC false [39, 43] [58] 0 1 (by decide))
  have Z6606 := (m.poolC false [39, 45] [24] 1 0 (by decide))
  have Z6609 := (m.poolC false [39, 46] [24] 0 0 (by decide))
  have Z6610 := (m.poolC false [39, 46] [24] 1 0 (by decide))
  have Z6611 := (m.poolC false [39, 46] [58] 0 0 (by decide))
  have Z6612 := (m.poolC false [39, 46] [58] 0 1 (by decide))
  have Z6614 := (m.poolC false [39, 51] [24] 1 0 (by decide))
  have Z6616 := (m.poolC false [39, 51] [58] 0 1 (by decide))
  have Z6617 := (m.poolC false [39, 53] [24] 0 0 (by decide))
  have Z6618 := (m.poolC false [39, 53] [24] 1 0 (by decide))
  have Z6619 := (m.poolC false [39, 53] [58] 0 0 (by decide))
  have Z6620 := (m.poolC false [39, 53] [58] 0 1 (by decide))
  have Z6621 := (m.poolC false [39, 54] [24] 0 0 (by decide))
  have Z6623 := (m.poolC false [39, 54] [58] 0 0 (by decide))
  have Z6630 := (m.poolC false [43, 45] [24] 1 0 (by decide))
  have Z6638 := (m.poolC false [43, 51] [24] 1 0 (by decide))
  have Z6642 := (m.poolC false [43, 53] [24] 1 0 (by decide))
  have Z6644 := (m.poolC false [43, 53] [58] 0 1 (by decide))
  have Z6647 := (m.poolC false [43, 54] [58] 0 0 (by decide))
  have Z6650 := (m.poolC false [43, 63] [24] 1 0 (by decide))
  have Z6651 := (m.poolC false [43, 63] [58] 0 0 (by decide))
  have Z6674 := (m.poolC false [46, 51] [24] 1 0 (by decide))
  have Z6682 := (m.poolC false [46, 54] [24] 1 0 (by decide))
  have Z6696 := (m.poolC false [51, 54] [58] 0 1 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 46] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 45] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 46] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 12, 63] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 29, 43] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 45] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 45] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 45] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 43, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 45, 46] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 45, 63] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 46, 63] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 29] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 63] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 29, 34] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 46] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 54] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 45] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 43, 54] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 45, 46] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 45, 63] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 46, 51] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 46, 54] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 46, 63] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 12, 29] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 12, 45] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 12, 63] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 29, 34] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 33, 54] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 34, 63] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [9, 43, 54] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 43, 63] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 45, 63] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [12, 17, 46] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [12, 29, 34] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [12, 29, 43] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 29, 45] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [12, 29, 54] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 33, 39] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [12, 33, 43] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 33, 46] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 34, 45] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [12, 34, 46] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 34, 53] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [12, 39, 43] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [12, 39, 45] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [12, 39, 53] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 39, 54] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [12, 39, 63] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [12, 43, 45] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [12, 43, 54] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [12, 43, 63] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 45, 46] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [12, 45, 54] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 45, 63] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [12, 46, 51] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [12, 46, 63] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [12, 51, 63] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 43, 45] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 43, 54] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 43, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [29, 34, 43] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [29, 34, 46] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [29, 39, 43] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [29, 43, 46] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [29, 43, 51] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [29, 43, 54] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [29, 43, 63] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [29, 45, 54] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 45] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 45, 63] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 46, 63] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 45] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 45, 46] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 45, 51] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 45, 53] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 45, 54] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 45, 63] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 46, 53] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 46, 63] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 53, 54] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 53, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 45] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 45, 46] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [39, 45, 51] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [39, 45, 53] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [39, 45, 54] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 45, 63] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [39, 46, 53] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 46, 54] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 46, 63] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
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
  have Z7831 := (m.poolC false [43, 53, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [45, 46, 51] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [45, 51, 63] [] 0 0 (by decide))
  intro h8 h21 h22 h24 h36 h38 h44 h56 h71 h72 h78 h80 h85 h98 h108 h120
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u21 := posOk (f:=f) (i:=21) ((cell (p:=z) (x:=20) (s:=0) (by decide) (by decide)).mpr h21)
  have u22 := negOk (f:=f) (i:=22) (fun eq => h22 ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mp eq))
  have u24 := posOk (f:=f) (i:=24) ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mpr h24)
  have u36 := negOk (f:=f) (i:=36) (fun eq => h36 ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u71 := posOk (f:=f) (i:=71) ((cell (p:=z) (x:=6) (s:=1) (by decide) (by decide)).mpr h71)
  have u72 := posOk (f:=f) (i:=72) ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mpr h72)
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u98 := negOk (f:=f) (i:=98) (fun eq => h98 ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := (R u71 Z300 71)
  have u70 := (R u80 (R u72 (R u71 Z381 71) 72) 80)
  have u68 := (R u80 (R u72 (R u71 Z384 71) 72) 80)
  have u88 := (R u80 (R u72 (R u71 Z387 71) 72) 80)
  have u104 := (R u80 (R u72 (R u71 Z388 71) 72) 80)
  have u16 := (R u80 Z777 80)
  have u27 := Z1360
  have u91 := Z1361
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have u5 := (R u37 (R u21 (R u1 Z213 1) 21) 37)
  have u69 := (R u101 (R u71 (R u65 Z233 65) 71) 101)
  have good : Claims4 f s16209 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R Z6873 u68 68),(R u1 Z3 1),(R u1 Z3 1)⟩,(R Z1494 u85 85),(R u101 Z2729 101),(R (R Z5063 u36 36) u78 78)⟩,⟨⟨Z471,(R Z7178 u98 98),Z471,Z471⟩,Z1814,(R u57 (R u27 Z3015 27) 57),(R Z5441 u22 22)⟩,⟨⟨(R u80 (R u72 Z808 72) 80),(R (R (R Z7524 u44 44) u98 98) u108 108),(R u80 (R u72 Z808 72) 80),(R u80 (R u72 Z808 72) 80)⟩,Z2211,Z3274,(R Z6006 u68 68)⟩,⟨⟨(R (R (R Z1144 u70 70) u85 85) u88 88),Z7782,(R (R (R Z1144 u70 70) u85 85) u88 88),(R (R (R Z1144 u70 70) u85 85) u88 88)⟩,Z2443,Z3635,(R Z6620 u104 104)⟩⟩,⟨⟨⟨(R u65 Z31 65),(R (R (R Z6925 u44 44) u70 70) u108 108),(R u65 Z31 65),(R u65 Z31 65)⟩,Z1527,(R Z2803 u120 120),(R Z5115 u78 78)⟩,⟨⟨(R Z511 u78 78),(R Z7257 u104 104),(R Z511 u78 78),(R Z511 u78 78)⟩,(R u101 Z1895 101),(R u57 Z3112 57),(R Z5507 u22 22)⟩,⟨⟨(R Z904 u22 22),(R Z7693 u98 98),(R Z904 u22 22),(R Z904 u22 22)⟩,(R u101 Z2317 101),Z3317,(R Z6083 u70 70)⟩,⟨⟨(R u121 (R u91 Z1295 91) 121),(R (R (R Z7801 u44 44) u104 104) u108 108),(R u121 (R u91 Z1295 91) 121),(R u121 (R u91 Z1295 91) 121)⟩,Z2551,Z3716,(R (R Z6720 u68 68) u70 70)⟩⟩,⟨⟨⟨(R u1 Z90 1),(R (R Z6998 u70 70) u98 98),(R u1 Z90 1),(R u1 Z90 1)⟩,(R u91 Z1586 91),(R Z2857 u120 120),(R (R Z5148 u36 36) u78 78)⟩,⟨⟨(R Z642 u5 5),Z7282,(R Z642 u5 5),(R Z642 u5 5)⟩,(R u101 Z1998 101),Z3180,(R (R Z5749 u56 56) u120 120)⟩,⟨⟨Z932,(R Z7736 u98 98),Z932,Z932⟩,Z2367,Z3415,(R (R Z6538 u98 98) u104 104)⟩,⟨⟨(R u91 Z1381 91),(R (R Z7821 u44 44) u108 108),(R u91 Z1381 91),(R u91 Z1381 91)⟩,Z2594,Z3811,(R Z6778 u68 68)⟩⟩,⟨⟨⟨(R (R (R Z272 u5 5) u22 22) u38 38),(R (R Z7014 u70 70) u104 104),(R (R (R Z272 u5 5) u22 22) u38 38),(R (R (R Z272 u5 5) u22 22) u38 38)⟩,(R u80 Z1651 80),(R u57 Z2947 57),(R Z5190 u78 78)⟩,⟨⟨Z690,(R Z7371 u104 104),Z690,Z690⟩,Z2117,Z3234,(R (R Z5849 u56 56) u120 120)⟩,⟨⟨Z1005,(R Z7758 u98 98),Z1005,Z1005⟩,Z2406,Z3547,Z6588⟩,⟨(R u91 Z1422 91),Z2656,Z3866,(R Z6853 u68 68)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),(R Z6901 u70 70),(R u1 Z9 1),(R u1 Z9 1)⟩,Z1501,(R u101 Z2740 101),(R Z5072 u78 78)⟩,⟨⟨Z480,Z7184,Z480,Z480⟩,(R (R (R Z1867 u68 68) u98 98) u104 104),(R u121 (R u91 Z3041 91) 121),(R (R Z5454 u22 22) u36 36)⟩,⟨⟨(R u80 (R u72 Z820 72) 80),(R Z7543 u104 104),(R u80 (R u72 Z820 72) 80),(R u80 (R u72 Z820 72) 80)⟩,Z2276,Z3283,(R Z6034 u70 70)⟩,⟨⟨(R u71 Z1193 71),Z7786,(R u71 Z1193 71),(R u71 Z1193 71)⟩,(R u80 Z2465 80),Z3642,(R (R Z6638 u44 44) u108 108)⟩⟩,⟨⟨⟨(R u1 Z36 1),(R (R Z6951 u70 70) u104 104),(R u1 Z36 1),(R u1 Z36 1)⟩,Z1548,(R Z2827 u56 56),(R (R (R Z5123 u56 56) u78 78) u120 120)⟩,⟨⟨(R u91 Z541 91),(R Z7266 u104 104),(R u91 Z541 91),(R u91 Z541 91)⟩,(R u101 (R Z1904 u69 69) 101),(R u121 Z3137 121),(R (R (R Z5613 u36 36) u56 56) u120 120)⟩,⟨⟨Z916,Z7701,Z916,Z916⟩,Z2329,Z3339,(R Z6094 u70 70)⟩,⟨⟨Z1330,(R Z7805 u104 104),Z1330,Z1330⟩,Z2558,Z3749,(R (R Z6725 u68 68) u70 70)⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R (R (R Z7002 u44 44) u70 70) u108 108),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,(R u91 Z1596 91),(R u121 Z2932 121),(R (R Z5155 u36 36) u78 78)⟩,⟨⟨(R (R Z666 u69 69) u78 78),Z7344,(R (R Z666 u69 69) u78 78),(R (R Z666 u69 69) u78 78)⟩,(R (R (R Z2033 u8 8) u36 36) u38 38),Z3193,(R (R (R Z5770 u36 36) u56 56) u120 120)⟩,⟨⟨(R u27 Z945 27),(R (R (R (R Z7741 u44 44) u98 98) u104 104) u108 108),(R u27 Z945 27),(R u27 Z945 27)⟩,(R Z2378 u78 78),Z3441,(R Z6551 u98 98)⟩,⟨⟨(R u91 Z1385 91),(R (R Z7825 u44 44) u108 108),(R u91 Z1385 91),(R u91 Z1385 91)⟩,Z2621,Z3817,(R (R (R Z6832 u44 44) u68 68) u108 108)⟩⟩,⟨⟨⟨Z406,(R (R (R Z7018 u44 44) u70 70) u108 108),Z406,Z406⟩,(R u101 (R u65 Z1698 65) 101),(R u121 Z2973 121),(R (R (R Z5323 u22 22) u56 56) u120 120)⟩,⟨⟨(R (R Z749 u7 7) u16 16),(R Z7376 u104 104),(R (R Z749 u7 7) u16 16),(R (R Z749 u7 7) u16 16)⟩,Z2135,Z3247,(R (R Z5869 u56 56) u120 120)⟩,⟨⟨Z1030,(R (R (R Z7769 u44 44) u104 104) u108 108),Z1030,Z1030⟩,Z2414,Z3570,(R (R (R Z6603 u44 44) u104 104) u108 108)⟩,⟨(R u91 Z1427 91),Z2683,Z3880,(R (R Z6857 u68 68) u104 104)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R (R (R Z6910 u44 44) u70 70) u108 108),(R u1 Z17 1),(R u1 Z17 1)⟩,Z1507,Z2784,(R (R (R Z5084 u56 56) u78 78) u120 120)⟩,⟨⟨Z489,Z7242,Z489,Z489⟩,(R u37 Z1878 37),Z3093,(R (R Z5464 u22 22) u36 36)⟩,⟨⟨(R u80 (R Z826 u78 78) 80),(R (R Z7547 u44 44) u108 108),(R u80 (R Z826 u78 78) 80),(R u80 (R Z826 u78 78) 80)⟩,(R u37 Z2290 37),Z3297,(R Z6066 u70 70)⟩,⟨⟨(R (R u24 (R (R Z1224 u8 8) u22 22) 24) u56 56),Z7790,(R (R u24 (R (R Z1224 u8 8) u22 22) 24) u56 56),(R (R u24 (R (R Z1224 u8 8) u22 22) 24) u56 56)⟩,(R u57 Z2490 57),Z3663,(R (R Z6650 u44 44) u108 108)⟩⟩,⟨⟨⟨(R u1 Z40 1),(R (R (R Z6985 u44 44) u70 70) u108 108),(R u1 Z40 1),(R u1 Z40 1)⟩,(R Z1552 u78 78),Z2847,(R (R Z5128 u36 36) u78 78)⟩,⟨⟨Z565,(R Z7270 u104 104),Z565,Z565⟩,(R u37 Z1960 37),(R u121 Z3144 121),Z5680⟩,⟨⟨Z922,(R (R Z7714 u44 44) u108 108),Z922,Z922⟩,Z2345,Z3353,Z6220⟩,⟨⟨Z1347,(R Z7809 u104 104),Z1347,Z1347⟩,Z2568,Z3763,(R Z6755 u68 68)⟩⟩,⟨⟨⟨(R Z162 u8 8),(R Z7006 u70 70),(R Z162 u8 8),(R Z162 u8 8)⟩,(R u24 Z1608 24),(R u121 Z2938 121),(R Z5171 u78 78)⟩,⟨⟨Z676,(R (R Z7354 u98 98) u104 104),Z676,Z676⟩,(R u57 Z2067 57),Z3200,(R (R (R Z5775 u36 36) u56 56) u120 120)⟩,⟨⟨(R u91 Z977 91),(R (R Z7747 u98 98) u104 104),(R u91 Z977 91),(R u91 Z977 91)⟩,Z2388,Z3465,(R Z6570 u104 104)⟩,⟨⟨Z1394,(R (R Z7829 u44 44) u108 108),Z1394,Z1394⟩,Z2639,Z3830,(R (R (R (R Z6841 u44 44) u68 68) u98 98) u108 108)⟩⟩,⟨⟨⟨(R u65 Z437 65),(R Z7022 u70 70),(R u65 Z437 65),(R u65 Z437 65)⟩,(R (R Z1735 u36 36) u38 38),(R u121 Z2977 121),(R (R (R Z5378 u36 36) u56 56) u120 120)⟩,⟨⟨(R u80 (R u71 Z755 71) 80),(R (R Z7382 u44 44) u108 108),(R u80 (R u71 Z755 71) 80),(R u80 (R u71 Z755 71) 80)⟩,(R (R Z2165 u98 98) u108 108),Z3259,(R (R Z5956 u68 68) u70 70)⟩,⟨⟨(R (R Z1041 u68 68) u88 88),(R Z7773 u104 104),(R (R Z1041 u68 68) u88 88),(R (R Z1041 u68 68) u88 88)⟩,Z2430,Z3579,(R Z6610 u104 104)⟩,⟨Z1446,(R Z2699 u120 120),(R Z4910 u78 78),(R (R Z6861 u68 68) u104 104)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z6921 u70 70),(R u65 Z22 65),(R u65 Z22 65)⟩,Z1516,Z2799,(R (R Z5091 u22 22) u78 78)⟩,⟨⟨(R Z507 u78 78),(R Z7251 u98 98),(R Z507 u78 78),(R Z507 u78 78)⟩,(R (R u37 (R Z1888 u5 5) 37) u38 38),(R Z3101 u108 108),(R Z5473 u22 22)⟩,⟨⟨(R u65 Z859 65),(R (R Z7551 u44 44) u108 108),(R u65 Z859 65),(R u65 Z859 65)⟩,(R u101 Z2310 101),(R Z3312 u120 120),(R (R (R Z6074 u44 44) u70 70) u108 108)⟩,⟨⟨(R u57 (R u27 Z1267 27) 57),(R (R (R Z7797 u44 44) u104 104) u108 108),(R u57 (R u27 Z1267 27) 57),(R u57 (R u27 Z1267 27) 57)⟩,(R u121 Z2529 121),Z3691,Z6696⟩⟩,⟨⟨⟨(R u1 Z45 1),(R (R (R (R Z6994 u44 44) u70 70) u98 98) u108 108),(R u1 Z45 1),(R u1 Z45 1)⟩,(R u27 Z1560 27),(R Z2853 u120 120),(R Z5139 u78 78)⟩,⟨⟨(R u80 Z603 80),(R (R Z7274 u44 44) u108 108),(R u80 Z603 80),(R u80 Z603 80)⟩,(R u37 Z1972 37),Z3172,(R (R Z5734 u56 56) u120 120)⟩,⟨⟨Z928,Z7721,Z928,Z928⟩,(R Z2353 u38 38),Z3375,Z6394⟩,⟨⟨(R u27 Z1377 27),(R Z7816 u104 104),(R u27 Z1377 27),(R u27 Z1377 27)⟩,Z2580,Z3786,(R (R Z6771 u68 68) u104 104)⟩⟩,⟨⟨⟨(R (R Z167 u8 8) u36 36),(R (R Z7010 u70 70) u104 104),(R (R Z167 u8 8) u36 36),(R (R Z167 u8 8) u36 36)⟩,(R u80 Z1635 80),(R u121 Z2942 121),(R (R (R Z5183 u56 56) u78 78) u120 120)⟩,⟨⟨Z680,Z7364,Z680,Z680⟩,(R u121 Z2102 121),Z3207,(R (R (R Z5785 u36 36) u56 56) u120 120)⟩,⟨⟨Z989,(R (R (R Z7751 u44 44) u98 98) u108 108),Z989,Z989⟩,Z2395,Z3519,(R (R Z6575 u44 44) u108 108)⟩,⟨⟨(R u27 Z1400 27),Z7839,(R u27 Z1400 27),(R u27 Z1400 27)⟩,Z2646,Z3841,(R (R (R Z6849 u44 44) u68 68) u108 108)⟩⟩,⟨⟨⟨(R u65 Z450 65),(R Z7029 u70 70),(R u65 Z450 65),(R u65 Z450 65)⟩,(R Z1788 u36 36),(R u121 Z2982 121),(R (R Z5408 u56 56) u120 120)⟩,⟨⟨(R u80 Z760 80),Z7388,(R u80 Z760 80),(R u80 Z760 80)⟩,Z2188,Z3265,(R Z5994 u68 68)⟩,⟨⟨(R (R u21 (R Z1066 u5 5) 21) u22 22),(R (R Z7777 u44 44) u108 108),(R (R u21 (R Z1066 u5 5) 21) u22 22),(R (R u21 (R Z1066 u5 5) 21) u22 22)⟩,Z2434,Z3619,(R Z6616 u104 104)⟩,⟨(R u21 Z1461 21),(R u37 Z2712 37),Z4980,(R (R (R Z6866 u44 44) u68 68) u108 108)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z6874 u68 68),(R u1 Z5 1),(R u1 Z5 1)⟩,(R Z1495 u85 85),(R u101 Z2732 101),(R Z5065 u78 78)⟩,⟨⟨Z472,(R Z7180 u104 104),Z472,Z472⟩,Z1817,(R u121 (R u91 Z3029 91) 121),(R Z5443 u22 22)⟩,⟨⟨(R u80 (R u72 Z811 72) 80),(R (R Z7532 u44 44) u108 108),(R u80 (R u72 Z811 72) 80),(R u80 (R u72 Z811 72) 80)⟩,Z2214,Z3276,(R Z6010 u68 68)⟩,⟨⟨(R (R (R Z1145 u70 70) u85 85) u88 88),Z7783,(R (R (R Z1145 u70 70) u85 85) u88 88),(R (R (R Z1145 u70 70) u85 85) u88 88)⟩,Z2449,Z3637,(R Z6621 u104 104)⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z6926 u70 70),(R u65 Z32 65),(R u65 Z32 65)⟩,Z1533,Z2804,(R Z5116 u78 78)⟩,⟨⟨(R u27 Z518 27),Z7261,(R u27 Z518 27),(R u27 Z518 27)⟩,(R u101 Z1896 101),(R u57 Z3117 57),(R Z5508 u22 22)⟩,⟨⟨(R Z906 u22 22),(R (R Z7698 u44 44) u108 108),(R Z906 u22 22),(R Z906 u22 22)⟩,(R u101 Z2320 101),Z3322,(R Z6084 u70 70)⟩,⟨⟨(R u121 (R u91 Z1296 91) 121),(R (R (R Z7802 u44 44) u104 104) u108 108),(R u121 (R u91 Z1296 91) 121),(R u121 (R u91 Z1296 91) 121)⟩,Z2552,Z3718,(R (R Z6722 u68 68) u70 70)⟩⟩,⟨⟨⟨(R u1 Z91 1),(R (R Z6999 u70 70) u98 98),(R u1 Z91 1),(R u1 Z91 1)⟩,(R u91 Z1590 91),Z2858,(R (R Z5150 u36 36) u78 78)⟩,⟨⟨(R Z643 u5 5),Z7283,(R Z643 u5 5),(R Z643 u5 5)⟩,(R u101 (R u71 Z1999 71) 101),Z3181,(R Z5754 u36 36)⟩,⟨⟨Z933,(R Z7737 u98 98),Z933,Z933⟩,Z2369,Z3432,(R (R Z6540 u98 98) u104 104)⟩,⟨⟨(R u91 Z1382 91),(R (R Z7822 u44 44) u108 108),(R u91 Z1382 91),(R u91 Z1382 91)⟩,Z2600,Z3813,(R (R Z6798 u68 68) u104 104)⟩⟩,⟨⟨⟨(R u72 (R u71 Z332 71) 72),(R (R Z7015 u70 70) u104 104),(R u72 (R u71 Z332 71) 72),(R u72 (R u71 Z332 71) 72)⟩,(R Z1654 u88 88),(R u57 Z2950 57),Z5201⟩,⟨⟨Z691,(R Z7372 u104 104),Z691,Z691⟩,Z2122,Z3239,(R (R Z5853 u56 56) u120 120)⟩,⟨⟨(R u24 Z1006 24),(R Z7759 u98 98),(R u24 Z1006 24),(R u24 Z1006 24)⟩,Z2407,Z3550,Z6600⟩,⟨(R u91 Z1423 91),Z2662,Z3868,(R Z6854 u68 68)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),(R Z6906 u70 70),(R u1 Z10 1),(R u1 Z10 1)⟩,Z1503,Z2753,(R Z5075 u78 78)⟩,⟨⟨Z481,Z7187,Z481,Z481⟩,(R (R (R Z1868 u68 68) u98 98) u108 108),Z3074,(R Z5461 u22 22)⟩,⟨⟨(R u80 (R u72 Z821 72) 80),(R Z7544 u104 104),(R u80 (R u72 Z821 72) 80),(R u80 (R u72 Z821 72) 80)⟩,(R u37 Z2278 37),Z3291,(R Z6038 u70 70)⟩,⟨⟨(R u71 Z1194 71),Z7787,(R u71 Z1194 71),(R u71 Z1194 71)⟩,(R u80 Z2471 80),Z3644,(R (R Z6642 u44 44) u108 108)⟩⟩,⟨⟨⟨(R u1 Z37 1),(R (R (R Z6952 u44 44) u70 70) u108 108),(R u1 Z37 1),(R u1 Z37 1)⟩,(R Z1549 u78 78),(R Z2829 u56 56),(R Z5124 u78 78)⟩,⟨⟨(R u91 Z548 91),(R Z7267 u104 104),(R u91 Z548 91),(R u91 Z548 91)⟩,(R u101 Z1939 101),(R u121 Z3138 121),(R Z5615 u36 36)⟩,⟨⟨Z918,(R (R (R Z7705 u44 44) u104 104) u108 108),Z918,Z918⟩,Z2330,Z3341,(R Z6202 u104 104)⟩,⟨⟨Z1331,(R Z7806 u104 104),Z1331,Z1331⟩,Z2560,Z3750,(R (R Z6726 u68 68) u70 70)⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R Z7003 u70 70),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,(R u91 Z1597 91),(R u121 Z2933 121),(R (R Z5156 u36 36) u78 78)⟩,⟨⟨(R (R Z668 u69 69) u78 78),(R (R Z7346 u44 44) u108 108),(R (R Z668 u69 69) u78 78),(R (R Z668 u69 69) u78 78)⟩,(R (R (R (R Z2034 u8 8) u36 36) u38 38) u56 56),Z3195,(R Z5771 u36 36)⟩,⟨⟨(R u27 Z954 27),(R (R Z7742 u98 98) u104 104),(R u27 Z954 27),(R u27 Z954 27)⟩,(R Z2379 u78 78),Z3443,(R Z6554 u98 98)⟩,⟨⟨(R u91 Z1387 91),(R (R Z7826 u44 44) u108 108),(R u91 Z1387 91),(R u91 Z1387 91)⟩,Z2626,Z3820,(R Z6833 u68 68)⟩⟩,⟨⟨⟨(R u1 Z411 1),(R (R (R Z7019 u44 44) u70 70) u108 108),(R u1 Z411 1),(R u1 Z411 1)⟩,(R u101 (R u65 Z1703 65) 101),(R u121 Z2974 121),Z5333⟩,⟨⟨(R u80 Z751 80),(R (R Z7377 u44 44) u108 108),(R u80 Z751 80),(R u80 Z751 80)⟩,(R Z2140 u44 44),Z3251,(R (R Z5870 u56 56) u120 120)⟩,⟨⟨(R (R Z1036 u68 68) u88 88),(R Z7770 u104 104),(R (R Z1036 u68 68) u88 88),(R (R Z1036 u68 68) u88 88)⟩,Z2416,Z3572,(R (R (R Z6604 u44 44) u104 104) u108 108)⟩,⟨(R u91 Z1428 91),(R Z2694 u120 120),Z3881,(R (R Z6858 u68 68) u104 104)⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),(R Z6911 u70 70),(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,Z1510,Z2796,(R Z5086 u78 78)⟩,⟨⟨Z495,Z7244,Z495,Z495⟩,(R u37 Z1879 37),Z3096,(R (R Z5466 u22 22) u36 36)⟩,⟨⟨Z830,(R (R Z7548 u44 44) u108 108),Z830,Z830⟩,(R u37 Z2291 37),Z3302,(R Z6068 u70 70)⟩,⟨⟨(R (R u24 (R (R Z1225 u8 8) u22 22) 24) u56 56),Z7793,(R (R u24 (R (R Z1225 u8 8) u22 22) 24) u56 56),(R (R u24 (R (R Z1225 u8 8) u22 22) 24) u56 56)⟩,(R u57 Z2493 57),Z3670,(R (R Z6651 u44 44) u108 108)⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z6986 u70 70),(R u1 Z41 1),(R u1 Z41 1)⟩,(R u27 Z1554 27),Z2849,(R (R (R Z5134 u56 56) u78 78) u120 120)⟩,⟨⟨Z579,(R Z7271 u104 104),Z579,Z579⟩,(R u37 Z1961 37),Z3155,Z5692⟩,⟨⟨Z925,(R (R Z7716 u44 44) u108 108),Z925,Z925⟩,Z2348,Z3359,Z6366⟩,⟨⟨Z1350,(R Z7810 u104 104),Z1350,Z1350⟩,Z2571,Z3776,(R (R Z6756 u68 68) u104 104)⟩⟩,⟨⟨⟨(R (R Z163 u8 8) u36 36),(R Z7007 u70 70),(R (R Z163 u8 8) u36 36),(R (R Z163 u8 8) u36 36)⟩,(R u24 Z1617 24),(R u121 Z2939 121),(R (R (R Z5174 u56 56) u78 78) u120 120)⟩,⟨⟨Z677,(R (R (R Z7355 u44 44) u98 98) u108 108),Z677,Z677⟩,(R u57 Z2070 57),Z3201,(R (R (R Z5779 u36 36) u56 56) u120 120)⟩,⟨⟨(R u91 Z980 91),(R (R (R Z7748 u44 44) u98 98) u108 108),(R u91 Z980 91),(R u91 Z980 91)⟩,Z2389,Z3491,(R Z6571 u104 104)⟩,⟨⟨(R u27 Z1397 27),(R (R Z7830 u44 44) u108 108),(R u27 Z1397 27),(R u27 Z1397 27)⟩,Z2641,Z3833,(R (R Z6843 u68 68) u98 98)⟩⟩,⟨⟨⟨(R u65 Z441 65),(R Z7023 u70 70),(R u65 Z441 65),(R u65 Z441 65)⟩,(R Z1737 u38 38),(R u121 Z2978 121),Z5397⟩,⟨⟨(R u80 Z757 80),Z7383,(R u80 Z757 80),(R u80 Z757 80)⟩,(R Z2168 u98 98),Z3260,(R Z5962 u68 68)⟩,⟨⟨(R u21 Z1057 21),(R Z7774 u104 104),(R u21 Z1057 21),(R u21 Z1057 21)⟩,Z2431,Z3602,(R Z6611 u104 104)⟩,⟨Z1447,(R u37 Z2703 37),(R (R Z4911 u36 36) u78 78),(R (R Z6862 u68 68) u104 104)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R (R Z6922 u70 70) u98 98),(R u65 Z23 65),(R u65 Z23 65)⟩,Z1519,(R Z2800 u120 120),(R (R (R Z5092 u22 22) u36 36) u78 78)⟩,⟨⟨(R Z508 u78 78),(R Z7253 u98 98),(R Z508 u78 78),(R Z508 u78 78)⟩,(R u101 Z1889 101),(R Z3102 u108 108),(R (R (R Z5490 u22 22) u56 56) u120 120)⟩,⟨⟨(R u65 Z866 65),(R Z7688 u98 98),(R u65 Z866 65),(R u65 Z866 65)⟩,(R u101 Z2311 101),(R Z3314 u120 120),(R (R (R Z6075 u44 44) u70 70) u108 108)⟩,⟨⟨(R u57 (R u27 Z1269 27) 57),(R (R (R Z7798 u44 44) u104 104) u108 108),(R u57 (R u27 Z1269 27) 57),(R u57 (R u27 Z1269 27) 57)⟩,Z2537,Z3694,(R (R Z6714 u68 68) u70 70)⟩⟩,⟨⟨⟨(R u65 Z69 65),(R (R Z6995 u70 70) u98 98),(R u65 Z69 65),(R u65 Z69 65)⟩,(R u27 Z1572 27),(R Z2854 u120 120),(R (R (R Z5144 u56 56) u78 78) u120 120)⟩,⟨⟨(R (R Z615 u68 68) u108 108),(R (R Z7276 u44 44) u108 108),(R (R Z615 u68 68) u108 108),(R (R Z615 u68 68) u108 108)⟩,(R u101 Z1995 101),Z3173,Z5736⟩,⟨⟨Z929,(R (R Z7733 u98 98) u104 104),Z929,Z929⟩,(R Z2355 u38 38),Z3376,(R Z6494 u98 98)⟩,⟨⟨(R u91 Z1378 91),(R (R Z7818 u44 44) u108 108),(R u91 Z1378 91),(R u91 Z1378 91)⟩,Z2582,Z3789,(R (R (R Z6772 u44 44) u68 68) u108 108)⟩⟩,⟨⟨⟨(R (R (R Z269 u5 5) u8 8) u38 38),(R (R Z7011 u70 70) u104 104),(R (R (R Z269 u5 5) u8 8) u38 38),(R (R (R Z269 u5 5) u8 8) u38 38)⟩,(R u80 Z1642 80),(R u121 Z2943 121),(R (R (R Z5187 u56 56) u78 78) u120 120)⟩,⟨⟨Z681,Z7365,Z681,Z681⟩,(R u121 Z2106 121),Z3209,(R (R Z5798 u56 56) u120 120)⟩,⟨⟨(R u24 Z995 24),(R (R (R Z7752 u44 44) u98 98) u108 108),(R u24 Z995 24),(R u24 Z995 24)⟩,Z2401,Z3524,Z6580⟩,⟨(R u27 Z1401 27),Z2647,Z3854,(R Z6850 u68 68)⟩⟩,⟨⟨⟨Z455,(R Z7030 u70 70),Z455,Z455⟩,(R Z1789 u36 36),(R u57 (R u27 Z3003 27) 57),(R (R Z5412 u56 56) u120 120)⟩,⟨⟨(R u71 Z765 71),Z7391,(R u71 Z765 71),(R u71 Z765 71)⟩,(R Z2193 u44 44),Z3268,(R Z5996 u68 68)⟩,⟨⟨(R (R u21 (R Z1067 u5 5) 21) u22 22),(R (R Z7778 u44 44) u108 108),(R (R u21 (R Z1067 u5 5) 21) u22 22),(R (R u21 (R Z1067 u5 5) 21) u22 22)⟩,Z2435,Z3620,(R Z6617 u104 104)⟩,⟨(R u21 Z1467 21),(R u37 Z2714 37),(R Z4981 u36 36),(R (R (R Z6867 u44 44) u68 68) u108 108)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R Z6877 u68 68),(R u1 Z6 1),(R u1 Z6 1)⟩,Z1496,(R u101 Z2734 101),(R Z5066 u78 78)⟩,⟨⟨Z475,(R (R Z7181 u44 44) u108 108),Z475,Z475⟩,(R (R (R Z1865 u98 98) u104 104) u108 108),(R u121 (R u91 Z3038 91) 121),(R (R Z5444 u22 22) u36 36)⟩,⟨⟨(R u80 (R u72 Z812 72) 80),Z7536,(R u80 (R u72 Z812 72) 80),(R u80 (R u72 Z812 72) 80)⟩,(R Z2219 u108 108),Z3277,(R Z6016 u68 68)⟩,⟨⟨Z1148,Z7784,Z1148,Z1148⟩,(R (R Z2458 u16 16) u44 44),Z3639,(R Z6623 u104 104)⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),(R Z6927 u70 70),(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,Z1539,(R Z2805 u120 120),(R (R Z5117 u36 36) u78 78)⟩,⟨⟨(R u27 Z522 27),Z7264,(R u27 Z522 27),(R u27 Z522 27)⟩,(R u101 Z1898 101),(R u121 Z3132 121),(R Z5588 u36 36)⟩,⟨⟨Z910,Z7699,Z910,Z910⟩,(R u101 Z2322 101),Z3326,(R Z6086 u70 70)⟩,⟨⟨Z1307,(R Z7803 u104 104),Z1307,Z1307⟩,Z2553,Z3721,(R (R (R Z6723 u68 68) u70 70) u104 104)⟩⟩,⟨⟨⟨(R u1 Z92 1),(R (R Z7000 u70 70) u98 98),(R u1 Z92 1),(R u1 Z92 1)⟩,(R u91 Z1591 91),(R u57 Z2929 57),(R (R (R (R Z5153 u36 36) u56 56) u78 78) u120 120)⟩,⟨⟨(R Z644 u5 5),Z7289,(R Z644 u5 5),(R Z644 u5 5)⟩,(R u101 (R u71 Z2000 71) 101),Z3186,(R (R (R Z5757 u36 36) u56 56) u120 120)⟩,⟨⟨Z934,(R Z7738 u98 98),Z934,Z934⟩,Z2376,Z3433,(R (R (R Z6542 u44 44) u98 98) u108 108)⟩,⟨⟨(R u91 Z1383 91),(R (R Z7823 u44 44) u108 108),(R u91 Z1383 91),(R u91 Z1383 91)⟩,Z2615,Z3814,(R (R (R Z6799 u44 44) u68 68) u108 108)⟩⟩,⟨⟨⟨(R u72 (R u71 Z334 71) 72),(R (R (R Z7016 u44 44) u70 70) u108 108),(R u72 (R u71 Z334 71) 72),(R u72 (R u71 Z334 71) 72)⟩,(R u37 (R u1 Z1666 1) 37),(R u57 Z2953 57),(R (R (R Z5218 u22 22) u56 56) u120 120)⟩,⟨⟨Z724,(R Z7374 u104 104),Z724,Z724⟩,Z2126,Z3245,(R (R Z5857 u56 56) u120 120)⟩,⟨⟨(R u24 Z1008 24),(R Z7762 u98 98),(R u24 Z1008 24),(R u24 Z1008 24)⟩,Z2409,Z3551,(R (R (R Z6601 u44 44) u104 104) u108 108)⟩,⟨(R u91 Z1424 91),Z2675,Z3875,(R Z6855 u68 68)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),(R (R Z6907 u70 70) u98 98),(R u1 Z11 1),(R u1 Z11 1)⟩,Z1504,(R (R (R Z2776 u22 22) u38 38) u56 56),(R Z5076 u78 78)⟩,⟨⟨Z484,Z7239,Z484,Z484⟩,(R (R (R Z1869 u68 68) u104 104) u108 108),(R Z3075 u44 44),(R Z5462 u22 22)⟩,⟨⟨(R u80 Z822 80),(R Z7545 u104 104),(R u80 Z822 80),(R u80 Z822 80)⟩,(R u37 Z2284 37),Z3293,(R Z6046 u70 70)⟩,⟨⟨(R (R Z1196 u85 85) u88 88),Z7788,(R (R Z1196 u85 85) u88 88),(R (R Z1196 u85 85) u88 88)⟩,(R u80 Z2477 80),Z3645,(R (R Z6644 u44 44) u108 108)⟩⟩,⟨⟨⟨(R u1 Z38 1),(R (R Z6982 u70 70) u98 98),(R u1 Z38 1),(R u1 Z38 1)⟩,(R Z1550 u78 78),(R Z2830 u56 56),(R Z5125 u78 78)⟩,⟨⟨(R u91 Z554 91),(R Z7268 u104 104),(R u91 Z554 91),(R u91 Z554 91)⟩,Z1958,(R u121 Z3142 121),(R (R (R Z5668 u36 36) u56 56) u120 120)⟩,⟨⟨Z920,(R (R Z7712 u44 44) u108 108),Z920,Z920⟩,Z2341,Z3351,(R (R Z6206 u44 44) u108 108)⟩,⟨⟨Z1332,(R Z7807 u104 104),Z1332,Z1332⟩,Z2561,Z3756,(R (R Z6727 u68 68) u70 70)⟩⟩,⟨⟨⟨(R u65 Z129 65),(R Z7004 u70 70),(R u65 Z129 65),(R u65 Z129 65)⟩,(R u91 Z1598 91),(R u121 Z2934 121),(R Z5163 u78 78)⟩,⟨⟨(R (R Z669 u69 69) u78 78),Z7347,(R (R Z669 u69 69) u78 78),(R (R Z669 u69 69) u78 78)⟩,(R (R (R Z2035 u8 8) u38 38) u56 56),Z3198,(R Z5772 u36 36)⟩,⟨⟨(R u91 Z967 91),(R (R Z7744 u98 98) u104 104),(R u91 Z967 91),(R u91 Z967 91)⟩,(R Z2381 u78 78),Z3446,(R Z6556 u98 98)⟩,⟨⟨(R u91 Z1390 91),(R (R Z7827 u44 44) u108 108),(R u91 Z1390 91),(R u91 Z1390 91)⟩,Z2627,Z3823,(R (R Z6839 u68 68) u98 98)⟩⟩,⟨⟨⟨(R u1 Z417 1),(R (R (R Z7020 u44 44) u70 70) u108 108),(R u1 Z417 1),(R u1 Z417 1)⟩,(R u101 (R u65 Z1704 65) 101),(R u121 Z2975 121),Z5366⟩,⟨⟨(R u80 (R u71 Z752 71) 80),(R (R Z7378 u44 44) u108 108),(R u80 (R u71 Z752 71) 80),(R u80 (R u71 Z752 71) 80)⟩,Z2162,Z3257,(R (R Z5871 u56 56) u120 120)⟩,⟨⟨(R (R Z1038 u68 68) u88 88),(R Z7771 u104 104),(R (R Z1038 u68 68) u88 88),(R (R Z1038 u68 68) u88 88)⟩,Z2420,Z3574,(R Z6606 u104 104)⟩,⟨(R u91 Z1429 91),(R Z2695 u120 120),(R (R (R Z4576 u36 36) u56 56) u120 120),(R (R Z6859 u68 68) u104 104)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R Z6913 u70 70),(R u65 Z19 65),(R u65 Z19 65)⟩,Z1512,Z2797,(R (R Z5089 u22 22) u78 78)⟩,⟨⟨Z499,(R (R Z7249 u98 98) u104 104),Z499,Z499⟩,(R u37 Z1880 37),(R Z3099 u108 108),(R (R (R (R Z5469 u22 22) u36 36) u56 56) u120 120)⟩,⟨⟨(R u21 (R u1 Z836 1) 21),(R (R Z7549 u44 44) u108 108),(R u21 (R u1 Z836 1) 21),(R u21 (R u1 Z836 1) 21)⟩,(R u101 Z2304 101),Z3303,(R (R Z6070 u70 70) u104 104)⟩,⟨⟨(R (R u24 (R (R Z1227 u8 8) u22 22) 24) u56 56),Z7794,(R (R u24 (R (R Z1227 u8 8) u22 22) 24) u56 56),(R (R u24 (R (R Z1227 u8 8) u22 22) 24) u56 56)⟩,(R u57 Z2497 57),Z3689,Z6674⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z6988 u70 70),(R u1 Z42 1),(R u1 Z42 1)⟩,(R u27 Z1558 27),Z2850,(R Z5136 u78 78)⟩,⟨⟨(R (R Z588 u16 16) u44 44),(R (R Z7272 u44 44) u108 108),(R (R Z588 u16 16) u44 44),(R (R Z588 u16 16) u44 44)⟩,(R u37 Z1969 37),Z3158,(R (R (R Z5713 u36 36) u56 56) u120 120)⟩,⟨⟨Z926,(R (R Z7717 u44 44) u108 108),Z926,Z926⟩,(R Z2350 u38 38),Z3372,Z6382⟩,⟨⟨Z1352,(R Z7811 u104 104),Z1352,Z1352⟩,Z2574,Z3780,(R (R (R Z6757 u44 44) u68 68) u108 108)⟩⟩,⟨⟨⟨(R (R Z164 u8 8) u36 36),(R Z7008 u70 70),(R (R Z164 u8 8) u36 36),(R (R Z164 u8 8) u36 36)⟩,(R u24 Z1621 24),(R u121 Z2940 121),(R Z5177 u78 78)⟩,⟨⟨Z678,(R Z7357 u98 98),Z678,Z678⟩,(R u121 Z2093 121),Z3202,(R (R (R Z5783 u36 36) u56 56) u120 120)⟩,⟨⟨(R u91 Z982 91),(R (R (R Z7749 u44 44) u98 98) u108 108),(R u91 Z982 91),(R u91 Z982 91)⟩,Z2392,Z3495,(R Z6572 u104 104)⟩,⟨⟨(R u27 Z1398 27),(R (R Z7831 u44 44) u108 108),(R u27 Z1398 27),(R u27 Z1398 27)⟩,Z2642,Z3835,(R (R Z6847 u68 68) u98 98)⟩⟩,⟨⟨⟨(R u65 Z443 65),(R Z7026 u70 70),(R u65 Z443 65),(R u65 Z443 65)⟩,Z1765,(R u121 Z2979 121),Z5398⟩,⟨⟨(R u80 (R u71 Z758 71) 80),Z7386,(R u80 (R u71 Z758 71) 80),(R u80 (R u71 Z758 71) 80)⟩,(R (R Z2169 u98 98) u108 108),Z3263,(R Z5974 u68 68)⟩,⟨⟨(R (R u21 (R Z1063 u5 5) 21) u22 22),(R Z7775 u104 104),(R (R u21 (R Z1063 u5 5) 21) u22 22),(R (R u21 (R Z1063 u5 5) 21) u22 22)⟩,Z2432,Z3603,(R Z6612 u104 104)⟩,⟨Z1451,(R u37 Z2708 37),(R Z4919 u78 78),(R (R (R Z6863 u44 44) u68 68) u108 108)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z6923 u70 70),(R u65 Z25 65),(R u65 Z25 65)⟩,(R Z1524 u22 22),(R Z2801 u120 120),(R (R (R (R Z5098 u22 22) u56 56) u78 78) u120 120)⟩,⟨⟨Z509,(R Z7255 u98 98),Z509,Z509⟩,(R u101 Z1891 101),(R Z3103 u108 108),(R (R (R Z5505 u22 22) u56 56) u120 120)⟩,⟨⟨Z883,(R (R (R Z7690 u44 44) u98 98) u108 108),Z883,Z883⟩,(R u101 Z2313 101),(R Z3315 u120 120),(R Z6078 u70 70)⟩,⟨⟨(R u121 (R u91 Z1284 91) 121),(R (R (R Z7799 u44 44) u104 104) u108 108),(R u121 (R u91 Z1284 91) 121),(R u121 (R u91 Z1284 91) 121)⟩,Z2541,Z3696,(R (R Z6715 u68 68) u70 70)⟩⟩,⟨⟨⟨(R (R (R Z87 u68 68) u70 70) u98 98),(R (R Z6996 u70 70) u98 98),(R (R (R Z87 u68 68) u70 70) u98 98),(R (R (R Z87 u68 68) u70 70) u98 98)⟩,(R u91 Z1580 91),(R Z2855 u120 120),(R Z5145 u78 78)⟩,⟨⟨Z628,(R (R Z7277 u44 44) u108 108),Z628,Z628⟩,(R u101 Z1996 101),Z3174,(R (R Z5747 u56 56) u120 120)⟩,⟨⟨Z930,(R (R (R Z7734 u44 44) u98 98) u108 108),Z930,Z930⟩,Z2358,Z3378,Z6498⟩,⟨⟨(R u91 Z1379 91),(R (R Z7819 u44 44) u108 108),(R u91 Z1379 91),(R u91 Z1379 91)⟩,Z2585,Z3791,(R Z6773 u68 68)⟩⟩,⟨⟨⟨(R (R (R (R Z270 u5 5) u8 8) u22 22) u38 38),(R (R Z7012 u70 70) u104 104),(R (R (R (R Z270 u5 5) u8 8) u22 22) u38 38),(R (R (R (R Z270 u5 5) u8 8) u22 22) u38 38)⟩,(R u80 Z1644 80),(R u121 Z2944 121),(R (R (R Z5188 u56 56) u78 78) u120 120)⟩,⟨⟨Z688,Z7367,Z688,Z688⟩,(R u121 Z2109 121),Z3211,(R (R Z5847 u56 56) u120 120)⟩,⟨⟨(R u24 Z1001 24),(R (R (R Z7753 u44 44) u98 98) u108 108),(R u24 Z1001 24),(R u24 Z1001 24)⟩,Z2403,Z3525,Z6582⟩,⟨(R u27 Z1402 27),Z2649,Z3859,(R Z6851 u68 68)⟩⟩,⟨⟨⟨Z459,(R Z7033 u70 70),Z459,Z459⟩,Z1799,(R u57 (R u27 Z3012 27) 57),(R Z5431 u22 22)⟩,⟨⟨(R u71 Z768 71),Z7394,(R u71 Z768 71),(R u71 Z768 71)⟩,Z2207,Z3270,(R (R Z5998 u68 68) u104 104)⟩,⟨⟨Z1139,(R (R Z7779 u44 44) u108 108),Z1139,Z1139⟩,Z2437,Z3632,(R Z6618 u104 104)⟩,⟨Z1483,(R u37 (R u21 Z2716 21) 37),Z5003,(R (R (R Z6868 u44 44) u68 68) u108 108)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R Z6880 u68 68),(R u1 Z7 1),(R u1 Z7 1)⟩,(R Z1499 u85 85),(R u101 Z2738 101),(R (R (R Z5069 u56 56) u78 78) u120 120)⟩,⟨⟨Z478,Z7182,Z478,Z478⟩,(R (R (R (R Z1866 u68 68) u98 98) u104 104) u108 108),(R u121 (R u91 Z3040 91) 121),(R Z5452 u22 22)⟩,⟨⟨(R u80 Z813 80),(R (R (R Z7539 u44 44) u104 104) u108 108),(R u80 Z813 80),(R u80 Z813 80)⟩,(R Z2220 u108 108),Z3280,(R Z6022 u68 68)⟩,⟨⟨(R u24 (R u21 Z1152 21) 24),Z7785,(R u24 (R u21 Z1152 21) 24),(R u24 (R u21 Z1152 21) 24)⟩,Z2464,Z3641,(R (R Z6630 u44 44) u108 108)⟩⟩,⟨⟨⟨Z35,(R Z6931 u70 70),Z35,Z35⟩,(R Z1547 u78 78),Z2806,(R Z5120 u78 78)⟩,⟨⟨(R u27 Z524 27),(R (R (R Z7265 u44 44) u104 104) u108 108),(R u27 Z524 27),(R u27 Z524 27)⟩,(R u101 Z1901 101),(R u121 Z3136 121),Z5599⟩,⟨⟨Z914,Z7700,Z914,Z914⟩,Z2325,Z3337,(R Z6088 u70 70)⟩,⟨⟨Z1329,(R Z7804 u104 104),Z1329,Z1329⟩,Z2557,Z3746,(R (R (R (R Z6724 u44 44) u68 68) u70 70) u108 108)⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R (R Z7001 u70 70) u104 104),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,(R u91 Z1592 91),(R u121 Z2931 121),(R (R Z5154 u36 36) u78 78)⟩,⟨⟨(R (R Z665 u69 69) u78 78),Z7315,(R (R Z665 u69 69) u78 78),(R (R Z665 u69 69) u78 78)⟩,(R (R (R Z2032 u36 36) u38 38) u56 56),Z3192,(R Z5759 u36 36)⟩,⟨⟨Z935,(R Z7740 u98 98),Z935,Z935⟩,(R Z2377 u78 78),Z3437,(R Z6549 u98 98)⟩,⟨⟨(R u91 Z1384 91),(R (R Z7824 u44 44) u108 108),(R u91 Z1384 91),(R u91 Z1384 91)⟩,Z2616,Z3816,(R Z6830 u68 68)⟩⟩,⟨⟨⟨(R u71 (R Z352 u69 69) 71),(R (R (R Z7017 u44 44) u70 70) u108 108),(R u71 (R Z352 u69 69) 71),(R u71 (R Z352 u69 69) 71)⟩,(R u37 (R u1 Z1672 1) 37),(R u57 Z2954 57),Z5251⟩,⟨⟨Z737,(R Z7375 u104 104),Z737,Z737⟩,Z2134,Z3246,(R (R Z5863 u56 56) u120 120)⟩,⟨⟨Z1019,(R Z7765 u98 98),Z1019,Z1019⟩,Z2411,Z3564,(R (R (R Z6602 u44 44) u104 104) u108 108)⟩,⟨(R u91 Z1425 91),Z2681,Z3879,(R (R (R (R Z6856 u44 44) u68 68) u104 104) u108 108)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R (R Z6909 u70 70) u104 104),(R u1 Z15 1),(R u1 Z15 1)⟩,Z1506,(R (R (R Z2777 u22 22) u38 38) u56 56),(R Z5081 u78 78)⟩,⟨⟨Z488,(R (R Z7241 u44 44) u108 108),Z488,Z488⟩,(R (R (R (R Z1870 u68 68) u98 98) u104 104) u108 108),Z3089,(R Z5463 u22 22)⟩,⟨⟨(R u80 (R u72 Z823 72) 80),(R (R Z7546 u44 44) u108 108),(R u80 (R u72 Z823 72) 80),(R u80 (R u72 Z823 72) 80)⟩,(R u37 Z2285 37),Z3294,(R Z6058 u70 70)⟩,⟨⟨(R u24 (R (R Z1222 u8 8) u22 22) 24),Z7789,(R u24 (R (R Z1222 u8 8) u22 22) 24),(R u24 (R (R Z1222 u8 8) u22 22) 24)⟩,(R (R Z2482 u104 104) u108 108),Z3661,(R (R Z6647 u44 44) u108 108)⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z6983 u70 70),(R u1 Z39 1),(R u1 Z39 1)⟩,(R Z1551 u78 78),(R Z2831 u56 56),(R Z5127 u78 78)⟩,⟨⟨Z560,(R Z7269 u104 104),Z560,Z560⟩,(R u37 Z1959 37),(R u121 Z3143 121),(R Z5670 u36 36)⟩,⟨⟨Z921,(R (R Z7713 u44 44) u108 108),Z921,Z921⟩,Z2342,Z3352,Z6214⟩,⟨⟨Z1344,(R Z7808 u104 104),Z1344,Z1344⟩,Z2563,Z3758,(R (R Z6730 u68 68) u70 70)⟩⟩,⟨⟨⟨(R u65 Z130 65),(R Z7005 u70 70),(R u65 Z130 65),(R u65 Z130 65)⟩,Z1606,(R u121 Z2935 121),(R Z5165 u78 78)⟩,⟨⟨(R Z670 u69 69),Z7351,(R Z670 u69 69),(R Z670 u69 69)⟩,(R (R (R (R Z2037 u8 8) u36 36) u38 38) u56 56),Z3199,(R Z5773 u36 36)⟩,⟨⟨(R u91 Z971 91),(R (R Z7745 u98 98) u104 104),(R u91 Z971 91),(R u91 Z971 91)⟩,Z2382,Z3463,(R Z6569 u104 104)⟩,⟨⟨(R u91 Z1393 91),(R (R Z7828 u44 44) u108 108),(R u91 Z1393 91),(R u91 Z1393 91)⟩,Z2632,Z3824,(R (R (R Z6840 u68 68) u98 98) u104 104)⟩⟩,⟨⟨⟨(R u65 Z434 65),(R (R (R Z7021 u44 44) u70 70) u108 108),(R u65 Z434 65),(R u65 Z434 65)⟩,(R (R Z1734 u36 36) u38 38),(R u121 Z2976 121),(R Z5376 u36 36)⟩,⟨⟨(R u80 Z754 80),(R (R Z7381 u44 44) u108 108),(R u80 Z754 80),(R u80 Z754 80)⟩,(R (R Z2164 u98 98) u108 108),Z3258,(R (R Z5954 u68 68) u70 70)⟩,⟨⟨(R (R Z1040 u68 68) u88 88),(R Z7772 u104 104),(R (R Z1040 u68 68) u88 88),(R (R Z1040 u68 68) u88 88)⟩,Z2429,Z3575,(R Z6609 u104 104)⟩,⟨(R u91 Z1430 91),(R Z2696 u120 120),(R (R Z4659 u56 56) u120 120),(R (R Z6860 u68 68) u104 104)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z6916 u70 70),(R u65 Z21 65),(R u65 Z21 65)⟩,Z1513,Z2798,(R (R Z5090 u22 22) u78 78)⟩,⟨⟨(R Z506 u78 78),(R (R (R Z7250 u44 44) u98 98) u108 108),(R Z506 u78 78),(R Z506 u78 78)⟩,(R u37 Z1885 37),Z3100,(R (R Z5470 u22 22) u36 36)⟩,⟨⟨(R u21 (R u1 Z842 1) 21),(R (R Z7550 u44 44) u108 108),(R u21 (R u1 Z842 1) 21),(R u21 (R u1 Z842 1) 21)⟩,(R u101 Z2307 101),(R Z3311 u120 120),(R (R (R Z6073 u44 44) u70 70) u108 108)⟩,⟨⟨(R u57 (R u27 Z1258 27) 57),Z7795,(R u57 (R u27 Z1258 27) 57),(R u57 (R u27 Z1258 27) 57)⟩,(R u121 Z2516 121),Z3690,Z6682⟩⟩,⟨⟨⟨(R u1 Z44 1),(R (R Z6992 u70 70) u98 98),(R u1 Z44 1),(R u1 Z44 1)⟩,(R u27 Z1559 27),Z2852,(R (R Z5138 u36 36) u78 78)⟩,⟨⟨(R u80 Z592 80),(R (R Z7273 u44 44) u108 108),(R u80 Z592 80),(R u80 Z592 80)⟩,(R u37 Z1970 37),Z3166,(R Z5714 u36 36)⟩,⟨⟨Z927,Z7719,Z927,Z927⟩,(R Z2351 u38 38),Z3373,Z6386⟩,⟨⟨Z1356,(R Z7815 u104 104),Z1356,Z1356⟩,Z2578,Z3784,(R Z6770 u68 68)⟩⟩,⟨⟨⟨(R (R Z166 u8 8) u36 36),(R (R (R (R Z7009 u44 44) u70 70) u104 104) u108 108),(R (R Z166 u8 8) u36 36),(R (R Z166 u8 8) u36 36)⟩,(R Z1629 u16 16),(R u121 Z2941 121),(R (R (R Z5179 u56 56) u78 78) u120 120)⟩,⟨⟨Z679,(R Z7362 u104 104),Z679,Z679⟩,(R u121 Z2096 121),Z3204,(R (R (R Z5784 u36 36) u56 56) u120 120)⟩,⟨⟨Z985,(R (R (R Z7750 u44 44) u98 98) u108 108),Z985,Z985⟩,Z2394,Z3517,(R (R Z6574 u44 44) u108 108)⟩,⟨⟨(R u27 Z1399 27),Z7833,(R u27 Z1399 27),(R u27 Z1399 27)⟩,Z2644,Z3839,(R (R Z6848 u68 68) u104 104)⟩⟩,⟨⟨⟨(R u65 Z447 65),(R Z7027 u70 70),(R u65 Z447 65),(R u65 Z447 65)⟩,(R Z1787 u36 36),(R u121 Z2980 121),(R (R Z5404 u56 56) u120 120)⟩,⟨⟨(R u80 (R u71 Z759 71) 80),Z7387,(R u80 (R u71 Z759 71) 80),(R u80 (R u71 Z759 71) 80)⟩,Z2170,Z3264,(R (R Z5990 u68 68) u98 98)⟩,⟨⟨(R (R u21 (R Z1065 u5 5) 21) u22 22),(R (R Z7776 u44 44) u108 108),(R (R u21 (R Z1065 u5 5) 21) u22 22),(R (R u21 (R Z1065 u5 5) 21) u22 22)⟩,Z2433,Z3613,(R Z6614 u104 104)⟩,⟨(R u21 Z1455 21),(R u37 (R u21 Z2710 21) 37),Z4945,(R (R (R Z6864 u44 44) u68 68) u108 108)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R (R Z6924 u70 70) u104 104),(R u65 Z26 65),(R u65 Z26 65)⟩,(R Z1526 u22 22),(R Z2802 u120 120),(R (R Z5100 u22 22) u78 78)⟩,⟨⟨(R Z510 u78 78),(R Z7256 u98 98),(R Z510 u78 78),(R Z510 u78 78)⟩,(R u101 Z1892 101),(R u57 Z3106 57),(R Z5506 u22 22)⟩,⟨⟨Z887,(R Z7691 u98 98),Z887,Z887⟩,(R u101 Z2316 101),(R Z3316 u120 120),(R Z6082 u70 70)⟩,⟨⟨(R u121 (R u91 Z1293 91) 121),(R (R (R Z7800 u44 44) u104 104) u108 108),(R u121 (R u91 Z1293 91) 121),(R u121 (R u91 Z1293 91) 121)⟩,Z2547,Z3708,(R (R Z6717 u68 68) u70 70)⟩⟩,⟨⟨⟨Z88,(R (R Z6997 u70 70) u98 98),Z88,Z88⟩,(R u91 Z1584 91),(R Z2856 u120 120),(R Z5146 u78 78)⟩,⟨⟨(R Z640 u5 5),Z7279,(R Z640 u5 5),(R Z640 u5 5)⟩,(R u101 (R u71 Z1997 71) 101),Z3178,(R (R Z5748 u56 56) u120 120)⟩,⟨⟨Z931,(R Z7735 u98 98),Z931,Z931⟩,Z2366,Z3380,(R Z6536 u98 98)⟩,⟨⟨(R u91 Z1380 91),(R (R Z7820 u44 44) u108 108),(R u91 Z1380 91),(R u91 Z1380 91)⟩,(R Z2591 u98 98),Z3810,(R Z6774 u68 68)⟩⟩,⟨⟨⟨(R (R (R (R Z271 u5 5) u8 8) u22 22) u38 38),(R (R Z7013 u70 70) u104 104),(R (R (R (R Z271 u5 5) u8 8) u22 22) u38 38),(R (R (R (R Z271 u5 5) u8 8) u22 22) u38 38)⟩,(R u80 Z1648 80),(R u121 Z2945 121),(R (R (R Z5189 u56 56) u78 78) u120 120)⟩,⟨⟨Z689,(R (R (R Z7370 u44 44) u104 104) u108 108),Z689,Z689⟩,Z2112,Z3219,(R (R Z5848 u56 56) u120 120)⟩,⟨⟨(R u24 Z1002 24),(R Z7755 u98 98),(R u24 Z1002 24),(R u24 Z1002 24)⟩,Z2404,Z3546,Z6586⟩,⟨(R u91 Z1421 91),Z2651,Z3861,(R Z6852 u68 68)⟩⟩,⟨⟨⟨Z463,Z7177,Z463,Z463⟩,Z1813,(R u57 (R u27 Z3014 27) 57),(R Z5432 u22 22)⟩,⟨⟨(R u71 Z770 71),(R (R Z7523 u98 98) u104 104),(R u71 Z770 71),(R u71 Z770 71)⟩,Z2209,Z3271,(R (R (R Z6002 u44 44) u68 68) u108 108)⟩,⟨⟨(R (R (R Z1142 u70 70) u85 85) u88 88),(R (R Z7780 u44 44) u108 108),(R (R (R Z1142 u70 70) u85 85) u88 88),(R (R (R Z1142 u70 70) u85 85) u88 88)⟩,Z2438,Z3633,(R Z6619 u104 104)⟩,⟨Z1489,(R u37 (R u21 Z2720 21) 37),(R (R Z5038 u56 56) u120 120),(R Z6869 u68 68)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p16209 ok16209)
