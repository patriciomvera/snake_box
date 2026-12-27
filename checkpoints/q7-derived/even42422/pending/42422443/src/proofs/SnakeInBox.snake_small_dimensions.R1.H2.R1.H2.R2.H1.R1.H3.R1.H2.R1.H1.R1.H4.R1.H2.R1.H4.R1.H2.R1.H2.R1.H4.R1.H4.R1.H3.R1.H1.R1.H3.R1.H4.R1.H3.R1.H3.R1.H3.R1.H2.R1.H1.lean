import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H3_R1_H4_R1_H3_R1_H3_R1_H3_R1_H2_R1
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
private def s30076 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3227925) (lf 57349) (lf 57349)) (node (lf 864779649745649816) (lf 963886881576763476) (lf 864779649745649816) (lf 864779649745649816)) (node (lf 70922862567457) (lf 8412670155297269645356) (lf 70922862567457) (lf 70922862567457)) (node (lf 8634112179769926238370) (lf 122056126218266) (lf 8634112179769926238370) (lf 8634112179769926238370))) (node (node (lf 1171471) (lf 3195211) (lf 1171471) (lf 1171471)) (node (lf 92919941079177) (lf 8412670144302153367576) (lf 92919941079177) (lf 92919941079177)) (node (lf 1925327) (lf 9371846814931498893376) (lf 1925327) (lf 1925327)) (node (lf 139104127639781) (lf 738678306798600224) (lf 139104127639781) (lf 139104127639781))) (node (node (lf 14429642887) (lf 3383707) (lf 14429642887) (lf 14429642887)) (node (lf 103915996881045) (lf 9150485866255372320796) (lf 103915996881045) (lf 103915996881045)) (node (lf 118211661586583) (lf 9298276029010826690656) (lf 118211661586583) (lf 118211661586583)) (lf 16443547861)) (node (node (lf 846764701413228692) (lf 1026927928699289640) (lf 846764701413228692) (lf 846764701413228692)) (node (lf 33539064504365) (lf 8486285992607378423848) (lf 33539064504365) (lf 33539064504365)) (node (lf 139103053717661) (lf 1112518861070893088) (lf 139103053717661) (lf 139103053717661)) (lf 9445872513900345131196))) (node (node (node (lf 1335443) (lf 3326241) (lf 1335443) (lf 1335443)) (node (lf 55528357437477) (lf 1035951072684589152) (lf 55528357437477) (lf 55528357437477)) (node (lf 1630403) (lf 9298276000423524368428) (lf 1630403) (lf 1630403)) (node (lf 61029942616135) (lf 120957285662756) (lf 61029942616135) (lf 61029942616135))) (node (node (lf 10403094675) (lf 3162463) (lf 10403094675) (lf 10403094675)) (node (lf 128655344107682) (lf 8264852999531353325596) (lf 128655344107682) (lf 128655344107682)) (node (lf 7449862223) (lf 9372081002112122585152) (lf 7449862223) (lf 7449862223)) (node (lf 16040943791) (lf 999920070535397468) (lf 16040943791) (lf 16040943791))) (node (node (lf 720660063086346376) (lf 900827138058944536) (lf 720660063086346376) (lf 720660063086346376)) (node (lf 1466535) (lf 8486529180390187106332) (lf 1466535) (lf 1466535)) (node (lf 8120885273) (lf 1112497968739041288) (lf 8120885273) (lf 8120885273)) (lf 8121032761)) (node (node (lf 86441664369572614550765582) (lf 878304193596047406) (lf 86441664369572614550765582) (lf 86441664369572614550765582)) (node (lf 106115557187765) (lf 9150485872852442087464) (lf 106115557187765) (lf 106115557187765)) (node (lf 105785658228184424664121374) (lf 90169080578056) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (lf 2105473))) (node (node (node (lf 4764852231) (lf 3522869) (lf 4764852231) (lf 4764852231)) (node (lf 99517413499013) (lf 7379400274593406222360) (lf 99517413499013) (lf 99517413499013)) (node (lf 127007083520135) (lf 8265096207105371308084) (lf 127007083520135) (lf 127007083520135)) (node (lf 66527500738633) (lf 129755660517446) (lf 66527500738633) (lf 66527500738633))) (node (node (lf 86321931657363) (lf 3309929) (lf 86321931657363) (lf 86321931657363)) (node (lf 11745419407) (lf 7084324429206577840156) (lf 11745419407) (lf 11745419407)) (node (lf 1679561) (lf 9150620998433449492552) (lf 1679561) (lf 1679561)) (lf 2007267)) (node (node (lf 120407194820755) (lf 900827138327379996) (lf 120407194820755) (lf 120407194820755)) (node (lf 8120705081) (lf 9150359766565317345310) (lf 8120705081) (lf 8120705081)) (node (lf 6376087579) (lf 12617932860) (lf 6376087579) (lf 6376087579)) (lf 17114816747)) (node (node (lf 7010483411371519295630) (lf 1008913530995081268) (lf 7010483411371519295630) (lf 7010483411371519295630)) (node (lf 103915996946589) (lf 9371954888128416448552) (lf 103915996946589) (lf 103915996946589)) (node (lf 9371950412022486253726) (lf 9445624753240890982408) (lf 9371950412022486253726) (lf 9371950412022486253726)) (lf 141304359002337))) (node (node (node (lf 4899282953) (lf 3440961) (lf 4899282953) (lf 4899282953)) (node (lf 11342766215) (lf 8412490000317058220056) (lf 11342766215) (lf 11342766215)) (node (lf 7047028745) (lf 8412724206189379584058) (lf 7047028745) (lf 7047028745)) (node (lf 1941739) (lf 140753327095916) (lf 1941739) (lf 1941739))) (node (node (lf 7822230220957885309074) (lf 3539315) (lf 7822230220957885309074) (lf 7822230220957885309074)) (node (lf 1369129474180087848) (lf 9297969746852769595420) (lf 1369129474180087848) (lf 1369129474180087848)) (node (lf 696341) (lf 9372062998708729348180) (lf 696341) (lf 696341)) (lf 8121131109)) (node (node (lf 51131384602653) (lf 963877533244899358) (lf 51131384602653) (lf 51131384602653)) (node (lf 94905178124558541550665754) (lf 9150611968144450551838) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 51132995575837) (lf 15973376110) (lf 51132995575837) (lf 51132995575837)) (lf 141304224768237)) (node (node (lf 4362346525) (lf 954870336271843392) (lf 4362346525) (lf 4362346525)) (node (lf 8523341883) (lf 8412553061706957799468) (lf 8523341883) (lf 8523341883)) (node (lf 17248821471) (lf 84672327663636) (lf 17248821471) (lf 17248821471)) (lf 17248821441)))) (node (node (node (node (lf 155655) (lf 3162395) (lf 155655) (lf 155655)) (node (lf 1008911880453062808) (lf 1035944475614822484) (lf 1008911880453062808) (lf 1008911880453062808)) (node (lf 141300197744829) (lf 8265105209906579554348) (lf 141300197744829) (lf 141300197744829)) (node (lf 7047258149) (lf 140747824168986) (lf 7047258149) (lf 7047258149))) (node (node (lf 95668115988614) (lf 3342667) (lf 95668115988614) (lf 95668115988614)) (node (lf 92919873962120) (lf 8412679151501408124952) (lf 92919873962120) (lf 92919873962120)) (node (lf 1053962173398220994) (lf 9150539929242110165056) (lf 1053962173398220994) (lf 1053962173398220994)) (node (lf 16980484301) (lf 9445723845626832846880) (lf 16980484301) (lf 16980484301))) (node (node (lf 2214797333) (lf 3211649) (lf 2214797333) (lf 2214797333)) (node (lf 6936804533563976614036) (lf 8412670146501176623132) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 1108003719927611542) (lf 9298276031209849946212) (lf 1108003719927611542) (lf 1108003719927611542)) (lf 2023543)) (node (node (lf 990895282853224596) (lf 1144021519011135528) (lf 990895282853224596) (lf 990895282853224596)) (node (lf 68723570860077) (lf 9150395800859894513704) (lf 68723570860077) (lf 68723570860077)) (node (lf 9298167940976811278492) (lf 1112511167039520838) (lf 9298167940976811278492) (lf 9298167940976811278492)) (lf 9445872510601273245884))) (node (node (node (lf 1089541) (lf 3309861) (lf 1089541) (lf 1089541)) (node (lf 88255274414891845003001860) (lf 1117018065000661092) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 1459221260487196744) (lf 9150422825756193669166) (lf 1459221260487196744) (lf 1459221260487196744)) (node (lf 131407143297191) (lf 130852890460196) (lf 131407143297191) (lf 131407143297191))) (node (node (lf 7748434236364146507923) (lf 3318163) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 7315234853) (lf 6420223628153316507676) (lf 7315234853) (lf 7315234853)) (node (lf 1827023) (lf 9150539933640156676168) (lf 1827023) (lf 1827023)) (lf 17114718383)) (node (node (lf 828750302635262088) (lf 1026927927625547800) (lf 828750302635262088) (lf 828750302635262088)) (node (lf 2023615) (lf 9298194926834138529820) (lf 2023615) (lf 2023615)) (node (lf 8120868937) (lf 1112519958971924488) (lf 8120868937) (lf 8120868937)) (lf 1153058410315284664)) (node (node (lf 122606352326811) (lf 963877534318641198) (lf 122606352326811) (lf 122606352326811)) (node (lf 103916399665325) (lf 8265096200508301541416) (lf 103916399665325) (lf 103916399665325)) (node (lf 140202833862871) (lf 122054918258696) (lf 140202833862871) (lf 140202833862871)) (lf 70927023808609))) (node (node (node (lf 10134560903) (lf 3473719) (lf 10134560903) (lf 10134560903)) (node (lf 8412526040113757855906) (lf 6641584554839210524696) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 8486430125394151096454) (lf 9150620987438333214772) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 13282196222757368004680) (lf 14764802140) (lf 13282196222757368004680) (lf 13282196222757368004680))) (node (node (lf 117108525670547) (lf 3244397) (lf 117108525670547) (lf 117108525670547)) (node (lf 16040452239) (lf 8486276978811053899804) (lf 16040452239) (lf 16040452239)) (node (lf 5839167571) (lf 9372062992111659581512) (lf 5839167571) (lf 5839167571)) (lf 2023651)) (node (node (lf 981886983952629915) (lf 1026927927893983260) (lf 981886983952629915) (lf 981886983952629915)) (node (lf 12416622761) (lf 7822320294045380313118) (lf 12416622761) (lf 12416622761)) (node (lf 14832853147) (lf 14765416540) (lf 14832853147) (lf 14832853147)) (lf 16846119099)) (node (node (lf 8191210140627843072142) (lf 1135014320561684532) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 7084401006900703232156) (lf 9150620980841263448104) (lf 7084401006900703232156) (lf 7084401006900703232156)) (node (lf 53332690051105) (lf 81373390077966) (lf 53332690051105) (lf 53332690051105)) (lf 17249067233))) (node (node (node (lf 110512261111943) (lf 3195205) (lf 110512261111943) (lf 110512261111943)) (node (lf 11745419399) (lf 7822284261949826400280) (lf 11745419399) (lf 11745419399)) (node (lf 647245) (lf 9371954898024021098554) (lf 647245) (lf 647245)) (node (lf 2056427) (lf 9445723835731228196878) (lf 2056427) (lf 2056427))) (node (node (lf 1237015) (lf 3424633) (lf 1237015) (lf 1237015)) (node (lf 1482931) (lf 8264979100320919928860) (lf 1482931) (lf 1482931)) (node (lf 134155184283858) (lf 9150593984532266614870) (lf 134155184283858) (lf 134155184283858)) (lf 8389566549)) (node (node (lf 10478164998020239958042) (lf 1116999920575774750) (lf 10478164998020239958042) (lf 10478164998020239958042)) (node (lf 12685107355) (lf 7379472340983537303592) (lf 12685107355) (lf 12685107355)) (node (lf 105181121531399715726983196) (lf 17181335680) (lf 105181121531399715726983196) (lf 105181121531399715726983196)) (lf 139105067049149)) (node (node (lf 6510092321) (lf 1035935129564659776) (lf 6510092321) (lf 6510092321)) (node (lf 12953575599) (lf 8265006130714777223212) (lf 12953575599) (lf 12953575599)) (node (lf 15101304993) (lf 108861583835156) (lf 15101304993) (lf 15101304993)) (lf 3318163)))) (node (node (node (node (lf 9518673074317735018500) (lf 3326235) (lf 9518673074317735018500) (lf 9518673074317735018500)) (node (lf 1351843) (lf 1008923970718318603) (lf 1351843) (lf 1351843)) (node (lf 141300197728417) (lf 8412724198492798189612) (lf 141300197728417) (lf 141300197728417)) (node (lf 134706081079461) (lf 120957017227296) (lf 134706081079461) (lf 134706081079461))) (node (node (lf 927837191354310790) (lf 3227993) (lf 927837191354310790) (lf 927837191354310790)) (node (lf 12550791341) (lf 9298167903037351002136) (lf 12550791341) (lf 12550791341)) (node (lf 7315628109) (lf 9150593972437638709312) (lf 7315628109) (lf 7315628109)) (node (lf 1957999) (lf 8781496945983028166692) (lf 1957999) (lf 1957999))) (node (node (lf 88520954929301) (lf 878287699444989976) (lf 88520954929301) (lf 88520954929301)) (node (lf 9002857884217955877012) (lf 9371900838335818137628) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 5839167561) (lf 9372081032898448162936) (lf 5839167561) (lf 5839167561)) (lf 974935)) (node (node (lf 52229017165839) (lf 954870334929666092) (lf 52229017165839) (lf 52229017165839)) (node (lf 68723839311925) (lf 9150422822457658785832) (lf 68723839311925) (lf 68723839311925)) (node (lf 69825498701915) (lf 1112519964743286878) (lf 69825498701915) (lf 69825498701915)) (lf 115457138711704186634616894))) (node (node (node (lf 172037) (lf 3178801) (lf 172037) (lf 172037)) (node (lf 99517413499043) (lf 1135033563021803622) (lf 99517413499043) (lf 99517413499043)) (node (lf 1459221260487196676) (lf 9298113871936450363438) (lf 1459221260487196676) (lf 1459221260487196676)) (node (lf 1108016365720617126) (lf 122058407919676) (lf 1108016365720617126) (lf 1108016365720617126))) (node (node (lf 46732801155093) (lf 3514795) (lf 46732801155093) (lf 46732801155093)) (node (lf 15906349229) (lf 8264898035527627112476) (lf 15906349229) (lf 15906349229)) (node (lf 16040714439) (lf 8486466154184659615816) (lf 16040714439) (lf 16040714439)) (lf 9372022478413690945710)) (node (node (lf 85232590957989897477251082) (lf 1144021517937393688) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 9076653869361316282518) (lf 9372080982320913285148) (lf 9076653869361316282518) (lf 9076653869361316282518)) (node (lf 8120967193) (lf 9530433550) (lf 8120967193) (lf 8120967193)) (lf 2056315)) (node (node (lf 122606352326799) (lf 1116999921649516590) (lf 122606352326799) (lf 122606352326799)) (node (lf 139100906021037) (lf 8265105207707556298792) (lf 139100906021037) (lf 139100906021037)) (node (lf 140202699612319) (lf 140746616209416) (lf 140202699612319) (lf 140202699612319)) (lf 70926889590849))) (node (node (node (lf 11208351879) (lf 3391803) (lf 11208351879) (lf 11208351879)) (node (lf 8412526040113757855876) (lf 7895963151853741735960) (lf 8412526040113757855876) (lf 8412526040113757855876)) (node (lf 598087) (lf 8265096210403906191418) (lf 598087) (lf 598087)) (node (lf 1925227) (lf 14899019870) (lf 1925227) (lf 1925227))) (node (node (lf 117108525703317) (lf 3211631) (lf 117108525703317) (lf 117108525703317)) (node (lf 3154485289) (lf 6862972507520915324956) (lf 3154485289) (lf 3154485289)) (node (lf 14295916691) (lf 9150548947436481200212) (lf 14295916691) (lf 14295916691)) (lf 2056403)) (node (node (lf 18143888236565) (lf 1144021518205829148) (lf 18143888236565) (lf 18143888236565)) (node (lf 12953526425) (lf 7896161313535881281566) (lf 12953526425) (lf 12953526425)) (node (lf 14698569883) (lf 16577708126) (lf 14698569883) (lf 14698569883)) (lf 70926889492573)) (node (node (lf 2214846493) (lf 954870335869190202) (lf 2214846493) (lf 2214846493)) (node (lf 9298010295745849426076) (lf 8486285994806401679404) (lf 9298010295745849426076) (lf 9298010295745849426076)) (node (lf 8657838173) (lf 103363622961166) (lf 8657838173) (lf 8657838173)) (lf 141304224751841))) (node (node (node (lf 756688309476966532) (lf 3342661) (lf 756688309476966532) (lf 756688309476966532)) (node (lf 1384489) (lf 9371810764144247308312) (lf 1384489) (lf 1384489)) (node (lf 876635) (lf 9150620990736868098106) (lf 876635) (lf 876635)) (node (lf 13429788191944845590572) (lf 9445723839029763080212) (lf 13429788191944845590572) (lf 13429788191944845590572))) (node (node (lf 10268893331) (lf 3187075) (lf 10268893331) (lf 10268893331)) (node (lf 1482805) (lf 7822284264148849655836) (lf 1482805) (lf 1482805)) (node (lf 1098999269653364884) (lf 9371981935014948159574) (lf 1098999269653364884) (lf 1098999269653364884)) (lf 7852433461)) (node (node (lf 121506840682651) (lf 878297596123529256) (lf 121506840682651) (lf 121506840682651)) (node (lf 16845889723) (lf 8412490009113151242280) (lf 16845889723) (lf 16845889723)) (node (lf 123709890978005) (lf 1062947927880466446) (lf 123709890978005) (lf 123709890978005)) (lf 141304224653533)) (node (node (lf 123705863954589) (lf 954873085252239432) (lf 123705863954589) (lf 123705863954589)) (node (lf 12819325087) (lf 9298023798844391161900) (lf 12819325087) (lf 12819325087)) (node (lf 6913040483) (lf 129752305074196) (lf 6913040483) (lf 6913040483)) (lf 3260681)))) (node (node (node (node (lf 1597573) (lf 3473695) (lf 1597573) (lf 1597573)) (node (lf 1859747) (lf 1117010368419266646) (lf 1859747) (lf 1859747)) (node (lf 9445602264933595545760) (lf 8486529189186280128556) (lf 9445602264933595545760) (lf 9445602264933595545760)) (node (lf 134155788370084) (lf 130852622024736) (lf 134155788370084) (lf 134155788370084))) (node (node (lf 270345) (lf 3244381) (lf 270345) (lf 270345)) (node (lf 15772115119) (lf 9372080980121890029592) (lf 15772115119) (lf 15772115119)) (node (lf 1695823) (lf 9371972915721065496640) (lf 1695823) (lf 1695823)) (node (lf 13503584176538449985582) (lf 1071960072790016060) (lf 13503584176538449985582) (lf 13503584176538449985582))) (node (node (lf 101715631349909) (lf 878297595049787416) (lf 101715631349909) (lf 101715631349909)) (node (lf 1515687) (lf 8486511165991677591580) (lf 1515687) (lf 1515687)) (node (lf 8120967255) (lf 9127780360) (lf 8120967255) (lf 8120967255)) (lf 2023639)) (node (node (lf 52228882882575) (lf 1035935128222482476) (lf 52228882882575) (lf 52228882882575)) (node (lf 68723570810925) (lf 9298023796645367906344) (lf 68723570810925) (lf 68723570810925)) (node (lf 69825498701855) (lf 78074452492296) (lf 69825498701855) (lf 69825498701855)) (lf 9445881521099734106302))) (node (node (node (lf 11074183301) (lf 3391797) (lf 11074183301) (lf 11074183301)) (node (lf 95119098552453) (lf 1144052856904466556) (lf 95119098552453) (lf 95119098552453)) (node (lf 12027664488512367419398) (lf 7084387492795500675124) (lf 12027664488512367419398) (lf 12027664488512367419398)) (node (lf 57731273498665) (lf 140750105870396) (lf 57731273498665) (lf 57731273498665))) (node (node (lf 83418980840616371656237074) (lf 3457383) (lf 83418980840616371656237074) (lf 83418980840616371656237074)) (node (lf 3154436111) (lf 9297915703657241051164) (lf 3154436111) (lf 3154436111)) (node (lf 16040714383) (lf 9371954905720602493000) (lf 16040714383) (lf 16040714383)) (lf 17181819116)) (node (node (lf 102815008792731) (lf 878297595318222876) (lf 102815008792731) (lf 102815008792731)) (node (lf 3825639449) (lf 9371702681051725103134) (lf 3825639449) (lf 3825639449)) (node (lf 12691900407449651839000) (lf 12013797408) (lf 12691900407449651839000) (lf 12691900407449651839000)) (lf 17114833147)) (node (node (lf 122606218076303) (lf 878307492533633076) (lf 122606218076303) (lf 122606218076303)) (node (lf 139101174472885) (lf 8412724196293774934056) (lf 139101174472885) (lf 139101174472885)) (node (lf 8265145767599913156766) (lf 6051252706886319079432) (lf 8265145767599913156766) (lf 8265145767599913156766)) (lf 14167680482238152835136))) (node (node (node (lf 7305658333200028598407) (lf 3309885) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 6912532515) (lf 7084324427007554584600) (lf 6912532515) (lf 6912532515)) (node (lf 4899528713) (lf 9298113878533520130106) (lf 4899528713) (lf 4899528713)) (node (lf 8255299691) (lf 15838576744) (lf 8255299691) (lf 8255299691))) (node (node (lf 117108525670533) (lf 3309935) (lf 117108525670533) (lf 117108525670533)) (node (lf 532527) (lf 9150368772665060474908) (lf 532527) (lf 532527)) (node (lf 8043744303020015894674) (lf 9371954912317672259668) (lf 8043744303020015894674) (lf 8043744303020015894674)) (lf 1728691)) (node (node (lf 51129237069845) (lf 878304192522305566) (lf 51129237069845) (lf 51129237069845)) (node (lf 16711622809) (lf 9298113863140357341214) (lf 16711622809) (lf 16711622809)) (node (lf 68725718605909) (lf 15839158380) (lf 68725718605909) (lf 68725718605909)) (lf 68726792364093)) (node (node (lf 6509830175) (lf 1035935129162006586) (lf 6509830175) (lf 6509830175)) (node (lf 4362592303) (lf 7084360466799689891884) (lf 4362592303) (lf 4362592303)) (node (lf 12987084341976450695200) (lf 9530310670) (lf 12987084341976450695200) (lf 12987084341976450695200)) (lf 141304224555201))) (node (node (node (lf 900812294652502150) (lf 3260743) (lf 900812294652502150) (lf 900812294652502150)) (node (lf 57727112224777) (lf 9150485864056349065240) (lf 57727112224777) (lf 57727112224777)) (node (lf 1794253) (lf 8265042170506912530496) (lf 1794253) (lf 1794253)) (node (lf 13429788191944442740780) (lf 891797395594592282) (lf 13429788191944442740780) (lf 13429788191944442740780))) (node (node (lf 10671546515) (lf 3416479) (lf 10671546515) (lf 10671546515)) (node (lf 93091568007182266614972436) (lf 9371810766343270563868) (lf 93091568007182266614972436) (lf 93091568007182266614972436)) (node (lf 6376054855) (lf 9371972933313251541088) (lf 6376054855) (lf 6376054855)) (lf 16712114357)) (node (node (lf 103914654638229) (lf 900827139132686376) (lf 103914654638229) (lf 103914654638229)) (node (lf 35738222026805) (lf 6862972514117985091624) (lf 35738222026805) (lf 35738222026805)) (node (lf 121510733455517) (lf 846775146974248992) (lf 121510733455517) (lf 121510733455517)) (lf 139104664527037)) (node (node (lf 106113677893785) (lf 1035937878545055816) (lf 106113677893785) (lf 106113677893785)) (node (lf 17114325151) (lf 9150485875051465343020) (lf 17114325151) (lf 17114325151)) (node (lf 15772459235) (lf 90170288537626) (lf 15772459235) (lf 15772459235)) (lf 3244303))))) (node (node (node (node (node (lf 90117) (lf 3277077) (lf 90117) (lf 90117)) (node (lf 1008894837821505688) (lf 1008922877850550356) (lf 1008894837821505688) (lf 1008894837821505688)) (node (lf 8657575969) (lf 9150539918246993887276) (lf 8657575969) (lf 8657575969)) (node (lf 1876069) (lf 10335617050) (lf 1876069) (lf 1876069))) (node (node (lf 3154370575) (lf 3244363) (lf 3154370575) (lf 3154370575)) (node (lf 101716168319113) (lf 8486457120597125791768) (lf 101716168319113) (lf 101716168319113)) (node (lf 1794243) (lf 7896161332227578953792) (lf 1794243) (lf 1794243)) (node (lf 16980484325) (lf 8707601881097975398432) (lf 16980484325) (lf 16980484325))) (node (node (lf 7895918115861830975622) (lf 3408255) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 134702859460773) (lf 9371846795140289593372) (lf 134702859460773) (lf 134702859460773)) (node (lf 122609976533143) (lf 9372063005305799114848) (lf 122609976533143) (lf 122609976533143)) (lf 16443547829)) (node (node (lf 990879889489084564) (lf 1035935127954047016) (lf 990879889489084564) (lf 990879889489084564)) (node (lf 33539064504349) (lf 9150368779262130241576) (lf 33539064504349) (lf 33539064504349)) (node (lf 9298167940976811344076) (lf 1153019921904435236) (lf 9298167940976811344076) (lf 9298167940976811344076)) (lf 9445872513900345000124))) (node (node (node (lf 1597587) (lf 3457315) (lf 1597587) (lf 1597587)) (node (lf 55528894308389) (lf 1117015865977405536) (lf 55528894308389) (lf 55528894308389)) (node (lf 1728707) (lf 9372062976718496792620) (lf 1728707) (lf 1728707)) (node (lf 61029942616103) (lf 122056797306916) (lf 61029942616103) (lf 61029942616103))) (node (node (lf 14161191059) (lf 3211615) (lf 14161191059) (lf 14161191059)) (node (lf 128655344124066) (lf 9150296715071022415900) (lf 128655344124066) (lf 128655344124066)) (node (lf 6375989263) (lf 7896161336625625464904) (lf 6375989263) (lf 6375989263)) (node (lf 17114718439) (lf 9445732885811436437596) (lf 17114718439) (lf 17114718439))) (node (node (lf 828750302635278484) (lf 954870333587488792) (lf 828750302635278484) (lf 828750302635278484)) (node (lf 1466519) (lf 9150611967044938924060) (lf 1466519) (lf 1466519)) (node (lf 6510256201) (lf 1112511162878771208) (lf 6510256201) (lf 6510256201)) (lf 113643749955258445950943288)) (node (node (lf 88521357615255) (lf 878307492130979886) (lf 88521357615255) (lf 88521357615255)) (node (lf 106115557187757) (lf 9298059825442386935848) (lf 106115557187757) (lf 106115557187757)) (node (lf 105785658228184424395685918) (lf 103363220307976) (lf 105785658228184424395685918) (lf 105785658228184424395685918)) (lf 70927023841401))) (node (node (node (lf 4764917767) (lf 3359031) (lf 4764917767) (lf 4764917767)) (node (lf 125906229502117) (lf 7822122132363240767512) (lf 125906229502117) (lf 125906229502117)) (node (lf 127008023044231) (lf 8265105214304626065460) (lf 127008023044231) (lf 127008023044231)) (node (lf 66527500738601) (lf 130855172161606) (lf 66527500738601) (lf 66527500738601))) (node (node (lf 99516071190675) (lf 3342697) (lf 99516071190675) (lf 99516071190675)) (node (lf 16040452263) (lf 7822194192156302082076) (lf 16040452263) (lf 16040452263)) (node (lf 1843405) (lf 9298194951023394340936) (lf 1843405) (lf 1843405)) (lf 2007251)) (node (node (lf 120409073901723) (lf 954870333855924252) (lf 120409073901723) (lf 120409073901723)) (node (lf 8120639529) (lf 9371720695450234617886) (lf 8120639529) (lf 8120639529)) (node (lf 14967087323) (lf 16577429564) (lf 14967087323) (lf 14967087323)) (lf 17114816731)) (node (node (lf 8191075032088930599054) (lf 1026927929504596020) (lf 8191075032088930599054) (lf 8191075032088930599054)) (node (lf 139100905971885) (lf 8486529186987256873000) (lf 139100905971885) (lf 139100905971885)) (node (lf 1843297) (lf 8781641045777941495816) (lf 1843297) (lf 1843297)) (lf 141304359002305))) (node (node (node (lf 79791760605869319544422404) (lf 3522881) (lf 79791760605869319544422404) (lf 79791760605869319544422404)) (node (lf 15503532199) (lf 9150359763266782461976) (lf 15503532199) (lf 15503532199)) (node (lf 7047028745) (lf 8486511182484352008250) (lf 7047028745) (lf 7047028745)) (node (lf 16846282987) (lf 140753461313646) (lf 16846282987) (lf 16846282987))) (node (node (lf 7822230218758660702340) (lf 3252619) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 434227) (lf 7084387479601361141788) (lf 434227) (lf 434227)) (node (lf 6241820693) (lf 9372081013107238862932) (lf 6241820693) (lf 6241820693)) (lf 8121131093)) (node (node (lf 51131384569877) (lf 1008913529518686238) (lf 51131384569877) (lf 51131384569877)) (node (lf 11585104751532957909018) (lf 9298275992726942973982) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 68725718556701) (lf 15972884590) (lf 68725718556701) (lf 68725718556701)) (lf 141304224768221)) (node (node (lf 6509830173) (lf 963877535526600768) (lf 6509830173) (lf 6509830173)) (node (lf 4228243487) (lf 9150422824656682041388) (lf 4228243487) (lf 4228243487)) (node (lf 15101321377) (lf 87970862596116) (lf 15101321377) (lf 15101321377)) (lf 9482770506747171569856)))) (node (node (node (node (lf 286727) (lf 3195163) (lf 286727) (lf 286727)) (node (lf 1335331) (lf 1117009268907638868) (lf 1335331) (lf 1335331)) (node (lf 141300197744801) (lf 8412679162496524402732) (lf 141300197744801) (lf 141300197744801)) (node (lf 7315693605) (lf 90170691190816) (lf 7315693605) (lf 7315693605))) (node (node (lf 113260302033030) (lf 3162451) (lf 113260302033030) (lf 113260302033030)) (node (lf 101166412513416) (lf 9150548914451132366872) (lf 101166412513416) (lf 101166412513416)) (node (lf 1679437) (lf 9298113881832055013440) (lf 1679437) (lf 1679437)) (node (lf 16980484269) (lf 1062937480238268448) (lf 16980484269) (lf 16980484269))) (node (node (lf 1677893641) (lf 3277185) (lf 1677893641) (lf 1677893641)) (node (lf 9002857885867424759972) (lf 8486457122796149047324) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 1108007568553853078) (lf 9372063007504822370404) (lf 1108007568553853078) (lf 1108007568553853078)) (lf 991351)) (node (node (lf 1302559) (lf 878300894926897196) (lf 1302559) (lf 1302559)) (node (lf 68723570860061) (lf 7822257249148155150376) (lf 68723570860061) (lf 68723570860061)) (node (lf 9298154428528259072156) (lf 1153057307581481030) (lf 9298154428528259072156) (lf 9298154428528259072156)) (lf 2089087))) (node (node (node (lf 1409359877) (lf 3457321) (lf 1409359877) (lf 1409359877)) (node (lf 95119098552483) (lf 1135032463510175844) (lf 95119098552483) (lf 95119098552483)) (node (lf 1459212463857270788) (lf 7822320302841473335342) (lf 1459212463857270788) (lf 1459212463857270788)) (node (lf 1108016365720846534) (lf 140748495257636) (lf 1108016365720846534) (lf 1108016365720846534))) (node (node (lf 1220629) (lf 3342687) (lf 1220629) (lf 1220629)) (node (lf 7315365933) (lf 6862945485923151052828) (lf 7315365933) (lf 7315365933)) (node (lf 1958095) (lf 9298113886230101524552) (lf 1958095) (lf 1958095)) (lf 131407411994799)) (node (node (lf 1269787) (lf 1035935126880305176) (lf 1269787) (lf 1269787)) (node (lf 1368215) (lf 9371981903129110954012) (lf 1368215) (lf 1368215)) (node (lf 8120868889) (lf 1153057303420731400) (lf 8120868889) (lf 8120868889)) (lf 1153058410315284664)) (node (node (lf 88521357582479) (lf 1008913530592428078) (lf 88521357582479) (lf 88521357582479)) (node (lf 103916399665309) (lf 8412670153098246389800) (lf 103916399665309) (lf 103916399665309)) (node (lf 123710025162911) (lf 9127657480) (lf 123710025162911) (lf 123710025162911)) (lf 70927023808577))) (node (node (node (lf 11208302727) (lf 3506487) (lf 11208302727) (lf 11208302727)) (node (lf 8412490009117514285188) (lf 6862945483724127797272) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 8486466154191170060422) (lf 8265006138411358617658) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 13282128667113555558440) (lf 129757136912476) (lf 13282128667113555558440) (lf 13282128667113555558440))) (node (node (lf 117110136283283) (lf 3260781) (lf 117110136283283) (lf 117110136283283)) (node (lf 131403384938639) (lf 9150359765465805717532) (lf 131403384938639) (lf 131403384938639)) (node (lf 12470404365078758055954) (lf 9372081006510169096264) (lf 12470404365078758055954) (lf 12470404365078758055954)) (lf 2023635)) (node (node (lf 981886983818403986) (lf 1035935127148740636) (lf 981886983818403986) (lf 981886983818403986)) (node (lf 12416622745) (lf 8412616104405159706654) (lf 12416622745) (lf 12416622745)) (node (lf 14967070931) (lf 16577691740) (lf 14967070931) (lf 14967070931)) (lf 9372081034554964132026)) (node (node (lf 8191210140077751713934) (lf 1144021519816441908) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 9298023808194401697964) (lf 9298275998224501112872) (lf 9298023808194401697964) (lf 9298023808194401697964)) (node (lf 8657838175) (lf 84671925010446) (lf 8657838175) (lf 8657838175)) (lf 17249067201))) (node (node (node (lf 92919001325701) (lf 3227973) (lf 92919001325701) (lf 92919001325701)) (node (lf 15503581351) (lf 8265006119719660945432) (lf 15503581351) (lf 15503581351)) (node (lf 745549) (lf 8486529196882861523002) (lf 745549) (lf 745549)) (node (lf 1941613) (lf 6051252713483388846100) (lf 1941613) (lf 1941613))) (node (node (lf 2080579607) (lf 3449251) (lf 2080579607) (lf 2080579607)) (node (lf 1532083) (lf 8486340029205837201436) (lf 1532083) (lf 1532083)) (node (lf 120960574963860) (lf 9298167937122211463254) (lf 120960574963860) (lf 120960574963860)) (lf 8389566517)) (node (node (lf 10478164998020239958036) (lf 1135014319085289502) (lf 10478164998020239958036) (lf 10478164998020239958036)) (node (lf 16845873339) (lf 7822194198753371848744) (lf 16845873339) (lf 16845873339)) (node (lf 105181121531399715726917660) (lf 17180917879) (lf 105181121531399715726917660) (lf 105181121531399715726917660)) (lf 141304224719085)) (node (node (lf 87046201075363972919820312) (lf 1116999922857476160) (lf 87046201075363972919820312) (lf 87046201075363972919820312)) (node (lf 12953575583) (lf 8412580083304722071596) (lf 12953575583) (lf 12953575583)) (node (lf 141302345474209) (lf 120956211920916) (lf 141302345474209) (lf 141302345474209)) (lf 3514795)))) (node (node (node (node (lf 1106053) (lf 3490077) (lf 1106053) (lf 1106053)) (node (lf 15235063971) (lf 1008923977362178134) (lf 15235063971) (lf 15235063971)) (node (lf 141300197695649) (lf 9150593961442522431532) (lf 141300197695649) (lf 141300197695649)) (node (lf 134156258156770) (lf 122056528871456) (lf 134156258156770) (lf 134156258156770))) (node (node (lf 2214715401) (lf 3277145) (lf 2214715401) (lf 2214715401)) (node (lf 15772016813) (lf 9371954879332323426328) (lf 15772016813) (lf 15772016813)) (node (lf 1810637) (lf 9298167925027583557696) (lf 1810637) (lf 1810637)) (node (lf 69826438324327) (lf 9445723847825856102436) (lf 69826438324327) (lf 69826438324327))) (node (node (lf 84122774184073) (lf 878288798956634136) (lf 84122774184073) (lf 84122774184073)) (node (lf 93696104730989123072213014) (lf 8265105201110486532124) (lf 93696104730989123072213014) (lf 93696104730989123072213014)) (node (lf 8120885333) (lf 2023475) (lf 8120885333) (lf 8120885333)) (lf 2040055)) (node (node (lf 52228882915351) (lf 963877534184423468) (lf 52228882915351) (lf 52228882915351)) (node (lf 35738221912093) (lf 9297996775047603634216) (lf 35738221912093) (lf 35738221912093)) (node (lf 69825498701911) (lf 140749501890664) (lf 69825498701911) (lf 69825498701911)) (lf 141304358756543))) (node (node (node (lf 303109) (lf 3211569) (lf 303109) (lf 303109)) (node (lf 125905692565667) (lf 1144040762276560998) (lf 125905692565667) (lf 125905692565667)) (node (lf 1630279) (lf 9298167915131978907694) (lf 1630279) (lf 1630279)) (node (lf 9076870067985174806694) (lf 12617318460) (lf 9076870067985174806694) (lf 9076870067985174806694))) (node (node (lf 46732801187861) (lf 3457381) (lf 46732801187861) (lf 46732801187861)) (node (lf 130304812884133) (lf 8412471988117571960860) (lf 130304812884133) (lf 130304812884133)) (node (lf 13893165199) (lf 9150548940839411433544) (lf 13893165199) (lf 13893165199)) (lf 1958125)) (node (node (lf 85232590957988797898440714) (lf 878288799225069596) (lf 85232590957988797898440714) (lf 85232590957988797898440714)) (node (lf 1515577) (lf 6420223629252828135454) (lf 1515577) (lf 1515577)) (node (lf 8120770585) (lf 16577052686) (lf 8120770585) (lf 8120770585)) (lf 8523849851)) (node (node (lf 122608365609119) (lf 1135014320159031342) (lf 122608365609119) (lf 122608365609119)) (node (lf 139100906021021) (lf 8412679160297501147176) (lf 139100906021021) (lf 139100906021021)) (node (lf 122609976598687) (lf 6051198663690790535176) (lf 122609976598687) (lf 122609976598687)) (lf 70926889394241))) (node (node (node (lf 13355835527) (lf 3440955) (lf 13355835527) (lf 13355835527)) (node (lf 1368103) (lf 8264898033328603856920) (lf 1368103) (lf 1368103)) (node (lf 7047028807) (lf 8412670162993851039802) (lf 7047028807) (lf 7047028807)) (node (lf 7449976939) (lf 129757271130206) (lf 7449976939) (lf 7449976939))) (node (node (lf 99516071190661) (lf 3244399) (lf 99516071190661) (lf 99516071190661)) (node (lf 385069) (lf 7822203199355556839452) (lf 385069) (lf 385069)) (node (lf 14698602707) (lf 8412724220483030745172) (lf 14698602707) (lf 14698602707)) (lf 2056371)) (node (node (lf 33537319477275) (lf 878294296917508126) (lf 33537319477275) (lf 33537319477275)) (node (lf 16711688377) (lf 8265096195010743402526) (lf 16711688377) (lf 16711688377)) (node (lf 16846119067) (lf 1466472) (lf 16846119067) (lf 16846119067)) (lf 70926889492541)) (node (node (lf 35736342749213) (lf 963877535123947578) (lf 35736342749213) (lf 35736342749213)) (node (lf 9298023808193998979228) (lf 9150368781461153497132) (lf 9298023808193998979228) (lf 9298023808193998979228)) (node (lf 6510321697) (lf 108861181181966) (lf 6510321697) (lf 6510321697)) (lf 141304224751809))) (node (node (node (lf 900803497552822404) (lf 3162439) (lf 900803497552822404) (lf 900803497552822404)) (node (lf 7046766631) (lf 7822320290746845429784) (lf 7046766631) (lf 7046766631)) (node (lf 12175328519692063703050) (lf 9298276008120105762874) (lf 12175328519692063703050) (lf 12175328519692063703050)) (node (lf 13429720636300764741676) (lf 8781650059574266019860) (lf 13429720636300764741676) (lf 13429720636300764741676))) (node (node (lf 10671562903) (lf 3219847) (lf 10671562903) (lf 10671562903)) (node (lf 33538661720085) (lf 8265006121918684200988) (lf 33538661720085) (lf 33538661720085)) (node (lf 134155184283796) (lf 9372081014206750490710) (lf 134155184283796) (lf 134155184283796)) (lf 16980582645)) (node (node (lf 103914386186389) (lf 878300894658461736) (lf 103914386186389) (lf 103914386186389)) (node (lf 16845856923) (lf 9150359772062875484200) (lf 16845856923) (lf 16845856923)) (node (lf 139103322218715) (lf 1071955127135223822) (lf 139103322218715) (lf 139103322218715)) (lf 141304224653501)) (node (node (lf 106113677910169) (lf 963880284506996808) (lf 106113677910169) (lf 106113677910169)) (node (lf 17114325179) (lf 9371810775139363586092) (lf 17114325179) (lf 17114325179)) (node (lf 7181492323) (lf 130851816718356) (lf 7181492323) (lf 7181492323)) (lf 3326217)))) (node (node (node (node (lf 1204359) (lf 3490079) (lf 1204359) (lf 1204359)) (node (lf 1351717) (lf 1135024766928781398) (lf 1351717) (lf 1351717)) (node (lf 1153027620231151776) (lf 9150611975841031946284) (lf 1153027620231151776) (lf 1153027620231151776)) (node (lf 1099008066820260004) (lf 140748226822176) (lf 1099008066820260004) (lf 1099008066820260004))) (node (node (lf 1204243) (lf 3277149) (lf 1204243) (lf 1204243)) (node (lf 102266259734690) (lf 6198817663272125448220) (lf 102266259734690) (lf 102266259734690)) (node (lf 6375989319) (lf 9371981922920320254016) (lf 6375989319) (lf 6375989319)) (node (lf 13503584176538181550126) (lf 990900776652734534) (lf 13503584176538181550126) (lf 13503584176538181550126))) (node (node (lf 101715094446217) (lf 878300893584719896) (lf 101715094446217) (lf 101715094446217)) (node (lf 1515671) (lf 9150593952646429409308) (lf 1515671) (lf 1515671)) (node (lf 6510272537) (lf 16577003528) (lf 6510272537) (lf 6510272537)) (lf 2039929)) (node (node (lf 52231030431759) (lf 1116999921515298860) (lf 52231030431759) (lf 52231030431759)) (node (lf 68723570810909) (lf 9371810772940340330536) (lf 68723570810909) (lf 68723570810909)) (node (lf 69825364418591) (lf 81372987424776) (lf 69825364418591) (lf 69825364418591)) (lf 9445881521099733975230))) (node (node (node (lf 1105927) (lf 3424565) (lf 1105927) (lf 1105927)) (node (lf 125905692598437) (lf 6198808653873847435288) (lf 125905692598437) (lf 125905692598437)) (node (lf 12027736546106405347334) (lf 8264979113515059462196) (lf 12027736546106405347334) (lf 12027736546106405347334)) (node (lf 66527500755017) (lf 120959567364166) (lf 66527500755017) (lf 66527500755017))) (node (node (lf 83418980840614172431630340) (lf 3539303) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 4228243471) (lf 6420241642551826022428) (lf 4228243471) (lf 4228243471)) (node (lf 1695945) (lf 8486529204579442917448) (lf 1695945) (lf 1695945)) (lf 111830139851395718072385586)) (node (node (lf 120407194837147) (lf 878300893853155356) (lf 120407194837147) (lf 120407194837147)) (node (lf 8120639541) (lf 7822194193255813709854) (lf 8120639541) (lf 8120639541)) (node (lf 1794139) (lf 16577200160) (lf 1794139) (lf 1794139)) (lf 16980599019)) (node (node (lf 122608365592731) (lf 900827139937992756) (lf 122608365592731) (lf 122608365592731)) (node (lf 106115557073053) (lf 8486511172588747358248) (lf 106115557073053) (lf 106115557073053)) (node (lf 9371954918371161194654) (lf 8117414143935113560072) (lf 9371954918371161194654) (lf 9371954918371161194654)) (lf 14167680481138641207360))) (node (node (node (lf 1122313) (lf 3350935) (lf 1122313) (lf 1122313)) (node (lf 6912598055) (lf 7822194189957278826520) (lf 6912598055) (lf 6912598055)) (node (lf 57729259986953) (lf 9371900854828492554298) (lf 57729259986953) (lf 57729259986953)) (node (lf 16040960235) (lf 15972810856) (lf 16040960235) (lf 16040960235))) (node (node (lf 117110136348821) (lf 3482023) (lf 117110136348821) (lf 117110136348821)) (node (lf 368681) (lf 9297942725255005323292) (lf 368681) (lf 368681)) (node (lf 1744981) (lf 9298185950421209350228) (lf 1744981) (lf 1744981)) (lf 9224480056518695862450)) (node (node (lf 51131384569883) (lf 878307491057238046) (lf 51131384569883) (lf 51131384569883)) (node (lf 9150449853405299277976) (lf 8412724190796216795166) (lf 9150449853405299277976) (lf 9150449853405299277976)) (node (lf 68725987057749) (lf 15838666860) (lf 68725987057749) (lf 68725987057749)) (lf 114852675792889672658419772)) (node (node (lf 53330676293663) (lf 1116999922454822970) (lf 53330676293663) (lf 53330676293663)) (node (lf 4362592287) (lf 7084387488397454164012) (lf 4362592287) (lf 4362592287)) (node (lf 15101321437) (lf 129751902421006) (lf 15101321437) (lf 15101321437)) (lf 17249018081))) (node (node (node (lf 900812294652502148) (lf 3293511) (lf 900812294652502148) (lf 900812294652502148)) (node (lf 7046897705) (lf 9371846792941266337816) (lf 7046897705) (lf 7046897705)) (node (lf 1925325) (lf 8486403099391829803072) (lf 1925325) (lf 1925325)) (node (lf 15906726117) (lf 990876587396923418) (lf 15906726117) (lf 15906726117))) (node (node (lf 14429642899) (lf 3441021) (lf 14429642899) (lf 14429642899)) (node (lf 103916265447589) (lf 7822320292945868685340) (lf 103916265447589) (lf 103916265447589)) (node (lf 5839052823) (lf 9150621011627589025888) (lf 5839052823) (lf 5839052823)) (lf 16980549861)) (node (node (lf 121506840682645) (lf 954870334661230632) (lf 121506840682645) (lf 121506840682645)) (node (lf 35738222026797) (lf 7822203205952626606120) (lf 35738222026797) (lf 35738222026797)) (node (lf 139103322218709) (lf 891811143248035872) (lf 139103322218709) (lf 139103322218709)) (lf 139104664395965)) (node (node (lf 123705863938201) (lf 1117002671837872200) (lf 123705863938201) (lf 123705863938201)) (node (lf 1581121) (lf 9371846803936382615596) (lf 1581121) (lf 1581121)) (node (lf 15369789603) (lf 103364428267546) (lf 15369789603) (lf 15369789603)) (lf 3293455))))) (node (node (node (node (node (lf 155653) (lf 3326229) (lf 155653) (lf 155653)) (node (lf 1008911880453079196) (lf 1026937269984591883) (lf 1008911880453079196) (lf 1008911880453079196)) (node (lf 96718788228421268288241696) (lf 9298113870836938735660) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 7315726437) (lf 129752707727386) (lf 7315726437) (lf 7315726437))) (node (node (lf 81605370723245044522893318) (lf 3260747) (lf 81605370723245044522893318) (lf 81605370723245044522893318)) (node (lf 828755251310133384) (lf 9150539907251877609496) (lf 828755251310133384) (lf 828755251310133384)) (node (lf 1925315) (lf 8265096213702441074752) (lf 1925315) (lf 1925315)) (node (lf 15906676941) (lf 891800694129475616) (lf 15906676941) (lf 15906676941))) (node (node (lf 1253401) (lf 3506559) (lf 1253401) (lf 1253401)) (node (lf 134702859460757) (lf 7896161312436369653788) (lf 134702859460757) (lf 134702859460757)) (node (lf 1108007568553951430) (lf 9372081019704308629600) (lf 1108007568553951430) (lf 1108007568553951430)) (lf 16443416757)) (node (node (lf 990895282853224602) (lf 1116999921246863400) (lf 990895282853224602) (lf 990895282853224602)) (node (lf 68723570860085) (lf 9297942731852075089960) (lf 68723570860085) (lf 68723570860085)) (node (lf 8265136760400524181660) (lf 1112497972228702268) (lf 8265136760400524181660) (lf 8265136760400524181660)) (lf 9445872513899808129212))) (node (node (node (lf 1597603) (lf 3195173) (lf 1597603) (lf 1597603)) (node (lf 55528894341157) (lf 1135030264486920288) (lf 55528894341157) (lf 55528894341157)) (node (lf 1859779) (lf 9372080991117006307372) (lf 1859779) (lf 1859779)) (node (lf 108203214782563847118798886) (lf 11006705700) (lf 108203214782563847118798886) (lf 108203214782563847118798886))) (node (node (lf 10403111059) (lf 3244383) (lf 10403111059) (lf 10403111059)) (node (lf 1417261) (lf 9371657643955939688476) (lf 1417261) (lf 1417261)) (node (lf 7449731087) (lf 8265096218100487585864) (lf 7449731087) (lf 7449731087)) (node (lf 16040911023) (lf 1153042459476688988) (lf 16040911023) (lf 16040911023))) (node (node (lf 828746454143238280) (lf 963877532842246168) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 1564839) (lf 9298185919634883772444) (lf 1564839) (lf 1564839)) (node (lf 8120967253) (lf 98415418343432) (lf 8120967253) (lf 8120967253)) (lf 141303956283577)) (node (node (lf 88521357615247) (lf 900827139535339566) (lf 88521357615247) (lf 88521357615247)) (node (lf 106115557187741) (lf 9371846801737359360040) (lf 106115557187741) (lf 106115557187741)) (node (lf 140202833862875) (lf 108860778528776) (lf 140202833862875) (lf 140202833862875)) (lf 70927023841377))) (node (node (node (lf 4765048839) (lf 3408183) (lf 4765048839) (lf 4765048839)) (node (lf 125906229436549) (lf 8412417942723020161048) (lf 125906229436549) (lf 125906229436549)) (node (lf 8486466157489772093634) (lf 9298167918430513791028) (lf 8486466157489772093634) (lf 8486466157489772093634)) (node (lf 57731139051561) (lf 140750776959046) (lf 57731139051561) (lf 57731139051561))) (node (node (lf 117108257235091) (lf 3178861) (lf 117108257235091) (lf 117108257235091)) (node (lf 12819226767) (lf 7895981168451274506268) (lf 12819226767) (lf 12819226767)) (node (lf 1843401) (lf 9371981927318366765128) (lf 1843401) (lf 1843401)) (lf 2007219)) (node (node (lf 837756402579759250) (lf 963877533110681628) (lf 837756402579759250) (lf 837756402579759250)) (node (lf 8120639513) (lf 7822257243650597011486) (lf 8120639513) (lf 8120639513)) (node (lf 14832853203) (lf 13289021510) (lf 14832853203) (lf 14832853203)) (lf 17114816699)) (node (node (lf 8191210140627843104918) (lf 1035935128759353396) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 139100905971869) (lf 9150611973642008690728) (lf 139100905971869) (lf 139100905971869)) (node (lf 6510338141) (lf 1062924286098735112) (lf 6510338141) (lf 6510338141)) (lf 17249067257))) (node (node (node (lf 92919001325703) (lf 3547567) (lf 92919001325703) (lf 92919001325703)) (node (lf 11745419427) (lf 9371720692151699734552) (lf 11745419427) (lf 11745419427)) (node (lf 13490512009) (lf 9150593969139103825978) (lf 13490512009) (lf 13490512009)) (node (lf 1958123) (lf 8117288046444081840142) (lf 1958123) (lf 1958123))) (node (node (lf 7822230220957683957892) (lf 3375481) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 483379) (lf 7379535384781250838556) (lf 483379) (lf 483379)) (node (lf 121510330785941) (lf 8412724221582542372950) (lf 121510330785941) (lf 121510330785941)) (lf 8121131061)) (node (node (lf 10478020867438799962132) (lf 1026927928028200990) (lf 10478020867438799962132) (lf 10478020867438799962132)) (node (lf 12819341499) (lf 9372062969021915398174) (lf 12819341499) (lf 12819341499)) (node (lf 105181121531399715726983244) (lf 16577839214) (lf 105181121531399715726983244) (lf 105181121531399715726983244)) (lf 141304224768189)) (node (node (lf 4362346521) (lf 1008913531800387648) (lf 4362346521) (lf 4362346521)) (node (lf 8523341855) (lf 7379562415175108132908) (lf 8523341855) (lf 8523341855)) (node (lf 141302345490593) (lf 90169885884436) (lf 141302345490593) (lf 141302345490593)) (lf 3162371)))) (node (node (node (node (lf 286731) (lf 3244315) (lf 286731) (lf 286731)) (node (lf 10699552943005363372067) (lf 1135023667417153620) (lf 10699552943005363372067) (lf 10699552943005363372067)) (node (lf 106115557171361) (lf 9150548925446248644652) (lf 106115557171361) (lf 106115557171361)) (node (lf 107598678076773038304280612) (lf 103364830920736) (lf 107598678076773038304280612) (lf 107598678076773038304280612))) (node (node (lf 113261375774854) (lf 3195219) (lf 113261375774854) (lf 113261375774854)) (node (lf 101166412497032) (lf 8412724187497681911832) (lf 101166412497032) (lf 101166412497032)) (node (lf 761933) (lf 9371900858127027437632) (lf 761933) (lf 761933)) (node (lf 139104127590605) (lf 1071944679627227168) (lf 139104127590605) (lf 139104127590605))) (node (node (lf 2214797321) (lf 3309953) (lf 2214797321) (lf 2214797321)) (node (lf 9002857885867424759956) (lf 9150539909450900865052) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 9076798001593970114710) (lf 9372081021903331885156) (lf 9076798001593970114710) (lf 9076798001593970114710)) (lf 1040503)) (node (node (lf 18144022454287) (lf 878304193461829676) (lf 18144022454287) (lf 18144022454287)) (node (lf 35738221977645) (lf 8264979106917989695528) (lf 35738221977645) (lf 35738221977645)) (node (lf 9298167940976408625308) (lf 135804585050206) (lf 9298167940976408625308) (lf 9298167940976408625308)) (lf 70927023726687))) (node (node (node (lf 2483101701) (lf 3522857) (lf 2483101701) (lf 2483101701)) (node (lf 99517145063587) (lf 1144039662764933220) (lf 99517145063587) (lf 99517145063587)) (node (lf 1459221259950292996) (lf 9371846805035894243374) (lf 1459221259950292996) (lf 1459221259950292996)) (node (lf 1108016365720846502) (lf 108864268189756) (lf 1108016365720846502) (lf 1108016365720846502))) (node (node (lf 29139004497941) (lf 3375457) (lf 29139004497941) (lf 29139004497941)) (node (lf 12684992677) (lf 7379454319987958022172) (lf 12684992677) (lf 12684992677)) (node (lf 1695887) (lf 9371900862525073948744) (lf 1695887) (lf 1695887)) (lf 140203773485231)) (node (node (lf 32437673631771) (lf 1116999920173121560) (lf 32437673631771) (lf 32437673631771)) (node (lf 2023591) (lf 9298275991627431346204) (lf 2023591) (lf 2023591)) (node (lf 8120967241) (lf 9529876494) (lf 8120967241) (lf 8120967241)) (lf 136905708437688)) (node (node (lf 122606352326807) (lf 1026927929101942830) (lf 122606352326807) (lf 122606352326807)) (node (lf 139100906021045) (lf 9150539916047970631720) (lf 139100906021045) (lf 139100906021045)) (node (lf 140202833862815) (lf 129751499767816) (lf 140202833862815) (lf 140202833862815)) (lf 70927023611969))) (node (node (node (lf 13355786375) (lf 3522871) (lf 13355786375) (lf 13355786375)) (node (lf 8412526037914533249156) (lf 7084306412609045069848) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 8486466157489704943750) (lf 7822320309438543102010) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 13282196222757367775272) (lf 130856648556636) (lf 13282196222757367775272) (lf 13282196222757367775272))) (node (node (lf 86321931657349) (lf 3309933) (lf 86321931657349) (lf 86321931657349)) (node (lf 131404458745999) (lf 9297933718055750565916) (lf 131404458745999) (lf 131404458745999)) (node (lf 14430150867) (lf 8265105231896812109908) (lf 14430150867) (lf 14430150867)) (lf 2023603)) (node (node (lf 981886983952621714) (lf 1116999920441557020) (lf 981886983952621714) (lf 981886983952621714)) (node (lf 16711622837) (lf 9150485867354883948574) (lf 16711622837) (lf 16711622837)) (node (lf 16846151899) (lf 14898937907) (lf 16846151899) (lf 16846151899)) (lf 2072701)) (node (node (lf 1318945) (lf 878307492936286266) (lf 1318945) (lf 1318945)) (node (lf 9298023808194401697948) (lf 9372080988917983051816) (lf 9298023808194401697948) (lf 9298023808194401697948)) (node (lf 6510338081) (lf 87970459942926) (lf 6510338081) (lf 6510338081)) (lf 141304358772929))) (node (node (node (lf 110511187370117) (lf 3260741) (lf 110511187370117) (lf 110511187370117)) (node (lf 15503515783) (lf 8412580072309605793816) (lf 15503515783) (lf 15503515783)) (node (lf 876621) (lf 9150611983537613340730) (lf 876621) (lf 876621)) (node (lf 68726792429613) (lf 8117288049742616723476) (lf 68726792429613) (lf 68726792429613))) (node (node (lf 5838675991) (lf 3473785) (lf 5838675991) (lf 5838675991)) (node (lf 1466531) (lf 9150422815860589019164) (lf 1466531) (lf 1466531)) (node (lf 1098999269653364884) (lf 9371954913417183887446) (lf 1098999269653364884) (lf 1098999269653364884)) (lf 7852564565)) (node (node (lf 88521223397525) (lf 1144021518340046878) (lf 88521223397525) (lf 88521223397525)) (node (lf 138001394393243) (lf 7895981175048344272936) (lf 138001394393243) (lf 138001394393243)) (node (lf 105181121517887267174711324) (lf 17181892736) (lf 105181121517887267174711324) (lf 105181121517887267174711324)) (lf 141304224719069)) (node (node (lf 88521357631641) (lf 1135014321366990912) (lf 88521357631641) (lf 88521357631641)) (node (lf 17114341567) (lf 8486367059599694495788) (lf 17114341567) (lf 17114341567)) (node (lf 17248821409) (lf 122055723565076) (lf 17248821409) (lf 17248821409)) (lf 3547567)))) (node (node (node (node (lf 1204357) (lf 3522845) (lf 1204357) (lf 1204357)) (node (lf 1368227) (lf 1026938375871692886) (lf 1368227) (lf 1368227)) (node (lf 869299194305118368) (lf 9298167914032467279916) (lf 869299194305118368) (lf 869299194305118368)) (node (lf 1099008066820260004) (lf 10738270240) (lf 1099008066820260004) (lf 1099008066820260004))) (node (node (lf 122889) (lf 3178845) (lf 122889) (lf 122889)) (node (lf 12550791331) (lf 9298185917435860516888) (lf 12550791331) (lf 12550791331)) (node (lf 1941709) (lf 9371954901322555981888) (lf 1941709) (lf 1941709)) (node (lf 69826438291503) (lf 891816087292264508) (lf 69826438291503) (lf 69826438291503))) (node (node (lf 88520954929289) (lf 878294296514854936) (lf 88520954929289) (lf 88520954929289)) (node (lf 1515699) (lf 9371909845535072895004) (lf 1515699) (lf 1515699)) (node (lf 5839167513) (lf 9127223304) (lf 5839167513) (lf 5839167513)) (lf 2089207)) (node (node (lf 34636696870927) (lf 1008913530458210348) (lf 34636696870927) (lf 34636696870927)) (node (lf 68723839311901) (lf 8265006128515753967656) (lf 68723839311901) (lf 68723839311901)) (node (lf 53332690001951) (lf 140754065293416) (lf 53332690001951) (lf 53332690001951)) (lf 140203773386943))) (node (node (node (lf 10000343173) (lf 3309873) (lf 10000343173) (lf 10000343173)) (node (lf 125906229436579) (lf 1135043458626453624) (lf 125906229436579) (lf 125906229436579)) (node (lf 56630687899719) (lf 8486529190285791756334) (lf 56630687899719) (lf 56630687899719)) (node (lf 66527500755045) (lf 129754989428796) (lf 66527500755045) (lf 66527500755045))) (node (node (lf 83417800140907063963435012) (lf 3539301) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 129754989961380) (lf 8486258964412544385052) (lf 129754989961380) (lf 129754989961380)) (node (lf 16040845519) (lf 9371909869724328706120) (lf 16040845519) (lf 16040845519)) (lf 2105583)) (node (node (lf 85232590957989897410068490) (lf 878294296783290396) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 4362543157) (lf 7822176178857304195102) (lf 4362543157) (lf 4362543157)) (node (lf 12691900407449786155080) (lf 12013748250) (lf 12691900407449786155080) (lf 12691900407449786155080)) (lf 8389615675)) (node (node (lf 87421577519247) (lf 1144021519413788718) (lf 87421577519247) (lf 87421577519247)) (node (lf 106115557138605) (lf 8486466136592473571368) (lf 106115557138605) (lf 106115557138605)) (node (lf 140202699579551) (lf 8117261021547782684680) (lf 140202699579551) (lf 140202699579551)) (lf 70926620958785))) (node (node (node (lf 13355901063) (lf 3506491) (lf 13355901063) (lf 13355901063)) (node (lf 3154452519) (lf 9297915701458217795608) (lf 3154452519) (lf 3154452519)) (node (lf 4899528713) (lf 8486457139288823463994) (lf 4899528713) (lf 4899528713)) (node (lf 7315742819) (lf 130856782774366) (lf 7315742819) (lf 7315742819))) (node (node (lf 117108257235077) (lf 3260783) (lf 117108257235077) (lf 117108257235077)) (node (lf 4362461225) (lf 8264925057125391384604) (lf 4362461225) (lf 4362461225)) (node (lf 14430134419) (lf 9150593983432754987092) (lf 14430134419) (lf 14430134419)) (lf 1859795)) (node (node (lf 51129505521691) (lf 878296495940796446) (lf 51129505521691) (lf 51129505521691)) (node (lf 12416524441) (lf 8412670147600688250910) (lf 12416524441) (lf 12416524441)) (node (lf 9224371956933029675162) (lf 2023528) (lf 9224371956933029675162) (lf 9224371956933029675162)) (lf 70926889361469)) (node (node (lf 35736342749209) (lf 1008913531397734458) (lf 35736342749209) (lf 35736342749209)) (node (lf 1564735) (lf 9297942734051098345516) (lf 1564735) (lf 1564735)) (node (lf 70925010313249) (lf 120955809267726) (lf 70925010313249) (lf 70925010313249)) (lf 17249050849))) (node (node (node (lf 900812293645844612) (lf 3211591) (lf 900812293645844612) (lf 900812293645844612)) (node (lf 2751766537) (lf 7896107267041817853976) (lf 2751766537) (lf 2751766537)) (node (lf 1695949) (lf 7822320312737077985344) (lf 1695949) (lf 1695949)) (node (lf 13429788191944845393964) (lf 8117414153830718210074) (lf 13429788191944845393964) (lf 13429788191944845393964))) (node (node (lf 10268893319) (lf 3375485) (lf 10268893319) (lf 10268893319)) (node (lf 93091568025198314593337380) (lf 8486367050803601473564) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 1761367) (lf 9150612004428334268512) (lf 1761367) (lf 1761367)) (lf 16712114405)) (node (node (lf 121506572230805) (lf 878304193193394216) (lf 121506572230805) (lf 121506572230805)) (node (lf 9224227824150620029082) (lf 9297933724652820332584) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 123709890977949) (lf 1112492471986126868) (lf 123709890977949) (lf 123709890977949)) (lf 141304224522429)) (node (node (lf 123705863954585) (lf 1008916280780783688) (lf 123705863954585) (lf 123705863954585)) (node (lf 12819226783) (lf 7822320301741961707564) (lf 12819226783) (lf 12819226783)) (node (lf 6913024035) (lf 140747421515796) (lf 6913024035) (lf 6913024035)) (lf 3162383)))) (node (node (node (node (lf 1335431) (lf 3211553) (lf 1335431) (lf 1335431)) (node (lf 55528088969251) (lf 1144031966183538774) (lf 55528088969251) (lf 55528088969251)) (node (lf 1153027620231119008) (lf 9371972904725949218860) (lf 1153027620231119008) (lf 1153027620231119008)) (node (lf 134156258156708) (lf 103365099356196) (lf 134156258156708) (lf 134156258156708))) (node (node (lf 1812111379) (lf 3293533) (lf 1812111379) (lf 1812111379)) (node (lf 128654538801314) (lf 7822131141761518780444) (lf 128654538801314) (lf 128654538801314)) (node (lf 7449731143) (lf 9298276011418640646208) (lf 7449731143) (lf 7449731143)) (node (lf 110621361574202983892762670) (lf 999907975907491910) (lf 110621361574202983892762670) (lf 110621361574202983892762670))) (node (node (lf 101715631349897) (lf 878304192119652376) (lf 101715631349897) (lf 101715631349897)) (node (lf 2023609) (lf 9298167905236374257692) (lf 2023609) (lf 2023609)) (node (lf 8120885321) (lf 1112467182413004808) (lf 8120885321) (lf 8120885321)) (lf 8121131113)) (node (node (lf 86441664369572614550798358) (lf 1135014320024813612) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (node (lf 68723570745373) (lf 8412616109902717845544) (lf 68723570745373) (lf 68723570745373)) (node (lf 105785658228184424664186958) (lf 84671522357256) (lf 105785658228184424664186958) (lf 105785658228184424664186958)) (lf 9445881518900173848766))) (node (node (node (lf 1006706695) (lf 3473717) (lf 1006706695) (lf 1006706695)) (node (lf 125906229469349) (lf 6346382606463792283672) (lf 125906229469349) (lf 125906229469349)) (node (lf 127008023060679) (lf 8265006135112823734324) (lf 127008023060679) (lf 127008023060679)) (node (lf 66527500754985) (lf 122059079008326) (lf 66527500754985) (lf 66527500754985))) (node (node (lf 83418980840616371454885892) (lf 3178857) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (node (lf 7449468943) (lf 6641602571436743295004) (lf 7449468943) (lf 7449468943)) (node (lf 1843407) (lf 9150611991234194735176) (lf 1843407) (lf 1843407)) (lf 2023669)) (node (node (lf 120409073885339) (lf 878304192388087836) (lf 120409073885339) (lf 120409073885339)) (node (lf 4362543145) (lf 7895981169550786134046) (lf 4362543145) (lf 4362543145)) (node (lf 6376104027) (lf 12013830180) (lf 6376104027) (lf 6376104027)) (lf 16980599003)) (node (node (lf 122606218043535) (lf 954870335466537012) (lf 122606218043535) (lf 122606218043535)) (node (lf 139101174472877) (lf 9150593959243499175976) (lf 139101174472877) (lf 139101174472877)) (node (lf 9371954918371161129118) (lf 846751503716155400) (lf 9371954918371161129118) (lf 9371954918371161129118)) (lf 141304359002361))) (node (node (node (lf 2751668233) (lf 3375425) (lf 2751668233) (lf 2751668233)) (node (lf 11342766243) (lf 7895981166252251250712) (lf 11342766243) (lf 11342766243)) (node (lf 860233) (lf 8265105217603160948794) (lf 860233) (lf 860233)) (node (lf 15906726115) (lf 17180917864) (lf 15906726115) (lf 15906726115))) (node (node (lf 6641530511650192507012) (lf 3391859) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 532525) (lf 6862999529118679597084) (lf 532525) (lf 532525)) (node (lf 761941) (lf 9150621005030519259220) (lf 761941) (lf 761941)) (lf 2007157)) (node (node (lf 33537319477269) (lf 900827138461597726) (lf 33537319477269) (lf 33537319477269)) (node (lf 1531963) (lf 9150593953745941037086) (lf 1531963) (lf 1531963)) (node (lf 53332555767837) (lf 16577822828) (lf 53332555767837) (lf 53332555767837)) (lf 114852675792889672658288700)) (node (node (lf 2214830105) (lf 1144021520219095098) (lf 2214830105) (lf 2214830105)) (node (lf 8523358271) (lf 7822257251347178405932) (lf 8523358271) (lf 8523358271)) (node (lf 141302345490653) (lf 130851414065166) (lf 141302345490653) (lf 141302345490653)) (lf 17249018049))) (node (node (node (lf 122891) (lf 3342663) (lf 122891) (lf 122891)) (node (lf 7046766601) (lf 7896161310237346398232) (lf 7046766601) (lf 7046766601)) (node (lf 1695939) (lf 9150485886046581620800) (lf 1695939) (lf 1695939)) (node (lf 16980484331) (lf 7305649331493499338784) (lf 16980484331) (lf 16980484331))) (node (node (lf 10671546503) (lf 3539325) (lf 10671546503) (lf 10671546503)) (node (lf 103916265447573) (lf 8412616103305648078876) (lf 103916265447573) (lf 103916265447573)) (node (lf 122609976631495) (lf 9298194964217533874272) (lf 122609976631495) (lf 122609976631495)) (lf 16980549845)) (node (node (lf 121508719763613) (lf 963877533915988008) (lf 121508719763613) (lf 121508719763613)) (node (lf 35738222026781) (lf 8264925063722461151272) (lf 35738222026781) (lf 35738222026781)) (node (lf 123709890928797) (lf 1112510064977739808) (lf 123709890928797) (lf 123709890928797)) (lf 139104127525053)) (node (node (lf 123708011454621) (lf 1135017070347386952) (lf 123708011454621) (lf 123708011454621)) (node (lf 4362575905) (lf 7896161321232462676012) (lf 4362575905) (lf 4362575905)) (node (lf 15772475619) (lf 108861986488346) (lf 15772475619) (lf 15772475619)) (lf 3326223))))) (node (node (node (node (node (lf 90119) (lf 3490073) (lf 90119) (lf 90119)) (node (lf 1008911880453079192) (lf 1026937276360065108) (lf 1008911880453079192) (lf 1008911880453079192)) (node (lf 106115691421857) (lf 9371900847131911159852) (lf 106115691421857) (lf 106115691421857)) (node (lf 59930430971941) (lf 130852219371546) (lf 59930430971941) (lf 59930430971941))) (node (node (lf 113811198828687) (lf 3293515) (lf 113811198828687) (lf 113811198828687)) (node (lf 101166412513444) (lf 8265105198911463276568) (lf 101166412513444) (lf 101166412513444)) (node (lf 1925339) (lf 8486457142587358347328) (lf 1925339) (lf 1925339)) (node (lf 15906676909) (lf 8707755003485306273824) (lf 15906676909) (lf 15906676909))) (node (node (lf 18143619751945) (lf 3539327) (lf 18143619751945) (lf 18143619751945)) (node (lf 134702322458773) (lf 8265096193911231774748) (lf 134702322458773) (lf 134702322458773)) (node (lf 1108007568553951382) (lf 9150621013826612281444) (lf 1108007568553951382) (lf 1108007568553951382)) (lf 9298276040562678857908)) (node (node (lf 990895282651873428) (lf 1135014319756378152) (lf 990895282651873428) (lf 990895282651873428)) (node (lf 33539064438813) (lf 9371729708147047514152) (lf 33539064438813) (lf 33539064438813)) (node (lf 9298167940976811344028) (lf 1112519962461585468) (lf 9298167940976811344028) (lf 9298167940976811344028)) (lf 9335178535360133824700))) (node (node (node (lf 873787397950718084) (lf 3227941) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 88255274378863047984037892) (lf 1144037463741677664) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 6778691657) (lf 8264979110216524578862) (lf 6778691657) (lf 6778691657)) (node (lf 108203214755541699262988326) (lf 129753378816036) (lf 108203214755541699262988326) (lf 108203214755541699262988326))) (node (node (lf 14161240211) (lf 3277151) (lf 14161240211) (lf 14161240211)) (node (lf 4094009381) (lf 6346436651858344083484) (lf 4094009381) (lf 4094009381)) (node (lf 1695943) (lf 8412670170690432434248) (lf 1695943) (lf 1695943)) (node (lf 17114718415) (lf 1071978764487688286) (lf 17114718415) (lf 17114718415))) (node (node (lf 828750302635278472) (lf 1008913529116033048) (lf 828750302635278472) (lf 828750302635278472)) (node (lf 1564823) (lf 9150620974244193681436) (lf 1564823) (lf 1564823)) (node (lf 6510256153) (lf 135798813687816) (lf 6510256153) (lf 6510256153)) (lf 140754200477940)) (node (node (lf 105014166282395) (lf 954870335063883822) (lf 105014166282395) (lf 105014166282395)) (node (lf 139101174472891) (lf 7896161319033439420456) (lf 139101174472891) (lf 139101174472891)) (node (lf 123710025195679) (lf 120955406614536) (lf 123710025195679) (lf 123710025195679)) (lf 70927023841345))) (node (node (node (lf 9597689991) (lf 3424567) (lf 9597689991) (lf 9597689991)) (node (lf 6641602578041397330052) (lf 6346436649659320827928) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 7896134315035445444742) (lf 9298185932829023305780) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 66527500509225) (lf 122060555403356) (lf 66527500509225) (lf 66527500509225))) (node (node (lf 99516339626131) (lf 3195245) (lf 99516339626131) (lf 99516339626131)) (node (lf 16040583343) (lf 8264916049926136627228) (lf 16040583343) (lf 16040583343)) (node (lf 123159128408264) (lf 9298276015816687157320) (lf 123159128408264) (lf 123159128408264)) (lf 2056439)) (node (node (lf 981871590655615122) (lf 1008913529384468508) (lf 981871590655615122) (lf 981871590655615122)) (node (lf 12953526453) (lf 8264979101420431556638) (lf 12953526453) (lf 12953526453)) (node (lf 16846135515) (lf 16577511494) (lf 16846135515) (lf 16846135515)) (lf 16846250171)) (node (node (lf 8191210140627843104910) (lf 1116999922052169780) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 139100905906333) (lf 9371972902526925963304) (lf 139100905906333) (lf 139100905906333)) (node (lf 70925010329693) (lf 1071931485487693832) (lf 70925010329693) (lf 70925010329693)) (lf 141304358969537))) (node (node (node (lf 110511187370119) (lf 3178821) (lf 110511187370119) (lf 110511187370119)) (node (lf 15503515811) (lf 7379562404179991855128) (lf 15503515811) (lf 15503515811)) (node (lf 13490503816) (lf 9298167921729048674362) (lf 13490503816) (lf 13490503816)) (node (lf 1925347) (lf 891790798524825614) (lf 1925347) (lf 1925347))) (node (node (lf 7822230220957885309060) (lf 3408249) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 417827) (lf 7822257242551085383708) (lf 417827) (lf 417827)) (node (lf 134705007206549) (lf 8486511197877514797142) (lf 134705007206549) (lf 134705007206549)) (lf 8389566565)) (node (node (lf 85837127663781805736280084) (lf 1035935127282958366) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 105016045559963) (lf 7084324435803647606824) (lf 105016045559963) (lf 105016045559963)) (node (lf 105180088500219139439820828) (lf 17180917811) (lf 105180088500219139439820828) (lf 105180088500219139439820828)) (lf 139105067180253)) (node (node (lf 6509830169) (lf 1026927930309902400) (lf 6509830169) (lf 6509830169)) (node (lf 12953575611) (lf 7896071249239915102252) (lf 12953575611) (lf 12953575611)) (node (lf 17248821469) (lf 103364025614356) (lf 17248821469) (lf 17248821469)) (lf 3252619)))) (node (node (node (node (lf 286739) (lf 3277083) (lf 286739) (lf 286739)) (node (lf 11208532131) (lf 1144030866671910996) (lf 11208532131) (lf 11208532131)) (node (lf 141300197728441) (lf 9371909854331165917228) (lf 141300197728441) (lf 141300197728441)) (node (lf 130307497681061) (lf 108862389141536) (lf 130307497681061) (lf 130307497681061))) (node (node (lf 113261375897743) (lf 3211609) (lf 113261375897743) (lf 113261375897743)) (node (lf 11745468579) (lf 9150593950447406153752) (lf 11745468579) (lf 11745468579)) (node (lf 893005) (lf 8486511185782886891584) (lf 893005) (lf 893005)) (node (lf 9298226494919463764140) (lf 8781713116566119088160) (lf 9298226494919463764140) (lf 9298226494919463764140))) (node (node (lf 84626873552489231146975240) (lf 107214463729675) (lf 84626873552489231146975240) (lf 84626873552489231146975240)) (node (lf 9002839869819446395028) (lf 9298113862040845713436) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 6510272597) (lf 9372063008604333998182) (lf 6510272597) (lf 6510272597)) (lf 974951)) (node (node (lf 52229017165851) (lf 878307491996762156) (lf 52229017165851) (lf 52229017165851)) (node (lf 35738221977629) (lf 8412553059507934543912) (lf 35738221977629) (lf 35738221977629)) (node (lf 1826911) (lf 1112518865231642718) (lf 1826911) (lf 1826911)) (lf 115457138711704186634747966))) (node (node (node (lf 73733) (lf 3457327) (lf 73733) (lf 73733)) (node (lf 125905424130211) (lf 1117019164512288870) (lf 125905424130211) (lf 125905424130211)) (node (lf 1459221260487163908) (lf 8265096203806836424750) (lf 1459221260487163908) (lf 1459221260487163908)) (node (lf 1108012517094375590) (lf 120958896275516) (lf 1108012517094375590) (lf 1108012517094375590))) (node (node (lf 46731190542357) (lf 3490145) (lf 46731190542357) (lf 46731190542357)) (node (lf 15906218149) (lf 7822176177757792567324) (lf 15906218149) (lf 15906218149)) (node (lf 14966972615) (lf 8265105225299742343240) (lf 14966972615) (lf 14966972615)) (lf 140203773255855)) (node (node (lf 85232590831888008332066826) (lf 1135014318682636312) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 2023575) (lf 9372062967922403770396) (lf 2023575) (lf 2023575)) (node (lf 6510157849) (lf 12013649934) (lf 6510157849) (lf 6510157849)) (lf 140754200477880)) (node (node (lf 105014166282383) (lf 1035935128356700206) (lf 105014166282383) (lf 105014166282383)) (node (lf 103916399599773) (lf 9298113868637915480104) (lf 103916399599773) (lf 103916399599773)) (node (lf 122610245099679) (lf 130851011411976) (lf 122610245099679) (lf 122610245099679)) (lf 70926889590881))) (node (node (node (lf 10134610055) (lf 3359035) (lf 10134610055) (lf 10134610055)) (node (lf 8412526040113556504708) (lf 7822176175558769311768) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 1646665) (lf 9371846811632964010042) (lf 1646665) (lf 1646665)) (node (lf 13282196222757233557544) (lf 140752253354076) (lf 13282196222757233557544) (lf 13282196222757233557544))) (node (node (lf 99516339658901) (lf 3162479) (lf 99516339658901) (lf 99516339658901)) (node (lf 1071961176664227982) (lf 9371720694350722990108) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 14698586323) (lf 8412679184486756958292) (lf 14698586323) (lf 14698586323)) (lf 2056419)) (node (node (lf 1286173) (lf 1135014318951071772) (lf 1286173) (lf 1286173)) (node (lf 12953526441) (lf 9371846796239801221150) (lf 12953526441) (lf 12953526441)) (node (lf 14967070875) (lf 14899142750) (lf 14967070875) (lf 14967070875)) (lf 68727732019293)) (node (node (lf 18144022470681) (lf 900827140340645946) (lf 18144022470681) (lf 18144022470681)) (node (lf 9298023808194401632412) (lf 8264925065921484406828) (lf 9298023808194401632412) (lf 9298023808194401632412)) (node (lf 70925010329633) (lf 90169483231246) (lf 70925010329633) (lf 70925010329633)) (lf 17249050873))) (node (node (node (lf 110512261243017) (lf 3293509) (lf 110512261243017) (lf 110512261243017)) (node (lf 8486285992611741450374) (lf 9298023787849274884120) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 876623) (lf 9298185936127558189114) (lf 876623) (lf 876623)) (node (lf 13429788191944845590604) (lf 8781370836397368541204) (lf 13429788191944845590604) (lf 13429788191944845590604))) (node (node (lf 5838725143) (lf 3539321) (lf 5838725143) (lf 5838725143)) (node (lf 1466515) (lf 9297996768450533867548) (lf 1466515) (lf 1466515)) (node (lf 134154714497172) (lf 9150621006130030886998) (lf 134154714497172) (lf 134154714497172)) (lf 7852564533)) (node (node (lf 103914654638235) (lf 878296496611885096) (lf 103914654638235) (lf 103914654638235)) (node (lf 12819325083) (lf 8264916056523206393896) (lf 12819325083) (lf 12819325083)) (node (lf 105181121531399715324264476) (lf 891811142040076302) (lf 105181121531399715324264476) (lf 105181121531399715324264476)) (lf 141304224719037)) (node (node (lf 106113677910173) (lf 1144021520621748288) (lf 106113677910173) (lf 106113677910173)) (node (lf 12819325103) (lf 9150449846254446313516) (lf 12819325103) (lf 12819325103)) (node (lf 1153045214564941984) (lf 9932963860) (lf 1153045214564941984) (lf 1153045214564941984)) (lf 3383707)))) (node (node (node (node (lf 1335429) (lf 3359007) (lf 1335429) (lf 1335429)) (node (lf 15235080355) (lf 1035945575126450262) (lf 15235080355) (lf 15235080355)) (node (lf 1153027620231151800) (lf 9371954890327439704108) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 129757741858980) (lf 129753110380576) (lf 129757741858980) (lf 129757741858980))) (node (node (lf 270351) (lf 3195229) (lf 270351) (lf 270351)) (node (lf 15772016803) (lf 9298275989428408090648) (lf 15772016803) (lf 15772016803)) (node (lf 15906611405) (lf 9298185939426093072448) (lf 15906611405) (lf 15906611405)) (node (lf 13503516619794991923246) (lf 8191345264005464424508) (lf 13503516619794991923246) (lf 13503516619794991923246))) (node (node (lf 88520954912905) (lf 878296495538143256) (lf 88520954912905) (lf 88520954912905)) (node (lf 1564857) (lf 8412724189696705167388) (lf 1564857) (lf 1564857)) (node (lf 6510272585) (lf 12013600776) (lf 6510272585) (lf 6510272585)) (lf 2023655)) (node (node (lf 52228882915343) (lf 1026927928967725100) (lf 52228882915343) (lf 52228882915343)) (node (lf 33538661785629) (lf 9150449844055423057960) (lf 33538661785629) (lf 33538661785629)) (node (lf 69825498701903) (lf 1153057310265835630) (lf 69825498701903) (lf 69825498701903)) (lf 9445881521099734106334))) (node (node (node (lf 11074084997) (lf 3375413) (lf 11074084997) (lf 11074084997)) (node (lf 99517413531813) (lf 1144050657881211000) (lf 99517413531813) (lf 99517413531813)) (node (lf 12027736550504854519879) (lf 9150620984139798331438) (lf 12027736550504854519879) (lf 12027736550504854519879)) (node (lf 57731273498697) (lf 130854501072956) (lf 57731273498697) (lf 57731273498697))) (node (node (lf 83418980732527781374738436) (lf 3359079) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 1433647) (lf 9150341751067296202780) (lf 1433647) (lf 1433647)) (node (lf 14966972559) (lf 9150593976835685220424) (lf 14966972559) (lf 14966972559)) (lf 2105581)) (node (node (lf 87421711769747) (lf 878296495806578716) (lf 87421711769747) (lf 87421711769747)) (node (lf 3825639465) (lf 8264898036627138740254) (lf 3825639465) (lf 3825639465)) (node (lf 12691792315561036808216) (lf 16577151002) (lf 12691792315561036808216) (lf 12691792315561036808216)) (lf 8523833403)) (node (node (lf 105014032031887) (lf 878304193998700596) (lf 105014032031887) (lf 105014032031887)) (node (lf 106115557138589) (lf 9150548923247225389096) (lf 106115557138589) (lf 106115557138589)) (node (lf 9371954918371161194702) (lf 8191047997842755108872) (lf 9371954918371161194702) (lf 9371954918371161194702)) (lf 14167680482238421270592))) (node (node (node (lf 13356032135) (lf 3522875) (lf 13356032135) (lf 13356032135)) (node (lf 6912548903) (lf 9371702677753190219800) (lf 6912548903) (lf 6912548903)) (node (lf 7047028807) (lf 9150539925943575281722) (lf 7047028807) (lf 7047028807)) (node (lf 7449960547) (lf 140752387571806) (lf 7449960547) (lf 7449960547))) (node (node (lf 117110136316053) (lf 3285391) (lf 117110136316053) (lf 117110136316053)) (node (lf 385065) (lf 8412499009715336232988) (lf 385065) (lf 385065)) (node (lf 14698569875) (lf 9298167936022699835476) (lf 14698569875) (lf 14698569875)) (lf 1859763)) (node (node (lf 33537051025429) (lf 878300893987373086) (lf 33537051025429) (lf 33537051025429)) (node (lf 16711622825) (lf 9150539910550412492830) (lf 16711622825) (lf 16711622825)) (node (lf 1810525) (lf 15838576691) (lf 1810525) (lf 1810525)) (lf 68727329366109)) (node (node (lf 4362346527) (lf 1026927929907249210) (lf 4362346527) (lf 4362346527)) (node (lf 4362592315) (lf 6862999537914772619308) (lf 4362592315) (lf 4362592315)) (node (lf 8657838113) (lf 122055320911886) (lf 8657838113) (lf 8657838113)) (lf 17249050817))) (node (node (node (lf 7379454317793297612932) (lf 3227975) (lf 7379454317793297612932) (lf 7379454317793297612932)) (node (lf 7046766629) (lf 8265042148516679974936) (lf 7046766629) (lf 7046766629)) (node (lf 1679555) (lf 7896107289032050409536) (lf 1679555) (lf 1679555)) (node (lf 110016824868412175078228012) (lf 8191246166121964421146) (lf 110016824868412175078228012) (lf 110016824868412175078228012))) (node (node (lf 14429659287) (lf 3391869) (lf 14429659287) (lf 14429659287)) (node (lf 93091568025198314593337364) (lf 9298023790048298139676) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 6376054867) (lf 9298185957018279116896) (lf 6376054867) (lf 6376054867)) (lf 16712114389)) (node (node (lf 121508719730843) (lf 878307491728326696) (lf 121508719730843) (lf 121508719730843)) (node (lf 1548349) (lf 9371720700947792756776) (lf 1548349) (lf 1548349)) (node (lf 139103053766869) (lf 1153057304226037780) (lf 139103053766869) (lf 139103053766869)) (lf 139104664527069)) (node (node (lf 123708011454623) (lf 1026930679290298440) (lf 123708011454623) (lf 123708011454623)) (node (lf 17114325167) (lf 8412616112101741101100) (lf 17114325167) (lf 17114325167)) (node (lf 15504023779) (lf 87971265249306) (lf 15504023779) (lf 15504023779)) (lf 3211535)))) (node (node (node (node (lf 1597575) (lf 3277089) (lf 1597575) (lf 1597575)) (node (lf 29140078370853) (lf 1026943873429831776) (lf 29140078370853) (lf 29140078370853)) (node (lf 1153027620096901280) (lf 9150620983040286703660) (lf 1153027620096901280) (lf 1153027620096901280)) (node (lf 1892455) (lf 108862657576996) (lf 1892455) (lf 1892455))) (node (node (lf 10134659219) (lf 3342685) (lf 10134659219) (lf 10134659219)) (node (lf 128655344124076) (lf 7895918118056491204636) (lf 128655344124076) (lf 128655344124076)) (node (lf 5302181903) (lf 9372062987713613070400) (lf 5302181903) (lf 5302181903)) (node (lf 17114718443) (lf 1071965570348154950) (lf 17114718443) (lf 17114718443))) (node (node (lf 6789122479188201341064) (lf 878307490654584856) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 1564851) (lf 9371954881531346681884) (lf 1564851) (lf 1564851)) (node (lf 5839069209) (lf 806234502379896840) (lf 5839069209) (lf 5839069209)) (lf 8658034793)) (node (node (lf 86441664369572614550798350) (lf 1144021519279570988) (lf 86441664369572614550798350) (lf 86441664369572614550798350)) (node (lf 95509714830349899919622172) (lf 8486403086197690269736) (lf 95509714830349899919622172) (lf 95509714830349899919622172)) (node (lf 105784551419033653416149022) (lf 87970057289736) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (lf 9408965512754617893054))) (node (node (node (lf 4764803079) (lf 3506485) (lf 4764803079) (lf 4764803079)) (node (lf 125905424130181) (lf 7084252369413516525592) (lf 125905424130181) (lf 125905424130181)) (node (lf 118210990497927) (lf 9371846808334429126708) (lf 118210990497927) (lf 118210990497927)) (node (lf 57731273269289) (lf 13288407110) (lf 57731273269289) (lf 57731273269289))) (node (node (lf 83418980840616371656237060) (lf 3211625) (lf 83418980840616371656237060) (lf 83418980840616371656237060)) (node (lf 11142328850567594819598) (lf 6862963500321660567580) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 15101173961) (lf 9371972920119112007752) (lf 15101173961) (lf 15101173961)) (lf 2056437)) (node (node (lf 102815008776339) (lf 878307490923020316) (lf 102815008776339) (lf 102815008776339)) (node (lf 4362543129) (lf 8264916051025648255006) (lf 4362543129) (lf 4362543129)) (node (lf 6241869851) (lf 16577232932) (lf 6241869851) (lf 6241869851)) (lf 16980598971)) (node (node (lf 122608365592719) (lf 963877534721294388) (lf 122608365592719) (lf 122608365592719)) (node (lf 139101174472861) (lf 9298167911833444024360) (lf 139101174472861) (lf 139101174472861)) (node (lf 9371954918370892693662) (lf 891787499989942280) (lf 9371954918370892693662) (lf 9371954918370892693662)) (lf 17249067261))) (node (node (node (lf 4899151881) (lf 3408193) (lf 4899151881) (lf 4899151881)) (node (lf 11745435815) (lf 8264916047727113371672) (lf 11745435815) (lf 11745435815)) (node (lf 598025) (lf 9150548933142830039098) (lf 598025) (lf 598025)) (node (lf 16846266603) (lf 130857722298476) (lf 16846266603) (lf 16846266603))) (node (node (lf 7822122132367603810436) (lf 3506547) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 532521) (lf 7084360458003596869660) (lf 532521) (lf 532521)) (node (lf 6241820693) (lf 9298276022413756923988) (lf 6241820693) (lf 6241820693)) (lf 8389599349)) (node (node (lf 51129505521685) (lf 954870333990141982) (lf 51129505521685) (lf 51129505521685)) (node (lf 11585104751533025091634) (lf 9298167906335885885470) (lf 11585104751533025091634) (lf 11585104751533025091634)) (node (lf 68725987057693) (lf 15972810803) (lf 68725987057693) (lf 68725987057693)) (lf 114852565098911132447113276)) (node (node (lf 35736342732825) (lf 900827140743299136) (lf 35736342732825) (lf 35736342732825)) (node (lf 4228341791) (lf 8264979109117012951084) (lf 4228341791) (lf 4228341791)) (node (lf 123710025212065) (lf 140747018862606) (lf 123710025212065) (lf 123710025212065)) (lf 141303956119745))) (node (node (node (lf 221195) (lf 3162443) (lf 221195) (lf 221195)) (node (lf 89464347826474012186542088) (lf 8265096191712208519192) (lf 89464347826474012186542088) (lf 89464347826474012186542088)) (node (lf 1794255) (lf 9298059838636526469184) (lf 1794255) (lf 1794255)) (node (lf 15906726061) (lf 8191093047033168429088) (lf 15906726061) (lf 15906726061))) (node (node (lf 14429708439) (lf 3359103) (lf 14429708439) (lf 14429708439)) (node (lf 101716973625493) (lf 8486403079600620503068) (lf 101716973625493) (lf 101716973625493)) (node (lf 122609976631447) (lf 9371981940512506298464) (lf 122609976631447) (lf 122609976631447)) (lf 16980549813)) (node (node (lf 121508719730837) (lf 1008913530189774888) (lf 121508719730837) (lf 121508719730837)) (node (lf 68723839311931) (lf 8412499016312405999656) (lf 68723839311931) (lf 68723839311931)) (node (lf 139103322218653) (lf 1062947929088426016) (lf 139103322218653) (lf 139103322218653)) (lf 9445872513900345131228)) (node (node (lf 123708011454617) (lf 1144024269602144328) (lf 123708011454617) (lf 123708011454617)) (node (lf 8657575997) (lf 8265096202707324796972) (lf 8657575997) (lf 8657575997)) (node (lf 15504007331) (lf 120956614574106) (lf 15504007331) (lf 15504007331)) (lf 3178773))))))
set_option maxRecDepth 524288 in
private def p30076 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x2362801c03904951fce024804b066101ee42d87f280f301e4009807a91bb1bec3c048458eb215aa128c3130d762374422424984a2005c12442cb80a20b2c0465001868e0d4406e4fff836a0cc27fec5450db53fee1a8834701c5213618988651099202e479880a9f57199c7d54fef8a9e06e47f74ff99c1a37ec0aa8e2e9fef108c2444ff5854a0aa47c68e1c9d630bac7584ff393ca27bc3d489ea9137226c46b886c9fe3150c2c24fef9f8e051a7f6ce4702b638027f5c7430f353fa63ac86749fcf2f2c5df87a917993f9616283309fc7011c7f0c03500e10dd617583f106e93f7e7ef815302c237fa11fc2c9047d3f7e708815b1bed3b8e3898ee28cc71b3c331862f0d613f7604786a90b793f6e2ea856a9fb30bac1ba4fd78592199414e45098e32108c2844fd58cd21b6a7e9c21105413f462dd8fcf8a963f3638c85089f9708141018351082d3f260a68fc78036022a40dc8b110353f167dc86da9f87174c2b34fc181e63d827c0c1b91f013efe19384149def03cc77b4fbd8e3203fc2844f91882e081a400c8e31001202640488f110cd3df67be85b9011613347c84fbb842209327dcc4250cce12227dbc6690cce1b6a7acc5431eb1208642d88209e931c647a44fb58ba215927d9c17b0b093ec624985e9098d3ebe01184889f5b153c0a44fab84320a8a7d4c7950b793e9e01b811d050601ea7d2c4250db53e8e33284889f4308441234f9f86a210527cec5c70ad53e6e1648f99808e3ada7cbc11700e53e561558e409f270b24046481f91ae207a44bc8f3112d3e4602785089f1f004c0454f8d85923e2e3328f0e9f131bf43c04f8781421e227c2c04701153e0e33282a29f0302847bfc54f028d3df638c87150b813dee23c84751ef31c6438a85b69eef0c8436b862c80ef0a0c03b4f75918210b27b9c7e910dd203e46b880e9ee3084415a4f6f84220a8a3b2c7650ede1b6a7b6c2ad0422092a7b5c6751ed316fc44e4f678816104c1984f6588ee3d8e17782ed004d20d645488348897108475983310892112c12e84af004e13542834ecf892e3b3a7b0c07500e60d5409148cd835606bc19845bf915223322ddc5bf08fe16ea353c481090e16e22d2c7430e2a1f242d287968d3f1a9c34f84889ebf03ec28348438e2a0fcc421479b8e2a1e6a7aec2e9019e0d2c1864f5b86360c5c0e54f598bbe1622444c88908e53bbe3898eee8e5f1c4c39748c791e6231a395c7130e553d5e78f82f69eab0d643954f5387da1f2c20e436185ca04b41b04f5185ca0d8247fc90111fd1ca638983570e513d3e2a08197025d3d36193841c90d323cc4344f4b8efa16227a4c4cd0a1120ee475883a9e8f02c417b484f9202213a7a2c2630c5d3d0e0e382f69e831c4c3944f3f8df61a0c3bf4f3d8e260d5c3954f2d8df63cb279dc34f1e730fb420b4f3781ae1612420c1631bfd1fb63f6884085ef0b8c17b4f358e2a1ce43cb4f3385d20ee41a386ff061920ae46d882a9e631a2c3c248e991d623a2188c2e9062136ce058805d1b653cbe174834706193cb63418780838f20e447341c383860c9c0e34f2b82b237da794c6fb0d06184c367877e9e4f1bfc3c148638fda218a792c5f70c2522e646d88b89e471c4c37c834d0e513c862fb862e9e3f217c41cc8f91071210e3a2879a8fdf1fbc4218312916f240445b4f1d84d61a943184f1b8da60cc2403c703061d1fae3f588069e330bac38a87450db50c2e174830a861f0ba41874f178e6a0d7e172835e9e2b1ce43cc4f138cc23c3a788c17b04113c3e108829c9e1b3c2405b4f0b94c6149452d4f0990da200e46b88029e0f133427747898a92051a184c2e906111e163c486bf0f093c1638c80f7099a141a770c7130dea3b9a30ec6fd0f0d185e3898ee0883f1c5c13385ff0c5904a630b86c10c390486094831b0241106e20f831708353c0e5cd8b950f522e5a780c0a1028d3bfe605851918213bf638086129df72fa43d58c169df30d541454ef786a207cc0934ef59db21814460c86f0c961fa63f488c09de72324435c8e310d53bc619284169ddf0d4c3974eed90d223cc447444988421122775c71306ae1cba279c34f06aa081a275c4eb0d8613ca774c6bf0da213a2417c8db105d0a36131863085130a2418c828c9dcf0d5c3964edf9dbe2a14545850f151d3b9606b84ee9dc70d643974ee186b21cb25dbcee1176e2ef42878bac9dc33b845d8851317513b8628c8525174d3b7e53e8a870a2629fa53ec5190a4a29f276ec5e30b7d3b6e37a87268fcf10b443587e7119219ca76cc48f0c0a00bc2164ed7891e18143394ed5868e1062769c8d711353b46247860b006610b2767c661091120a643787e910523b22766c86f1d9722a4414472b8de61caa764c03304ee18241134ec7834a022a762c07500e63b0e1aa82869d830d4420e48dd91f22372439c8f110e53afe00e801700e93af6230842c819b0fe439c80cc8feb23c43fa4ebb822a0cc275cc8f11011209e47188269d6f12b40464eb588f6120426348af8ab61ba43ae47c1916222ba066c7150b5a1f043cd40c1818203340134eb38e2e098c1984eb187e61d141ba423f89720242117c22f047e009a757c26b0c653ab6131862c9d57149429885191502333c754c0f70a0d33be387871119dd18961eb83d9185108e62f88624845712141158239004d) (ReplayFast.packedGroup 6 0x146c05b510d896e06c4045510ba05214f42395109856e023a883c4b70b71415604e905480ef046c03b51058bba1622766cecd0859440e2578448a203153c0e450ff90d210aa876c70321d941f6332907ca1fb027c1984827904e089a87dc73f1fb1434e15490d2905300cc41450d38ca6212486950f99d9a089a87bc027018e093a87ac02f091a137422f8fc3113610aa0dec1bd011543ce2a68669091121262df8848a1e300cc3058430a1df21dc43f50ed84860c2a875c48d09c6418444d9052a1d31d442ea856ea1cf0cec391482990524192872c6050fcd431e04e80312152431c3ff846b1d7204ba871c48f085543862c485850dfa1cec36d50df813a42ca86ec74507e70fcc3cc50db87e2052a830c03120c1436625b81b91f09435e446887888e73b4c2394fc19f8201ca86ac5230a1e10e2406c87710193f0e26e8fc2a1a7182c85350d18662046c7f150cf81fe142a776c42b1dda14da810c53f2166172475c9020a19b128442350cb89b21b6a864c34b0619431e27090a91e1210aa862c805113d430e272908ca1830844157824a9fcb0b047f250bf837a06fc19850bd89aa3f32829c5c920a542ee0ba80a1029542e62a18582a16f08d401350b5862e0712859c18f216315040974fff809e01441984f4f893a3d3a0dbc1b71ffd42be00e824ca01b108480650a989c242a2856c057066142ae04e80b6a153042405b50a78ca619ca852c4970eee139c2c550a38432180283ad0750db542861a58126a13f0a74150825f213b0fbc167509b8b8e1592806c65b20192006400880ca11f13e48474cb18c4232c284cc34f050d425e1168026a12b037438280dea12706c425b8f84a12317ac2c4508f893a188421b508d8cbe197436d508b84321862844c2470496184418640bb8042026c12382f10175421e43b8898a10b1fa4327508389f210e2840cffd0db6197c244507f8c822ada83ec2c9054541ee42588a2a0f31b54283504b893a412a83bc55306e6052a83ac0a309b1400e010824a81cf400c18640e181ce005407050738a8e15247ec5071834e3f72837c5510db53fde3b38ffd1fee1b6a836c1a5203941862469060a0d712cc046506989c602da833c4e10855419622990629f2712e47c950638c1210b2830c4e30855417e1a48705061941761f987450f3d416e2fb862ca0b3022c0278330a0af1334283480f901e11ca82ac5411112204409750538a7a159a75dc11d1d7540a629e9028a0a310e4827d04d0855412e30484532095413643988669d7b182475e504b885a18844338873087541262e8871f19a9411e15b8f12a08b0fbc7ec50438b3e41064538878a07f150c2578ecea05b40b481c503d89a202a281dc04d00e540e604e8159025d40de3a48374a06b0cc4819c0f901fa009a818c4ef0b1540be24887510cf140b64048fe0a057219c29f8846a05317142b35027809a009a812c0a9004d408e24887510ce9408644a8566a03f1fcc038501d82da3c0280dc6d11f994066428885ea01f13742154ff5841e009a483c857120d3fbe33a84710ad523e60b688f89fc3138c2184fdd8072403a7d4c8d90d2d3df629f8f71813a04ca7a7c62108753bd621d8ee58d2e3b7646c887a94fb045c7f0490d82220464198490b8972023a480c4b300a6024247cc0a101bd23de3328f831ee20a7a479c02101b91a6632982bd0d3123c62598053011523ae02684212015238e25c8fdc91c312dc7be46638d8e198a46fc2ab1fe9236e2308ef491af12d47d448cf80fe3d3a459c7051dc922c62548edc90cb14c453e42398e1e08e2313c70f0c4d0d8e17283628e471c2c39147918e1a1e423c7c70d0f1d04d603f8134826701fc099413180fe04c2097c07f025d0bd617182f485f30b8c17c408580fa021242dc4b71fdd215e4328856905b2194416481590ca20523f2c8eb0fc9204642d8810900b216c40247fd90b61ff2265c8f30995212e479884a904b23cc41248139162204a106c8db041922a646d88b2914323e447b485191f2214240bc901102d224e454890c90b322a442c489191ae242a446c8d71125222e471889090ef238c43b488191e22202423c8f1108d00464788010910f23c4467488591e2228235dc8e10d75220e46f86ba8997223426548819116132a239c88508e521fe4418472909722042394849910e11ca423c87f08e50c4e42583129047212418947e5908e0c4a106c823041900463f28010a02f1184302802f0fcf123c3f34f558e263d527bbc7dd1ddd3d1638b8f449ebf13547af4f158e2a3c5278ec7171e393c8638b8f209e771f2c79d4edb8e263b6a773c7131dcd0a3638b828c9db3118476c444d88421132222c42108891e5e38a87968f3f1c543cf47998e2a1e6226cc42309b11cb6389872c8e4f1c4c393479d8e2a1e72054c2ef01510c36174830c8c5f1c5c3174eaf8e2e3aba319c7170c6518ae38b862a9d5b1c5c756462d8e2e18b2318c7170c61111e21084468c0310943004ea98e323aa2282c7190a09143638c850c8a0f1c64283450b8e32142a165c4b905951b363668f76a02b12b47c250138f9e3cf2789c2af1e2533be3858cee91ab2354453c8d7114d404638f864ea01f0cc408c82ff01b9403625884889ffb151c7fe500b806e40261088026a00f13e42398439110223cc43a500588ea11fc2c248d99152)) (q (ReplayFast.packedGroup 6 0x3e9286fc15121bd42ae0a890aaa5071bdc39352818a7a126c423527f8b5a1e6a887c54f221d49f6330829ca4f7129c7675037828640da87cd0f9085949e62668504a19b14f486652098952482293bc4ad011d49d60f9919ca4e70f8439b835f120e1e3a0e3d25b038e439a938c0a102893fd621080571fe9420e24d9082a4df03dc091526d8f3a210c1f683ce8d5f1ab435784889ff31cd43ae4fdf9fbe3fe2935c70501ae4322934c6e10c86499e1a18722a47b0f8491e526583ae3d72931c0ff0395498642788369dcf1bdc773525f8dd60bda92ec6bf0e59496e37282f4a4b30d1c92bc6ff06151f4e3e983530e55495638f8e58a4a7033c0915251819e0602927c6f30e4d493639a8f50a4970fdc3ce52498e661e42923cf23049d49163b391dca4871dd42c452418e6e1e4291fc3490e0608f4187523d8e6e16643c852358df248d291dc3eb083148e604e80bca46f0d341865235869a1cb2919c34d0df20c2a797c70501b63cba7a5c17d1e953f06210842323351f1e1a987c71e7103f61fa807300ea03f47e0811b04be0cc2918c6f70c2d48be13582cea45b1e4c0d985bc91ab1a6c46a859ca4570a1c03c52299dc63bac03c52278ffa22aa912ceeb1dc601c2911c3bb0835488601b82fb0506091a90fc549228d48763bd86daa427150c2549212a42315240bb9210a4370cc47f283650535486675885baa42f0da40a2514982e6452290ac5890b0a12243bd876909ca3e92909c5db0b7948461b48148a41f1214358520d869e1072905c4b300a623c4223818b09ea167a904c5e3098d481e3eb8208a40b0d2c1844077806e01da901c04d00e948060208f4ea3ff137c29b51fd88f60a828fdc485004d2e7e3108b9ea3f3028480e85510f1247de84a84e901bd47d600e841f089110ee24e843a9dcb1274772843aa3e71e342e58d02a3e3129c23291ef809a11228f6c5f70c5547ae05281a3028d47a61a48308a3cf0c0412351e5855a3c3a8f1c17908220f4a8f0c281041e091a8efc2b30cc2471a8eec6110c1e1b6a8edc33b05f147662538466a3af0b941ef884ca3ab0d2c06b8124a3a7095c313c5f10c4d47461b4829e9f5f154c1b68faea39f117c80751cd855e3f4a8e5c24b0492084c18186daa39314fc0aa812e908b05842e4853d092221128e3c21106d20a828e2c497090e19f42c5443b807e10ea8e1c03321c947062ed84c6a37f084414d51bd8856226c2b251bb8116081c02780511ecd46e643785bf0cdd46de07f8506a36b11e426351b3814e13628d8c1b111e146be44c91ad90d610a2856c5431d9d015602a90ac8a4746b42948523192131e62928c78a35b32142968c88a3571c7c22e8ca89b8b11746e251a9892616128d3c021002e038a8d2c211049d468e7dd82b4a34317c4128519f80a612cc223519d86a210628cdc0f71f9946661938317024d3ebe7d7814aa15f004c85751978072038c8cac0210499464e8578070a32317a42c25163893e458a8c7c4f908a2328a8c6c4ad0115462e3be877b0c2546260bf80e0a30f15ec37e877ea20716b473cc3f90f39399e7e691030a0d2f6e385834501d61f9206ac0d5018a009a5ebc5071dbd0e5e1078483006e012c013439387260e5c1c38c38957b2f5c1be8abd06f22b021becbd706fa0e0c5ec4bd7957e2f5c1c78bda9517035c54546799cce065c73c40f181ea03c401346718ce211b433c518585860b1c198518382fa46063ba8586a017184c1578618996f120c8054caf81f6009a547c2ed04323ff2545c705061d2a1e8be8e35054e389a53cce250c16396253bc3f507e23e0a53aca8714ea2a2c53b851914f12a2e290851b196d29d65438caf14ea14c46594a87951e4604543852d15154606299852f19d12a3e28b851d0a3e2a3a8bfc041093e02128bec2a905563872873c6e521cd45ee42788f4a2f3005c1505177807203728bac09f01b93b7e76f886522e745cc28d851519a945ce668852719d1219629588650a42333287ec03901c2037c17490fca29b05bc8a6458d808210ea2c3c58708f216328b8c48702860a8a07ec0fd01e601ca8b7c14f01b945b6039807504be3b0a8b5c4ad098d45a63c685a0a2cf05c43c4516589f2458e0208438a2c31254263515f8a9e06a42dc515d8eb215b281cc53f2071456e33082a0a2b3226c2b651579022227a8aac4a30b3d454e215889b0acd3b1e2568ec6a2a3069480a514f82360bf406e514d88f611e41b4814b2297008415051498142451e1b4814aa28b095c31c827ea2873c8c12351418d4a44fe135862ca27b009c7b18265066144ee39d873d09111a163428612a27318d411c42cd859a06bc04751378e6e3d4289ac3e71fb144ce0fe83b7083141ae029906a9e8f1ba419f83911e8d44c63df83f70d523c52897c3dd080944b635f86c30b52141c193879aa2571a8c3ce4f5d87b6101265ec69f0f3132ee35e86cb09dd0f161e28f5c974304e41ba4b9d99762e845cf8635173932ee65e86430c7a32ea65eccc10c7232f2894c7390f353e7629e8f9c896b150c25a8488a24f1884892c64b22471fa443d51218e7e0a8288fc3f90f3d44762c2858d0a761d3488dc847118a19d288cc4810d4e16dc1fc8798907b20ac41e50dba1b63c0288bc543220d44562438584a22714fc2b351119da61592887c16d03523c0286ac43921aa) (ReplayFast.packedGroup 6 0x5329ddc4750b713c4608b8f109fb71d447ed53b989ba39b29dbc54902ee16229dac03501f94c2e9778053084200d47b180fca60b0c0498240fd808e3e6407e90149fab05d49854fab85463eac7ea50b98926176c85c40bb802a02ea9d9c5cd26554ec629d8fc2a75f0da485d518182fe46029d6c6531dad4c060b89300a2bb138c29e915c84b305ec2c3420d84b208329d5c49b25c54ea60db8900a74f10941098026a74b09ac31853a38a9205329d0c17d0b0d238e0dc88e2a73f19a414e539d834a4e229cdc34706614e6630490f8a05b14fc816539785fa03829cad39110cd4e4e26e9159229d4e4625092e2a0cf00c4833538f8216056405b538d814613a29c5c4a122354e268e3836902de121c0a453878ca641847798fe8a70b4dfc8ab9038a707418444d937ea703022c00d80dd068e08029bfc53f09c605642b3537d85fe03829bdc2c925914de638c87150b754dde15587590ce14dd6151829d056a4dce1d183af04114dc63e18f14a6df06948b3536d89f228029b5c3d305220f329b4d26b061a1bfc2c352db806e047496d536784be0a1a9b2c3e9082d4d8e36580a88cef3bcc33b5361807e420a9afc653219942ce40590b2a6bb0d74099535b8ca61274425514f891a453a855c4e12155041e8308f09020d4d663f0841aa6af0aac3ac911aa6ab0fb43ce53518baa4d42776c4f91dd94d4e0c785410b414d4620187510f7544162a191048ceb194c33a45dd8bba160a7f7c2ab0eb205847f7534f9c664b5c70142fb84220ab417d824e8d6312e438a8717059219943584fa9893a3ea29a6c1b911e141ee03f907aa64f046c993507b8a8241ec9834eed82123bb27d4c6210c0a194c247842d0fce3dd443782d11f5147260028eb923914d2e0378a8ca693194c99d534789d2038a9a2c86f0b7e19c282ac07f20a94d0e30590f8a6830b6c7ba533f8daa184a740c60b0c0a3a0299ec391038d02960528026a67700cc30582a90fcd4ce617482ed049929b60f481e714d94cde11b834907820c22776c03109c23bb2831c03320c54cd617482ed0d8a1b5c999c61304994cc601a8113013e037a997c28305020cc2996c17302954cae27c9306a65303cc198532785fe45da98ec21126394c961f883cca6470004990c8731e9d4c7e013809f1fc91206046847d090212dc01382a3011204fe07c813ea63b0ab48f3531b82fe16127c6c2ad1f194c660db8f86a62f194c3f3531586ba04d2989c5b50fc54c460108246a34b0ab48d2530f86024622977c4b325dd41a616484b90372023a083c155005e041c04e90689fd30aac7f44fc9896e06e47e4530d8a7e4c3288dc65322354c360aa8566a61715242c553098b7e19da983c18f0a82167a407c07f0a82203c86f4f6b908a1d647b5530382be4c0a982c0a102e645da981c4e320a54c062a48148a5c701fc97152c38a9e4b0a97fc60b055219ca97ed0e109114bee7af88eaa5f30b24835413f87e204fc0e250bb8a9242ea97bc047006e3d8a97ac04700a6119a85bc245216d400e00a9002a5e70ba4176824ea5e306249618184837b013c0de52ef8e2e1c64029844ca38b125c8e2868ea5db13342744db78a7e14f46db52eba0c2202481c52e99d521b6475d52e7822e3f8a972c7170899420624b9080a5c7150442352e1807e4ac2098c541031e04c296fc2ef05d6052a7e3c4b70372022a3c4c171034a3f1c3c452dd84224b4296dc28300e14b6638084eea5af02840b980390602039296ac55320dd4b4e0238f96a5a30a84822829ca29719848a551a580720c048d252cf88f2121c34752cd834e3fd47ee52cb8e3e14e2964c4b70362023a772c6211dc94b1e7e685c0a58b0bec12452c381420532960c70306154afe35f86cf0c3141664669058a57b1c6407f833085cf0f2c09c83d284530b9c1718228a577198415091cd21153b3624b877d02fa3d62114cecd04514a560898fe2a4db03cc091450181f6140287cc03321f147e60b691f8a05b00c481648e191e223821c9cf3524d90df61c9837ca09700cc82550a9806242a2810c1552041431e0a890c6a513123c94a522d891a4a220e3c33b038d473e2f2922ca2cb127c8b2514f805e473a432c10510c944ce01a914ea0cb0d1c8994ebd80664192016c02d1d790836173820c9fc300c47f0527587d649d292dc33b24b5478601b91e08b1b127c2c6524187c249028e9c63923a5476e37291daa38f0ab48e351838bd6460a878c48f21e144de1f09136859b12e41664f7d82b23df2797c3b71e5d49661dc9258a39b19848e647d18fa23d52851c66721452a2e1a58a8a878b1bfc1e252b981ee3d227afc7191ebd4ade37a8728a56b198434740e781ce0922959c42109114ac62298f4ea4f7108493d52af81e6072281fc421207d4ab62a481710b114aae1f482cea5530d1c20e52a78a7a167a952c6530d2d452e1b4914b02894a6e01c929aa5470da4938450181ee14048fb52a18e06184a47cc035022e23e294fc4a708ca3ec22fbc5f71d594a762a185df8bbe16128f3c03923cd4a6e1808ff5121a45da7c3c1751f0d4a662a481770b1543ae0af90eaa52f173427c849b0b3d3e5e01a8f96a52b1384878529386b23d02948c6211ee94a3e29f8fc3891a3f0a7c2c0fd1f094a362538446a51712bc244528989ba40a2943c0c3004d4a162448fa58846))) (q (q (ReplayFast.packedGroup 6 0x5221b8c47925be47ac8f8826b0e2e11941988ebb00f20d3c2618208844f04bc8f8847b06e21a948f8826b059e0d9411382a086e304bc23d91f104d61c5c232944106e20fa475d909900f10dc68f88465288209ac38b822725a20a841b88ebb00f2080410482870bc63d6a113c465009a005c8b6412fa3e209ac2328475009a111c84990150356141c36a82c90c59003e24594811832520c019843110de219c2df8ecb0fea3ae4113800f025e19cc720917f1bb504be2378471010a04bc6e54a79983229e25fbc1290916520460c8bf729060aa47258e411c0a37c422992eaa90737e46f2902d1c41306630286091c4d2fde60c8bf70c76306aa40c48b1cb239247018def27aa40b2a3fc25f050e0ad418b84950d6645ac167547d806a47e2981c48d260541e68cf8053095a11244788eb701fe41e48a0547b8116023c0098269121a4e0482c54798a9205d42c246ab8d5609ac2fe436d8aa60db294bd08320824a5a848c771212151de9788faca517153c210928a8bef013422485f700e94c6e2ed931aa8eb19843338614a8e70a440474fe98ca612447f451c1895247028b3c1a922cd51c637b872ca8df23c48b585ab233d14262ed8543037a3e6435486a10b6e142425a45ff84ce17fc317531f84224c7a821c4a309f2410c8b153ef8fba3d0299ec7b126793d760ea8f5ca4df07fc1a8926e907b0bd441e827e85f30ce405882f898871c9c39786c1063218b2571c4eb01424c9c55e838d1dd200dc3f98ae301ae044c198932f041e093401387011f492b8e27580a1157a0e3477490951f4a402255ec6bd27dd0e3636c86c509d10e065898c5d0706310a1becabd06fa0e0456e837b15bd0e061c6838115c551b601c8301049d03d607980f501152f3e7178de702b237ea5becbcf16de0b4c5be4bcf85ae0b6c5e7465d8cba180281ec0f9026e032481e546b811a0fd404554699c2a39240af8deea8cf1cdc1af5465806e092c1a4932f0fe6029226ac4d501f602a2a31c6f71e8151863bf83caa8bf0bac8e6545d80a612cc224545b85d60bbc0d2816d0289516636286d905d20bbc27480e4a89f153c17582ef289d515e2778582a8ab1df49d04ec980163b22a25c2b32895514e0b8943aa8a30a948ad544f83520532a26c66127d5512e17582e90efa05f41e8544985da0bac83e544785da0bbca22c06b00ca009aa21c2b122b70bb4175915aa8830c8418f82ed05d60a6c1508665059d440618f832305d60bbc0a2910125bd409e17682ef0842409a7e4c54f1f9150fe57b838515c550f63758ff8a877152496f543981be0d2c07254319db23922868d0d11c454cb638f87ba86db02841b6932ca6430584a185319a0ae162a2fec5fd0c5947b698c8d9c91e74fa49d6800126422312448c28d23da107c12547b791e6479a33ac7530cea1edc44888caa6d30d2c9b451078a9e06e488353b7892e4eda2eec5430bb94a560c790df0a824a52a1bc49d09f24d843c68879114e167221dc4550c12188413c843aa58706e4961543581424cb2a19c53d21de4d82892ced9209a4b8221dd125087550c63ac856ea85f4d8472b542da11a4fc2a15c001210519363f4864ca85312dc8565427893a1e342e584f90b4550962e684f919cd22ae40888aaa11f115c8474b718c0e2dc24cbc98b0446265aa02c6d10f014c1e07b850a8ab3156421448d389f2063c983854102a6228c452880b10ee501409748d191a2234c4348877085a00047a741bd896e06f2a11c45108ba38fa69bc6c90c3134d669b8d3506614a5640588a30b41203e250880ea523182494850d18f1a38aa776c5cd1dd92dc660c8b710c7a306a6c0d29521a135fe6bf8d810661508640383caa77313849dc541f81e607128d3c6190e061c048d353b78efa4edaa0ec5ab0a0d48763ba93b68ed31da490e541b874e052a78dc6c71e3550661a88122a82f05340c3541589ca028c06f4fb3892e3eca80ec17b2039504e77e86d509dd5046880814aa81f3bfc60d52cb8ba24b2a585caaf161618f4586540d8082412aa05c3f50409502629f856ca51b0134232928ca80f0cac18c8122a80b00248415403a27a09a419852b3809a11947cb5121a2424b428ecd1d92566119a852c52b0a4e304a83ac497214a162c3b39074a803198496845df8a8605ec2ef4f9d8eaa3e729ffc4f927fb172c3c68ceca7f7121c2c553f9842a0a8a9fbc7550add4fd677b83d29fe3176c7f853f38a9e45229f8c77d092e1a3a9f7c6cb09d145a62528541032e45a28e2c77d23894fb61ac8122865f0cbc18e8122a4071194901521f82ee487a9cdc74d27a13656174939a919b364c6ca88cca7d70bac17682a2a7d3194c8724a41955a017452053cb82da4f2a9f3c6510cdd3f760bc8fdca62f4f5498b46758ea619d29f2c86920cd370622f84511b813a6e22e84511d354f8e22e845f08a236fa9f0c01d002e01ca9efced30ad94f76368877ea68b4d14216502ba0564182692cd271a4a0cc29aec09d26b94f6e2f484930b114f6632993d78ea219ba9eac60b0c0a38929e9c5e9092605ec2c453d18ca619ba9e7c021002e03929e6c4710ac94f2e0508fdca793182c9a28ed0a59b08243e98586a03b15248f5817b0072152480e80a125994f1e3648612a78b06a40b783691f594f0e10480f304094f063299016a77f13e495353bda5aa) (ReplayFast.packedGroup 6 0x9729c7c84f2381137e228922d210e420a015c02b09be4e3aa50d13f089951f63a893c8a1d3045ca3e46ad892243a2353c4870b821a9c35683f70bc21e6287cc60904f243e2a4fc14f222523862ed854303624b2490988e1226242e21a4c2370691097612e8026a93b1d043cb51c582fe4712a4dc4f90b9614d2a4cc25f059d525e3c983f50b79445623d9114a92b23c4045804f0a15524e330829ea92345948268ed0a91f126c46950b38a82063c22b849b26564a5c4518009216552362108466988b31141bc8c92a91716ac86754838daa1b3c2aa53dfa7be232a740ce8129063a2a8d7c4dd235e15baa44c6bf0d9e186aa43c6d50d8213a2a42c0f30b5a0712a40c4212901520e30286091d055206253848888873d7c01384430202142aa3fc6452727088c7125285891a4e4a3bbc7670cfa1ddc9425199a332507aa33d04d085d518604e8157016d511e2289164a1ab027486a930aa87b46c4a05c4b7036206f496485e328163f3499e51579ee2455c9b052dd8cc24b72a19c02102994d0e2479342a8171b442a58cd10b794cf62dc85bb0a9a33423adc7350eb645ee8bd8f509eaf190c111933c86930d2492b4f4385d20d241984c09866a3d5c8974b4386e63eaa372c6e51e86439a59ecb3d18122cfc2cd8c16967b502c59e85931685502e2ca8599181d4f668be8e348c9b193443d539984ea09f47125385891a4e12339c7ab0ce5424624b9090a7070e14a1e4f5d867e3d729bfc49127b123ce22988f2a6c312349bf530b891a4e0a8b9c4652615452e158914a90cb21948b9502d891a40b234cc4a50d31436e1a993ee8de3028486d42f98de20be28e0c3e128cd17d624991c0841b17d41064fe1891a3f82425c0ff109542f607d90bca42b05fc90a529b82f24a6a46ac4a111a9472e99c91caa1ef00e487b50e1890e438299ac74109114cce22c9360a5d306348e4c5d309ba123429f8fc322a6472444a52df89f232c622b8cb0a3ff17148ff526f846e03728bcc4b905960b3482c516d88b250ca890c4911093194c42490a6a06f1b5430a5025880638e2804c86710e64ac27e9c35d23993e9e2498f97895a3e4c33282c9003a007c244808f206e3e0a7c8c21122413e3e25687889eb712b40d28f8f23f1212e2d590568ab31814329848f118e21a4425855927a13b763a887591c713a761568fd29d2f045c0bc8200801f130c0074d779e4603726bad2011dba31e2655c6051bdd31e63108653093a1a5a626c53f0b8a2fde0cb904296a3062c0a782028a473bf438086d509d113ce1dd812f874a0a82007cb51001e01945fb80370926045c2758115020a1304097849508f211d429183e907ea0fdc1f782050b7a053c2858c790042026c7b2844709e63bac7709013246a1ad412782a5055a35d474d8cad194a31d46268cab0b320dfc74b4d759aea508c6f98de91bde23cc6f84d75806202dc401886d2846418263cc4772011148e007847716a2511c12f806517ee00dc08a81171d761b2c29186b5059e454410890248a47003c08b8b5108ee511c12f8ebb0982124c27587130e32111c3658115023a01945fb80371aea148c63c847b08ee08448e390248a470ddc1ff93650a4535d62708d7698f313846ba4b51825e2fdc01b8493001e045c275811d022a130424a847b08f24cd475f8b5100ea011c0258e9d0d6a48a463c87f31eb61af436490c9266531e61f483f511ae142c63c84469eb700dc99a87f30d7a1b243098f6c9d3b0b3c1f483f507de0814150814d055a061a668c6a918fb0fdc3cc4c79976e0b7c2914bf7801e04bc249811709d6130424a8f65025229e4a118ca68cf3114422e86791d39145e19b883c888f111c28b8ca30a5a334228bc5170a3232a25a8c015003601d2279cb4916a6145c5a8444b95e20b7c5574447999a329428e8cd4801f111c260807927c204bc249847908ea112c35a86a9001e3e5c01a801b008e01242798fa71eb616dc1c688f901be072c0bc8f90871b2af41c6932e89e711e423a936718f20d242db8f4901c5003e260807908961ad4775812f1e3a111c138849509260adc63e8f5b06360a0c1a784f30a1608240c590930352053c5fb800f0016122ca408c192906508c9cc4bf7854a2fda007c00f1ecb138426e8dea9eb71c6403c9367006e01cc02487f31d971b647e64c7d898201e422586b51dd629d263cc447098211ec9b3831b069e13cc10481cb027205bca3f82a0889704bc22384c100f2097c1679093202a011c0d5850b00e600dc9b3835714e9111e1f483f5040d0dc61f782a0825f47c438b846508ea0134223812f006e3e9c03980751eca045422583f507ee130c23c847518f1089e36a8ea8825f04bc8f8826b08ca089c03c84c306e21a941fa82ce844f089c09791f104d61c5c2328475009a111c95984950926047463e8ecb0bda178c93792e91d520fbc36186d1061e1dfc1e682b49d9709ac35282cf07d2502a63ec26b08f211d40f681fb0d4a0b3c1fb8c798b7a3aa436a91408ce71e8c3d48c928a47148c63c8c7c844f1194026847b044e19cc193831707d20fd41f78ecb03f60dc48bc80749d97119423a804d088e4acc24a849308f201cc10380150bda178c0a68507030e1b0c368830f28c119ce09791f104d61a94167437189e64d9a113c371044d11be1a7936486e311e41b883f507de)) (q (ReplayFast.packedGroup 6 0x131c2a38ffd0d0a1e049d382131216197255fc1ff0fb2106a457c7851e4e19f4344873d23b248247284231957e090468394af273e339c457935917862b3456a8231022e0ad435b841a95a32b445874ad5957e339c751926b26b2161c0a2939f07d652bc68382410696048c2058ae929722b54568cb1d0a4a2cb2566d39f0696049c2058ce71d4649ac2c3814507d652bc683824115d22b44a5c8ad5165908c69358329046252cc0268acc95a3339c751926b0b0e05149cf83eb295e341c120834b024e102ca5c852515aa2c72566c307046249ac19482e9159a0a8c7d5848709b12b361f5919b260e134c25485bc953f163c9838a9e957f0d2c37c93ee8327064c1b14abb80b6049a457c241295e05146738ea31a0e22bc56882d324d609040a28ce71d46341ca5788af1e1e2aec576852526b22b1a457d26b20fe46fc5668ac3159e2afc56587350f4638e49c788f5115e2b6a8dfd493237e4f6255dd23306961be4186893715760b5c553822d04c20194145507fa37e48ca576caed165a0e245654adb8fc22b1a568cad115b60e2455d4f6f8dc61ba45964ea383f2494256acf231d462c7c56a8b1b0f4638e41c482d7158e41fc5584ea38a4a156c5518b2f1ede1e942cc8e6925923a8aa5ccb0715a62c3c58887a51c723c3c16b8aaf20ff08dc1434b018f5e1e945974aad955a2c027b7caa301062b62322cf6f0c8a41fa7b7cb230c8e2aca673d39f07d609041a58f6f090e339c0a454b7855638ca7b7c34b19ce3dba317c62f16292e762a4858295fb2e7457e536996362c5c3218ab09edf52bc120939f07d649c47b79204828b05149acc1ff26b105160a7939f07d652bc120926b069605149b492711fbe161c88a8f6f24ad52d6a5a855d0abe336aa5accd30ac633daa59c3070186034c1748261274e120c2428fc11a194da60a28ccc8c03053c9b48fad108105169cf83eb295e0904300814f27f605140a48021090e0a8a300d39f0816053c1f58329295e090493881170c0249dea598da7012a49dc6ea54b3822e52cc6d1809524ee3742a59c15b1b3a025493b8dcaa963335c680851319d552b65d48563177d11d623a84790b793fb67f68e308c03053c935834b05d2161c37f92570c02084c7fe91a88c03053c9359005011e49ac8028bcf222a161c3008547235118061a592570dfe045c93582e90f02125c7d982610a8a3ff402c91dd0c021104263539fa95e341c120926b069610546ca81ff03e607e435e830b061a49c410882a3295a44549cf54af848249ac1a583e9082a07fc0f981f907d2365435e830d24e24d9468394ad273e1f5c2c354ada6f21c6454f8d50a95707cc1f581c497870d2c0618bc2838307cc0e04b318f522cc2a51cb1b163a1e8c58f4ae995ce2bb42928ae8a823380c719815b1c914fee0a7936910814e8e107824aa73f0cb41948d4b1a6a056c6a14bcf88ee120c2c2484190822f3a929c0c3024545b675f829aa03711ec9fd4f0f95862b9c1c48b0e83830fac0e046858b0e3cb436785470d0a161258cc5bb153e38c257fcb0b0a4a2c6431e8ab0955b2ab431d864715692ab6556863d15fd343626c874b0db5342e34186129a0f1c541f68d9499db1ea43d78d0c964f07cc936490b80ce110402c890b0c6115861f4871704d636520e0c56103812c065808ab70c7e2c9a673c1f924a533361a58122979306249d18180908321046f0815b1bd521060ab884097271e8c5e04aab97262aac55c8389154d2e4e2dd8fed167a0e741c38b92973b2ab43218b00962b2c545ce4bc3861a1b0c0544b15962a18dc322864117912c5658a863b0c7e2f1258acbc30c8e341a589cb270c722ada552cd0b1a121e9467a4561a8220512133c2670ac128462428025054509061f38241240a0d2c18586bd1b2a1afc10a9135019e105420b81f31e02120c243826104d20a7435b82b48ac309b41304481842a0144240424186960f9c1208414872f34ec6a581611a8509061f381ff03e607e412080d3018615845528b13072e2a7c5088d511b2928460f981171b52463404a8dd68ac30f9c9bc8f0f1fea36521cbd26b03fe07cc12094ab022e07e41a583e704222a9458983971b2a3c6c89a8f01090611e46a58d511a3609842b088f1012a34ca2b0c5c51a361c5c02c8d471f2e13e424d8d6519da339c5088ccd0d2615848b64397a4d607fc0f982412956045c06180d303f20d2c10882e9065a3fd458a9135072e4e7c7f2901a872f0a441cb901ba03648666ea80951b4d406e90c815b203638c290ccd9d012a372a80dc15b1ba2368c716845918992c56196830705d23c0424187490aa22c5413086db048609b48514f0fa21e3c3c80d91349e1f443c90c4b158906121c13082691e1d2c4e3e58842954b09040fc81f307ce1c64a518d94953f2a7c5528b130b362c7a552c5990b2a2c5254fcaa1153e164c552518d80a24632a55cf8704b21cfc89a439780a20222120c34b061a1af417483e703fe07cc0fc83971f960a4412082371b2a1b0410881250fe609bc90194a98d6a18aaa32c0951b5d0e5e1f3834b061a1afc35e91350e060844174839700465194092439783e607e41a5830d07ce1af46ca86bf226a051c1cb8124a94f02546d654a5958e2b342ad8ac2a947034c0618ff50a1a1b442698f0122694a1e85b92c084c3034c943425d84c2) (ReplayFast.packedGroup 6 0xedc1dc806507da1f342ed84931fd6162a032c0590c0207fc1a58065060a048a032c05907720edc30081ff0b2a197480d83b507420d2c174864100ca0c3c069821707d20a7a10bc42505d236543f98217004d019636784250daa00dc03291ca8cbb18040ff90a08c833ff4686460180b20edc1dc858723aa01641db83b90b0e2a2c1da80370c02189e14093a28c0301641db83b90b0e035c1748601080e32ec75d460180b20edc1dc85950b0d019601b8065212d0e1e1c38e028b2b0d2c06b812288830c04091443f832e4e121c3ce4902aa3852120c05104810d86096875a84cf300c16d8bac84830c94196824084bb01641da83b9092a4ad2120d13d011908b6a5694b10ac60b6c5ff4193812e3752035cb251612156c58b40598696090402c8325082a07fc0f981f900d6064c116920505020492116d26b0b0e097c06980c324e2045c91a927704ba067e4a189470a4a25320c9c05906960c940a2c7d7082d01ae1a58059064a105c3eb806b06960164192841503f207cc0ff824124d6161c0a286f924661f1c1869271022e49dc107832d04d252ca0a2c34b00b20c9420a81ff048205140c9819f18ce1494639419f80d60d2c02c8325082a07cc0ff8241033e31944ed8b9105ae30a4134826504c20c3428786c318be1804754419f80d60d2c02c8325082a07fc120819f0a4a2e320cfc34b00b20c9420b87a1082a07cc0ff82530482067c29289d505b60b5c5ef8c2721da1f2c2b0826904ca31846348c6304c2190c93483e5061a239436188b711fe180431392490866166c2868c5c833f14945a34193828a0d2c02c8325082a07fc03584170f4207cc0cf85630dd20e2c39a819311f623d447e88e9109e2054116830d0e0608c41338525166e49a45ad426780d60d2c02c8325082a07cc0ff84170f964fec5b2812b226d08c61ef8360845b0734055816a833f0b940a2806b0696016419284170f4210540f981ff039a094c1168d01177e28945af870b0dc60d0c1ef812d0462034c061826719fa18f493388e511da22dc40b87ef105603bc67583870616086c7fa827f260e02542c7819e870f1b0c3818fcd19ee10cc313423186860d2c902830d04361c0c67b864324d223b4415827f00b60492116c14506960164192841503e608b42928b62845b01ac0a2812d045a14945e5422d84820d2c02c8325082a07cc0fc81ff24d6161c2ae822d24e2045c6da827d1cf508b6120834b00b20c9420a81f303f207fc9358587082e0c3436193fb0aba3eb472385990b2a3aa43e58cf2828b01ac1a58059064a105c3d0841503e607fc120926b028a335c66f8c5916b22ebc096822d070e30148768cdb24d2239447f923d0f96338a116c7a10f96338c91e8907226d05161a58059064a10540fc81ff24d6161c03584170f4207cc1208145175233545a98c510dbe0f7c096838b0e6a3d44429885705b623a447e8bff24d2064c87694b4828b01ac1a58059064a105c3d0841503f207cc120926b0abe05145ab8c5707be04b41c587351ea239d442b927111fa0c3436e8192828b01ac2af834b00b20c9420b87a1082a07cc0ff832d048249ac36f8145045a190c31e8231071609f46dd8117061a1b0c38186011d5508c6935834b13a2314c62a870304ce0c32116c6df0abe1e840f9926711ca239c47f88a103262d143e58c5b042716641f2924883270e2c7fc4145966a2e2c1ef812d07161cd48bd8ff880d70d2c02c8325082e1e8420a81f903e607fc120926b00d60514109819315ce2a745838b0d155e1b7c93388e511fe48f43e58b1083270d2c02c8325082a07e40ff8213028a01ac20b81f304a609043e587a124d62ba43a68f6f039a0b9439a822d15422c6c58f8ab107be1c2c1a1926711ca213c47f87ef03261e42116c55b0a4a2a8c5978599247a24143e085d8842705141a58059064a10540fc81ff082e49ac3eb8ad0828b0d2c02c83250fba105a035d23500d60d2c02c8325082a07e40ff926b071215849b4843f08821494557406b869601641928417082a07e40f981ff065a09049358703258208d48768245061a030c91a8ff50f961f5c54f94b304da2ab425d806b163238c47e6854b0b7901ae57f8aec80b348d40a28ce717863a8c118805906960a1c77c806b00ca01bc11e822d03b2084c320894d004d084e4a4802683b325040134059842608c46738ea3028a4e7c1f58329295e49ac17493590b0e0164322936915fa0e244858089087e11045548ab915362abc3d7855b010607647348f671cc9110632182d715ad10fe56c82d7156d0e261c48b1316450e261c48ab30c6a2ad21c4c63d0c862c8202ccce71d46084c93593590b0e08c45e18145273e0fac19494af1a0e09041a590ed0cba110445780670976023c02c843f16322bb4555863d15d62ca41c48ac8915f0d2c381830d258208d493594b28d0b11f490744419e42108422092868cbb1c0c1188ce71d4605145568f250d66416a109cabf1e6608c46738ea3178605149cf83eb065252bc93587d70836084c79686830e7a46a43c242138696045c145864515fa5234069834b24ae1bfc93582e90426130425d913b1e4d08c611887d704622afc79980d30696495c37f8ce71d462f0c0a2939f07d60ca4a578d0724d60ba420d811704261e1479384950e7a1ceca408a9f115d084e2498585200a)))) (q (q (q (ReplayFast.packedGroup 6 0xbac8e6915b2886034c34584171ad23c0c7f387a70f621ecc68142418d6e502a116cd5901fa1b346b08d530ca608b46a291f1202e345a116c8f31aa508ae68b80991a7105260a489eb13da1e8c4f741c186420c544f382df050e2602034c0fd1ac2097407e80690382354c11691f104560904190831f059e351436283150c422e045e88d590d6e1a1c7a08c350c8630da12ec0fd0382354c11691f1045609046b093ad118a221c63c8d4484830af46b0422b838208b48f88d5306420c7c07e82cf1ae635bca2688f31ae1070607e86cc80d30c54190828705d6473407e831506420a2c143831f059e0704034822a838303f418a832105161b348f88d530d7235840e08d7111e635ba0e0c321063e0b3c04b81c10bda3ad49f541c1838223cc6bd422d9a2e0254697422b85da0bac177944104560a8a0e0c321063e0c541918d71012e35fa0a8c55f0eb905261ff84031af103f63598d590d6605446a986c50d6a1b5c0a48d3d055a184c6b480fd1a81054618a86c50d6a3d0435986910dae0c8417682eb04360a1c30a93d502920ad47c183770d4a1aa46a98151171e31ac31e8c6c82a32c542628277178a2ee45e387a924e50526a24944081fb181407e41278c7628a207ec6d30d8a0c7c18a82eb05d20ddc3a984170f02325c623837918dd034e9cc8321063e0c541918d2504ee347a061c5b507f203fc3cd86d10a1901961f180eb0fdd0166032834b024e0164032834b024a0c04144805907720edc1da814900ca4754061840703e6034c1b083d481a7352c07e40c380ca052402c83b7077247542c340658292019402c83b707720d2c17480c3080e045c40380d30b0e054465d87f282a3161c38184ef0846134485b40d38186045c27580d305d20d2c02c83a1076e030c0f98407022e01944038235048a48d40a48151247e2eda0a8c7191f821fcc0138f5f1f5a1352069c0650186045c91f8059076a10440a49235076e0ee416d83d51c9e392438f8f6504cd030e02c834b088201640a8840900ca1c0c1a582e901a6030c69b87f281a7109430c40c38696019440380c301a61c0c845802682a30d2c02c844100ca1c0c02c83b507420d2c08f9475053d0526032834b03fe1f840a4823d083a0c94143414983fe0d2c09384c500b20ed41a581ff0fc2047c1d0916c823f0fa420e408982aa34ea035c22d1bfe37ac0a88e1080cb01ac8ea8059076a01ac545808901ae1c140328149023e36520a4c05900d6035c1a584070245047e36584ec81fb19046ca4089806e189a035c25d00b2047c1808a7900b20ee41db80fd00d607fc08f80d30112030c1d0834b05d2049c0a481c124e209046fb84dd16122d540968c528483137458481d116a903f6044811f01a60164061806504ba0edc1d0834b05d214b46a583891c2209046ff9235024e03f40e08dd5031a2d2c5aa852916c109069389435038206dc23f848304810e261da83b706020e841dc81ff03e610449388f230f820e22296c11f00b20c04032825d1c96182c710411f8696047c091422d845a3cac6f1422d82be05546f0411f8a5a01641da83b707720d2c0ff81f3023e0f54035866d05520b6c169822d0c0a37bc20383b70772138c5878c3102b2097c6ca8d35271234fa08fc05903fe0224032825d0742047c3e08eb51d39047e02c841103fe022403283b51e463d9408f8bf48a5b019412e8059076a0edc1dc8ccd03fe14b41ea8e4a8a5b101c1db83b91aba392c6f88d9509c60b6c169822d04be180456941498fc2107419480fc823f2ffc2968c02811301641da83a10696022438986f91e8210442048123023e365406181488c83369c04a918d1ba918063008c330aba30c2300c5630abe30ba2b0ce110132369a08fc34b01a601b408f406ba96a01aa0a4c6e3042a09a414d408980ca097402c83b5076e0e841dc834b011207fc0f98149024a0c0493883890f820b6c144822c87130f542b08389167e2cec2928b408ac32f7c5ee852517c50f56a5283d50c8230521eac5630abe2ffa1c4cdff025a2b0c5658525158d052602c806f00da3db402c83b50112045c033806d00de101c0f981ff0712019412e83b707420ee41a5830f0d7a1b0c35f83d50ac205243e0836185b608b611686cf0abe156c557422d975e2efc2ae8ab88293045c033806d00de197430094a5015205247d68ea91fd62cf472b822d06c2190232ece4b1c422dc472443d58dda19743cd8fad015218045be8e4f0f8e1ebc1ea47c796e60b5c5e946ed8f820b4c16d8b7d1552157c5c2465d8cba2df4727836107ab2dd416b8bd486c31ebc3d28c2281130e240328059076a0edc1d083b906ee0d2c093841d00de019c1ea83eb07da0fa404487c705a60b6c5c38b7b16662aa45c28b7f16f22e0c37687a30cda0d823e3c7c7098a1976a52865d16f91f1e0c98e108713019412e805906961044091812701a6030c03780670fc20e223e0ce4b055238821c4c3b5076e0c0420483a107720e243718d948eb750d41b6906e8dc708548fd82a08d9f52b45584601a94a180432ec55f0c831574602460196fa265489e43899aaa1c5c1c48d4b296a35743038d3e8b2b120c01340658c0207fc1a5925300c9085e2a48545015101963008059076e0ee403285db09263aa4269931880cb18041a58065065207fc2f3841c80cb18040ff859500b2) (ReplayFast.packedGroup 6 0x3de02a80ab0f421bcc66586f9187e0e4419a83fb0e761bdc65683db0fb632e40ed840510c220ec176850f01ee2e9202ac7a10de6332c37c8c3f07220cd436e82f71072217c10086dd0de6332c37c8c3f07220cd417b87ed11fa1e8439d83590dee32b436286c30e2603cc2ad9383189e0fc43ed8cb90a1e32d4754919b0b6601542248eb3048a2c8c5d2455b8dee32b43798ccb0ab61f6c65c473b8df230fc37b8cad0de6332c3618a7b10ba1e8455c873b19012ae63ee885c8e770e447a3883910be14547ae8cb50e762d3a42eca7b1dde32043978357174a0c6c37c8c3f0dee32b43798ccb1e8e20dc45b86f5197e1b0c28a8cb51f9a10cc8e98cc50d820b548a08c2c8e771cec2938cb88e7703fca0e433380ba4512100d265169d03de65a835501ee080409142ed99020cf46658409044632fc37a8616824b0d54078944502490a1609c83f105d9080664082df05b20b745d28c2d17f60ccc14287a115ce32e439d835719921ec4665868b040217a43c2420199020b745fd82df174a0b646168333050a2b9c65c873b06aa29ec1ab8cc90f62332c1e382010a4232d4425852b19590d261e183488e77320416f8ba505b230b416e8bfb06660a145738cb90f42097c4ff828b1dd633243d88ccb0d161ae439d85e90bc612f43528cad0f0a47bc1e38ab90a2632d2199c333166d0a16597885d109e218441d8c8105b230b416f8ba505ba2fec1428a7b16520c6c1ab8cc90a6214ac65c8cad0a4232d42f190569653097c1438237187e2cd4599428585b230b416f8ba504be0b745fd83550522313c59d8b35187e08dc1428b28966b0de459a4b3b86aa01a412f8377167611045a78b3d187e2cd659a8cc92026332c143821b08112cf61bb83c107862c0c3718cca96770d5435e871319922cd461f8237061e0a1608b8284966b496c10d8286965f320416c8c2d05be2e9416e8bfb039a2cd41aa8b2f166f0cd461f823726cd2cd664082d9185a0b7c5d282dd17f6073453d833f165f2cbc599c291189d2cbe1eb840506ee0de41bf8c3f0692332a594c23723d12c961a7841696470b546164b21868e0ed420a4b1d8dea436a58dc5430b11059e92681671026215258cd33519790676096819c96273ffc0484b0f8672497a586c0b3015e246a584c96112d214844894aff99ea2a342908ce4907b1bbc111883c95fb1c3c12d806495db03ac8eb438387060e145944ae9868e0ed420b4a8b82220162122c71704d60cc211aca8b116608d412284d101e242dc03391d495cf1ecc3da82df199633248098ba495b7057c0b08de695b343cc7e24ad79c0638cc9828dee95ab17549fb4ad181e652aa566c03f0216018a47dc90511f52b2623f91b4957f097c2204ab9a60e522c1004ab78c0a11749a24ab3856650b2557c5472276162a555c7e3223e08122f5c5eb24852aa62289066954714ec9cd93da954309dc9484a9f8c123dd2318c71f293509b63188f1d04da3ada54ec2ad1f152a6e7fe92fc888b1c6438b8444947b1df43ba86b89283340c68287b11929242e18d831703911cf605982f68d1b1a0434684888e77461c39e873b098612f42444905920a2fc43d18bee920b1eac3d38c2091f730945f987b1184517de35984a708ca17da462c3e707d23e0a457c347069e093242bc3e707d20a8a40dc2b328d91b9619d86e4902b1bf427447618ec21dac7d2456d90da3b4c43785bf02c61d642b684710cdd203e29e87512135202610a82c124f90c3637f830c900f44ec7c447cd864a0c5c14545af8b5e46da3e3c25b0d2a08e20cec3df1ea206743aec81b10a905be0b7914a8057027401546ed8ca6203a371c73504611b667be88091fc11b5e98e809f265d0dae334836b1d391b4e051803902fe0c0427280e48d9f011c65b466d8952152c244465d88ba419a251c4a3057a1e3434d4643a8d60712320c0570c521122313c53d092240bc3a885c72222232a30ac71f0c0342144374595a8de41e2296caa700ba28f2276c039263d11661fa903488830fd499444098dd60e4417a43d58dee4a4a1c4c54d0b6d0d8601a807286431be491b431f8df20d341874101820232ba176c3b321f5099e238846d0b8a13742b2422b8b9608aa12ec57b09d1090632984a5111108b6826944684571164a1b41c18f1a4a520a4c1f7011501a603482a506420c5417682eb038208ac69e94410542052424292f7051508aea288068838301a4152915b1ab20aa403441498dae1b141748613049103f609d81c481a718e49c94069829203f4366806923e2517426280d282930c5411686b704821b147a080fd0d9a0c841758149239a456c14386871aa62c5411580350d8a1b6419184c500da3f342778ede82930c5418f822d0d6e090420e86c51e821b4c07e879900d21b5c12e804728be18647b1915b2886070434581491b2618246c1425d8456090611683150d8a1adc7a0806906420bac120825d0516473436b86c5064218643178d5284bb12b424a84c706420c5480a945f03ea48aa120c069045a0c5436286b71e82125436b8321063e0bb436c82e905de13141208467202a011c8a8945f050e18648ad944325ce1a2c20b84ef04ba3d8c2ca80710382160c0f688411276253449a894f1eae24fa12ec6c50db213bc191806d17ad034e18a8321045a0a2c36286b71e820c7c36980fd0f32)) (q (ReplayFast.packedGroup 6 0x10847228e5d0ece4a0c3db86b31cc618ac3108a21145e14c440ec5191256466c50b47b79cba109421184211cc23bf43028a1f145214c428c8929233628523b3ce5d1ada01a42418477084a11f42c187771cc21814503875b8df6184a24cc4db09ba1a9c24c8e4e8d4f138426e8e4f02f637d2346c621141117de27084dd1ce1136600c84230046045c8fb44cf8906108c27584ef0dfa4f6a24cc48308ee46421c3c68b0d710d9e49f89cd071627b2177cf1724c22c3a024c04d00923f3211ec31b1e99083ea1f837907222bba0c6c6c32809041e9098389035a3d22049c66106d20ac4a1982a0807b180c6a98d55041e37bc01e836b23ba024c72881071c923f8429e886710da221476993031c2a13ac91685c5029e056470182ef0aa2051c26c818b034a13d48aa8dd8820f041c3598e5a820f00f4307918b1aaa18446a98ffd092e024c728820f1bde041c701809d031a16240a7817d1c2a437c40090a8831b12842e185e71cba1e3494a85e91c29024e0498e03020f477c01e4093a39a0d7401e820f1bde180c04986d91c2a3b3472440939aaa354c308820f007a0dac8ee854b1f4a37bc049818b031a376425b868d092a40543368dab047a38fc22a81071c92176c85c84cd222d08f625b84fd0d4e2402049cd551aa6180c307820f007a0dac8ee8def205a39248c590b9099a0d9c863403d841e37bc301803d1c9208f4701809306e6473211ecfd30db1024e6aa8d5323ba18447d28603041e37bc01e8e491c6619840498e51092a19b2049cfe110da3b4c0b1848d1f3a133a01ec093041e35546a9860f0c22125c7fe823d02e20e1c177936f22ce198401e8dd91ca21fe443b94810803511c71f4387892e1b443b39030807b05c46aa860f0c22354c7fe91cd1e260dcc15b8fa505de3b3c0a3936f0932062c6ec917f010a38fc01e88eb1b5508f66aa860f0c22354c7fe823d0ece1b441078497012617a4a2b423d8c1e1844108900b2801024e3418e33041e37bc70a815d0c06024c724848d09c63f844368ed315aa133a049c4951c66083c6f78e1502ba00c4301823d0b86179c2ed8e5d1ca213840848401012637641c3842f10da207c44681eb0a6e062c27c88f11c7d0e1e22785952845024e1078def0212138401886030322024c0f58dab103a00dc434842f0bee508a11ec60f0c22083c11e84a91aaa354c7fe84950b0613bc21190ac847b355430786111aa63ff424a85831c2a394426d820f1bde184478381090b9a08f41b3d42308be4a346d5423d892a083c6f780310c0610bc436888d0a6e13e471f867b2901083e6aa8d530c1e184424a820f1ffa08f471f942306ce0e1c701875b0b1205fc0bd8e331c2a1edc72885cd291d1ede3ad8d550c22354c107860f1ffa12541b3858309ca42342c4817b02fe12a435b8e151c660ff472e841b0bae2794244475b9aa6355424a820f06ce0e1c701823d284638fc30786111ffa1a043b8877d0ece39747198fa523ba13947d98e150bae523c3368e50870f183c3088ffd28f205d427292450b110d9e11e94231c7e355430786111aa6083c7fe85e70bb617a472e8e511c2a13e41b38e031f0e05d4a45907509ca47741b68e330802131420d8c7686cf08f471f820f0bb6394424d85e91c2a170ca11860f265615040c788d311464a5c719880b001205fc18082b323164c541e8423d9aaa183c3088d53041e3ff493d420f8072083ca11845f0bee36aa107ce4909ba12346aa8d530c1e1844301842910da3b4c1078e150ba608f409583871bb21edc56b81611c664d3c3ad836715c6024c6d54ad7814239242e984dd091a00e46aa8d530ace14ec37880931b562b8c99387f31286039496b92868f6f174c24687b6870f39242e984dd091a10a44368ed3070e1ede0a78173235e38cc3aa84cf8d6e39721c3c0a1025639242e984dd091a02ac7c08e51245a14f40b085651c662b5c9a7874d06020acc1e884e907a60d9c2678ae31dee051a11ec3871c91083e72484dd0c061234214887100f621b476980390c222cfc6ec84ad0d6e39742e8820f047a1edc7ad8b3d293e380a59ec0e1271a03723dbc2711aaa354c0828117023236ac0178063007651ac046825f20b1083e6aa8d5325ce36ac0178b3d0566479c3db801d041e51ac48647b780720c0415981790f6d2cfe724848d09ba180c214886710e612546aa8d530c2202546d58117256638fc8b291631ca213d42f1867b0d6e3b6c76f8ee909d23e9433643879c060e1c8894b3d9c9212347198755167639448878e0328225022177c2ef014e477259dc48d0a7a171c8de485d891a46f2176c85d05da05840ae8dea966f15348ee4b359c9e38240aa8e1a9667052c01082a2965f0b1c33282a3053a0d9415a4b29a79a408a591c83b11d21c8c30382f495cf127477a4abf86aa2afa3dec7390de61ef43c041518dbe1ccc0a84adb87d607bc20a4ab9869e3d4a53dc3b90fae0d1c9b248fd84220ab4910485d85da378c0b18e1090b31cfc3c3473b9e16149c2988c028b671c04a09455b93661ec44d8439f8f621eac5e642f7850600dc03c8ebf0696091a176ce0d15b638ba052c0490149091642c839e840346b443f41db899e13a207bc3eb07d2023a02ac73b1dc601543ee8c8080ab1cec771873b06b21be461f86f7195a015405580b3160603dc5a781ed24d9) (ReplayFast.packedGroup 6 0x25a411cc3f903ea521211bc70f020e2d8c5ac83fb0f62108c2748ee90e0a44b466889c71432156c171833524be0f6412d88370fde03bc4b483f924fd03a611b82390932041c3d884eb01d20fcc4e340e9820e2d645b183fb072a1ec4212842308420b8c19a925f106e1d7c5ab92b9143213bc38886bf19a2156c1ec82d515aa3d141aa8acd01d2096c3f7475f872a0cd492f883f102613ac2ab81df02d512660a781070f62120c23b858b1416158c6f54239846e053c61f84eb0842126411c8def08a637a224cc7b7291908e608387b313ea27c44ff8ee3168a248428a89f2846f08e479181070f620fec5ac83f30932282c0578b57046e1c0c514830f884e30d211bc34b16c6053c1fd842508463c64864830f079e08dc5fa44998846102638284f087e7053c24184770846126211cc395029e041c3d883fb090611dc21284230842313c2ab85890b1630fc5b189c705c60cd437580ad16ae4ae450c84ef0e221afc3808cd11452156c1ec82d515aa3d141aa8acd04b603a43f7884d106e23d445d84090c1618243af82390e6a1a441f989da81d303a4077812303ea25a2627c107189e13ac7718b0c98a327040598a02989f1ec44e380b309d6282a586cb0d137a02b44914c4796f227bc4f687a513c930fe24184770846162c37b84ee986f0b642ad4c35898a28225f1cbe31fe530ce21284231d620c1478c4c318906008c0a58b81028d2d8e5b187b10f5628e224cc4990b1530be38a8739185b01a47d24c298dfa108c2744c278906008c8a34c21941e02cc4e54c058dfe1cfc1d6878097eb0b7c56a4bad884a2eb25f1cbe3144e1eac5114be38f6a1eb451b4bdf87ee1aa4a4c4b45884610845a24bdd878e00941d9c3b305412f56381861a97a7022c1674bd1803e11f4045808d0d52440a5e1c2df130d2ebe37b84e8975b1bd430941d783ae020c6e6494f820e120c23b80190846008c4a7858b0f6225341ea8f230dee2e3e06e84ee971b1bf421184ee9717178c42148d3804a006437d88d296b712140128b5a970f0ee476a4b8582e605d420c923b07ce4bc25c1c94f129a1ebc4a344f3890a00942794b818b5a210a5bfc485004a0a825a9c42508422d4a5becb7d16fe289c3d18a2496ff1ea43d78a3896fb28d451b87a51445052600f847d02912dee1d082a0932f0b6c4c746a5884a10843528eae8443265c10f822113852de65bc8a390f5a28925bcc7b30f4e289a5accb59146a1ed451243c387860eb41504b718a26284a5b2c97f0f5a44c44c4425d8dfa09725b1ca370f4e28d25b0c3f91e292d7e0838b590f621e9c8818a3696b70e9c1de82a096b31ec43d98a2296af24b43d8891e96ab12140129365082e0f9c1514b538d4618aa5a7c24f26cd2d1e18c8ef0968b16a42824b418e2a1ce47d24ad793d618d44f34409866a1022342c46f1e761a12093cad7024e27da56bc63715ad2cfe31e863f13f52cd64fd89fd0f4627fa2adc55b13452b5656a898695df1094012801922861bd430c4ad78c6a27ea566cacd14612b564bb87b113092b3651787b113d128264ef89fb0f6227f2495d19d064e048a284c483004607b4a0b41078a12041c70d80991b61142621085091c8920761a7811e8a13041c23b847d0842386c228892b14122b542e68e57159a377c3db850910392b5656a8107125611445048e091c3610847cc901507ea062c72e90c71bea2b5c2ed948b1cae071427c90b3022607744924ad79ada35a40838e1b090a120c23b847d242a38e420d83fd13c924ae4958ad5959a377a40ece5d020e386c21284230842398c3158621145e079c40e492b9ada35a40838e1b0846007c23e842121b2023472b8505125613e42e684c514252b3608380971c3528267278e1b1c122cd48e492e9031640546ef498b804a006400f802303b20f1c4fe492b8032007c23e8f8491a71bfc12643118e0a0c423f8c57d01a213aa353c4c513c90dee1bd83791315126638284ee820f1264083468d88ee11f426cd48d098d041e26c8421020e370423389f0843b11b434b410789b210847228db11b8208740838e4f229e219c439942f281602546ef4107899e13646d8802f084237047228d6d1ad2136c242848308ee109423e85e927b6139c90a8ff70f02398439c90e310ce21cc083942e843b13646d8802f0842391401f8dc109b6009400c8423029e1a340b8817b1c1237d4277807f013a042c05b87010e0a1ffc401801110da1fc42178acd04e208741268e2a8d1b053c26c8db1005e1084722803f1b82136c21184eb09d2393c068816d0dee12348a784df1c12219c72b853f10e6502c8a98ddf22c6146c2fbc5191259136621184210d1a17a42f185050bee13ac2748e451cae136406d86fd09f205e40fe89bf143638e41c889e28bef108c210868d0bc614142f486a709b2391472b85f726d91a9e21184210d1a178c2828019003e1a9c0fd8a0100e2248c77585211415207e501876714151ede00c801f24491d9e21184210a621464491919b14011a363b3849908ee11f4263844f003e10847228e5d1c9e12343db8a030b8a395c8868ddf0d1a1acc7308605140e10a476d8867141621cc28c91628d1b39742108e45084a398c315868c8f6f39742108e450ece109400c801f09d64a0c08b87b700e21acc7a28e630c422884517853112551d9e24c84250846))) (q (q (ReplayFast.packedGroup 6 0xd1416a89a104ea1a8c4ec82d3131a2ba44db82e3073602b457e8837161d0b5635482758bc64d520cec14f020e03a43d78485004a108c23e842116fe0a8c1f48ae9033a2df4354821f26aa080c8cd933c833b0e2c0a780e9039a019400c8423004607dc0ff80dd04ea0b5409686e3033a214c42a891b1076204c668833b24be05a435f8b0d0aae13c216ac1ff03ee1aa49aa85a9161106761c5873501d606742c786a926a909d61c589cb12da24c405683df05dd087e21081f30186249c2908a1281db04b40418dca81d301940488485004a27ac51b83ed01d20d1c5748b7b082d03a64e3809113d6019451b80e906ee0e1479d89db130a1d1466882d7136103a604889eb00ca28dc4e380e90dd6006400f80ed043e24b419c8b0f05ea02b44a684f31e762614038827504ee36f210fca23012227ac0328a3707da120c23b802306a207cc0fc841712d2051c4a685890abe07c44ed812d1bfd07c6242802503e103b604889eb00ca28dc1f68485004a20dc42780ed125a0d440f981f9082e25a44a686e313b607c63a283a319a20a72076c065146e10840f880eb01da25a40618a1883e320fc3f5809113d6019451b89c701d2288c1f681f106720734210810f015602c4056851b1416253450c84eb1e9205f418d841683e3016c02f948d13f503a60fb81fd03fe25a44a6892d07360ce4056925f106e213c3718b8b13b5019604881070f1603a45be81f10f4627ac16a89c700ca07340fb81ff03fa25a4496894d01d60ce4056839b24be20fc3f5810f00be13144fd4065820e1e8c03283e7138e009400c8023083610741d183a5069e0d444cd894d130a091c49680dd043e02b46f24065820e1e8c4e387330e1a121424180250046276c1f0841b16fe0eec4a6814b00ca26141a7811f0545019611e83850dd60b8c2108337067e26c412a8065083a0fac4b48231025a214c6fb883b0fca073c39e80ef125a282c95c8a1880cb0b8c18b8351125a02b492f883700ca0cf43f7433f866e0e1417183e90d4a047c517835104ae24b4056925f106e213c3f78231067b03b44b48a19062716ac0e242d581d2024408381f10f4627ac3c58b7d090a00941a382d5023e0a8c1a383e70742106216ac347020e1e8c0e681f703fe07f44b4892d129a03ac18982d513b50c4e399842308420e2c0ce858f0b36141450c42d587ce0ae61d08416846f108c45941f1820e03a43c58421046e283451a8b7d0032007c2628b3527c607c40394237820e03a43c58b7d098a2cd40748529146907561bb82b481d33bbc3c58091020e311c069c0d713c2077c26289e7084e277a048c10707f602443c587a7188e2d8c26280d703be27f45068427145502461fd80d3012203a451a8107141210840ea8529141a07c695c851d1435075651a8107141214cc49740e981a6041c2628b5881a7077c06940d78032108c01183d50dee518c0ea834d171d034e0488a3916a628c47918eeb139228ac0128019130e09340694091820e1ecc06b809101d208dc5bc8cd10d7e1ca40f8423781d2035c048823703be13143528239168a334435f87310e8a4a4c39482b905aa248c28f8a0085ab109c494851514290ae64bc89f113ee24844f989cf13f20cf412b86e901da1c4426482e507ae468211cc9ff145a109c50741f18472287c0efc1df03e108e6301897f004a00647918b53049a27040698a20846f108c37b81d5129e13a20f8d2b715dd077e3438bac83ab108c2be8bae839326b421389a682d72594213895e81d3035c04882d91dd60b7c4b840cf884a10844fc8f4512f1024608387b107f625345b1809113b61d146688c36812303a408383fb0f621214012835d0e6a0dfc0b58b5701220cf419a8ad5138e033c99b82a08123041c0ea8b5905ca0fec5b181c912d20f6c00f847d01220fdc92585a9143203bc1af88530fca094c5e9409196b207ec4b483fb003e11f404841d596b207ec4b48b6307f6007c23e86a90123156c04881d682d70dfc39a82e507f6041c3d88b5916c60724074896907b60cfc0ea80eb02d61f940e9c1d30d461aa4566825b0ab5074e1298107084a10843198acd04b6156c1fb924b0b1e0b3c04081a10eba0d7a0e4c107084a10843878711159a286435186330b520c943ce416b820e1ec4074896906fe0f6c4298f1681d3041c5b18b5907f61ec421083f903e22d7c5c085ad018644ac35489db14322b34677855b0c4a0b941bf825b01d224b419f80ed0fca214c926812b02cf2f440e140e9820e2d645b185ad07f203cc5e881c881af041c3d883fb0032008c0a7839501d202ac11b8b5916c630c406b80dd125a425406f8c3303be276c1eb816712d20fe42d6912b02d5059e211812d02ce155c27440d7829e041c11b8b5916c630c41fd80ab072a1ec4210823912d2074c18983db01ae4ae44e382d514320b8c19a925f13b61c4407788370e8a210c3f7881719a2163c0d082b90ab50c4e0e980ab072a053c00c802301ca282c619856313b60f5c0968166846f053c00c8023046e0f5479180e4846f053c00c80231aed05ae56682370e1e053c0838b5916c630c41fd80ab072a1ec421284230aae139c78c89db05ca0f5c16a80d7125a0cfc0ef8167025a25a45af884b0d5228642ad80ed04b60c4c409816a85ab02ac1ca814f0032008c4e380dd066a497c41b884f0dc6) (ReplayFast.packedGroup 6 0x12142418025003e11f427a85b707b65264148808b1d8e0fce0d583f325a10f6e24180ad050213d420887dd08463b7c1ed91350d7e3ba49e984ee87b7120c140847708460f6c79787050b1213a21edc0ad0d6e0a043e587dd0ab6121401283db26e9157e2108d8f1b2236344798d888ab712644988593124d133e51b859314450f6e23e8483015a0a043e584f50b6e104435b8e3107b605c472987591c8d0f6e0119177099d0a06140820707b61326264840889e70b644d844c9893217dc49344b180b6119a24cc5210a36288a204c925142614c450c4281839a02b435b87a100d2121424184250846108438983571dce1f145d684090e961b6c36e86f905020c9c7e68498850311dc23e84c7291a01a42428281050e4d9c9fc4281840e073405687a105024af424cc499143a24944f18a01137e02c41c88c0889331204501851b1245120628a850f124d11ee16c89aa88130d5c3898207041201a42428425004a006421184090db62e8437c9373169e0a72204c35724b90fce00f847d1e36072c12f808c87c70fbc8e643df87be07940f389e487bf247c0f4892686bf1cd41eb837f06bd0f6e21184211f79024604880ad13d90196056806514710f66037948c87ab38443ac8e0c873b121c88c436788a23bb2112c16304490cfe3e48bd0867b14943b3433b82fa17aa19cc491101d0c3e211866c85df0b0424042e589364eca0e8c54303a103ae08480ea84271e9410942e386a22c9a16ac4931fe10afe95991728573134c2d742758962190212dc3ed26e102b63a680ac84ab1234815423b82324e02118c4911fdd08a62469152844b12448ae422189224e1a10fc4911ed507ee24790d283e311ec87041d382aa47220e8c493263506862489320833b17ec8d34169a8a640720b3c4911fb5052696993b4825f123c97f40eb806242aa061c033045102b606180ad0836059c2428025025e041c0758149018602b40b38b7d1ea60d1c20d81f107a1059e061810701d605245be83ed015a120c23b80190046488c5748f5308362e0c2c48351074603740a5806a8293131407580c3015a01940838483084611f42108149069e2ae411e841d146e2cd41f592c70a1a05a20a4c0eb018602b40b3819d130a25e47a98351029106760d0819d05ae26920d0c1a106a23d4a0d0c1a1090a009420d819d13620b444cd83a30545068616b819d0a6624620cecf5306321aa45e892aa82cf03ac06180ad00ca041c51b8b35033a26d40b3811e833b019416b898882d3147450e416786a214cc49841498a662452077c221130225cc112896e81d73ddc06140e984aa095c4d740c38122030c08780c30122034a061c0910846108406180e90a0a278a074c107012227ac3d789e5098a147450440d7832e37da061c091020e27ac3d789e5018626e419d82e300ca27bc2d485ad13c6256c07489cd01ae247c048852113d503a6077809113d61c2c083806513de109421187451e32437466886910d46156c56683e304b6208c45c91390a26279c38089e081af024403289ef020e27ac3d789e50b52278c2d680d70fe205a206bc35d0122256c4f58149127d030e032809113de041c21284231e4627ac3d789e501ae24fc0748f190186278c0b385ad12b603ac0e7891f046e05a628989e082cf024403289ef015a3c8c4f581070f5e279406b8c3102d2059c4ad416988461094032809113de03a478c8f2313d6041c3d789e501ae24fc0c5814983a203aa061c423084a019404889ef01d23c6479189eb020e1ebc4f280d7127e10842d480c31d52256c07581cf123d03a60488f2313d6041c3d789e50e0a1c0c4f0830f13cd035e0838c35012203a406b89e081d3108c06d857d0811035e048852913d502b604880ad01d2035c087c9e51dc6247c941852713c1035e032809101d227bc0568b4513c6043c06b89e103f60522087c0e9012202b406b89e1090611dc00c8023127e162c2b18f231372039408741498a2a247a087c0b31bd503a67bb80ad820e03a43d781cd00ca024405689ef13ca043c3a2884321ba2e04668858f0b521a44351895b0ab6278c56683e301de096c04181a1103220bc15f410f820e03a43d78091015a279403289ef0842043c06181f513c6148448f410f812202b408380e90f5e27940e680eb03f6247c0838091021e14cc504410f820e1ebc35340eb8122256c4e68735127e0d9c118812d10a6215441d881302d2155c2b189e101d6247c11b89b909d60cec055925e81d70f7c1728065012227bc08380eb03a62f6a056c10701d21ebc2428025003e11f4056810f02922df44a383ed03de022c50886a9059e0a841dd8b4682931c2c03281f703fa07fc4998951127a244413a82d5068a1a4435189391296096c57688bb05a60b5c89c8937126a2524343823b0251043e03284830046043c0fb81fd028e25440f88eb0821f041c5be89470e8a43741d28cd10d461a144d582d712fd02b608380e90f5e01940a7819d07ce02b45be821f03e23f2a056c1f705de0a440ff814f0032008c15c80dd03ee052417781cd05aa24c44e580ad1b9225b44cf8931073a0d14075810e85730f9c1a382b8821f24c44e580ad161e20fc04a87eb021d0bbe0a780230906051c2428025053a0f9c1d18b251d62262416b89b4833b041c07487af00ca06744ea89dd03ee07fc1f68959123a)) (q (ReplayFast.packedGroup 6 0x67c0ea42138fb2106c2f48f3083ff01943ec835103fe24aa0eac271004a006412384db0046039400f807103aa24ec6d9891083ab09c40128019048e2c346f2419f84e2009400c8247084a03bc37d86830c35054603283bf03fa15fc0c440e99e661f6400c802320ca2e1c0ff80de81230244074834f0f422d5408acb5b00c903a60328425084603a44c487150e7204544bf80690db61bcc292898481d3024403280e912fe045626280910f42033c4c2852912f1033e0ef84c5019e2602074c7a90fa62612067c42712f102b61c6859912a5024603287d7020d01960568065019e006400f809100e2016c7e0815101d21f6c3ee819f246a185c36e81d5022a143c4be82df13c504564bf8a1f1382279412b8639044604520eac0cf0032007c048807101d248c403287dd12f60b7c4f041158722145a074c0e9019e006400f809100ea019435b80711f82109450c8115098a288c77e850f1415045607480cf003226140128a2903aa045412641d5819e03a44c281510c7202b437382570122019435b805b05b604544cd89c70446075428b41158122033c16d82d705be266c4d889eb07d20454590415181d2033c0328151130628bc3ee82df13d105462128421295103a612180cf0032007c048807101d225fc7e0851912f903a616f8243019e006400f809100e23f04032842508421ad431580e90c7a288428c8a1681d31084212806501221ad431583090686090c05686df0f42016c93388ed1056054413f825701d2288416d821282a301940678019003e024435b87cb04861c6c05687a100e2086c094833d143e0b6c111815113810cf67e084230a320cf450a88b3044626fa184c243019e006400f809100e23f044f282f58a32278a121c0cf0032007c04884c500e902b60678019003e024403a84c5015a27b40678bc2815b01943e587dd05ea28d2048c24300cb024403280ad019e261c16b89b30d521ae2121c2430612090c067847708fa136421084250d6a18ac4c187db098a261431d89788487090c185cdab012a3762121c0cf0486261c185801f08fa022c1da835f1ca10ed600f910d1b56026470a438d8b1e164c1ed897c86bf163c1ed897d0b2626243e2851913090c2e3d0897f0fb61f844c289770dbe0b6416e83410e4625c44b788e5109e0a441af897484271e8435289e913321f2c3ee8a33145e1b7c93388e511fe084c4b3830b24820a444ec430b8b1e164c1ed8a1685eb289428c83f31435090e12182df08421a3426293e313bd090e3f0868c82a30bd44ca899b133e49a447288e711fe2284109895504860ddc1db8151126d0bd61da82b481231adc33580cf015a0244032898707da0b6c16b899d13662ba434386a5139228ac518833704461bbc31c85f104ae183445a87ed105a0bd413f837700ba0e341a8892e8613523421084250d6a18ac23b847d098e1f6c59f89f90c8e28ba121c3eb0032008c1a3830b0612105456d87051516037a093c243024d0e3679c8064822b006400f8071022a016211bc1ff1d81067e37a8019003e185c0384127884a2f52067c127019e108c210948d00de13144978a2503ce067c50d85051f9a03fc1f981bd12d62f7c4d980831b9a081c1018f3b07760b4c4ce419f819e049c2628a25291a01bc28d892e824f033c21284211e8a27f40938a1b0a3e1474288892f146a48c450641278032108c00f8fc11cce01cc14040cf884a10847a28271084602b435b819f098a179c2f685e10a0a02b43f087db084a10841c68409019e28bc4fd89eb1432144421a8a0b0fe23bf44a6812703c23a12067c0ad0fc21f6c3d0842509d2033c4ef89f30a2627c411b8efd09d626ec093848089d302b43d0851d0a52278c50b8a010c7608dc27589bf090302ac1c886e48813006400f842100e64f8c490438d871a27ec28f8a18871b148429989f285030c6c195828a833f02b435a84230842067c1408409090214147e680ff07e61e4c0de87c5293213a41c6891f1226075c48c44e993ca26ac0eb89628933207c24c852b0a4e288a24cc927067a24b2240c4c91dce126449284811245126624c84810a36280a24cca130a4e2802204c7dd0f9613241f9c483084611f4210850507b33f3407f85bc871b108c210849903ce14c46e689b11432020c7e680ff12d10a0623b847d07b2131a0cfc47708fa131c210819f00de119a0cfc47d050202b41c686b50816007c0459499033e28421c6c281069e02b4208819f090a120c20587dd08ee1ad435b8025003e2b6c2c4838d221a5264151438d869e02b4208840b090a00941ed838d05410f6e211842101fe14321c6c485004a0ad4151825f29320a2c0d5838d1dbd067e05682810fba104420587cb07b6067c7ec84e90812108c2108504833f02b435a8281069e102c20883f30d6e1094034802508461b1c35f86131686067a274c48308fa06a42de419f815a0a043ee84110f960d3c23b847d0842120c00c802309d216dc2de81ad15b63d242c480df1082067a274c0ad0502102c20886b5069e0fcc1ed87cb0fba1adc21284211e8a108c2748505142e28745098a19135228544b086950c6a166475344e9890a009414e847d003e02341a7848308ee00640118adb24c616244a2937524de21021f9c485004a007c23e94990522022c763910d07e50f6e05682810822102c3e5834f0d6a) (ReplayFast.packedGroup 6 0x2240c2812b020e03a402c806509064bc43e787bf13d6276c51b83d70e6e0d8c42889030f22163c26783db143103a6059808900b20194242802503ee041c0a38069168204540c2818903fe03a409580ab132a2794513868b06820f7442c8787056a2754398821b05460d8c3528853144220ec47491db029627040938a1e822b12145ee40e9811202cc0fb8107028e01a40328b41022a07fc0fc80e9028a2632074c99f03120614095806509060d7439b92f101d2214489b837b078a036c48b852b132107e604481890156061409580b303ee051c034806516820454241868b10b21e1c15a92f10e62086c074883910a2476c0fc83d706c507e603289b706920b7c4ba40e98682240c29280e913ba0f743c8858f0b260f6c4e940e990be240c03283d7080a0de41f981f92482164c07489be83f3272c06d8a0e822b01945a0810700b2120c4f781f9030a04ac0ff898f0d1621643c392f1139a1cc41f0836310a2240c920858f07b604520ffcd3b1c1a1d840fec2ab1c2d07e60328425084634ec3b241f78e3607da0a3c065011201641ef80d10e360242059c0650de61bf4059814703ab1264048c81f1f8202420a3c059020e2f8c03281ff13d502ce03286ff0de61bf4044801900461dbc0c480e3103e3f0404880af9446143c50c40918a4a2dc2044c0650122022437e86f3093102260a3809100d201945a0808912220fcc28d8944811302bc02c809107be0824034806501660e5c6be8089184e37da059c42508461d940594147815e016404883df041201a403284250846251c0fe83970167075436d40af80b2019408380af13ca02cc0fb9013023f0b7c4bf40b380ca1bcc0fc40af820e0164048820907be019400c8023015e047c06f80b30de6084c5f140b38f5a01640a3806900ca07dc5a0823712a2283c61080b2846f121423b8425084611f4174832116821b6c7d7806b12a102be02c809104120f7c0328c29123e24fc00c802301be27842ae80af1cd902ce2ae8e6c81230164032809101661bf43b786f3020e2f8c0fc821313c214944f542138f6a07fe89884f283f301645f1806513ca44c423d40b38122016403280b313ca251c0f081f903fb01644f2837700ca109421187a10ee601a43b28b410e2e1c4c5138a2114460f741a0840510c223a40a58613143d052e37086350e4502ce048805900ca120c212842308fa1084059814b00d21d945a087190e2e3de408a89e90d6a36246c686211b21052e02c8065020e052c7aa80648167019405981f9820e3d540fbc05900ca052e6178be2828f1c4c38a8be281670244032848308ee1094211847d0ee601a43b28b41065a3de426386b5016601bc77c40b385be0b74056855e812302440118065090641dc0a58fc101661bfc79381458d6e2162059c0230906052c02c80b3127e0b7416c8937052224e2059c01900ca30a401180e50906052c02c8145028e02cc4f0850f13c5051e4df850f137902ce1c782dd05b2379c05989a7052226420a2c019004603944f289c104260e3c6f3409188ee11f404884d8822b278c2c989ee81d30b7c16e80ad0692264c2c9899e815b02b44c4409180b202440378115022e21040744115812201bc02c8fdf01d324fc16f8934812311dc23e84c680b312140128857022a024402c80650906008c07487d90836105c0fb834703fe051c0fc89430bd22102074c06501d2016403281fd140608dc507814508260d4c08387a9141508de04881fd179e01943e1825b0d661e120fec1fd00ca02440a281ff8032008c80041fd971a01920fcc6fd0032108c01182370af6037427841d58906008c39f876302963f7a0cfc065025b108c12e411f98520192048c09100ca0efc07440d181a2039e37e80b0812301943eb810703fa0efc02c80910dfa1bcc5018a0b0f52283c8988f3b134e0b5c4bd409180ca1f5c083806903fa01645a080910162280c50787a90fa6282a058c4230b0213c2048c0650fae07e41df80590032108c011817b1e624d1c06d8a7b13220b4c4d3405980ca0094048827101621bfc1dc8f3324b20d1c02c811f02f61f5c79887850d06039a08fc0b100ca0ee4074c7d70835016603280b11e66136c00c802301be016454583270fae2e1a058c0e909b601942418019004607fc5e780e5025a067c058806b28360bb2058c7d7090a009449d80b112220d4408f8b5b1e620a720cfc12d00ca1f5c00c84db004607fc07280e9179e0244121819f05d904b603287d70032136c01181ff01ca03a45e78091025a095c0cf827f1e620d440ea427f825a01943eb801909b6008c0ff80e501d22f3c0488483033e21040a5836f082d067e138802500320ef4123819f1bc904b6032801909b6008c0ff80e501d22f3c24184e304ae2c3405981f312ae051c4208dff074e04b44db425780ca1f5c26d80e903fe2f3c048824384ae3cc41214257877a090e16d8936842731444a341ff83fe1f5c03241ff83fe01941df802304260d440fc927508320f9c5e4421380ca0efc20d81ef03fe138423e801f01160244138801900e2366c04a8dc883ff01943eb80190046136c07181f900ca05461df841a81d3136c03284830032008c3ec80e9077e07f42bf8151030a3fec5c240e989b6019400c802303fe3ccc07480df064e01620ffc0190122136c032802301ca04540ff821303ab))))) (q (q (q (q (ReplayFast.packedGroup 6 0x40a19ac4dd0667181421443259bc2065c6f64321802a4652130c65f04c10a0612782811e85059e0aa853f02cd0c36269850484a31c8438e82508613198415891d085f3152409640bd813a055c05e42f58a8e039a0b7c1a502dd0ba632880e685af012c16742a38cca047a13fd37d21f909862a680e684bb19948e3425b86d23f2212bcf6d24d63eea126c66105624fc2121c543096e039a0a6d0bd029908e62de92bd0b6d08de998833102364e5a11ac3fd20490296093855480330064052422f80322aba111c0190469084e00c8ad883ff006454d41f980322c62092c019024907de00c880683bf006481941d9803211620ebc0192805040600c810083ab0064a2240f1803203c20e4c01904c1071e00c9286833f0064221416b803213b20a5c01925ed051e00c9080828b006435740d580320352097c019215904b600c8fa2825700647b14127803244ea08fc0190969045600c913c821f006487b4107803243ca077c0191d9d03b600c869e81d3006411740e780321222060c0190181009e00c802681b70d94162829e81a715142a391dd259d03468ac8428819f4cbc80f40cd8a822fda05fc4e30acd02e60198aa081670064a1440b1a17e2c4a057c16d24e102b605f8005017102ae00c8feb266a1e6a048c53d200d02262e5904280cb006424984a90bb612247dc8f7903e1016615183a90539009618d8fbe80470cdc41e401fa1e23bcc097401980ca022404880590032404c05582df019d006605680590122041c05980af003208e43d580b11415006605980910032019404480d10afe01a421280250846007c0118715019a44c419f8c310ed23ac4069895d134a076407689ce81a7022419f80652262033405680af01a20164069816b0bd2075a068c0ad0166024403280d114163ca405840d1815a02cc02c8091020e1eac06880af0471034e05681c881a3034405680b30122019439c8f3f00d22d0437f8089225a0cfc89880cd0e9a120c01280190046108406d88431e6a1e6c359814d01a61e1412780e70cf205aa073c023090605344ae89a5139e03b44c540db815a036c4f8851313e5036e0568059011205ac29485e303ae269a069c325062e0a1a068cb530122019439c8f3f00d22d0405988d3162a389404880650e723cfc0348b410dfe44c4242802501de3cc41d882a2815702b40558058816327ec2138a28815f019437d80ae80b30224262805913be024404480d313d6019429480b08167131404440b1825a2782057c065084a342a056c19f0111024603287d5011301640328091015a041c3e789eb00b20244056810700ca02243b1876d13ca109421180690db61c6417a40ad80b202440328069015a2f8c4f58b410dfa0752056c0650de6016404881f713d61e84087409181220164032812705b2404c5f1913113561ed44d84091811201942128423020e1dd43b68763015a01a436d80910b02350c3898719015e02c41c789bf0a32271a058c94d0a322512057c9c1071e251a048c10701621c4c38c8091015e207a058c0b101661c643898ede8167019404487630eda30b2058c0ad011201943b680190846008c2c08b8e815b019404487630eda1dd4212842305d21b6c38c831d0e260c34264848308ee0f1479b40ab85be25ea044c0e9020e02cc04480650f9e1efc08a80ab00b20194241842308fa2dfc14282070b7a034475482dd13362644289899281570194212814500ca02241e3868b056a086c08a80e9020e1efc3e78485004a006405588d3049a21643c383c505461cc435280b1015a0b7c4c240ad8682047c06d80e711da02b44158a3313120ccc49840db8a4a281a058c0db0161039e934814b130502b61ee88e511fe1e4416f80ac8157019404483c70d160ad410d811501d2041c3df87cf084a10847a283490156288c5138a1f138228841a086350296071c4728379116e27543e38291135502ae0328349084a10847a28089078e1a2c15a821b054a045407481070f7e1f3c059805901561cfc5d082910c3a081c04884f28157073407383410156270c4eb8a2d06f244bc78f925a81cf271c51b89db066a0de48979019238102ae0e683410dc202ac51989c513b20de48978e3516462182055c6e1068207343a686350be2052c47288ed11ce23bc47f88a91072218c306848f025626dc8ed80ab01ce14244e882f9123904ae1eb840506f2243c4e5873724821e3c2cb859122350456074810700ca1efc3e7808900b2109421089eb13de04541e3868b056a086c0a389e703be3d141a489e913722b5c87388e511ce22dc42788390f8e476c4d180ab0522061c4e6812b07c21cdc1b141df80b2279c10d810700ca1f3c4f58485004a0064469824d12ee21641e2834324d20a8c48f88ed0d4a0174415914513d1051e0328425028b1bec8054115811201942428025076603a408386b701d2041c08a8065090a009442c82a0822b01644c78065004a006437d86ff0ede1dac1278a8681d3022402c8065090a00943d0811517c603a4898829c822b019480980650f42022409380e900b2265c4bb40e9878e3cc2059c0b301d201943d0805900d22d045f19013022a0194093c2d905be2d944b8411583be01948098059004a006400f8f2313723b8c4bb89e7049a0f7c48f807100ba088c6dc40e9811203a408a806481d3041c0598065028a) (ReplayFast.packedGroup 6 0x1adc7224223806e3c4c10882af07c612641678fa105ee092c18c9089203e088ca2a43e78c1209dc460842e82e3508c24e81711b92376401884e10c4203bc346887510f621a446c8aa9085e11b43048697208e373a0b8c2bd094638542f480ef1ca2511c43e87fd22fe062c0cb8e0302e215249db9301212208141f38fca89470af4020849d284618849588ae710ea21ec43e846d10d223643fe869b22fe1e2c0c592130e3a128c6f1471da846419a251cded064a128c0b88549212237d2388c71f0e1b1adc6d840bd817a17c66ea8e491c9617c471d40bda846124c05e94230e1a39646ec8def091e0af4833886f10ce23643fa88730d3245fc8b2878b0316484c728470d8c421c2c6e48ddb006223cc247860526811c2e3108041057a48045738d7510ea11b49f28df08e0b025415e855f1b591c0e04a8da081df150c25480ee8d1b48048478dd68733480401984e128cd02f67208de91c7e374c70780310ca6123c30293e909c201f425285e920ce0804437886d0a7616fc401866f0e9a4f6c956817d1bfa38b41cc80bc8b03181424788d0835b1604833418d8bb6124c2548543242616dc0d68f491f9a1a340c690b88df713ac65246f9a5de351a37bd1f507b51bbe01990630856137472446eb9ca20cd472346e99da210a426e8e208dcf00dc10882c111fa0762131c2631d8914de26e85368dcb29e4094869f9eca1a7a371c2ab1ba119b67108e4d1baa503471d45bb920e490227bc4f722ce06a433690dd217a16ea370c1bf058a240217dc0951b990bbe10882ef055a0bec90d45118a9e039a20bc51121110dbe4578416815f0694057906d02da0dbc23f947a8477022c009823a8dbb0ac4126880920b5015e330801d00ae0a8484e927c8daf473478980ef07de41ca357c2af239a3c4c86083e110120fbc7a146a782f6096488a8f908d4b369c0ad8da28d4700e478983e105fe05aa34fc4eb194d1a5601c83628d1b05f494e4685a78647541e946798dfa3c1a339ceb926b919b60d493008c8f1e3472e43098f1a2352041c0830d350a763a383088433086414e46438cc24a2a1fac18b23f10ca68e3848722910c263a480e68127510c158866106120da41508021042a086416792ab06520c5c1fa8093277a11e43bc94210d1d1906246860b21e21904437847126111906246915921e118ee228900e8c67153ca3b437b865a0dea103cebb040d18ae81e80268c4b459440688ce8c3b00dc99780708c3714fc70046199f2a38b230bcf670fc5183684a81db01bd17ee3ea92068b37166c9b040b988a602e22fbc893265917c615e855e8bd73b8c7918eeb1db6464a2d7c607205d0db63c2836d0efd16b678985a987c648ba2cdc52f016d094620885e504a11666018845d21c9157e22b8d7489ef17940d4916702e213dc85e82050f8616ea27bc5430352459c95690bd2775094608b855e833714fc29e8e76833316740cd819909ee094225ac4b52181165e7248e0325d637ba2c8c53d02c5160682692008afb21f43fe917e8af70a3c013456d8002137a2b1c4dd10b90cd622e83348abf05e4104455d8ca6007a2adc49b21de4cca116c22d1551155653b81ca8a97069c70240bf82be02fa294c48d09ba511c228904e826305549a988ab02611496112889b20c1077e10881de8a2f1144a484267808201f424d8451288e024484382668a230c64167450da19e52521b2d39906c913b67af84ed01c91426361903689e7449c84744f1821a173429b44ed9e0a0372274c4b9025907fe27384e503fd0eb637f83ac89b337cc72681591c0d135ea4e87970e86039a269c54901dd133e252819722d2489c04244c98f1a3a42211c73b08450eb639f83ad0f0512d6789849987c65262244c79d0f2e0c5c35f8f40890b4bbc9d4433589220cd2032c54300c9095603f8254884b0bac212448380d21dda240c4910ad911f62478ab6848301f4120447b88c243e20e5c1df039511de716815b1bf9034624680d088b30c843838443a74e432a17bc03700ea0bdc3f94435982e2fa43d38c14884f38ec6f481591bf910963a484d70db5108e52f90a517fd10862a58b36883300bc0188d9a818f031c00ac01526210dfe5678acb0f522b1a107c20f15ba2b841bf8ade88133f9c5c98bbc87f30fe40554405a9462c045988b2c87e725043398d010f4e32421f6c71925c90e461c88c4518cd0e461f68391070a312a1f6cc3b06fe30f21f4cbcb17220e145c443e184220abc12743df86ba1b6205fc609017d0ee61ef8b9482c7058c1dc43df977e1e9c5e043dd8c86022a0c8c45d032102fe24680be87b700d41b140bf9fc2226c05f43d784ee40421e2c039060205e40889174819f05ec08b80370a9202848f586f1264e033a1dcc4e3006208a21b2c3651b550ede35e8d36876b0acc96241a7806e045c47c816d23f2069c571410182023f321d9d14f0753413499941918ba60d7a06bc19101ad0e9e080850a836706cc46b439786d206221c7c18b071b126c27c85c5254d0de695f837886f70cac18c804b015204521bcd4830aaa1b0c30c4365a73209dc6d043638142009a1afc4dd04510d2626b80a88687081455f820886830c040bc9176867f42f476f433d89ce430a19bc54523b9040e15993f081e30c0401c82110cca0ab474e88fd23ca47841b2918503b21fcc36b80f10202)) (q (ReplayFast.packedGroup 6 0x1d1690484950dc91cf604a8da88e770aa431347398ba238aa39bcf6926fd16f62de8e44897b12f407347359b3615bc6d247299c7a16f60208728829b457c0a685bc8e6311743724729891a412a1fac3f51bf115be246822c8ad314fc29e8e23221e37e2235c56f08d615a21f5c5e90a8612a47bc83ea8e47124c7ac85fb0d711c86791928301c11a169ff8e388c97155c00742f38ca60aac80b415d8c9622fc45e882510e63b247a740ad806604240ae82f309c210bc78480ac8afb117486344cf8afa0e6205ec0bd0327064c00740bd801e1a1405e86988977173439042d19b5a366c247906683ff48d47708fa083a3179c90e40bd806e1a4404b81d103fe4a348f8841f017907fe6ec845d09261a446e980ef1bae1a3427c8879114e0b946e58211055e19842a483a71122039c25d8cb083a31a442678ddb0ca637646e9845703a2375c346887510f6231c46c8ed718f2181416884f283a3376c22b8d331a5e124c2a184a90bb63ee47d488f300621b8c6e4817f03fe0742390c4030e3e1e343dc471d84223e84950824a8d4f33542d98cf48d0b003c3428699812e02646cc46979b5a369428b8da8829b43740a64685801e1a4404b8dcf1bb21a146ed8697094e4a348f8846523ea187c22e803307ce13846e4803501791a5e6ec82771ba6115c30484f301de375a342cdd908ba4d22336ce1f28464d2472044cf8926129c23284c70bce1ae2251c5db1635089e1138eac8733115c900436188a229e472c8df10732389a185c0491c490bee2ed82d503ee2c6a131c03109c20274786842e83ab0bec6cf41ad88a239020b4c4511c7902f681f819e8107117c6d540499c3e06b46f2400f8092003c0418e1125664862041c049001e020c6e680bd00721a4404a8d9f009a47c4232928d2406107c2fa83611ebe075205ec0951b3e00d402691f108ca098c90140838926003c02484a70d224acc0bd85e9061605a435b80831bb2377c38f903f1bae1e342e580bd25063b8c9664083894a1adc25385e90926025468d8db1057a020c6ce903f1b521e342e58541032e168426788a30012202c7e9813482d3129c7d8844f02f64acc2518dd91a6636646ed860502d23b64329848f0d09128e34886b92566128c95994a70c0a129c7d8844f012a129403e85e902f64acc68d8dad02d2194c2478d9d0cda36a42a082011092136c15291830d4d1a166e5866d10ce4e446eb466d891e124c16a8f5909b61d348dc84288be305ec2efc2d509ca0192185c049094e003c95985f106163ec435b844f0bd2124c348866d1b32373c6ef802f0c121c7c2c084db0bbe09646eb84d70d061e342e58cf88cdb1c0c04a86090066346c6d8827701061c7c6ce85810c9e136c45e85df110a36a42e591688be301242538fb1089e003c0bd92b30cda30642f88dcf2692376a2f8c07d094a1c0c2f894a68cdb37647128e5914f201f425285f18ca6123c768886f10ce16fc5518846872712bc2a180e6801f01241c986911baa38447248deb012a0af46d391f108ca4a3430f841f09d63d94018845d07ce30ac710800f006e48240cf43938d220e4c6f18dcd1c2a00c404a84e108ba367c8f88465251a187c20f85f507ce382c01b819e8727129c94f83930615128e04a8daa872710647d8844f0bd2124c34884a30d6e19b404a8dc91bbe138438f85811b9e1b5c766817d28aa0acc1c985f11bad19b620c844f0d22366c6d884e10e3e16046d086d71d9a05f4a2a82b31b520e4c2f8d28323e5160613b86090c9e3dcc21744a388321a4435c84a3012a376c9f482a50dc605f451e841123061a1410444a3883236646cd8dad00fa12942708653091e18149f48201055614ec19d8da285b302546cf41718e3e182455240bd89ae340a041c54909064ab2024c0bd009238446e68e0f1c2a129415e80410c42115c7a7887b10fa23643fe869b22fe1e2c0c58f872426035c7094049817a1a440b88dd51c9238ec2f88095094a0af4020862108ae369c7a78ae710f621f4236865111b21ff434d917f0f1601242f185ed1c8e020c72740498316045c24a8dd5040605b46ff81971c8e12a418788b10b7a19b485e8049196d05c6348817b0bd205c435b82d91a8e38fc6e98e45012a1c7c6d28f111dde0fac71e935523e50fae24985430952120c7ac42d982f605c435b85e909261a4416c8dd9012a0af46d581170406508c0c5917f0ff221dc8b1916509ea39442a184a91eb22d842db42d9893a1adc31083eb1bbe115c38f80ef0d1a375c43d878d0b96236444987b905b21a6a1f5c6b7012a0af41f58db1010603bc6d443eb808217a40bd84a282e317a40bd85811c82351c6e98d450ca602546d28035022e3c44a0a820307d6508c99d81711c3d16062f4817b0b0239646ec807d012a0af46d581170406508c0c5848f22fe1fdc3fd87f926b6236443b853b0d32458c8b2878b09ea39442c6c4a90b6d16062c68ddb05a7115c2c088f305a631e22c6c5e902f60af402087050947045c101818b0afa4ac2041c45700823d3c43c88a710f6236431084a50f1a020ca134171819e084403281ca817b02f40b88dd51c9237ac71d8041057a188422b858d15ce21d423688691551088e01884e107cd05c6348942302e2351c6f48e3f1ba6383c6a280950bd2369411184e10062387c3048277085e21bc3f4864f0e3e) (ReplayFast.packedGroup 6 0x425497642a389260b5433c84a28537123c11641ff89260a8a0fec45108ba3a7a0e3c6d30ed10666255849305f1012e22e8e48803338f419c8e44801f020404b800f012e02040cc81ff00321a44108804b0cc20abc7898371213e51040e382cf065a0c640fe801904d3025404b8d9e83fb00dc80f404b812e07fc00c81fd1bee385c0258de283fb006404b8e17003207fc04b8081033202546cf855709d613740fe82bd1c1e157c70a41fd806e0af41088691010247c4946819f03fa3834156836904d107f61bb81fd03120bb45618ad3052248bc0dd863284d3084402b91f08483129c232804d0ded07fe04b808103321a4401e80970102066404a8019094a01f424681ff1bee14fc70b8653108e219c19a8e1483ff02841948e171b3e383447581fd1c1e23cc70a41c9891a11cc7e141c7a80e0b3c1938317024505a624a8661290100f624a8661055e00f4108909f0952479c23a416389521442083c491214d031e0bf85de81274fc419e91c480af0a84355829a809312a4083403d8072125433082af239a3c4c10884b507de1264307861103fe0b3c98e824706560cb418c82690392071c05180cb084a12f45eb4019812a12bc02480810d22105c00c805709ba00e415791cd1e26084425a83ef0b5212640ff803d059e091c98e831904d2071c6d18363018e032c6ce815b1615015e20b80490032020434882d68033105c25780490032020434881690a7a17141208d9b0e6a10fc2538d9d1b360abc7898057012616a42248da3089e058a120c081009200643488037055e456c8e68f13042210041f7849906d20b3c0e58247065a0eac1d0824105ed05a63488da91bda12341138e3d02d23944554904d0d19105e0e6808103310b5e33082af239a3c4c108909f07de0b5c53e44018cc20abc8e68f130422427c1f784168093012420094a6844f00dc11340498802006472984af0aae07340408049006e1a441138e59284639043858c4d0a95100620084af091e194c00c807d0e7a43344338335229e36aa200c1cd0102012400c8037095e155c2478653094a01f43488227099e14f4866887f10ce21dc19a8400899f38f472886eb00824022113c465009a4a348f89203044e01ca257c1cd0102003a241c4911fd21d649ef44758cc2041c2888360803307340408018809700c40254459a672116217dc4a905f50f9e01983e6888700cc2c04093a3be024a218c45709e50fd62298fa8815f516c05743eb806e17aa1f1c49b277d0e6629f915684cf1234133437b9dc61c821b0c2af25b90956246863a8443125480642078aa246ca100c12b0885024624d809083ab12449ab40b1896e02c20d4c6890905053625485e3006e01349018465251a47c496d84c71592140c24a86b9239e1b347594101822e05ec1f58722803300640cc404b8ca6137424684a500fa14fc12a8159013a07544238805112a166a00cc0bd0032020c02584dd012a04046ce910f278a366c6d182211b5a125432141019a2e346c252807d0d2214fc0a68039040236b424a82af0201053629f848d0832366c1fa842b02b236b443386732399040625782110cc2015c073909f004e1084801404b88ce178c25480951b5636948b0870480331a4400c83610d9a47c200cd4230032513c0804019a84612a42f180370d22084408081a90a9e457c0a6801926f242f48e7802700963d9c1034101817a137410884a9006e1a441bd83e30202125478982af020e12648f392dc8203178c15e84a51cb2390402086210732133c573887b0316194446c869b0f1611d4458830f02010f8e26e82bd094a01f4100853f1c06157c6fe42018ca612349ab82010c0618148d28e3286f700dc05e8691086212543308f13061e0f8c1bd82ce886310c41fa8e590e1639021fac4a500fa194c1fa44319c061c2c6fe43f5891a14fc12a8cab0401020e22e808286c3013425780370d22178c232928d23e2480c96d92091592140c7598495239e1ae2071cedf217a038a185c24b20be093a120c4c5040905360d4854f0299075624882408333012405e8e0b1c2a123426e845d006610ac43388730732383c0ea8e1500660fd2061c6210c9901260248361057a02f424684dd061600cc2ae85670a7a171429480c31cb238fc94691f109ea187c35b864711a9030e01984a500fa09dc304845d018610c410083e70b02219c32b86590e1e188c3498885033216822b3c03309ba3944394845d07eb47c430f83e68617137424682bd1c46389429e85c508ba159c185928d23e213d430f86b721a22352185ce2508ba171429e848d1c3e0c2c6269043006a045c1fa4567894a01f47138c190ca60802024c64b00920d8605e87030066025426e855d1b5636b422e87110b01012615e85e3017a01241b0910f2566045ca1185690d6e123401984dd0ace1bbc71f8e5d1c06219c2e8853f0fea08a45a8917e8ad302f43368041091a13742ae904b1cb10d8615e80bd009212a42f18f6506c21254263844f08ca1adc24686ef10ce21b44398ed30ace38fc72e8def22c617449b084f522be380a2b3c0330b7a1c7c2c043619eca0af405e80490252157453c83611cb2390422e84650d3d01262f18e25091a137402492b30ad2045c70f855f0732133c71388750316225c101814f0d6e1ce42b340499c4a117402484650e890cfe390833f01bd))) (q (q (ReplayFast.packedGroup 6 0x39547318df31eca38a4944889b067103b66d7845f1c9a36bc72f8e551cc6137401780ec80231acc00841958dfa076a0c6c4ab092a196c07341658c1209dc5d54135900242c208fc71f088503c629f815b250903b63a88b3a80fb08b403e40bb88e2034204dc6c327b9021615485ae80974bec9464011812a00440258da1010a1a5c332809b016f124c08f40858022012c04b80850137369c008804b1b5a368426e90f110de16fc30582a9205e1ad46d840859b5a368430580330bd2124c1548dab010604a414490e504ee19445dc83930d6a36a42e58db08097012c04b80851c8206b471380331cb229e413b809b1c96095443787e90d6a398492a864e8137396472080970d6a398405b92551ca6193c8919446810b4acc94f84650e623962025c0970956123c025809b0bc61ad453c8129284602dc374886710e61994042849f008210e427a80f1098202ec7128e491cba0aa4a3e40bb891e1ba44368ed310de1fa407680ba81e31b94914811714e903b626e85e3091e4824073853b01a238ac13b84430a3214849a58bb881a31d447da40bb9c420f5c7274085810a38fa05bc49301d9026e04b804b2846025c025809b14f202dc24786e901761ad404440bb8d6a021204dc097095617a424986b514f204b42a28505013602de7128e3f0a2e394204dc48f012e02140448ed1085219746f284db022e05ec9668ede811321bc43387e910e6511c71183d71cad021670f8e451da209dc30a404ba5664a7c2328f6514f21b9422e804b1c4a43c443785bf055240bc35a8e5c80cf1d442e88b28802300446d68211006e025c0c681ad010a392c7208d5d00ce03c40d38e351c0a313472985e30d6a39841f5878524aa17443aa8d0080cf084401b8097031a06b40428e4b091a13747208041093e12ac6f884eb0ade394c35a85e307d6019a042c097031a390433280810926021435a811f1be2398472984e124aa0cb2008c011010600441088097011200e404d80b680fb13742478097039a01f429e852904ce137c0488c4d288e13e400287590eae1d3c0b2865510ea132c4098882816f369c68d8dab0c0a0cd443785bf26ee368c0bc8a9d234a4c7416182c71df2148c13f409b9a2e025c04085e902f606642f886b51b3a36a46d881970b9636ac1bd871f0aaa2d72044c0111b360b4427088671d7202246d38dab0cca18142408da304ba3a741ef8d9c811319942558493033204b408f8d9d0a7636a404e8197119e04d40ab835d1d3a368a008c211012e00dc0c69423012e00440408211006e021406b81a7022e063404485e30d6a0fac3c2809b093e010405b8e491c0650447198e5d09ba3b7429f85d107fe03446498603118a0dba05bc7850c0a02dc19a8edd10ce21cc21c84f51dbe521c77e8a951a1214c467b40b78c0a123c7178e4f05561c7c3a98a970ce2340446485272359026e71f8e3b1bfa11dc30284dd1dba14fc0684089813602dc7238e511c0238c47f684dd0c0a14fc04440b7808202dc724941109bd02dea23887510d2202c463848f0c0a0cd42168e2f1bfe00141558541032e1894338838b0269026e71f8e3b033638b423b860509ba02263ac80d0810b045c33285e902f6124c0cc8f110406047c46281ca8023025c1088037031a123c255801109d63d9404280890bc61ad41f58195093e01040338def1bd641246fa4067806e0844018906710ce21b44398803087213d48af8edf10ca111c0378067004e026c05d80b7055a21020cace3f1c76412472240898cca391c6f68e510dd618142408e3104ba3a741ef8e00810b123c042822d288e37bc6f5887510d20cd2042ce3b1bd21714292930b1c5a09746fe4011812e084401b818d091e199410d84ab00fa17a424981990d6a04b408f83eb0a76022471e8ded1ca2380472b8d4d1a9e127c020803120ce181404e871f10de219c00887e90fea21cc3278649087209ec139820d09f6208c15d81950109022624781b3045a37d41928088836738fc6f48e450c0a138438f85cb0d4d0636255804d08ca0fb417c8275204e067c0d98eba81db06342a180ec865b511c86b949a8367178c56481b281af045c01c8179078a0c041a0945901c22cf400d8abd0dfa187420393251d2d025e007809701ae3862134ccc7198618f45d140d78d6609a406b80971c29035e06b80971c220cf4302833510de16fc9bb8e0d06e2382c154902f06590dc669d866501e2097474e8de307be37da19ec0971c2d0cc62e8822884c7181413140d7801e025c06b8e1885b3115c31840d7812e035c16c429b8a92039a0cec71f1699035e359829b0332124c25580970102385c70a860508ba1994096811f0a7615140e18e1301ae067470790430b960cb635a8e1a833b00d4232928d033e2d2c754821103390a6e0cc84930956025c0408e171bc6385430284e108ba1994096811f0a8a070c709829b01ae11945a492d916950a6e04b8e171bc6383c14d8e12814b0294073419fa51a067c8f84319801e39346f98e550ade390a18bce5f1be638dc72d82ab0b310be6232903a83a3124c0e842eb8eb2058426e864085af0aac6d142cfa79e0a82078c6651d3a0bac07841bb88ca09d42558445251a02840b9910122660b3c16b833103763dfa17bc4670be90b5e01a91f1251a1c5c31485010a0e0cc42a886f0859f00d40899331057b) (ReplayFast.packedGroup 6 0x13742e2853d091a219c4368873110a22347699083086e0f8c2ce85350a6e15940038009008601141f287330dbe0d149408881109a17cc35d40cf87660c9422884dd0b8a0f2427c849b0a7a12342ab842b20c200cc1d58307019e035c1b8815b06dd033e168831921d2033c0c583070b3e00cc87f88a2879314f42b6822884a312340aa9021000a08a20a3c6b50641021ea1d854906d248447db8b33010e0a6a049c25101261b4c3088146878b13942738fb6801f003c37143af801e34c21d5c00f1b910e860078dcc8727003c6ea4371801e372a1b7c00f1ba10d060078dd2867f003c68e433d801e3772196c00f1bb10c960078d988643003c6ef4319801e34ca18bc00f1bb50c260078dd6860f003c6e742e9801e34b2168c00f1a5d0b1e3618321060e02a2161c2c314ba30342958bfc85870b0c52d852118050b0e28a851314c50afe3ba92990bba071215dc2dd05be2db45b5851316e509fe250920a84f7006c00980dc84eb12dc0dc9473258509ce30288488297052c6d341938ac2052e0a58e4b04e6064c7cc82b7092a38ec23291f1251a51bc8b5861f09ea05a472385c30a760c2435b8e4e84e709d435b8e4f032609cc13a86b72126405421990cf0d2212b424a84d704f63e649d2827f0f1a391a13fc621202a10cc8678cf109f2391a13dc4331d423a9474d84f90f1a4ff42628cb484e7352c6a481930d2209d413d8e490c42391c24a8f9908664e9402384ad28d6405413f825f0cc2039c1398433219e1a44143909906360d5c0e28553223e1adc2f782bb0f1a33fc68787b519350aee2f794251d1109fe34881931f3210cc9d2827504f6392413f86211c8e12b402380711fc600dc15f818300d60aea15fc1930d223e6421993a504ea09ec724827f1fc6011c0388037002e40543108e47095a0afa15dc4950d220aec35b84d6857f1254348866101ce04ec2a98143223e0a8415882ed05772cac55a86b70f1a09dc749427f892a011c256946b1f32405407a8abf038a09fca0c812306b20d2c33080e7027605040a182bb0542009c158806d05da2ab215dc28f06fa0f24717427f808e12b4a358f9907b609946c0427b9c92352c6a4819304ea1a447cc8433274a188470890d9202a062c6ff857d1bd6052435b84c51c9e100c38f85d719f63ddc64742759c96052e00786530cd63754724814b04ea0afc2cc8dea84eb38ec4798e4882971f040a58f99202a392c6a582ab0dce38ba139d32f01f21b3a10cc21901cd099e247860b0cee43c212ed1251c1d094636a86c10c1e2aca116c7370d5908661ce82030b6d0836368854d04060f642db42038a9a1d0407341a788a6069c95841fd83823bcc76c41db85120d945e084891e6a4d545de8bbf0f622e520e5cda11b4a02e46d541c18c0a4f420d9c4e30ab906b67db82190db5069e2ac8874819f033c0d341a19d521b54a03862c8337173c0e041978926160a080c1f1053503ae0d08f691fd1025e2a0855a812b0ebc7e481828113057c07590c5251d020615b848480fb12cc02991b120d623c4a4182b92941010601c86a3009e1aba008d4311c95003e04a8011001e36bc044809700824acc040807d0022003c7148e4309ba114435b8e63023e396a044c041006a025c08b92b3010201f4008800f1c9a38a472185e902f604040fe80330d6e396c19f860909b602242174081808201f4008808100790106008800f032e066c6d780410022003c10640418022003c6f98011001e01048f88e290c3e396c018848d04ee2a7a0cdc1970022003c6d7809700220534020c5570022025c007848d0632390c25485e3008105360a68226832f00440078e4d0022003c6d78097253e01f4008800f1be6390c228819b1c6e065c703809d02ae18940778e54832f025c008929f0bd213dc0cb419b812e4a7c0cd40d38bd21df4159944b02fa4e849ed8cbb01a5065e007801103fa065c03e419b801e00440fe807d012e3b340cbc6b70022003c72a8df31cb6398c72184e10e3e0cb2066cfb7053501f60668011012e003c6b18e5f091e066c72681ad032e390c03e8e550952178c0e58040835b00440079464832f065c1068e4d09ba06b40ed85c51ca9065e95987d50bc6065a0cdc011001e033404b85e9012a36bc0cd8df31e221f5c35c419b8022003c72f819b1c86025c22885e9091e08b45548e5510ce12a42a1887322c61ae427a80ed8f7e16da066c0ed0022025c0078d631cbe123c0d98e43019a393403e8e5509520104a3281cb9cb6397c30283350d7221bc12885bf26ee38da020c011001e39342288041093e025c6f980311552219c43688731006458c27a915f1c0e136486a407d88a20104247800f0022357c03e40cd8022003ca328493001e00440d98e431cbe03b404b80cd0952150c58d817d02f60ba418b40cd812e003c0088493255a381c228848f1aca020472a822d019a37cc2e5825902f6045c01a8f111cc6139c9ed820308162a3c0e541b38022003c0d9820d88ba396a0d9c011001e025c0cd81b328ca076e9598465029a1b920d9c011001e03b40cd8e4d09ba025c72a85c528ca06b695984650df5066e0078011012e4a7ca3240ed812e03b42f485e30bda00440078e4d1cbe39547318e430ea2099a076c0970bc6003c00880970bda17a40768011012e003c2f685e92566065e1138e4d1cbe)) (q (ReplayFast.packedGroup 6 0x463425b91bb25924434009801b2362424c0eb890d06b204942dc846715910496886801d0036004c09281b1037a463447086b72362061c8498fcd0daa1424233862f030e4dec7128f651cb2157472d4187836217949bc84b7048246c48c681bd1d9646ec7b382051f9e473c886801d0026006c96481bd0362463447081d7121a04941a5824705220ab47e48186848306c42f29093096e16e423c910d00a6119c8b542278de61dfa111c281049508862e2835e839f0cdc081404380861ecc3d68bcc83933e346d041c18cd607020e1c2891b5636bc6d293e306ca2e7a0e0c1c1064a07342568dc5092a45ac07f93e28383070435b8dac838300246d684ad039a12548b580ff1b621acc13684ad039a100c0e080f7083a0d4c1a78dab092a45ac35984ad162a19ec34180e704d216946d78da50c4233043d18cc4838331ec6d58daf0c42369207fc05311e2467ca3580ff062506fe06f84e88377349c6958d290353172c38f81a38f1a06420cfc4ad0352065a0a3c78d028d06762f48f4a832313146818f771dd6493c64a82df077105e62068179121a06442f68208832310342568179121a0bf410480e104f63ba4046918726d505362568fb0816f02dc350906b05ed051e25084f90c42423c43d887911b2229c2ce85a308e2062c884869c81e70a6404740df85923e4c047801d009e29dc8b881c4809b1e640df804c81af12b400440cf886a2fc43d68c24817b05f424985e90d7228f419d91050822151c555817d1eee08247719231230502ee02d812081570fdc0554085896e098203bc88b1149015e88f879f009b0fdc04740458296370a021cb9b0f4a2e62016c4e114d100ae24680b8801f01fc29f81c880174d24712400980120d04021833d001e0c5c016839308a20cb419a83f52646219a004c00f062e010c19e8653005a0e4c248800b065a181426e833510de21b42df8ed327ae07049d683210e9a1d64152836f00120c24015830123c60e842e9930d06e2153c1208173260a4fd4780402b801e0c5c1968043005a0e4c19a886d1006002c1d5804506e2022401583a1029a0c92022c02d09d60eac0078317065a1814021833d0ca60e4c248833510de16fc9eb832100120c242f081c10eb20dbc9d682a509ba002c10893c506d20e8402b85d3021247c40908a7e8013003c18b802d07260cb42488043067a0cd443785bf03821d641b793ad054a1d344368ed310ce1374302865300164e449af902906e2053c1b491c700120f4433384eb0606184c50240438d6a0cb40168393001e0c5c24883210c0a0cd426e886f10da16fc76980bb27ad00f644d8334801f037c007802d0726010c192914f10da223419684dd08ba1a4400592cb021600f41d54043805a0e4c26e832d0d22002c01b86b707d60c840218341094e1194946804d05f2089c0a691f52356140c06a8f6080870cb435b83210e3e002c1f5802d0726137434886210b5a00f42758cdc805b155c0678043008a0c942558fb10059010e022804308cd01160218341065a002c01b845703fe0c2427c86b30d6a0c5c19085cb0e3e0fac02284c519d218142828cf500971b0c99f404599664c1c9f083a6808707fc005804300960c92021c6b5064207fc184804307560cb42e5871f065a118c08584e10a72223c4348ed90089010e0ff832d00160c2402183252566119402683a103321ad403b837103860c840c7872f08ba0672021c32d0d6a0c8413e84610e3e1acc18b86050c023b62016c0990741003e35b83208017003c3598307001e0cb401983170552002c23e83930ea2051a007c33d060e003c1a080bd091a02e4196400b860e003c1a08453062e123c1548ed11052219c332800b10e602dc8418308801f003c1928307065a1184042833d005a4d2418b402d801e0c94183804307261234196802d10de1fa4304827908c21adc8088320810b1acc18b800f064a0c1c0218393091a0cb4016886f0b7e02140a34043801e0c9425383070926010c2f4832d08c209e430480d7051203cc18b8129091e3b441548bb908f621bc9e486b504161fa40968b2f0e9a0c8432785430a8e1e6c67640f38d66035e2ab80cf817a0cf2021c3a10d32003e183800f065a0eac23284a723de187c02140bf8a7a172405f404388ba088a007d2b307420c1c02180d7019e0dc42ab854f048208840dd8317001e0bac1b74043865a0c1c18492b3251a13d4067845d0085037e359833c81af4acc1d08307019e0cb429f815500660642067c465094e47bc30f80bd067a00cc196827708ba18247ba848f008b1acc18b4009814200241a085c50a7a163c2ab8039008a0dbc0678f010aa21834754928d064a00bc22f85630eaa1d6419086b7062d033e022836f014200e400483411fea14f42c782d10632033c1d0890b02c243d4192928d05721bc495e40cf8142068c8384045814200e400483411fea171429e858f05a20c64982830109da4a34192802f08be158c3a692a31dee03cc1e683f127964aba021c3a121d60eac26e853d0b8a09441b880a100120d042468557008621b44468ed309e214dc8298325020a053c9468035057a037a021c4dd00120d042c7848d229e10ac19280290066067c1088306801313742e2853d091a0ba41d7845109f20f24003842b019e00041d09083252e21e40e7888d0a6d001e27c849b08a2) (ReplayFast.packedGroup 6 0x136c2278dab0c0a10a443785bf11263b5c25d82d703a236c2041c0051b5a002402284db10ce020c6cf814d089e36ac24783328107036c6d780151b5212840228493000a36b43298009095a345c68d85cd091e020c6d2836709f2366c83d84e709ca03346ce408389b600146d680db1b5e15746d0848f002a36a42e688670942194c00480450106139405b919f089e004c21440b7807200546d48d171a36002427a8f5f0a0e41ec7fa831b23d9020e0028dad091e219c26d8419010610aa048cec7034a006c90b404581b636bc0028dad09d6024432984db0aba036c02280151b52368429e84a10906368c05b8d9f0012036c02280151b52346c24684db015e367403f910a816f00546d484a1091a172405b80c4812300542758da90012128406d80450ca6136c2ae8da10122367c0b081551b4603161948d9c8123345c68a8d1b1a32053c06d8045091a136c0578d9d00fe1a949718895067236c42f68411040a08240d780c501224a6c6d240f387e2050c0e240db89b6036c6d386b501e50246228800701220952079c0051b5a36c400980151b5200146d6862705ae00546d480051b5a002439d81c881b71ad4249800909b636c46d58083023e36847c68f96800312741fa80010006069a05bc07f0a7e11cc9864015801202cc0928d9f016e15842e980150bc236c46d5871f26a2242444b88c702ce08c46ce825b1b45005600a86b51b6202cc09280b70ac21d446cf85d304c2124400a80091b561c7c9a88909112e15ac0b3853b11c6367205bc015016e002200ac0b31b5e36ac00a82d31b4900566d58daf001206f468b8d1b016604946cf805320d64d3447886e108ba0b047f28d9d03164d242be81d31b42366c6d3821100720bfc24985db0486031c2ef802705260b5c060903d002a088c7708422816700146d640ad8926090c25481b901e63f22048c001012102960038334810b304c9278434802718146d540058d6e346c24a8325095a02948e6829d055e456c33082690d66001402281cf0dad00160098da9000a367c6d885cf08061acc6d7878d094202948e6835d092a0c943308269010a04c46ce91df027a368c20d816115f10216052801320ba4732020c65f04d1004e0428da1000a367c2548495064a1acc68d8d170cc211d474e80b30d6e477c134835d008a36c46ce842104c217548d283991b35001619286b7092a049425686b309ae0014022814d1b5e36c46d481a91b55001635b8041024a00140d2801311e236c46d48da31b36172c9f18590800b155c0208125010a36dc6d48da11b3a1a9491680ad112a001475c8fd3026502b635984dd0b8a48b41148895089e117422888851b8e09fc6df4013895a0694763816d24e20284a2d808f0476004c02783ef1a36075a020c1251b52049424a86b70082067424385450a8e1acc3cb80a52896040c8ee833f03760532052c0851b4101060428da10d66125405683250cfa09a40208053048d010605681250e1a0c94341867d00d212b424a93e302de01142e3853d0e9a029436580410832158a056c2b3092a4ad415984950c06183c30880690d6619ec0228325095a09a468d92d51b3a473440480db06ba109482c86d906363f746cd40858d6e063c24a80ad043600246d18db11b4e1acc0ae81251b3e021413085d505120d9420181c103362ac45ca83a5077e198414f868f19a22c74204419b80121314a37826d038505766d8818f1b4e36a42e380090d6636bc3c684ad092a135c0568da304360a241b281db098a0ac44048ba51b5600243048453178e05746d2418f8d6636bc35b80ad1b460ac40568da3064a1acc25681cb092a19846cf8db10806086c1b2828904860a6c07384d71b523674250878d0b9e066c0c781db1736366c59c80db0ae2107456883472311072e192821b092a072c0ce847f05121acc2f4945509b6151c3be81250d6e053402b9283089e36ac6d78da906ca36c4221878d179a1ebc20441cb815a368a0aed05b28b902b600484ad043612546d58609015a1acc1448365054e1adc6d78da91b62135c3c68b770d0e2f1a097c6090c42114c0ae40ad824a367c6d5860908ba04bc056814f02a609446cd412f8d6612b40e5848d025e01120e5cdab08ba1acc6d781251b3e086c0e5906310da02cc0b48ed3276201120e0c6b31b5e367c35982791b6212540048da9095a1e342e784d70382131464a9223163d0706359867f0d0e09e46d88da90f1a367c24a8009095a135c0738dab038209ec57c8c99190204ec31b808f11e24e9464d427b8836488c07b82b31606107414483530c8909e66d884a9025e04946cf84950cfe058c0e084c50d6601142ea81250cfe12540b182b1083606145794261801204946cf815f04c2366a134c4ad01cd09860a7815504a33e046ce42479d8e01f2016c109005909060048251269a1254123845d0481091e232946e848304946cf8495010a41aca3782410582091a120c125005e37dc29f85570d6e334413e8241029e01ac1bd8e1b0ba21c7c2b18bbd0e9a20741f94241824a386c017853f048109460928e0e848f12dc02988f10b56169c22685fd23b1090626e8330824b049400441f18a8612a47bc82d5099a07c20d8c49d030d0496092943c830f00bc22a9050824b01a40d885e5096e46c40de92c9024a525c1fb8fd0824b17940d881bd26f2)))) (q (q (q (ReplayFast.packedGroup 6 0x295c5298a511496164c2dd91c0826304c452941ff8a4e146c5d341318262293a0fdc3590881001600484ad0009076e004805104be3ada0ebc5cd0b8a3842055c00907f202ac04741d580123c7475b41cf87e6073c3d787a90f6a32820e7c1cf0f5a1ecc68841cf993a1e9464f41cb879e4aa41e841c9984630943d78c1681270abc04986d6838f15d40f68ede838b1e3438f80548387165400441c1801212b42ed85430431003e0aa800e837f0ecc708409780fe025a0ddce151c06074c72441ad9bfa383c0e98e3a8353385412e8e18834f4eac9c88e4282c3398c0b08e56833b0c6c85a419b8f3e1d0417a418f91e200220bfcfc9001105f6835800882ef290402f8061147505be5cc806118fd05b6107839507360e2c61c416788b63b920b0ce451cba386c27c862119621314a12405599920154393415d8012013c0da808a8083002424a8553008102fe72b8e2b1c9e397405f8df482b3382c70c8e150876383a0a1ca9315221e9c535413d85920022098c50f14a104867b28009027a06f40928121030601ac2758131024650641aa844a827b002409e81250242060c035812d000640542d584eb1eca2c1428f84c515f504f600481bd024a04840c1806b028604f40968003202a062c2758f65160e079c2978df71bc64bac7084143824650641aa84eb1eca112a09ec1250242060c0358130826709f470a413189d63d94521412d821a042c6f14121801204947e4839710b5047e0de8fcc822341a4004410f8012153c0dc84b7220e17042f0804c82133f1c0044107824a13747084103a69a0022063c0b3016f00242498243096e150c2ed8f79024a37dc07680b700d21ae451e80c7163642e40a784db020640547cc85f5037a40f47f286e705320a5c149844f004e103c74083cb005210bc70b82f110da200c91c8e6f0aba39aa081c4930bb62c6c0a781251c2e000c6f18e1508be042c13140b78926049405b818101aa0bea05bc00901da124c12184b7016e0a4c04640ed8012176c24992f522d502de00484930486199c06d84b70a86176c7bc80ed042200e4066871d049e011c028804f016d03b60048493048619440928a871c2e3854705845d23850336108803925e6033206dc75b1dfa42e206ac0090bb6124c25b8543024a060425182a301d9033608785de818b1e8409281291d022a1c5f08c110bb222b447f9241183a1f142da940e818300242ed8493096e150c25182a30eea086205bc7cd1e8502ce05981ff001202dc24984b9037d02de0048f93001212e497a8fb08167391c0048125015e3e6c00140af80b61582053c0c101aa1612048c4650005020622785c3008b035c263403d898a2c1a00ac493042e1612009c6d50d8213ba001c00300110016a3581151d6d000e01e8d9b000a36b40098da7092200546d48d151a3202040228dab066a219c0038da525f236bc329800327224b5c6ce403d807a053c0098da70102057c0ac8d9f0122367201ec0051b5a004c6d380151b5236ac006c03d2459000e0028dad1b420aa400a8da9094214f46d583650c0e041c89088c9001a000c4134087a2f20b341658178810714f41104081802602040a58015000a36b468d8da91b46194c29e84a105ae3fa40ea821f119601fc6cf8ed31b3a08940578d9a810300146d68daf11be001402c8d9f059223dc1ae8013002a36a46d38da30eb221141fe8161048a227202cc2c911ee12b497c82cb011e0694758866306e9004e02c808101063e3c00a80051b5a36a46d78d9d091e0b5c250807f0a82004c4244083810201640028d9f0106170c2f38235016636b46d78db11b46123c16b878d0ce9020e0408059002a020c6d48493008a160c3a680871b3a51e46cd8d9f008a048408485cd09c229fa043c07f0a8200146d68daf091e0b5c9c5408380b2020429d85491b3a02cc03f80051b5a36bc6d5848f05ae128413940819f4e016624984ad002a020c2f481bf010617a402c8493008a005404392991b3a36bc0408da8810f36bc00a8da90ef6020c2bf85e900b2124c0408d9d243e029c68d80868107016424984ad008a001468d80830b0e44542c2877b05362a3c05980b71b5e02f40408d9c816f3f5c1d8907c816700546d44083802a36a40bb817d1b3a016424984ad002a02040df8dae8103367c0028dad1b36123c3764059892612b4022801502fe08bc04180590bd24e8488a858500d2020438c87150d6234a49778d211a464ffc69540818a8a1dec54783c323120464088808080b30114041817f275e124c25680151b3e367403f80b31a3636a46d885410b9e02dc06680db0b16406c062930f231236841828a8f00b20b246d784a103f5031602984ad002a031206dc0151b52345c68d84930ae604b47dc8daf038e12840fd8da0819b367c9d78d9d008a020c05980151b5236c42e78d1b016e014c0bf8493095a161c88a85850ef62a3c1e19189018b466404540819fca02041d881ac816f00546d48da50936123c9f184f905ca41ec451865310d236bc76881c88107179c8c040818a8a2a3c7f28faa808b036c6d780151b52020c43980451b4a423c6d540458106221c06d8daf002a36a425080051b5a194c68b8009091e4e446ce804528ba467c30f84cd0a0e4a9418d832b010101160048045000a36b424780151b52036c6d7865301064e446ce8f8f1b3e) (ReplayFast.packedGroup 6 0x124c121866501de03742ed826d015e03b4071825f0119038e6a08d591ac20bcc6a940dd814e003c2a18493048602bc092822f062a03bc3328fb903e2060435c84930486150c2ed826d062a0f1485c80ef01ba1db410984fd01c62a1c15a842281c700e417f80e281bb150c11784931f7203bc18a85db04da0d341ab87250426036c27284fd232e2a1c15a80dc814f003c05380ae81bb12c49cc845f16d1029e09280bb0926090c2ed854301ba014c0be8297014d037625885f4815f150c117804705f2124c2ed81bd0bea0ac4121826d01221a8410680dd006a02bc08d80a70042045206ec4930486176c0928181054603541ce40af85f2124c12185f5012201a42a185db04da011c11782b1011606f401a807103b63d0c15382970bbe0d5c013903d01c5003e0078125004a02bc075841b045e03dc20a834f068e04940c28fdf02421adc06e8039150e0ad429640dd81c2037459e8701058e468c543852c815f04941178047024200d41588f9f082a0d3c038400f801e02bc0238303021a0bec09043038502381a17dc047006a04ac117808b031604941408e191aca0bea086c04705023932057c125030a3f7c05783031c5e38441fe810d147d0c0e0078125013238346fb8e1901e21d640b6c6b31c2d02be092818506ba02bc0de8abb069602647068df702da03c2057c125015d003e092800f032503ae1a88aba801f04940c28fdf001e03ac70b8e0d092a137433082690d6e106c70d875507fe2bdc0ca8af081d702640078121045e011c01a808b0256062c0758d5d1c0a0bee144844f03a503ae11780470116062c3488125030a3f7c24a86b7038608d420d821f28462bd40d686210375003e09081251fbe0494117800f1c1a37dc29f84dd0905003e32980eb1a8635046fd800f0a7e127487a8e2d01220a22075c5d309ba03aa17cc0d7008e023217bc047006a15ec046428b898a0a26023803501160234139c075157e000a0e1c0910385080e06b82730d66080a02dc05b051501ce02d8288800701cc001407580ea000a038c071000501e603c8002823b047400141138226000a08dc11b00050a0e141800280df01bc001406d80da000a08bc117000500d601a8002806f00dc0014047808e000a17ad0af08b105e618e8178810b3bec04240678922019a0e3c579038d051e2e58146857f11441e44239845e08e20f8c5db03e108a68c182be812b02540c44213845e084a097c277025d034624880d08037028400d416382c6135a0fdc71303f5070624981c082db1d340b640098452002206fc47f01bd0136117804c841b08bc10642f184fa236a175c68105d506562bb819485df124c251427b845e0e22137c05104dd01ce023807280eb011c03a4071808e01c2136c22f1ef1098e1488d8a84c30a446c2424780a608a422642379c2e0aa470540c18eea074406090b909aa40f4130421b852e009a0fec05301ae07f2101c169031e014c15c8547089a0b441b041fd8566113426082b92901027e24781fc80af035c02b86690e8609a200dc01b013e0b2a0b1c2030099054e0a98162840b39e4925808e837312841314153837208bc0bf8299011d052603e816882334f0c1028209035e0464486825f00a208c2043c4950cc209a202cc15300b2011c01a812b05a638ec0a4848d089e38fc83184dd10da223414092cb1c8639149a486b71c81016600180590132383a02cc1531c76000c02c86b71c8a4f8c26e914f10da22349658e3e80b34f8c72081531a8a0b4c9a48e43010e01620a9c21b02a6383c0a6827b08cd054e01980990006011ca118e3f02a6390415493e90502390a0a9c2d31a8a02640018e3f0c1209dca1182470316035c02382b104da134c35b8dfd1c8a1c7c20185d70886193c26d88c3104207ac0a78153048a08dc716427b84f617a40ed90991e21030e13e80c28087010c1dc42eb8bf21d6a07fc5430619002607f8008828f051c004405780ae002206fc0df001102b60568008809b0134004425b84b60022134c269001105e60bc8008810f021c004414d829a002202cc0590011090e1218008833f067c00442e98a1a002213ac275001101f603e800885cb0bbc0044095812a002216bd2f900110b4e37c800885a31b7400442cda0fa0022165c3dd00110b267eb8008816302c4004423f847e002207bc0f700110b167638008858346ec00442bd9f1e002207ac0f500110acea2e8008856351ac004416b82d600220dec1bd00110ab64668008854f42fc00441498292002214fd39d00110a768cf800885234bbc00442819f26002213fd059001106de0db800884f74b9c0044279a5ea0022139c789001109b67cc800884c7482c0044261a22e002212fcfe50011097642d800884a3237c0044247a02a0022046c08d001101460288008809f013c00442458582002211dc2c50011011e0238008811f023c004408b81160022118ceb7001106e60dc8008834b069400441ab835600220dac1b5001106be0d78008845f12dc004422989660022029c05300110896526806114cd088613e912725c107fe2748008826304c40ff82211751047e004811f0a19088e5dd851b1769088628a8bb08287050c1108a990f6629c2110c7a50f5a29ba10fc26d0011030e06192e084332ecc5e385931771083e1078a5514960e14524421780123d240de9278841f)) (q (ReplayFast.packedGroup 6 0x17a41018169273201cc2438547057207f430f841f227e310c16892d1038e2edc15284db002604641fd82e1106620c44348887085611a410e401980a60b1400886910291004603382d700ce006403e8e3b0d66391c1d4801080cf0064726806700fb12c40a64067803239342498e5501ae014c158819b031e06ac0be80531cb609f42f484931aca019c6f984e100fa187c12381fd057219840548e5f0c0a00ea03ec46105e20f9c72f82031c51019e6b2806904be014406b82b10bd2124c0bd890d02323d9c777834f068e398c05480e10b9606542044019805e006416b8e551cb61184148818f035601a40be825f00a2062c02982c51c0e4bac6f980d70562155c03e8083010e056c0bc8e368033155c00c83b3229e1374071886f10da1acc2df8ed300ce1ad472b40199c86453c26e886d0d663b4c72086b50031025e017845f0ba2158a033ce5301a2019c29d853f054a09440ff914d1c01015602a8e0f08aa031c04b8e170166386470780d71c2a056411086030cc20abc9f886d6812f027c70980551c1e06fc0638e1900aa383c22a93491c16194c247866b013e384c24d803f092613e404b81871bee136c2708de3007251e47ea90bb02ea02842f38c0501c9031e04f80b30926037c0ff40b3813e384c02a81bf1c1d015616b8e191c2a11840598495013e384c06b86b709ae386c2e5878d0e3e064402a40b380a6385c059823f0cca3854178861f03f902ce70c8e151c2e194c2478053013e384c23093c105e60bc476c82371c1a187c433886d0422091c9c8888d09ea3d7c6fb8695243e378c09691ff1c21027e017812508be02cc70c8e1501d610cc076809f1c2e08dc98b409f88be02cc075817d031e10cc0928e191c2a039c0078d3b037a01a412f80ed1c2e031c05b809f05e204843a687510c3e469498e8e1b048e3b841a785e1262503b6092824101de3842075c1251c2a38640078e0f096205640d482210bea048418080391c2e180c1f040b38b1e039c059914f10da3b4c26e81251bee14fc35a8e1b01a205b2063c1250b1e031c70840e784b6003a028c051048a08c205ac0f7082609fa01dc46104fa3b6443787e90c9e1c6c438807b0b7e0bc430f80e7005e035c2478069016a041407a803b00c6185c159803f0e9a027c72140b585e2187c073806908c209f476c886f0fd2193c38d80d7058206ac05a861681cf09140ed821504dd02d676c886f0b7e123c3a685fb050a027c33786710ca20a9415482a1042238a201dc4c500d2035c08280f500c600ec01f823101160b4c122861709621d349f381fc80ff00bc33584c50d7201a4329849301ae123c3028d550132385409282bd017a39447018e33094201fc2a092e30556222488d87ff10ce20443a690e309b6447412c814f1bde3dc482a809d070a062c05a81050581016e0ed805a81c7393472a83b31c85036601b80d881bb1aa40cd40d9823a02c205dc11b01630a0c0384005808e046c00240ad81ae14fc0e98155031643d4023808a815309a404380b0814f13149ff404185da13ac06b8121008207840f181dd0132011c0488f6505d251a40538a7f14d2103c2f74041a8d24ee4090806b05da13ac05480870aa201047098e0b03ae09dc2628ba8815302a405d8133025a293a054c27901ae024417480a700e200dc7408129199e059473f84f91cf9029e1ac8351098a2edc16f8c890c7a07546434041862a0c7402091dd0769012e02380d701160be417680a7006e01d47dd804b015a0a3c14980270152050426080e6815b3e84053ca87056a2a9c16f8ac0809f035c2694015802a1524249826905f21a8417580a6802b1524249826905f2005435086b90f9e029a00ac00f009e00542f38199001e013c05680a681631a8435c401585f21524249826905261524249826901ae011c04581b505f202c401b8297004e0c2c09b801481632a1c53c940e815b035c24981270e9a15241348651008e022c0da81a505f2106c0fb878111ba1af436286ff0de6097c1498297015a2afc12480b106fa04dc2bf802700da0112058ca871bce38d470e84e104cd02b61ad82c305062a1a053c00f009e1524249826901ae011c04582f905260a5c35c85e7008a065c2c4903d0b66009c01b806d150e29e45308c110a36302a046c0910539013e24980d7008e022c0da81c30a15003e007804f008e0422027c00f02fe003c0888125009e0424081815306e600ec245810f09ea026470c8e0f020e06c2027c0ad001f049402781851fbe003c1178121011a011c045818b009202c414080a6816300d4023812b05122b94057c45105a5029e2278091035a06ec10f8aeb0c42393470c81d31c0d01261178047006a04ac17c8eb1208a1b1c3688049051212fc048811f04f502360278099024a38447068df701e21d541ea8e1b00cb1adc70b404f815e026424982430aae163c33080c6801f003c2a181250926176c121826d014e0234027831b06460c9c195850309fe03ec0588239041a051463e829704260194013876d0302036485c40a7801e150c2ed826d0926090c09280a701c6037485c40e38a86176c2c680eb0f79029e00785430bb616340538493045e3b7c07180eb0f7e07da075c4930486150c2ed858d0e8206343b8839c81c7176c76f84930486150c136812501bb0bbc0c08069078902360078543045e) (ReplayFast.packedGroup 6 0x67203bc047011600dc108802703b2006c05882830b66095a033c0370161018e02385e70502013c35c4057806a01c2027c053008e1acc24b80d70d6e0be40e1808b0562015c0e0801300c61314027941f033a000c03c803726cd018e35980d70d6e014c24b81c3008e022c02b81c100260ac4031804f283e06743978ede80c7014c24b81c3008e035c04580570d6e1acc0e0821f002605840b19283010e15242bb82cb047a073a02bc0d70e32522c07f811f099a067a029c0130087026402a403f81ee1072017c06901ae0ac495e808a803303dc9064013802217a40a6844f005e011c06b808b0356004c00c8117006a05eca0a82091eee01c40ed909900d20ac41a7827f1aaa1b2435e861304e20fec17c82b7024a2f5c26d8211004e032c12782a51aba123c302842910de20d41704019805e0be409e8011057a00bc00980bd0032035c023808b03560ac40348a8700a200fa00cc011029a00bc00980bd01ae011c04581ab0122049417482b10bd20af40348051003200fe06c8037042209fc9b18026803304a415a8a791822302c77f850f0a36306c600923114c1004e06b802f008e022c0928011029a024417482f90bd21adc009806f1dd6021c2a28019007e11bc0e382088033035c017804705620be400885e90d66004c35b814d00de076c138812501220ba424980dd011601a40bd820921320d3c23782110126206c3018d5100320ab46cb843104c500666b293ff05a5004e0178013006a045c0384013802200bc00c80870a8a01442f486b30d6e035c092814d01220ba402382b109260be406e808b00d200fc8398013002e0a3c038811d03da07cc902844106fa09846c386851c61004e04380d7005e011c15880110bd2151401f9073057a022c0d583490032151c33086b30d6e053404881d5024a0ba424982f901ba009c03692d10d0e1a2c02980431cba004c098404381ae00bc023808b002217a40438547057a19842a2803f25a21a2c092814d01220ac424982f901ba0ba40ea86b70d66006483981ab0692009c036868700a6161c0f78043039e050c18f805707220ffc293851b1905015e718806704ee3872029c57925060c4402980571c62018c033ce9927fe3a52031c5cb02e21c7c2648d0280af015c38f83e9154a18e463883831891015e72885cb070213e471f40539cae38e472e8013041e08641f48635044500fea2a92d90499006606b82af04221b5c8f380d2802709dc7154011824a035c00884950d6e02ac017804701160b140e1818b05d21acc00c8e5b284638fc2cb8e511cba029c0094019802200bc35980190296393200cc45d002200bc0928047058a035c24a86b703861acc045818b00321744029803109b2109c0a38ded007e3802018c4dd00ae00c46f682bf1bd1015e041861b06bd014e09280110d6e00bc24a81c301ae02ac3598117006a01c40ed8013024a011c06b808b0316006438f85d100a6390c0d18e3c80a7137424680d7008e022c0c582b1024a01a40298d511caa09fc05c80d91c45014e1c6807705b1006672b8e631c8a0e34820908e802300640e6812500d2035c72580111ab6394c6ab8d5d091a011c2e282b101160b140c58e05270a37c401a8117002601c404881db1cb2390413f800701b23af4713403fa5d602049c240198032073403480d7007e004402382f901b2022c0d5828104be35946aa800105a500fe00c81cd007e014c00880190a7a171433580d7008e022c162818b00ce389419a8867110a0e3402b842700c602440dc4067803200347124053803200fc26e90f110da3b4c9168867110a014c2ae866b039a035c008804701160e3c031c057084e0b5c26c405780d2035c0238035022e004c15880710122076c143817908ed00fe26e812500d2035c01f860b055243c42ae886f10ce16fc75c902f1cae17b4029802f008e0be4045818b00ae018c01a8117002601c4227809104e2076c143909926860ba418e83570686082c3158ede80c704f47394057a0723802029c1cd058a0044023403f824a388a017c1cd002100660e6801102960432009c035022e000a008c055013e00443488013043e035c00c84950d6e015c017846109620ba401f8e3d038a391201fc0c325be1c7c72b402f8032021c29d8055013e004435b80131ca238fc1158e5c8033027c02a80130032394471f84b1076605347244019813e015403382b7005e0044009846104fa014c7208019007e030c970846d10ea21f4434807b085614ac031405388c200bc9a483f52782014c70f829f0c31019e008801301ae023c0d284b1029a01f4029806680fb392c72083b31ca5014e348802f091e194c1fa8ed91c7a37f40d38866807708ec0d7808e803339040b38e588027004c0c781ab00a60b1406b82b102fa0a44017806908be006401d8e4b1ca638142e280832616056c6f8805104be05e471a403b8032004c02982c500221a44033803b0d71019e329848f1c9239447019395229d00ee2f6829105e2181430f803b0566130402b401988be004c0c7818b00a60b1406b82b1052200443488069092605342f4819b017a1ae402880b500ce01f4329807f003200eca5b407d805e394c7028e351be21384085809d02ae04d4a30406782f6046200cc691005e01fc3f3401382fa0adc02982c5031e0a440088691005e01a435b845f0032))) (q (q (ReplayFast.packedGroup 6 0x13e12e8275009d010602680230082018c021806901ae1e84049871500c1024e17c813d0f42007c06b80470116020c0e785a70125007e01a801e81270be4047c4c3052609a2042c00b0d7a1b1c3bf40838f420e1a022cf7b0089018e02080d70036010c17b405f80be0be2020c04101ae1e8403d8205108600a2020c00b0f4202041e3806300fa002c27587a1010632346428af10f5201046444083801613ac3d080830f5a1ed46708b1100833d543958eeb0081020e3d08cd90f56335477582df1751020600584eb0f4201ec2f7807d0102020c66c87a719ad020e3d687b319c502066468c8b0f4a321203ec00b1ec901ee005812080ef002c3d081cf00c704842f7404d8016008c06b87a12446106c01f8019077a0d4c1a8804d00ee17bc20280630083002c021804100f101de00581210f42035c00c803f06a2018e021805680b7002c03480d7080a048426281770511013600580d7007e0d4420d83a301ee2ba4911805b0242002c0708ee90052013202dc0d708360e8c01482048047002c06b87a10046004c02e82b10086016c01f801906a60d4403c8071006a048402085ef00c6072426080aa80c744a40a88ace80b7002c009804301ae017411880690f42016c38a805f0242018603184c10511017e06b87a10d52081202dc00b0026008c3d0805f0016008c5f98061159e004c02180d700ba022c3d0810900b63f7c60b85ab181e01dc16f8b77098a01ec28e8bfa80ef1e8447d8f2307a5018600580230026010c06b805d011601a43d080610242016c60b85ab181e01dc47d8713051501de021803500ee29940388eeb0a42308a03bc7d10fe2308c2898c0680c3002c00980230f42017e02d85ef182d016e5f987b3184a2fcc3da82df1846404c5bb40238016004400580d700ba022c11880230f4200fc1a88019047a016c07b878b008601e403884c5098200d40548041024203f41bf405d8086011a02dc0d7004603dc03487a10e260d4c01f805104fd008e3d0802300c23bac48280770f5601745fc807b00b6017c1aa8a6280f7002c2618f291dd6306c5fc806901ae011c17c808b0152169c03d8abf0e2e355431b8c1e80f7002c02381db05f202a424380d70116000c00b8037050e0c6c150801101e501de01187a100c23bac5f78be500d2035c22f85330a3a011c17c8a5917ce022c38c8abe80c31e84262805d17d21ea43d28bef1e7a2fc202ec7a70f5a1eac60a90131825008e3c587a10046131402e87ad010901763d08be90f521e945f7924f17e1008e02e80230f4e1eb43d582df16de2dcc3e88b748047002c06b805d0f161e845b38be500c2011c03a808b006a00dc090802317de1ea477d81f50bdd008e00580d717ca0184023808b05f203d43c580690f4207ec18f825304d62f645f6863f00ee2fa402287a5092a033c113878529120ddc0118bea80ef07d49f6405d80f201dc02e82df044901de523805f16d1019e055806381ae058c3ca81f90d5216c4047405981ae12543598162803b0b2400e8280805300a4140404f8016049404a4029803a0b32012c0591c3d002e02980130015007e7718eeb00e100561328363280d002e023804f00c6035c03480510116002c00f80150a8609b4153806714f10056005804701ae022c0278015059601fc53c40158926013c02382810d72074417c80d70029007e02380d70562022c031801f004a507a00fc493008a01b4027804705021ae406b808b00a20be403482430a8609b40a982a7052e046c01380c101a9002e02780630926011c14086b901ae022c02882f900d2007c121854304da054c15382930532002c08d82e30696035451e83ca8017013c0318493008a007c121866701b60be414c8293008e035c045854304da014403482a7037a002c14086b901220ac40338029150e28f4114840f042e0f2c91a8a6d15fd00a660881e714c1007e0278493008e0a0435c82f901ae007c0e8801585360a6485d8014804b0be406b849305360a6485d82970a923ee4031804501220ba4027804705021ae4045805100d20cbc036807b00ed007e0318493008a024406b82e90016011c158808b05f2013c165941f01f201f400f802518223394546829303ba14541348b170af2334a012ca6d03c6079c0128a610776291200fc2f9008e035c045819d00c6124c02282cb00fe4d9c02782b1283e03e403e809105d2007ca3882db17662ee428c8bc4803f018c2498047008a035c04582cb00fe0ac4a0f82f9033a4d9c04882e905b604c2005c04f00c6124c0238281008a1ae404882f901ae0ac404580691a76002c00f82e900ee0b2ca0f80f900fa01fc740802880ff00dc0ef407d808e04a4074803700e100a606b80690926013c35c8d3b005201de5ce829b040e1db47db4029a83e00a46728cd30a2a2a32014c0291502146c66740298a4e143c544401f809e124c14086b901ae022c2ab858f048642e416a815305260a643ba82eb03020334062400b809e124c02382811a76002c0a980b68017124c023828100c60114048844f01ae014417c8069009e01dc03e8029003e3a2c0058e8c803f013c11b801f1d1e3a1c0978e82803f136c70c8653003e0fd473e407d80c6124c02380450122075402780d700d20be402880770252428c158808b00f60a5c14d941f033a4d9c038407b804e0764268903d0202) (ReplayFast.packedGroup 6 0x6c01382f900d201441088297003e061409d8269098209cc03a831d050d007e06b8011002e014c023808b039a005400386b5003e003c17c80350036009c14b841f03fa0ba471a821122fa38c40f081e5158a13e4012401f81ae073417b800f00350076034801c802f004404c80d7008e022c00a803505f2005c003806907f61adc0288129003e1af43b7830526d600cc01080c903b21c940144033806a011c01382f7052a0f2a00fc00b002e001c35b812905f204f406b8047002a00d40348011039a007c18d831d02360bf41448057167a0244146817321460b2c2f084c1006a0be40238069041a1b6c051821b061d007e00b80070d6e04a417c805101ae011c0458015006a01a400881cd050e1cb403880750226110400f82cb02e61314019401f80a201a406b804701160be400a8035002e0a1c0388441005e001c35b81290bc2007c019c01103d207849b48d54803f002c003871507f61f8c55e83c70575005e003801500d200e435b91a500a6011c17c80bb02d61af49e340078016000c0088015046a00ec00b806901ae35ac6b38e4f1c56123426e809900660a242278091003e10ac72293f3000e395a01dc0031ad9005e00a8011046a0ca40018011002e3914228801f8016000c00f40178022005c04c808c803f393c0568e08802f005c15980530121005e148801500d2035c21e8053051100560088099003e1adc00881cd002e0cbc00a4017801600440e6807d09d607940f080d7008e022c17c8a430312060c09d813900760f0400b403b802207940f48a7f07f600ec04783ca807700440f281e114860f1c00bc2dd14b500560058011039a01f427581e103d2035c023808b05f2007c03483fb01ea048c55f834b002a2c1c02587d526d5005600580d701ea00440e68123069601a417c804701162afc03d82b1283e01f427581e9002a007c1fd8189027604e409b803b002e01b401e83cb052609a4261812917523104669947f194900f61e382a10faa3ad201dc0d7008e022c17c806904e6009c04885ff05d204a4103828f05ce428c3b240298ede1c1a00ac00b00f6035c023808b05620be400f8069002207341fd803709d607840f2807d005209cc04882e9007603d4a0f8015024607ec037834b007a062409d8139026e00fc01386bf0ede0bd411983ca807b00440f081e9007900fe00580d700f601a401b804701160be4139809105d213ac00881cd031204ec09b836b040100ee005803701ae011c0458069016201c452181db036e060a014c00b00fa13ac38b86bd0d921c4c6aa832f0c262a1454186351501007e005801100a6048400cc00b0006393c6b68df501ae011c04582f900d2395c875844f04e600dc05f40118016004402a800b01ae011c04582f900d234ec7088029003209cc1448e17006e378c70584e30aba007a014c0031c360be40488e151c1e0194011c00b1c22000400fc13d1c31007601a8047017605aa00cc0030d6e386a001c0130086002c0018029003a008c00f82a5092a1984347808706f206f41db87a10082004c03480d7008e0be4045825f1db6169c0e78019007e0d440c1806b00b50076001801d00a600d400580d7008e022c17c801f0052004c03482370f8200ec056844f08a20b4c139403f807e00641a88056807738141548df8803b002c00f8029150e000c00981830242004c06b801d00ba022a00ec7a1003e0a9400e80d7040a008c0148013033a00fc1e9831f00ed000e00f8003054a1e8400e86b88007004c06b805d01160ac4011801f054a1254330868f02a61e84020808701ae05740288029002603cc09d82a12576072c00b86f5083601840e780731d861314001402980160044024803b0052007c152802301ae1e8400e8211009e092c00c81cf09864ad435c403b8052007c15287a100920844923402980b201343d0801f054a08440278051004601a406b805f1f42018c01d806700520b7416d8b970f462e6a033c713069a09fa031c01f054a017c7d0804d0f4208440278f2300c3008c0e784c5008601d202fc04d0f42007c1528211009e007401180d7256e073c35c91cd010e004c02e808b004e169c09f404d8016035c3d08059009a004400c404d8016035c3d0801f054a3e841a3804c80b3014c01b404f803a010486e91fc809b004401f4049808600da011c00b0046084400f82a5002601a406b87a100ba010c045803700fe012439f83ad1e7e093a024c00b042247341508785010a0bac17240238016007c152801d00261d3401180870a760124019804d03263932026c49509ba174404b885d0386508a024c00b1c1638842eb8403091a13742b2889d0bee3892011c00b003e0a9400e80130e9a1e84543809b010a08dc3e0802309ba01247138e29009a29e4116404d8016053c0af81551bca37e41b6914906d21bfc24382ce8093100c028801f00d2035c01980990552011c045818b0092053c0af81551be2381401a80a1287206da024c4dd091a175c235889d1132227c449886b10421eec215853303d5010606b8066803f002c008801e8053073c26280d7005205bc023807903ea022a014c2df073e2f2a011c00b1029007e02680230f42010401480490086002c3d085ef00be020400f81ce8093002c79840298f42013c021807b003e012401486b901ae011c04587a100b2021c2d38083039d)) (q (ReplayFast.packedGroup 4 0x5e0098011009a00c2004c003002a014c0238041004232943ef82e3195201e453981db069e14840178ca2800f018c029801700a204f422780130016010403e845d08a20b4c00c8079000e013401f8009160d001e00a801300860d3c6f780071c2900262288017089e004c00880091bfa383c0448de8803300540318041089e0b8c02d803d0a3a00cc02a81a10565005e029844f015e017a008c04700a6013c1408028801f1adc001c013001e0044001400f80c6014c007801700760072008c0530031003e0298013001e004401a8003003301ec00c401180c60054029803b00c1003e0318053012204f4012800f003e00ac008406583160052024c04700910056023801480c7014c17c404780a6011a030c06904e5017e06b80690511006e06b801a8017002c0eb405d801606b202dc06903f5016600581ba805b035c0ae4007800e00b202ac0d705d1013e005814a809b002c035404b80162af2024c0d70561010e03481b68083002c275403f8016060a001c0031c3500f60038c888073001c6424033800e320a014c00b1c99009600580031c9d00860038c74803f000c7224017800638aa00ac0d7011500460018e62801f000c72e400780220ff40034005806a044c0024007800e1adc005801500a600d40238011039a035c00b808b001e) (q (ReplayFast.packedGroup 3 0x6023805300ca018c008800502120494227809100ba01640118001015a381a003c6b5000500160028047000e0a0472a4007801e018c00a8053000a35447298011000e018402f80371bda06cc7114007801e014c0028e530022024471e80011ca10016023806300a6019400780490022004c0038009006a006c01382650016024400b800500ae006402e8e3f1c8200b40068f4322dd0066032838d1146229443488772856095200bc00f00221c246ae82d31a2602946aa400b80c6014c00a801109ba018438c82d30096463a004c053002a001c009800b008201f4004809100aa005c0168207098a00e41718f7717ad) (ReplayFast.packedGroup 1 0x298005000200d403d4001808e003c0028003089e001c0088109024a000470b80ad1c09000e001806300a600542f0804500c1)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok30076 : (runProg 6 (evenMask 217) (s30076,get4 s30076 0) p30076).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012556.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H3_R1_H4_R1_H3_R1_H3_R1_H3_R1_H2_R1.H1 := by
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
  have Z4 := (m.upC 0 0 [1, 4] (by decide))
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z358 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z361 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z370 := (m.upC 7 0 [3, 15, 23] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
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
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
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
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z578 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z583 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z672 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z674 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z675 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z684 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z687 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z726 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z728 := (m.upC 14 0 [15, 12, 46] (by decide))
  have Z733 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z737 := (m.upC 14 0 [12, 10, 46] (by decide))
  have Z738 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z742 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z744 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z754 := (m.upC 14 1 [15, 12, 46] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z759 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z760 := (m.upC 14 1 [15, 30, 46] (by decide))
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
  have Z777 := (m.sepC 15 (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z779 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z788 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z800 := (m.lowC 15 0 [14, 13, 11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z830 := (m.sepC 16 (by decide))
  have Z852 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z859 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z862 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z868 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z887 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z911 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z913 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z914 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z916 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z918 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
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
  have Z951 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z964 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z973 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z977 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z996 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1007 := (m.upC 19 0 [23, 27, 51] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1069 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1072 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1079 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1081 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1089 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1092 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1106 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1110 := (m.upC 21 0 [23, 29, 53] (by decide))
  have Z1126 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1130 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1156 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1174 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1188 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1189 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1202 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1204 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1207 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1213 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1223 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1258 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1269 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1284 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1295 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1296 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1324 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1331 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1352 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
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
  have Z1388 := (m.upC 26 1 [30, 10] (by decide))
  have Z1389 := (m.upC 26 1 [30, 58] (by decide))
  have Z1390 := (m.upC 26 1 [18, 10] (by decide))
  have Z1391 := (m.upC 26 1 [18, 58] (by decide))
  have Z1392 := (m.upC 26 1 [10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [27, 24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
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
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1483 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1488 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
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
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1636 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
  have Z1875 := (m.upC 36 0 [37, 44] (by decide))
  have Z1876 := (m.upC 36 0 [37, 52] (by decide))
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
  have Z1885 := (m.upC 36 0 [44, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1890 := (m.upC 36 1 [37, 32] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
  have Z1894 := (m.upC 36 1 [38, 32] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1896 := (m.upC 36 1 [38, 52] (by decide))
  have Z1898 := (m.upC 36 1 [32, 44] (by decide))
  have Z1899 := (m.upC 36 1 [32, 52] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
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
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2130 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2162 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2171 := (m.upC 42 0 [43, 40, 46] (by decide))
  have Z2175 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2209 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2225 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2232 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2234 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2237 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2244 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2245 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2249 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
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
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2347 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2350 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2352 := (m.lowC 45 0 [44, 47, 41, 61, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2355 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2403 := (m.lowC 46 0 [47, 44, 42, 38, 62] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2407 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2426 := (m.upC 46 1 [42, 38, 14] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2431 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2436 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2438 := (m.upC 47 0 [46, 45, 63] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2441 := (m.upC 47 0 [46, 43, 63] (by decide))
  have Z2442 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2445 := (m.upC 47 0 [46, 63, 15] (by decide))
  have Z2447 := (m.upC 47 0 [45, 43, 63] (by decide))
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2451 := (m.upC 47 0 [45, 63, 15] (by decide))
  have Z2454 := (m.upC 47 0 [43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2503 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2585 := (m.upC 49 1 [53, 57, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2601 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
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
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2714 := (m.upC 52 0 [54, 60, 36] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2734 := (m.upC 52 1 [53, 60, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2740 := (m.upC 52 1 [54, 60, 36] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2746 := (m.upC 52 1 [60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [52, 55, 49] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2831 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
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
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2954 := (m.upC 57 0 [56, 49, 41] (by decide))
  have Z2955 := (m.upC 57 0 [56, 49, 25] (by decide))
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
  have Z2999 := (m.sepC 58 (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3066 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3069 := (m.upC 59 0 [63, 51, 43] (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3091 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3142 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3174 := (m.upC 61 0 [63, 45, 29] (by decide))
  have Z3175 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3187 := (m.upC 61 1 [60, 63, 45] (by decide))
  have Z3188 := (m.upC 61 1 [60, 63, 29] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3194 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3196 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3203 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3219 := (m.upC 62 0 [63, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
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
  have Z3288 := (m.lowC 63 0 [62, 61, 55, 47, 31] (by decide))
  have Z3289 := (m.lowC 63 0 [62, 59, 55, 47, 31] (by decide))
  have Z3290 := (m.lowC 63 0 [61, 59, 55, 47, 31] (by decide))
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
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3483 := (m.bitC 16 3 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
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
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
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
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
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
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3888 := (m.bitC 63 1 (by decide))
  have Z3890 := (m.bitC 63 3 (by decide))
  have Z3891 := (m.bitC 63 4 (by decide))
  have Z3922 := (m.poolC true [25] [4, 32] 0 1 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4060 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4064 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4068 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4072 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4076 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4088 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4096 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4100 := (m.poolC true [11, 49] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 50] [32] 0 1 (by decide))
  have Z4112 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4128 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4140 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4144 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4156 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4160 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4164 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 49] [32] 0 1 (by decide))
  have Z4172 := (m.poolC true [13, 50] [32] 0 1 (by decide))
  have Z4180 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4192 := (m.poolC true [14, 19] [32] 0 1 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4204 := (m.poolC true [14, 25] [32] 0 1 (by decide))
  have Z4208 := (m.poolC true [14, 28] [32] 0 1 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4220 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [14, 42] [32] 0 1 (by decide))
  have Z4228 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [14, 49] [32] 0 1 (by decide))
  have Z4236 := (m.poolC true [14, 50] [32] 0 1 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4260 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4264 := (m.poolC true [19, 25] [32] 0 1 (by decide))
  have Z4268 := (m.poolC true [19, 28] [32] 0 1 (by decide))
  have Z4272 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4280 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4284 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4288 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4292 := (m.poolC true [19, 49] [32] 0 1 (by decide))
  have Z4296 := (m.poolC true [19, 50] [32] 0 1 (by decide))
  have Z4304 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4320 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4324 := (m.poolC true [21, 28] [32] 0 1 (by decide))
  have Z4328 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4336 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4340 := (m.poolC true [21, 42] [32] 0 1 (by decide))
  have Z4344 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4348 := (m.poolC true [21, 49] [32] 0 1 (by decide))
  have Z4352 := (m.poolC true [21, 50] [32] 0 1 (by decide))
  have Z4360 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4376 := (m.poolC true [22, 28] [32] 0 1 (by decide))
  have Z4380 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4388 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4392 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4396 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4400 := (m.poolC true [22, 49] [32] 0 1 (by decide))
  have Z4404 := (m.poolC true [22, 50] [32] 0 1 (by decide))
  have Z4412 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4420 := (m.poolC true [22, 62] [32] 0 1 (by decide))
  have Z4424 := (m.poolC true [25, 28] [32] 0 1 (by decide))
  have Z4428 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4432 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4436 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4440 := (m.poolC true [25, 42] [32] 0 1 (by decide))
  have Z4444 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4448 := (m.poolC true [25, 49] [32] 0 1 (by decide))
  have Z4452 := (m.poolC true [25, 50] [32] 0 1 (by decide))
  have Z4460 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4472 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4476 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4480 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4484 := (m.poolC true [28, 42] [32] 0 1 (by decide))
  have Z4488 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [28, 49] [32] 0 1 (by decide))
  have Z4496 := (m.poolC true [28, 50] [32] 0 1 (by decide))
  have Z4504 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [28, 62] [32] 0 1 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4520 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4524 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4528 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4532 := (m.poolC true [31, 49] [32] 0 1 (by decide))
  have Z4536 := (m.poolC true [31, 50] [32] 0 1 (by decide))
  have Z4544 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4548 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4552 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4556 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4560 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4564 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 49] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [35, 50] [32] 0 1 (by decide))
  have Z4580 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4597 := (m.poolC true [41, 49] [4] 0 0 (by decide))
  have Z4600 := (m.poolC true [41, 49] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [41, 50] [32] 0 1 (by decide))
  have Z4612 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4621 := (m.poolC true [42, 47] [4] 0 0 (by decide))
  have Z4624 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [42, 49] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [42, 50] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [42, 62] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [47, 49] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [47, 50] [32] 0 1 (by decide))
  have Z4664 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [49, 59] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [49, 61] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [49, 62] [32] 0 1 (by decide))
  have Z4700 := (m.poolC true [50, 59] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [50, 61] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [50, 62] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 42, 49] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 49, 61] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 49] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 28, 50] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 49, 61] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 50, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 28, 41] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 35, 49] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [14, 41, 42] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 41, 49] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 47, 49] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [14, 49, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 28] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [19, 22, 49] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 50] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 28, 49] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [19, 42, 49] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [19, 42, 50] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 47, 50] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 49, 62] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 50] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 49, 50] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [22, 50, 59] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [25, 49, 61] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [28, 49, 61] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 49, 61] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [35, 42, 50] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 50, 61] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [41, 49, 61] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 61] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 61] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 59, 61] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 61, 62] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5878 := (m.poolC false [5] [24, 58] 0 1 (by decide))
  have Z5953 := (m.poolC false [3, 5] [24] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [24] 1 0 (by decide))
  have Z5955 := (m.poolC false [3, 5] [58] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [58] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 6] [58] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [24] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [58] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 46] [58] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 51] [24] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 51] [58] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 54] [58] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 63] [58] 0 1 (by decide))
  have Z6029 := (m.poolC false [5, 6] [24] 0 0 (by decide))
  have Z6030 := (m.poolC false [5, 6] [24] 1 0 (by decide))
  have Z6031 := (m.poolC false [5, 6] [58] 0 0 (by decide))
  have Z6032 := (m.poolC false [5, 6] [58] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 12] [24] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 12] [58] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 15] [24] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 15] [58] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [24] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [58] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 29] [24] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 29] [58] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [24] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [58] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 45] [24] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 45] [58] 0 1 (by decide))
  have Z6081 := (m.poolC false [5, 46] [24] 0 0 (by decide))
  have Z6083 := (m.poolC false [5, 46] [58] 0 0 (by decide))
  have Z6084 := (m.poolC false [5, 46] [58] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 51] [24] 1 0 (by decide))
  have Z6088 := (m.poolC false [5, 51] [58] 0 1 (by decide))
  have Z6089 := (m.poolC false [5, 53] [24] 0 0 (by decide))
  have Z6090 := (m.poolC false [5, 53] [24] 1 0 (by decide))
  have Z6091 := (m.poolC false [5, 53] [58] 0 0 (by decide))
  have Z6092 := (m.poolC false [5, 53] [58] 0 1 (by decide))
  have Z6093 := (m.poolC false [5, 54] [24] 0 0 (by decide))
  have Z6094 := (m.poolC false [5, 54] [24] 1 0 (by decide))
  have Z6095 := (m.poolC false [5, 54] [58] 0 0 (by decide))
  have Z6096 := (m.poolC false [5, 54] [58] 0 1 (by decide))
  have Z6097 := (m.poolC false [5, 63] [24] 0 0 (by decide))
  have Z6098 := (m.poolC false [5, 63] [24] 1 0 (by decide))
  have Z6099 := (m.poolC false [5, 63] [58] 0 0 (by decide))
  have Z6100 := (m.poolC false [5, 63] [58] 0 1 (by decide))
  have Z6134 := (m.poolC false [6, 34] [24] 1 0 (by decide))
  have Z6158 := (m.poolC false [6, 53] [24] 1 0 (by decide))
  have Z6162 := (m.poolC false [6, 54] [24] 1 0 (by decide))
  have Z6192 := (m.poolC false [9, 29] [58] 0 1 (by decide))
  have Z6232 := (m.poolC false [9, 63] [58] 0 1 (by decide))
  have Z6306 := (m.poolC false [15, 29] [24] 1 0 (by decide))
  have Z6314 := (m.poolC false [15, 34] [24] 1 0 (by decide))
  have Z6328 := (m.poolC false [15, 45] [58] 0 1 (by decide))
  have Z6338 := (m.poolC false [15, 53] [24] 1 0 (by decide))
  have Z6340 := (m.poolC false [15, 53] [58] 0 1 (by decide))
  have Z6398 := (m.poolC false [17, 63] [24] 1 0 (by decide))
  have Z6500 := (m.poolC false [29, 34] [58] 0 1 (by decide))
  have Z6528 := (m.poolC false [29, 54] [58] 0 1 (by decide))
  have Z6584 := (m.poolC false [34, 46] [58] 0 1 (by decide))
  have Z6600 := (m.poolC false [34, 63] [58] 0 1 (by decide))
  have Z6676 := (m.poolC false [46, 51] [58] 0 1 (by decide))
  have Z6680 := (m.poolC false [46, 53] [58] 0 1 (by decide))
  have Z6684 := (m.poolC false [46, 54] [58] 0 1 (by decide))
  have Z6698 := (m.poolC false [51, 63] [24] 1 0 (by decide))
  have Z6700 := (m.poolC false [51, 63] [58] 0 1 (by decide))
  have Z6712 := (m.poolC false [54, 63] [58] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 46] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 45] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 46] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 45, 54] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 6, 9] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 12] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 45] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 46] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 29] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 12, 53] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 63] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 46] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 29, 34] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 29, 46] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 54] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 45] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 45, 46] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 45, 54] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 45, 63] [] 0 0 (by decide))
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
  have Z7076 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 45, 63] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 15, 45] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 45, 63] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 46, 54] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 29, 45] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [12, 34, 46] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 45, 51] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 46] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 34, 53] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 45, 63] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 53, 54] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 29, 54] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 45, 63] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [29, 45, 46] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [29, 51, 54] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 45, 51] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [45, 46, 51] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [45, 46, 63] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [45, 51, 63] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [46, 51, 54] [] 0 0 (by decide))
  intro h6 h8 h24 h34 h44 h70 h85 h88 h98 h104 h108 h116 h120
  have u6 := negOk (f:=f) (i:=6) (fun eq => h6 ((cell (p:=z) (x:=5) (s:=0) (by decide) (by decide)).mp eq))
  have u8 := posOk (f:=f) (i:=8) ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mpr h8)
  have u24 := posOk (f:=f) (i:=24) ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mpr h24)
  have u34 := posOk (f:=f) (i:=34) ((cell (p:=z) (x:=33) (s:=0) (by decide) (by decide)).mpr h34)
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u70 := negOk (f:=f) (i:=70) (fun eq => h70 ((cell (p:=z) (x:=5) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := posOk (f:=f) (i:=85) ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mpr h85)
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u98 := negOk (f:=f) (i:=98) (fun eq => h98 ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u1 := Z1
  have u65 := Z2
  have u72 := (R u8 Z353 8)
  have u21 := (R u85 Z1042 85)
  have u27 := Z1360
  have u91 := Z1361
  have u37 := Z1871
  have u101 := Z1872
  have u40 := (R u104 Z2011 104)
  have u56 := (R u120 Z2859 120)
  have u57 := Z2912
  have u121 := Z2913
  have u69 := (R u101 (R u85 (R u65 Z239 65) 85) 101)
  have u33 := (R u37 (R u34 (R u1 Z1666 1) 34) 37)
  have good : Claims4 f s30076 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3415,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R Z824 u72 72),Z4592,(R Z824 u72 72),(R Z824 u72 72)⟩,⟨Z1622,Z5475,Z1622,Z1622⟩,⟨Z2537,(R (R Z6927 u6 6) u70 70),Z2537,Z2537⟩⟩,⟨⟨Z300,Z3663,Z300,Z300⟩,⟨Z1018,Z5023,Z1018,Z1018⟩,⟨(R u101 Z1896 101),Z5716,(R u101 Z1896 101),(R u101 Z1896 101)⟩,⟨Z2784,(R Z7407 u116 116),Z2784,Z2784⟩⟩,⟨⟨(R u91 Z558 91),Z3881,(R u91 Z558 91),(R u91 Z558 91)⟩,⟨Z1350,Z5154,Z1350,Z1350⟩,⟨Z2211,Z5850,Z2211,Z2211⟩,(R u121 Z2980 121)⟩,⟨⟨(R Z718 u70 70),Z4292,(R Z718 u70 70),(R Z718 u70 70)⟩,⟨Z1505,Z5335,Z1505,Z1505⟩,⟨Z2374,Z6340,Z2374,Z2374⟩,Z3206⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3475,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z896,Z4656,Z896,Z896⟩,⟨(R u101 (R u65 Z1698 65) 101),Z5506,(R u101 (R u65 Z1698 65) 101),(R u101 (R u65 Z1698 65) 101)⟩,⟨Z2600,(R (R Z6953 u6 6) u70 70),Z2600,Z2600⟩⟩,⟨⟨(R u65 Z437 65),Z3750,(R u65 Z437 65),(R u65 Z437 65)⟩,⟨(R u85 (R Z1093 u69 69) 85),Z5066,(R u85 (R Z1093 u69 69) 85),(R u85 (R Z1093 u69 69) 85)⟩,⟨(R u37 Z1972 37),Z5752,(R u37 Z1972 37),(R u37 Z1972 37)⟩,⟨(R u120 Z2836 120),(R Z7833 u116 116),(R u120 Z2836 120),(R u120 Z2836 120)⟩⟩,⟨⟨(R Z613 u108 108),Z4084,(R Z613 u108 108),(R Z613 u108 108)⟩,⟨(R u91 Z1384 91),Z5178,(R u91 Z1384 91),(R u91 Z1384 91)⟩,⟨(R u44 Z2233 44),Z5996,(R u44 Z2233 44),(R u44 Z2233 44)⟩,(R u44 Z3072 44)⟩,⟨⟨Z749,Z4376,Z749,Z749⟩,⟨Z1527,Z5379,Z1527,Z1527⟩,⟨Z2406,(R (R Z6717 u6 6) u70 70),Z2406,Z2406⟩,Z3264⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3570,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨Z926,Z4911,Z926,Z926⟩,⟨Z1801,Z5618,Z1801,Z1801⟩,⟨Z2661,(R (R Z7006 u6 6) u70 70),Z2661,Z2661⟩⟩,⟨⟨Z486,Z3799,Z486,Z486⟩,⟨(R u85 Z1186 85),Z5091,(R u85 Z1186 85),(R u85 Z1186 85)⟩,⟨(R u120 (R u104 Z2049 104) 120),Z5780,(R u120 (R u104 Z2049 104) 120),(R u120 (R u104 Z2049 104) 120)⟩,(R u121 Z2932 121)⟩,⟨⟨Z657,Z4152,Z657,Z657⟩,⟨(R u27 Z1401 27),Z5219,(R u27 Z1401 27),(R u27 Z1401 27)⟩,⟨(R u37 Z2291 37),(R (R Z6058 u6 6) u70 70),(R u37 Z2291 37),(R u37 Z2291 37)⟩,(R u121 Z3142 121)⟩,⟨⟨Z771,Z4444,Z771,Z771⟩,⟨Z1543,Z5402,Z1543,Z1543⟩,⟨Z2434,Z6855,Z2434,Z2434⟩,Z3293⟩⟩,⟨⟨⟨(R u8 Z160 8),Z3616,(R u8 Z160 8),(R u8 Z160 8)⟩,⟨(R u91 Z970 91),Z4960,(R u91 Z970 91),(R u91 Z970 91)⟩,⟨(R u34 Z1834 34),Z5687,(R u34 Z1834 34),(R u34 Z1834 34)⟩,⟨(R u101 (R u85 Z2736 85) 101),(R (R Z7035 u6 6) u70 70),(R u101 (R u85 Z2736 85) 101),(R u101 (R u85 Z2736 85) 101)⟩⟩,⟨⟨Z508,Z3841,Z508,Z508⟩,⟨(R (R u24 Z1223 24) u56 56),Z5125,(R (R u24 Z1223 24) u56 56),(R (R u24 Z1223 24) u56 56)⟩,⟨(R u44 (R u34 Z2132 34) 44),Z5815,(R u44 (R u34 Z2132 34) 44),(R u44 (R u34 Z2132 34) 44)⟩,(R u57 Z2948 57)⟩,⟨⟨Z687,Z4224,Z687,Z687⟩,⟨Z1470,Z5300,Z1470,Z1470⟩,⟨Z2347,(R (R Z6094 u6 6) u70 70),Z2347,Z2347⟩,Z3186⟩,⟨⟨(R u8 Z791 8),Z4520,(R u8 Z791 8),(R u8 Z791 8)⟩,⟨(R u27 Z1566 27),Z5448,(R u27 Z1566 27),(R u27 Z1566 27)⟩,⟨(R u104 Z2469 104),(R (R Z6901 u6 6) u70 70),(R u104 Z2469 104),(R u104 Z2469 104)⟩,(R u120 Z3310 120)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3441,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R Z829 u72 72),Z4604,(R Z829 u72 72),(R Z829 u72 72)⟩,⟨Z1636,Z5481,Z1636,Z1636⟩,⟨(R u34 Z2557 34),(R (R Z6931 u6 6) u70 70),(R u34 Z2557 34),(R u34 Z2557 34)⟩⟩,⟨⟨(R (R Z347 u69 69) u72 72),Z3670,(R (R Z347 u69 69) u72 72),(R (R Z347 u69 69) u72 72)⟩,⟨(R (R Z1038 u88 88) u116 116),Z5030,(R (R Z1038 u88 88) u116 116),(R (R Z1038 u88 88) u116 116)⟩,⟨(R u101 (R Z1904 u69 69) 101),Z5722,(R u101 (R Z1904 u69 69) 101),(R u101 (R Z1904 u69 69) 101)⟩,⟨(R u120 Z2793 120),Z7478,(R u120 Z2793 120),(R u120 Z2793 120)⟩⟩,⟨⟨(R u44 Z578 44),Z3888,(R u44 Z578 44),(R u44 Z578 44)⟩,⟨Z1354,Z5159,Z1354,Z1354⟩,⟨(R Z2220 u108 108),Z5860,(R Z2220 u108 108),(R Z2220 u108 108)⟩,Z2999⟩,⟨⟨(R Z723 u70 70),Z4312,(R Z723 u70 70),(R Z723 u70 70)⟩,⟨Z1509,Z5349,Z1509,Z1509⟩,⟨Z2379,Z6584,Z2379,Z2379⟩,Z3210⟩⟩,⟨⟨⟨Z35,Z3495,Z35,Z35⟩,⟨Z907,Z4684,Z907,Z907⟩,⟨(R u34 (R Z1733 u33 33) 34),Z5529,(R u34 (R Z1733 u33 33) 34),(R u34 (R Z1733 u33 33) 34)⟩,⟨Z2639,(R (R Z6957 u6 6) u70 70),Z2639,Z2639⟩⟩,⟨⟨Z455,Z3756,Z455,Z455⟩,⟨(R u24 Z1108 24),Z5074,(R u24 Z1108 24),(R u24 Z1108 24)⟩,⟨(R u104 (R u101 Z1986 101) 104),Z5758,(R u104 (R u101 Z1986 101) 104),(R u104 (R u101 Z1986 101) 104)⟩,(R u120 Z2841 120)⟩,⟨⟨(R Z617 u108 108),Z4100,(R Z617 u108 108),(R Z617 u108 108)⟩,⟨(R u91 Z1389 91),Z5185,(R u91 Z1389 91),(R u91 Z1389 91)⟩,⟨(R u44 Z2237 44),Z6024,(R u44 Z2237 44),(R u44 Z2237 44)⟩,(R Z3100 u116 116)⟩,⟨⟨Z754,Z4392,Z754,Z754⟩,⟨Z1531,Z5383,Z1531,Z1531⟩,⟨Z2414,(R (R Z6726 u6 6) u70 70),Z2414,Z2414⟩,Z3270⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3577,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z931,Z4939,Z931,Z931⟩,⟨Z1814,Z5644,Z1814,Z1814⟩,⟨(R Z2668 u56 56),(R (R (R Z7023 u6 6) u70 70) u116 116),(R Z2668 u56 56),(R Z2668 u56 56)⟩⟩,⟨⟨Z492,Z3813,Z492,Z492⟩,⟨(R u85 Z1190 85),Z5097,(R u85 Z1190 85),(R u85 Z1190 85)⟩,⟨(R u57 Z2067 57),Z5787,(R u57 Z2067 57),(R u57 Z2067 57)⟩,(R u121 Z2936 121)⟩,⟨⟨(R Z668 u69 69),Z4168,(R Z668 u69 69),(R Z668 u69 69)⟩,⟨(R u91 Z1422 91),Z5268,(R u91 Z1422 91),(R u91 Z1422 91)⟩,⟨(R u101 Z2311 101),(R (R Z6078 u6 6) u70 70),(R u101 Z2311 101),(R u101 Z2311 101)⟩,(R u121 Z3150 121)⟩,⟨⟨Z775,Z4464,Z775,Z775⟩,⟨Z1547,Z5409,Z1547,Z1547⟩,⟨Z2439,(R (R Z6884 u6 6) u70 70),Z2439,Z2439⟩,(R u120 Z3298 120)⟩⟩,⟨⟨⟨Z177,Z3633,Z177,Z177⟩,⟨(R u91 Z979 91),Z5003,(R u91 Z979 91),(R u91 Z979 91)⟩,⟨(R u37 Z1873 37),Z5692,(R u37 Z1873 37),(R u37 Z1873 37)⟩,⟨(R u101 (R u85 Z2746 85) 101),Z7162,(R u101 (R u85 Z2746 85) 101),(R u101 (R u85 Z2746 85) 101)⟩⟩,⟨⟨Z512,Z3860,Z512,Z512⟩,⟨(R u121 (R u91 Z1284 91) 121),Z5131,(R u121 (R u91 Z1284 91) 121),(R u121 (R u91 Z1284 91) 121)⟩,⟨(R (R Z2164 u98 98) u108 108),Z5820,(R (R Z2164 u98 98) u108 108),(R (R Z2164 u98 98) u108 108)⟩,(R u57 Z2952 57)⟩,⟨⟨(R Z695 u6 6),Z4244,(R Z695 u6 6),(R Z695 u6 6)⟩,⟨(R u85 Z1481 85),Z5317,(R u85 Z1481 85),(R u85 Z1481 85)⟩,⟨Z2352,(R (R Z6098 u6 6) u70 70),Z2352,Z2352⟩,Z3194⟩,⟨⟨(R u8 Z797 8),Z4536,(R u8 Z797 8),(R u8 Z797 8)⟩,⟨(R u91 Z1584 91),Z5457,(R u91 Z1584 91),(R u91 Z1584 91)⟩,⟨(R u104 Z2476 104),(R (R Z6908 u6 6) u70 70),(R u104 Z2476 104),(R u104 Z2476 104)⟩,Z3326⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u33 33),Z3449,(R (R u1 Z18 1) u33 33),(R (R u1 Z18 1) u33 33)⟩,⟨(R u85 (R u65 Z862 65) 85),Z4621,(R u85 (R u65 Z862 65) 85),(R u85 (R u65 Z862 65) 85)⟩,⟨Z1648,Z5488,Z1648,Z1648⟩,⟨Z2585,(R (R Z6940 u6 6) u70 70),Z2585,Z2585⟩⟩,⟨⟨(R Z352 u69 69),Z3727,(R Z352 u69 69),(R Z352 u69 69)⟩,⟨(R u85 Z1070 85),Z5040,(R u85 Z1070 85),(R u85 Z1070 85)⟩,⟨(R u37 Z1913 37),Z5735,(R u37 Z1913 37),(R u37 Z1913 37)⟩,⟨Z2806,Z7520,Z2806,Z2806⟩⟩,⟨⟨Z592,Z4052,Z592,Z592⟩,⟨Z1358,Z5164,Z1358,Z1358⟩,⟨(R u44 Z2225 44),Z5872,(R u44 Z2225 44),(R u44 Z2225 44)⟩,(R u57 (R u27 Z3015 27) 57)⟩,⟨⟨Z733,Z4336,Z733,Z733⟩,⟨Z1513,Z5360,Z1513,Z1513⟩,⟨Z2385,Z6684,Z2385,Z2385⟩,Z3234⟩⟩,⟨⟨⟨(R u34 (R u1 Z44 1) 34),Z3545,(R u34 (R u1 Z44 1) 34),(R u34 (R u1 Z44 1) 34)⟩,⟨Z914,Z4704,Z914,Z914⟩,⟨(R u34 (R Z1737 u33 33) 34),Z5557,(R u34 (R Z1737 u33 33) 34),(R u34 (R Z1737 u33 33) 34)⟩,⟨(R Z2645 u116 116),(R (R Z6987 u6 6) u70 70),(R Z2645 u116 116),(R Z2645 u116 116)⟩⟩,⟨⟨Z475,Z3763,Z475,Z475⟩,⟨(R u85 Z1130 85),Z5081,(R u85 Z1130 85),(R u85 Z1130 85)⟩,⟨(R u101 Z1996 101),Z5763,(R u101 Z1996 101),(R u101 Z1996 101)⟩,Z2858⟩,⟨⟨Z642,Z4120,Z642,Z642⟩,⟨(R u91 Z1393 91),Z5192,(R u91 Z1393 91),(R u91 Z1393 91)⟩,⟨(R u44 Z2242 44),(R (R Z6031 u6 6) u70 70),(R u44 Z2242 44),(R u44 Z2242 44)⟩,Z3105⟩,⟨⟨Z759,Z4412,Z759,Z759⟩,⟨Z1535,Z5390,Z1535,Z1535⟩,⟨Z2424,(R (R Z6730 u6 6) u70 70),Z2424,Z2424⟩,Z3277⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3591,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z935,Z4944,Z935,Z935⟩,⟨(R u44 (R u34 Z1820 34) 44),Z5673,(R u44 (R u34 Z1820 34) 44),(R u44 (R u34 Z1820 34) 44)⟩,⟨Z2700,(R (R (R Z7027 u6 6) u70 70) u116 116),Z2700,Z2700⟩⟩,⟨⟨Z498,Z3820,Z498,Z498⟩,⟨(R u24 Z1202 24),Z5103,(R u24 Z1202 24),(R u24 Z1202 24)⟩,⟨(R u121 Z2100 121),Z5793,(R u121 Z2100 121),(R u121 Z2100 121)⟩,(R u121 Z2940 121)⟩,⟨⟨Z672,Z4188,Z672,Z672⟩,⟨(R u91 Z1426 91),Z5277,(R u91 Z1426 91),(R u91 Z1426 91)⟩,⟨(R u101 Z2320 101),(R (R Z6084 u6 6) u70 70),(R u101 Z2320 101),(R u101 Z2320 101)⟩,Z3172⟩,⟨⟨(R u8 Z779 8),Z4480,(R u8 Z779 8),(R u8 Z779 8)⟩,⟨Z1551,Z5426,Z1551,Z1551⟩,⟨(R u44 Z2447 44),(R (R Z6890 u6 6) u70 70),(R u44 Z2447 44),(R u44 Z2447 44)⟩,Z3302⟩⟩,⟨⟨⟨(R Z188 u72 72),Z3641,(R Z188 u72 72),(R Z188 u72 72)⟩,⟨Z989,Z5011,Z989,Z989⟩,⟨(R u37 Z1885 37),Z5699,(R u37 Z1885 37),(R u37 Z1885 37)⟩,⟨(R Z2775 u56 56),Z7282,(R Z2775 u56 56),(R Z2775 u56 56)⟩⟩,⟨⟨(R u91 Z541 91),Z3866,(R u91 Z541 91),(R u91 Z541 91)⟩,⟨Z1307,Z5139,Z1307,Z1307⟩,⟨(R Z2168 u98 98),Z5831,(R Z2168 u98 98),(R Z2168 u98 98)⟩,(R u57 Z2956 57)⟩,⟨⟨Z701,Z4260,Z701,Z701⟩,⟨(R u85 Z1488 85),Z5321,(R u85 Z1488 85),(R u85 Z1488 85)⟩,⟨Z2356,Z6158,Z2356,Z2356⟩,Z3198⟩,⟨⟨Z807,Z4556,Z807,Z807⟩,⟨(R u91 Z1591 91),Z5462,(R u91 Z1591 91),(R u91 Z1591 91)⟩,⟨(R u57 Z2490 57),(R (R Z6914 u6 6) u70 70),(R u57 Z2490 57),(R u57 Z2490 57)⟩,Z3355⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3464,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u85 (R u65 Z875 65) 85),Z4640,(R u85 (R u65 Z875 65) 85),(R u85 (R u65 Z875 65) 85)⟩,⟨Z1655,Z5494,Z1655,Z1655⟩,⟨(R (R Z2591 u98 98) u116 116),(R (R Z6944 u6 6) u70 70),(R (R Z2591 u98 98) u116 116),(R (R Z2591 u98 98) u116 116)⟩⟩,⟨⟨(R u24 (R u8 Z370 8) 24),Z3745,(R u24 (R u8 Z370 8) 24),(R u24 (R u8 Z370 8) 24)⟩,⟨(R u85 Z1083 85),Z5056,(R u85 Z1083 85),(R u85 Z1083 85)⟩,⟨Z1958,Z5742,Z1958,Z1958⟩,⟨(R Z2830 u56 56),(R Z7728 u116 116),(R Z2830 u56 56),(R Z2830 u56 56)⟩⟩,⟨⟨Z603,Z4068,Z603,Z603⟩,⟨(R u91 Z1380 91),Z5173,(R u91 Z1380 91),(R u91 Z1380 91)⟩,⟨(R u44 Z2229 44),(R (R Z5955 u6 6) u70 70),(R u44 Z2229 44),(R u44 Z2229 44)⟩,(R u121 (R u91 Z3041 91) 121)⟩,⟨⟨Z742,Z4352,Z742,Z742⟩,⟨Z1518,Z5371,Z1518,Z1518⟩,⟨Z2392,(R (R Z6713 u6 6) u70 70),Z2392,Z2392⟩,Z3259⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3564,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z921,Z4732,Z921,Z921⟩,⟨(R Z1787 u33 33),Z5587,(R Z1787 u33 33),(R Z1787 u33 33)⟩,⟨Z2651,(R (R Z6991 u6 6) u70 70),Z2651,Z2651⟩⟩,⟨⟨Z482,Z3789,Z482,Z482⟩,⟨(R u24 Z1154 24),Z5086,(R u24 Z1154 24),(R u24 Z1154 24)⟩,⟨(R u101 Z2000 101),Z5773,(R u101 Z2000 101),(R u101 Z2000 101)⟩,(R u120 (R (R Z2907 u88 88) u116 116) 120)⟩,⟨⟨Z647,Z4136,Z647,Z647⟩,⟨(R u27 Z1397 27),Z5207,(R u27 Z1397 27),(R u27 Z1397 27)⟩,⟨(R u44 Z2249 44),(R (R Z6042 u6 6) u70 70),(R u44 Z2249 44),(R u44 Z2249 44)⟩,(R u121 Z3132 121)⟩,⟨⟨Z765,Z4428,Z765,Z765⟩,⟨Z1539,Z5397,Z1539,Z1539⟩,⟨Z2430,Z6779,Z2430,Z2430⟩,(R Z3289 u56 56)⟩⟩,⟨⟨⟨Z139,Z3603,Z139,Z139⟩,⟨(R u27 Z951 27),Z4955,(R u27 Z951 27),(R u27 Z951 27)⟩,⟨(R u44 Z1827 44),Z5678,(R u44 Z1827 44),(R u44 Z1827 44)⟩,⟨(R u37 Z2714 37),(R (R (R Z7031 u6 6) u70 70) u116 116),(R u37 Z2714 37),(R u37 Z2714 37)⟩⟩,⟨⟨Z503,Z3824,Z503,Z503⟩,⟨(R u24 (R u8 Z1209 8) 24),Z5112,(R u24 (R u8 Z1209 8) 24),(R u24 (R u8 Z1209 8) 24)⟩,⟨Z2112,Z5801,Z2112,Z2112⟩,(R u121 Z2944 121)⟩,⟨⟨Z678,Z4208,Z678,Z678⟩,⟨(R u91 Z1430 91),Z5283,(R u91 Z1430 91),(R u91 Z1430 91)⟩,⟨Z2335,(R (R Z6090 u6 6) u70 70),Z2335,Z2335⟩,Z3178⟩,⟨⟨(R u8 Z786 8),Z4496,(R u8 Z786 8),(R u8 Z786 8)⟩,⟨(R u27 Z1558 27),Z5432,(R u27 Z1558 27),(R u27 Z1558 27)⟩,⟨(R Z2459 u40 40),(R (R (R Z6897 u6 6) u70 70) u116 116),(R Z2459 u40 40),(R Z2459 u40 40)⟩,Z3306⟩⟩,⟨⟨⟨(R Z192 u72 72),Z3647,(R Z192 u72 72),(R Z192 u72 72)⟩,⟨Z1005,Z5018,Z1005,Z1005⟩,⟨(R u101 Z1891 101),Z5710,(R u101 Z1891 101),(R u101 Z1891 101)⟩,⟨(R Z2779 u56 56),(R Z7366 u116 116),(R Z2779 u56 56),(R Z2779 u56 56)⟩⟩,⟨⟨(R u91 Z550 91),Z3875,(R u91 Z550 91),(R u91 Z550 91)⟩,⟨Z1331,Z5147,Z1331,Z1331⟩,⟨(R u44 Z2175 44),Z5842,(R u44 Z2175 44),(R u44 Z2175 44)⟩,(R u121 Z2976 121)⟩,⟨⟨Z709,Z4276,Z709,Z709⟩,⟨Z1501,Z5328,Z1501,Z1501⟩,⟨Z2362,Z6306,Z2362,Z2362⟩,Z3202⟩,⟨⟨Z815,Z4572,Z815,Z815⟩,⟨(R u91 Z1598 91),Z5470,(R u91 Z1598 91),(R u91 Z1598 91)⟩,⟨(R u121 Z2519 121),(R (R Z6918 u6 6) u70 70),(R u121 Z2519 121),(R u121 Z2519 121)⟩,Z3385⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3417,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R Z825 u72 72),Z4596,(R Z825 u72 72),(R Z825 u72 72)⟩,⟨(R u24 Z1626 24),Z5478,(R u24 Z1626 24),(R u24 Z1626 24)⟩,⟨Z2541,(R (R (R Z6928 u6 6) u70 70) u116 116),Z2541,Z2541⟩⟩,⟨⟨(R u8 Z308 8),Z3665,(R u8 Z308 8),(R u8 Z308 8)⟩,⟨Z1029,Z5024,Z1029,Z1029⟩,⟨(R u101 Z1898 101),Z5717,(R u101 Z1898 101),(R u101 Z1898 101)⟩,⟨(R u120 Z2790 120),Z7408,(R u120 Z2790 120),(R u120 Z2790 120)⟩⟩,⟨⟨Z560,Z3882,Z560,Z560⟩,⟨Z1351,Z5156,Z1351,Z1351⟩,⟨Z2214,Z5851,Z2214,Z2214⟩,(R u121 Z2981 121)⟩,⟨⟨(R Z719 u70 70),Z4296,(R Z719 u70 70),(R Z719 u70 70)⟩,⟨Z1506,Z5337,Z1506,Z1506⟩,⟨Z2376,Z6398,Z2376,Z2376⟩,Z3207⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3483,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z898,Z4664,Z898,Z898⟩,⟨(R u101 (R u65 Z1703 65) 101),Z5507,(R u101 (R u65 Z1703 65) 101),(R u101 (R u65 Z1703 65) 101)⟩,⟨Z2601,(R (R Z6954 u6 6) u70 70),Z2601,Z2601⟩⟩,⟨⟨(R u65 Z441 65),Z3752,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R u85 (R Z1094 u69 69) 85),Z5070,(R u85 (R Z1094 u69 69) 85),(R u85 (R Z1094 u69 69) 85)⟩,⟨(R u37 Z1973 37),Z5753,(R u37 Z1973 37),(R u37 Z1973 37)⟩,⟨(R u120 Z2837 120),Z7836,(R u120 Z2837 120),(R u120 Z2837 120)⟩⟩,⟨⟨(R Z614 u108 108),Z4088,(R Z614 u108 108),(R Z614 u108 108)⟩,⟨(R u91 Z1385 91),Z5180,(R u91 Z1385 91),(R u91 Z1385 91)⟩,⟨(R u44 Z2234 44),Z6012,(R u44 Z2234 44),(R u44 Z2234 44)⟩,Z3074⟩,⟨⟨Z751,Z4380,Z751,Z751⟩,⟨Z1528,Z5380,Z1528,Z1528⟩,⟨Z2407,(R (R Z6720 u6 6) u70 70),Z2407,Z2407⟩,Z3265⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3572,(R u1 Z103 1),(R u1 Z103 1)⟩,⟨Z927,Z4912,Z927,Z927⟩,⟨Z1811,Z5625,Z1811,Z1811⟩,⟨Z2662,(R (R Z7007 u6 6) u70 70),Z2662,Z2662⟩⟩,⟨⟨Z488,Z3800,Z488,Z488⟩,⟨(R u85 Z1187 85),Z5093,(R u85 Z1187 85),(R u85 Z1187 85)⟩,⟨(R u120 (R u104 Z2051 104) 120),Z5781,(R u120 (R u104 Z2051 104) 120),(R u120 (R u104 Z2051 104) 120)⟩,(R u121 Z2933 121)⟩,⟨⟨Z660,Z4156,Z660,Z660⟩,⟨(R u27 Z1403 27),Z5221,(R u27 Z1403 27),(R u27 Z1403 27)⟩,⟨(R u101 Z2304 101),(R (R Z6060 u6 6) u70 70),(R u101 Z2304 101),(R u101 Z2304 101)⟩,(R u121 Z3143 121)⟩,⟨⟨Z772,Z4448,Z772,Z772⟩,⟨Z1544,Z5403,Z1544,Z1544⟩,⟨Z2435,Z6872,Z2435,Z2435⟩,Z3294⟩⟩,⟨⟨⟨Z165,Z3619,Z165,Z165⟩,⟨(R u91 Z971 91),Z4963,(R u91 Z971 91),(R u91 Z971 91)⟩,⟨(R u44 Z1838 44),Z5688,(R u44 Z1838 44),(R u44 Z1838 44)⟩,⟨(R u101 Z2740 101),(R (R Z7036 u6 6) u70 70),(R u101 Z2740 101),(R u101 Z2740 101)⟩⟩,⟨⟨Z509,Z3854,Z509,Z509⟩,⟨(R u57 (R u27 Z1258 27) 57),Z5127,(R u57 (R u27 Z1258 27) 57),(R u57 (R u27 Z1258 27) 57)⟩,⟨(R u34 Z2135 34),Z5816,(R u34 Z2135 34),(R u34 Z2135 34)⟩,(R u57 Z2949 57)⟩,⟨⟨Z690,Z4228,Z690,Z690⟩,⟨(R Z1473 u21 21),Z5310,(R Z1473 u21 21),(R Z1473 u21 21)⟩,⟨Z2348,(R (R Z6095 u6 6) u70 70),Z2348,Z2348⟩,Z3187⟩,⟨⟨(R u8 Z792 8),Z4524,(R u8 Z792 8),(R u8 Z792 8)⟩,⟨(R u27 Z1570 27),Z5451,(R u27 Z1570 27),(R u27 Z1570 27)⟩,⟨(R u104 Z2470 104),(R (R Z6902 u6 6) u70 70),(R u104 Z2470 104),(R u104 Z2470 104)⟩,Z3313⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z3443,(R u1 Z10 1),(R u1 Z10 1)⟩,⟨Z830,Z4612,Z830,Z830⟩,⟨Z1642,Z5482,Z1642,Z1642⟩,⟨(R u34 Z2560 34),(R (R Z6932 u6 6) u70 70),(R u34 Z2560 34),(R u34 Z2560 34)⟩⟩,⟨⟨(R (R Z348 u69 69) u72 72),Z3697,(R (R Z348 u69 69) u72 72),(R (R Z348 u69 69) u72 72)⟩,⟨(R (R Z1040 u88 88) u116 116),Z5033,(R (R Z1040 u88 88) u116 116),(R (R Z1040 u88 88) u116 116)⟩,⟨Z1905,Z5723,Z1905,Z1905⟩,⟨(R u120 Z2794 120),(R Z7483 u116 116),(R u120 Z2794 120),(R u120 Z2794 120)⟩⟩,⟨⟨(R u44 Z580 44),Z3890,(R u44 Z580 44),(R u44 Z580 44)⟩,⟨Z1355,Z5160,Z1355,Z1355⟩,⟨(R Z2221 u108 108),Z5861,(R Z2221 u108 108),(R Z2221 u108 108)⟩,(R u57 (R u27 Z3003 27) 57)⟩,⟨⟨Z724,Z4320,Z724,Z724⟩,⟨Z1510,Z5354,Z1510,Z1510⟩,⟨Z2380,Z6600,Z2380,Z2380⟩,Z3211⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3512,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z910,Z4688,Z910,Z910⟩,⟨(R u34 (R Z1734 u33 33) 34),Z5542,(R u34 (R Z1734 u33 33) 34),(R u34 (R Z1734 u33 33) 34)⟩,⟨(R Z2641 u116 116),(R (R Z6958 u6 6) u70 70),(R Z2641 u116 116),(R Z2641 u116 116)⟩⟩,⟨⟨Z459,Z3757,Z459,Z459⟩,⟨(R u24 Z1110 24),Z5076,(R u24 Z1110 24),(R u24 Z1110 24)⟩,⟨(R u104 (R u101 Z1987 101) 104),Z5759,(R u104 (R u101 Z1987 101) 104),(R u104 (R u101 Z1987 101) 104)⟩,Z2845⟩,⟨⟨Z618,Z4104,Z618,Z618⟩,⟨(R u91 Z1390 91),Z5186,(R u91 Z1390 91),(R u91 Z1390 91)⟩,⟨(R u44 Z2239 44),Z6028,(R u44 Z2239 44),(R u44 Z2239 44)⟩,(R Z3101 u108 108)⟩,⟨⟨Z755,Z4396,Z755,Z755⟩,⟨Z1532,Z5384,Z1532,Z1532⟩,⟨Z2415,(R (R (R Z6727 u6 6) u70 70) u116 116),Z2415,Z2415⟩,Z3271⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3578,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z932,Z4940,Z932,Z932⟩,⟨Z1815,Z5656,Z1815,Z1815⟩,⟨(R Z2670 u56 56),(R (R Z7024 u6 6) u70 70),(R Z2670 u56 56),(R Z2670 u56 56)⟩⟩,⟨⟨Z495,Z3814,Z495,Z495⟩,⟨Z1193,Z5099,Z1193,Z1193⟩,⟨(R Z2086 u33 33),Z5788,(R Z2086 u33 33),(R Z2086 u33 33)⟩,(R u121 Z2937 121)⟩,⟨⟨(R Z669 u69 69),Z4172,(R Z669 u69 69),(R Z669 u69 69)⟩,⟨(R u91 Z1423 91),Z5271,(R u91 Z1423 91),(R u91 Z1423 91)⟩,⟨(R u101 Z2313 101),(R (R Z6080 u6 6) u70 70),(R u101 Z2313 101),(R u101 Z2313 101)⟩,Z3155⟩,⟨⟨Z776,Z4468,Z776,Z776⟩,⟨Z1548,Z5415,Z1548,Z1548⟩,⟨(R u44 Z2441 44),(R (R Z6885 u6 6) u70 70),(R u44 Z2441 44),(R u44 Z2441 44)⟩,(R u120 Z3299 120)⟩⟩,⟨⟨⟨Z181,Z3635,Z181,Z181⟩,⟨(R u91 Z980 91),Z5005,(R u91 Z980 91),(R u91 Z980 91)⟩,⟨(R u37 Z1875 37),Z5693,(R u37 Z1875 37),(R u37 Z1875 37)⟩,⟨Z2753,Z7188,Z2753,Z2753⟩⟩,⟨⟨(R u27 Z518 27),Z3861,(R u27 Z518 27),(R u27 Z518 27)⟩,⟨(R u121 (R u91 Z1293 91) 121),Z5133,(R u121 (R u91 Z1293 91) 121),(R u121 (R u91 Z1293 91) 121)⟩,⟨(R (R Z2165 u98 98) u108 108),Z5821,(R (R Z2165 u98 98) u108 108),(R (R Z2165 u98 98) u108 108)⟩,(R u57 Z2953 57)⟩,⟨⟨(R Z697 u6 6),Z4248,(R Z697 u6 6),(R Z697 u6 6)⟩,⟨(R u85 Z1482 85),Z5318,(R u85 Z1482 85),(R u85 Z1482 85)⟩,⟨Z2353,(R (R Z6099 u6 6) u70 70),Z2353,Z2353⟩,Z3195⟩,⟨⟨Z800,Z4544,Z800,Z800⟩,⟨(R u91 Z1585 91),Z5458,(R u91 Z1585 91),(R u91 Z1585 91)⟩,⟨Z2477,(R (R Z6911 u6 6) u70 70),Z2477,Z2477⟩,Z3337⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3456,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u65 Z866 65),Z4624,(R u65 Z866 65),(R u65 Z866 65)⟩,⟨Z1651,Z5491,Z1651,Z1651⟩,⟨(R (R Z2588 u98 98) u116 116),(R (R Z6941 u6 6) u70 70),(R (R Z2588 u98 98) u116 116),(R (R Z2588 u98 98) u116 116)⟩⟩,⟨⟨(R u8 Z358 8),Z3729,(R u8 Z358 8),(R u8 Z358 8)⟩,⟨(R u85 Z1072 85),Z5041,(R u85 Z1072 85),(R u85 Z1072 85)⟩,⟨(R u104 (R u101 Z1933 101) 104),Z5736,(R u104 (R u101 Z1933 101) 104),(R u104 (R u101 Z1933 101) 104)⟩,⟨Z2817,Z7556,Z2817,Z2817⟩⟩,⟨⟨Z593,Z4056,Z593,Z593⟩,⟨(R u27 Z1377 27),Z5165,(R u27 Z1377 27),(R u27 Z1377 27)⟩,⟨(R u44 Z2226 44),(R (R Z5878 u6 6) u70 70),(R u44 Z2226 44),(R u44 Z2226 44)⟩,(R u121 (R u91 Z3029 91) 121)⟩,⟨⟨Z737,Z4340,Z737,Z737⟩,⟨Z1514,Z5361,Z1514,Z1514⟩,⟨Z2388,(R Z6698 u116 116),Z2388,Z2388⟩,Z3247⟩⟩,⟨⟨⟨(R u34 (R u1 Z45 1) 34),Z3546,(R u34 (R u1 Z45 1) 34),(R u34 (R u1 Z45 1) 34)⟩,⟨Z916,Z4708,Z916,Z916⟩,⟨Z1765,Z5570,Z1765,Z1765⟩,⟨Z2646,(R (R (R Z6988 u6 6) u70 70) u116 116),Z2646,Z2646⟩⟩,⟨⟨Z478,Z3780,Z478,Z478⟩,⟨Z1139,Z5082,Z1139,Z1139⟩,⟨(R u101 Z1997 101),Z5765,(R u101 Z1997 101),(R u101 Z1997 101)⟩,(R u120 (R u104 Z2888 104) 120)⟩,⟨⟨Z643,Z4124,Z643,Z643⟩,⟨Z1394,Z5194,Z1394,Z1394⟩,⟨(R u44 Z2243 44),(R (R Z6032 u6 6) u70 70),(R u44 Z2243 44),(R u44 Z2243 44)⟩,(R u57 Z3106 57)⟩,⟨⟨Z760,Z4416,Z760,Z760⟩,⟨Z1536,Z5391,Z1536,Z1536⟩,⟨Z2426,Z6750,Z2426,Z2426⟩,Z3280⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3593,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z936,Z4945,Z936,Z936⟩,⟨(R u34 Z1821 34),Z5674,(R u34 Z1821 34),(R u34 Z1821 34)⟩,⟨(R u37 Z2703 37),(R (R Z7028 u6 6) u70 70),(R u37 Z2703 37),(R u37 Z2703 37)⟩⟩,⟨⟨Z499,Z3821,Z499,Z499⟩,⟨(R u24 (R u8 Z1204 8) 24),Z5106,(R u24 (R u8 Z1204 8) 24),(R u24 (R u8 Z1204 8) 24)⟩,⟨(R u121 Z2102 121),Z5796,(R u121 Z2102 121),(R u121 Z2102 121)⟩,(R u121 Z2941 121)⟩,⟨⟨Z674,Z4192,Z674,Z674⟩,⟨(R u91 Z1427 91),Z5278,(R u91 Z1427 91),(R u91 Z1427 91)⟩,⟨(R u101 Z2322 101),(R (R (R Z6086 u6 6) u70 70) u116 116),(R u101 Z2322 101),(R u101 Z2322 101)⟩,Z3173⟩,⟨⟨Z780,Z4484,Z780,Z780⟩,⟨Z1552,Z5428,Z1552,Z1552⟩,⟨(R u44 Z2448 44),(R (R Z6892 u6 6) u70 70),(R u44 Z2448 44),(R u44 Z2448 44)⟩,Z3303⟩⟩,⟨⟨⟨(R Z189 u72 72),Z3642,(R Z189 u72 72),(R Z189 u72 72)⟩,⟨(R u24 Z996 24),Z5012,(R u24 Z996 24),(R u24 Z996 24)⟩,⟨(R u37 (R Z1888 u33 33) 37),Z5705,(R u37 (R Z1888 u33 33) 37),(R u37 (R Z1888 u33 33) 37)⟩,⟨(R Z2776 u56 56),Z7285,(R Z2776 u56 56),(R Z2776 u56 56)⟩⟩,⟨⟨(R u91 Z544 91),Z3868,(R u91 Z544 91),(R u91 Z544 91)⟩,⟨Z1324,Z5141,Z1324,Z1324⟩,⟨(R (R Z2169 u98 98) u108 108),Z5837,(R (R Z2169 u98 98) u108 108),(R (R Z2169 u98 98) u108 108)⟩,(R u121 Z2973 121)⟩,⟨⟨Z703,Z4264,Z703,Z703⟩,⟨(R u85 Z1493 85),Z5324,(R u85 Z1493 85),(R u85 Z1493 85)⟩,⟨Z2358,Z6162,Z2358,Z2358⟩,Z3199⟩,⟨⟨Z809,Z4560,Z809,Z809⟩,⟨(R u91 Z1592 91),Z5463,(R u91 Z1592 91),(R u91 Z1592 91)⟩,⟨(R u57 Z2499 57),(R (R Z6915 u6 6) u70 70),(R u57 Z2499 57),(R u57 Z2499 57)⟩,Z3359⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3465,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z883,Z4644,Z883,Z883⟩,⟨(R Z1656 u88 88),Z5496,(R Z1656 u88 88),(R Z1656 u88 88)⟩,⟨(R Z2592 u98 98),(R (R Z6945 u6 6) u70 70),(R Z2592 u98 98),(R Z2592 u98 98)⟩⟩,⟨⟨Z406,Z3746,Z406,Z406⟩,⟨(R u85 (R Z1089 u69 69) 85),Z5057,(R u85 (R Z1089 u69 69) 85),(R u85 (R Z1089 u69 69) 85)⟩,⟨(R u37 Z1969 37),Z5746,(R u37 Z1969 37),(R u37 Z1969 37)⟩,⟨(R Z2831 u56 56),(R Z7783 u116 116),(R Z2831 u56 56),(R Z2831 u56 56)⟩⟩,⟨⟨Z605,Z4072,Z605,Z605⟩,⟨(R u91 Z1381 91),Z5175,(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨(R u44 Z2230 44),(R (R Z5956 u6 6) u70 70),(R u44 Z2230 44),(R u44 Z2230 44)⟩,Z3052⟩,⟨⟨Z744,Z4360,Z744,Z744⟩,⟨Z1519,Z5372,Z1519,Z1519⟩,⟨Z2401,(R (R Z6714 u6 6) u70 70),Z2401,Z2401⟩,Z3260⟩⟩,⟨⟨⟨Z88,Z3566,Z88,Z88⟩,⟨Z922,Z4905,Z922,Z922⟩,⟨(R Z1788 u33 33),Z5591,(R Z1788 u33 33),(R Z1788 u33 33)⟩,⟨Z2655,(R (R Z7003 u6 6) u70 70),Z2655,Z2655⟩⟩,⟨⟨Z483,Z3792,Z483,Z483⟩,⟨(R u24 Z1156 24),Z5088,(R u24 Z1156 24),(R u24 Z1156 24)⟩,⟨(R u120 (R u104 Z2043 104) 120),Z5774,(R u120 (R u104 Z2043 104) 120),(R u120 (R u104 Z2043 104) 120)⟩,(R u57 Z2929 57)⟩,⟨⟨Z648,Z4140,Z648,Z648⟩,⟨(R u27 Z1398 27),Z5213,(R u27 Z1398 27),(R u27 Z1398 27)⟩,⟨Z2276,(R (R Z6044 u6 6) u70 70),Z2276,Z2276⟩,(R u121 Z3136 121)⟩,⟨⟨Z766,Z4432,Z766,Z766⟩,⟨Z1540,Z5398,Z1540,Z1540⟩,⟨Z2431,Z6833,Z2431,Z2431⟩,(R Z3290 u56 56)⟩⟩,⟨⟨⟨Z141,Z3613,Z141,Z141⟩,⟨(R u27 Z954 27),Z4957,(R u27 Z954 27),(R u27 Z954 27)⟩,⟨Z1828,Z5679,Z1828,Z1828⟩,⟨(R u101 Z2729 101),(R (R (R Z7032 u6 6) u70 70) u116 116),(R u101 Z2729 101),(R u101 Z2729 101)⟩⟩,⟨⟨Z504,Z3830,Z504,Z504⟩,⟨(R u24 (R u8 Z1213 8) 24),Z5113,(R u24 (R u8 Z1213 8) 24),(R u24 (R u8 Z1213 8) 24)⟩,⟨Z2117,Z5805,Z2117,Z2117⟩,(R u121 Z2945 121)⟩,⟨⟨Z681,Z4212,Z681,Z681⟩,⟨Z1446,Z5292,Z1446,Z1446⟩,⟨Z2341,(R (R Z6091 u6 6) u70 70),Z2341,Z2341⟩,Z3180⟩,⟨⟨Z787,Z4504,Z787,Z787⟩,⟨(R u27 Z1559 27),Z5443,(R u27 Z1559 27),(R u27 Z1559 27)⟩,⟨(R u104 Z2463 104),(R (R Z6898 u6 6) u70 70),(R u104 Z2463 104),(R u104 Z2463 104)⟩,(R u120 Z3307 120)⟩⟩,⟨⟨⟨(R Z193 u72 72),Z3649,(R Z193 u72 72),(R Z193 u72 72)⟩,⟨(R u24 Z1007 24),Z5020,(R u24 Z1007 24),(R u24 Z1007 24)⟩,⟨(R u101 Z1892 101),Z5712,(R u101 Z1892 101),(R u101 Z1892 101)⟩,⟨(R u120 Z2780 120),(R Z7384 u116 116),(R u120 Z2780 120),(R u120 Z2780 120)⟩⟩,⟨⟨(R u91 Z554 91),Z3876,(R u91 Z554 91),(R u91 Z554 91)⟩,⟨Z1344,Z5148,Z1344,Z1344⟩,⟨(R u44 Z2179 44),Z5844,(R u44 Z2179 44),(R u44 Z2179 44)⟩,(R u121 Z2977 121)⟩,⟨⟨Z710,Z4280,Z710,Z710⟩,⟨Z1502,Z5331,Z1502,Z1502⟩,⟨Z2367,Z6314,Z2367,Z2367⟩,Z3203⟩,⟨⟨Z816,Z4580,Z816,Z816⟩,⟨Z1606,Z5472,Z1606,Z1606⟩,⟨(R u121 Z2523 121),(R (R Z6921 u6 6) u70 70),(R u121 Z2523 121),(R u121 Z2523 121)⟩,Z3388⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3420,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R Z827 u72 72),Z4597,(R Z827 u72 72),(R Z827 u72 72)⟩,⟨Z1629,Z5479,Z1629,Z1629⟩,⟨(R u34 Z2553 34),(R (R Z6929 u6 6) u70 70),(R u34 Z2553 34),(R u34 Z2553 34)⟩⟩,⟨⟨Z326,Z3666,Z326,Z326⟩,⟨(R Z1036 u88 88),Z5026,(R Z1036 u88 88),(R Z1036 u88 88)⟩,⟨(R u101 Z1899 101),Z5718,(R u101 Z1899 101),(R u101 Z1899 101)⟩,⟨(R u120 Z2791 120),(R Z7457 u116 116),(R u120 Z2791 120),(R u120 Z2791 120)⟩⟩,⟨⟨Z565,Z3885,Z565,Z565⟩,⟨Z1352,Z5157,Z1352,Z1352⟩,⟨(R Z2217 u108 108),Z5852,(R Z2217 u108 108),(R Z2217 u108 108)⟩,(R u121 Z2982 121)⟩,⟨⟨(R Z721 u70 70),Z4304,(R Z721 u70 70),(R Z721 u70 70)⟩,⟨Z1507,Z5338,Z1507,Z1507⟩,⟨Z2377,Z6500,Z2377,Z2377⟩,Z3208⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3489,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z901,Z4668,Z901,Z901⟩,⟨(R u101 (R u65 Z1704 65) 101),Z5508,(R u101 (R u65 Z1704 65) 101),(R u101 (R u65 Z1704 65) 101)⟩,⟨Z2616,(R (R (R Z6955 u6 6) u70 70) u116 116),Z2616,Z2616⟩⟩,⟨⟨(R u65 Z443 65),Z3753,(R u65 Z443 65),(R u65 Z443 65)⟩,⟨Z1095,Z5072,Z1095,Z1095⟩,⟨(R u37 Z1974 37),Z5754,(R u37 Z1974 37),(R u37 Z1974 37)⟩,⟨(R u120 Z2839 120),(R Z7839 u116 116),(R u120 Z2839 120),(R u120 Z2839 120)⟩⟩,⟨⟨(R Z615 u108 108),Z4092,(R Z615 u108 108),(R Z615 u108 108)⟩,⟨(R u91 Z1387 91),Z5181,(R u91 Z1387 91),(R u91 Z1387 91)⟩,⟨(R u44 Z2235 44),(R Z6014 u116 116),(R u44 Z2235 44),(R u44 Z2235 44)⟩,Z3091⟩,⟨⟨Z752,Z4384,Z752,Z752⟩,⟨Z1529,Z5381,Z1529,Z1529⟩,⟨Z2411,(R (R Z6722 u6 6) u70 70),Z2411,Z2411⟩,Z3267⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3574,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z929,Z4915,Z929,Z929⟩,⟨Z1812,Z5636,Z1812,Z1812⟩,⟨Z2663,(R (R Z7008 u6 6) u70 70),Z2663,Z2663⟩⟩,⟨⟨Z489,Z3810,Z489,Z489⟩,⟨(R u85 Z1188 85),Z5094,(R u85 Z1188 85),(R u85 Z1188 85)⟩,⟨(R u120 (R u104 Z2054 104) 120),Z5782,(R u120 (R u104 Z2054 104) 120),(R u120 (R u104 Z2054 104) 120)⟩,(R u121 Z2934 121)⟩,⟨⟨(R Z665 u69 69),Z4160,(R Z665 u69 69),(R Z665 u69 69)⟩,⟨(R u27 Z1404 27),Z5249,(R u27 Z1404 27),(R u27 Z1404 27)⟩,⟨(R u101 Z2307 101),(R (R Z6066 u6 6) u70 70),(R u101 Z2307 101),(R u101 Z2307 101)⟩,(R u121 Z3144 121)⟩,⟨⟨Z773,Z4452,Z773,Z773⟩,⟨Z1545,Z5405,Z1545,Z1545⟩,⟨(R u44 Z2436 44),(R Z6878 u116 116),(R u44 Z2436 44),(R u44 Z2436 44)⟩,(R u120 Z3295 120)⟩⟩,⟨⟨⟨Z175,Z3620,Z175,Z175⟩,⟨(R u91 Z973 91),Z4965,(R u91 Z973 91),(R u91 Z973 91)⟩,⟨(R u104 Z1851 104),Z5690,(R u104 Z1851 104),(R u104 Z1851 104)⟩,⟨(R u101 (R u85 Z2742 85) 101),Z7076,(R u101 (R u85 Z2742 85) 101),(R u101 (R u85 Z2742 85) 101)⟩⟩,⟨⟨Z510,Z3858,Z510,Z510⟩,⟨(R u57 (R u27 Z1267 27) 57),Z5128,(R u57 (R u27 Z1267 27) 57),(R u57 (R u27 Z1267 27) 57)⟩,⟨Z2150,Z5817,Z2150,Z2150⟩,(R u57 Z2950 57)⟩,⟨⟨(R Z692 u6 6),Z4232,(R Z692 u6 6),(R Z692 u6 6)⟩,⟨(R u85 Z1475 85),Z5311,(R u85 Z1475 85),(R u85 Z1475 85)⟩,⟨Z2350,(R (R Z6096 u6 6) u70 70),Z2350,Z2350⟩,Z3188⟩,⟨⟨(R u8 Z794 8),Z4528,(R u8 Z794 8),(R u8 Z794 8)⟩,⟨(R u27 Z1572 27),Z5454,(R u27 Z1572 27),(R u27 Z1572 27)⟩,⟨Z2471,(R (R Z6903 u6 6) u70 70),Z2471,Z2471⟩,Z3317⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3445,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R Z852 u21 21),Z4616,(R Z852 u21 21),(R Z852 u21 21)⟩,⟨Z1644,Z5485,Z1644,Z1644⟩,⟨Z2563,(R (R Z6935 u6 6) u70 70),Z2563,Z2563⟩⟩,⟨⟨(R (R Z349 u69 69) u72 72),Z3699,(R (R Z349 u69 69) u72 72),(R (R Z349 u69 69) u72 72)⟩,⟨(R (R Z1041 u88 88) u116 116),Z5036,(R (R Z1041 u88 88) u116 116),(R (R Z1041 u88 88) u116 116)⟩,⟨(R u37 (R u34 Z1910 34) 37),Z5724,(R u37 (R u34 Z1910 34) 37),(R u37 (R u34 Z1910 34) 37)⟩,⟨Z2796,(R Z7484 u116 116),Z2796,Z2796⟩⟩,⟨⟨(R u44 Z583 44),Z3891,(R u44 Z583 44),(R u44 Z583 44)⟩,⟨Z1356,Z5162,Z1356,Z1356⟩,⟨Z2222,Z5862,Z2222,Z2222⟩,(R u57 (R u27 Z3012 27) 57)⟩,⟨⟨Z726,Z4324,Z726,Z726⟩,⟨Z1511,Z5356,Z1511,Z1511⟩,⟨Z2381,(R Z6676 u116 116),Z2381,Z2381⟩,Z3219⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3515,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z911,Z4692,Z911,Z911⟩,⟨(R u34 (R Z1735 u33 33) 34),Z5550,(R u34 (R Z1735 u33 33) 34),(R u34 (R Z1735 u33 33) 34)⟩,⟨(R Z2642 u116 116),(R (R Z6983 u6 6) u70 70),(R Z2642 u116 116),(R Z2642 u116 116)⟩⟩,⟨⟨Z471,Z3758,Z471,Z471⟩,⟨(R u85 Z1126 85),Z5078,(R u85 Z1126 85),(R u85 Z1126 85)⟩,⟨(R u104 (R u101 Z1988 101) 104),Z5760,(R u104 (R u101 Z1988 101) 104),(R u104 (R u101 Z1988 101) 104)⟩,Z2847⟩,⟨⟨Z621,Z4112,Z621,Z621⟩,⟨(R u91 Z1391 91),Z5190,(R u91 Z1391 91),(R u91 Z1391 91)⟩,⟨(R u44 Z2240 44),(R (R Z6029 u6 6) u70 70),(R u44 Z2240 44),(R u44 Z2240 44)⟩,(R (R Z3102 u108 108) u116 116)⟩,⟨⟨Z757,Z4400,Z757,Z757⟩,⟨Z1533,Z5387,Z1533,Z1533⟩,⟨Z2418,(R (R Z6728 u6 6) u70 70),Z2418,Z2418⟩,Z3274⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3579,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z933,Z4941,Z933,Z933⟩,⟨Z1817,Z5663,Z1817,Z1817⟩,⟨(R Z2672 u56 56),(R (R Z7025 u6 6) u70 70),(R Z2672 u56 56),(R Z2672 u56 56)⟩⟩,⟨⟨Z496,Z3816,Z496,Z496⟩,⟨Z1194,Z5100,Z1194,Z1194⟩,⟨(R u121 Z2093 121),Z5789,(R u121 Z2093 121),(R u121 Z2093 121)⟩,(R u121 Z2938 121)⟩,⟨⟨(R Z670 u69 69),Z4180,(R Z670 u69 69),(R Z670 u69 69)⟩,⟨(R u91 Z1424 91),Z5274,(R u91 Z1424 91),(R u91 Z1424 91)⟩,⟨(R u101 Z2316 101),(R (R Z6081 u6 6) u70 70),(R u101 Z2316 101),(R u101 Z2316 101)⟩,Z3158⟩,⟨⟨Z777,Z4472,Z777,Z777⟩,⟨Z1549,Z5417,Z1549,Z1549⟩,⟨(R u44 Z2442 44),(R (R Z6886 u6 6) u70 70),(R u44 Z2442 44),(R u44 Z2442 44)⟩,Z3300⟩⟩,⟨⟨⟨Z182,Z3637,Z182,Z182⟩,⟨(R u91 Z982 91),Z5006,(R u91 Z982 91),(R u91 Z982 91)⟩,⟨(R u37 Z1876 37),Z5695,(R u37 Z1876 37),(R u37 Z1876 37)⟩,⟨Z2771,Z7196,Z2771,Z2771⟩⟩,⟨⟨(R u27 Z522 27),Z3862,(R u27 Z522 27),(R u27 Z522 27)⟩,⟨(R u121 (R u91 Z1295 91) 121),Z5135,(R u121 (R u91 Z1295 91) 121),(R u121 (R u91 Z1295 91) 121)⟩,⟨(R Z2166 u108 108),Z5822,(R Z2166 u108 108),(R Z2166 u108 108)⟩,(R u57 Z2954 57)⟩,⟨⟨Z698,Z4252,Z698,Z698⟩,⟨Z1483,Z5319,Z1483,Z1483⟩,⟨Z2354,(R (R Z6100 u6 6) u70 70),Z2354,Z2354⟩,Z3196⟩,⟨⟨Z804,Z4548,Z804,Z804⟩,⟨(R u91 Z1586 91),Z5459,(R u91 Z1586 91),(R u91 Z1586 91)⟩,⟨(R u104 Z2481 104),(R (R Z6912 u6 6) u70 70),(R u104 Z2481 104),(R u104 Z2481 104)⟩,Z3339⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3458,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u85 (R u65 Z868 65) 85),Z4628,(R u85 (R u65 Z868 65) 85),(R u85 (R u65 Z868 65) 85)⟩,⟨(R Z1653 u88 88),Z5492,(R Z1653 u88 88),(R Z1653 u88 88)⟩,⟨(R Z2589 u116 116),(R (R (R Z6942 u6 6) u70 70) u116 116),(R Z2589 u116 116),(R Z2589 u116 116)⟩⟩,⟨⟨(R u24 (R u8 Z359 8) 24),Z3742,(R u24 (R u8 Z359 8) 24),(R u24 (R u8 Z359 8) 24)⟩,⟨(R u85 Z1079 85),Z5045,(R u85 Z1079 85),(R u85 Z1079 85)⟩,⟨(R u104 (R u101 Z1934 101) 104),Z5737,(R u104 (R u101 Z1934 101) 104),(R u104 (R u101 Z1934 101) 104)⟩,⟨Z2824,(R Z7701 u116 116),Z2824,Z2824⟩⟩,⟨⟨Z596,Z4060,Z596,Z596⟩,⟨(R u91 Z1378 91),Z5171,(R u91 Z1378 91),(R u91 Z1378 91)⟩,⟨(R u44 Z2227 44),(R (R Z5953 u6 6) u70 70),(R u44 Z2227 44),(R u44 Z2227 44)⟩,(R u121 (R u91 Z3038 91) 121)⟩,⟨⟨Z738,Z4344,Z738,Z738⟩,⟨Z1516,Z5366,Z1516,Z1516⟩,⟨Z2389,(R Z6700 u116 116),Z2389,Z2389⟩,Z3257⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3550,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z918,Z4724,Z918,Z918⟩,⟨Z1773,Z5572,Z1773,Z1773⟩,⟨Z2649,(R (R Z6989 u6 6) u70 70),Z2649,Z2649⟩⟩,⟨⟨Z480,Z3783,Z480,Z480⟩,⟨(R (R Z1147 u70 70) u88 88),Z5083,(R (R Z1147 u70 70) u88 88),(R (R Z1147 u70 70) u88 88)⟩,⟨(R u101 Z1998 101),Z5767,(R u101 Z1998 101),(R u101 Z1998 101)⟩,(R u120 (R u104 Z2893 104) 120)⟩,⟨⟨Z644,Z4128,Z644,Z644⟩,⟨(R u27 Z1395 27),Z5199,(R u27 Z1395 27),(R u27 Z1395 27)⟩,⟨(R u44 Z2244 44),(R (R Z6038 u6 6) u70 70),(R u44 Z2244 44),(R u44 Z2244 44)⟩,(R u57 Z3112 57)⟩,⟨⟨Z761,Z4420,Z761,Z761⟩,⟨Z1537,Z5392,Z1537,Z1537⟩,⟨Z2427,Z6773,Z2427,Z2427⟩,Z3283⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3595,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R u27 Z941 27),Z4950,(R u27 Z941 27),(R u27 Z941 27)⟩,⟨(R u34 Z1822 34),Z5675,(R u34 Z1822 34),(R u34 Z1822 34)⟩,⟨(R u37 Z2706 37),(R (R Z7029 u6 6) u70 70),(R u37 Z2706 37),(R u37 Z2706 37)⟩⟩,⟨⟨Z500,Z3822,Z500,Z500⟩,⟨(R u24 Z1206 24),Z5108,(R u24 Z1206 24),(R u24 Z1206 24)⟩,⟨(R u121 Z2106 121),Z5799,(R u121 Z2106 121),(R u121 Z2106 121)⟩,(R u121 Z2942 121)⟩,⟨⟨Z675,Z4196,Z675,Z675⟩,⟨(R u91 Z1428 91),Z5279,(R u91 Z1428 91),(R u91 Z1428 91)⟩,⟨Z2325,(R (R (R Z6088 u6 6) u70 70) u116 116),Z2325,Z2325⟩,Z3174⟩,⟨⟨Z783,Z4488,Z783,Z783⟩,⟨Z1553,Z5429,Z1553,Z1553⟩,⟨Z2451,(R (R Z6895 u6 6) u70 70),Z2451,Z2451⟩,(R u120 Z3304 120)⟩⟩,⟨⟨⟨(R Z190 u72 72),Z3644,(R Z190 u72 72),(R Z190 u72 72)⟩,⟨(R u24 Z1001 24),Z5013,(R u24 Z1001 24),(R u24 Z1001 24)⟩,⟨(R u101 Z1889 101),Z5708,(R u101 Z1889 101),(R u101 Z1889 101)⟩,⟨(R Z2777 u56 56),Z7347,(R Z2777 u56 56),(R Z2777 u56 56)⟩⟩,⟨⟨(R u91 Z546 91),Z3873,(R u91 Z546 91),(R u91 Z546 91)⟩,⟨Z1329,Z5143,Z1329,Z1329⟩,⟨Z2170,Z5840,Z2170,Z2170⟩,(R u121 Z2974 121)⟩,⟨⟨Z704,Z4268,Z704,Z704⟩,⟨Z1496,Z5325,Z1496,Z1496⟩,⟨Z2359,Z6192,Z2359,Z2359⟩,Z3200⟩,⟨⟨Z810,Z4564,Z810,Z810⟩,⟨(R u91 Z1596 91),Z5464,(R u91 Z1596 91),(R u91 Z1596 91)⟩,⟨(R u57 Z2503 57),(R (R Z6916 u6 6) u70 70),(R u57 Z2503 57),(R u57 Z2503 57)⟩,Z3382⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3470,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z887,Z4648,Z887,Z887⟩,⟨(R Z1657 u88 88),Z5498,(R Z1657 u88 88),(R Z1657 u88 88)⟩,⟨(R (R Z2593 u98 98) u116 116),(R (R Z6948 u6 6) u70 70),(R (R Z2593 u98 98) u116 116),(R (R Z2593 u98 98) u116 116)⟩⟩,⟨⟨(R u1 Z411 1),Z3747,(R u1 Z411 1),(R u1 Z411 1)⟩,⟨(R u85 (R Z1091 u69 69) 85),Z5064,(R u85 (R Z1091 u69 69) 85),(R u85 (R Z1091 u69 69) 85)⟩,⟨(R u37 Z1970 37),Z5750,(R u37 Z1970 37),(R u37 Z1970 37)⟩,⟨Z2832,(R Z7787 u116 116),Z2832,Z2832⟩⟩,⟨⟨Z608,Z4076,Z608,Z608⟩,⟨(R u91 Z1382 91),Z5176,(R u91 Z1382 91),(R u91 Z1382 91)⟩,⟨(R u44 Z2231 44),Z5960,(R u44 Z2231 44),(R u44 Z2231 44)⟩,(R u44 Z3066 44)⟩,⟨⟨Z747,Z4364,Z747,Z747⟩,⟨Z1520,Z5376,Z1520,Z1520⟩,⟨Z2403,(R (R Z6715 u6 6) u70 70),Z2403,Z2403⟩,Z3262⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3568,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z924,Z4906,Z924,Z924⟩,⟨Z1799,Z5601,Z1799,Z1799⟩,⟨Z2656,(R (R Z7004 u6 6) u70 70),Z2656,Z2656⟩⟩,⟨⟨Z484,Z3793,Z484,Z484⟩,⟨(R u24 Z1158 24),Z5089,(R u24 Z1158 24),(R u24 Z1158 24)⟩,⟨(R u120 (R u104 Z2045 104) 120),Z5776,(R u120 (R u104 Z2045 104) 120),(R u120 (R u104 Z2045 104) 120)⟩,(R u121 Z2930 121)⟩,⟨⟨Z654,Z4144,Z654,Z654⟩,⟨(R u27 Z1399 27),Z5214,(R u27 Z1399 27),(R u27 Z1399 27)⟩,⟨(R u37 Z2278 37),(R (R Z6046 u6 6) u70 70),(R u37 Z2278 37),(R u37 Z2278 37)⟩,(R u121 Z3137 121)⟩,⟨⟨Z768,Z4436,Z768,Z768⟩,⟨Z1541,Z5400,Z1541,Z1541⟩,⟨Z2432,(R Z6835 u116 116),Z2432,Z2432⟩,Z3291⟩⟩,⟨⟨⟨(R u8 Z158 8),Z3614,(R u8 Z158 8),(R u8 Z158 8)⟩,⟨(R u91 Z964 91),Z4958,(R u91 Z964 91),(R u91 Z964 91)⟩,⟨(R u44 (R u34 Z1832 34) 44),Z5680,(R u44 (R u34 Z1832 34) 44),(R u44 (R u34 Z1832 34) 44)⟩,⟨(R u101 Z2732 101),(R (R (R Z7033 u6 6) u70 70) u116 116),(R u101 Z2732 101),(R u101 Z2732 101)⟩⟩,⟨⟨Z506,Z3835,Z506,Z506⟩,⟨(R u24 (R u8 Z1215 8) 24),Z5115,(R u24 (R u8 Z1215 8) 24),(R u24 (R u8 Z1215 8) 24)⟩,⟨(R u44 (R u34 Z2128 34) 44),Z5808,(R u44 (R u34 Z2128 34) 44),(R u44 (R u34 Z2128 34) 44)⟩,Z2946⟩,⟨⟨Z683,Z4216,Z683,Z683⟩,⟨Z1447,Z5295,Z1447,Z1447⟩,⟨Z2342,(R (R Z6092 u6 6) u70 70),Z2342,Z2342⟩,Z3181⟩,⟨⟨(R u8 Z788 8),Z4512,(R u8 Z788 8),(R u8 Z788 8)⟩,⟨(R u27 Z1560 27),Z5445,(R u27 Z1560 27),(R u27 Z1560 27)⟩,⟨Z2464,(R (R Z6899 u6 6) u70 70),Z2464,Z2464⟩,(R u120 Z3308 120)⟩⟩,⟨⟨⟨(R u37 (R u1 Z207 1) 37),Z3651,(R u37 (R u1 Z207 1) 37),(R u37 (R u1 Z207 1) 37)⟩,⟨(R u24 Z1008 24),Z5021,(R u24 Z1008 24),(R u24 Z1008 24)⟩,⟨(R u101 Z1894 101),Z5714,(R u101 Z1894 101),(R u101 Z1894 101)⟩,⟨(R u120 Z2781 120),Z7402,(R u120 Z2781 120),(R u120 Z2781 120)⟩⟩,⟨⟨(R u91 Z555 91),Z3879,(R u91 Z555 91),(R u91 Z555 91)⟩,⟨Z1345,Z5151,Z1345,Z1345⟩,⟨Z2207,Z5845,Z2207,Z2207⟩,(R u121 Z2978 121)⟩,⟨⟨Z713,Z4284,Z713,Z713⟩,⟨Z1503,Z5333,Z1503,Z1503⟩,⟨Z2368,Z6328,Z2368,Z2368⟩,Z3204⟩,⟨⟨Z819,Z4584,Z819,Z819⟩,⟨(R u24 Z1620 24),Z5473,(R u24 Z1620 24),(R u24 Z1620 24)⟩,⟨(R u121 Z2525 121),(R (R Z6923 u6 6) u70 70),(R u121 Z2525 121),(R u121 Z2525 121)⟩,Z3390⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3437,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨(R Z828 u72 72),Z4600,(R Z828 u72 72),(R Z828 u72 72)⟩,⟨Z1635,Z5480,Z1635,Z1635⟩,⟨Z2554,(R (R Z6930 u6 6) u70 70),Z2554,Z2554⟩⟩,⟨⟨Z346,Z3668,Z346,Z346⟩,⟨(R (R Z1037 u88 88) u116 116),Z5029,(R (R Z1037 u88 88) u116 116),(R (R Z1037 u88 88) u116 116)⟩,⟨(R u101 Z1901 101),Z5720,(R u101 Z1901 101),(R u101 Z1901 101)⟩,⟨(R u120 Z2792 120),Z7458,(R u120 Z2792 120),(R u120 Z2792 120)⟩⟩,⟨⟨Z576,Z3886,Z576,Z576⟩,⟨Z1353,Z5158,Z1353,Z1353⟩,⟨(R Z2219 u108 108),Z5854,(R Z2219 u108 108),(R Z2219 u108 108)⟩,Z2998⟩,⟨⟨(R Z722 u70 70),Z4308,(R Z722 u70 70),(R Z722 u70 70)⟩,⟨Z1508,Z5339,Z1508,Z1508⟩,⟨Z2378,Z6528,Z2378,Z2378⟩,Z3209⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3491,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨Z906,Z4672,Z906,Z906⟩,⟨(R u34 Z1726 34),Z5525,(R u34 Z1726 34),(R u34 Z1726 34)⟩,⟨Z2618,(R (R Z6956 u6 6) u70 70),Z2618,Z2618⟩⟩,⟨⟨(R u65 Z450 65),Z3754,(R u65 Z450 65),(R u65 Z450 65)⟩,⟨(R u24 Z1106 24),Z5073,(R u24 Z1106 24),(R u24 Z1106 24)⟩,⟨(R u104 (R u101 Z1985 101) 104),Z5755,(R u104 (R u101 Z1985 101) 104),(R u104 (R u101 Z1985 101) 104)⟩,⟨(R u120 Z2840 120),(R Z7844 u116 116),(R u120 Z2840 120),(R u120 Z2840 120)⟩⟩,⟨⟨(R Z616 u108 108),Z4096,(R Z616 u108 108),(R Z616 u108 108)⟩,⟨(R u91 Z1388 91),Z5184,(R u91 Z1388 91),(R u91 Z1388 91)⟩,⟨(R u44 Z2236 44),(R Z6016 u116 116),(R u44 Z2236 44),(R u44 Z2236 44)⟩,(R (R Z3099 u108 108) u116 116)⟩,⟨⟨Z753,Z4388,Z753,Z753⟩,⟨Z1530,Z5382,Z1530,Z1530⟩,⟨Z2412,(R (R Z6725 u6 6) u70 70),Z2412,Z2412⟩,Z3268⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3575,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z930,Z4937,Z930,Z930⟩,⟨Z1813,Z5641,Z1813,Z1813⟩,⟨Z2667,(R (R Z7022 u6 6) u70 70),Z2667,Z2667⟩⟩,⟨⟨Z491,Z3811,Z491,Z491⟩,⟨(R u85 Z1189 85),Z5095,(R u85 Z1189 85),(R u85 Z1189 85)⟩,⟨(R u104 (R Z2059 u72 72) 104),Z5786,(R u104 (R Z2059 u72 72) 104),(R u104 (R Z2059 u72 72) 104)⟩,(R u121 Z2935 121)⟩,⟨⟨(R Z666 u69 69),Z4164,(R Z666 u69 69),(R Z666 u69 69)⟩,⟨(R u91 Z1421 91),Z5251,(R u91 Z1421 91),(R u91 Z1421 91)⟩,⟨(R u101 Z2310 101),(R (R Z6068 u6 6) u70 70),(R u101 Z2310 101),(R u101 Z2310 101)⟩,(R u121 Z3149 121)⟩,⟨⟨Z774,Z4460,Z774,Z774⟩,⟨Z1546,Z5407,Z1546,Z1546⟩,⟨Z2438,(R Z6879 u116 116),Z2438,Z2438⟩,Z3297⟩⟩,⟨⟨⟨Z176,Z3632,Z176,Z176⟩,⟨(R u91 Z977 91),Z5002,(R u91 Z977 91),(R u91 Z977 91)⟩,⟨(R (R (R Z1868 u98 98) u108 108) u116 116),Z5691,(R (R (R Z1868 u98 98) u108 108) u116 116),(R (R (R Z1868 u98 98) u108 108) u116 116)⟩,⟨(R u101 (R u85 Z2745 85) 101),(R Z7141 u116 116),(R u101 (R u85 Z2745 85) 101),(R u101 (R u85 Z2745 85) 101)⟩⟩,⟨⟨Z511,Z3859,Z511,Z511⟩,⟨(R u57 (R u27 Z1269 27) 57),Z5129,(R u57 (R u27 Z1269 27) 57),(R u57 (R u27 Z1269 27) 57)⟩,⟨Z2162,Z5818,Z2162,Z2162⟩,(R u57 Z2951 57)⟩,⟨⟨Z694,Z4236,Z694,Z694⟩,⟨Z1476,Z5316,Z1476,Z1476⟩,⟨Z2351,(R (R Z6097 u6 6) u70 70),Z2351,Z2351⟩,Z3192⟩,⟨⟨(R u8 Z795 8),Z4532,(R u8 Z795 8),(R u8 Z795 8)⟩,⟨(R u91 Z1580 91),Z5456,(R u91 Z1580 91),(R u91 Z1580 91)⟩,⟨(R u104 Z2475 104),(R (R Z6906 u6 6) u70 70),(R u104 Z2475 104),(R u104 Z2475 104)⟩,Z3322⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3446,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u65 Z859 65),Z4620,(R u65 Z859 65),(R u65 Z859 65)⟩,⟨Z1645,Z5487,Z1645,Z1645⟩,⟨Z2574,(R (R Z6937 u6 6) u70 70),Z2574,Z2574⟩⟩,⟨⟨(R (R Z350 u69 69) u72 72),Z3726,(R (R Z350 u69 69) u72 72),(R (R Z350 u69 69) u72 72)⟩,⟨(R u85 Z1069 85),Z5039,(R u85 Z1069 85),(R u85 Z1069 85)⟩,⟨(R u37 (R u34 Z1911 34) 37),Z5733,(R u37 (R u34 Z1911 34) 37),(R u37 (R u34 Z1911 34) 37)⟩,⟨Z2804,Z7486,Z2804,Z2804⟩⟩,⟨⟨Z586,Z3922,Z586,Z586⟩,⟨Z1357,Z5163,Z1357,Z1357⟩,⟨(R u44 Z2224 44),Z5867,(R u44 Z2224 44),(R u44 Z2224 44)⟩,(R u57 (R u27 Z3014 27) 57)⟩,⟨⟨Z728,Z4328,Z728,Z728⟩,⟨Z1512,Z5357,Z1512,Z1512⟩,⟨Z2382,Z6680,Z2382,Z2382⟩,Z3233⟩⟩,⟨⟨⟨(R u34 (R u1 Z39 1) 34),Z3540,(R u34 (R u1 Z39 1) 34),(R u34 (R u1 Z39 1) 34)⟩,⟨Z913,Z4700,Z913,Z913⟩,⟨(R u34 (R Z1736 u33 33) 34),Z5552,(R u34 (R Z1736 u33 33) 34),(R u34 (R Z1736 u33 33) 34)⟩,⟨(R Z2644 u116 116),(R (R Z6986 u6 6) u70 70),(R Z2644 u116 116),(R Z2644 u116 116)⟩⟩,⟨⟨Z472,Z3762,Z472,Z472⟩,⟨(R u85 Z1128 85),Z5079,(R u85 Z1128 85),(R u85 Z1128 85)⟩,⟨(R u101 Z1995 101),Z5761,(R u101 Z1995 101),(R u101 Z1995 101)⟩,Z2852⟩,⟨⟨Z640,Z4116,Z640,Z640⟩,⟨(R u91 Z1392 91),Z5191,(R u91 Z1392 91),(R u91 Z1392 91)⟩,⟨(R u44 Z2241 44),(R (R Z6030 u6 6) u70 70),(R u44 Z2241 44),(R u44 Z2241 44)⟩,(R (R Z3103 u108 108) u116 116)⟩,⟨⟨Z758,Z4404,Z758,Z758⟩,⟨Z1534,Z5388,Z1534,Z1534⟩,⟨Z2421,(R (R Z6729 u6 6) u70 70),Z2421,Z2421⟩,Z3276⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3589,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z934,Z4943,Z934,Z934⟩,⟨Z1818,Z5671,Z1818,Z1818⟩,⟨(R Z2673 u56 56),(R (R Z7026 u6 6) u70 70),(R Z2673 u56 56),(R Z2673 u56 56)⟩⟩,⟨⟨Z497,Z3818,Z497,Z497⟩,⟨(R Z1199 u88 88),Z5101,(R Z1199 u88 88),(R Z1199 u88 88)⟩,⟨(R u121 Z2096 121),Z5790,(R u121 Z2096 121),(R u121 Z2096 121)⟩,(R u121 Z2939 121)⟩,⟨⟨Z671,Z4184,Z671,Z671⟩,⟨(R u91 Z1425 91),Z5276,(R u91 Z1425 91),(R u91 Z1425 91)⟩,⟨(R u101 Z2317 101),(R (R Z6083 u6 6) u70 70),(R u101 Z2317 101),(R u101 Z2317 101)⟩,Z3166⟩,⟨⟨Z778,Z4476,Z778,Z778⟩,⟨Z1550,Z5424,Z1550,Z1550⟩,⟨Z2445,(R (R Z6887 u6 6) u70 70),Z2445,Z2445⟩,(R u120 Z3301 120)⟩⟩,⟨⟨⟨Z187,Z3639,Z187,Z187⟩,⟨Z985,Z5010,Z985,Z985⟩,⟨(R u37 Z1880 37),Z5696,(R u37 Z1880 37),(R u37 Z1880 37)⟩,⟨(R Z2774 u56 56),Z7200,(R Z2774 u56 56),(R Z2774 u56 56)⟩⟩,⟨⟨(R u27 Z531 27),Z3864,(R u27 Z531 27),(R u27 Z531 27)⟩,⟨(R u121 (R u91 Z1296 91) 121),Z5136,(R u121 (R u91 Z1296 91) 121),(R u121 (R u91 Z1296 91) 121)⟩,⟨(R (R Z2167 u98 98) u108 108),Z5829,(R (R Z2167 u98 98) u108 108),(R (R Z2167 u98 98) u108 108)⟩,(R u57 Z2955 57)⟩,⟨⟨Z700,Z4256,Z700,Z700⟩,⟨(R u85 Z1487 85),Z5320,(R u85 Z1487 85),(R u85 Z1487 85)⟩,⟨Z2355,Z6134,Z2355,Z2355⟩,Z3197⟩,⟨⟨Z806,Z4552,Z806,Z806⟩,⟨(R u91 Z1590 91),Z5461,(R u91 Z1590 91),(R u91 Z1590 91)⟩,⟨(R Z2484 u108 108),(R (R (R Z6913 u6 6) u70 70) u116 116),(R Z2484 u108 108),(R Z2484 u108 108)⟩,Z3341⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3460,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u65 Z872 65),Z4632,(R u65 Z872 65),(R u65 Z872 65)⟩,⟨(R Z1654 u88 88),Z5493,(R Z1654 u88 88),(R Z1654 u88 88)⟩,⟨(R (R Z2590 u98 98) u116 116),(R (R Z6943 u6 6) u70 70),(R (R Z2590 u98 98) u116 116),(R (R Z2590 u98 98) u116 116)⟩⟩,⟨⟨(R u24 (R u8 Z361 8) 24),Z3743,(R u24 (R u8 Z361 8) 24),(R u24 (R u8 Z361 8) 24)⟩,⟨(R u85 Z1081 85),Z5054,(R u85 Z1081 85),(R u85 Z1081 85)⟩,⟨(R u101 Z1939 101),Z5741,(R u101 Z1939 101),(R u101 Z1939 101)⟩,⟨(R Z2829 u56 56),Z7718,(R Z2829 u56 56),(R Z2829 u56 56)⟩⟩,⟨⟨Z602,Z4064,Z602,Z602⟩,⟨(R u91 Z1379 91),Z5172,(R u91 Z1379 91),(R u91 Z1379 91)⟩,⟨(R u44 Z2228 44),(R (R Z5954 u6 6) u70 70),(R u44 Z2228 44),(R u44 Z2228 44)⟩,(R u121 (R u91 Z3040 91) 121)⟩,⟨⟨Z739,Z4348,Z739,Z739⟩,⟨Z1517,Z5370,Z1517,Z1517⟩,⟨Z2390,Z6712,Z2390,Z2390⟩,Z3258⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3563,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z920,Z4728,Z920,Z920⟩,⟨(R Z1786 u33 33),Z5578,(R Z1786 u33 33),(R Z1786 u33 33)⟩,⟨Z2650,(R (R Z6990 u6 6) u70 70),Z2650,Z2650⟩⟩,⟨⟨Z481,Z3784,Z481,Z481⟩,⟨Z1148,Z5085,Z1148,Z1148⟩,⟨(R u101 Z1999 101),Z5771,(R u101 Z1999 101),(R u101 Z1999 101)⟩,(R u120 (R u104 Z2899 104) 120)⟩,⟨⟨Z645,Z4132,Z645,Z645⟩,⟨(R u27 Z1396 27),Z5201,(R u27 Z1396 27),(R u27 Z1396 27)⟩,⟨(R u44 Z2245 44),(R (R Z6040 u6 6) u70 70),(R u44 Z2245 44),(R u44 Z2245 44)⟩,(R u57 Z3118 57)⟩,⟨⟨Z764,Z4424,Z764,Z764⟩,⟨Z1538,Z5394,Z1538,Z1538⟩,⟨Z2429,Z6774,Z2429,Z2429⟩,(R Z3288 u56 56)⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3596,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R u27 Z945 27),Z4951,(R u27 Z945 27),(R u27 Z945 27)⟩,⟨(R u44 Z1826 44),Z5677,(R u44 Z1826 44),(R u44 Z1826 44)⟩,⟨(R u37 Z2712 37),(R (R Z7030 u6 6) u70 70),(R u37 Z2712 37),(R u37 Z2712 37)⟩⟩,⟨⟨Z501,Z3823,Z501,Z501⟩,⟨(R u24 (R u8 Z1207 8) 24),Z5109,(R u24 (R u8 Z1207 8) 24),(R u24 (R u8 Z1207 8) 24)⟩,⟨(R u121 Z2109 121),Z5800,(R u121 Z2109 121),(R u121 Z2109 121)⟩,(R u121 Z2943 121)⟩,⟨⟨Z677,Z4204,Z677,Z677⟩,⟨(R u91 Z1429 91),Z5282,(R u91 Z1429 91),(R u91 Z1429 91)⟩,⟨Z2329,(R (R Z6089 u6 6) u70 70),Z2329,Z2329⟩,Z3175⟩,⟨⟨(R u8 Z785 8),Z4492,(R u8 Z785 8),(R u8 Z785 8)⟩,⟨(R u27 Z1554 27),Z5431,(R u27 Z1554 27),(R u27 Z1554 27)⟩,⟨(R u44 Z2454 44),(R (R Z6896 u6 6) u70 70),(R u44 Z2454 44),(R u44 Z2454 44)⟩,(R u120 Z3305 120)⟩⟩,⟨⟨⟨Z191,Z3645,Z191,Z191⟩,⟨(R u24 Z1002 24),Z5014,(R u24 Z1002 24),(R u24 Z1002 24)⟩,⟨(R u101 Z1890 101),Z5709,(R u101 Z1890 101),(R u101 Z1890 101)⟩,⟨Z2778,Z7365,Z2778,Z2778⟩⟩,⟨⟨(R u91 Z548 91),Z3874,(R u91 Z548 91),(R u91 Z548 91)⟩,⟨Z1330,Z5146,Z1330,Z1330⟩,⟨(R u44 Z2171 44),Z5841,(R u44 Z2171 44),(R u44 Z2171 44)⟩,(R u121 Z2975 121)⟩,⟨⟨Z707,Z4272,Z707,Z707⟩,⟨Z1500,Z5326,Z1500,Z1500⟩,⟨Z2361,Z6232,Z2361,Z2361⟩,Z3201⟩,⟨⟨Z813,Z4568,Z813,Z813⟩,⟨(R u91 Z1597 91),Z5467,(R u91 Z1597 91),(R u91 Z1597 91)⟩,⟨(R u121 Z2516 121),(R (R Z6917 u6 6) u70 70),(R u121 Z2516 121),(R u121 Z2516 121)⟩,Z3384⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3472,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z894,Z4652,Z894,Z894⟩,⟨(R Z1658 u88 88),Z5500,(R Z1658 u88 88),(R Z1658 u88 88)⟩,⟨Z2594,(R (R Z6950 u6 6) u70 70),Z2594,Z2594⟩⟩,⟨⟨(R u65 Z434 65),Z3749,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R u85 (R Z1092 u69 69) 85),Z5065,(R u85 (R Z1092 u69 69) 85),(R u85 (R Z1092 u69 69) 85)⟩,⟨(R u37 Z1971 37),Z5751,(R u37 Z1971 37),(R u37 Z1971 37)⟩,⟨(R u120 Z2834 120),(R Z7792 u116 116),(R u120 Z2834 120),(R u120 Z2834 120)⟩⟩,⟨⟨Z612,Z4080,Z612,Z612⟩,⟨(R u91 Z1383 91),Z5177,(R u91 Z1383 91),(R u91 Z1383 91)⟩,⟨(R u44 Z2232 44),Z5974,(R u44 Z2232 44),(R u44 Z2232 44)⟩,(R u44 Z3069 44)⟩,⟨⟨Z748,Z4368,Z748,Z748⟩,⟨Z1524,Z5377,Z1524,Z1524⟩,⟨Z2404,(R (R Z6716 u6 6) u70 70),Z2404,Z2404⟩,Z3263⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3569,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z925,Z4910,Z925,Z925⟩,⟨Z1800,Z5616,Z1800,Z1800⟩,⟨Z2657,(R (R (R Z7005 u6 6) u70 70) u116 116),Z2657,Z2657⟩⟩,⟨⟨Z485,Z3794,Z485,Z485⟩,⟨(R Z1174 u21 21),Z5090,(R Z1174 u21 21),(R Z1174 u21 21)⟩,⟨(R u104 Z2048 104),Z5778,(R u104 Z2048 104),(R u104 Z2048 104)⟩,(R u121 Z2931 121)⟩,⟨⟨Z656,Z4148,Z656,Z656⟩,⟨(R u27 Z1400 27),Z5215,(R u27 Z1400 27),(R u27 Z1400 27)⟩,⟨(R u37 Z2285 37),(R (R Z6048 u6 6) u70 70),(R u37 Z2285 37),(R u37 Z2285 37)⟩,(R u121 Z3138 121)⟩,⟨⟨Z770,Z4440,Z770,Z770⟩,⟨Z1542,Z5401,Z1542,Z1542⟩,⟨Z2433,(R Z6852 u116 116),Z2433,Z2433⟩,(R u120 Z3292 120)⟩⟩,⟨⟨⟨(R u8 Z159 8),Z3615,(R u8 Z159 8),(R u8 Z159 8)⟩,⟨(R u91 Z967 91),Z4959,(R u91 Z967 91),(R u91 Z967 91)⟩,⟨(R u44 (R u34 Z1833 34) 44),Z5684,(R u44 (R u34 Z1833 34) 44),(R u44 (R u34 Z1833 34) 44)⟩,⟨(R u101 Z2734 101),(R (R Z7034 u6 6) u70 70),(R u101 Z2734 101),(R u101 Z2734 101)⟩⟩,⟨⟨Z507,Z3840,Z507,Z507⟩,⟨(R u24 (R u8 Z1218 8) 24),Z5116,(R u24 (R u8 Z1218 8) 24),(R u24 (R u8 Z1218 8) 24)⟩,⟨(R u44 Z2130 44),Z5814,(R u44 Z2130 44),(R u44 Z2130 44)⟩,(R u57 Z2947 57)⟩,⟨⟨Z684,Z4220,Z684,Z684⟩,⟨(R Z1469 u21 21),Z5296,(R Z1469 u21 21),(R Z1469 u21 21)⟩,⟨Z2345,(R (R Z6093 u6 6) u70 70),Z2345,Z2345⟩,Z3183⟩,⟨⟨Z789,Z4516,Z789,Z789⟩,⟨(R u27 Z1565 27),Z5447,(R u27 Z1565 27),(R u27 Z1565 27)⟩,⟨Z2465,(R (R Z6900 u6 6) u70 70),Z2465,Z2465⟩,Z3309⟩⟩,⟨⟨⟨(R u37 (R u1 Z212 1) 37),Z3661,(R u37 (R u1 Z212 1) 37),(R u37 (R u1 Z212 1) 37)⟩,⟨Z1013,Z5022,Z1013,Z1013⟩,⟨(R u101 Z1895 101),Z5715,(R u101 Z1895 101),(R u101 Z1895 101)⟩,⟨(R u120 Z2783 120),Z7406,(R u120 Z2783 120),(R u120 Z2783 120)⟩⟩,⟨⟨(R u91 Z557 91),Z3880,(R u91 Z557 91),(R u91 Z557 91)⟩,⟨Z1347,Z5152,Z1347,Z1347⟩,⟨Z2209,Z5846,Z2209,Z2209⟩,(R u121 Z2979 121)⟩,⟨⟨Z716,Z4288,Z716,Z716⟩,⟨Z1504,Z5334,Z1504,Z1504⟩,⟨Z2371,Z6338,Z2371,Z2371⟩,Z3205⟩,⟨⟨Z822,Z4588,Z822,Z822⟩,⟨(R u24 Z1621 24),Z5474,(R u24 Z1621 24),(R u24 Z1621 24)⟩,⟨(R u121 Z2529 121),(R (R Z6926 u6 6) u70 70),(R u121 Z2529 121),(R u121 Z2529 121)⟩,Z3412⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p30076 ok30076)
