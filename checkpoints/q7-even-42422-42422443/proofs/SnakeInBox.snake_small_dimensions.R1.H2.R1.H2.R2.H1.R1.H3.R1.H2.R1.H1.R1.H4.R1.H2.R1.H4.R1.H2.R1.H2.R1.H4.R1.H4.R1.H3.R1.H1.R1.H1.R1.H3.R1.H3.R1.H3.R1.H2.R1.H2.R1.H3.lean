import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1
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
private def s27615 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 109961767157790) (lf 57349) (lf 57349)) (node (lf 93696104730989123072213014) (lf 1071986465699643500) (lf 93696104730989123072213014) (lf 93696104730989123072213014)) (node (lf 52232909938719) (lf 9445723854422925869104) (lf 52232909938719) (lf 52232909938719)) (lf 9445881518900173848766)) (node (node (lf 1269907) (lf 1080980469271134236) (lf 1269907) (lf 1269907)) (node (lf 12819325103) (lf 8191345235418162102280) (lf 12819325103) (lf 12819325103)) (node (lf 2007277) (lf 8707863122861712195676) (lf 2007277) (lf 2007277)) (lf 3244321)) (node (node (lf 10537361549) (lf 630578722608611336) (lf 10537361549) (lf 10537361549)) (node (lf 127556839309448) (lf 8191345237617185357836) (lf 127556839309448) (lf 127556839309448)) (lf 1957999) (lf 3539307)) (node (node (lf 8265006124671624773784) (lf 1112518860668239898) (lf 8265006124671624773784) (lf 8265006124671624773784)) (node (lf 6376054807) (lf 792721500716531744) (lf 6376054807) (lf 6376054807)) (lf 2089207) (lf 1008913530592428078))) (node (node (node (lf 4764803079) (lf 16107307060) (lf 4764803079) (lf 4764803079)) (node (lf 4362543157) (lf 6493947543058389352456) (lf 4362543157) (lf 4362543157)) (node (lf 9371954918370892693662) (lf 1062957271447371844) (lf 9371954918370892693662) (lf 9371954918370892693662)) (lf 141304358969585)) (node (node (lf 5838725143) (lf 1135012667535654956) (lf 5838725143) (lf 5838725143)) (node (lf 141300197744801) (lf 7305604284502109274124) (lf 141300197744801) (lf 141300197744801)) (lf 131407143297191) (lf 3391803)) (node (node (lf 2214846491) (lf 1112511162878771208) (lf 2214846491) (lf 2214846491)) (node (lf 14832738501) (lf 7231844337501482516506) (lf 14832738501) (lf 14832738501)) (lf 9372026984762366017742) (lf 3219847)) (node (node (lf 1908921) (lf 1153057305031344160) (lf 1908921) (lf 1908921)) (node (lf 8120868889) (lf 8117459193125526880288) (lf 8120868889) (lf 8120868889)) (lf 8389615675) (lf 1116999922857476160))) (node (node (node (lf 110510650499207) (lf 136352864796792) (lf 110510650499207) (lf 110510650499207)) (node (lf 1564859) (lf 8560009900915381501960) (lf 1564859) (lf 1564859)) (node (lf 70925010313297) (lf 9445804930211334963268) (lf 70925010313297) (lf 70925010313297)) (lf 9482770504547611443392)) (node (node (lf 3825410057) (lf 1035937878343729216) (lf 3825410057) (lf 3825410057)) (node (lf 1630403) (lf 8781370831999322030092) (lf 1630403) (lf 1630403)) (lf 1974505) (lf 3162439)) (node (node (lf 999903581619609754) (lf 891789696731340812) (lf 999903581619609754) (lf 999903581619609754)) (node (lf 778319) (lf 9445525683944693301274) (lf 778319) (lf 778319)) (lf 1153054011731804336) (lf 107214061830190)) (node (node (lf 7449485359) (lf 135802840023108) (lf 7449485359) (lf 7449485359)) (node (lf 16846151899) (lf 8707863089876363362336) (lf 16846151899) (lf 16846151899)) (lf 114852675792889672658419804) (lf 1035951072684589152))) (node (node (node (lf 148437157003270) (lf 1144050654458658936) (lf 148437157003270) (lf 148437157003270)) (node (lf 16913006748) (lf 8560172030501967134728) (lf 16913006748) (lf 16913006748)) (node (lf 13060772241828601151522) (lf 9445795924111591833670) (lf 13060772241828601151522) (lf 13060772241828601151522)) (lf 3162383)) (node (node (lf 837756402579759250) (lf 136355549610104) (lf 837756402579759250) (lf 837756402579759250)) (node (lf 118210990497927) (lf 8707745985290935238668) (lf 118210990497927) (lf 118210990497927)) (lf 16040943843) (lf 3227993)) (node (node (lf 106113677910169) (lf 1153057303689166860) (lf 106113677910169) (lf 106113677910169)) (node (lf 14430134419) (lf 990876586591518746) (lf 14430134419) (lf 14430134419)) (lf 9224480056518695862450) (lf 878307490923020316)) (node (node (lf 16174686383) (lf 122053777408080) (lf 16174686383) (lf 16174686383)) (node (lf 139103322218715) (lf 8117459201921619902512) (lf 139103322218715) (lf 139103322218715)) (lf 16980484317) (lf 109961364504600)))) (node (node (node (node (lf 548871) (lf 131951999713310) (lf 548871) (lf 548871)) (node (lf 1515671) (lf 5903588682303826657288) (lf 1515671) (lf 1515671)) (node (lf 105784551419033653416149022) (lf 8707908134668730171440) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (lf 70927023841377)) (node (node (lf 14161240211) (lf 1135039057962696732) (lf 14161240211) (lf 14161240211)) (node (lf 17114325167) (lf 8560289124092278980616) (lf 17114325167) (lf 17114325167)) (node (lf 1892455) (lf 8781695135152958406748) (lf 1892455) (lf 1892455)) (lf 3440943)) (node (node (lf 14832345243) (lf 806232303356608520) (lf 14832345243) (lf 14832345243)) (node (lf 1486246157188972610) (lf 9445723834631716569100) (lf 1486246157188972610) (lf 1486246157188972610)) (lf 13503584176538450182222) (lf 3342701)) (node (node (lf 1368103) (lf 1112496870838009888) (lf 1368103) (lf 1368103)) (node (lf 1108007568553951382) (lf 8707655924293503942688) (lf 1108007568553951382) (lf 1108007568553951382)) (lf 8121131113) (lf 107215269134388))) (node (node (node (lf 11208302727) (lf 131953878761530) (lf 11208302727) (lf 11208302727)) (node (lf 8120705081) (lf 8117261021547782684680) (lf 8120705081) (lf 8120705081)) (node (lf 53332690051153) (lf 8560280149878373056580) (lf 53332690051153) (lf 53332690051153)) (lf 141304358772929)) (node (node (lf 14429659287) (lf 131956428505132) (lf 14429659287) (lf 14429659287)) (node (lf 12953460897) (lf 8559982881516640485388) (lf 12953460897) (lf 12953460897)) (lf 9076870068535266164902) (lf 3350935)) (node (node (lf 6375612447) (lf 1071931485487259656) (lf 6375612447) (lf 6375612447)) (node (lf 14832738445) (lf 8191075029336124031002) (lf 14832738445) (lf 14832738445)) (lf 9372026984762097385646) (lf 3441021)) (node (node (lf 15637880969) (lf 891811144321777712) (lf 15637880969) (lf 15637880969)) (node (lf 6376104027) (lf 990879885126402080) (lf 6376104027) (lf 6376104027)) (lf 16980599019) (lf 117661167542358))) (node (node (node (lf 13490069641) (lf 1008923973939626070) (lf 13490069641) (lf 13490069641)) (node (lf 2056379) (lf 7305703361494888349704) (lf 2056379) (lf 2056379)) (node (lf 6510223393) (lf 1062958370958999622) (lf 6510223393) (lf 6510223393)) (lf 3547567)) (node (node (lf 12416458905) (lf 1080987068756918336) (lf 12416458905) (lf 12416458905)) (node (lf 178126521409602) (lf 792710505600253964) (lf 178126521409602) (lf 178126521409602)) (lf 16712081641) (lf 3293511)) (node (node (lf 18144022470681) (lf 135799081926668) (lf 18144022470681) (lf 18144022470681)) (node (lf 16040845519) (lf 8191237158922709663770) (lf 16040845519) (lf 16040845519)) (lf 2023669) (lf 123158389719136)) (node (node (lf 12819243183) (lf 1112518863486812228) (lf 12819243183) (lf 12819243183)) (node (lf 9224371956933029675162) (lf 8781695102167609573408) (lf 9224371956933029675162) (lf 9224371956933029675162)) (lf 17249050875) (lf 1135030264486920288))) (node (node (node (lf 1216014783430770694) (lf 8264852997332330070040) (lf 1216014783430770694) (lf 1216014783430770694)) (node (lf 4362592287) (lf 891787498379329544) (lf 4362592287) (lf 4362592287)) (node (lf 15638225093) (lf 1071977664975962192) (lf 15638225093) (lf 15638225093)) (lf 3293455)) (node (node (lf 981886983952621714) (lf 1080987070233313366) (lf 981886983952621714) (lf 981886983952621714)) (node (lf 8486430125394151096454) (lf 8117459182130410602508) (lf 8486430125394151096454) (lf 8486430125394151096454)) (lf 2056427) (lf 3293533)) (node (node (lf 123708011454623) (lf 1112477079225761818) (lf 123708011454623) (lf 123708011454623)) (node (lf 6241820741) (lf 1071941381092147226) (lf 6241820741) (lf 6241820741)) (lf 8389566517) (lf 1116999920441557020)) (node (node (lf 12953460881) (lf 129754385449040) (lf 12953460881) (lf 12953460881)) (node (lf 123709890928797) (lf 8781541988576371720240) (lf 123709890928797) (lf 123709890928797)) (lf 115457138711704186634747998) (lf 1143997877900525592)))) (node (node (node (node (lf 1597575) (lf 13422952492) (lf 1597575) (lf 1597575)) (node (lf 1466519) (lf 630578719991365640) (lf 1466519) (lf 1466519)) (node (lf 123710025162911) (lf 891820483728162884) (lf 123710025162911) (lf 123710025162911)) (lf 70927023611969)) (node (node (lf 14295474329) (lf 1008916278297755678) (lf 14295474329) (lf 14295474329)) (node (lf 70922862469153) (lf 8781695088973470040072) (lf 70922862469153) (lf 70922862469153)) (node (lf 61029942616103) (lf 8707908159957497610334) (lf 61029942616103) (lf 61029942616103)) (lf 3391797)) (node (node (lf 10805813389) (lf 882803942382665736) (lf 10805813389) (lf 10805813389)) (node (lf 1925325) (lf 9445732841830971326476) (lf 1925325) (lf 1925325)) (lf 132507192090855) (lf 3482023)) (node (node (lf 15503581351) (lf 990890335050367008) (lf 15503581351) (lf 15503581351)) (node (lf 6510272597) (lf 882793493264105504) (lf 6510272597) (lf 6510272597)) (lf 141303956283625) (lf 1116999922454822970))) (node (node (node (lf 891803995751907463) (lf 1116998270368809024) (lf 891803995751907463) (lf 891803995751907463)) (node (lf 16711688377) (lf 8781343808202534502408) (lf 16711688377) (lf 16711688377)) (node (lf 8657838175) (lf 8707863109667572662340) (lf 8657838175) (lf 8657838175)) (lf 141304224686273)) (node (node (lf 14429708439) (lf 1135043453861691436) (lf 14429708439) (lf 14429708439)) (node (lf 141300197695649) (lf 6493974566855176880140) (lf 141300197695649) (lf 141300197695649)) (lf 24160051302) (lf 3522881)) (node (node (lf 105014166282395) (lf 1153057303420731400) (lf 105014166282395) (lf 105014166282395)) (node (lf 5436465223) (lf 7231916395095520575514) (lf 5436465223) (lf 5436465223)) (lf 132507192107185) (lf 3408255)) (node (node (lf 15704998062) (lf 999897535378866224) (lf 15704998062) (lf 15704998062)) (node (lf 6376087579) (lf 1071944679627030560) (lf 6376087579) (lf 6376087579)) (lf 17114816731) (lf 136352865214584))) (node (node (node (lf 24740957888517) (lf 1117015862554853472) (lf 24740957888517) (lf 24740957888517)) (node (lf 16980123835) (lf 8560081958509419560968) (lf 16980123835) (lf 16980123835)) (node (lf 123710025212065) (lf 8707854103567829532742) (lf 123710025212065) (lf 123710025212065)) (lf 3227913)) (node (node (lf 32437673631771) (lf 1144046259633373248) (lf 32437673631771) (lf 32437673631771)) (node (lf 14295834821) (lf 8707655913298387664908) (lf 14295834821) (lf 14295834821)) (lf 7449976939) (lf 3244363)) (node (node (lf 35736342732825) (lf 1112511163147206668) (lf 35736342732825) (lf 35736342732825)) (node (lf 184724396580942) (lf 9445615755937240875034) (lf 184724396580942) (lf 184724396580942)) (lf 2023651) (lf 136352529252472)) (node (node (lf 16040583343) (lf 135802974240838) (lf 16040583343) (lf 16040583343)) (node (lf 68725987057749) (lf 882802289357127728) (lf 68725987057749) (lf 68725987057749)) (lf 141304224719069) (lf 136355549569144))) (node (node (node (lf 97317584773257) (lf 1117002668952191000) (lf 97317584773257) (lf 97317584773257)) (node (lf 8523341883) (lf 8781541966586139164680) (lf 8523341883) (lf 8523341883)) (node (lf 1859781) (lf 1071978764487606352) (lf 1859781) (lf 1859781)) (lf 3277083)) (node (node (lf 51129237069837) (lf 1135039062526099552) (lf 51129237069837) (lf 51129237069837)) (node (lf 110514274869385) (lf 8781541968785162420236) (lf 110514274869385) (lf 110514274869385)) (lf 200118431989804) (lf 3244383)) (node (node (lf 123705863938193) (lf 1112496870435356698) (lf 123705863938193) (lf 123705863938193)) (node (lf 134705007206597) (lf 8781641055673546145818) (lf 134705007206597) (lf 134705007206597)) (lf 2072821) (lf 1008913529518686238)) (node (node (lf 1080969475564880016) (lf 140754065293392) (lf 1080969475564880016) (lf 1080969475564880016)) (node (lf 9298167940976811344028) (lf 1044931877553176624) (lf 9298167940976811344028) (lf 9298167940976811344028)) (lf 141304358985967) (lf 1008892088102420508)))) (node (node (node (node (lf 4630585349) (lf 109962840899630) (lf 4630585349) (lf 4630585349)) (node (lf 1368215) (lf 8707493781512778776584) (lf 1368215) (lf 1368215)) (node (lf 9371954918371161194702) (lf 9445624786226239815748) (lf 9371954918371161194702) (lf 9371954918371161194702)) (lf 70926620958785)) (node (node (lf 14228357266) (lf 1117024659587399710) (lf 14228357266) (lf 14228357266)) (node (lf 11806492703664705503264) (lf 9445804897225986129928) (lf 11806492703664705503264) (lf 11806492703664705503264)) (node (lf 131407277777095) (lf 8781713156148537688168) (lf 131407277777095) (lf 131407277777095)) (lf 3408183)) (node (node (lf 14832345229) (lf 74774777298952) (lf 14832345229) (lf 14832345229)) (node (lf 1794243) (lf 8781713105571002810380) (lf 1794243) (lf 1794243)) (lf 140203907735727) (lf 3252619)) (node (node (lf 1515697) (lf 1112518861070893088) (lf 1515697) (lf 1515697)) (node (lf 6510272537) (lf 8707745996286051516448) (lf 6510272537) (lf 6510272537)) (lf 1153058410315284664) (lf 1008913531800387648))) (node (node (node (lf 145137145552902) (lf 117661167124566) (lf 145137145552902) (lf 145137145552902)) (node (lf 1531963) (lf 7305631303900850290696) (lf 1531963) (lf 1531963)) (node (lf 70925010329633) (lf 8781695121958818873412) (lf 70925010329633) (lf 70925010329633)) (lf 9482770506747171700960)) (node (node (lf 2214797335) (lf 1117002670428586030) (lf 2214797335) (lf 2214797335)) (node (lf 581699) (lf 8117288045344570212364) (lf 581699) (lf 581699)) (lf 16712016103) (lf 3227973)) (node (node (lf 122608365592731) (lf 806241099718197260) (lf 122608365592731) (lf 122608365592731)) (node (lf 6375989319) (lf 8191147086930162090010) (lf 6375989319) (lf 6375989319)) (lf 141303419347121) (lf 107212585435160)) (node (node (lf 1433647) (lf 1153019922709741616) (lf 1433647) (lf 1433647)) (node (lf 14832853203) (lf 8707854082677108604960) (lf 14832853203) (lf 14832853203)) (lf 2072701) (lf 1008922877850550356))) (node (node (node (lf 10470162573) (lf 136355549151352) (lf 10470162573) (lf 10470162573)) (node (lf 16913006778) (lf 7305793433487435923464) (lf 16913006778) (lf 16913006778)) (node (lf 123709958095008) (lf 8781650087062056714310) (lf 123709958095008) (lf 123709958095008)) (lf 3244301)) (node (node (lf 10404369013426501156891) (lf 131956429357152) (lf 10404369013426501156891) (lf 10404369013426501156891)) (node (lf 12027664488512300269574) (lf 882782498147827724) (lf 12027664488512300269574) (lf 12027664488512300269574)) (lf 16040960235) (lf 3244369)) (node (node (lf 10625756950164884652056) (lf 1112518859728715788) (lf 10625756950164884652056) (lf 10625756950164884652056)) (node (lf 14430150867) (lf 8560181047596826542106) (lf 14430150867) (lf 14430150867)) (lf 2056371) (lf 954870333587488792)) (node (node (lf 167129056133164) (lf 120958292295760) (lf 167129056133164) (lf 167129056133164)) (node (lf 12839492374438441861148) (lf 8707746005082144538672) (lf 12839492374438441861148) (lf 12839492374438441861148)) (lf 17249050845) (lf 1144050657881211000))) (node (node (node (lf 96767761850504) (lf 8264852999531353325596) (lf 96767761850504) (lf 96767761850504)) (node (lf 12953575611) (lf 1044909887320621064) (lf 12953575611) (lf 12953575611)) (node (lf 16443580613) (lf 1071986461069115472) (lf 16443580613) (lf 16443580613)) (lf 3440927)) (node (node (lf 10805813403) (lf 1144050660901109880) (lf 10805813403) (lf 10805813403)) (node (lf 110514207752328) (lf 1044912086343876620) (lf 110514207752328) (lf 110514207752328)) (lf 16980517101) (lf 3514795)) (node (node (lf 123708011454617) (lf 135800021450778) (lf 123708011454617) (lf 123708011454617)) (node (lf 1098999269653364932) (lf 8781713113267584204826) (lf 1098999269653364932) (lf 1098999269653364932)) (lf 1040503) (lf 16106676268)) (node (node (lf 1466515) (lf 1153057309057876060) (lf 1466515) (lf 1466515)) (node (lf 1826911) (lf 8191345257408394657840) (lf 1826911) (lf 1826911)) (lf 140203773386943) (lf 1144000076923781148))))) (node (node (node (node (node (lf 155653) (lf 954849992085504030) (lf 155653) (lf 155653)) (node (lf 1515699) (lf 1112519965682810988) (lf 1515699) (lf 1515699)) (node (lf 69825364451359) (lf 8560289146082511536176) (lf 69825364451359) (lf 69825364451359)) (lf 9408965512754617893054)) (node (node (lf 1728659) (lf 1080981568782778396) (lf 1728659) (lf 1728659)) (node (lf 12819325087) (lf 8560280116893024223240) (lf 12819325087) (lf 12819325087)) (node (lf 1941701) (lf 8781650099156684619868) (lf 1941701) (lf 1941701)) (lf 3277089)) (node (node (lf 1286299) (lf 1112466082901360648) (lf 1286299) (lf 1286299)) (node (lf 745551) (lf 8560280119092047478796) (lf 745551) (lf 745551)) (lf 61030076833839) (lf 3178861)) (node (node (lf 8265006124671624773776) (lf 1112519960179884058) (lf 8265006124671624773776) (lf 8265006124671624773776)) (node (lf 122609976631495) (lf 8117360113933724549152) (lf 122609976631495) (lf 122609976631495)) (lf 2023655) (lf 131953072824366))) (node (node (node (lf 188423) (lf 864793392700719162) (lf 188423) (lf 188423)) (node (lf 3825639449) (lf 7231817306008113594376) (lf 3825639449) (lf 3825639449)) (node (lf 9371950412022486253726) (lf 1071964470836330564) (lf 9371950412022486253726) (lf 9371950412022486253726)) (lf 141304358969537)) (node (node (lf 10268893331) (lf 1144019866924613676) (lf 10268893331) (lf 10268893331)) (node (lf 12953526449) (lf 693631313797922828) (lf 12953526449) (lf 12953526449)) (lf 9076870068535266394310) (lf 3440955)) (node (node (lf 52229017165851) (lf 1112516660436992008) (lf 52229017165851) (lf 52229017165851)) (node (lf 15906480325) (lf 7305631313796454940698) (lf 15906480325) (lf 15906480325)) (lf 9372026984762366017710) (lf 3375485)) (node (node (lf 1908873) (lf 882802288551682096) (lf 1908873) (lf 1908873)) (node (lf 8120967193) (lf 8707755003485306273824) (lf 8120967193) (lf 8120967193)) (lf 8523833403) (lf 1135014321366990912))) (node (node (node (lf 10268778631) (lf 138551888052348) (lf 10268778631) (lf 10268778631)) (node (lf 12819325083) (lf 8707583853505326350344) (lf 12819325083) (lf 12819325083)) (node (lf 53332555735073) (lf 990900775847329862) (lf 53332555735073) (lf 53332555735073)) (lf 9482761497348356702400)) (node (node (lf 10805780631) (lf 1117002671636545600) (lf 10805780631) (lf 10805780631)) (node (lf 1728707) (lf 9445453618654073847820) (lf 1728707) (lf 1728707)) (lf 16712016073) (lf 3211591)) (node (node (lf 999903581619609750) (lf 891811141905858572) (lf 999903581619609750) (lf 999903581619609750)) (node (lf 909391) (lf 7305793443383040573466) (lf 909391) (lf 909391)) (lf 1153054011597586608) (lf 107214867136570)) (node (node (lf 7449468967) (lf 1112510067393658948) (lf 7449468967) (lf 7449468967)) (node (lf 14967070875) (lf 8781650066171335786528) (lf 14967070875) (lf 14967070875)) (lf 14020102025499227619436) (lf 131956428505155))) (node (node (node (lf 148439304486918) (lf 1144052853481914492) (lf 148439304486918) (lf 148439304486918)) (node (lf 1564735) (lf 8707745983091911983112) (lf 1564735) (lf 1564735)) (node (lf 1892579) (lf 999920069864292432) (lf 1892579) (lf 1892579)) (lf 3211535)) (node (node (lf 981871590655615122) (lf 1080981572540874836) (lf 981871590655615122) (lf 981871590655615122)) (node (lf 127008023044231) (lf 8781532961585907662860) (lf 127008023044231) (lf 127008023044231)) (lf 16846282987) (lf 3178845)) (node (node (lf 123705863954585) (lf 720660606197432346) (lf 123705863954585) (lf 123705863954585)) (node (lf 14698569875) (lf 999883785980477466) (lf 14698569875) (lf 14698569875)) (lf 8389599349) (lf 109964250284060)) (node (node (lf 106114751783057) (lf 135804584968272) (lf 106114751783057) (lf 106114751783057)) (node (lf 139103053766869) (lf 8191246178216592326704) (lf 139103053766869) (lf 139103053766869)) (lf 9445872513900345131228) (lf 131951597060120)))) (node (node (node (node (lf 548883) (lf 1116979578671136798) (lf 548883) (lf 548883)) (node (lf 2023609) (lf 6493884492663606050824) (lf 2023609) (lf 2023609)) (node (lf 105785658228184424664121374) (lf 9445777897618454413360) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (lf 70927023841345)) (node (node (lf 10537345171) (lf 131951998894110) (lf 10537345171) (lf 10537345171)) (node (lf 17114325151) (lf 8707863076682223829000) (lf 17114325151) (lf 17114325151)) (node (lf 61029942616163) (lf 8781713149551467921500) (lf 61029942616163) (lf 61029942616163)) (lf 3522863)) (node (node (lf 10805813389) (lf 1112477078017802248) (lf 10805813389) (lf 10805813389)) (node (lf 1695949) (lf 8560289126291302236172) (lf 1695949) (lf 1695949)) (lf 13503516619794991923246) (lf 3211631)) (node (node (lf 6912598055) (lf 1112497970349654048) (lf 6912598055) (lf 6912598055)) (node (lf 1108003719927611542) (lf 8781442900588476366880) (lf 1108003719927611542) (lf 1108003719927611542)) (lf 8658034793) (lf 136352529055796))) (node (node (node (lf 13355786375) (lf 109964048859200) (lf 13355786375) (lf 13355786375)) (node (lf 8120639513) (lf 8191047997842755108872) (lf 8120639513) (lf 8120639513)) (node (lf 70925010329693) (lf 8707854102468317904964) (lf 70925010329693) (lf 70925010329693)) (lf 141304224751857)) (node (node (lf 10671546515) (lf 136355548954668) (lf 10671546515) (lf 10671546515)) (node (lf 17248559281) (lf 8707556834106585333772) (lf 17248559281) (lf 17248559281)) (lf 9076870067985174806694) (lf 3375425)) (node (node (lf 6375596059) (lf 1071955126732570632) (lf 6375596059) (lf 6375596059)) (node (lf 15906480269) (lf 8560009910810986151962) (lf 15906480269) (lf 15906480269)) (lf 9372022478413690945710) (lf 3539325)) (node (node (lf 1044936280432230536) (lf 1112497971423395888) (lf 1044936280432230536) (lf 1044936280432230536)) (node (lf 6241869907) (lf 999887084515360800) (lf 6241869907) (lf 6241869907)) (lf 16980599003) (lf 123158725681248))) (node (node (node (lf 13490135177) (lf 131955757809750) (lf 13490135177) (lf 13490135177)) (node (lf 16845856923) (lf 792708306576998408) (lf 16845856923) (lf 16845856923)) (node (lf 8657838113) (lf 1071965570347958342) (lf 8657838113) (lf 8657838113)) (lf 3383707)) (node (node (lf 12416393353) (lf 9150593972437638709312) (lf 12416393353) (lf 12416393353)) (node (lf 1459212463387459588) (lf 8117360102938608271372) (lf 1459212463387459588) (lf 1459212463387459588)) (lf 16175145161) (lf 3342663)) (node (node (lf 35736342749213) (lf 990890333708189708) (lf 35736342749213) (lf 35736342749213)) (node (lf 184724396580942) (lf 8560172040397571784730) (lf 184724396580942) (lf 184724396580942)) (lf 2056437) (lf 126456924602470)) (node (node (lf 16040468655) (lf 1153029268759904324) (lf 16040468655) (lf 16040468655)) (node (lf 1810525) (lf 8781713116566119088160) (lf 1810525) (lf 1810525)) (lf 139105067180253) (lf 1144037463741677664))) (node (node (node (lf 88520417976457) (lf 131951596240920) (lf 88520417976457) (lf 88520417976457)) (node (lf 8523358271) (lf 8117459179931387346952) (lf 8523358271) (lf 8523358271)) (node (lf 1908963) (lf 1153042459476590672) (lf 1908963) (lf 1908963)) (lf 3326223)) (node (node (lf 1286173) (lf 9150621006130030886998) (lf 1286173) (lf 1286173)) (node (lf 8486466154191170060422) (lf 8191246158425383026700) (lf 8486466154191170060422) (lf 8486466154191170060422)) (lf 1941613) (lf 3342685)) (node (node (lf 106113677893785) (lf 806241100657721370) (lf 106113677893785) (lf 106113677893785)) (node (lf 121510330785989) (lf 1153006175592775706) (lf 121510330785989) (lf 121510330785989)) (lf 16980582645) (lf 878307491057238046)) (node (node (lf 16174817457) (lf 135805524607056) (lf 16174817457) (lf 16174817457)) (node (lf 139103322218701) (lf 9445624775231123537968) (lf 139103322218701) (lf 139103322218701)) (lf 115457138711704186634747966) (lf 711654512695427100)))) (node (node (node (node (lf 1597587) (lf 117657408553004) (lf 1597587) (lf 1597587)) (node (lf 1564839) (lf 8117197971152999383048) (lf 1564839) (lf 1564839)) (node (lf 140202833862815) (lf 8117459212916736180292) (lf 140202833862815) (lf 140202833862815)) (lf 70926889590881)) (node (node (lf 10470228114) (lf 8265105202209998159902) (lf 10470228114) (lf 10470228114)) (node (lf 11806208975238511067168) (lf 9445777875628221857800) (lf 11806208975238511067168) (lf 11806208975238511067168)) (node (lf 57731273252903) (lf 8781695136252470034526) (lf 57731273252903) (lf 57731273252903)) (lf 3424565)) (node (node (lf 121506840682637) (lf 1112496869227397128) (lf 121506840682637) (lf 121506840682637)) (node (lf 1695939) (lf 8707908114877520871436) (lf 1695939) (lf 1695939)) (lf 140203907735787) (lf 3391859)) (node (node (lf 1450151) (lf 1112510064977739808) (lf 1450151) (lf 1450151)) (node (lf 8120885333) (lf 8117450185926272122912) (lf 8120885333) (lf 8120885333)) (lf 141303956185273) (lf 109964250579008))) (node (node (node (lf 1122313) (lf 1135012668878323776) (lf 1122313) (lf 1122313)) (node (lf 1515673) (lf 9445426594857286320136) (lf 1515673) (lf 1515673)) (node (lf 6510338081) (lf 8781650085962545086532) (lf 6510338081) (lf 6510338081)) (lf 141303956250849)) (node (node (lf 14429642887) (lf 1144050653250650156) (lf 14429642887) (lf 14429642887)) (node (lf 141300197630113) (lf 7231844329804901122060) (lf 141300197630113) (lf 141300197630113)) (lf 24160174185) (lf 3547567)) (node (node (lf 122606352326811) (lf 806229005090111500) (lf 122606352326811) (lf 122606352326811)) (node (lf 6376005711) (lf 7305703371390492999706) (lf 6376005711) (lf 6376005711)) (lf 141303419363561) (lf 3441023)) (node (node (lf 1917114) (lf 1112511165563125808) (lf 1917114) (lf 1917114)) (node (lf 6107586587) (lf 1153009474127659040) (lf 6107586587) (lf 6107586587)) (lf 17114816699) (lf 138551888470140))) (node (node (node (lf 147336437276676) (lf 1135030261064368224) (lf 147336437276676) (lf 147336437276676)) (node (lf 16980074653) (lf 8707655911099364409352) (lf 16980074653) (lf 16980074653)) (node (lf 141302345490593) (lf 8781641079862801956934) (lf 141302345490593) (lf 141302345490593)) (lf 3326217)) (node (node (lf 50029859676187) (lf 1008923977697722454) (lf 50029859676187) (lf 50029859676187)) (node (lf 954875284611965122) (lf 8781442889593360089100) (lf 954875284611965122) (lf 954875284611965122)) (lf 7315742819) (lf 3342667)) (node (node (lf 53328528777241) (lf 1044933529236733964) (lf 53328528777241) (lf 53328528777241)) (node (lf 184724396580942) (lf 891797393983979546) (lf 184724396580942) (lf 184724396580942)) (lf 2023635) (lf 139651064135806)) (node (node (lf 1071961176731410598) (lf 1112510067527876678) (lf 1071961176731410598) (lf 1071961176731410598)) (node (lf 68725987057693) (lf 8117450194722365145136) (lf 68725987057693) (lf 68725987057693)) (lf 17249050869) (lf 138554572824700))) (node (node (node (lf 87970662154376) (lf 1080981568514342936) (lf 87970662154376) (lf 87970662154376)) (node (lf 4228243487) (lf 9445624753240890982408) (lf 4228243487) (lf 4228243487)) (node (lf 16443613417) (lf 1153043558988234832) (lf 16443613417) (lf 16443613417)) (lf 3326235)) (node (node (lf 51129505521677) (lf 1144046261780856928) (lf 51129505521677) (lf 51129505521677)) (node (lf 128106595147913) (lf 9445624755439914237964) (lf 128106595147913) (lf 128106595147913)) (lf 1639378441399517228) (lf 3277151)) (node (node (lf 123708011454621) (lf 891797393312735258) (lf 123708011454621) (lf 123708011454621)) (node (lf 14832804037) (lf 8707863086577828479002) (lf 14832804037) (lf 14832804037)) (lf 16980549845) (lf 131951999082526)) (node (node (lf 434227) (lf 1062970470351863900) (lf 434227) (lf 434227)) (node (lf 9298167940976811278492) (lf 1062946276331094064) (lf 9298167940976811278492) (lf 9298167940976811278492)) (lf 141304358887647) (lf 131951865495580)))) (node (node (node (node (lf 4630618117) (lf 131953073455150) (lf 4630618117) (lf 4630618117)) (node (lf 2023591) (lf 8781280757807751200776) (lf 2023591) (lf 2023591)) (node (lf 8265145767599913156766) (lf 990899676335702084) (lf 8265145767599913156766) (lf 8265145767599913156766)) (lf 14167680482238421467232)) (node (node (lf 14228357272) (lf 16106553388) (lf 14228357272) (lf 14228357272)) (node (lf 11806492703664302850080) (lf 5903651734897633214476) (lf 11806492703664302850080) (lf 11806492703664302850080)) (node (lf 131407277777063) (lf 9445804952201567518828) (lf 131407277777063) (lf 131407277777063)) (lf 3424567)) (node (node (lf 1810589) (lf 135798813491208) (lf 1810589) (lf 1810589)) (node (lf 1925315) (lf 9445795892225754628108) (lf 1925315) (lf 1925315)) (lf 132507191861423) (lf 3408249)) (node (node (lf 1450121) (lf 1071944679626792992) (lf 1450121) (lf 1450121)) (node (lf 8120885273) (lf 8781532972581023940640) (lf 8120885273) (lf 8120885273)) (lf 1121531563521933496) (lf 1035935129564659776))) (node (node (node (lf 145137145552900) (lf 123158725263456) (lf 145137145552900) (lf 145137145552900)) (node (lf 1414164371814629402) (lf 720650712538939400) (lf 1414164371814629402) (lf 1414164371814629402)) (node (lf 6510321745) (lf 9445777908613570691140) (lf 6510321745) (lf 6510321745)) (lf 9482770506747171700928)) (node (node (lf 1677910025) (lf 1144024268192858158) (lf 1677910025) (lf 1677910025)) (node (lf 680003) (lf 8191075021639542636556) (lf 680003) (lf 680003)) (lf 15638257865) (lf 3260741)) (node (node (lf 855771900802187414) (lf 1112485874379390988) (lf 855771900802187414) (lf 855771900802187414)) (node (lf 7449731143) (lf 8560081968405024210970) (lf 7449731143) (lf 7449731143)) (lf 1153054011731837160) (lf 107212853870620)) (node (node (lf 3288719399) (lf 1153057306105086000) (lf 3288719399) (lf 3288719399)) (node (lf 16846135515) (lf 8781641058972081029152) (lf 16846135515) (lf 16846135515)) (lf 68727732019293) (lf 1117009268907638868))) (node (node (node (lf 112160656195725) (lf 138554572406908) (lf 112160656195725) (lf 112160656195725)) (node (lf 138551351525532) (lf 882780299124572168) (lf 138551351525532) (lf 138551351525532)) (node (lf 1153045214564941984) (lf 9445732873716808532038) (lf 1153045214564941984) (lf 1153045214564941984)) (lf 3260685)) (node (node (lf 10404369013426366930962) (lf 1117015866312949856) (lf 10404369013426366930962) (lf 10404369013426366930962)) (node (lf 12027736546106338197510) (lf 8117450174931155845132) (lf 12027736546106338197510) (lf 12027736546106338197510)) (lf 15906726115) (lf 3260753)) (node (node (lf 10625756967207516225560) (lf 1071955127001006092) (lf 10625756967207516225560) (lf 10625756967207516225560)) (node (lf 14698586323) (lf 8707755000186771390490) (lf 14698586323) (lf 14698586323)) (lf 1859795) (lf 1008913529116033048)) (node (node (lf 167130062790700) (lf 135804450734160) (lf 167130062790700) (lf 167130062790700)) (node (lf 12839492372788973043740) (lf 8781532981377116962864) (lf 12839492372788973043740) (lf 12839492372788973043740)) (lf 139104664527069) (lf 1144052856904466556))) (node (node (node (lf 792721505079361672) (lf 131951864676380) (lf 792721505079361672) (lf 792721505079361672)) (node (lf 12953575599) (lf 1062924286098538504) (lf 12953575599) (lf 12953575599)) (node (lf 2007273) (lf 1153051255569743952) (lf 2007273) (lf 2007273)) (lf 3490079)) (node (node (lf 88521223397517) (lf 1144052859924365436) (lf 88521223397517) (lf 88521223397517)) (node (lf 1044945627757707400) (lf 1062926485121794060) (lf 1044945627757707400) (lf 1044945627757707400)) (lf 16175177933) (lf 3195235)) (node (node (lf 123708011454609) (lf 990890334647713818) (lf 123708011454609) (lf 123708011454609)) (node (lf 1761367) (lf 9445795899922336022554) (lf 1761367) (lf 1761367)) (lf 974951) (lf 136352529055788)) (node (node (lf 169328549208114) (lf 1062971569863491678) (lf 169328549208114) (lf 169328549208114)) (node (lf 69825498701911) (lf 8560280138883256778800) (lf 69825498701911) (lf 69825498701911)) (lf 9445881521099734106334) (lf 86871082631198))))) (node (node (node (node (node (lf 548869) (lf 963857191340261406) (lf 548869) (lf 548869)) (node (lf 1564857) (lf 1153051258992459884) (lf 1564857) (lf 1564857)) (node (lf 69825364418591) (lf 8781650074967428808752) (lf 69825364418591) (lf 69825364418591)) (lf 2105473)) (node (node (lf 10403111059) (lf 1080987066340999196) (lf 10403111059) (lf 10403111059)) (node (lf 17114325179) (lf 8707854069482969071624) (lf 17114325179) (lf 17114325179)) (node (lf 2007237) (lf 9445732885811436437596) (lf 2007237) (lf 2007237)) (lf 3326241)) (node (node (lf 14832345243) (lf 806229004821676040) (lf 14832345243) (lf 14832345243)) (node (lf 876623) (lf 8707854071681992327180) (lf 876623) (lf 876623)) (lf 69826438324271) (lf 3195245)) (node (node (lf 8265006124671624741008) (lf 806241101060374560) (lf 8265006124671624741008) (lf 8265006124671624741008)) (node (lf 122609976533143) (lf 8191147090228696973344) (lf 122609976533143) (lf 122609976533143)) (lf 2023639) (lf 1116999921649516590))) (node (node (node (lf 581639) (lf 109963646206010) (lf 581639) (lf 581639)) (node (lf 8120639541) (lf 7305604282303086018568) (lf 8120639541) (lf 8120639541)) (node (lf 1843297) (lf 1153029265336959044) (lf 1843297) (lf 1843297)) (lf 141304358904033)) (node (node (lf 10671562903) (lf 16107765804) (lf 10671562903) (lf 10671562903)) (node (lf 12953526433) (lf 8117261023746805940236) (lf 12953526433) (lf 12953526433)) (lf 9076870068535266394278) (lf 3506491)) (node (node (lf 2214846487) (lf 1062947927477813256) (lf 2214846487) (lf 2214846487)) (node (lf 13758931085) (lf 720660608143589402) (lf 13758931085) (lf 13758931085)) (lf 8855513644349823500462) (lf 3391869)) (node (node (lf 12416589961) (lf 882802291974373424) (lf 12416589961) (lf 12416589961)) (node (lf 1549304248956256280) (lf 8781541979780278698016) (lf 1549304248956256280) (lf 1549304248956256280)) (lf 8255266875) (lf 1144021520621748288))) (node (node (node (lf 10268844169) (lf 139651399680126) (lf 10268844169) (lf 10268844169)) (node (lf 16845889723) (lf 8781370829800298774536) (lf 16845889723) (lf 16845889723)) (node (lf 70925010313249) (lf 999907975236288582) (lf 70925010313249) (lf 70925010313249)) (lf 3252619)) (node (node (lf 10268893321) (lf 1135017070146060352) (lf 10268893321) (lf 10268893321)) (node (lf 1859779) (lf 7231916387398939181068) (lf 1859779) (lf 1859779)) (lf 2040041) (lf 3227975)) (node (node (lf 999903581552459926) (lf 1112497969007476748) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 14966972615) (lf 882790194729222170) (lf 14966972615) (lf 14966972615)) (lf 1007733) (lf 107215269789760)) (node (node (lf 7449600047) (lf 1112511166905303108) (lf 7449600047) (lf 7449600047)) (node (lf 14698569883) (lf 9445732852826087604256) (lf 14698569883) (lf 14698569883)) (lf 14020102025499227619420) (lf 131956429316192))) (node (node (node (lf 148439304617990) (lf 702645107706527768) (lf 148439304617990) (lf 148439304617990)) (node (lf 4362592315) (lf 8781532959386884407304) (lf 4362592315) (lf 4362592315)) (node (lf 15772475619) (lf 1044956066809086032) (lf 15772475619) (lf 15772475619)) (lf 3244303)) (node (node (lf 981886983952629915) (lf 1080987070099095636) (lf 981886983952629915) (lf 981886983952629915)) (node (lf 8486466157489772093634) (lf 9445615748240659480588) (lf 8486466157489772093634) (lf 8486466157489772093634)) (lf 1958123) (lf 3195229)) (node (node (lf 106113677910161) (lf 806232304564568090) (lf 106113677910161) (lf 106113677910161)) (node (lf 8043744303020015894674) (lf 1044919782925271066) (lf 8043744303020015894674) (lf 8043744303020015894674)) (lf 8121131061) (lf 1008913529384468508)) (node (node (lf 132504104607919) (lf 127555362160720) (lf 132504104607919) (lf 132504104607919)) (node (lf 123709890928845) (lf 8560181059691454447664) (lf 123709890928845) (lf 123709890928845)) (lf 2089087) (lf 1116976280136253464)))) (node (node (node (node (lf 548899) (lf 1134993977180651550) (lf 548899) (lf 548899)) (node (lf 1564851) (lf 7231754255613330292744) (lf 1564851) (lf 1564851)) (node (lf 123710025195679) (lf 9445795912016963928112) (lf 123710025195679) (lf 123710025195679)) (lf 70927023808609)) (node (node (lf 14295441555) (lf 8265006123018195828766) (lf 14295441555) (lf 14295441555)) (node (lf 1581121) (lf 8781650052977196253192) (lf 1581121) (lf 1581121)) (node (lf 57731273482311) (lf 9445795936206219739228) (lf 57731273482311) (lf 57731273482311)) (lf 3309873)) (node (node (lf 1319069) (lf 806241099449761800) (lf 1319069) (lf 1319069)) (node (lf 1679555) (lf 8707863078881247084556) (lf 1679555) (lf 1679555)) (lf 13503584176538449985582) (lf 3285391)) (node (node (lf 1433767) (lf 98417028759584) (lf 1433767) (lf 1433767)) (node (lf 1108007568553853078) (lf 9445525687243228184608) (lf 1108007568553853078) (lf 1108007568553853078)) (lf 8121032761) (lf 878307492936286266))) (node (node (node (lf 13355901063) (lf 1008911879311720512) (lf 13355901063) (lf 13355901063)) (node (lf 1581241) (lf 8559982879317617229832) (lf 1581241) (lf 1581241)) (node (lf 53332690051105) (lf 8781641078763290329156) (lf 53332690051105) (lf 53332690051105)) (lf 141304224751809)) (node (node (lf 14429642899) (lf 138554572242988) (lf 14429642899) (lf 14429642899)) (node (lf 17248559265) (lf 8781343810401557757964) (lf 17248559265) (lf 17248559265)) (lf 1908841) (lf 3408193)) (node (node (lf 86441664369572614550798358) (lf 1112519958971924488) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (node (lf 1062970472097415308) (lf 8707583863400931000346) (lf 1062970472097415308) (lf 1062970472097415308)) (lf 132507192107241) (lf 3359103)) (node (node (lf 1523886) (lf 135801497845808) (lf 1523886) (lf 1523886)) (node (lf 8255152219) (lf 1044923081460154400) (lf 8255152219) (lf 8255152219)) (lf 16980598971) (lf 126457260564582))) (node (node (node (lf 900803498022609030) (lf 1144031962760986710) (lf 900803498022609030) (lf 900803498022609030)) (node (lf 12819325083) (lf 8117360100739585015816) (lf 12819325083) (lf 12819325083)) (node (lf 70925010214945) (lf 1153030364848586822) (lf 70925010214945) (lf 70925010214945)) (lf 3178761)) (node (node (lf 828750302635278472) (lf 1117024661869101120) (lf 828750302635278472) (lf 828750302635278472)) (node (lf 178125514752004) (lf 8191147079233580695564) (lf 178125514752004) (lf 178125514752004)) (lf 16712016073) (lf 3162443)) (node (node (lf 53328528793629) (lf 1112510063635562508) (lf 53328528793629) (lf 53328528793629)) (node (lf 184724396580942) (lf 8707745992987516633114) (lf 184724396580942) (lf 184724396580942)) (lf 2007251) (lf 16107307075)) (node (node (lf 131404458762415) (lf 1153057307447263300) (lf 131404458762415) (lf 131404458762415)) (node (lf 68725718605909) (lf 9445795903220870905888) (lf 68725718605909) (lf 68725718605909)) (lf 16980599021) (lf 1117019164512288870))) (node (node (node (lf 97316510998665) (lf 963880281621315608) (lf 97316510998665) (lf 97316510998665)) (node (lf 4228341807) (lf 8191246156226359771144) (lf 4228341807) (lf 4228341807)) (node (lf 15906660549) (lf 1044957166320730192) (lf 15906660549) (lf 15906660549)) (lf 3162395)) (node (node (lf 18143888236557) (lf 1117024663345496150) (lf 18143888236557) (lf 18143888236557)) (node (lf 8486466157489704943750) (lf 8560181039900245147660) (lf 8486466157489704943750) (lf 8486466157489704943750)) (lf 68726792478765) (lf 3162463)) (node (node (lf 123705863938201) (lf 1112485875318915098) (lf 123705863938201) (lf 123705863938201)) (node (lf 14832804051) (lf 8191345245313766752282) (lf 14832804051) (lf 14832804051)) (lf 2040053) (lf 109964250300446)) (node (node (lf 16174686353) (lf 135805658841168) (lf 16174686353) (lf 16174686353)) (node (lf 9298167940976811344076) (lf 990888681219424304) (lf 9298167940976811344076) (lf 9298167940976811344076)) (lf 115457138711704186634616894) (lf 85771571003420)))) (node (node (node (node (lf 13020315782) (lf 16107307052) (lf 13020315782) (lf 13020315782)) (node (lf 1564823) (lf 8190984947447971807240) (lf 1564823) (lf 1564823)) (node (lf 140202699612375) (lf 8191246189211708604484) (lf 140202699612375) (lf 140202699612375)) (lf 70926889590849)) (node (node (lf 116558702772370) (lf 1080987066475216926) (lf 116558702772370) (lf 116558702772370)) (node (lf 11806492703664705568816) (lf 8781713103371979554824) (lf 11806492703664705568816) (lf 11806492703664705568816)) (node (lf 108203214782563847118798886) (lf 8781713150650979549278) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (lf 3522869)) (node (node (lf 14832378013) (lf 74772159815688) (lf 14832378013) (lf 14832378013)) (node (lf 1794255) (lf 8781695091172493295628) (lf 1794255) (lf 1794255)) (lf 140203907735783) (lf 3424627)) (node (node (lf 1368201) (lf 1112516662047604768) (lf 1368201) (lf 1368201)) (node (lf 5839167513) (lf 8191237162221244547104) (lf 5839167513) (lf 5839167513)) (lf 1153058410315284712) (lf 954870336271843392))) (node (node (node (lf 1188963496369373188) (lf 1144019868133081152) (lf 1188963496369373188) (lf 1188963496369373188)) (node (lf 2039993) (lf 6493974564656153624584) (lf 2039993) (lf 2039993)) (node (lf 70925010329681) (lf 9445732872617296904260) (lf 70925010329681) (lf 70925010329681)) (lf 141303956250817)) (node (node (lf 7895918115861830975622) (lf 1144052852273938476) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 9445602264933327044768) (lf 7305631306099873546252) (lf 9445602264933327044768) (lf 9445602264933327044768)) (lf 1908967) (lf 3178821)) (node (node (lf 122606352326807) (lf 806232303625043980) (lf 122606352326807) (lf 122606352326807)) (node (lf 7449747535) (lf 792718202181648410) (lf 7449747535) (lf 7449747535)) (lf 132507192074417) (lf 3539327)) (node (node (lf 15704998062) (lf 1062947930162167856) (lf 15704998062) (lf 15704998062)) (node (lf 8255135771) (lf 8191345248612301635616) (lf 8255135771) (lf 8255135771)) (lf 16846119099) (lf 139651400097918))) (node (node (node (lf 147337511018500) (lf 1144037460319125600) (lf 147337511018500) (lf 147337511018500)) (node (lf 16980123805) (lf 8781442887394336833544) (lf 16980123805) (lf 16980123805)) (node (lf 141302345474209) (lf 9445723866517553774662) (lf 141302345474209) (lf 141302345474209)) (lf 3178765)) (node (node (lf 10404224882845128286226) (lf 131955758268502) (lf 10404224882845128286226) (lf 10404224882845128286226)) (node (lf 1630279) (lf 9445525676248111906828) (lf 1630279) (lf 1630279)) (lf 8255283307) (lf 3178833)) (node (node (lf 53330676293661) (lf 1112516660705427468) (lf 53330676293661) (lf 53330676293661)) (node (lf 22549364817) (lf 8117459189826991996954) (lf 22549364817) (lf 22549364817)) (lf 2023603) (lf 878307490654584856)) (node (node (lf 1450033) (lf 1112511167039520838) (lf 1450033) (lf 1450033)) (node (lf 12839492374438441861204) (lf 8191237171017337569328) (lf 12839492374438441861204) (lf 12839492374438441861204)) (lf 141304224653533) (lf 139654084452478))) (node (node (node (lf 96766755176584) (lf 1080987066072563736) (lf 96766755176584) (lf 96766755176584)) (node (lf 8523341871) (lf 990866690986868744) (lf 8523341871) (lf 8523341871)) (node (lf 15906709701) (lf 1062977062656868432) (lf 15906709701) (lf 15906709701)) (lf 3440925)) (node (node (lf 1279039888305635340) (lf 9298276029010826690656) (lf 1279039888305635340) (lf 1279039888305635340)) (node (lf 128106595131529) (lf 990868890010124300) (lf 128106595131529) (lf 128106595131529)) (lf 200119438647340) (lf 3318163)) (node (node (lf 106113677861009) (lf 1112497969947000858) (lf 106113677861009) (lf 106113677861009)) (node (lf 16443482325) (lf 8707908122574102265882) (lf 16443482325) (lf 16443482325)) (lf 2007253) (lf 1116999920575774750)) (node (node (lf 483379) (lf 1112518865097424988) (lf 483379) (lf 483379)) (node (lf 9298154428528259072156) (lf 1071953475720052784) (lf 9298154428528259072156) (lf 9298154428528259072156)) (lf 141304358756543) (lf 1116978479159509020)))) (node (node (node (node (lf 1105927) (lf 13422952500) (lf 1105927) (lf 1105927)) (node (lf 2023575) (lf 9445363544462503018504) (lf 2023575) (lf 2023575)) (node (lf 9371954918371161194654) (lf 999906875724660804) (lf 9371954918371161194654) (lf 9371954918371161194654)) (lf 141304359002361)) (node (node (lf 2080579607) (lf 131954280759340) (lf 2080579607) (lf 2080579607)) (node (lf 12953575601) (lf 6493947545257412608012) (lf 12953575601) (lf 12953575601)) (lf 128108608413863) (lf 3473719)) (node (node (lf 14832345229) (lf 990890333439754248) (lf 14832345229) (lf 14832345229)) (node (lf 1925339) (lf 9445804899425009385484) (lf 1925339) (lf 1925339)) (lf 131407411994799) (lf 3449251)) (node (node (lf 1908913) (lf 1112519960582537248) (lf 1908913) (lf 1908913)) (node (lf 8120967253) (lf 9445615759235775758368) (lf 8120967253) (lf 8120967253)) (lf 1153058410315186360) (lf 131954280783936))) (node (node (node (lf 84122371432583) (lf 126457260146790) (lf 84122371432583) (lf 84122371432583)) (node (lf 1414197357364863026) (lf 8117288043145546956808) (lf 1414197357364863026) (lf 1414197357364863026)) (node (lf 8657838173) (lf 8781713136357328388164) (lf 8657838173) (lf 8657838173)) (lf 9482770506747171569856)) (node (node (lf 2214797321) (lf 1117024661466447930) (lf 2214797321) (lf 2214797321)) (node (lf 811075) (lf 8560009903114404757516) (lf 811075) (lf 811075)) (lf 16712081641) (lf 3293509)) (node (node (lf 999887088878043286) (lf 882803942651101196) (lf 999887088878043286) (lf 999887088878043286)) (node (lf 647239) (lf 8707655920994969059354) (lf 647239) (lf 647239)) (lf 1085498367919587504) (lf 107212988088350)) (node (node (lf 61026184060967) (lf 1112497972765573188) (lf 61026184060967) (lf 61026184060967)) (node (lf 14832853147) (lf 9445723845626832846880) (lf 14832853147) (lf 14832853147)) (lf 70926889492573) (lf 131955758227542))) (node (node (node (lf 13691388045) (lf 139654084034686) (lf 13691388045) (lf 13691388045)) (node (lf 138551351525532) (lf 8117450172732132589576) (lf 138551351525532) (lf 138551351525532)) (node (lf 140752589668512) (lf 8707908146763358076998) (lf 140752589668512) (lf 140752589668512)) (lf 3293453)) (node (node (lf 10404369013426501148690) (lf 1135030264822464608) (lf 10404369013426501148690) (lf 10404369013426501148690)) (node (lf 98531217821735768159698950) (lf 8191237151226128269324) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (lf 16846266603) (lf 3293521)) (node (node (lf 88521357631633) (lf 1112519959240359948) (lf 88521357631633) (lf 88521357631633)) (node (lf 14295916691) (lf 8781541976481743814682) (lf 14295916691) (lf 14295916691)) (lf 1859763) (lf 131954482806808)) (node (node (lf 12953460911) (lf 122052099571763) (lf 12953460911) (lf 12953460911)) (node (lf 12839492374438441811996) (lf 9445615768031868780592) (lf 12839492374438441811996) (lf 12839492374438441811996)) (lf 16980549869) (lf 711652313672171544))) (node (node (node (lf 1204243) (lf 1080959578549895196) (lf 1204243) (lf 1204243)) (node (lf 12953575583) (lf 1071931485487497224) (lf 12953575583) (lf 12953575583)) (node (lf 1908933) (lf 1153052355081388112) (lf 1908933) (lf 1908933)) (lf 3178785)) (node (node (lf 10805813403) (lf 630578718045208584) (lf 10805813403) (lf 10805813403)) (node (lf 1044945627757707400) (lf 1071933684510752780) (lf 1044945627757707400) (lf 1044945627757707400)) (lf 16980484301) (lf 3457383)) (node (node (lf 7084274890716363292816) (lf 1112510064575086618) (lf 7084274890716363292816) (lf 7084274890716363292816)) (node (lf 6376054867) (lf 7231916398394055458848) (lf 6376054867) (lf 6376054867)) (lf 974935) (lf 878307492130979886)) (node (node (lf 1387172460663054386) (lf 1153057309192093790) (lf 1387172460663054386) (lf 1387172460663054386)) (node (lf 53332690001951) (lf 8707854091473201627184) (lf 53332690001951) (lf 53332690001951)) (lf 9445881521099734106302) (lf 783713206245113886))))) (node (node (node (node (node (lf 155655) (lf 1008893187614048286) (lf 155655) (lf 155655)) (node (lf 1515687) (lf 5682227753418909384712) (lf 1515687) (lf 1515687)) (node (lf 105785658228184424664186958) (lf 9445732861622180626480) (lf 105785658228184424664186958) (lf 105785658228184424664186958)) (lf 70927023841401)) (node (node (lf 14161207443) (lf 1117024659453181980) (lf 14161207443) (lf 14161207443)) (node (lf 12819226783) (lf 8781641045777941495816) (lf 12819226783) (lf 12819226783)) (node (lf 1099008067021586628) (lf 8707908158857985982556) (lf 1099008067021586628) (lf 1099008067021586628)) (lf 3408175)) (node (node (lf 10537361549) (lf 1112473779482869768) (lf 10537361549) (lf 10537361549)) (node (lf 876635) (lf 8781641047976964751372) (lf 876635) (lf 876635)) (lf 69826438291503) (lf 3309933)) (node (node (lf 8265006124671490523280) (lf 882803943993278496) (lf 8265006124671490523280) (lf 8265006124671490523280)) (node (lf 1108007568553951430) (lf 8560081971703559094304) (lf 1108007568553951430) (lf 1108007568553951430)) (lf 2039929) (lf 1135014320159031342))) (node (node (node (lf 10134560903) (lf 1008908580776837178) (lf 10134560903) (lf 10134560903)) (node (lf 4362543129) (lf 693629114774667272) (lf 4362543129) (lf 4362543129)) (node (lf 6510338141) (lf 8191345268403510935620) (lf 6510338141) (lf 6510338141)) (lf 141304358904001)) (node (node (lf 10268893319) (lf 131955757334572) (lf 10268893319) (lf 10268893319)) (node (lf 17248559289) (lf 8191048000041778364428) (lf 17248559289) (lf 17248559289)) (lf 9076843046387410583718) (lf 3522875)) (node (node (lf 4228128799) (lf 1112518859460280328) (lf 4228128799) (lf 4228128799)) (node (lf 15906611405) (lf 8117288053041151606810) (lf 15906611405) (lf 15906611405)) (lf 9372026984762365821102) (lf 3416479)) (node (node (lf 15637815433) (lf 1112496871911751728) (lf 15637815433) (lf 15637815433)) (node (lf 1794139) (lf 9445624766435030515744) (lf 1794139) (lf 1794139)) (lf 17114833147) (lf 116561655914580))) (node (node (node (lf 110511187435657) (lf 131955623592020) (lf 110511187435657) (lf 110511187435657)) (node (lf 1532059) (lf 7231916385199915925512) (lf 1532059) (lf 1532059)) (node (lf 8657838161) (lf 1044943972181082182) (lf 8657838161) (lf 8657838161)) (lf 3318163)) (node (node (lf 10805780617) (lf 1144024269400817728) (lf 10805780617) (lf 10805780617)) (node (lf 1613893) (lf 7305703363693911605260) (lf 1613893) (lf 1613893)) (lf 136905372803273) (lf 3260743)) (node (node (lf 1318945) (lf 98415686582284) (lf 1318945) (lf 1318945)) (node (lf 16040714439) (lf 8117450182627737239578) (lf 16040714439) (lf 16040714439)) (lf 111830139851395718072385586) (lf 13423370384)) (node (node (lf 11142328850567662002214) (lf 1062957276212330564) (lf 11142328850567662002214) (lf 11142328850567662002214)) (node (lf 16846119067) (lf 8707908125872637149216) (lf 16846119067) (lf 16846119067)) (lf 141304224768221) (lf 1117015865977405536))) (node (node (node (lf 148439304618014) (lf 1080949682676662296) (lf 148439304618014) (lf 148439304618014)) (node (lf 4362592303) (lf 9445615746041636225032) (lf 4362592303) (lf 4362592303)) (node (lf 15906709731) (lf 1062970465587003472) (lf 15906709731) (lf 15906709731)) (lf 3260687)) (node (node (lf 981886983818403986) (lf 1117024663211278420) (lf 981886983818403986) (lf 981886983818403986)) (node (lf 7896134315035445444742) (lf 891789697402585100) (lf 7896134315035445444742) (lf 7896134315035445444742)) (lf 1925347) (lf 3277149)) (node (node (lf 123705863954577) (lf 720660610760835098) (lf 123705863954577) (lf 123705863954577)) (node (lf 1744981) (lf 1062934181703188506) (lf 1744981) (lf 1744981)) (lf 8389566549) (lf 131951864864796)) (node (node (lf 132503030849681) (lf 135805256138832) (lf 132503030849681) (lf 132503030849681)) (node (lf 139103322218709) (lf 8707755012281399296048) (lf 139103322218709) (lf 139103322218709)) (lf 70927023726687) (lf 1134990678645768216)))) (node (node (node (node (lf 1204359) (lf 1144001176435408926) (lf 1204359) (lf 1204359)) (node (lf 1466535) (lf 7305541231908302716936) (lf 1466535) (lf 1466535)) (node (lf 140202833862871) (lf 9445804919216218685488) (lf 140202833862871) (lf 140202833862871)) (lf 70927023808577)) (node (node (lf 14295474323) (lf 963880282023968798) (lf 14295474323) (lf 14295474323)) (node (lf 35738356162593) (lf 8707908112678497615880) (lf 35738356162593) (lf 35738356162593)) (node (lf 61029942616135) (lf 9445804943405474496604) (lf 61029942616135) (lf 61029942616135)) (lf 3375413)) (node (node (lf 14832378013) (lf 1112485874110955528) (lf 14832378013) (lf 14832378013)) (node (lf 1794253) (lf 8781650055176219508748) (lf 1794253) (lf 1794253)) (lf 13503584176538181550126) (lf 3309935)) (node (node (lf 1892519) (lf 135800424103968) (lf 1892519) (lf 1892519)) (node (lf 9076798001593970114710) (lf 7305793446681575456800) (lf 9076798001593970114710) (lf 9076798001593970114710)) (lf 113643749955258445950943288) (lf 1008913531397734458))) (node (node (node (lf 13356032135) (lf 131954281414720) (lf 13356032135) (lf 13356032135)) (node (lf 12953526425) (lf 8707556831907562078216) (lf 12953526425) (lf 12953526425)) (node (lf 6510338129) (lf 9445723865418042146884) (lf 6510338129) (lf 6510338129)) (lf 141304224686305)) (node (node (lf 10671546503) (lf 139654083887148) (lf 10671546503) (lf 10671546503)) (node (lf 106115288670369) (lf 9445426597056309575692) (lf 106115288670369) (lf 106115288670369)) (lf 197920146923622) (lf 3440961)) (node (node (lf 88521357615255) (lf 1153019920025387016) (lf 88521357615255) (lf 88521357615255)) (node (lf 1695823) (lf 8781370839695903424538) (lf 1695823) (lf 1695823)) (lf 141303419363565) (lf 3383707)) (node (node (lf 1917102) (lf 990890336124108848) (lf 1917102) (lf 1917102)) (node (lf 6241869851) (lf 1062937480238071840) (lf 6241869851) (lf 6241869851)) (lf 17114816747) (lf 16107765955))) (node (node (node (lf 1155085) (lf 131956428898400) (lf 1155085) (lf 1155085)) (node (lf 12953542813) (lf 8191147077034557440008) (lf 12953542813) (lf 12953542813)) (node (lf 141302345490653) (lf 8191345269503022563398) (lf 141302345490653) (lf 141302345490653)) (lf 3211529)) (node (node (lf 1269787) (lf 1135039060378615872) (lf 1269787) (lf 1269787)) (node (lf 1459212463387459588) (lf 8560081960708442816524) (lf 1459212463387459588) (lf 1459212463387459588)) (lf 1925227) (lf 3195211)) (node (node (lf 53328528793625) (lf 999897532962947084) (lf 53328528793625) (lf 53328528793625)) (node (lf 22549241934) (lf 8781532969282489057306) (lf 22549241934) (lf 22549241934)) (lf 2007219) (lf 16107724944)) (node (node (lf 16040452263) (lf 108863664291910) (lf 16040452263) (lf 16040452263)) (node (lf 68725718605853) (lf 7305793455477668479024) (lf 68725718605853) (lf 68725718605853)) (lf 16980599005) (lf 1135033563021803622))) (node (node (node (lf 97317584773261) (lf 1008916277895102488) (lf 97317584773261) (lf 97317584773261)) (node (lf 4228341791) (lf 8707754990291166740488) (lf 4228341791) (lf 4228341791)) (node (lf 1941731) (lf 1062971565098647632) (lf 1941731) (lf 1941731)) (lf 3195163)) (node (node (lf 51129505521691) (lf 1117024664016584800) (lf 51129505521691) (lf 51129505521691)) (node (lf 128106595147973) (lf 8707754992490189996044) (lf 128106595147973) (lf 128106595147973)) (lf 200119438647402) (lf 3211615)) (node (node (lf 106113677893777) (lf 882803943590625306) (lf 106113677893777) (lf 106113677893777)) (node (lf 14295916741) (lf 8707854079378573721626) (lf 14295916741) (lf 14295916741)) (lf 16712114389) (lf 963877533244899358)) (node (node (lf 132504104607889) (lf 140749501890640) (lf 132504104607889) (lf 132504104607889)) (node (lf 8265136760400524181660) (lf 999895880608383024) (lf 8265136760400524181660) (lf 8265136760400524181660)) (lf 115457101795695841518534718) (lf 85771571068956)))) (node (node (node (node (lf 872488965) (lf 864786795630952494) (lf 872488965) (lf 872488965)) (node (lf 2023615) (lf 8559919828922833928200) (lf 2023615) (lf 2023615)) (node (lf 140202699579551) (lf 8707755023276515573828) (lf 140202699579551) (lf 140202699579551)) (lf 70926889394241)) (node (node (lf 14228324498) (lf 9150593953745941037086) (lf 14228324498) (lf 14228324498)) (node (lf 11806492703664705568800) (lf 9445795890026731372552) (lf 11806492703664705568800) (lf 11806492703664705568800)) (node (lf 131407277777123) (lf 9445795937305731367006) (lf 131407277777123) (lf 131407277777123)) (lf 3359031)) (node (node (lf 1286285) (lf 98415418146824) (lf 1286285) (lf 1286285)) (node (lf 1925327) (lf 9445777877827245113356) (lf 1925327) (lf 1925327)) (lf 140203907735759) (lf 3539315)) (node (node (lf 11879637129) (lf 1062947929088426016) (lf 11879637129) (lf 11879637129)) (node (lf 8120967255) (lf 8560172043696106668064) (lf 8120967255) (lf 8120967255)) (lf 9445854497302812360888) (lf 963877535526600768))) (node (node (node (lf 145136138895364) (lf 116561655496788) (lf 145136138895364) (lf 145136138895364)) (node (lf 16711622809) (lf 7231844327605877866504) (lf 16711622809) (lf 16711622809)) (node (lf 53332689952801) (lf 8707908145663846449220) (lf 53332689952801) (lf 53332689952801)) (lf 141303419248833)) (node (node (lf 1253401) (lf 9150422825756193669166) (lf 1253401) (lf 1253401)) (node (lf 565315) (lf 720652911562194956) (lf 565315) (lf 565315)) (lf 16175145191) (lf 3195205)) (node (node (lf 122608365609119) (lf 1112477078286237708) (lf 122608365609119) (lf 122608365609119)) (node (lf 663631) (lf 8117360110635189665818) (lf 663631) (lf 663631)) (lf 141303419363505) (lf 3309953)) (node (node (lf 59926672416781) (lf 1112518862144634928) (lf 59926672416781) (lf 59926672416781)) (node (lf 14967087323) (lf 8560280130087163756576) (lf 14967087323) (lf 14967087323)) (lf 9372081034554964132026) (lf 963886881576763476))) (node (node (node (lf 147337511141389) (lf 131956831551590) (lf 147337511141389) (lf 147337511141389)) (node (lf 12886425756) (lf 9445525674049088651272) (lf 12886425756) (lf 12886425756)) (node (lf 140752589668572) (lf 8707863110767084290118) (lf 140752589668572) (lf 140752589668572)) (lf 3195149)) (node (node (lf 10404368998033204142098) (lf 1117010368754810966) (lf 10404368998033204142098) (lf 10404368998033204142098)) (node (lf 12027736550504854511682) (lf 7305793435686459179020) (lf 12027736550504854511682) (lf 12027736550504854511682)) (lf 13355992209000642732130) (lf 3211601)) (node (node (lf 53330676293657) (lf 1062947927746248716) (lf 53330676293657) (lf 53330676293657)) (node (lf 6107619411) (lf 8191246166121964421146) (lf 6107619411) (lf 6107619411)) (lf 2056403) (lf 109964250251288)) (node (node (lf 35737416622125) (lf 1112518863621029958) (lf 35737416622125) (lf 35737416622125)) (node (lf 12839366271999406669852) (lf 8560172052492199690288) (lf 12839366271999406669852) (lf 12839366271999406669852)) (lf 17249050861) (lf 1135043458626453624))) (node (node (node (lf 96767761850508) (lf 1117024659184746520) (lf 96767761850508) (lf 96767761850508)) (node (lf 8523341855) (lf 999873890375827464) (lf 8523341855) (lf 8523341855)) (node (lf 1941737) (lf 1153049056546455632) (lf 1941737) (lf 1941737)) (lf 3490077)) (node (node (lf 1279072873855819802) (lf 1135043461646352504) (lf 1279072873855819802) (lf 1279072873855819802)) (node (lf 127556839325892) (lf 999876089399083020) (lf 127556839325892) (lf 127556839325892)) (lf 16980484331) (lf 3342687)) (node (node (lf 123705863905425) (lf 98416626106394) (lf 123705863905425) (lf 123705863905425)) (node (lf 16443416773) (lf 8781695098869074690074) (lf 16443416773) (lf 16443416773)) (lf 991351) (lf 13423370284)) (node (node (lf 1532083) (lf 1112519964609069148) (lf 1532083) (lf 1532083)) (node (lf 9298167940976408625308) (lf 1153018270220681264) (lf 9298167940976408625308) (lf 9298167940976408625308)) (lf 140204578824415) (lf 1134992877669023772)))) (node (node (node (node (lf 73735) (lf 123154966773812) (lf 73735) (lf 73735)) (node (lf 9076653869361316282518) (lf 5903651732698609958920) (lf 9076653869361316282518) (lf 9076653869361316282518)) (node (lf 9371954918371161129118) (lf 1044942872669454404) (lf 9371954918371161129118) (lf 9371954918371161129118)) (lf 141304359002305)) (node (node (lf 5838675991) (lf 1116998268757737516) (lf 5838675991) (lf 5838675991)) (node (lf 12953575585) (lf 7231817308207136849932) (lf 12953575585) (lf 12953575585)) (lf 131407143526599) (lf 3359035)) (node (node (lf 1302559) (lf 1112510063367127048) (lf 1302559) (lf 1302559)) (node (lf 1053962173398220994) (lf 6493974574551758274586) (lf 1053962173398220994) (lf 1053962173398220994)) (lf 140203773452463) (lf 3187075)) (node (node (lf 1515657) (lf 1153019921635999776) (lf 1515657) (lf 1515657)) (node (lf 6510256153) (lf 891800692518862880) (lf 6510256153) (lf 6510256153)) (lf 8523849851) (lf 131954483134528))) (node (node (node (lf 9731907719) (lf 16107765904) (lf 9731907719) (lf 9731907719)) (node (lf 11585104751532957909018) (lf 8191075019440519381000) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 6510321697) (lf 9445795923012080205892) (lf 6510321697) (lf 6510321697)) (lf 9482770506746634698944)) (node (node (lf 3825475609) (lf 1008916280579457088) (lf 3825475609) (lf 3825475609)) (node (lf 1614019) (lf 8707583855704349605900) (lf 1614019) (lf 1614019)) (lf 16175145161) (lf 3342661)) (node (node (lf 8191210140627843104918) (lf 1112496869495832588) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 7449862223) (lf 8781442897289941483546) (lf 7449862223) (lf 7449862223)) (lf 1153054011731837104) (lf 13087408172)) (node (node (lf 4228259887) (lf 107764152664132) (lf 4228259887) (lf 4228259887)) (node (lf 14967070931) (lf 8560289137286418513952) (lf 14967070931) (lf 14967070931)) (lf 68727329366109) (lf 1117010368419266646))) (node (node (node (lf 13691486349) (lf 1135043455203901560) (lf 13691486349) (lf 13691486349)) (node (lf 16912957596) (lf 8191237149027105013768) (lf 16912957596) (lf 16912957596)) (node (lf 140752589652128) (lf 8781713137456840015942) (lf 140752589652128) (lf 140752589652128)) (lf 3326221)) (node (node (lf 102815008792731) (lf 131956832010342) (lf 102815008792731) (lf 102815008792731)) (node (lf 127008023060679) (lf 8560172032700990390284) (lf 127008023060679) (lf 127008023060679)) (lf 1941739) (lf 3342673)) (node (node (lf 123705863954589) (lf 1153019920293822476) (lf 123705863954589) (lf 123705863954589)) (node (lf 14698602707) (lf 9445624763136495632410) (lf 14698602707) (lf 14698602707)) (lf 1728691) (lf 1116999920173121560)) (node (node (lf 11879702673) (lf 122057803939920) (lf 11879702673) (lf 11879702673)) (node (lf 123709890978005) (lf 891809488611885104) (lf 123709890978005) (lf 123709890978005)) (lf 16980549853) (lf 864774701003046936))) (node (node (node (lf 1237139) (lf 131954818383900) (lf 1237139) (lf 1237139)) (node (lf 17114341567) (lf 1152996279988125704) (lf 17114341567) (lf 17114341567)) (node (lf 16443613381) (lf 8560289170271767347292) (lf 16443613381) (lf 16443613381)) (lf 3211553)) (node (node (lf 121506840682651) (lf 806221308240166920) (lf 121506840682651) (lf 121506840682651)) (node (lf 127556839325832) (lf 1152998479011381260) (lf 127556839325832) (lf 127556839325832)) (lf 1135039063399416012) (lf 3309929)) (node (node (lf 8264866511433774596240) (lf 1062947928685772826) (lf 8264866511433774596240) (lf 8264866511433774596240)) (node (lf 6376054855) (lf 7305703374689027883040) (lf 6376054855) (lf 6376054855)) (lf 2040055) (lf 109964250431534)) (node (node (lf 516153) (lf 1112518865902731368) (lf 516153) (lf 516153)) (node (lf 69825498701855) (lf 8781641067768174051376) (lf 69825498701855) (lf 69825498701855)) (lf 9445881521099733975230) (lf 864777999537930270))))))
set_option maxRecDepth 524288 in
private def p27615 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0xbb616082ec85cb0b0417245fb8b0217ea301c5810c0517f62c085fc86cb0b0c1b2459b8afe166a2cbc57f0b2d0b4e15f82d28c03160430044ab8b0612aa251c5830945327e2c18c9e894b160c25242eb85820baa173c2c105cd32762c28c9c870f16141c3438f8b0a0e3a1c4c58507110e362c2838c99e3131467848eb8aee23aa386c36707dd1bce38686f29c23162c2594e0f843e03240494dd980aa195e32b87211bb138361a3831e9c17179c47c4de78776379a704c58b10b1381e1bf830905b21b3c39086c28e1f1bd43874e0585aa355e23e8d569c07179c2864d57857e355a700c64f0cc600d403180b7023e05fa6ffc0271bfd355e17f8d5699cb01ac6724dff8052087a6fec4d10a1937ee24784ae9bf30d241db8451083537ce00d8df29bef005c6f94df5857e355a329c6a90ca537ce029865f8cbe1aa436f834e9be303fc67a4def886a0d426f6c1b9035d37ae2728de9839606ba657c0211ba51a661008547195e1a626f3c3b90ac119be390866e9bcb0db42b04de38c9e378639086569bbf0a444164ddd802e32ca373c6e70e1a1aea1edc39f07b5376e2d885fe9bb3193c01a438b8b0a0e2a6ebc56109c20b1418f4dd58cae1c843278dd3817a00d26e8c4e50365373e0dc8d889b9b0d642b047138e26151a6e5c1011b93020404c467b8df219ea6e3c2bf05ea355a6e2cdb50ac1191600d86449b8710fc1eb4dc1817a00e26dfc123086602f40ac4dbd86060da46ddc35507ae36e637286d68e0b1c1439086d68077006c6bd8054807300ec00080389a370da468d4db786e20dac2704db5858a139c18f4db389d236c627385608cdb19b438f867c9b5b0ca46d64d43876e350a342c6a90d0936be270831e9a33161468c44e189c613842b04dad8232017a6d5c3691b5310f41ea4da7821e0fba656c037195a1c12672c32919c93696009831e9ad7114c6b54da38bf2107a6d0c5f30a4d367e2288ced864233b26cec2c50ac1366e1db8d8e9b3308e40da4d97818e01326cac3c301d1364e354865e8d071c3434146e58e421b926c8c44906a9363e272831e9b1b0edc20f4d8b876e17cc227841e9b1313940d74d87889a0d526c2c2391b0713940da4d81888e0d526bfc0811afb0f0c0714d7b8cbe1aa436f83549af3005c02a4d77860a0ac26bac5850b02108a6b9c30f061635c62c28581083135be00b80368ce31c343384d6d88922aca6b5c5f3083d35a62e485d30ac1159e01582f105d10ac62b3805485430a84158821e9acf0c346b2c1f90029159e2b384f29ac710ec2248bb49ac310ec5804d5f89320bbc1744d5d8c86146431e468d8dea1a326adcd5b1aba10bc21d8c849abb356c635842718e5356e2188447087a318a6acc32b00bd355e190837305a533061938cc09aab110c1aa47078dea1c1a6a9c32500bd108611980cc883b108418a841c9aa30c5c18e841a8a27145c289831e9a9f02b41c446978b020a1434b45ff8b0217fa6a6c0810029352e11a81aa9a9300d4330c6610e3e19326a3cab101e22e0a6a2c209040a05126a1c45107e51b4e369830885970adc00d834d0596350635b86d69a7f006c69ec0551a770d3469cc65f0d521b7a2cac57f0b2934de32c80370ca31c64328459d8afe08c4263859c9a6b15fc2ce4d338cc634c639087048b3315fc2cc4d019a0207f2697c27f0c4e0ad2696c0f3166d08fe0fa80d1047d34ae0fa823e9a530824102813a8e5f1aac396c72f0e59349e2bf82350b2d34961d8812b01ad348e10a82b49a43345402a4d1f8cc61ade39086b69a3b329432a4d1b856e345e00d8d1700a5165626685949a330d641c54d178596345632f86a90d7d344e10c813a9a231b1438c86649a1f1bb438f86d48d631ac4359872a8d271c74349469f8e5e1a7a686c4b7094d342e0788a1e894f063c2534cff8afe08d467f4d098afe13142cb4d0784fa0ad234ac2890a491926324869483fb07cc0fe471b8b02169c2fd41418d221c6a09ec13d042a0502682c6570e4219fa388c6490d611bf638886fc9a07118c2534d018d5a1a4639386908d2f16cc2ff464b8c961a5c1004cff8ad6165a67ec1f70b0216cc2b04cfb84da168411ec1f5047933e62d385fc99ef137c0d74cf5877a038a679c58501520d641c44cf18afe15b46674ccb8afe332a677c8cd11ee182c47c4ced821e33ae1b983ee99d304cc673c08101c53396089805a99c715d424346298c5209fc2ff4ce1846606aa66fc10b00b533760668137043d1bfe66386bd096312c4323c6470dfd336e195805c8d731c6435c4cd98652046402d4cd784621672174c2c105d133562bf859499a70c9402e44158b0a144c18f835f082a16c41c482150bfd33462a5855706f112a60c784a8999f08d42cd4ccd846e1672665c2370b3533260c88463094916562b68594998f0adc00c82cc8c8b015432c86450d720b32662c65b19871c343734cc189be0c7a65fc0c7012532f61df85609977090c09880e09973009465bc1c100c932d61e1831e9967008401b45998ad61662658c22f056932be39387128d831c7c3604cad8e42193a655c02500c932a632a8ca78e3e1982652c71f0cd9328e33787210cc5159e38386f50cb90f461e885670b89022e04580149943160c0c7821e993f063c2524c9d81520e22475c57b0afa23aa45bc26504ce22da14ac2210529) (q (ReplayFast.packedGroup 6 0x136427f4f858b4e17fa79bc12b07623cdc0314f83876e0d2418f4f81866a0d3a7a7c2b91e9d3dfe3898f5919553df60108f7b9eee38ca7bcc6470d913dde7a487129eeb03cc7a38f508c070a2c3014f7388820d2a7b8c5b907d93c3e7878ce69cd7113c7354f6f9eb20d32721c3771c853db61e18f6b8202339a7b4cf671a723d427b3c0171ecb03cc0294f638ca232ba7b0cf4b069939ae1a48e6a9ccb39943264ce981f233a27afce650da93d7622181211eb70cdc7aa834c9eb319ac36f4f578d3a1b5266fc06f19bd3d5636a8ca71c413d4e09080629ea3110c1a64f4f9c6613447944f4d8daa0d2a7a5c6530dbd3d2636286d89e8f34e40294f45802e3d0e3898d3900a93d061d786cc9e7f0b04231801505d60ba41a28d4e9e370b0478d449d893a087a79ecca71e553cee1e181429c8f00647234f3989b2149a79bc66b0da5347e68f82cc9e6b0dac1c44f3380fe087a798c0b7012d3cbe32980369e5b0c440d74f0787823c1a795c025067a018a794c6c506113c9e080805e9bcb0dd46f24f258d6e0b32791c43302520d04012837f08121bdc790c66b1da93c7e0808d529e3b04646a94f1b868e36ba78cc1c100cd32de1a18cb68b1f08942c74f1787e60fbc2b985a90ac13c56211844f1e2716cc14285fc9e23047c7104f0f8506039a786c35905c93c2e73e8ed51e1319ac3754f0789d20c7a782c39105b13c0e0908e2091ab0dfc46a4f01864a3bfe036805c9dfb0ebc6e1c3691b853bee1788df49df30e9c34e4ef7823e339a77ac3b719811bc619f869c8ddf03b41d8812308121bbc378866f0d8a035c00382d89de703cc68b44db86da136a778c39502b13bbe1b0838a9cfb10b473e4eed820a02040734eeb8c9e37847154ee981063b9e1c183649dcb048c1d880d6878b0f1c1e28e3a9c670cec719466d875e048406b866d02b13b8e00b801f1ba93b861d781210ce2035a68bc2b91a2d3a961608ea49dbf047c0314edd82b21a0c3334edb8c9a329c76a4df7820a37da76cc04d033601da76bc02f043d3b561a0812900c53b4e012833d1da304840768ecf80c632a40294ecd89a213c2765c3270bb60dd41fa4cb589b232d2764c01d00293b1e1b980989d8b02f470c44dd803613740294ec389ca32d2760c1af03663afe0c68ebd8502074a0d2c34703493aee21583d49d73198401b4d1786d2345a75bc3410256019a75ac45507e53456040871c89bb345416644db89ba136c2b04eb38a72175427f4eb185b606e424485249d5f16e41ea4ead857e3a52755c3411c2d3aa63298ddc9d230d047484ea781060d92752c4d91c193a8e73980649d43193474fcca71d3b39cc6554e9b85b63a666888caa9d2f378c6b745cb8b96158274ac32308da11fc1688de707ea13dc18f4e93878a1582748c12b00c53a3e1958e629d1b031c7364e8b8cc6378402b4e89803e00da743c2850b66180a742c46309493a0e0d781b903b13a061ac83889c9f0d0c7274e7f875e036a73ec3a907ad39ee1c280b49cbb0ea472e4e799b26014a73bc2cf1ceb1b0435a4e73837233da738c4090de61b1a361c6c31bc2014a737c6c10c9939b6178802b009939ae2f984189cd3087c733c0ab015e0052732cca700c519c6338866700c5398e0358cde9cc312641724cb5869232d272fc1b90cd30194334868d03b1397621383d69cb7044c02f4e598226395e194805e9cab01bc6694e53864a016a728c10b00b1393e00f8cb69c9b03c402b4e4b81f2339a16ec52b083a12241bd82dc9c93006c723c369059d00a601480149c8b0ebc06c4e4386de1582720c6a70e6938fe1b380949c7b03e46fb4e3b88e212142b04e3987861c0271bc5f30c7d38d665283af01ae002c34e4e33891e0b6a718c70f0d9138be353823c9c5b37b46554e2b802e014a714c01b059d389e1778df49c4b1394711c34709321492710c01f00c5387e0db8d789c3b030c064821e9c370d1c1734e19803e00d270bc01f00c938562c588aa9bef020404a4dbd99da368e24283b9077611c42b04d8b80aa35ae00080649abf0094692c37f05b1337626881c10a1a0194033840300121a7239bc1c119551c9e0958d250e4b001c031450d89a2070428641a589320ba20cbc197034a087a390c02505b11c7e00f8655194e019238ec02b0e330b0400a4517814a337220ac51708291c5e21d8dbc8e2b0cc46fb471386620d3a322c2b70c891c061a48d6a8df30d246d144958af61252167c2b7059d0b2615b82c8859b0adc166423b83ea08ea2c7c5770b1d17b62bc85ec8bd315e42f445ef8af217ba2f5c5790bd50b7615c82dc85af0ae416b42db85720b6a0fdc1f303f50b6615c82d8852b099414a46cf868e357a359c3491b151a9e35986a68d171acc34546a98e3a1b3a34dc71d0d3519ce35486728cd71aa433544618e421182366c7210d9919de37c86768df71c9c38946f58e4e1c92350c7270d411bb637a87368dc31c6437046c58e321b1234ec71f0d391b4638f86ec8a8f1c5c2a346cf8e2a151a26bc70109ad118637d846086131b4418446cd8d9e0c2234ec6cd0611080634e82008d371a6c1004cab867a32aa2cec6350b39129e2c184a69a1b160c6864d4f86c2353a67cc58119f1384e11a8d089a07160c68146298b0218a2666c57f1999335e2bf8cd6999f15fc6674cc98b063322254c5830951) (ReplayFast.packedGroup 6 0x42be08a90a2a15b168469550ab85121802854c60b214f167c2f64197826a04dc0cb50a58ada332a68ecf591d6d035e1d780d71a3a015a851c5d907e53bae00b801f1dd600da850c5311f0d3ac619e8eb0a13f178427f509d85820b0c81047498e92005284dc56f199542660c881d28beb17d409b841e9c6734447194215842a0e22834d06908111bde33586f6a12b1c8436a507d9b9e019a83cc4e5207d41560798056a09f3db461840d5a12a373c06a905515c103566108337212a13947d481b3169a08e483c8c2b209e2e6409080ed00ce198c6f0866f00a6000c06a507998420cdc83e8a63075e03c47bf8c171f7e1c7436b807d0cde036a82ad07d14c6415484b8b98a0ab308419b8dad18563d4436a8ca7022e019c02f811f02420c3c83c504fa0fa298c0d1811520aa150c2ec904ea12f01ac7285095a0aa14f483e81a314c5424e65386d50e2542467278ca70daa3e02847c11504c1423600b80551bc2422e36b8f80a113177c2b04eb99d72393a843c3bd0212339a842c24701c13e760818f9ca1071764828405b8202016a7fdcca71ff540461a09010a0fb41545ec907d1c9e30f400f8c2121030cdc83fcdcf00c941f665386d51fc630826cdc2c11b3541ee2b084e1058a3e0a83ccce7169941de01090610e2541d61a886d71bc219bc02980031dc941ce1bd82eca0e30094719506f80de0162011c023024a018a732ce65006941b60408092a0d70cec16d50698dee19ac0315055984241540cd8a62a0cf40fc1238081063a039a82ac01f066e415482d8ae0a0cb047c05b817ca0ab07b402c905502162e62831c337003e0d3c830cf4b006d41560f68c210336298c19b906115c20d3c36a8ca71c4201640909054a0c330840cd8a6320bf0cdc82ec01f20b70d3c7a58d6ea0b31c4c82bcf4b1bb941560808b4c81b30ebc09080d89cdf00846598e6f1c65414e156810d030d04be042812f01c54146086904f855a098206bc0f101ad33166628056a09b137c7d4504b890211bc2b0504988523fba823c019208b3c9436b5043866a0d42820ccdb02e2356281fc247036136961e3824b1b491c8619e8720a04f11248134fed9fda0b32758c025194e1b0475880649e43357c0128f210d950b66010837f1ce20b6281ec3af01de035a7e6c019059d1c863608ca7004a1c84031837b1f990b6e01082daa07716e42775039836e0152386c0eb0e1935de0db8d76a06f0b3c37383d49cf339e4375503581120d9280fc449017a407a819c6b9059140c668e80528bd3167c2f4502f810a21bc0a1502d802e3d8276bc02d1dad40ae19282d286a7111c1a9502980323b12812cd3b00a538361608e0c8d034094340502786aa1b64812c6511d89408e0768f9e9cc30d1c730502181520e2a80fc0390ca21b641aa4da59b4a039a7b0c01f066e3d8401a40a7803e029a80ec2db1e920d3a80dc331203311241a65017867a1c8280ac3371be5404e19b834ca02304ac710500f8236026a806c3e70ae6178a805c4130aef0a2c300422b8aee08ac04e869aa013012c26582fe80530c640145007803e399401b4dd9822a0972046c5d9011935760638074814f005c6ec408d811a0c741568d5d035d028e05380a3002940160878ec69ffb006401a4d498036015264ec333025610bc7b7806690e30cdc032461d803e3524032449b83f20262046c87107720edc18c8315046e3ff408780c70186166c64e85330c3a0fc40468015093600c42668e6089370c7418a849b1fb3073c292461d8a6615fc18e83150c3a149c29081cf200612647ec5003839e074410f5001822a3ffe2ec83f09ffb17442b7810f07e121c608788709ff71b541a74727994a329c1a087269ff3197c02a4ff7908e0e8442c446788ce379a7f2c49f05d93e5618e831511af160c2c0852a91a70c740d948719fca0ef41db831911a63f941de83b706323fdc43848d3850621c6733814480c3007c030486f850e0a0c6c145c58b3e3e542e286f50e6121b643688d310de0e5c43848d387360e6446d486d91a621b41d188d69fef0a1c6c14ff5866e019a7f9c12b18393fc62178fef86660d4a7f6cd41069d3fae6a082c88e5714bc7c3458f8aca163a324c6490e55348600d8d21059d3fa618e83151fcf160c2c085209fcb0ab40c04fe3866e0d3a7f0c02d05d13f7e00f8f889fbb087c7edc07f01253f6618c8211006235927ebc0b3015a00527eac31d062a188c31a85209fa7134419a869c9eaf3d5c1a84fd18db60d427e7c1b709e53f3608f841a9f9703c41d780d69f930ea419986cc9f8f018c0008fa29f8b34e47cf4fc3866e38827e0c02505b50fde217834c87e30fc418783f69f7f10ec1a64fad81da06dc02b40af9bc2329c7d68052809b02bc052804c9f7b03ac0494fbb80363d927dcc5e708153ede26f81b2855f032415781869f6b0b3c37383d69f67007c6b74fb18196024a7d7c42f05953eb600080629f570c447d4c24703653e9e1b483d49f4b008416c4fa388760da41a68fa19a820b3a7cfc01b00a53e76040824701cd36e66dc83508b570cac77f44cd899a333a2d4c5a90b560c7a13ac2750bd50696179802b03493e6e15f8321063d3e66194811307dd3e5e320863f0ad6333a7cac59f0bd53e4e3058f9184d60a5a7c7c5150c013e3613482969f17144c2fe4f89866e0d3c7ac80649f0f))) (q (q (ReplayFast.packedGroup 6 0x450636c9140a3d315fc2c08640a3cf007c74b51e1a3c2061a8f2c01b1d11478e00d91df859a1afc3298e8887e3477c1f84d37803e34da8f0c0a50305477e84d86429b2f006c6cb486385e6218a8eec6c11abd476e00d90f29f433e841a751d98cca1b146af51d794ea47561b48d20a3a737b470b51d1823e0602386cde10d6e1c32798cee502463cc28e7c5790af614228e6c0ed1e8d3bc600d8f4284b70f9c12d4de581023bb489091c3049637921c8c3911de1472e03f871ca39303b40ac50c3885a430a6c6c4511b19471e2178d3e9fff046c7ff51c58bca18f2072c0ff01c940c607690311dc9470e16280149dcb03b477251b3866a46ca8e0c01b1fd946fe27481aea37b0ccc64a51bb83ee360a8dccfe91ae9432e35a8e468dcf1b9c8655131867e44c28dbc08306f146d622883b70df146ce268850aa3630d9c7e651af887645dc8d6c3351e9946ae5fd8be1091e2ffa20ec5850b0210727f5c3691fd63fc2842c0fd210933e630f8cf8a35310bc42751a79a9e0bb28d2c70509e9468e7f88b0ca3433eac59a519f80fe00528cec11f210d466e268833b0d394666268833b0d99465e08b809b016e00e283dc27f0c01174600c8fec8b8f171c2e8907aa32b048c1d8840aa327128417651918e26436e19886d70daa1b6435b86c10ca2436c7e6518f86020ba28c6d0d10dae462e35b8e46a313045c02f5187823e102a8c2cd4f0131460e0a088aaa3031264176517f899e06ba2dbc5f70b6d436e7d2839521b545f6180883e9ec700643898f630db13cc60ac807d1e6145ee03e8d84a2f3000c652903ca2ef0ebc7e9517588760ebc8aa834a8f7b0e6c3de51738e0e13d2042c085002945c60fc8096a2df110c5fc516d800640f28b5c2f7107d45a6062807f0129459e065900ea2cb067c0ca821ea2c70dd42b051618206039a8afc0c500fe02d224ec367059106a617981a9093a0ba28aec2390365456e08d80470135456622c88d89b0b361406e5157875e03bc1eb4cf5814a021467a51559fa61b528a9c24703593eae0838fab00bd45460408103012503961de80e4a1630f0c858425d848e09728a7c47b0ac145360808d24a2170ca48854eed877a3bb28a5c3af01e20f628a4ca73086a29b28a3c10d228b0aa41305143861e0c7427f5141866a0d4a89fc3af075228aa89ec335066229c289dc01b1ff144e619a8331174944de2148441178944d62c182ec9cfb03cc73e510f8616443a899c33322630ec434e512f866a0cc4629512d875e0ea45b1512b83ee097a894c1f903ee039a055c0ab014a024a893c437089a3212892c4cf0d3941ae247906aa2470ef47ce4ef782063bda890c08102060262749c3c71d25447e1678d419a820d5238bcfbb01e6378436b87171ea1447636b9048826304c43588e0e874b162c1d2511b8b0a02c410f40df84b2037c1305119821a38740be5117864e178408a8d429c070cfc70151158036411438950f7859a35048244305860a43da87ac0ad21e91bc619d86f09e7f03e483645518aa23cfa79bc3411e6d3b860778ee08cdb03bc33646ef86721bba6c5c3371b15035e07880d68453185411442d986720b62790c33d1e4140be817813ca2270cc47a84e7b8032374a0a0c2250281036607780d88beb114c2fa4d5f867a357a046c455011911860168e7a857b0af42304565844a1592854c26b215144460378e509f830cf47e04fe5868e3f92800c455200138e60998e389a3302a468c4d4f8b0a353a709c56d1c25443e18b84fea21b35047f14d97866e3fb2651cca301b9218e0158d9690c3218441a861510c5427e193909ea2170ef4706510980563532883c34505823bd2882c3bd01fe0fca881c131210d440613d81d2a1ff178486c50fd859a35047c050fb89be13fa87cc3a9081143de1d484290a0a4124687cd0f0815234e7ce824711a543d60548092a1e70cdc7d146958d2a1482231c463096a327a842c081210940fe0dc903ea1e30414877c0811d8d43b61db90eb88a20fba874c6b11c3a024a873cde707ea16e427a470d9c521c347cf50e5866e1b5c36a8de1194e37b46c550e380da438608b8058a1bf1b547a850dd803642ee85d8054a1b700847fe42db86620b6a86cc3bd02120fd265dc0fd197538ce12081c9035906c626f8241036132e6012833d1c6632e211bc2371a11435e0db90d59ea234e482a50d399ee06e47bf50d1866e3efa867c01b1f45406619a9018a19b150c22f88d8a1970da472e50c999524042700c01f1c0142ce19990b2a18f006481350c5803e3b52861c3a907b119160db86449b3b0b0c6ce4caf8d7e194c6574edb803e3b6c6e94e419c82331a860c56f1a4d42fe6e78caaa17b3ac43264daf857e0dac1ef8daea177378436b8fe2a1730ae41d483390d3942de20985fe99d30f0c67446af80421aba6dcc3d7066636e285ac2f105a53d5619b8f551ea142ce21b834ca0d304a41a0842d075241a2858c08101d13d3e1a080629e5f0d9c7144e419e5e1afa378c0251e9d163e1ac83868a530ea4378427184e2168c11e8e410bd5148e29483170a4505062b281410b1d349604080e08d630b0401780148d5f0ce469246ab80de336a266c56f09991516355869f0d5e1a4c0fe854504790a5e2b481fc845308a42b185a1052e1ac42e1462d899233522b2c56503f9166631682310b31) (ReplayFast.packedGroup 6 0x7e4499812901d20f0c4a74723841a08440fb81f901c23cec89445599e7a19522a2c443003235547b086d7016e1adc8d8917085571514020855921c6080c10881f90556264408c924085570aac4c390e3231a2422155c2ab1b5a2642155c3370876080c1088cd31aa60aac03680eb019a0d3436b86e507ba19ce1b39170855707dc2dc85bd133e0aac12c45458082066c2a24559932e15560fb8fb68a8b24d482f890884b7178489541fd864e3a9208ec017206203b40038dd4808301041608d65130a07f44d8811d084a007476a8123994e1b548094041935207f408e825b121a11642af8211071e26a44d88985041a07dc776896b027e048c1bf888f100a1dbc020425b83fa26c408e8425130a07dc12d89af1dda25ac09183b105b1096e01981fd13620ccc4c28f69248624e20fec98504b624340fe89af066e07dc7b48f551272047c090914d12d5096e12d89a90a5b0b040158d6484b70cc40fe89af130a3d4436f81f703f219ac33987251e5625ac08f8d9483fb04741068203089e0ad40fe811d041e0834101855503ee046c12d921e83fb080c08e844f0a9e34244dc820d056a0edc4c285590422243406680bd0a5a1ce43ef87e50c2a183c3f387e903fa1f8a296d24300f504260849018852b0cc41a68f3d0da907f61f58f8a828300ac91840418082359208ec985023a458414a8449041a080c15a8605127226140fb8827103e14b442985a10ad2050427585c30e521c8c349869f03fa07fc11e4141903e18140fb884f0c6a06cc42884e5028212b429e452d8bb209544d780f30fe10a564c2811d03ee49148f889af0886209c40f8265044214b44298d010a8a0a52680c5590a9e07dc30285e309ee06ca296c81f044207dc41389af0ab2153c10682031a020a5430285bd0c2a182c4da884f10a221542cb852d0bf934062b48d00a3e3046c8f85245889220b28b0d0e1023b047403b91612487080c10881f9022e49060668092a2c3153c2af81f9022e126c049803d24620de208ec077130a11241068203023a0ca480c9161076e0fcc2ec82b523e145864b58985041a080c10881f9136204fc09187710126005401e80cca0330ef4894424b8102092c8b044a59bc21b5c80c446588ca1292239cc6b085a31ca233c47308cd48fe0418098a47b046c2f0912b1d2b0c8c15f811b0bc237d41b98e9524770c541fa511d9f924472900cecd0e0e480291cc36b05fe0b4a7b8c321090a11c42778de71ee148de15c83a9246b3ca43574e75998e39d483552338b7a47da918c2bf1ac93f4620486f31fa147368e690b28db71b6c824522f9c6a1b8a759c31706163aca916c0a9071948ae3828ecc879b0f341645229856611540c35227932e266410f4f2580363c92844c5cf2111449e2219126a44b11146315223821a095a907c36d01060252685cd0b01e603b45144da7864e369a098c10f02610e9622383a4a3e70d0c73251e58332064c10f4db1833636c2392c1210e4a40f26d8cdb123ca13746f1801b23e6290c0798a84a3cb378c00d811b059a1afc0cc8d930ca63a240298a4301da28bc843920f22a136c60cd8db11bc6006c16686bf0ca6479453d4db1821a066c1548de30036488c6d890f3150936c66d882cca447066c8a385d9066e0aa40868de300360b3435c8db10db20d4c54b46e78dce392273fc2391cfd474604480e69b63007c35a86bf0d72329c32986d923a1177e1de8115048e376407385cf0bbe02246d881b2a44303c4393521fa2d202640fc821ea1d70edc08790eaa43b0c741fa520d868239926e9c0f31a35350617982e6829b066c0a641b1839206c267ac3c31f392a4e00d82cc94833504166414d833a29040a684dd028e03ac07680f316ca31948a88cf50841053680a80f3241a0cdc00d8149029a0d320a9c6531ba505360a681531cc9290600d819d152647cc5204a939bc6006c0869147243a175c2f08a9314f231948f2864f1dd61adc07882cf16ca0d9c6e44a9380360b3435f86b90ca61b6480991e51525487600d8a8f23e73c948f951d19c320cdc8098063016e10948e84a939506110454945538aa60de2685cd0b14793ee61a183b102563ee290dc1291e55486613f85269bc7066c6f152178206339a90ac36706c9484e36a8d86a4231b547f1520f81560332906ca8301da448c516520b9c66467e0c982c10332087c76b919ea41316e48fb52078ca239ea0e5c1cb1b053eee3298e189bab37540294de39fba365c8f18a3b00360b3435f8d9309ba3eec0769206829f01546f086d70caa329c19b8de31c42053c8095207944e448c53a4d059a0a014a0a4c3370dae1b5436c8de1194e19447158e2102923862902c0b722a1480e0dc8fde9b031ae436c8d80836b07dc0da4f0581f23c12900c6dd1f0147fe1a0869ca2e745cc32e4f338332064c79951fd80560baa8fdc1b922a547e676b838505d93f766f58fdca28b026c80681809fbb04348a285b900360b3435e870723ee1ae436c82a904ae3f8c0fb810d13da3f728fbc4d109dd3f760cc8193048238747ee4e65803e39928fac5810a4545568aa8f80a3e7193c7d951f183ee095a8f7c3371fc63d640334f058102383a69fc0250caa34fc69086c11e0947b6198834a9187181c4614de39af2378c70c4131877a04bc08783bd1c96020409851eb86ce38f201dc4470075)) (q (ReplayFast.packedGroup 6 0x1da6dfc0ef1b7d497e19190b4a4bb0474600904917ed496e0409259997643a208ec11d17ed47368e08bdc823b33bc5f591cd14ae3bec5ee811d15aa494e7f8922b9e4a1b5a08ec11d171a339452b8bf7239b47342178f5aa39b047c095922a823b04745fb4ec781da494a08ecec7168233bc5f590b30db219448e68bdd06e63bec52b811d232e2b528e6cec7239a2d02763c333010204147638bdd24af44dc92ac0011fd947368e68dad15a9473600d91cca35b3f4c8d652538e4e195481152518cca1b14357522ba10e2d02677ce3717ed23ee22f883a91a348ac821429b89c2264214cc31d1d6107fe14d81ff0531233e4678cef11f62342927c2f11cda33cc926c46323f946e601291368227044c03c51379daa3d6485948cf8bca233a6f9c3271be50996221913684530994114450d8686143225ec23109793c3e0408f0e9dd30efc77451b5826e46d28afc34923713bbe013915e815b02b4777498d808226324f4c0e113d10b761a482dc9b5f0f946d750e9821a43a278bc31d1e2d16be2d7831ea2f316d40d94dc3824210fc1b483af1b863ed48bc86e28abf0204787855e92df25bc808524b864a4926085805e8fbf0cc43ef8736a48f0ef41b9908719da058c71e524580363b4a74dc0250be60d2429385210372122474d4e258372389271bc3371c6d466e1a08ca70d3a002476a41a9805606a2858c2b9233538d60788343024238d432a8f650002000c770503da07a000c76241398272093485852439bc21b5c8685241994e3a8a918c0011d45487e0808058a40f373c7bf4db78dae36dc36a51f18a7217548a18df2a377373c7c44f4b869e3d2c70c51b1810638ea8c5c017217545866f68f88a1bf06dc85d4d339d9a34cc39b50318a421a546ed43dd81d60f7280cce4f1ffb462c3314fcf89a23f3a7c5c66100713c661a18f189eef46747324edf9dbe421a7b7c38905cd3da67f08e809e9f00647a6c3311f450f3626882b71a621adc36683cd23ed3cf619b8fed00023e22718c0c7021a05f2285c58b11c10cee8388e31091e134419d850a9e770ebc213812b13513c2e6748aa89d9315d42ad83789d6b2cc40958bd49ce3146414485fc919f33bc47d88ce9ca70a1c0e948fb8c1e23ea467c607119d23ee30a88fa8a3b481c33244658a3a064423246eb9cfa03cc78586eb0002364c7b2424b878e092a71bc42f069a3d246af4df38baa3ad26dcc429075236e236dccc30db537561e192168a4b0d2429585250be6150a6e4c11f1ed9367e1db8d9e9b6f19bc65387249b2b329c65b4d8b868a360e015846305d134061b78364940b114c71b4a0185820afc17b874682a7391c00c801f02a61afa4fdcdb7132127ce2eb872a938f03c471549b5866a3efa4d8c1211e5526be08d8dc8933f042c4cf49a986820dfc7389016933f01ac72944bd8c6a12f42cb455f8aa6157c83680c522c9154e2a485528abf157c2a783789067181c4194991857e0c847c1498799a6354c0858078930b03c4029497f803e048477080031cc925ee00f8f4e85b73ddc16d493d9fc61b546538337008203847ee893d12ae066c0dc8e17122124f649e896b8372255e0fb81ac927b0afc7f186d5194e0cdc0fc8ec900c9126e0888d58830b153c2af81f906f20262070c55501c103fe07f901882ff13641938f8281c301040fc817f124a03844ab810b197d03860708185138d0f5e48e834e82ff03844e3817f12ae06166d8867282ff01041eb89b500de03844e38337003e126c35a86bf0d72329c32986d900c63ff41a6811f016e10940c2817f0566044c49e449b808203844e38fcd06ce042c24d43d781c2271c00c8337003e0f5c68f806481c301040fc83370aaa03844da83d7200a27cc4b58925003e01944b7cca70daa3efa4b5c04103f2256e0638933821a024a1ebc1b9038224ca070c04103f240142aa89f301c201040fc843b07ae394c0498957016e031c816892487af043402040e18aaa01041eb89f3021a03821ebc041026707e480240e18aaa0104037895700e22494070897f03f203c41d78e2b0cb6330c04c836708760f5a070c0e101f20102070c555057e07e400a801d066e01040fb80e12032047c09989f300c627ec65384291e9900c60cd8030927b281422089f2927306e48dd493583ee178408a825e926707dc6c18a00923b1b5c36a8de1194e362a486cf89000242ea021c04300290c0e1818fb492130cc46f9488f8aba153c40fc1a3090d010602081d50ce7083410781f70ce613940e981ac8fd30754155476f83823e22339c1f703650aae03c8cd281d306742434041808203a415541cb83ee0c940d681df00b903a619b80e9039604840768d91015f1b5c05786d4839703a40cd81cb120a151600b90268397040c391414f802e053a074c19b039603a433981170e4625ec4828d530a8a25ba339c76f01d3072c0fb893301d23bb419b894b08863dbc4a5833700c60074000923121e624f20e5c337039619cc4a587298e521f9e36a8d548ce7438c09083370fca247422180ef075e1ca433e86e302b20f5c05b86728fcb048419b8e21194e1b546c847df994e437a0e5c1cb0edf080c10881f902323364049806d0199072e09083370396256c3b78f031e5623fc29689428edf329c22491ac839707dc0e5425b8236096a394cca7194a1c92074c11f03ee) (ReplayFast.packedGroup 6 0x2a6a133c4e9049206ca07ac0f51649076610281d2837b00bc25082e881eb0b8458f896912ca03d454d81bd165a191459081d916461c4c36b8de11a62015c0758e83064212141b9847121cd076607a81d905c22c7c54d81bd165a19145908efb1d0506f607a8a9b037a2c8c16084831642006c7fc8333066a2ca4597817f21e62c9a0ecca9b20be287a0dec0f515363bc46d040f5837a2c8424181bd16420c9407a8a1f10220b844b48965066e0d3c36a8ca71f4e2c8c17890b50e3a22942ba847106ba14f42b08f1b09c245e20dec337069e1b5c69881bd165a3b347868f3c837b0cdc1a786d5194e36b459392311f4503d619b896712c60b8458f881116560d3c36c86510072030405d86dd0d1a07640ed8267037a1a6c33a86d70dca013c33c8b291b5a2c9c8ef80f51cb9477e36c865100720e848ef467985c22c7c1a786dd0daa1b64328803912ce258c06080bb0d1a07640ed8267037a1a6c6538678837b06e41708b1f037a34f233cc3f904ce19e40968e20a3bf1b7432384b2a17b0e6c259481190222c8c59283311ff63e9e1708b1f19561cdc786c1b91a7b3624597481183460b8450f8f0d164a20441778b21003243cc03c8d3c90230b8403c88109e1b2a6c50f801721762c9275cc01f1d7134f666c8b26999310ec69e42e185c2066c50f42e1a00a2c8423e91e719922cac592900516420afc4b489651fbe3df40dc8b23035e300418e836f01060b82664cb2b1f4e2a6c8028b21164a25a44b2902b1fbe06e46f58b2f1efa2c8c0d78cc918020c5c78650058032477a7d3d005002e3e9a6d7c3711b5d33266648e8518020d743584037804242f401b51e79bd62cba802c19d16553e9e4b489651bd6482c5978e6f16453a0e54d81b71f4e1b5c36e8d310d1a13c42678e829f4f43445934f8d875e03c421d82b9069a1b5c6f086e50d9a015c276914a9cd3006c07883af1f6936862418b209acb470c2b0498d89b2116422f83490a5e36824b5c14b1f19252e11885968da709fc6ed455d850e39a211bc56f046d153e18384271f4d04ce256814c81d303a4099420f89a20d0c36940e989d600c4339855d0a9e03a20e5c19b0ce500c6339819b006104ce2aa89e8806319cc0fb81330082263448b81cb00623bb44ec40318ce626ec01841cb826601044c68031009e01cc106821112ee04ec0909243101104ce0998031127a245c4ec801723ce2614469897682830dfc47640318062072c4a34031808239540188943028223fc02081f9041e40144a5420f8876007c19b834d0daa329c4b5806480630afc6b282d5041e08440184203841e080c0d55243a48619ca6bcc0e1139d1c7e38f8d78a48707844ab50f9885a43e291dc4c10a7948de00c90629b2b00946ca521d994e393a906c1f9197d3f4619984351fa1155e20b828b016217fc2ab838e888b11042228b9090a72144429860710a9358e5c28d63170547362a084770a7d4696884909ea32709ec0f182b483cb09ec0f282b484db09b411e4f4b84fe188c15a45b18b6232f23b1cb11036e325a1ffc3371e9508fe137823e84ef0ffc13b90a686cb1d8c00a42e1802a0b841b24d63885a10a45c0484d861648ea424c42f1ac52016424884d101e0fec402484d87fa0ffc426515b805e0d1c8c9510986224872424c8551092101440340cd82f20332866c0c70601394e0c68e528d0f1a843434f498e263d2480b4fc78732405a771c0c71e7d362e6c5924e8293005c0a44e7f89ca1492720d0f31b77000489b43db875e0f6c8a54d9b887a16f48a54d5582524832607c0251ef5303619b81210fcf018c65387e6981704a478c4c07866e1ad435c8ca70d821b64795901707fa0d32181c36906063e8a600d1bf1c752fde18884e71e2d2f762828270971b04a45b942fd857e0bf25a0c339246d25be0528413027d02ce6a7801505c602cc1c64681822e3562336c0191c81033e0678bf682b303bc336812100061a040ac4729866e1ca2067c0cf17ba295c4b74ad58b72469252bc1171aa5033e4b780cf1b5a3002067c0cf14ae2e32067c33712de033c6038d550dae1b543378ca70e4a2d041e18f6b023e3f1a52bc96f231a295c0358e5112df2fdc19b8ad512de47325f5c3451b3526e609a813722c925be23e896f18022b544dc8beb17191b0e00b86c31f812fae5fb8beb019e301c6748b41062203c47f186d71bc219bc02980031cfe06ca5f5cc0b17ee033c6038ce91682120c2a18beb14ae490c4e34beb9b760b4c2418c0d019e301c6748b41075e0afc1788beb1fc61bc436a8c0f06923ac418b831d1b1d36ee0678c0719d22d041d780f106ce33be21d8dba937325bc56a89b9090630324dccc011372295c4ddcee31ecd26e64dc8c01028e10fc27590cc937313ac0a38bf70a86117c22489918092213a4b7cad5019e301c6cf8df506e62e34241811b135e2d04076847d0a861fcc8ad807a823b13944c840cf823a30045fb833313762d04067896f14ad033e4dc80cf171a2fdc08e8c01133e3fac5ee49bb9f5626e656a89b9019e2e3408e8c01221203c45a08081137633bc92c8beaa21333bc5f5925d0dae1b546f0872716820b04715910914ad033e08e8c0117ee0ccc09480cf15aa03cc0578f50819f04746008bf708520fe40a3845b019e3eac5a040cf8252051c1fc80cf01de04f44038879022e)))) (q (q (q (ReplayFast.packedGroup 6 0x22be45588af0c1a22a245ac6af1f761b2a3c3c2ef1cc107ae11681eb1a5d1e165c1843b17011a962ad8b8886131e1c30a8784810b009c042413fa0660c22052c0a50516104c09f86971dda116a33bc27b03ba0ad22b6c10f17d912f62b684bc8cbf197c02b40f7a15a03dc33b86a491473b5c176412d81a204b2111c223052d226e068889a82eb05d4658489f8026024a44dc09d025912fe25f82f6832314840c885268ddb3c1c6e246e186da0dd46eb45db84ce0eea2d4c89f114513a668e904880a3014451344c58bae41421f7c01b20710b862f082e087770ba471d429d877616a41fa405181d601446858d97053a288a1f1c19d14410b8684f82e123490a76483890506e60c841748e3b08e242241dd83f480a30a740288a29120e24142418a2307c6451c274847705390f8e2418a230036175c519844114810a7614e80eb00a228a451785db07c6181425684c1098a460c44d43e3945e28cc22085bd145e176c26086e0853b03ac0288a29145e176c1f183ef1466110414e85430dc322b4454881502ee05ec04d92230b5a403214eca2f120e24141548fdd228e288c911829d0b5a0ddc2f143ef855a241c482922320a216b41f78a210c8a288c71d836f247d0fbe82882ad244616b448389051fba0fba30dc36f1c75176e4838905036e28847ee826707df288c71d836f05390f8e0288a290b7a28cc1d2c5b920a1014607583e30dc228842ed8a2f1fba288c6cf8a2b06660fbc5198def0dae34c402884f50b72451a028c0eb00a20e921f7c6e114423f74511832106e6241c48284551b460fba2edc6e114420c9c2ed91f11465176e51686e1144218142c585db06ce0dcc8608a230602238400d82cf0a621ae48a08a308bb71b845108447064e241c48290eb14563fc436b86dd0d6e1bb42ed884d0c3637d45498a228c373ab418045db945a162c30283270b72176c30d8d270bce28c429884d911c223bc17f83e11c191b8648389050dc228bc32281b714460dcc1908d9f090a11c45158de71fe22b541fa46e1920e2414174853784ce412a1f1c907120a03ac1f1846708ea28cc51183f18036111c52043e3945e0f8c5108fdd08fa288a1f1ca2f036e11f486e8a2287bf23bc478861511910e965138a2f074a28840db86451ff2288c1998d77064222d451543a5945a289c51782a91fba288c69d83711a7a0e9c1db83e307be28ac199842f1fe21b5436c86d10dc20e9451988cb07e2332c29b863d1d0e3762465c181023e3514205859b23890e96217833306ce18142c583a52182232c05b88f50c16461c0c04d3d945e3f745118a271a760dc41b58321145a241c4828d6b14664304223858b1a7a28ac22888ef11b614ec78d82fe9ad711548514d3d945a18142c590c10c0a0fe41338deb146214ec2fd8e0a9a7728bc7ee8a23064228b48008a33088e162c69d83ef07ea11442dc8a2b1fe21b74376861b0bce37ac5184d3b920e24146d1446788ce37ca695c1811a8a166a651c24104ad2cbe2178478965b0c8485a836b06e200ac1788315077622c429685510ac12cae199843508f12ca60db8ff888f334ec81c446986420bd4169846908f20dac6f3908907e52c9e65384d10d3a002465b48b58b72350a459c4df213d22c62c2858305c922861048205028513de27b84fd063d227e45888a10c0e227a458c60f0c1622c2451c8b51146185445945cba2e2379c193920f0b960fd2592c4ff164717342ee8d9c96430ea42de8eba963f084c10281aa8cf7077c0d7403f807e138400a412d84de34ac096867b0d492a6e13e81428a1f179c701850f060e1224203837b23f9287e1db90ae8fcf0cdc3f34999866e43cc7df870980023d7a14cc3490d6a0a6433c4703836e3b343818709194e364c65b80012071265e08283bd210e3c3c0a14969881606e42f2852692cf3acc660496582023562311d0931e5517f631185fc92c7168411f429d8132020c03f8e3b23ca0a741228256903f04ac80883b1194507660c681d9035519e635a86b90e421b6421291ec8ab7010c55f81d50cf2156c0cf881180f2438233cc1d521c2065403c455b8ab619e438cc30d231119e612092270146045c7ed455b83660c448c444db83823dfa124cfd71ddd010e0db8249175e136c0218b990ab6478c521455b8492136c2ad854d058e207a26dc1b704922ebc1338997133238ec5cc801b23c6290c26d84e521fa2f2a26dc01b035e06e426d8ba31a3e32aa26dc1b30482265c4cc84db0e32138603f916489b7003c26d4043857e020c26d8ba30e261b643288ddd14860dbc021809689b71c7482f8a428493120c26d8d9709be3edc2aa898f1f52092407a904b09ba03c45d482e981060ba226dc55509be2e444c481af1f6e09240dc904b0106417c7bf8a370e3a2e3a174c11b06da0262170c31d1d96136a07ac0f505d2068c59540f5943e13841748b2b01ea0b8458f8a9b036e11dc59642e981ea0b8458f82e9143e19e459681b71536099c592881116423cf40dc81c11a792046592896912ca0c9419b834f0daa329c7d38b230e3a42d41ae8e3a8cf333dc0dc848316423cf459246759ad60b32174c2e916420b8458f8033095a25a44b284e11536191459684e99f6e092467b904b031a13740418ce11f7913861748b21003236b459390f316490ba61708b1f01ea120c59681b714ae) (ReplayFast.packedGroup 6 0x1a6a092c1f303ea1dd4134828d058a0b04184877b03ae09b435186a10d5a0a4c0928189031612ac2224125824a1a6a0f9c77504d21f1414680df0a02145428c84450612062c3bd81d704da1a1c0e3415f831200dc06f82c5058212ac222818b06120a240f081d2814b00dc06f82c5058215ec2be84450f7e1454255840f0426180204fc0370f8a1ddc14680df05161ee42098f8f0a321114184828b082600dc30a889b0f221ee428c88b70582155c7c788eb0f7e057c05280370c2a062c0fa875f044e027c59240e7802603ac04980eb006e08dc3bb87c501ce0a3406f8615058225bc3ba814b126209a468c878b16461efc0f98221052e1e442be80a10d1e1a442d9864b0d5a39c414981bb061103de06880f6964b1a6c3518cfa964703ac009878b0126088414b868f0d3e258c3ba896f8516058c4b7492f851642da11bc0eb002608dc04c44878a96121a3edc5b3125d039e18c801301ce226c07147c58f8a185430787da939b05dc3a2493181d6004c04c492f9ce206ba482c2bf0582131c17b47a38f4600dc18d8e130f42037c30389050f4916562ca87ae8e330b0c1608718920b06bc18d8e710b6606ca11bc23701251f4e3e887d50c0e1f4a44fc27b2431226e20986968faf097c13c82b48f9f00dc18d81af0366464c28c825104621f223e5c89f049e37ba3e4c7cf0fae1f2c30387c88faf183430987da8f9f1f5c3ec86090f8d1f363b887650f1e226c3ad47778eee1f5c30c87c88f8b1f6430587d68f7300dc3bb86150c16402c3ec479b806e1e8c3d086070c261e9480587988efb0e4c3ca47778c2a185c3e3473f863606ba38cc40f070d169e2c085a71b391c5611082968cf30c6c18981eb045a079429544a78f621ecc30387b486130c243be44a383ce33da222c7cf0f9a18543cd430d8f261ec430a87b285fb111460d844d1725037e3e987d10c2a1e7a037c7c50fa6184c3e84037857e00dc06f871905821ee438a8c24806f037c25380370cf201bc251403788ee037c38c8d5d05fa00dc2a180df248619e4161801b059a1afc3298cb3126214da01bc0df003619e418d830d006e13fc16686bf0ca632cc498892f164500de06f82fd019e129c01b8a96894731ec54b8f6317990bf625182fd0f5d128e17e814d0582037c2538679058a1cfc29884a30f5a123c63e919115311cfe63d9191152d0bf616080df05f9129e39f87771bc60afc33c890518761cfc18d82c5058237a433d84a7193524160ce873e8eef0afc38c8ae501be357239fc67901be1c6403782bf0e7e2b945618a1d003232bc166473f819e06dc06f871900de1cfa33cc719057e0b0433c8af28e7f01ec39f40df8582037c38c8af3057e19e660c806f174e31349158d9081bf1c640378319057e0b044e68905003619e45d989f113de1ddc067814d1a8212b476982f716d61d1c5928b23242e07bc06f47778cf224144e680131b8a1ddc39f8d21008e0d9c04b4dc593de06dc6e28c7a8cf324144e6801b0cf2006c822901a920b0afc037831906262e74612833108920d3436a8ca71e423cac4d88c35023e2d44482908708bd19de11686769b4b1ec46d0c3970f5134463ab83a30f61273638c89cd155e01bc5618aff20361b5465389b0939b1c640378ac3139a2bfc2248d109a3b004400987489a231c6457f919d0529273638c806f15862c2421f831906263c845888d1d15fd272e68889b08f730afc38c8ae5139a01bc5ce89cb061a03cc0768da1185e2d446ce87b906ea43626d0c2bf0e322b940378b9d06360c3418980eb01da36945a84c9b857e368230ec0170c3900de00c82c118c20c6c18980371d72326a33cc2cd00de0b045d383190626301c33c8bc49bdf0c6c0d94cbf87361e5a037c06f004a37cc18d916080df01bc6f98cbf246e37ba6f9c06f140232fc57f806b14fe00641608c4d0636347c7164d5d95fe28746f98cc6997f280418d82c1197e01c46ae83371c0629cc7fd91d29c07357415f82c1140232fc038806f029a12b417d8db1004a3dec8c88a990a621eba6aec2c1140232fc038806f029a006c18d8313189a29fc7448e6f0c9a31f40f68eb0997f32fc0378e031aba0cf400d8fa09abb01bc65f8e03121203ac6ae80131c7d380e65f806f1c0603ac0878d1718d5380e44f8d5d809e35745004cbf809e280403a80c7113e0b04626806f01d64052037c10d1c0601bc5008075002632fa701c30d249101be15f8c25140201c4533806f20be2b92592c31b061a2c926f9c2c115e60c641898c070cf22c426f7c30d05822bcc7318a729403280415f82c105f21d1a500c1a31401375e16082bf05ed37164f882c30a6d3686620848f0e951eee3d4909d0ead1ee616282bf0586272c4e690888f6f1ee43dd875985860b041d183970eb240843db4d8186d239a26bbc06d243d118606284609a832bfc6d88c249a4708246914d3d8056350269dcca71c59347622f8904996307045834b17876e0afc1b8836b0dd92b5604d91b70125172e23b848315be11bc2408af90b962c0c549c36905921ae436c90d08b9725544a98de715262af40878df3162e36040878955059a0b2400c8367142e031c2e54a93866e364436b86d50d6e329c16680011ea6018c8ce8aa89467020c29b4a2b803243da482d095202523d60c88d030a41232e1e0904a8e2b2b9453387151831)) (q (ReplayFast.packedGroup 6 0xafc189836515620c245c1436586ca1c4c36a8d950e261b5c6f08e1f15820e2e2728379a40606ba1b2c331157e156c5dc801719910c4e14982bf06260c6e01982aa86270c4c01091ba86270c4c15c87130daa41dc00c8b99173642c48bb83a71f3a03d2189d19117250c2619890571f7d0afe2418293057e0c4c1848293057e0c4c14982c51e9a2acc18cc0431e850c4e55c8b83061b010c7a243099562476c5be42c5802e006455942c39566010c7fc42c1a4563e02149c293246e2e3a15fc033052f01e466d429394ae417c55a42898022353213bc0f91a49063e0c784b51a0509b6008896684d704ac1a080f11d9d09a60218d48847f15d46e6423782320ef4071c0110102038c7878e67028508be305860f10bd089e1f483e704c10896012833d1dc2000c76941f39eb2302a0f7c0111bb616bc2ff41ed866240720f4c2b90752381a0f1c12b086226a20bcc0ed1d1626c20bac17501da34b20bacd4701e905ce156864282af3eac07a40119402055c024801082af0afc16082f90021055662e81f3178d029600c83fe813f3c846244091804a41a2037c04903d206aa01bca2f150a1ca452140138ad21c5432485c280231ebc921806f014a00440098621047e027a009c0a500261eaa008c7930f561ed400880138f6234443d582c1073a1e9c68c8da08023184401b862b0f6605cc39a87110e621bd42cf801100260f443d381751f2605540ab836501221d5a0bac2270eae132484d4173a15205e41fc83fb0eda08bc3d4406f814a2804037817303c609fc30f81750f5e490c0f785a683c701bc05287ab0f6a1ebc31880370c1a16643d841739402078c39f406f8f6601bc0b986270f5d05ce3d9806f014a1eac11b8da50c6a1eba052c7af014a09ac3d881ed0c0a18dc31786250f261ecc3da859f098209a411281730efd07b613587b1248600dc03787b303da1e4c30787b50b4e15cc136426b8c6618b2134c06f0c0a158c16282bf05861cc437a82690f4e15d41bc8ce3079613ac2e0417384d6167c037860514020b0c16090a90bd60fe4280838702e61ea4202876c83db18bc16282c11a1a28040f6817b08be19e42f0853e84db1e9c134c39307421eea0f7c5730ad607ba11fc56b0b4d08f65f88bdf091e2fd210cc57f0b0218ea104c209043206aa0f7c7b703de0e841cf87c683df1d6c0f7875e846f0c64161831305820e1c1c580b1083d08be16182c101620e3a112c50704e9088e0c69100813f027c3d141f39e423242096c211025907be1ce875883d701fc23041df822a35aa0dec44f143d06262c085b0819b08bc06641798c1209da0b9c1df1ca505ae1a381bc82cb09fc67c406f8b7201ba0b0c0ed1e61057e090903c82630cf474d40ff81fe177a096c20923f104961888f1681ef0c9c8f840e781de370a050c0ff0261027615c919880df00dc07380f700de1f24050809d063604943e78f130365049601b80e701ee004400987510c261d2207bc125025a03dc1609008825b1f2c050412581ee0afc16082f9024a1d7407b80470e9d049609681250faa1c643de412d81ce1f4207bc7af01ce028404e803703d6129a073c0a1013a049411880e7120a1ed469781ef0e8d039e0508231013a049418d8d090a961f5413f8f4b1bd217f2050c0e7006e027c04e87a10c261e64050845c81bf04ac07a40a1813e00dc3d086130f3204943d2840f0f2e037c3c685a101420e6c3aa40df813e1e8409287a5058a0b0c67e83930aea1e52050c09f024a1e9401b87a10c261e64207879708260284048877c8143027c3b5812d0f41027670980370142037c0af80f70c26049404e8d1c82bf07bc0bd806e81bf028401b80f70c26049404f82c5057e037c3d2879902be1e6c49785350a62121a0afc09f01ee00dc309879902be1d540b08125013e1e9434b840f197d057e01b80f70c26027c3cc81250f4a028418d816302da057c6f48f12814300dc07b8613024a027c05087a50f32059434b840f0f2e0e6c4e6875482cb00dc07b8613013e02843cc816502ce1d120b2c09f014200dc07b86130f3205860af81710e89057e04f876b0f1a1684096c761047e1a8c3498789044a0a5a050c03701ee184c0a381250022004c0af80eb013a1f24037874904fe05940ba87710eb602843c781f50b4209bc4b187cd0d460fe4115907b1f1e14643e0818b0f01027601b861302be051c0b4817b02f21d3c39e87530e7202740508742813b027413f874f03ea1684137823f025a1a8c1fc822b20f63e3c28c874b03161d020afc15f02e605ec39d415f8022004c3b2816f0e9103de04f87a10f16057c0c480f704461d7a07bc03700de1f1c04f87a1024a1f640a3816102d61dd43b483d301421e4413780f6831300dc04f87a1024a1f640af806f06361a3c34f81890ebe05840b587750ed2258c3ed8790831302dc04f87a100261d440b7809282bf05ec3a841259c2600dc2f287d3024a132c2534125806e384c2f28dd7094d039e04f879f120a1e4a04fc037051a027c186809f006e0a3406f82bf058212fa04fc09f0f66130c6eb409f81ce027c3168595013d029616282c11a1a1eb204fc0370c2a0a343b480df0f8a027c3c880a18b6639c439f409f813e00dc30a85a1014208843c540a1806e07cc3bb81f5051a1f14052877504d20494855840f0f7e028411e86a302be) (ReplayFast.packedGroup 6 0x9489b8729161a3d8c5558a1900db020409c819f1bfe0052010c08500420c94036847d09061ca47938b7480db008423e8483190d0086010806d0aae1a040aa4557810a11dc2b583310572444c36a8ca70d82009439487e7226e32ac7e08b73023e140c77c8f6a80db0084042806d08ee46e463f406da3723202010c085004201b42d886811932155c3ef8729181235dc5ba45b38e5204045bb45b1810a11dc0d185568ad30da4164455788860a5408f8f6d006d01b6010806d190e322454185ab09b62fea036c08508ee322c54284db17fa01b480d805d0daa0c4469d402187f2021401085b11ec615a423b85568b6302142d88f63185116c604284771ec630aa2d7cfab1445169e36c86511b81087619583251855085e10e8217027635d22ccd087140d16568ce8a9e8afb421c54e457ba10e2ab2255c4e5095515ce10e8217027610722b4c7290fce047c2b4456b804a110c14a91370e52047c64a8f6d16f108ae1a48415045515a68278b4c85af15ec2be82d68abb0d247f48d708aaf3d744b28b4a8a7f048c4d84475a2d2087c065809a8637009414a913702af055c641422b86923f9c65e82f482af047c0908f6d16e10216042822b1472066c0ab4317803a3a42121c2431a49055e0ab8085156a262c0208b7f00860cdc18b913b171e0c8432f834f01d61b5c698848506e6120c23890e717450c5e042833702ae2ad45bf80431742197c1a780f1123a47ec07a429b8692105214cc2e9053509a62988298810b11d404282691bd60c6c0128c0f1c6e2f0c29f83b70c463e247a4811f03720dec0d781ad062e3c546a8453f981e2674020853f17750c6e6f58e37177e00945e4855706360edc7c08f890daa06e40d781ad194e1b0418b8f2b202e1c8408f837b1e29155e4ca80410a7f434436a8ca70d8232ac80b81b906f606bc600831d0106340214cc5cd1f0d02160ab808500ee0a6401284750a7e3e240f681b9091238dc73f8b848a7f2e1c71b8b85088a033c223858b1efe33540dc885102fe263223ac47d04d10a6614c808500860f5e2728ded12190b7608f81b905b9021614c826902ae08ac03b80851716303c23e8b86810b0f5c042804309d629140d183fb8a7a2052042c08507f60f5e021833103820f5a1fdd0d3179502165c48b8b08ea0fea008c011010913de00884f6853b004414e453580221bb228cc0111ccd144e008855c89af00447eb40a38022028a059c011016513260088cb48987004477a44c18022363a25ac0111d8512ae0088f82882b0044783438f8022330218fc0110a250bf6008841485eb004418f408b8022022a00ac01100290a6613481570456282426082fd00ee0044272829906423e0c1c7429989ca009427582f51efe07b40dc848905310bd655c82f5087620fc29988fa861317cc22c42fd82ae1322134c26905fa12ac6f183091bc612d2255c22b05fa445451b8b7d00860cc47fc800109562e6c25fc4e51cbe06ba17ec157045628240cd80251562136c7c48dcf15810a66292838e84d3130413482991b622e6214cc29904d212d45cd853109b2427c26c802506620bf41a686d5194e3ac479583150692047c90b8b951d2203d217ecb9305fa10a425f44b5981e06745cb4299898209a40cd8298863309945de42c387863bda14cc01b0456130c2988299059909a6260833105862e245cc86a51a7e09a2161c4c102ae08ac25a833106320c9c2f0911516fa0b0c5be80430cbe03ac395819f0fae098218cc33106322df45c980430586136432f80f11f5203d2161c33117360b0c00084ab9ef6068c5cb431980360c6425544b5946a12d451b44c99562136c56044c384562914607814c8983055c8698abe82ff00440bf44bf972a11145ce44ab89562e0a25ac0431de112ae8ed8ab0894f0da467744939f1206e47968efe82af43846d6822b02ae01b451c8a3d09263eac07a83af0d02290c04e908a892737ac52242998532301c51f42939d3e1b520abcdad02ae2e0c14983d914ae2df21eccd8903723cf2149c68117122e2c5bf82b90e260a4c36a415780f2055c90383d8883f04ac44543d99316010401f413189ca04c201fc0111b12074401f415794ae1a041ec815717463eac5d28b8f056e44e48ba80f482af107c1d78156883f44e420f44879c5e135a1ecd13907b22e82230c7270da9111626c852f026109260088cf7033e073c801855d0491107e15c80250e263e2436b8405837245fc36643fb981e2e1a0e9c2871a26074a1f4c6711c890f665dd8ffb0e6d0f4e1d484290db60f621e8c36320950e3e71b8aba857f160c8fa4293a2ee055a115c2bf05260e3c11583d11bd600847bd905915810f4638986d90ca23ecc55e431b976e3dec5dd422b857e37ac14982bf071e0c6c192805f07a20f4c0ea802107d23dec4cd8fdf0c4609cc16d849300423dec38986d90ca21b7432381c70d1200e411584b287d31c4c36a82b9179204640808bb722ee03d21e9c021178e3dec5e543d189060c6a1c7c47d06350d962f988f486370afc1498021033a46445cb8f7b061337ac5cd42bf857e0c24558905905250c4e1dc836b20690c361db8e6a858b01e466c42bf85260c3415f82c506620c4c38986dd0daa1b6432386c10ca23e9423e8abd217a00e2189c2bf05260c6c162cdad058a1c4c18c90db15650c266d682bf8526))) (q (q (ReplayFast.packedGroup 6 0x454405189ff01b626022d2c3310b4a3d422efc24b1c8644822bec29521a6177a257c1b922a62de216dcee316750a5688a8021895e0a547028020852b0b6c0ce84af052a00a42be8adf1efa28322bec4af00520a540128f7b2322285a257c19b05b70a54012802105b600a47c0876f0daa329c79589b1023e15f214ad20700420b6c0148449052a047c090857a857b12bc15e84868b870d9c6fb4513864e43fa222c2e92242092c8b14293853a0eea0aac3bd020a421c05acf0f0c59008616a82db028e008405a8029004a3dec7c481b9160e1ca48a98aac816b37ac0128029016a0b5416d8147004205540f684891f1206e489b85c3160105566f582d505b6051c01083311ea21b543608ca7195606e47e080250e5200a405a913702aa022455341558912170a05ac02505b600a405a91371602111458482931b0d02d60aa82da814713940d9819f035e065412090030a2637fc27080a309ae02d2325c26723620052324c5bf09dd18d622a8dbc8b4b1b5465390be8b1b120c58242db804a3e240dc8d8905b51626086849d01350b6e01482db0e261b5436082d5010a00943118f89202e047c0dc837b0b1a2c1c71b8589161d163601482db004a3e240dc87130dae0b540428331057238dc5878ce9155a45fc7a0431b89ae0e3216dc2db033a0c6a2b5cfcd016e47aa18dc2db21a60b540428029057215ac18d84db004a1c4c8aa8f890daa06e465386c11e56405c08f840106f62b342c4c4511aa206ba2b5c029063611f426d856b15950c6e014831a85b7434c16a8085181e1694014858905b6066c50b42db80520b6c8c88b0b1b3e2b7a2c4c0290b1216345898b0300520ae4268911d161646bc785458d9efa066c2c6458980520cc415c80250b123dec65b8b131606198c2688f411f922aa46748b0a8b4b136c2c4458d8052303c50b45898052303c56744878b1a162434c41ef8d2a07bc290426f99aa382206dc7130dae19bc6f08331057203c41d78f41130a000400181ed1f96036c24685a504de121a1fec3af01b6000c4c242db86620ae416d87130daa329c3608cab1e563e9428183fd08023d5a318c457109d18b628c81428c570dcc800462788aa46a2278cd9f0109125624a84d309e118860db8d328c3f005c5944611a10e2a7a16ec025194e1b0403282dd1e5517be39985ee8c1b0cc42ffc1b70cbd170e2568e7e8b833dec52a45b18ede2a522abc367011a3e62013c19f04ce362480181cf0a26009c05184d7016a021c71d453f88860212142c461209100a66d68028807f46248708311032a06bc0d9803f1d7900a616a8025005216c41429111010a188c7bd8556850b00a416a853f02160404042828505aa14fc08580850b6200a40128cb90c19155e89b85fe8a7f170c01485b11aa600945e98f89197206e46c48c2c850b112429f8b368053170c2d88557004a3dec3118f491efe07b408f837b09123bbc52b81b9004a0b5484b8085008244dc39485c1229a04040408d7d19ce3ec40148c33138a0c5418e821f050a14aa2e0cd89169d155e2d885c114ae0b548888085004a1ca47bd8deb0aad17062e088108bd7042c1f145dfa40e30f22d8c04f05aa0084085906f009e0b54010810b0b8616c419885df240e0d3c36a8ca70e6e354c61c45df8216354c5eb45c3804a17ac16a85df1ef6170c042860da26e188c2ffd20702ad170e84b85c28bfb045c8708045013517ae2e1833105aa425c0428f510daa329c65581b91e5a46222efc5c3009e0b5484b802082ab0cc40aa45c3809e0cc416a85c10042170c2ef85d11fda00047bd8deb150d177e16a85c1010a0cc42ef45c385aa170404283310b86177e7a885cb8dae1adc2b445c3a322293426d9207150d170601284928b670d241b2429789360a5a097c12f1e0916c6012804f05aa12b401084938216124a2b5c4d106623e0436a8ca70dae1adc15c91af0e6e3cac366811f074e392c2b48b3089273e2423dc1b907c73cb402f431b89b62b4204ec32d096900869038020811313947d44021810a0104010831b0112009404e8443181a0f8c82186d5194e32ac0dc847d08f50f8e23e8b14813b0104044847d1605022601280890886303404e90430daa329c65581b907c611ee8a98aa887c7068c3ef819d14163d3c562409d804a30342218aad052a44dc08f8dd5161d02260128b03129a2c1c56d87131f121b5c36a81b90d6e027465386c1074e26c480b91bf08f611ac552837b059202242b0431b810a0c6c52b802507c6110c60684930fbe410c36b86d5013a329c1d38f2b023e15ac7b5819b167515ae22190430daa329c795811f0dae02741d38025181a3dac5168f4f1695124e22180250b662ddc14a9137023e35fc64943e3804a30a464484db23222fec2498a828637021423e80250636110c606856b0fbe410c36b86d5013a329c1d38f2b023e0f8c7b5819d16610f8e22190430daa329c795811f0dae02741d380250fbe30348c881a31ed60f8a2b5c31b004a30340d18557804a155c5328b4f1eaa44dc08f8f6d1865155e2218025052a44dc08f8f6314623db4546431b8636136c38986d70daa027465383a713623cac08f8f6b033a2cda044c08924290c6e224831a827304048c49121061e157a010c331010a008409c847d16262c0c0aac2931ea104e601080850082172c4ac8b0515c2) (ReplayFast.packedGroup 6 0x16da3a9c1d70b6e183c45c4751a1ba309a3a7cdeb00e908be430822f106620c22dbc8bb03ae231a1e0c3c10b6d1a561a385150d291d2e420860710891d2622b81828e8f02043588f04849309243a2c58522691d0e43588ab0736229a3a0c21f060205aa39ec2090e7a06aa39fc28b050e149a39ecca11fb11ce68668738839b0d1c0e6473b81d23ccc04983010e7305ac70e47358be6114c32041cd839a066c0394731843e3b5c87a82e71dde0c02390c30105cd1c660cc8ed700291c5655d84dd1729073629881cd1e7209fc0f84713a2363b5c70d4319a24e0c62330c01f06823a24330806485cb0c0417247119f562d0a37dc0cf0b162fea37cc01f226d1bd622380ce81f7334c6a980fb00f11bb630284568db7379c1c746a581ba001c03441fd9bce07f2351cd39138d1a861998d0f06991a7e4f984568d33475452f4695882e0bb2349c337194e1b444b48ff48d1b04ac2148f5a8d172be42c58afe8d070e843ee43918cb6330c34186550da203cc0948341072239f2344c9d30e5225d2338c2f71001188e5f0872916650e461c890f88c4306e475b45df9a06148a142c0f1050909d637d873104e9030e08680c31fb517760868e1d1fb5021e6ff8086870f163c1c383b907e9078e5518aff0762078a26dcba91daa318a0bac33d004a05d2029c4db1b5a014a26dc5dd0bbe008426d8af68c1b0d9c28940df8252037a2efd04d0bba120c2ef8f250cc63a722efc021183a2d1416bc02505ad17760bf80528b8303b426e45b18d5e3aa436543db81e20f6a26dccf71abe06e474c448d86fe0c6c41c447585f20ff603a883e87d341546a48b9086af2e4476a8c1c866304dc37c42d7a3b23a42139c9851eca03d20f6cff3168905d609083e880a7120c340802103da306c4ed89d902ea006c67b81b903a2073c65586630cca378435b865100a638a46ee80eb06ce11d453a41ed89b21a040ba81ed004233dc7db8fa9037208e45a28cab01e2198c6f0866f07f907b667b81b91956198c35b8e48838f475c52d418b8d2e3eda0bac48300422b640ba8a1100323a8474441758042251c4a482488053084c681869480430cc40f6817500520b546ab85b10042136c49e81d502ea00a419882b90bba170436b86d51a62329c3608cab1e560b5c80b8fc1037209cc1bd847d035e46fc267831d09ce1b341ab818b181e248c6008e431d4d062e0c58a871252071c54883ad0d16123432485468b8316c40148f810b8117762d881750052120c54a8c0f08fa2a3a2e0d0d1150d16c66f584db89b6009401492070b8216c438945c1949a1dbc54345b18daa329c795811f0052009490390d30b6205d42ee85c108fa29422eec02900420cc416a85ff01e603c4042908500a116c62d88a528afb06e479644db82ea00a470244bfa1662a2a16dc4a9091e0bfc41e42958062091623885de844f03c40284175866205d40f6c34f20ae00820bac295005207b40ba8deb03db0a540148021148e089c532862114c6008473981ed1219089e0148295148e07b40128331097d07b614a8029004206dc8698a6282eb2994607819d14c1052e2ee8ad481b742242b0821f048a097a043c087002900a60cd81a30296008416a802901b607b416d829502ea2f5a0f6c025004207b47bf81b91e920dec60786230662470406d80eb0052031c0a582d522a2026c11383730afa03c46c491aa844f047c5988eb517b603c46fc8bd282eb367c71b8c0281b700844848029018e052c06d8331021a454404d817516762f5c1b98f8d17f505d601480c7021a026c06d84eb1efe089c0dc82d11b1214f443f40298296008401482d5010a136c6c886d5194e1834795921b136203cc08f817521e215f20bac0eb02ea35fc5fc460d82960b5404280291b2201dc0108331015e047c090857d210e1124306457d9676303c2be460d8102040c6be84590fe115f6339896d01462cfa26dc02502960a545eb8623044e136c89b811f024203ac0078bd51afa2cc226dc14b066200848e089a70ce6089c07980ed17a63794598422782960cc401091c1134e19cc2be80a317b5076e1b9809a8297136c075814b018e076c06d87130daa00847bf81b90c46188490681b7044d0a36906808105123494725824d1f6237fc7ca89f6844f00940758331057219a40d780d32249076e06d80210c46047c38986dd0d1a18840a584db01d618340db8ef10ce2031c01080db036e403c0ed828d044e0602338c0eb241a19c20a5c0db09b60b540428021036e1c4c31186dd02961a1e34681da8ce3270c0518c2c8c1b008406d81b706620b5486a8085018e136c07580f10c1a483401286210cd34544133809b08e219a472181b91b12260a306c2d50662008406d81b721aa0214075920d01e2031c778862122a225c40518b4e89b7036c306802085bb0c7416e40db8336068c33880db0d0e136c6044687981e036a338c19b0ce119e6000876e85b72fec07980f105b60212338c0db0cbf1404316ccf70b4b3afc7db457d80423dec7c080011e8d12be08f8121210e2d3206dc0e10afa434c2d28a0301b6322c2428e371e923dfc64a837b03720edc1b981af1d4e36ca06dc5a50afa434c23e80211932036c2578f7e8b4b15f42d283731bea012c80745a581c215f4869862d08fa1692316c9f50145169601080e121a60b542d28085018e)) (q (ReplayFast.packedGroup 6 0x4e022834900de1364009852f06c9004e0098045005213ec08984c9069201bc02984d919b605fc17a806b06462744344898a8227120c022834900de014c26c82f502260c8a014c013008a0d2403784d91fce23d401485f7010f021c825415d810a2e7a009c06f05fa062429880450692136427d801319b6356417a807902e2057420e8322802713ec240846f0a6201bc022805309d6004a0c4cf87065637ac1fe40138026062418f418b842609fc13d85de808b0114297806f09b21cac88781e51fce00a42f8904b0316021e0cf808722c9062e0378deb008a14bc24182fb0e560cac1fe4045808a36b4022832700a601bc6f5848305ca062c1038f87097a120c03782f704f1081e03b817b0902120c237832700de014c08a820707e5062e0378deb008a120c70982f703161364029806f064e120c13482e5090211bc7c385a90b6e146c17a82079bce044e4a289bd1b2e2742022c11300de014c0228cdb1ab201ac2418249049e081a18ccbdf0c462dfa124c2e3189a306462d8ba71b762902103c0450226336c03582e3090609240378e1305ee237445f861511b501160c5805300de01142418cd505ca0bdc10342e5989a2bcc6cb8c1884d32f7c563816f9b2e2f3a022cdeb00ee044c2408483008a09a40b78ad483cb136418584fb11e9044e0f28deb05ca336c0898d5885cb1204237806f03ca120c17d83271bd6014c27580130b02379c18f83fc802701d4172894b00250bf624182fa85cb081c6268af320be29ca009c843103a2114415859f0c16004a0f2c68103c90926820845a83cb014c037848304be384c17d824909f61d3c0f28279840e1b4c18f42078e96210a0f2c74f1c2601bc24182fb1bd613ac13c8697040e051c0f242798e9e014c037848304be384c117425f989a31545398c191456316a128c945137a27444e980ab13a909260378deb03fb120c17d83fc83cb116c171883a8157006c87b406f88ee02ac296806e816710bc5ea406f868e02ac0158745016601ba055c06f02fe01bc26c80ab2486427a055c06f064e092403780ab03fa0d1c26c909f0166082c0f288d683fb03a4037832703fa092629785d521f508a6839840683fb37ac055806f08de17846d6848100f607f41a3857f0b021d14117801d134227f489b89f0840f01d4412882b108608a442040b3890211bc0fe40ab80de24d4240848308de0d1c18088b10db501be055820704be09440558481040e27cc1a384d90a02116c124894b05c6066c0cf8677056a09e413f889f0a5613e41728195033e00ac66d80b300de0b9a172c07706bd0b8e18c8265085648945d542a781be2e540908b4884a302ac103825104bf15541a3802b0e8a0b92128c20713e61204055819f0b2e092422b825113e60bf44f98d5b04a213e428082a704be05bc1af425189b2094427f42498492081c05584f904b20a9e75285b507a1092610380ab09b213fc2e683d0843723bc28a88f0840f02ac0158d67068e0922055c483060213640558deb040e080c1a388b106b5081e241821b1bd602ac1a384d909f613f41018fe7040e227c15382e306c50a9e10d82a5054e117a103c34709b213ec7f38deb040613f41878483043602ac10382e306620d8e76b872086631cfc2fc842285c70d1c26c8fe70906103c1c182e30a4e412c14083c0840f37ac10384fd06620d8c27d8d4b06110d8e198845f04350cc627e8269821a098210dc21b015609a42648deb040615cc172c4d906b5086e1348deb0156080c1b1863b05ca06ae10d81aa85cb120c191833105c90d8e26c820b06b73834191c3bf11950b961a38ed705c6106c34a841885c70e143a04269815637ac10182691ae617dc8258383068e0c8c67b851f05c909a66b9830f068e10641c1853684a309447db40ab815627cc1ad826904060d1c26c8ea50da608b4171435f90aa209c4298270849f093c7db426986b602ac237834709b214c413490a101d23f9c240825509ee15821adc35b01561a7a1adcdeb015627cc226834709b21c4c1af85cd09f20f24818836306b61284670809686330c642398bb286bf37ac14b80ab1bd6113421c871313e6120c03a826104b203ac08685b50d2e04f41e4835f100a1c546398c8516221c5c61a471381563a92226c4d91f5110e66f580ab13e61c4c226442b887210ac5d4471389f20a5c70980750c1e2c7c7c2444d890637ac3408261021a01ec18088431076185c4154265889a099421a8bb485c72c7c10481ab1942063429542a39ac610dc8b741cd90b22174303885a832323cc478860b119102ae27d84fd06460c041a384d9015604340c882030e7a02ac086819102d60d1c12c82091a9633840e6800f01063dba0e6c34709b2005422c86430d2e1484171886c83230d1c26c8fe706560734074919e815713ec27e825f061e0c8c055846f068e1364151848103221ac40418cfc85470d1c26c8fe72256098439e826104be09e489583470e760a8c09e873081570d1c0408103242e3c3c3588301225202ac45887131c1e22821e8c34700561d14296801507a23a9226bc34700561d1470d84d722c918ee240846f09b208aa184c643061218ea39ecb1f045a1cf227bc08301320d6c27b45158c0e23ca17ec02b068e145417e82ec8c1f20bc42c860f10b91d4e42d88590c2a20ba389c16b0e2516de3a988c51186) (ReplayFast.packedGroup 6 0x7046c48c58814b00b406c814908de029403c917c897b297c7ef8481837207046c48c3288df2e5479e81b9038236245e140a5814a03642248dad08b2053c222c04911b1052652b80a4811f42d438e808f00bd029606c80a5161a052421ccd971861052606c80a51782052480f8a8a82930364052802118ae0bc45e0844911b23bec22c40a581b202940a4848115ba48dc50a438f8036437a0a4c0a501b200840a48645172a30540158d910dae37847d68289169105260108abb15ba2bac19b8d910892290436a8001194e1c747a98081154d029606c80a500f60c7c55d901f1429029606c80a5029201dc0bf8321079105260108041071e27542ed40a582fe3bec010804113aa028a016c0d9014a00b40a4924b17aa0cdc0108be308720f462e88a4e8293029406c802d019e2b340a48bd500360cdc7d1908317f105260d1807500420f445f140a5888a052401680d9014a325c618845508de3394545910d21223f342ab8c9488df0cdc586801b1f420d9c80040a5829200b472c80a4889b06e4711439f8042113423740a581b211140a4802d034601d42408b1115ba285422a8337014a0064427839f1f4112060db90dd2316297a239c1b72315111606c802d02920084713862b18b510e60358862829310e40a4802d01b2425c222446f94da424462c444d80420e2c5364445888a2a04848801f2376320a222c4450716111452f90f3000246ea222c44521a21b5c36a86b7194e391c7278c32888b297c546867921e510e60a4924b0059108e1778499068e3da43c3414981b2068c0a48b0d19022a2c00b842321e630c2211c0210846315a0a4c0d90346052421c8b0115ba463450a4439836e1d448c58698829305240d1842385de0ff20a4c0d908fa00845758c4f06ca3052016c1491b5a00b20a4c0d9083a03640168423029110ae0e091b288470bcc22c884911b1107603c814f88b221244274149810a008462787291f562d5a016c0d9005a2e145668149029e2f5400d81a3204e293a0a7c0211c4e2f8a0a4cb8517f211f438b8bd4805b0364016876316222f1419b90d5190a052489d8c34829300847138c5a805b03640168bc1161a053c640841d1862068c545910d1f9a05248098367084a3ffa20ec0211c4e315a20cc1a50793063c85a414f866e110c0799025002e068c545402d81b200b403b83c90832053c55d8add218e28520a7c1b721ba2e540a78a5e88330bcc41f43c98042305419b8aeb0783006c594402d81b20f0403b8021005a371c1e483d185de20fa016c3211b8e0f4417786cf1cc200b479a82d287a300840428aeb0a8a29b21e4cc5915d629b40db908c878303640bfc459109205fa1c7c0850042313c575853f036e35ec82a4365836e47521b1ce271aad036606c8363183a36b46378bef0c8a2bda1b1c0d913c6277c2ed435f868e023604684c0864701d440a431f836e205206ccc6301b20c7c6378c1d17de1c0c57b8343056e13441918bab1f562d8c0908f4106b7198c78c431f94ae0c7a19fc66b041d0c7e6378af70e062fba06ccc7101b20c7c60e432b803606dc8b9903881b303646388c6318de2fbc195924b15ee06dc27281b31f52094c5b180f110f5036663880d918e64144637832b97de0cac57b81b7066301dc40a432b8556278c4ef802681b331c463180d918e50c8e84b900514ed0c7e8028a7713c6277c05140d9983a0da416486b5194a13940d98fa904722d8c06c905117550c0e0c7925e83fb233c0bd81cc8323181447881fd0322181c66b88ee83fb1814479907b0e3607f20c8c605032207f60fe83de85fb0d0c78142fb9f56037a103c6dd0daa1c3c368820685cb133c81f42e1866609ee1a686d504f3329c8624269a25a0ec45b0426580422f3a12fd0ab10b9096e80882518dee3ee20bec17d04ae091c6a2405380a6081211fc0fd23a1077600b801b14b5014e0ee85e103ba3edc129904d19ee072426f82a900a619ec3a441dd88ee0772102c0450c5907f630085fb040a152c2cb41dd808a07f40ee8cf680ff01fc49941fd893608fc8a381fd008a065412c824f9d7a33da11fc49b2286443c1c7914708de120c88780451ab6115c11f802b193e09268d38014847f01d4180883a82eb03bc0ba4109821211120f2c25b03c9088e3028264843b161411f412d868a04b2109c3bf1dcd082e194821c83bb07741114207867e143a0fcc321162d079608d82e0835707e42704013802614920c7c2d11b15062e4ab8c00831310ec181408798aa2bcc8ea8c1880df313c3938b5480a714640a2404588ee004e029806f008a13ac6bc85d700250116275805300de35e40098045010e09546ac4087890613ac029806f1af2004c2f0805300de021c2758d7900261364237848109f213f4115408780a601bc2758d79002601140c4818f09f2062c12885cd010d063e03a82fb09f220fa0c4c531008a13ac029806f1af2004c0c58f85031e07742914113841606aa022c4eb00a601bc6bc801309b211bc24084f909fa08ac0c4806f09d6014c6bc8013022613e46f585e108b60b8c022804919b605fa0c4c05300de13ac6bc801302263a3c2f085cd12b613ac6bc848304a2020c825417f80ee213a089c06f09d6014c6bc801309f237ac2418cff163e3e14459829704be01d4307404588b60b8c46c4029989a2bcc60c91db18a9))))) (q (q (q (q (ReplayFast.packedGroup 6 0x5847f5900514250586199801b165d023e03f806f005a01d43a684c915b6283421483a92092447400f91ad0daa133c5718ca710e206e4711917c80ff01fc037802d011e0bec3228aff12921c7408682ad194606aa047cc1b15b206dc01581610caa015c078808e82c32b640159221011f0a245a2407f80fe01bc016808f056e05845088af521962bd41d4801f0682329c90e869d00ca2bf4267844c82c3023c0db81dd2072195432c86b902c2391c0e34161994e29d490e83411c2e3894634408f95b2306c52d81dd20720ea41a08655194e2c9c70b8e25184501fe037830107f901be016807f00de27a404782211b5a0e7c042842f00422bbc0108d910dae1b7c337868506e643c40b08b5a873f00844eb863518c10886110808f00de01fc1cf8325004231444cf80850a331ca47938b5a873f0884016807f00de023c199839f010a076c0108c5115de03cc6dd9024873f00846288aef018e04348a8809b16b60d9c0788db88443295c047806f00fe0084577802120be29ba047c06f005a01fc047822119a601ac77d82f103b64562110c08f04420dae28c82c4844301fc20e924b011f023c77d822086630c8485a836b05e215d4596834711623c6a110c08f1c4e01bc04789e904ce044c1dd41db885210dc5dc408f88de023c03f806f005a01d4110817f06660d4436a86d103b50886582905f1509076e0ed82ad105e051c19983a9021a1fcc0fdc821044207ec34886ad12d63e4420541db9636417c54b408f80fe10bc016406f83b636b4047839f03b601fc0168325133e021422c884900be03ac85986d70dca1b5401087c3064a3c9c198806e811f076c1cf8325011d14661928e5a89ff001488e43318662447227ec13d10110e7e0ed82ab2496076a198cd53115203ac1cf41db80fe00b40ed833109fa021485986d5194e008403b8129226e302c404801d15e240bc00a44fd89fa076c03f8efb02fd0cc60db833103b700b403f84fd08de076c0108af3004210bc7f886d506360ccc27f8ae908aa213c46c88e9008e21d41ca82d111c913fe1d48b2715e2250c27dc94501450a361a3869283b711bc199842f06a21b5c0db8de100ae03ac14680c703b50a36199842f06a21b5c0db8de100ae03ac010920d09fe274c27d802106660d4436b8479036e378402b80eb0daa329c000883f11b2059c48e8e910e0606e41468b5489ff06dc19983510dae378402b80eb08f2001400083a901e246b490680c70cd113f603f802d09fa01ec27f814f1aae01ec28c8a09226e04a400e8809051204f228cc333085e0d4436c865100f6053c41f82ef007212141b98ccf1fed13fe03f84fd00f6053c6ab807f09fa01ec0a7802d09fe06dc199842f06a21b5c6f0805701d619bc23c80030a323b9487780508a331214190804112160dcc238918511a2379c7538f1b1489145600b84788a1f0dcc80744fd88fa13f227fc3330c3d04be787812e89ef115427b44fd87fa0434101811309f7192c168800f013113e62678fa889ef10bc03a884e86bb10bc46c407f94ae01fa197c1011d26038a0bec02b06ba005204fc455022a0ab40b990012136061a03fc17d005a01fc5d7832f013e2bec5d78efb14f602f400b8d54865f00b403f82fb80ee0cba03fc17d18f627a44f5807f0c6a319a03fc17d18f600b423e89e913d60bec06382ad244601fc120916489c303c47718b6689b300ac32542fb95f60ea453d801705f6312415c83391bba193c6f086cd130a133c7d48b6685f729ec57d801713d227ac00f826b16ce2c7c104874682fb0bec925817c872736cc760417d87260bec23e817c8647005c69b8e1e82fb0c8c0db803115fe25241568075105e08240eb881b03b206348018ce1021a05f2171cd4f05c60262264c1b706450e4e23782fb133e00b41c9831b05a2012c6788743036e1324573417388aa17640b944c986fe21cc47683a111c50e4e016831b072606dc452439391aa2b9a17dc3930992336417d8078899300b417d8079065d0e7e27690c285f70e4c192808f07260bec016432f88b20e7c42742fb9b5a0c9422c832f084e0bec79384bd827a22521c9c47d072601ec25e8209156e284421080bd0fc512f60db807b102910e605e80a687a3116417888d887270e4c77d839305e200b422c88d9073f10cc2138ba887270e7c1b9847d00ee211c18d884b072a0e4c3f190a510b10e7e016845900ee0cbc213884e865f310c7908ba885c733cc0494149827a037c40340d985c6213a052cd5f188500b606c802d014a2f5419b83d117aa365c5668149212e2e120a4c33700423fb41a78be300021b540158ca71ea60a2459c40a581b200b40528a57136603a40678149065e18d45fc432f8292293c56680cf21a21b5c6f089c716720ab4124c247244505265278acd002e409c5c240a5804211bc5f1402d814a052401680d908720e7c25e84c90cda174437f801d065e122412444c99e7a06e40e08d89151910e65449091003e46ec64940a5814a492c06c843902922a2c82f8b0c88730294925814901b201d418f8a151fbe06e40e08d89161d05260529097029203642648439161913260a480d9090312044a8894f15ba3cf40e080a3161d12060db8645090224320a4c0a5133e0364010814908de315a0a4c021029211be178802b0e3a353c70d924c82932bac0db890d0372) (ReplayFast.packedGroup 6 0x43140338e2514350bee2178a0900320ffc7ad8fcd016e170c06f42f3824609dc0108077005a0bcc3228ac315e610dc094809110122c74817871c85e7048c13b8077005a0ccc00a85d910b6058421783510daa329c179842f06660adc38e88151a9e13b44258fed1eae0004200806285e710bc0108041010a2514048828d81462bc213bc12304ee01d4146831f143a424400f91bb16390a36091827700ea0054313802c84ef048c00a802d210605844b0895f018e0ba4134d00f06ea028c1c9424d85e60d72114c0011d2108866538aa9076204ac75b871d1fa606e48bd8b14824700540168123044236b45d78afb1d8e05545b34221824600548418c7a83e7133c6f64123805a048c110807903e600540918154816b0ef408280b4844300b40378015024636b403b81f3034634548b5414399ce3c3c8b4814283e704f406f880883430ce491a4123824600543228e59200a2842091c01519ca048c3228afe8247068c00a900102e615bc03fc19f0b350056037802d002a01fc61081a114c6007c09191371731048e6108c2b085206845318123187a008460b8333139227a47df86d5194e1b444bd9011023e2d3479f82770452093439c41238246393a0d0cc210042305c615842906660ea40d08b990252024461e834706a21b5411c919a83433fc436a81a1212e2b820d0cc2b24423b8c5a6407f802a00b403f8c6703422a1400c801f226e2ee42178f5b1ec204ac05b8f3f16dd068619b81a103b62ee4094809119160d3c36a8ca720f906860108c51056e10bc80986d5194e3b8c5b783b1025644cc78c84cf051a322a048c1f306a901fe0168feb002a00b41a0807f175e04a404881a100ce199433386c50de643e41bd90e100f2045c02f830b21c2357c624802b00920b9a048cbaf15f60da4375407f805a00541a0807f212e29ec00f80910343373c0e08c78811f0da473b8d5e80ff00b400a8afb00360d041d482b700fe29ec00f826b16ce023c63c8e4f0cc613e4366408f8036007c135808916cd01fe27086e6802b01bc016807f011e068400a8221172642cc36a8ca70666302c094907d1859088684b8a5d003e0e2c3b78c2c802b0684047806f00fe00b400a826900f20882134c02104d20214394871084d300ac82486d5075210a4199826909ca0d1c349828901bd0056016808f034201fc17d802d00de412436a8ca708520054004874d0ef21f0c0bd879d03ae21c200ad0490daa329c1d491ff099e06bc0dc84e910e2007400f80150102288a17dc06b04431d341104269964e2e6c3948fab169d08e6267869284530ea4214833309ca388c24c83470372148443885e5003a08a20d0c08f005a068411c83331fda3cf400081b9038244dc6c48bba84730684047802d00fe425c19985d11fe21b540858ca707c606e47c48eb7003a0a245144221a23a016440a80eb09da0f4a0f6c34723010686110808f811e01fc408802d00de01fc047826914b6306c00f8341075208e417d84270342308c2688e4f1ca2198c36687c302ce3eac0f6877283430d044df89c11b12139424c83470372074429080650bca199c379840706f6068445142fb9836007c1a083a918220ae40e38c231b1206e492880648473296c60d834107520bec6118d8909ca06e40e781b30cc208e40018ce1103e3cfc5a242fb89a2393c75c8663000a1b32134c2fb011e00b453a8269037207046c48c6885f7023c17d807921c201fa17dc02d011e01fc17d8019075209a41b4842703723ed407583e285f729fc2138369075204447d583e3144e06e475b86630dca3abc82842e5856e0cfc727426980321982052c1b90cc102467fe8064811f01fc037802d011e425c60d81751721023e03f802d011e029484b8ba913b614b47d58269012205fe0518c68814b023c03f802d212e14b415b80a502eb10b40948fab027a116444a4091856e0242052c3a9014a083c7d5866b01be3c62048c33f1815023e016808f1886009404891d909b5024662182d71dc62d82047c07f011e27444e7803e811f00b403f806f011e0ce41d482b7004a071c44780a5085a04a40488ed506f6198c33386cd0de6133c205827102ea3eac0cf81af027a2da44bc8eef200502965d8898f0145023e84b807f80de00b403f808f02fe029417283330042304c52c84290a2905fe047807f00de00b4052817f05cb008456b417f866606dc0108c132092435436b80851bc2031c79f805701e22d0a052c08f005a01fc0b080211fd62ba2047c07f005a023c0528af502fe077635a8568838f0cfc39b417fa3ba2b9a052c1b7011e01fc0168d490caa1b040528365011f023c03f806f005a306c56c81b7182200940bf835719520fa20bfcad9036e30440e3865500ae03c4063817e838f329c91090b919560b945a2417fa2a22d12047c06f08ea01fe0ee81c7011e01fc01682fb02fe0e7e15b8ff10dae1b54771866f194e1c74552807d076204ac75b913301ba06e42678d9885f7071c03f82219fd600b20eec1c700fe058401641c7811e01fc016806f038e2b6c82486d5075210a40158333164e2b8c1a384e50d2604ac1448a9e838f023c03f802d00de0ccc0e3871d085e3fc423c86d50002329c7488081168d071e0db833308520ea482484790dae00146f091ad00ae03c40bf81c71dc62d3a0e3cdcf1239023e03f802d011e)) (q (ReplayFast.packedGroup 6 0x40440318b3d023e3dac1e389b70c36372a055ca5317e610a41998bd90d1a0d3400c8b3d0dae3d8435b856a80df00b400a807b00de2e24055814314a61be45f9414397e62b445c4802117ce10dc19980e9031e2f647638b3d077a0b2c1b380b3820a050a055c07b002a2fcc0168bfd015610a456883330166294c00b834d0dae37844c288d3167902ce68a8285167902ae5f9802117cd01ee03d8dad029e02ac016801500f602cc0aa8459083a0bc41ae4155804202147d58622829f02ac03d8015005a2e040ba8bec82133eac25e40b3816600540b08bd3005a01ec0558109029e10bc11b8b31076204a485991370d421b5c36a8007001219bc7e9815482c300b400a807b015602cc08480b5029d055613880dc829f36b45c1414980323b6a0a2cfab166102ce016801500f602ac05983cb08b20ea40a2842902923fac19f8bdb068e04a421483a921a244dc36a8009047244720a4cfeb16f905165c08bd101ce4682059c3a9016602140108e41179d02ce5c08f2317bd02ae03d924b005a005403d80ab028a05240a78bd30166291c199834d0daa329c808897b233a2cc20a7c0ab0292053c0558333208e0fda0a7ce59149905267f58a472092007c36a8ca7021611ec4384145a12e01ea055d24b212e292c0558bd0821336b45f640ab803e0064055864d0d6a0b3c1b391968157329c74891a080f700540168109066601bc03d8ab1086e02ac13d8a0a81572ac421b80e900422b1c04f8ac5031e0f4204fc0b5156101ee037802d0212005404f807b015605140a78129029105162178a351fe21b54653897b205a481406f40ab885e0ccc05581451fde1b5c36a8de1194e43145238f9f20460554028414585f62df2055c42f015606a41708a4c81572df40558b82813f00b400a80cf021201bc0a2809f01d2063c178845906b9027e074809f0642176401089ab05c6058204fc0850042027c5f04149a1e213f20a2c077029e494c153409f81e610dc19990d5204a0f4c27684fe80df0424016801500de052404f8a0b085e24ec19980e9069a1b54653901124b62a7204fc14900de005407480cf03f605cc800856f0bb20ab422a863f0432045403a8145013e060c8f0910304963bb42c9836d0c063a0476b8fe519f907ee0378109005a005406782ad03f6293400b842f1fe21b5c36a8de1194e38ac0758a4d00ea3d84832897a83f701d408680cf055a051c21483a906663f8c3f9882f0daa1b440fd41a9885202ac5238017003e09ac8169205166105260848015035201bc0168109002a033c0a4862b019e0ab4199802114922f8400b8fbf0dae37844c2824916650526132801b00420bac87b8be080df00b40848015019e0a2c2378149055a2b147f58acb08aa0454800817300de031c0c0837506610a2e0168015019e04240a481a980422b1a0a4c0e90292115415685d90c7e086419c817320020bac2b78115018e06041458331035202c469e43318b363cfc6a242eba0020b8e010836706660dcc7d78bce85270bc40d284190616360a0a4c149021a0a4c0d1802b05e206541718e1b1d0a0baa149c02117c23fc436a92211dc62cca0a4d25317a63b8c1428b3082130054067802d159204240a485d906ae2f4419089ad01d20dcc0b0c11b109a0a4a0a4c109005a00540a48a4b17022b245f681611ecd05265c08ac901d201dc0a4835706622f421abcb811d8e055459a414997022b245f680f3085a11643f8810302910cc60c78bdf08660dfc87886ef1669042600a80cf005a0cc408483570c562fb21abcac91496005c15689ad01d20ea4213810d00ea007c1358b35010232ec1ab90e917bd0d5e45a906505b104265648a4b002e26b403a8357013e0514235810886af2f445f683a9084e0da41d2903686630054067802d055a26b4074833106ae2fb42ec8455022a40040b9832108d20dc48828ccb1a550d5e198846f17be3cec7718b3486630ab419885d9211d0ce6185831503bd0cc6063810d20a209e62e98ad4831f0c8485a833100ee063a126c58305d5058613c8654816b0ccc92b406f88aa093200ac02d00de005405a8161187e36b4610833315c2420c5cc843722462d34076907482c300546d68161016a0054037833900f60a9a19fc7c323590ce60b080b5002a01bc0168075224605145338ae516a2432470f4145822a11542ec82ad0306478431f828b0289058600a8dad016a0054037816100ee0a9a0b0c02d02c20ccc05a801500de3b8c21783510daa329c19c8a9f1d6e06e40e08d8915c50ce60db8815115211540b3841f16a10a9e0aa813d054e2022179c081238604220b0c06f016a005401681611b5a2e44094834115b20bcc32a8ca70e06019c6e78c2285e72e4456c8fad02aa2d120b0c06f016a00548418c2482470e6444140b5816a0054179807919b202d4179812302c200540168339148628647638a2f077a3b1c7ce8a2e86730ccc00f91370ab6471c55f42f3802a396401680150246058405a84f7246e2a5a05ac02d002a048c0b082f31b5a01dc217833305f62afc0948809016a04f217dd22b06a10bce672833305e6470458d42f388aa10bc4c8835c812310dc04841ef868e126427281ee82c305846d6801484ef037c0314161805a048c13b82f302c200540378077066610bc8be8351107e1b5c36a82f90d6e329c17d81290122) (ReplayFast.packedGroup 6 0x21c1a287450e3a0f5c66a80ff06a224740dc81ad048206aa07fc8ab084a186430988af113a0594456408780fa0cdc0db803b005212042238b2b06a2000436a891d194e06e40e08e911b12454c5a7407f836e0bdc452403b834600a403e803b00fe021c22884470245021e19b834f0dba191c0438e111605021e19b834f0dae34c42de8f3d03e613ba03fc07d005200ec19b834f0dba191c04382b709023fac1cf8e1112aa0cdc4a98b0b086a01fc1a886d70daa19bc1104087804225144a18f3d03820a3201dc07d005206dc01d407da12e01f4564807d021a031c0148087241e26b43398268810f04345e88bf30c0a2fb42de8369087a3cfc59a80f1111222144408cd1201901f684b807d13d627a4063810d12b6099c041809b0aea15841348ec880ff04541de9085048e08fc7d480ff09ce05a4092407d80fa00a40638ad900fe04349078949128e09a203fc0c71292251c57a85bd06d210f479f8aa3075e0f543748707014647dc57e407d805201fc2de810d241a01f432280c713820434907920d04d101f6381807c80ff00a403f8115018e4834907832b138209a203fc1b7018e04349068f3f00fe306c5a280f1198a366a03fc1b700363524158865b060e13446618dab00fb276c0bf4029a12e01f40aa807f010e120c067804500522b9419b8b1d0ede00048798fa116120d9c1db84511b4d00a60228029068a130c19b80cf026a3f8c3b786d70002378435b82cd185e33a44c28b50826b323c8678c408053008488b80288247111442740d7a4aa1dba043c4c500ff055403f80cf018e114c08682ad030204dc09a91e90ce6459203fc07d02aa043490680871b3e035c010807f18aa27e426c407f804233a40918b1b16f63184078807e824704349068ce9024600ac0e3c3450e8a192a0b0c2a5053e087a091c02115e62d7c07883370bfd035e0638453021a0ab40c091e9021a48344dc4087818e01f40aa80d7010e048c58d8c8d187e006c19b8fa1029f0d9c80741238042043490680c7024600ac1a28745029e2c245728337069e1b5c80786b70939053e0db8337078224340e080a31881048e579838f1831021e06b807d010e2c6c8ed8c3e810f0f2c03e80d700420434906815519d2021c01583450e8a048c5578ae5075e0adc21d91ad01462c72091c337219e2d4407885fe810f2bcc0db808681af01f40aa80d702c20ab4086908308a6031c0c0811f02461cd40a78c8a82c30584156810d2106048c56d873519623cf20b0c2ad021a420c0db81231fc61cd436b891d1bc207046a48c2c81af0f2c0aa80c708a60434156812304f2190a03ed09700fa035c0b0416b868a04c6231856681af01f40aa911701ae01f40aa84c518d603c410c4123818e026c2b78ad481af01f40aa911700fa035c6358d1b0906309206bc4c500fb055403e80cf08a60ab44d68673018e04344dc818080fb055403e8afb15fe035c0918afd038204c48418afd09a203ac2298af5055a0d1457e8343018e33a40c08aa3023e04dc03386631e820adc3c1823715b104c6573908315ea0ae467481c71545048e06b812302621acc8da81351292251c8b2413181d625244a382ad018e28140b5827881af114c57d8131055a07ec2ec80d683f70ab457e84d108a62bd41a180c719d20434551876703023d0408f835a826304c44a48947018e05ac156810d140a176413c416b834a17cc015845305e2386c0b58f97070a0a82098cae708a6031c0918afd0e6e1994362810d110a3f1c433412382622b9a03ec07d18f61c0c63e89ef13e2028a03fc2f1021a21fa03ec15500fe01f463c824901d60ab40918c4908a6031c674818116ce047c0788f1918ce198c8008efb0d6e07ea124c2ad18f2048c6248453068a31e40e080c7021a060408f81371e32198c6f08f9f10fa308411bd0990acd048e4f589e908a61cdc65c866318ea378435b812301d613846338469200207ee7978c2082473e7c23e8c2080fb055403f807d036e1c0c6349001037a0d9c1908d211845035e31f80c7021a06044338885082e048a03ec07d01e233a43818b6880fb0ab40db845300ae1974383870f19d207ec156845316d206dc063810d0302047c06b807d126501fe03f815508a615741568a050bb22764051407f82aa08dc0d282ad0e6a28142e9807e846f38e411b8c4916ce03c468b8c2109ca11f42d942379c72114c2ae81b7055a28142dc823716a603c402b865b19860f6c063810d10c908de0db8e39046e03c44bb80a2846f17cc229833d00f6015c08f865505ba1c0210ccce916d5071e1d781c683f73f3c2dc863f0bca14320d4c02118a5063e0108af082eb1f8c425839b072a2164266884682e719e47d14161898a2bfa0aac2050059053e0e091ee82873f147c0407b8ab2015a016c07b002a00b40378dad028502ae016801500f601bc0a18bf301562e2421b833317b204a415b90b3226e1b5c36a8007046e19bc65386d1167a3fd48ca83b101ba2f74899414397e602ac5c4833317fa050c192814f14a63efc36f86851b7e3c9c59e414f81562e245fe8143064a2fcc21b89b701d2053c5f3802b05e242d41b385750aa20cbc59e80ef0e4e1b8c8ab414f80422fca0a1cbf31c822f62055c0ab19ca294c5f9842f1eb6047c0959087167902ae5f9833301d22ff484b8a530156007c86886d5194e))) (q (q (ReplayFast.packedGroup 6 0x1ca4042425d9e3e09220bdcca702f509266f588d3049209442418021144a29bc0fec3af01e207f2128c02114e109260108a0e847f3784337916d1ec908660b4807d14ae086411f8deb148a24b43948248847f086411f8deb09062a5419b8251151a10ec1a886d719d23784372821b1462001412bd14b1c9a13b47a04251925a412436a922104930a54518423f843237ac50d421994ae08620bdc12902f605c210cc0e9043208fc1248cf508760f2c6858335204a0d4400086d5194e21c40dc8345038e06bc18e8216849308fc674843b066a0d4436b91470dca16e48a58907038d03f607e82a9048e095a120c00f05d908fe469913f0906088411bc921038d088619a84292092086c36a800524423f4c517421b86a21b5c6f0898500a2409210cc903040f03a40e341fd88760cd48d68005204907ee18e81ae82f70c147fa407d82d205ec03e41f38e0a13ba0bdca5702f5077e0dc819f831605fe1b78ee882f705fc074819f02f60cd40ef85a71ea1078e4a881c683bf24dc0e3417b802e3f8c7ef86d7037237840bd41c79c66192c0078718833f067c0e341cd81fa09720e3c17f01d2417c19a801f1f021b5465380650372120c4ac818b1c66020c874417f82fe071c0cf8a57003e0cd40428f510daa329c43881b91eba00848a98aa0838f0cd400b8f7502fe02140cfc9b50dae34c4268903b228d05fe0bf819f010a120c0e3419f8042120c0cf41c780422bbc1928518833f3954577417f890600844eb829500422d6c3518f8082f7454c139407d82d20f2c0748a5702f600846f5817f09d6417c4ae8af10876434436b86d50dca329c0cf8b0f19d22ab41d782a9228e01f42dc85c907aa0d9c7748e3a833f25748088295155905fe0bf801f033d01f68a392230b5a01f20cfc01720c243420bfc483163105ee52b8deb02f62b044ce801721a21b5c6f0829504e505ee2a28f5d155a257414a416982d205ec8888a370e5216ba0bdc169022e017c188837882e30ea48cd416981d20084719812320be24fc8cf8ad68247244c8cf8a58807f19cc01f40d98076116c06c40c78202157a055c6050a6602aa056c2ad0bb2077c22a863d0b02379a014c04908fa01240b4802900760124063810d01360ddc4ad80ad033e41442cd862f0245059e0108ae882cb172c1a740ff876204ac352404981fe00a4841804882ab1d148b2414f8e8a028a0a0c021182504d619b904907522c9c36a412599523c6207fc10d018e026c2ba8ad481cb456c6a786b081a3094475b4049834600ee2a180450a8100a6102803b02d200a407280d103461814010804918b9039606880290c0a068c0248c7481a300ec4cf803b01fe3bec0148141024a00ec07f86051b8e3354190811502aa16e46a1813502e2053c3028167004207f45f286970b1622f40728887113203445994155805218146e38cd5029e00845f284470a16162c477804702ca23da0a0c03b01fe00a43028dc719aa04945f88bdf0b160c8408a81551a862fbc1c3814082ab26b433985cf077504960aa8029024a16e401d80ff0c0a371c66a8321022a350c09a8171039a1d4c133862882ab00a409285b9007603fc3028dc719aa0c840bd4125824a00a401d80ff02d200843028dc7066e111c1a886d702aa012457641559a6206dc27a4125805200ec07f812502aa0c842dc81151a8611bc19085b9022a350c3028dc719aa0e1c18f8ae70d16050457b4155807605a40aa80ff005200ec6e3860519aa049442d85cf02fe251c4a48ae70d1623bc22883e707c22bdc71d81e3063640d20bfc31f024b00a401d80ff0c0a371c66a8321024a16e40bdc1151a8604d40b8817b03fa1a5c6ec41718c0a0fcc1ef86d3043504d62dc8605084a184c30b860907e6233436988f8824b00ec0b48029007603fc6e38155024a05dc09a816587ce403a09ac605026904963028dc719aa23bc092868a82ab00a401d80ff0c0a371c66a8155188e2b9c2c581b71155055608a84251b8e0c842188125128e252457c8af7197243b44fd8afc824b371c092858b13ce27946de4125836e18146e38cd51155048e168886c81ff00ec0918e8d005218140d1812319aa049407f814f804221642c58be482470494014860501fe00ec0d18021024616f437d8be105e20592091c0ff024a00a401d86050dea048a07fc0290c0a00ec0d1812517da2fc42de858b19aa03fc47b4125807600a4092814f0b7a00840aa8169805611bc29681c682cb33c4470415595d206dc48681b903823624629414f829e049401486050076111c091c0ff02450496014812502aa16f430281a319aa38246324155824a053e014803b0c0a04de07f885a826b067c69a88ad11ee06dc3454125805200ec30280ff0052067c09285bd15ea06dc0d186051a6a38546324125915a06dc57a843d024723c40b8817b04c103fe13380ff0a92178a07fc67304ce01f62f1854d1c7500ee84b803b00fa068c014860500922f5a03ec07d005200ec07f833706a61b5c35b80c70ad20b240a78aca81ff365c03e403b805200ec07f81a30c0a012461b40ff807627a403e802901fe2564063812300021dbc0518b188247111c879911f029e2c1207fc3f1005101fe8018d88807700a401d807f0346181456f80498b16335442c804911c1021e0e0820680ff068c0db807d0052181419b807f0056) (ReplayFast.packedGroup 6 0x1e40ef8e5902cb0034526833702ca00220efc00d1416365c004417b88d605ea0e1c03b22f9016e080805b061e038a0c5c5f30a6614820b3c4a520450376180845d107501f61938240801b48dc004c009001a291c06e807d06d6293206ec009001a291c487807d149a03a40108a4901ba057e1a383211b46130206ec009001a01d4523847d01ba120c52940dd801a002452884eb0a7a03740b3802c81bb003400480211492291c03e80dd149900360af800900fa00345e9801f1f1206e408c83e282f7099c174914e82bf0034004905f158900360048987071600320a0c3210f0e0bbc2c282d313f6108a006c141001a002403a815f004205ec241853d181201bc0b3c60504dd057e19b84eb08fa14f4037905d0c0a12145678d271c1105060048337001a008403a815f0282059c0749107136e15140fe8b8882f7389c0b3c48317cd057e190802109d6057c23e853d02ce151441f82d121d602120b3c3b706420d1417a834f099e078a0afc485076e0c840748ac7127607ea0a0cac7220e2b42006c00900fa417c565400982820024006812380422962006c141001203a400640df99ee06e48838a5f1226028464e8a22801b0b547198122801301f40a080091aae0032057c02114dd00360108a6a8013002403e81411e3a37ac54383251caa28f402f80eb066a247c0808a29089204841aa86d5194e1c9c03381df150100266f580e9028201f40af80af001a43c4004821b09062a545218a2f15163e040768460815f003487880730012240c50c8a09140e11fc23684490242379c883826d027a1174403400d8012367c087924706e640049088ca70da2003491e817b12420c5c483400d952a28bc5458a97085e3ee2004ce2706e60c840068073001243c406e84eb066e389c1b9813d1fc608dc06f842f015e47bc404880701d606e429d862f221206ba06ec345076e3e6c2678fe30dae34c408d81808013282450d844909a207cc2dc90d900120edc08d83f4801b3f8c36b8d31038e451c904892c80130cdc48088fd142e281c50d8a15085e04ac1d884d11fe246b436b86dd0daa0034004800b057634c43378647194e1b4403480dd23ee102c20481c50386168428383810579057e48f81c6828337ac0b3807d02be062c6d68140831736b4897802118a60c940108f810daa337c65380851e06017c0808b5482bf059c03e815f031509360908edd1e05062e6d68c2d066e007c7c086d5194e388408f9111172644dc7818c271eda2d1a0afcdad03160cdc1928e5510920d2c36a8ca702be0c9402f8101218a0934641415f866e21241a586d5194e2ed4793815e849b431417e8b6c831736b472a824d064a05fc793818b0fca2dc20c5cf810daa329c00f8f8905fa06e44be818a849b264c0ef8fde82cf37ac0b3408d86420232120c5d50a7243ea110c5e1228d084e71981ad9e6643a20b3c0e900fa059c82f8adb066e2b8c0d68ab3042635b41aa4213803e1b54653806305fa16520d6c33715c6008456b801f127e3e047c486d50372043c6538063023e421c54f901115ba0edc228834508360e0c5fb81ae82ef0cd48de416780fa05dc0d681670442005c109422180420c844a2847d1fbe06e491c818a8427409c27841ad80fa06b40bb41e38dae378469881e283f30edc190834503f214d41c182410425086e1908345082a0edc0bf8e3b2246085a0d6d05f035907ee1a281fa83fb0c841a281f921d506b607481fd003e0cdc074821b035a0d3c36a8ca700c6047c2bd8d9f1e062b020d6c3b7003e0d142688f811f121b5c36a81b91a62329c031811f1aea062c0fc81ad07063c547b8421b803e25340ef8f8883fb163424283b706420d14883895903f705fc29a417780fa05dc6ab8167a0be059a0bbc07d02ee07f20f8c4910916121a0f1ce2b01d60606190837320760fd20bbd05f01d207ec19b81e30442086c713801f1f1206e415484eb0a7606040f881770a1d088600f842f06a21b546538edf02bd086e15984550303007c1a786d5194e018c08f9011021e060405b83ff000a15ec8aa83a719d907ee82f8b07160203ec00f9043226e3e2436a8ab90372329c4bd9011023e2a940fd8e4a8433161412641fd91a6120c82f8aab161a404465386d5234505ee2f08e9506e621343a2415f81be25ea07dc42f1ac101f603e815f148e03ec0af807d02f6282c469804514a60cdc510843b04360d4400286d71bc21b9412b417b80fa057c523817b01f703ec5108729249628d20bdc07d02be291c5058a550906294c0bd8cf503fa28820bdca4f0752234c110415f8432434400f83370daa329c03281b91b1201f419b801f21a21b546538063023e01940dc86d90ca21b5c3378de117b609a41398b7d02f6057c5ea8f6d166109ce03e90d10dae378400f83370daa329c03281b90bd609a65628e2b138e03ac8338b3083e707cc1aa42658796099212ec53d005a181406c421980fa086412e82aa84cb110c3c2425d80fa492c10cc21920be2ac412e801f226e2b341e18ef70fcd097654e8f5d1561086610c8337003e4344124c6d5194e41fa10cc219003e092419b905a84930cdc5698a9d003e0ebc21d90d10daa329c03281b919ee2b448d6800520c508661c58075090611f429e8ce9079601bc30284410c6105a6376884e80fb05a403e8219004209741248a251caa)) (q (ReplayFast.packedGroup 6 0x329c66e40fb868a03ec19083b70982037c02880fb0642286c08c8449088e28240de8a1c823300bc07d805101be0cdc47f8903001a00241a886dd0e1e10ac244811881f703ec02880df066e284c21d83510daa329c272805111fe240c0d781b902ca21c207dc0df00a2284c21d80df00a2286c19b800d001200bc1aa86d5194e2c9c78c83a7075e047c90b8a06815f01442178449147d0176028843b089228f2028c00d001200bc239805100ba0034057800880a3417c02e800d001201440108fdf038206e46c48af080a3417c0e1805d001a002419b834f0daa329c028801f1fbe393c7e181b9023e03ec1a384e5036a235c0af40fb961e3a442bd4051801a002401781c300ba075403a805109d603ec0b4838b0a7905a60b4802c83870e2c006800900ba075403a802f09d6014429e81d91036044c58f8345038600c40eb81af237e20bc273822d1c76327c1c188a283870034004802f00ba075403a84eb00a20fea06fd24b01bd0266085809880a3014402ec38b00ba007c249418b8222062c02f405d801a00240ea807900ba062e1888ec080a311f402840df801a1fa40044051801a002402880af803e1dbc7c4806f9b9e2b8a028c02f001a11cc004402f805e0144057802100a200bc006848314b100be006800903aa01440178a6301be0dac06f800d001200bc028892714c603840ea80751c4e057c54a853d0382062c037881b151618142f3825e8317037c1db8345001a0024017805114c6389c24281d500ea0c8449380e10a02070429e881b03f2119417a40df805e01440c5802f00a22a14006892714c6038450c80df1516412436a9221048a28ba06fc00d005e01444938a6301c205fc1338e3a805f00bc0288483220e0114006800914ca297c04880df146d00be028802f09060034004804514ca297452f81c109d24134511402f890611dc1a28045001a00240ea8fb719ee00bc1409099231d062e0068a5714c5059e2178a5e8287011422884550a82014a028c00d00120754028898702860034004801f066e1dbc1a782491879050e028800d02860022028c00d0012014482f816682e7076440d4167803e0cdc1a7876f0daa05cc58c4165803a192a08cc48503f10146006800903aa0812006c18b001a04640ef400d80a205940064051866e48dc0b391c11431003602881d500ea00340c58337246e0b1c18081c3069e1b5c6f083ef142a10bc05a883b08aa28220b2c05102ce075403a800d03160cdc16381c322fa0d3c29e86d50d66329c08f925500c50036028802103aa0cdc91b8167058e00340b281e3015607bc536914906a21b5465384e51f5606bc3108a2483df00341a3805103aa0b1c0b381e30156062c0b28329098207bc1dc84cb09320d1c7308fe10711078e0c58165065212ac006416580a2059419b9237069e078c36b89031bc20fba0f1c05102ca062c19b9237069e1b5c6f083ef11fe05ea0efce5703150036006923700a207540c581df00f2078c66c8a1a83c701441c7816483bf003491b805102ca062c19b834f0dae378408783ef1cae286a0b2c167246e249c492817b031501460c5923702ce0594028802103bd0146028818a83bf36c46d68a0e80a336b4028418ba46e2a4c00683d9150d06261a4818a82e7329c84041158b960d52007c00f1a9e386c0f68300806f0ca4260400d81ae05cc6d681731f56045400683351f021b546538037147a28a492a8f52806f00dc7c086d7066a0f3201bc0371b5a05ca01bc1731f56059c0068115006d05ce06b8172824b408c090812482e70084006833500a2470450740d7866a035a0b3c045246e059c12886810042059c91b82c1141d059e3409237008a05cc0b38a1b148a062491b81f28313441c022923702ce286c0b98a45150e03cc0c4416780a205cc91b82c11412059c0488a1482cf441c0b34173a46e01140b98a1b03be445c9298a8c83bf01140b99237150e286c00d81df21ee2a320efc173246e01145438a1b19d228c4078818882e748dc0b391170582285402883351f021b5465381c10ede3adc0008a070c1a3e820b3d2370582284c19a817300a100be26f802f049e06ca0a1c1d5052d0036848800c80a304540b2800d0012050c0b3821303be078c0fd86d71bc23e7c811912300a1077e0ef8213941202d450a41df83be07ce0228f250dae42cc7c08a8c83bf494c51f4167801200340b28115028601cc0b38a091426390450a416788b22124163814d107612b41804143822a059400680090286441c6d88a09066e364436b86d50d6e329c166800100c63d4c08f85988287003408a800902ca050c0b38db11412039c4cc82c3140d059e0f98a12828733d40228143147a284c5148167150d050e0228143075e129c0778d0b141104560b29111022a0594006800903be011489e834f00421b5c7928a0e83bf00845078fdd14dd04560b2911111a603a4004800d02ca077c6f581151b62240c1094115822a445c07b83370286086c36b86d50d6e3c9465382cd0452285210dcf81069a2a3421a8a9883bf05946f58165001a002410d81df056e36c40a18a1b235e286210dc165001a002407481b10436050c1608a8701e2137210dc903146643a20fdcde3097d07ce6f18a8483c7378c52141df94263f745424143940e28c402881428313286c00d8189150d05960b281df19b2) (ReplayFast.packedGroup 6 0x262401f405780122b6c024c0050012270c01f40418886045201bc1cb00e1009e1db8027069200dc013834900ae010400280490056053a024c0050042010427d40279b5a009c002802b068a1d1402b800900922b045718d91066e1b547f68ca700020bcc7a98aac809300bc02b805d0092035c558405d80ae00245598ac51b221b546538f19023e04843084027805e009a024cf810daa329c36b86b7066a3fb479e82c9000207041b38f53135e2a72013c009031e008456380d715ad00360cd80488013001401382f1001a00a401580090082017470d8ed9015208cc057405d868e159c24f802b05e2386c192902b043a05f414d821509ad009e002800d0052009c00480450042275c02080a2804f00140068029004e013c03b805d1cda08cc01582f10012386c0548041015f086403f405d81b611240138337001201740108005001a00a402080091356028a013c009004e001401582f10432386c0068029008202ba071c85501bf09c4413402781b60084002800d0052010400480df064a3c9c6d68689004d037e0108005001a00a402084fb001102be52b80ae81b7295c002800d0052021401582f10432002470d8041015f3b64054823300fd01c603882a9032e38c2043c121239100366f58009890600140178029010e00240578021001a02145f48c5f1b221b5c6f090f11f5a2d72057c087001236b4006818e810f00842418005001200bc0148041001a021c4eb85da810f00246d68009090a00bc006800500520104043837308e248040db811b05d2459c4a29169032a036a043c005005201044d585da801b001477d8009801a00240d48483001200340108c51005e2f8452b870315d100362418009001a015c042401d85520732006c02f001200840068be918be0cdc3948b5d1f56435c578400d804200bc2218009066a00345f38355012236dc36b86d518ae2d6c6f08ca71e3232dc08f80011eca3db4577400d805e0024006844320861b5c698832509a211f491984ef1e4e16fc2dd84d10886410c36a8171066a36dc36e870f239e329c010862312e62d642158b270a1a3c6424583ab024e1aa439990a6801b051c0178077066a0084004847d0a7a003486a81b711a60c62006c4430e9a46b41d583ad20860cd46db84d10dba1c3c8e786d5194e1b5c6988021158e25045508aed08563c64324848b024e151c12386a7047620a2004c48300ae0024017801d001a322c5fe8bb91902302c91d8ca7242600b200ec01d0906015c0178009001a00141788bc117122f2c0ed923b06aa021c00a401d803a001402b8303005e1a0403b401d8012015c0068177088600bc00282f1003a0d4403b86d7205648ec3728367005a455c302845b02620c5405780eb01c604f45c68894815f36e4442810716e5015e0028051833600a2006c009066e0034275802f05460d4436b86e51a62007403b923b005a01443028bff17f22e0c22d85e7025222542bb88f280a313ac91d802d000a0bc4815836700a22c84602401d803a0012028c4eb247648cc016402f83360012006c1d5001a002419b84eb247600b4302822308b60d4436b8d3123ee16e423e8190801b00240ea84eb000a003403b801d85260972006c009066e0754275800505e240ac1b3923b005a1814111845b001a320c5dd8129021100362de8f730dae354c37283dc801305ac00240078876112455c4005801a01440028123001a014400280af02ce00140068051005e002419b801d141a015c00380af036e111c53386b3023e0d3c38490ba815f015c002800d00a200bc0048337003a283402ec4e5036e43941a8401d801a01440028057000e0ca4057805d14be007421a835f14cd0076006800500a2017452f80af000e0ca419b800903aa015c1a383510daa13941af84c1194e442c53383a714463a44095801d1fa21a4c1bd81ed007502be006800903aa0b14003405d800e0ca45f58057801a00140288a65000e00bc00487031b5a2832003c00d00a2001452e843b000a00340288a5d066e0d4436a80af14ca015c52f8007141a48840448a22800f0034002805114be0cdc1a886d5015e299465386d70cde0ea4002800d00a216bc74884e90256001c0dc8d8480af0034002805114ba0024017833706a21b540578a650dae3784275805d141a0cb40db8057096a089a02ec005001a0144017833706a21b540578a65194e0174488891309d6362408882670372073c0e8805f1fea0c3c08f87010bba38740b0914504c102be19b800d00a2001401780090e062c9c50683af0b5d01760028051005e00340048a37066e1ca42d790d714190016002800d0012037c0178055836e0f5a002c337000a00840288055087603ea02ac0df00aa00340048703005d015602a800500a224b4495842f08762a340fe8a8680ab001421280af00ba0464075805482330edc1908cea80ab037c00680090bfe00ba002c00d0012037c01781b700a20d5436b86d51bc234c4653805500ae000408c8337005e00340048355036e1b5c6f08055000a101448e411981d60c1c1d384f3079e32dc0c08a8681f7355c53540df81be01440108a57141d037e06f8051026a284c07d88ff1206057a07dc0fb01be014450a800d00120cdc0178a1b1fe21b7436a870f023104d607d80df00a200bc0068009142a04d450d8d89011206e42748a068233)))) (q (q (q (ReplayFast.packedGroup 6 0x382139c017076e11443868e008137430404d426d83f63f740d3425f8032097a094c1290231097e09091f2834701c407089cb20e106660d181ce825b0edc6b88db50332064c64f8e33025a087a059c3bd0165068e002825f04da009c0d1821b003e393c33286511cf60d8c01741a38346097a136c00504be0d0c0cd821b003e09a41b18e210a3a00ba12fc3430a02008412f826d0336009c0e08cb9012218b40a380770a7a206c38e8081042a074c090880884db00bc10d8019017a3994134c11f0242421c10a425f8042051c280832104be01dc0138cb901220f2410d8e4f017a3e2a12fc25f1aae099611c8009038d097e0108efb0122123c83884b10d91001e6fd8f7920e10016002800704be04d488881db0052019c72786630d6e11f4663819084bf073c003c0071b5a0862003ce59000d0006000868a847b000411e425d800215b212bc0011fe509460008914849f000448b4249800231e2123c001123509160008978848300044f5423b8002276a11cc001128d08de0008afc8467000457d422d80022782114c00113b9088e00089ce843b00045d8421b8002284210cc001156d08560008aa28427000457f420b800227b2102c001131d07f60008c7483f7000453d41f9800231220f9c00118dd07c60008c7a83df00045d741ed80022fca0f1c00117a1077e0008bf483b700045f641d9800226b20e7c00115e907360008c66839700044ec41c3800231920dec00118d506d60008c62835f000457b41ab800231ca0d4c00114ed069e0008a5a832f00046104195800230420c8c0011835063e0008c1c83030004612417d8002307a0bbc001172105c600089be82df00044e0416b8002308a0b3c00118e105960008a7c82c30004634415780022fba0a7c001170105160008b64826b00045d4413180022d12093c00116cd048e0008b68823300045b1411580022d82084c00116d5041e0008a2681f700045a940e180022cd206dc00117e1035e0008a7881ab000463640d180022eb2063c00118ed02d600089e6815f000462540a98002311204fc00114d102460008ae6810b0004621407180022f7a037c00113a101a60008c4c80cf000453a405d800229fa02bc001147501260008a4a8083000448c402f80022b62013c001159100860008af8801300044a44007800a000408780091422007c4a3894900422bdc0ce8ac9196e070433286c506c61abc56c8ae701422a8c1d8800705ca2bfc2338afa804300040048a111b3e2b6400c819d1d722b22004c1a70051001e21880d0800b00040028af51752001c53a810b22222fb475c8d530032306a003c001000a2ea484b8af4800b00040028dad156d00160878e5700020014564802914223ae400c800715b100160008af9021e066c508800715b20c0400280f70d16335442084a311c100160008949021e39d457380a1000a2a8a003c001128e25246cf92471b7a2bdc551842508aa096c57f40058002007c15b8afb09a2331c35e86b50d6e1c1c89891f715ee16e41a280050afa350a002c3430cc61c2c0348dfd023e17946c6400180020114017862c800300146cb8000800b001c004802115c2009c0028041185607540148b9901e603543948077169a040c3f94041800e0024002802703aa00a45cc84491392038419b83510daa329c25780a31e3230f2013c007001200bc5ec4021800e0024002802703aa00a45cc8449066e0d440038009000a009c0ea8029173211240108c1701aa1b5465380410e522d340248c3d068e015c6188129075208e40b840578796002400280558786031c8904049800e0024013800503aa00a45cc8729169a024478c8dc91861010600380091b5a30aa013c009000e00145ec8027173201043948d77169901060038009000a2f641058efe804f0024003911117b1008e2e386e107d9001e000800700aa00040038005009e07540148077034614f418f40078002365c002802f0012269c0e580a3005e0004002802900122df419b8007009e01dc0d18bd7069e1b5465380230dba191c4d389a3134a14f45ed874d22aa1c7446981ab08c62cc4131885709660ecc1da81f0800f00040108009005e05ba000c0270002001419b834f0dae1adc16483670bf900060138007066e015c020800503aa00a47f6834f00021b54653804900560a2413b4049816a0212020c00503aa00a419b834f0dae1adc020804880af00140138007005e00a404f8acc809315a45804041866e2aec6c886d70daa3fb435b8ca700020b247a98367135e2a9a013c027008236b40ea8057015e012202bc1d500b901060048005004e07540148ab31b221b54653800715ba0ccc094809100de019a013c007001200140138dad005e00a41518b7d066e2f4c1a886d70daa19bc65387250289009e004800503362b12003c027005e015c0388041004e00bc02b8071000e02a4224835514821b540008ca707f20cdc79e876f00c606e46c481568153112419b8d9114821b540008ca700c63d4c08f8f6d166d001e02b8027005e01c4002802900120cb40038acb06aa035c19b86d5160e3fb465384b500023d4c5524071952601c4002802901ae3cf46e78bba80e300140148b8304ca045202bc027005e01c402b80a9015f3eac00280090e5225c401f40a980121ca44698a9e80e3001401480091566017600280290012) (ReplayFast.packedGroup 6 0x194c01a9147016e052a04dc053011e005c00f80e9028e013c0038025001600741a18e73031e05bc70b826b0cca04c436280810d5e49640ca408f828e014c0278007004a002c00e800d034e06a4123801b011e027c0748cf7039206b2029c053001600a414b8053005200940a3800701aa009a029c053003e0094005814706861aac003802f00c7391c92086b480a7002c02982c700c6003410d406383aa16ac0a240538016051c0298007005d014e0ea85ab015900960298025028e0014050809b03b6018c033409b801611dc0878147000a013c012805300ea002c050801b000e0d0c180809b02863c94700409b809e01d428080490382169440c4053828e001404d80250142006c005805300ce029467b40538016007467b807d03c2014a04dc01d0016051c002804f000e028401281b5029a043c23b80f70602014c04d81ab19ee162c0f38840804b051c002804f004902860288147000a013c0038191034e005c0508eb903c502860a3804f000e069c00e818f001639cc75586650d8a1abc0ca816f021e03dc0c0843104b6028409840fd802e3802005c14701fa013c002800b026605ec0ce81fb203207b20cec147009e001400e818b07520adc268820f0a5219ac35a8e470092070475b81939f56041a0c5c157203206a2005c14701fa013c002801d068604cc0bd818b031e065c0d381e30752134472786630d9a002c0888fab00be04c4188915d103d062e92580fc82f7444407e4133a12e03f60a3800701fa0754014813f02660354002413f832e1c0c01740fd803a03f415b813f02f6055c0f6804909a2007c79b817d91a603820bdc13f056e051c003801d02f636c40d7800504660ea472384d123fe1ad20bdc26d043504fe15b8147003a04fc0d7800504660ea426891ff03b904fe6d8802881fb03a40a38007003a063c0cb81e309a2066c0d38e33027e03f4098413f82de0ec409f81ad032905163558048803b051424d801c828b051c00e804f000a051415b8193068605ec0e0901903f613446748107075e3d040be86630d6a19d20bdc01d02f644440f6417b828e00740278005028a0d0c15b84d102f6391c35a869d075e33a4085906f01c105ee0c9817b009105160a281d5003a14040c5417ba22200720a2c01d2222492c0f140ad834e395402440638036347c727401d828e007400381930a02018c0ea80ad0c5a04ce00d81d51d7209ea056c1a71c9e005c33187031bc2065c88b8191130a33a40984063828e00740c9834300c602b40a2819d026601d402481db064e09741394145828e0074031801b01d2001c0c9814506d238a435f8d9302f6261413b417b828e001c0c98063003a03a40a283691c521ad43608ca7015a0d0c0a69071036233dc0dc8e17048e06b404f40ad80c6051c00e819302f602b40cec4ad029a346c0788276815b36c403a80ad009105ee0a3801d00c603a40038193028a12b40a6828503b205ea031c0e9028e0074003819300c606740f14193828e425c012403fa1c600fa09fc2b9034102ae02280aa81ff0d0407f409b999a026a00ac1d5002904be15b813e81f303e4097417d86862c9a0a2c06300360d0c0a2804903b601d4228825d1c0205ce35b8cc6828b0d0c6d88cf70372051470b861d0cc602dc35b8588828b445c033406380c6069c6748131025b03c4775406383c6069c0c88063025a441c0cb412d8a02069c031834508a205141a2812d062219ea0a2c4eb021e11441db816f060220fc157853b056648a42fa81930a2e4462031c01702fa39bc0ca401d800e066400e806301ab00bc80c821a80c70754014401d800e00940138199043600bc72386b5194e1af4383801f068600747518232803b0adc1a184d10d3a47dc1d785b9003a0852012c00d000f05cc003802900ea120c0148063004a11f4056c017068602b40e08e4f0e3e198c0db8de1130a034e4698126815b140429e802901d2076441f82ff021a1fcc078925b01c1018e031848300520d8c142406380c6120c1a185010a7a0a146cf8373005a181466a8859108e162c1d080db03821872031c029004b120c13d40078906001c0748173033600940748063003e005c8a385b9195a47da031c247038e027a012c1f90482071a003c47d0906009416a81730686066c17f800703fa035c26880171bea070c0a281e901a9001e16a82ff01d20d0c83886c70d961bcc33580d3000e018c0fd81f31d560dfc5a083a9084e14142034063804a0d0c26881e90389001e16a82ff000e37d40e64007a0e21b2c33586c90e1e123c012834309a21bc42848007036a100c0314007891e0b5417f8501090a0c8423884a9000e237c2c380ad0a75034e16a82ff07f2034c0e281fb002e05140ffcce9024d071683886c90e1e123c16a81d506861404268833b0de2071428483ad055212a446088df0a7618142f6872f03fd034e83886cb0cd6123c16a80250686355c67481cd00ce045437886c301a6018a0b9c47d0a020994014802700ea0704241853d02e509960cc829b090606bc1d4802104661bc4132429b89060a6c132c26501210a6e010823303321bc41d78ce904290a4e2de828d90b233fc42d428b844e1fb2142c1db0e06073213dc0490e0607ea0a2c2b906860ebc07889850d861954653869d0a06385a06ac14519d2035213cc34305723ca4838427799d2)) (q (ReplayFast.packedGroup 6 0x10cc0d78119015206dc076807a802300444cb40a5800e075403b83cb00560a2404bc0150866021e04b81f2802b04f40188007000a201c22e8605010e005204bc1af0c8a063a043c605006204f440386330c5e18dc312880b101a1ffc4078563051e1712042c39120a9020e219843f0369009e0ea803b0002216200ec1b70871001e00e8dad000d0076041801d004d020e0038dad0105002e0028236800f002c0ed801d000e002c01380e7012d002e003819b001501b62de858b0519002e0058deb000a0582005c00502a6002a003c00703c6007452b8026800f01b404180051e02001a041c01d000a37ac11b40739dba3caa036c01d1bd600140b58165046e058421f80bd000a3c7c0ac8122809f03b405e80171a0a021a00ec8d3003a36c42e080e0804b070c0d28084803b0074002802501d2013c002819b03be01dc0ec806d01c201cc0ed84851df601c4790829902ad01ce21f822500aa01c405b8e6c80db076407480810e3a01c4790806d02ad0156090823f0cfe021a012c16b1bd6078a00ec0e9000a00740ef804903b2078c4dd81db02be355a00ec005001600140038005003a355c4dd8deb02c100760028deb0416071a005cdeb02c9001e6f5816a800b001c0058205000a015c01f801d0a0218b4003800b004a07bc3818218804b002c00e8007029d002e04180a51b5a002c0e680a50016015401282c7087e0da403980ad0272049a056c00b000a07ea052c02500aa02941e58199024a002c06940a5801600941198dd30399002e0058dad00160094163801d000e20442fe8553007d002e02a800b07961c0c0cc400b803a002c1428198801700942688055068610fc1b4800b11a61c0c10a4055803a07b40528dad014a02b401284d1003a0b1c00283430092076c21f83690016015407040ad9b5a0094268801d0686055c0ed843306d2002c04b40a5803a009c00e80251ba6076c26e80ed2246038204bcfab01c100960128083803a197a03ec2670406082408984711c7610847218083012d01ce09091571e123c62012c02500e605bc002803f034d01ce52b8025804a04fc00e800700ee0704280847d0a7a206c46981d310120484093831f0429018e07780f30429010e22c813d100e00c60908128804b00c4012801d03c6010c00e8dad03b5010e00e81ed09a20c940028049068610fc23e80db1e3e068c07090b506ce002a012c0250063007424181e2804b00740028007004a140402481e303b601dc77d8dc70a7a08f42548856804b0074013801d03da134471a817c800b010c0318025000e0d0c0e0901900620012031c007008600740a74043804a007c73d81730c9d00960128033003a001c03c80430432334c0bb4043806600740038079004a010c870802e808702f4019801d000e01e46698343033225fc4698214804b005c00e8007004a3ae40a74025804a005c00e8343017a187473281c1023e048484380e0804b00740038343004a053c0e0803180861c7a012c01d068602f44dd861d0382076a00ec01d00c6066c01881a7016a36c42568007009e01cc0568025014a441c03e81a90866037205ac063033600c40d3814d003902b600e8025033600c403181a71ba6019a031c0ad0063009405e801d002e0d0c018861d1cca06e40908cf71b6203ac098403180c600c406a8025017a007400b8343016a3b1430e8d551cca19340dc81210d8241ac07582450232067c07d40b5868602d430e81b9237e0eea031c025003a0d0c03180eb8686007401280bd23f6187206ac01d095a053423e8017003e00941a180d51da204c206ac01d01aa009405e80ea81ab007423e80d5004903ae00b83431eed035605e8017003e12b40a681910cae3d9a031c0bd002e26ec0318e6481a3112c21f81bc815b00740cd804f000e01cc23e80a5048e081a052c0d70a020b6c04f408f83f23b4c093406382420452029c2ff0fc1009600e808f004a001c1a181771b6233dc0dc8e171e4a198a012c007004a120c0f74025800e081404780e908fa03440298135004a071c0ae40538066071c6ab402589a2001c19d827903720ebc8a980f4803b0d0c00e80ad00c602f405280531b5a259406a843f02a6009409840d5817a064412f811480c702b40528005003a007c003834300c605da056c0a500a6007400380ad03de065c0a98dad039902b60528053003a0d0c05680bd01aa10fc0a980251f5604c206ac01d015a02f405280531b5a064400c814923e606d408f81211eda0452056c4d1014a014c00e8007068600140bb82b71c8e1ad4653869d074e0ebc07a8f111ed5029652b8053800e00740cc8053013700bc0a9821880a700740cc8053068602f421f8025042a002414a4053800e0862012c0ef0499007600e802500a6023c871809b12ca039c083409b811e438c21f8369068607ec268800b0325023e003819b00ad014e012819b1b5a019a012c19b0435007600e819b034d00760cd8a570435002e0778121245e455a003c025000e0da400580530036023c02783cb003a0d0c01480750316026c07580a51c8e1adc262845701f902964698226800f051c029804f000e009400583431ce6029400b8e170cc637844c288d3026102960a38053009e001c04780a18052069a04dce791cb9023e029808f002e007c0a3804f000e00941e5800b0136391c68d86bf01d6) (ReplayFast.packedGroup 6 0x58200ec011000e00140828723077a3b2c78780810416144c1258fb106da37fc6b24011808a001e0038dad0039001e002801102c2008c091800714ae004400281610046048c073816a800f00140088249087e001c0ea823700ee06dc0bc80551b02013c05780b702d639b40b24023800a00440b08fab000a00441248007046e06dc0428cf502cd007600880052246048c124800703aa08dc03b81b701da046c3f6401589ca06cc0fb80a28023001c00a801103aa11f403e4011802a295c46980150022001c0ea8077003a10fc0118233024e015411280b71cda07e2011c00711a6004400a801d03aa01dc21f804300c6001401186730146002412280a500dd008e1a48567005639b4178817f0b06127c67882e701160fe43f787f10fea14b422f840f0aca18146b487f90d1e1fdc39685e8803b072c11d80a2802b004400a8025003a001c0ea8810803b001c00e843f004600c41b48e6902a6041a018c1a7009e04c2012c00703aa005403c810300b2040c00381d5002a01e4008832d003a10fc01180f3004a1fc200ec1cf039a00740334025896a1162011c09b0435005601180310692005400381d500ee045c02f830f042e00fa011c05b022e00540088007007a008c25681a5004a10fc0258121100e117c02680468097012c10a4047806200f4011853322be00440d28047065a0d2403d4025839e07340db8024808f011c0e5404b81f63bcc098404782e2088c7798238804b073c01281790229008e01e80150022001c011843f008e0484403867108be012c026c121100e18dc404404b807a001c00a804702420044011843f100e1ffc02587fb03ae20243fe862f05020962025c031007a07ac008805b0096490c1a4802b02a9012e1a4802b0e8a17cc296804b043e12840c68522809708d418482531ba100f600a805b00220cb4018800703aa34a402581a5007a01cc1a485f30a6601a413e8255027618e402684c109763f52034c5330aba17cc3208083050e01a2041c3490276084403dc0830981012e00a8d2900620044003800500f618142f9804b05ee013409d8283015901ee011843f03aa117c683882d00f60a440f8404b80620d2401580070022008c21f832d000a18142f980870506038c208840d1c360bb4025851105e9012e208804b02e9021e00a91cb0275020e299831d077e062424b822b1ad21644184407381a203146838dde80d312e4291405b80620054008800700b20cb4011843f00c61fc401e87eb0242011e09382150c8a04c201ec349081a1302018c0150022001c0ea8031027a1164041880700ee045c00381d50022020c00a803108b204f44038077007a011c055806905222234691838d1126017c185831100b6464c15a827f113e12dc295405b819608c4434839b112d011e17b8890807b020c023803d1129011e6a790f507120d6404a8047112100f60158e1b1126011c434808f0736167444b40159f560054008809c8047073c0c886450399005600a805b02020204049803d0511005600884590102001c0ea8077002a034401181a500d20a444168d2302063ec454d82430569008e0ea80d8802b004400381d500ee116405580870866345417b883a8023001c0ea83cb002201e466c8023064243c42558014804f075401d802710b2211c0db858b0742029c06b4015800e075403c8015086606a40f9801d035d008e00381d5002201e466c80972246008c17c80b101660a44225882b1a4602f417c81d500f2336403980b91001008e8918097000e0754008807919b2008c059844b016a02f61198127009e07ea05ac0070022075403c8cd9012e448c01180b308960a441db8349016a02e440387ff101213041f28d230076200c40084c7019a1a0c40540b9824209a400e8106816b001c00881d500f2336404b9123004602cc2258291076e0d2469484c11a0e20b403d882f07d61044209822f098e3982011c3b70692085c0ea8079000a1814227830d0d6617cc1c28383027608341438283004602d429540b383e2017400e8212812f001c0ea801100f233641e59123012d0046008832109563bec1b983cb016636b400381d500ee005421981af03e6046405480a5836e05e2034c1ab1e4201a2008cdad0021023e434888d02a221e2008c0a52246004411981970036023a008c0070022029489180b1076e0d2410b80c5017208e405140b9852206dc05c83ef0d0e197205cc13102f20652039c0c505220fe40ea8077000a047c09d807304c60a1c13e82830bf202e405f8817104620d40dd81f50b4615e434d85ee81630c3435980b101790316084806903024914109407380e60a440ad867f0cfa37846538f2b032a0fbc0484073821201a410980ed00e502f6359886f027501ee0ea803b00f60a4441740a58022001c68a80a5024e08cc2e08196814b075403b8d15069200ac3a281a5014a112c03d830d070a02f203dc07b042502f6225842503aa001418686b30be60e0c09d820d050e0a0c0118013016b0b7c056c82504e22112011c3b706920c442718022814b06940ea8077000a02d405e80a50076335405640a5861a0e1405240bd820a41b205ac1a503aa01dc00280c51a2a029401d8ccd015b0c7c01340a58c0a113c35985f30276215414180de80f719140c04011814a00440f98f2103f1004600381d500ee0f2c0088031002a))) (q (q (ReplayFast.packedGroup 5 0x60c05b80c9023e00e428b864d0942329c03081b909ca004a010c00d023a000a00ec003001a001c00e8deb005201d408e80670052008c012401d80a2086a001c01d000608cc00b81f30682198480381b9025641e4093401d800607ec008c011000d000e6f58003003a0084256802b004e00140548157045a08a419e81b71c3e029c38f865d0caa030405d81bf03761c1c36082011f821bf424a402b8056000c6f5801d005a387c32a8ca70d821abc8088341036e1c7c0dc907901f500b62d880708057000c6f5802b036e0074003802900ea027c1bf831b102500ae003802580520122010c0031bd600940ab802b00660082015cdeb004a009e00380290351009600e80031bd60094003802900ea0bfc191848d013d009600e8deb000e00a4038807505fe0dfc16b883901c2163c9168e3c803b003423e80071bd600a4001801d02ae008619181a8803b00740038deb005201d401d802d004237ac00e803b005a10c4003800d005201d41a08347000606dc0b4884f004a1c7c0dc893919aa0afc6d78026804b09bc06b4021807609bc06d401d8c0a0d04003800d1bd600a4001802d00ea490c00e8021036e008c6e7871e804706dc086808905150086003802903b2012400f8017004609ac070401d800e00a41a3801d06460234033401d8c0a00b4921800703b218d40ed40038006005623e800c800706bc6f580070052086c00e81cf084e01d4006800502d200ec3028003042a008417f801480070ea41a090110256199c80386f30006102c138881e804308e40048023000d00760038239035e003400e814101220b5c010401d801a37ac0038239001218d411c8007005200ec00e402381ca0f1407c4021a48e085200ec213000206bc21880070042007466a88ee8043000405b8373021e33544738095072a353c476401d8042084c00083210012001c66a850b10ee0bfc0b68163068e22646d7812b053a085471d8df106c20c4a00dc5bd1b510036006801b003a37ac0f18323032d007600691e300370034802802e802b024424681ae801b001c0068deb005202840fd86450091003610d800d000d00466f58028800f0014003821d003637ac0088015055500460038177200a004402b401b800e005402b801f043201140f78deb029e3a5c70f4015800e00461028014800f004424180068023004400e801b1b5a0014091816b01ce058200dc011000e00740118005024605ac11b80ed00363e7c769865b015e330c77e910702c1008e008801d000e00143408237024605ac7638166803b001c4b280070906004400e8005046e05ac0b290291e4a193a00ec01d0022001411b816b1ba6) (ReplayFast.packedGroup 4 0xa9406482610ae22b52001c00114ae001c00481d500520004001824f1b5a019c6748107075e030c08880a106d2091c2b486bb0bd6400c66182a50192006c1308ad50ba60172004c0071bd60092001c0070006492c0004003801a00cc0008007002237ac05580090006356c009818f0262095c0c881810762404416c8663032a1b940078b2106ce0262009d0050019004600680331bd6080c00883410066007c0038d890372074403286630cca1adc3628cc70d5e05bc0ca800f21d10046802818e801b003452b8000801b002400180050022069c0d4804104a2019c083836906820ea4213812b0ad204bc35a86bb09a613546538ca50da2330c204840b0a9e2c841be82710b7e09d407f40099f560002001cdad000300041198003000e002401481fb003e005c6b7864f1bc200840e6898503fd002600082410466000c0038021039a002401b81fa8013001c674812d024d000600a8003001a00740198deb00ea000401080090076004c0e180c70b7a04da009c03b0646076c03680ce8013001c2298e39002e007c003832303b603844c286590ca200d405b9052800300cc03a811d039e0024109800100760a4a004c03300ea001c229800905fe20ec6788841072e0e8c1ce883900a6346441b4009800e114c11c8009006601d4156810d030e)) (q (ReplayFast.packedGroup 3 0x2c1058007098a47340f2400b800a0004004816502d6006400180070d5608dc11081611c8e346c35f80f10ca6048c9028e188007000c52b8005000208dc00481650006002c0b08007000a000411b800f02ce33a40968122801f00140008237002e007c135800d91a6048a005c0050002059400b800721e2367c091816702560d04803400980a2001a001c001000a05ac0018009000200148028164801300a40034003800e44440018001000e0014124816b1fba19140ef400380160006022800114ae000c0008007032e0024035900503f5002687080008007000452b8001000e042c0018dad01860614802816f00fe) (ReplayFast.packedGroup 1 0x18483000a0004004800b02d6000c14b8237000e058468d80f10019001e00280010006))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok27615 : (runProg 6 (evenMask 217) (s27615,get4 s27615 0) p27615).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012556.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1.H3 := by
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
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z324 := (m.lowC 6 0 [7, 4, 14, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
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
  have Z572 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z583 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z584 := (m.upC 11 0 [15, 27, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z673 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z675 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z686 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z699 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z726 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z728 := (m.upC 14 0 [15, 12, 46] (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z732 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z733 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z754 := (m.upC 14 1 [15, 12, 46] (by decide))
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z760 := (m.upC 14 1 [15, 30, 46] (by decide))
  have Z766 := (m.upC 14 1 [12, 30, 46] (by decide))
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
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z799 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z802 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z862 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1032 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1089 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1092 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1126 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1156 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1168 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1176 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1178 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1183 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1189 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1233 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1234 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1235 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1237 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1244 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1245 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1246 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1247 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1258 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1296 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1360 := (m.pinC 26 0 (by decide))
  have Z1361 := (m.pinC 26 1 (by decide))
  have Z1363 := (m.upC 26 0 [27, 30] (by decide))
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
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1477 := (m.upC 28 1 [29, 30, 60] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1483 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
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
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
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
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1957 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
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
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z2032 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2036 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2037 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2162 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2171 := (m.upC 42 0 [43, 40, 46] (by decide))
  have Z2175 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2177 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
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
  have Z2249 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2296 := (m.upC 44 0 [36, 60, 12] (by decide))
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
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2350 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2355 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2403 := (m.lowC 46 0 [47, 44, 42, 38, 62] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2431 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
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
  have Z2451 := (m.upC 47 0 [45, 63, 15] (by decide))
  have Z2452 := (m.upC 47 0 [43, 39, 63] (by decide))
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2454 := (m.upC 47 0 [43, 63, 15] (by decide))
  have Z2455 := (m.upC 47 0 [39, 63, 15] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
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
  have Z2594 := (m.sepC 50 (by decide))
  have Z2595 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2601 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2708 := (m.upC 52 0 [53, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2734 := (m.upC 52 1 [53, 60, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2740 := (m.upC 52 1 [54, 60, 36] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2746 := (m.upC 52 1 [60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2827 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2831 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2842 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2854 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2915 := (m.upC 56 0 [57, 60] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2974 := (m.upC 57 1 [56, 59, 49] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2980 := (m.upC 57 1 [56, 49, 41] (by decide))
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
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3142 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3175 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3187 := (m.upC 61 1 [60, 63, 45] (by decide))
  have Z3188 := (m.upC 61 1 [60, 63, 29] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3194 := (m.upC 61 1 [60, 45, 29] (by decide))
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
  have Z3211 := (m.sepC 62 (by decide))
  have Z3219 := (m.upC 62 0 [63, 54, 46] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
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
  have Z3285 := (m.lowC 63 0 [62, 61, 59, 55, 47] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3326 := (m.conC 4 (by decide))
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
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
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
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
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
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3891 := (m.bitC 63 4 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3992 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3996 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z4004 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4024 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 50] [32] 0 1 (by decide))
  have Z4035 := (m.poolC true [7, 55] [32] 0 0 (by decide))
  have Z4036 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4040 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4088 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4096 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4112 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4164 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4175 := (m.poolC true [13, 55] [32] 0 0 (by decide))
  have Z4180 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [14, 42] [32] 0 1 (by decide))
  have Z4228 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4239 := (m.poolC true [14, 55] [32] 0 0 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4355 := (m.poolC true [21, 55] [32] 0 0 (by decide))
  have Z4360 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4380 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4396 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4407 := (m.poolC true [22, 55] [32] 0 0 (by decide))
  have Z4412 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4428 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4460 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4472 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4488 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4504 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4520 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4524 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4528 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4536 := (m.poolC true [31, 50] [32] 0 1 (by decide))
  have Z4539 := (m.poolC true [31, 55] [32] 0 0 (by decide))
  have Z4540 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4544 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4548 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4552 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4556 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4560 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4564 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [35, 50] [32] 0 1 (by decide))
  have Z4576 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4580 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4612 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [47, 50] [32] 0 1 (by decide))
  have Z4659 := (m.poolC true [47, 55] [32] 0 0 (by decide))
  have Z4660 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4664 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4700 := (m.poolC true [50, 59] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [50, 61] [32] 0 1 (by decide))
  have Z4712 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 28, 35] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 28, 55] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 42, 62] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 50, 55] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 35, 42] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5953 := (m.poolC false [3, 5] [24] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [24] 1 0 (by decide))
  have Z5955 := (m.poolC false [3, 5] [58] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [58] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 12] [24] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 12] [58] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 15] [24] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 15] [58] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 23] [24] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 23] [58] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [24] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [58] 0 1 (by decide))
  have Z5997 := (m.poolC false [3, 39] [24] 0 0 (by decide))
  have Z5998 := (m.poolC false [3, 39] [24] 1 0 (by decide))
  have Z5999 := (m.poolC false [3, 39] [58] 0 0 (by decide))
  have Z6000 := (m.poolC false [3, 39] [58] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 45] [24] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 45] [58] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 46] [58] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 51] [58] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 53] [24] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 53] [58] 0 1 (by decide))
  have Z6021 := (m.poolC false [3, 54] [24] 0 0 (by decide))
  have Z6022 := (m.poolC false [3, 54] [24] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 54] [58] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 63] [24] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 63] [58] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 12] [24] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 15] [24] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 15] [58] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 23] [24] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 23] [58] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [24] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [58] 0 1 (by decide))
  have Z6065 := (m.poolC false [5, 34] [24] 0 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [24] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [58] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 39] [24] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 39] [58] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 45] [24] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 45] [58] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 46] [24] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 46] [58] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 51] [24] 1 0 (by decide))
  have Z6088 := (m.poolC false [5, 51] [58] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 53] [24] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 53] [58] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 54] [24] 1 0 (by decide))
  have Z6096 := (m.poolC false [5, 54] [58] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 63] [24] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 63] [58] 0 1 (by decide))
  have Z6233 := (m.poolC false [12, 15] [24] 0 0 (by decide))
  have Z6234 := (m.poolC false [12, 15] [24] 1 0 (by decide))
  have Z6235 := (m.poolC false [12, 15] [58] 0 0 (by decide))
  have Z6236 := (m.poolC false [12, 15] [58] 0 1 (by decide))
  have Z6246 := (m.poolC false [12, 23] [24] 1 0 (by decide))
  have Z6248 := (m.poolC false [12, 23] [58] 0 1 (by decide))
  have Z6254 := (m.poolC false [12, 33] [24] 1 0 (by decide))
  have Z6256 := (m.poolC false [12, 33] [58] 0 1 (by decide))
  have Z6257 := (m.poolC false [12, 34] [24] 0 0 (by decide))
  have Z6260 := (m.poolC false [12, 34] [58] 0 1 (by decide))
  have Z6262 := (m.poolC false [12, 39] [24] 1 0 (by decide))
  have Z6264 := (m.poolC false [12, 39] [58] 0 1 (by decide))
  have Z6270 := (m.poolC false [12, 45] [24] 1 0 (by decide))
  have Z6272 := (m.poolC false [12, 45] [58] 0 1 (by decide))
  have Z6282 := (m.poolC false [12, 53] [24] 1 0 (by decide))
  have Z6284 := (m.poolC false [12, 53] [58] 0 1 (by decide))
  have Z6288 := (m.poolC false [12, 54] [58] 0 1 (by decide))
  have Z6302 := (m.poolC false [15, 23] [24] 1 0 (by decide))
  have Z6310 := (m.poolC false [15, 33] [24] 1 0 (by decide))
  have Z6312 := (m.poolC false [15, 33] [58] 0 1 (by decide))
  have Z6316 := (m.poolC false [15, 34] [58] 0 1 (by decide))
  have Z6318 := (m.poolC false [15, 39] [24] 1 0 (by decide))
  have Z6320 := (m.poolC false [15, 39] [58] 0 1 (by decide))
  have Z6326 := (m.poolC false [15, 45] [24] 1 0 (by decide))
  have Z6328 := (m.poolC false [15, 45] [58] 0 1 (by decide))
  have Z6336 := (m.poolC false [15, 51] [58] 0 1 (by decide))
  have Z6338 := (m.poolC false [15, 53] [24] 1 0 (by decide))
  have Z6340 := (m.poolC false [15, 53] [58] 0 1 (by decide))
  have Z6341 := (m.poolC false [15, 54] [24] 0 0 (by decide))
  have Z6344 := (m.poolC false [15, 54] [58] 0 1 (by decide))
  have Z6346 := (m.poolC false [15, 63] [24] 1 0 (by decide))
  have Z6348 := (m.poolC false [15, 63] [58] 0 1 (by decide))
  have Z6453 := (m.poolC false [23, 33] [24] 0 0 (by decide))
  have Z6455 := (m.poolC false [23, 33] [58] 0 0 (by decide))
  have Z6456 := (m.poolC false [23, 33] [58] 0 1 (by decide))
  have Z6458 := (m.poolC false [23, 34] [24] 1 0 (by decide))
  have Z6460 := (m.poolC false [23, 34] [58] 0 1 (by decide))
  have Z6464 := (m.poolC false [23, 39] [58] 0 1 (by decide))
  have Z6470 := (m.poolC false [23, 45] [24] 1 0 (by decide))
  have Z6474 := (m.poolC false [23, 46] [24] 1 0 (by decide))
  have Z6476 := (m.poolC false [23, 46] [58] 0 1 (by decide))
  have Z6482 := (m.poolC false [23, 53] [24] 1 0 (by decide))
  have Z6484 := (m.poolC false [23, 53] [58] 0 1 (by decide))
  have Z6490 := (m.poolC false [23, 63] [24] 1 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [58] 0 1 (by decide))
  have Z6536 := (m.poolC false [33, 34] [58] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 39] [24] 1 0 (by decide))
  have Z6540 := (m.poolC false [33, 39] [58] 0 1 (by decide))
  have Z6548 := (m.poolC false [33, 45] [58] 0 1 (by decide))
  have Z6552 := (m.poolC false [33, 46] [58] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 53] [24] 1 0 (by decide))
  have Z6560 := (m.poolC false [33, 53] [58] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 63] [24] 1 0 (by decide))
  have Z6568 := (m.poolC false [33, 63] [58] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 39] [24] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 39] [58] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 45] [58] 0 1 (by decide))
  have Z6584 := (m.poolC false [34, 46] [58] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 53] [58] 0 1 (by decide))
  have Z6606 := (m.poolC false [39, 45] [24] 1 0 (by decide))
  have Z6608 := (m.poolC false [39, 45] [58] 0 1 (by decide))
  have Z6609 := (m.poolC false [39, 46] [24] 0 0 (by decide))
  have Z6610 := (m.poolC false [39, 46] [24] 1 0 (by decide))
  have Z6611 := (m.poolC false [39, 46] [58] 0 0 (by decide))
  have Z6612 := (m.poolC false [39, 46] [58] 0 1 (by decide))
  have Z6614 := (m.poolC false [39, 51] [24] 1 0 (by decide))
  have Z6616 := (m.poolC false [39, 51] [58] 0 1 (by decide))
  have Z6618 := (m.poolC false [39, 53] [24] 1 0 (by decide))
  have Z6620 := (m.poolC false [39, 53] [58] 0 1 (by decide))
  have Z6624 := (m.poolC false [39, 54] [58] 0 1 (by decide))
  have Z6626 := (m.poolC false [39, 63] [24] 1 0 (by decide))
  have Z6628 := (m.poolC false [39, 63] [58] 0 1 (by decide))
  have Z6662 := (m.poolC false [45, 53] [24] 1 0 (by decide))
  have Z6664 := (m.poolC false [45, 53] [58] 0 1 (by decide))
  have Z6668 := (m.poolC false [45, 54] [58] 0 1 (by decide))
  have Z6672 := (m.poolC false [45, 63] [58] 0 1 (by decide))
  have Z6678 := (m.poolC false [46, 53] [24] 1 0 (by decide))
  have Z6688 := (m.poolC false [46, 63] [58] 0 1 (by decide))
  have Z6692 := (m.poolC false [51, 53] [58] 0 1 (by decide))
  have Z6702 := (m.poolC false [53, 54] [24] 1 0 (by decide))
  have Z6704 := (m.poolC false [53, 54] [58] 0 1 (by decide))
  have Z6706 := (m.poolC false [53, 63] [24] 1 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 46] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 23] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 45] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 46] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 12, 53] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 54] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 12, 63] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 45] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 45] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 46] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 45] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 45] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 45, 46] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 45, 53] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 45, 54] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 46, 53] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 46, 54] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 12, 53] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 63] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 46] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 54] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 45] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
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
  have Z7295 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 53] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 54] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 23, 33] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 23, 34] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 23, 45] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 23, 46] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 23, 51] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 23, 53] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [12, 23, 54] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 23, 63] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 33, 39] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 33, 45] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 33, 46] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 33, 53] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 33, 54] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 33, 63] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 34, 45] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [12, 34, 46] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 34, 53] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [12, 34, 54] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [12, 34, 63] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [12, 39, 45] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [12, 39, 53] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 39, 54] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [12, 39, 63] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 45, 46] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 45, 53] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [12, 45, 54] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [12, 46, 53] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 51, 53] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 51, 54] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [12, 53, 54] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [12, 53, 63] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 33, 45] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 33, 54] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 34, 45] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 34, 53] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 34, 54] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 45, 51] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 45, 53] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 45, 54] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 45, 63] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 46, 53] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 46, 54] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 46, 63] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 53, 54] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 53, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 33, 46] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 33, 54] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 45] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 45, 46] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 45, 51] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 45, 53] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 45, 54] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 45, 63] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 46, 51] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 46, 54] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 46, 63] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 45, 46] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 45, 54] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 45, 63] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 46, 53] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 46, 54] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 46, 63] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 53, 54] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 54, 63] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 45, 46] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 45, 53] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 45, 54] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 45, 63] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 46, 53] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 46, 63] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 53, 54] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 53, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 45, 46] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [39, 45, 51] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [39, 45, 53] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [39, 45, 54] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 45, 63] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [39, 46, 53] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 46, 54] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 46, 63] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [45, 46, 51] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [45, 46, 53] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [45, 46, 54] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [45, 46, 63] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [45, 51, 53] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [45, 51, 54] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [45, 53, 54] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [45, 53, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [45, 54, 63] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [46, 51, 53] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [46, 51, 54] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [46, 53, 54] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [46, 53, 63] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  intro h7 h8 h36 h38 h44 h56 h71 h74 h82 h85 h94 h104 h108
  have u7 := posOk (f:=f) (i:=7) ((cell (p:=z) (x:=6) (s:=0) (by decide) (by decide)).mpr h7)
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := negOk (f:=f) (i:=36) (fun eq => h36 ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u71 := negOk (f:=f) (i:=71) (fun eq => h71 ((cell (p:=z) (x:=6) (s:=1) (by decide) (by decide)).mp eq))
  have u74 := posOk (f:=f) (i:=74) ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mpr h74)
  have u82 := posOk (f:=f) (i:=82) ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mpr h82)
  have u85 := posOk (f:=f) (i:=85) ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mpr h85)
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u66 := (R u82 (R u74 (R u65 Z69 65) 74) 82)
  have u10 := (R u74 Z459 74)
  have u81 := (R u85 (R u82 (R u65 Z862 65) 82) 85)
  have u18 := (R u82 Z883 82)
  have u21 := (R u85 Z1042 85)
  have u86 := (R u94 (R u85 (R u82 Z1126 82) 85) 94)
  have u90 := (R u94 (R u82 (R u74 Z1350 74) 82) 94)
  have u27 := Z1360
  have u91 := Z1361
  have u30 := (R u94 Z1500 94)
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have u5 := (R u37 (R u7 (R u1 Z207 1) 7) 37)
  have u69 := (R u101 (R u85 (R u65 Z239 65) 85) 101)
  have u84 := (R (R (R u82 (R (R Z930 u66 66) u81 81) 82) u86 86) u90 90)
  have u114 := (R (R (R u82 (R (R Z934 u66 66) u81 81) 82) u86 86) u90 90)
  have u20 := (R u84 Z989 84)
  have u50 := (R u114 Z2541 114)
  have good : Claims4 f s27615 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R (R Z4774 u8 8) u36 36),(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R u27 Z1377 27),Z6702,(R u27 Z1377 27),(R u27 Z1377 27)⟩,⟨Z2395,Z7677,Z2395,Z2395⟩,Z3262⟩,⟨⟨(R u74 (R u65 Z437 65) 74),(R Z5161 u56 56),(R u74 (R u65 Z437 65) 74),(R u74 (R u65 Z437 65) 74)⟩,⟨(R u91 Z1590 91),Z6869,(R u91 Z1590 91),(R u91 Z1590 91)⟩,⟨(R u114 (R u82 Z2585 82) 114),Z7834,(R u114 (R u82 Z2585 82) 114),(R u114 (R u82 Z2585 82) 114)⟩,Z3471⟩,⟨⟨(R u74 Z702 74),Z5955,(R u74 Z702 74),(R u74 Z702 74)⟩,⟨(R (R Z1870 u104 104) u108 108),Z7022,(R (R Z1870 u104 104) u108 108),(R (R Z1870 u104 104) u108 108)⟩,Z2806,Z3809⟩,⟨⟨Z826,Z6284,Z826,Z826⟩,⟨(R u44 Z2177 44),(R Z7426 u104 104),(R u44 Z2177 44),(R u44 Z2177 44)⟩,(R u121 (R u91 Z3038 91) 121),Z4396⟩⟩,⟨⟨⟨(R u1 Z92 1),(R (R (R Z4834 u8 8) u56 56) u90 90),(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R u27 Z1395 27),Z6767,(R u27 Z1395 27),(R u27 Z1395 27)⟩,⟨Z2433,(R Z7745 u104 104),Z2433,Z2433⟩,Z3295⟩,⟨⟨(R u27 Z531 27),(R Z5462 u86 86),(R u27 Z531 27),(R u27 Z531 27)⟩,⟨Z1642,Z6923,Z1642,Z1642⟩,Z2639,Z3591⟩,⟨⟨(R u7 Z726 7),Z6012,(R u7 Z726 7),(R u7 Z726 7)⟩,⟨(R u101 Z1936 101),Z7297,(R u101 Z1936 101),(R u101 Z1936 101)⟩,Z2853,Z3868⟩,⟨⟨(R u84 (R u82 Z1030 82) 84),Z6348,(R u84 (R u82 Z1030 82) 84),(R u84 (R u82 Z1030 82) 84)⟩,⟨(R u44 Z2239 44),Z7455,(R u44 Z2239 44),(R u44 Z2239 44)⟩,(R u57 Z3112 57),Z4544⟩⟩,⟨⟨⟨Z174,(R (R Z4865 u8 8) u36 36),Z174,Z174⟩,⟨(R u94 (R u85 Z1475 85) 94),Z6789,(R u94 (R u85 Z1475 85) 94),(R u94 (R u85 Z1475 85) 94)⟩,⟨Z2449,Z7768,Z2449,Z2449⟩,Z3315⟩,⟨⟨(R u44 Z585 44),(R Z5712 u36 36),(R u44 Z585 44),(R u44 Z585 44)⟩,⟨(R u101 (R u65 Z1698 65) 101),Z6944,(R u101 (R u65 Z1698 65) 101),(R u101 (R u65 Z1698 65) 101)⟩,(R u114 (R u84 Z2686 84) 114),Z3642⟩,⟨⟨(R Z774 u71 71),Z6065,(R Z774 u71 71),(R Z774 u71 71)⟩,⟨(R u37 (R u7 Z1973 7) 37),Z7342,(R u37 (R u7 Z1973 7) 37),(R u37 (R u7 Z1973 7) 37)⟩,(R Z2910 u104 104),(R Z3996 u8 8)⟩,⟨⟨(R u7 Z1158 7),(R Z6540 u104 104),(R u7 Z1158 7),(R u7 Z1158 7)⟩,⟨(R u101 Z2316 101),Z7480,(R u101 Z2316 101),(R u101 Z2316 101)⟩,Z3179,Z4656⟩⟩,⟨⟨⟨(R (R u7 (R Z321 u5 5) 7) u8 8),(R Z4902 u8 8),(R (R u7 (R Z321 u5 5) 7) u8 8),(R (R u7 (R Z321 u5 5) 7) u8 8)⟩,⟨(R u94 (R (R Z1552 u86 86) u90 90) 94),Z6844,(R u94 (R (R Z1552 u86 86) u90 90) 94),(R u94 (R (R Z1552 u86 86) u90 90) 94)⟩,⟨(R Z2511 u50 50),Z7795,(R Z2511 u50 50),(R Z2511 u50 50)⟩,Z3382⟩,⟨⟨(R Z665 u69 69),(R (R Z5783 u36 36) u56 56),(R Z665 u69 69),(R Z665 u69 69)⟩,⟨Z1800,Z6998,Z1800,Z1800⟩,(R u101 Z2738 101),Z3727⟩,⟨⟨Z809,Z6100,Z809,Z809⟩,⟨(R u121 Z2106 121),(R Z7371 u104 104),(R u121 Z2106 121),(R u121 Z2106 121)⟩,(R u121 Z2945 121),Z4148⟩,⟨⟨(R u84 Z1234 84),(R Z6611 u104 104),(R u84 Z1234 84),(R u84 Z1234 84)⟩,⟨Z2358,Z7654,Z2358,Z2358⟩,(R u94 Z3204 94),(R (R Z4741 u8 8) u36 36)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),(R (R Z4780 u8 8) u56 56),(R u1 Z11 1),(R u1 Z11 1)⟩,⟨(R u91 Z1381 91),Z6716,(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨Z2404,Z7682,Z2404,Z2404⟩,Z3267⟩,⟨⟨(R u65 Z450 65),(R Z5188 u56 56),(R u65 Z450 65),(R u65 Z450 65)⟩,⟨(R u91 Z1597 91),Z6874,(R u91 Z1597 91),(R u91 Z1597 91)⟩,⟨Z2594,Z7838,Z2594,Z2594⟩,Z3539⟩,⟨⟨(R u94 Z707 94),Z5970,(R u94 Z707 94),(R u94 Z707 94)⟩,⟨(R (R u37 (R Z1888 u5 5) 37) u38 38),Z7026,(R (R u37 (R Z1888 u5 5) 37) u38 38),(R (R u37 (R Z1888 u5 5) 37) u38 38)⟩,(R Z2827 u56 56),Z3817⟩,⟨⟨Z936,Z6312,Z936,Z936⟩,⟨(R Z2219 u108 108),Z7431,(R Z2219 u108 108),(R Z2219 u108 108)⟩,(R u44 Z3066 44),(R Z4428 u90 90)⟩⟩,⟨⟨⟨(R u65 Z117 65),(R (R Z4845 u8 8) u56 56),(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R u27 Z1401 27),Z6773,(R u27 Z1401 27),(R u27 Z1401 27)⟩,⟨Z2437,Z7755,Z2437,Z2437⟩,Z3300⟩,⟨⟨(R u91 Z548 91),(R (R Z5490 u56 56) u86 86),(R u91 Z548 91),(R u91 Z548 91)⟩,⟨(R u94 Z1646 94),Z6928,(R u94 Z1646 94),(R u94 Z1646 94)⟩,Z2645,Z3613⟩,⟨⟨(R u7 Z733 7),Z6021,(R u7 Z733 7),(R u7 Z733 7)⟩,⟨(R u101 Z1940 101),Z7302,(R u101 Z1940 101),(R u101 Z1940 101)⟩,Z2857,Z3876⟩,⟨⟨(R u84 Z1035 84),Z6458,(R u84 Z1035 84),(R u84 Z1035 84)⟩,⟨(R u37 Z2278 37),(R Z7462 u104 104),(R u37 Z2278 37),(R u37 Z2278 37)⟩,(R u121 Z3136 121),(R Z4560 u36 36)⟩⟩,⟨⟨⟨(R u84 Z186 84),(R Z4876 u8 8),(R u84 Z186 84),(R u84 Z186 84)⟩,⟨(R u94 (R u85 Z1482 85) 94),Z6820,(R u94 (R u85 Z1482 85) 94),(R u94 (R u85 Z1482 85) 94)⟩,⟨(R u44 Z2453 44),(R Z7773 u104 104),(R u44 Z2453 44),(R u44 Z2453 44)⟩,Z3339⟩,⟨⟨(R u74 Z603 74),(R Z5734 u56 56),(R u74 Z603 74),(R u74 Z603 74)⟩,⟨(R (R (R Z1733 u36 36) u38 38) u50 50),(R Z6974 u104 104),(R (R (R Z1733 u36 36) u38 38) u50 50),(R (R (R Z1733 u36 36) u38 38) u50 50)⟩,(R u84 Z2691 84),Z3649⟩,⟨⟨Z778,(R Z6072 u104 104),Z778,Z778⟩,⟨(R u101 Z1998 101),Z7357,(R u101 Z1998 101),(R u101 Z1998 101)⟩,(R u121 Z2930 121),(R Z4024 u8 8)⟩,⟨⟨(R u85 Z1176 85),Z6560,(R u85 Z1176 85),(R u85 Z1176 85)⟩,⟨Z2325,Z7484,Z2325,Z2325⟩,(R u94 Z3188 94),Z4668⟩⟩,⟨⟨⟨(R u7 (R Z326 u5 5) 7),Z4930,(R u7 (R Z326 u5 5) 7),(R u7 (R Z326 u5 5) 7)⟩,⟨(R u27 Z1559 27),(R Z6848 u104 104),(R u27 Z1559 27),(R u27 Z1559 27)⟩,⟨(R u114 Z2570 114),(R Z7806 u104 104),(R u114 Z2570 114),(R u114 Z2570 114)⟩,Z3388⟩,⟨⟨(R Z670 u69 69),(R Z5819 u56 56),(R Z670 u69 69),(R Z670 u69 69)⟩,⟨Z1814,Z7003,Z1814,Z1814⟩,(R u101 (R u85 Z2746 85) 101),Z3747⟩,⟨⟨Z813,Z6236,Z813,Z813⟩,⟨(R u44 Z2128 44),(R Z7375 u104 104),(R u44 Z2128 44),(R u44 Z2128 44)⟩,(R u57 Z2953 57),Z4180⟩,⟨⟨(R u84 Z1244 84),(R Z6618 u104 104),(R u84 Z1244 84),(R u84 Z1244 84)⟩,⟨Z2368,Z7658,Z2368,Z2368⟩,Z3232,(R Z4750 u8 8)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R (R (R Z4803 u8 8) u36 36) u86 86),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u91 Z1385 91),(R Z6723 u104 104),(R u91 Z1385 91),(R u91 Z1385 91)⟩,⟨Z2415,(R Z7733 u104 104),Z2415,Z2415⟩,Z3274⟩,⟨⟨(R u74 Z498 74),(R Z5270 u36 36),(R u74 Z498 74),(R u74 Z498 74)⟩,⟨Z1626,Z6879,Z1626,Z1626⟩,⟨Z2601,Z7843,Z2601,Z2601⟩,Z3564⟩,⟨⟨(R u94 Z711 94),Z5990,(R u94 Z711 94),(R u94 Z711 94)⟩,⟨(R u101 Z1892 101),Z7030,(R u101 Z1892 101),(R u101 Z1892 101)⟩,Z2833,Z3830⟩,⟨⟨(R u91 Z980 91),Z6326,(R u91 Z980 91),(R u91 Z980 91)⟩,⟨(R u44 Z2224 44),(R Z7445 u104 104),(R u44 Z2224 44),(R u44 Z2224 44)⟩,Z3089,Z4504⟩⟩,⟨⟨⟨(R Z139 u71 71),(R Z4856 u8 8),(R Z139 u71 71),(R Z139 u71 71)⟩,⟨(R u91 Z1427 91),Z6777,(R u91 Z1427 91),(R u91 Z1427 91)⟩,⟨(R u44 Z2441 44),Z7760,(R u44 Z2441 44),(R u44 Z2441 44)⟩,Z3305⟩,⟨⟨(R u91 Z557 91),(R Z5506 u86 86),(R u91 Z557 91),(R u91 Z557 91)⟩,⟨Z1651,Z6934,Z1651,Z1651⟩,(R (R (R (R Z2670 u20 20) u36 36) u50 50) u56 56),Z3619⟩,⟨⟨Z753,Z6028,Z753,Z753⟩,⟨(R u37 Z1959 37),Z7333,(R u37 Z1959 37),(R u37 Z1959 37)⟩,Z2889,Z3882⟩,⟨⟨(R (R u85 (R Z1092 u69 69) 85) u86 86),Z6474,(R (R u85 (R Z1092 u69 69) 85) u86 86),(R (R u85 (R Z1092 u69 69) 85) u86 86)⟩,⟨(R u37 Z2291 37),(R Z7466 u104 104),(R u37 Z2291 37),(R u37 Z2291 37)⟩,(R u121 Z3143 121),(R Z4580 u36 36)⟩⟩,⟨⟨⟨Z264,(R Z4886 u8 8),Z264,Z264⟩,⟨(R u94 Z1530 94),Z6825,(R u94 Z1530 94),(R u94 Z1530 94)⟩,⟨Z2465,Z7784,Z2465,Z2465⟩,Z3353⟩,⟨⟨Z621,(R Z5749 u56 56),Z621,Z621⟩,⟨(R u114 Z1752 114),Z6979,(R u114 Z1752 114),(R u114 Z1752 114)⟩,(R u37 Z2703 37),Z3665⟩,⟨⟨Z789,Z6084,Z789,Z789⟩,⟨(R (R (R Z2035 u8 8) u38 38) u56 56),Z7361,(R (R (R Z2035 u8 8) u38 38) u56 56),(R (R (R Z2035 u8 8) u38 38) u56 56)⟩,(R u121 Z2936 121),(R Z4040 u8 8)⟩,⟨⟨(R u85 Z1189 85),(R Z6572 u104 104),(R u85 Z1189 85),(R u85 Z1189 85)⟩,⟨Z2341,(R Z7644 u104 104),Z2341,Z2341⟩,Z3196,(R Z4712 u56 56)⟩⟩,⟨⟨⟨Z396,(R Z5018 u36 36),Z396,Z396⟩,⟨(R u27 Z1566 27),Z6854,(R u27 Z1566 27),(R u27 Z1566 27)⟩,⟨(R u114 (R u82 Z2577 82) 114),(R Z7810 u104 104),(R u114 (R u82 Z2577 82) 114),(R u114 (R u82 Z2577 82) 114)⟩,Z3446⟩,⟨⟨Z680,(R Z5848 u56 56),Z680,Z680⟩,⟨Z1848,Z7007,Z1848,Z1848⟩,(R (R (R Z2776 u38 38) u50 50) u56 56),Z3753⟩,⟨⟨Z818,Z6256,Z818,Z818⟩,⟨Z2160,Z7386,Z2160,Z2160⟩,(R u121 (R u114 Z2977 114) 121),Z4228⟩,⟨⟨(R Z1251 u86 86),(R Z6628 u104 104),(R Z1251 u86 86),(R Z1251 u86 86)⟩,⟨Z2378,(R Z7663 u104 104),Z2378,Z2378⟩,Z3239,(R Z4761 u8 8)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),(R (R Z4816 u8 8) u36 36),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u91 Z1390 91),Z6728,(R u91 Z1390 91),(R u91 Z1390 91)⟩,⟨Z2429,Z7740,Z2429,Z2429⟩,Z3283⟩,⟨⟨(R (R u74 (R Z510 u66 66) 74) u90 90),(R Z5307 u56 56),(R (R u74 (R Z510 u66 66) 74) u90 90),(R (R u74 (R Z510 u66 66) 74) u90 90)⟩,⟨(R Z1630 u30 30),Z6883,(R Z1630 u30 30),(R Z1630 u30 30)⟩,⟨Z2626,Z7849,Z2626,Z2626⟩,Z3574⟩,⟨⟨(R u74 Z715 74),(R Z5999 u104 104),(R u74 Z715 74),(R u74 Z715 74)⟩,⟨(R u101 Z1898 101),Z7034,(R u101 Z1898 101),(R u101 Z1898 101)⟩,Z2841,Z3854⟩,⟨⟨(R u84 (R u82 Z1026 82) 84),Z6340,(R u84 (R u82 Z1026 82) 84),(R u84 (R u82 Z1026 82) 84)⟩,⟨(R u44 Z2230 44),Z7450,(R u44 Z2230 44),(R u44 Z2230 44)⟩,(R Z3101 u108 108),Z4528⟩⟩,⟨⟨⟨(R (R (R Z166 u8 8) u20 20) u36 36),(R (R Z4860 u8 8) u36 36),(R (R (R Z166 u8 8) u20 20) u36 36),(R (R (R Z166 u8 8) u20 20) u36 36)⟩,⟨Z1447,Z6784,Z1447,Z1447⟩,⟨Z2445,Z7764,Z2445,Z2445⟩,Z3311⟩,⟨⟨(R u44 Z572 44),(R Z5548 u36 36),(R u44 Z572 44),(R u44 Z572 44)⟩,⟨(R u37 (R u1 Z1672 1) 37),Z6940,(R u37 (R u1 Z1672 1) 37),(R u37 (R u1 Z1672 1) 37)⟩,(R u84 Z2682 84),Z3635⟩,⟨⟨Z766,Z6054,Z766,Z766⟩,⟨(R u37 Z1969 37),Z7338,(R u37 Z1969 37),(R u37 Z1969 37)⟩,Z2900,(R Z3976 u8 8)⟩,⟨⟨Z1148,Z6490,Z1148,Z1148⟩,⟨(R u101 Z2307 101),Z7476,(R u101 Z2307 101),(R u101 Z2307 101)⟩,Z3158,Z4596⟩⟩,⟨⟨⟨(R (R (R Z294 u66 66) u69 69) u86 86),(R (R Z4898 u8 8) u56 56),(R (R (R Z294 u66 66) u69 69) u86 86),(R (R (R Z294 u66 66) u69 69) u86 86)⟩,⟨(R u94 (R (R Z1548 u86 86) u90 90) 94),Z6839,(R u94 (R (R Z1548 u86 86) u90 90) 94),(R u94 (R (R Z1548 u86 86) u90 90) 94)⟩,⟨(R (R Z2483 u104 104) u108 108),Z7789,(R (R Z2483 u104 104) u108 108),(R (R Z2483 u104 104) u108 108)⟩,Z3375⟩,⟨⟨(R Z642 u5 5),(R (R Z5770 u36 36) u56 56),(R Z642 u5 5),(R Z642 u5 5)⟩,⟨(R Z1787 u36 36),(R Z6993 u104 104),(R Z1787 u36 36),(R Z1787 u36 36)⟩,(R u101 Z2729 101),Z3691⟩,⟨⟨(R Z799 u8 8),Z6092,(R Z799 u8 8),(R Z799 u8 8)⟩,⟨(R u121 Z2093 121),Z7366,(R u121 Z2093 121),(R u121 Z2093 121)⟩,(R u121 Z2941 121),Z4088⟩,⟨⟨(R (R (R Z1224 u8 8) u20 20) u56 56),(R Z6606 u104 104),(R (R (R Z1224 u8 8) u20 20) u56 56),(R (R (R Z1224 u8 8) u20 20) u56 56)⟩,⟨(R Z2353 u38 38),Z7649,(R Z2353 u38 38),(R Z2353 u38 38)⟩,(R u94 Z3200 94),Z4728⟩⟩,⟨⟨⟨(R (R Z404 u71 71) u104 104),Z5066,(R (R Z404 u71 71) u104 104),(R (R Z404 u71 71) u104 104)⟩,⟨(R u91 Z1580 91),(R Z6859 u104 104),(R u91 Z1580 91),(R u91 Z1580 91)⟩,⟨(R u114 Z2581 114),(R Z7815 u104 104),(R u114 Z2581 114),(R u114 Z2581 114)⟩,Z3463⟩,⟨⟨(R u74 Z698 74),(R Z5870 u56 56),(R u74 Z698 74),(R u74 Z698 74)⟩,⟨(R (R Z1866 u104 104) u108 108),(R Z7012 u104 104),(R (R Z1866 u104 104) u108 108),(R (R Z1866 u104 104) u108 108)⟩,(R u114 Z2790 114),Z3763⟩,⟨⟨Z822,(R Z6264 u104 104),Z822,Z822⟩,⟨(R Z2164 u108 108),Z7395,(R Z2164 u108 108),(R Z2164 u108 108)⟩,(R u57 (R u27 Z3012 27) 57),(R (R Z4355 u56 56) u86 86)⟩,⟨⟨(R u121 (R u91 Z1296 91) 121),Z6672,(R u121 (R u91 Z1296 91) 121),(R u121 (R u91 Z1296 91) 121)⟩,⟨Z2382,Z7673,Z2382,Z2382⟩,Z3257,(R Z4767 u8 8)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z4775 u8 8),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u91 Z1378 91),Z6704,(R u91 Z1378 91),(R u91 Z1378 91)⟩,⟨Z2398,Z7678,Z2398,Z2398⟩,Z3263⟩,⟨⟨(R u74 (R u65 Z441 65) 74),(R Z5168 u56 56),(R u74 (R u65 Z441 65) 74),(R u74 (R u65 Z441 65) 74)⟩,⟨(R u91 Z1591 91),Z6870,(R u91 Z1591 91),(R u91 Z1591 91)⟩,⟨(R u114 (R u82 Z2586 82) 114),Z7835,(R u114 (R u82 Z2586 82) 114),(R u114 (R u82 Z2586 82) 114)⟩,Z3472⟩,⟨⟨(R u94 (R u74 Z703 74) 94),Z5956,(R u94 (R u74 Z703 74) 94),(R u94 (R u74 Z703 74) 94)⟩,⟨(R u37 Z1879 37),Z7023,(R u37 Z1879 37),(R u37 Z1879 37)⟩,Z2819,Z3810⟩,⟨⟨Z827,Z6288,Z827,Z827⟩,⟨Z2207,Z7428,Z2207,Z2207⟩,(R u121 (R u91 Z3040 91) 121),(R Z4407 u56 56)⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R Z4838 u8 8),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R u27 Z1397 27),Z6769,(R u27 Z1397 27),(R u27 Z1397 27)⟩,⟨Z2434,(R Z7746 u104 104),Z2434,Z2434⟩,Z3297⟩,⟨⟨(R u91 Z541 91),(R Z5463 u86 86),(R u91 Z541 91),(R u91 Z541 91)⟩,⟨(R u94 Z1643 94),(R Z6924 u104 104),(R u94 Z1643 94),(R u94 Z1643 94)⟩,Z2641,Z3593⟩,⟨⟨Z728,Z6016,Z728,Z728⟩,⟨(R u101 Z1937 101),Z7298,(R u101 Z1937 101),(R u101 Z1937 101)⟩,Z2854,Z3873⟩,⟨⟨(R u84 (R u82 Z1031 82) 84),Z6453,(R u84 (R u82 Z1031 82) 84),(R u84 (R u82 Z1031 82) 84)⟩,⟨(R u44 Z2242 44),Z7458,(R u44 Z2242 44),(R u44 Z2242 44)⟩,(R u57 Z3118 57),Z4548⟩⟩,⟨⟨⟨(R u84 Z175 84),(R (R Z4866 u8 8) u36 36),(R u84 Z175 84),(R u84 Z175 84)⟩,⟨(R u94 Z1476 94),Z6790,(R u94 Z1476 94),(R u94 Z1476 94)⟩,⟨Z2450,(R Z7770 u104 104),Z2450,Z2450⟩,Z3316⟩,⟨⟨(R u74 Z592 74),(R Z5714 u36 36),(R u74 Z592 74),(R u74 Z592 74)⟩,⟨(R u101 (R u65 Z1703 65) 101),Z6945,(R u101 (R u65 Z1703 65) 101),(R u101 (R u65 Z1703 65) 101)⟩,(R u114 Z2687 114),Z3644⟩,⟨⟨(R Z775 u71 71),Z6066,(R Z775 u71 71),(R Z775 u71 71)⟩,⟨(R u37 (R u7 Z1974 7) 37),Z7353,(R u37 (R u7 Z1974 7) 37),(R u37 (R u7 Z1974 7) 37)⟩,(R Z2911 u104 104),(R Z4004 u8 8)⟩,⟨⟨(R u7 Z1167 7),Z6548,(R u7 Z1167 7),(R u7 Z1167 7)⟩,⟨(R u101 Z2317 101),Z7481,(R u101 Z2317 101),(R u101 Z2317 101)⟩,(R Z3180 u30 30),(R Z4659 u56 56)⟩⟩,⟨⟨⟨(R (R u7 (R Z322 u5 5) 7) u8 8),(R Z4903 u8 8),(R (R u7 (R Z322 u5 5) 7) u8 8),(R (R u7 (R Z322 u5 5) 7) u8 8)⟩,⟨Z1553,Z6845,Z1553,Z1553⟩,⟨(R u121 (R u114 Z2516 114) 121),(R Z7803 u104 104),(R u121 (R u114 Z2516 114) 121),(R u121 (R u114 Z2516 114) 121)⟩,Z3384⟩,⟨⟨(R Z666 u69 69),(R Z5792 u56 56),(R Z666 u69 69),(R Z666 u69 69)⟩,⟨Z1811,Z6999,Z1811,Z1811⟩,(R u101 Z2740 101),Z3742⟩,⟨⟨Z810,Z6233,Z810,Z810⟩,⟨(R u121 Z2109 121),(R Z7372 u104 104),(R u121 Z2109 121),(R u121 Z2109 121)⟩,(R u57 Z2947 57),(R Z4152 u36 36)⟩,⟨⟨Z1235,(R Z6612 u104 104),Z1235,Z1235⟩,⟨Z2361,Z7655,Z2361,Z2361⟩,Z3205,(R (R Z4747 u8 8) u56 56)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R Z4781 u8 8),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u91 Z1382 91),Z6719,(R u91 Z1382 91),(R u91 Z1382 91)⟩,⟨Z2406,Z7684,Z2406,Z2406⟩,Z3268⟩,⟨⟨(R u74 Z486 74),(R (R Z5218 u56 56) u86 86),(R u74 Z486 74),(R u74 Z486 74)⟩,⟨(R u91 Z1598 91),Z6875,(R u91 Z1598 91),(R u91 Z1598 91)⟩,⟨Z2595,Z7840,Z2595,Z2595⟩,Z3543⟩,⟨⟨(R u74 Z708 74),Z5972,(R u74 Z708 74),(R u74 Z708 74)⟩,⟨(R u101 Z1889 101),Z7027,(R u101 Z1889 101),(R u101 Z1889 101)⟩,(R Z2829 u56 56),Z3820⟩,⟨⟨(R u27 Z954 27),Z6316,(R u27 Z954 27),(R u27 Z954 27)⟩,⟨(R Z2220 u108 108),Z7432,(R Z2220 u108 108),(R Z2220 u108 108)⟩,(R u44 Z3069 44),(R Z4460 u90 90)⟩⟩,⟨⟨⟨(R u65 Z118 65),(R (R Z4849 u8 8) u36 36),(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R u27 Z1404 27),Z6774,(R u27 Z1404 27),(R u27 Z1404 27)⟩,⟨Z2438,Z7756,Z2438,Z2438⟩,Z3301⟩,⟨⟨(R u91 Z550 91),(R (R Z5503 u56 56) u86 86),(R u91 Z550 91),(R u91 Z550 91)⟩,⟨(R u94 Z1647 94),Z6929,(R u94 Z1647 94),(R u94 Z1647 94)⟩,Z2646,Z3614⟩,⟨⟨(R u7 Z739 7),Z6022,(R u7 Z739 7),(R u7 Z739 7)⟩,⟨(R u101 Z1941 101),Z7303,(R u101 Z1941 101),(R u101 Z1941 101)⟩,Z2858,Z3879⟩,⟨⟨(R u84 Z1040 84),Z6460,(R u84 Z1040 84),(R u84 Z1040 84)⟩,⟨(R u37 Z2281 37),(R Z7463 u104 104),(R u37 Z2281 37),(R u37 Z2281 37)⟩,(R u121 Z3137 121),(R Z4564 u36 36)⟩⟩,⟨⟨⟨(R u84 Z187 84),(R (R Z4879 u8 8) u56 56),(R u84 Z187 84),(R u84 Z187 84)⟩,⟨(R u94 Z1483 94),(R Z6821 u104 104),(R u94 Z1483 94),(R u94 Z1483 94)⟩,⟨(R u44 Z2454 44),(R Z7774 u104 104),(R u44 Z2454 44),(R u44 Z2454 44)⟩,Z3341⟩,⟨⟨(R u74 Z605 74),Z5735,(R u74 Z605 74),(R u74 Z605 74)⟩,⟨(R (R Z1734 u36 36) u38 38),Z6976,(R (R Z1734 u36 36) u38 38),(R (R Z1734 u36 36) u38 38)⟩,(R u84 Z2692 84),Z3651⟩,⟨⟨Z780,Z6078,Z780,Z780⟩,⟨(R (R (R Z2032 u36 36) u38 38) u56 56),Z7358,(R (R (R Z2032 u36 36) u38 38) u56 56),(R (R (R Z2032 u36 36) u38 38) u56 56)⟩,(R u121 Z2931 121),(R Z4032 u8 8)⟩,⟨⟨(R u85 Z1178 85),Z6566,(R u85 Z1178 85),(R u85 Z1178 85)⟩,⟨Z2329,Z7486,Z2329,Z2329⟩,Z3192,Z4672⟩⟩,⟨⟨⟨Z390,(R (R Z4962 u56 56) u86 86),Z390,Z390⟩,⟨(R u27 Z1560 27),Z6850,(R u27 Z1560 27),(R u27 Z1560 27)⟩,⟨(R u114 (R u82 Z2571 82) 114),(R Z7807 u104 104),(R u114 (R u82 Z2571 82) 114),(R u114 (R u82 Z2571 82) 114)⟩,Z3390⟩,⟨⟨Z671,Z5829,Z671,Z671⟩,⟨Z1815,Z7004,Z1815,Z1815⟩,Z2753,Z3749⟩,⟨⟨Z815,Z6246,Z815,Z815⟩,⟨Z2148,(R Z7376 u104 104),Z2148,Z2148⟩,(R u121 Z2973 121),Z4212⟩,⟨⟨(R u84 Z1245 84),(R Z6620 u104 104),(R u84 Z1245 84),(R u84 Z1245 84)⟩,⟨Z2369,Z7659,Z2369,Z2369⟩,Z3233,(R Z4751 u8 8)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R (R Z4805 u8 8) u86 86),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u91 Z1387 91),Z6725,(R u91 Z1387 91),(R u91 Z1387 91)⟩,⟨Z2418,Z7735,Z2418,Z2418⟩,Z3276⟩,⟨⟨(R (R u74 (R Z506 u66 66) 74) u90 90),Z5285,(R (R u74 (R Z506 u66 66) 74) u90 90),(R (R u74 (R Z506 u66 66) 74) u90 90)⟩,⟨(R Z1627 u30 30),Z6880,(R Z1627 u30 30),(R Z1627 u30 30)⟩,⟨Z2604,Z7844,Z2604,Z2604⟩,Z3566⟩,⟨⟨Z712,Z5992,Z712,Z712⟩,⟨(R u101 Z1894 101),Z7031,(R u101 Z1894 101),(R u101 Z1894 101)⟩,Z2834,Z3835⟩,⟨⟨(R u84 (R u82 Z1016 82) 84),Z6328,(R u84 (R u82 Z1016 82) 84),(R u84 (R u82 Z1016 82) 84)⟩,⟨(R u44 Z2226 44),Z7447,(R u44 Z2226 44),(R u44 Z2226 44)⟩,Z3096,(R Z4516 u36 36)⟩⟩,⟨⟨⟨Z141,(R Z4857 u8 8),Z141,Z141⟩,⟨(R u91 (R u84 Z1428 84) 91),Z6778,(R u91 (R u84 Z1428 84) 91),(R u91 (R u84 Z1428 84) 91)⟩,⟨(R u44 Z2442 44),Z7761,(R u44 Z2442 44),(R u44 Z2442 44)⟩,Z3307⟩,⟨⟨(R u91 Z558 91),(R Z5507 u86 86),(R u91 Z558 91),(R u91 Z558 91)⟩,⟨Z1652,Z6936,Z1652,Z1652⟩,(R (R (R (R Z2673 u20 20) u36 36) u50 50) u56 56),Z3620⟩,⟨⟨Z754,Z6038,Z754,Z754⟩,⟨(R u37 Z1960 37),Z7334,(R u37 Z1960 37),(R u37 Z1960 37)⟩,Z2890,Z3883⟩,⟨⟨(R (R u85 (R (R Z1093 u69 69) u81 81) 85) u86 86),Z6476,(R (R u85 (R (R Z1093 u69 69) u81 81) 85) u86 86),(R (R u85 (R (R Z1093 u69 69) u81 81) 85) u86 86)⟩,⟨(R u37 Z2294 37),(R Z7467 u104 104),(R u37 Z2294 37),(R u37 Z2294 37)⟩,(R u121 Z3144 121),(R Z4584 u36 36)⟩⟩,⟨⟨⟨(R (R (R Z269 u5 5) u8 8) u38 38),(R Z4887 u8 8),(R (R (R Z269 u5 5) u8 8) u38 38),(R (R (R Z269 u5 5) u8 8) u38 38)⟩,⟨(R u94 Z1536 94),Z6826,(R u94 Z1536 94),(R u94 Z1536 94)⟩,⟨Z2471,Z7785,Z2471,Z2471⟩,Z3359⟩,⟨⟨Z622,(R Z5761 u36 36),Z622,Z622⟩,⟨(R Z1760 u66 66),Z6980,(R Z1760 u66 66),(R Z1760 u66 66)⟩,(R u37 Z2706 37),Z3670⟩,⟨⟨Z790,Z6086,Z790,Z790⟩,⟨(R (R (R Z2036 u8 8) u36 36) u56 56),(R Z7362 u104 104),(R (R (R Z2036 u8 8) u36 36) u56 56),(R (R (R Z2036 u8 8) u36 36) u56 56)⟩,(R u121 Z2937 121),(R Z4048 u8 8)⟩,⟨⟨(R Z1199 u71 71),Z6580,(R Z1199 u71 71),(R Z1199 u71 71)⟩,⟨Z2345,Z7646,Z2345,Z2345⟩,(R u94 Z3197 94),(R Z4716 u56 56)⟩⟩,⟨⟨⟨(R (R Z401 u71 71) u104 104),(R Z5032 u56 56),(R (R Z401 u71 71) u104 104),(R (R Z401 u71 71) u104 104)⟩,⟨(R u27 Z1570 27),Z6855,(R u27 Z1570 27),(R u27 Z1570 27)⟩,⟨(R u114 Z2578 114),(R Z7811 u104 104),(R u114 Z2578 114),(R u114 Z2578 114)⟩,Z3449⟩,⟨⟨Z686,(R Z5849 u56 56),Z686,Z686⟩,⟨Z1854,Z7008,Z1854,Z1854⟩,(R (R Z2777 u38 38) u56 56),Z3754⟩,⟨⟨Z819,Z6257,Z819,Z819⟩,⟨(R u74 Z2161 74),Z7389,(R u74 Z2161 74),(R u74 Z2161 74)⟩,(R u121 Z2978 121),(R Z4239 u56 56)⟩,⟨⟨(R u57 (R u27 Z1258 27) 57),Z6662,(R u57 (R u27 Z1258 27) 57),(R u57 (R u27 Z1258 27) 57)⟩,⟨Z2379,(R Z7664 u104 104),Z2379,Z2379⟩,Z3245,(R (R Z4764 u8 8) u56 56)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z42 1),(R (R Z4822 u8 8) u56 56),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u91 Z1391 91),Z6729,(R u91 Z1391 91),(R u91 Z1391 91)⟩,⟨Z2430,(R Z7742 u104 104),Z2430,Z2430⟩,(R Z3285 u56 56)⟩,⟨⟨(R (R u74 (R Z511 u66 66) 74) u90 90),(R (R (R Z5439 u56 56) u86 86) u90 90),(R (R u74 (R Z511 u66 66) 74) u90 90),(R (R u74 (R Z511 u66 66) 74) u90 90)⟩,⟨(R Z1632 u30 30),Z6917,(R Z1632 u30 30),(R Z1632 u30 30)⟩,⟨Z2627,Z7852,Z2627,Z2627⟩,Z3575⟩,⟨⟨(R u94 (R u74 Z716 74) 94),(R Z6000 u104 104),(R u94 (R u74 Z716 74) 94),(R u94 (R u74 Z716 74) 94)⟩,⟨(R u101 Z1899 101),Z7035,(R u101 Z1899 101),(R u101 Z1899 101)⟩,Z2842,Z3859⟩,⟨⟨(R u84 (R u82 Z1027 82) 84),Z6341,(R u84 (R u82 Z1027 82) 84),(R u84 (R u82 Z1027 82) 84)⟩,⟨(R u44 Z2233 44),Z7451,(R u44 Z2233 44),(R u44 Z2233 44)⟩,(R Z3102 u108 108),Z4536⟩⟩,⟨⟨⟨(R (R (R Z167 u8 8) u20 20) u36 36),(R (R Z4861 u8 8) u36 36),(R (R (R Z167 u8 8) u20 20) u36 36),(R (R (R Z167 u8 8) u20 20) u36 36)⟩,⟨(R (R Z1468 u21 21) u30 30),(R Z6785 u104 104),(R (R Z1468 u21 21) u30 30),(R (R Z1468 u21 21) u30 30)⟩,⟨(R u44 Z2446 44),Z7765,(R u44 Z2446 44),(R u44 Z2446 44)⟩,Z3312⟩,⟨⟨(R u44 Z574 44),(R Z5550 u36 36),(R u44 Z574 44),(R u44 Z574 44)⟩,⟨(R u37 (R u1 Z1677 1) 37),Z6941,(R u37 (R u1 Z1677 1) 37),(R u37 (R u1 Z1677 1) 37)⟩,(R u84 Z2683 84),Z3637⟩,⟨⟨(R Z771 u71 71),Z6056,(R Z771 u71 71),(R Z771 u71 71)⟩,⟨(R u37 Z1970 37),Z7339,(R u37 Z1970 37),(R u37 Z1970 37)⟩,(R Z2906 u104 104),(R Z3980 u8 8)⟩,⟨⟨(R u7 Z1154 7),Z6492,(R u7 Z1154 7),(R u7 Z1154 7)⟩,⟨(R u101 Z2310 101),Z7477,(R u101 Z2310 101),(R u101 Z2310 101)⟩,Z3166,Z4612⟩⟩,⟨⟨⟨(R (R Z295 u66 66) u69 69),(R (R Z4899 u8 8) u56 56),(R (R Z295 u66 66) u69 69),(R (R Z295 u66 66) u69 69)⟩,⟨(R u94 (R Z1549 u90 90) 94),(R Z6840 u104 104),(R u94 (R Z1549 u90 90) 94),(R u94 (R Z1549 u90 90) 94)⟩,⟨(R Z2485 u104 104),Z7790,(R Z2485 u104 104),(R Z2485 u104 104)⟩,Z3376⟩,⟨⟨(R Z643 u5 5),(R Z5771 u36 36),(R Z643 u5 5),(R Z643 u5 5)⟩,⟨(R Z1788 u36 36),Z6995,(R Z1788 u36 36),(R Z1788 u36 36)⟩,(R u101 Z2732 101),Z3692⟩,⟨⟨(R Z802 u8 8),Z6094,(R Z802 u8 8),(R Z802 u8 8)⟩,⟨(R u121 Z2096 121),Z7367,(R u121 Z2096 121),(R u121 Z2096 121)⟩,(R u121 Z2942 121),Z4096⟩,⟨⟨(R (R (R Z1227 u8 8) u20 20) u56 56),(R Z6608 u104 104),(R (R (R Z1227 u8 8) u20 20) u56 56),(R (R (R Z1227 u8 8) u20 20) u56 56)⟩,⟨(R Z2354 u38 38),Z7650,(R Z2354 u38 38),(R Z2354 u38 38)⟩,Z3201,Z4732⟩⟩,⟨⟨⟨(R Z405 u104 104),(R (R Z5098 u56 56) u86 86),(R Z405 u104 104),(R Z405 u104 104)⟩,⟨(R u91 Z1584 91),(R Z6860 u104 104),(R u91 Z1584 91),(R u91 Z1584 91)⟩,⟨(R u114 (R u82 Z2582 82) 114),(R Z7816 u104 104),(R u114 (R u82 Z2582 82) 114),(R u114 (R u82 Z2582 82) 114)⟩,Z3465⟩,⟨⟨Z699,(R Z5871 u56 56),Z699,Z699⟩,⟨(R Z1867 u104 104),(R Z7013 u104 104),(R Z1867 u104 104),(R Z1867 u104 104)⟩,(R u114 Z2791 114),Z3767⟩,⟨⟨Z823,Z6270,Z823,Z823⟩,⟨Z2170,Z7396,Z2170,Z2170⟩,(R u57 (R u27 Z3014 27) 57),(R Z4360 u86 86)⟩,⟨⟨(R (R (R Z1328 u10 10) u18 18) u30 30),Z6678,(R (R (R Z1328 u10 10) u18 18) u30 30),(R (R (R Z1328 u10 10) u18 18) u30 30)⟩,⟨Z2388,Z7674,Z2388,Z2388⟩,Z3258,(R (R Z4769 u8 8) u86 86)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R Z4776 u8 8),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u91 Z1379 91),Z6706,(R u91 Z1379 91),(R u91 Z1379 91)⟩,⟨Z2401,Z7680,Z2401,Z2401⟩,Z3264⟩,⟨⟨(R u65 Z443 65),(R Z5174 u56 56),(R u65 Z443 65),(R u65 Z443 65)⟩,⟨(R u91 Z1592 91),Z6871,(R u91 Z1592 91),(R u91 Z1592 91)⟩,⟨(R u114 (R u82 Z2587 82) 114),Z7836,(R u114 (R u82 Z2587 82) 114),(R u114 (R u82 Z2587 82) 114)⟩,Z3475⟩,⟨⟨(R u74 Z704 74),Z5966,(R u74 Z704 74),(R u74 Z704 74)⟩,⟨(R u37 Z1880 37),Z7024,(R u37 Z1880 37),(R u37 Z1880 37)⟩,Z2821,Z3811⟩,⟨⟨Z828,Z6302,Z828,Z828⟩,⟨Z2214,Z7429,Z2214,Z2214⟩,(R u121 (R u91 Z3041 91) 121),Z4412⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R (R Z4839 u8 8) u36 36),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R u27 Z1398 27),Z6770,(R u27 Z1398 27),(R u27 Z1398 27)⟩,⟨Z2435,(R Z7747 u104 104),Z2435,Z2435⟩,Z3298⟩,⟨⟨(R u91 Z544 91),(R (R (R Z5469 u36 36) u56 56) u86 86),(R u91 Z544 91),(R u91 Z544 91)⟩,⟨(R u94 Z1644 94),Z6926,(R u94 Z1644 94),(R u94 Z1644 94)⟩,Z2642,Z3595⟩,⟨⟨(R u7 Z729 7),Z6018,(R u7 Z729 7),(R u7 Z729 7)⟩,⟨(R u101 Z1938 101),(R Z7299 u104 104),(R u101 Z1938 101),(R u101 Z1938 101)⟩,Z2855,Z3874⟩,⟨⟨(R u84 Z1032 84),Z6455,(R u84 Z1032 84),(R u84 Z1032 84)⟩,⟨(R u44 (R Z2249 u36 36) 44),Z7459,(R u44 (R Z2249 u36 36) 44),(R u44 (R Z2249 u36 36) 44)⟩,(R u57 Z3123 57),Z4552⟩⟩,⟨⟨⟨(R u84 Z184 84),(R (R Z4867 u8 8) u36 36),(R u84 Z184 84),(R u84 Z184 84)⟩,⟨(R u94 Z1477 94),Z6791,(R u94 Z1477 94),(R u94 Z1477 94)⟩,⟨Z2451,(R Z7771 u104 104),Z2451,Z2451⟩,Z3322⟩,⟨⟨(R u74 Z593 74),(R Z5715 u36 36),(R u74 Z593 74),(R u74 Z593 74)⟩,⟨(R u101 (R u65 Z1704 65) 101),Z6972,(R u101 (R u65 Z1704 65) 101),(R u101 (R u65 Z1704 65) 101)⟩,(R u114 (R u84 Z2688 84) 114),Z3645⟩,⟨⟨(R Z776 u71 71),Z6068,(R Z776 u71 71),(R Z776 u71 71)⟩,⟨(R u101 Z1995 101),(R Z7354 u104 104),(R u101 Z1995 101),(R u101 Z1995 101)⟩,(R u57 Z2915 57),(R Z4008 u8 8)⟩,⟨⟨(R u7 Z1168 7),Z6552,(R u7 Z1168 7),(R u7 Z1168 7)⟩,⟨(R u101 Z2320 101),Z7482,(R u101 Z2320 101),(R u101 Z2320 101)⟩,(R Z3181 u30 30),(R Z4660 u56 56)⟩⟩,⟨⟨⟨(R (R u7 (R Z323 u5 5) 7) u8 8),(R Z4906 u86 86),(R (R u7 (R Z323 u5 5) 7) u8 8),(R (R u7 (R Z323 u5 5) 7) u8 8)⟩,⟨(R u27 Z1554 27),Z6846,(R u27 Z1554 27),(R u27 Z1554 27)⟩,⟨(R u121 Z2525 121),(R Z7804 u104 104),(R u121 Z2525 121),(R u121 Z2525 121)⟩,Z3385⟩,⟨⟨(R Z668 u69 69),(R Z5798 u56 56),(R Z668 u69 69),(R Z668 u69 69)⟩,⟨Z1812,Z7000,Z1812,Z1812⟩,(R u101 (R u85 Z2742 85) 101),Z3743⟩,⟨⟨Z811,Z6234,Z811,Z811⟩,⟨Z2112,(R Z7373 u104 104),Z2112,Z2112⟩,(R u57 Z2950 57),Z4164⟩,⟨⟨Z1236,(R Z6614 u104 104),Z1236,Z1236⟩,⟨Z2366,Z7656,Z2366,Z2366⟩,Z3211,(R Z4748 u8 8)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R Z4782 u8 8),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R u91 Z1383 91),Z6721,(R u91 Z1383 91),(R u91 Z1383 91)⟩,⟨Z2412,Z7686,Z2412,Z2412⟩,Z3270⟩,⟨⟨(R u74 Z489 74),Z5261,(R u74 Z489 74),(R u74 Z489 74)⟩,⟨Z1606,Z6876,Z1606,Z1606⟩,⟨Z2597,Z7841,Z2597,Z2597⟩,Z3550⟩,⟨⟨(R u94 (R u74 Z709 74) 94),Z5982,(R u94 (R u74 Z709 74) 94),(R u94 (R u74 Z709 74) 94)⟩,⟨(R u101 Z1890 101),Z7028,(R u101 Z1890 101),(R u101 Z1890 101)⟩,(R Z2830 u56 56),Z3823⟩,⟨⟨(R u91 (R u84 Z967 84) 91),(R Z6318 u104 104),(R u91 (R u84 Z967 84) 91),(R u91 (R u84 Z967 84) 91)⟩,⟨(R Z2221 u108 108),Z7433,(R Z2221 u108 108),(R Z2221 u108 108)⟩,(R u44 Z3072 44),Z4472⟩⟩,⟨⟨⟨(R u65 Z129 65),(R Z4852 u8 8),(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R u91 (R u84 Z1425 84) 91),Z6775,(R u91 (R u84 Z1425 84) 91),(R u91 (R u84 Z1425 84) 91)⟩,⟨Z2439,Z7757,Z2439,Z2439⟩,Z3303⟩,⟨⟨(R u91 Z554 91),(R (R Z5504 u56 56) u86 86),(R u91 Z554 91),(R u91 Z554 91)⟩,⟨(R u94 Z1648 94),Z6930,(R u94 Z1648 94),(R u94 Z1648 94)⟩,Z2647,Z3615⟩,⟨⟨Z747,Z6024,Z747,Z747⟩,⟨(R Z1957 u104 104),Z7304,(R Z1957 u104 104),(R Z1957 u104 104)⟩,Z2886,Z3880⟩,⟨⟨(R (R u85 (R (R Z1089 u69 69) u81 81) 85) u86 86),(R Z6464 u104 104),(R (R u85 (R (R Z1089 u69 69) u81 81) 85) u86 86),(R (R u85 (R (R Z1089 u69 69) u81 81) 85) u86 86)⟩,⟨(R u37 Z2284 37),(R Z7464 u104 104),(R u37 Z2284 37),(R u37 Z2284 37)⟩,(R u121 Z3138 121),(R Z4572 u36 36)⟩⟩,⟨⟨⟨(R Z189 u66 66),(R Z4882 u8 8),(R Z189 u66 66),(R Z189 u66 66)⟩,⟨(R u85 Z1487 85),Z6823,(R u85 Z1487 85),(R u85 Z1487 85)⟩,⟨Z2455,(R Z7775 u104 104),Z2455,Z2455⟩,Z3351⟩,⟨⟨(R Z616 u108 108),(R Z5747 u56 56),(R Z616 u108 108),(R Z616 u108 108)⟩,⟨(R (R (R Z1735 u36 36) u38 38) u50 50),Z6977,(R (R (R Z1735 u36 36) u38 38) u50 50),(R (R (R Z1735 u36 36) u38 38) u50 50)⟩,(R u84 Z2693 84),Z3661⟩,⟨⟨Z781,Z6080,Z781,Z781⟩,⟨(R (R (R Z2033 u8 8) u36 36) u38 38),Z7359,(R (R (R Z2033 u8 8) u36 36) u38 38),(R (R (R Z2033 u8 8) u36 36) u38 38)⟩,(R u121 Z2933 121),(R (R Z4035 u8 8) u56 56)⟩,⟨⟨Z1183,Z6568,Z1183,Z1183⟩,⟨Z2335,Z7487,Z2335,Z2335⟩,(R u94 Z3193 94),Z4700⟩⟩,⟨⟨⟨Z391,(R Z5013 u36 36),Z391,Z391⟩,⟨(R u27 Z1564 27),Z6851,(R u27 Z1564 27),(R u27 Z1564 27)⟩,⟨(R u114 Z2573 114),(R Z7808 u104 104),(R u114 Z2573 114),(R u114 Z2573 114)⟩,Z3441⟩,⟨⟨Z673,(R Z5832 u56 56),Z673,Z673⟩,⟨Z1817,Z7005,Z1817,Z1817⟩,Z2762,Z3750⟩,⟨⟨Z816,Z6248,Z816,Z816⟩,⟨(R u74 Z2150 74),Z7383,(R u74 Z2150 74),(R u74 Z2150 74)⟩,(R u121 (R u114 Z2974 114) 121),(R Z4216 u36 36)⟩,⟨⟨(R u84 Z1246 84),(R Z6624 u104 104),(R u84 Z1246 84),(R u84 Z1246 84)⟩,⟨Z2376,(R Z7661 u104 104),Z2376,Z2376⟩,Z3234,(R (R Z4753 u8 8) u86 86)⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u69 69) u81 81),(R (R (R Z4809 u8 8) u56 56) u86 86),(R (R (R (R u65 Z34 65) u66 66) u69 69) u81 81),(R (R (R (R u65 Z34 65) u66 66) u69 69) u81 81)⟩,⟨(R u91 Z1388 91),Z6726,(R u91 Z1388 91),(R u91 Z1388 91)⟩,⟨Z2420,Z7736,Z2420,Z2420⟩,Z3277⟩,⟨⟨(R u74 (R Z507 u66 66) 74),(R Z5294 u56 56),(R u74 (R Z507 u66 66) 74),(R u74 (R Z507 u66 66) 74)⟩,⟨(R Z1628 u30 30),Z6881,(R Z1628 u30 30),(R Z1628 u30 30)⟩,⟨Z2616,Z7846,Z2616,Z2616⟩,Z3570⟩,⟨⟨(R u94 Z713 94),(R Z5997 u104 104),(R u94 Z713 94),(R u94 Z713 94)⟩,⟨(R u101 Z1895 101),Z7032,(R u101 Z1895 101),(R u101 Z1895 101)⟩,Z2837,Z3837⟩,⟨⟨(R u84 (R u82 Z1018 82) 84),Z6336,(R u84 (R u82 Z1018 82) 84),(R u84 (R u82 Z1018 82) 84)⟩,⟨(R u44 Z2227 44),Z7448,(R u44 Z2227 44),(R u44 Z2227 44)⟩,(R Z3099 u108 108),Z4520⟩⟩,⟨⟨⟨(R (R Z163 u8 8) u36 36),(R Z4858 u8 8),(R (R Z163 u8 8) u36 36),(R (R Z163 u8 8) u36 36)⟩,⟨(R u91 (R u84 Z1429 84) 91),Z6781,(R u91 (R u84 Z1429 84) 91),(R u91 (R u84 Z1429 84) 91)⟩,⟨Z2443,Z7762,Z2443,Z2443⟩,Z3308⟩,⟨⟨Z560,(R Z5508 u86 86),Z560,Z560⟩,⟨Z1657,Z6937,Z1657,Z1657⟩,(R u114 (R u84 Z2677 84) 114),Z3632⟩,⟨⟨Z757,Z6042,Z757,Z757⟩,⟨(R u37 Z1961 37),(R Z7335 u104 104),(R u37 Z1961 37),(R u37 Z1961 37)⟩,Z2892,Z3886⟩,⟨⟨(R u85 (R (R Z1094 u69 69) u81 81) 85),Z6482,(R u85 (R (R Z1094 u69 69) u81 81) 85),(R u85 (R (R Z1094 u69 69) u81 81) 85)⟩,⟨(R u37 Z2296 37),Z7474,(R u37 Z2296 37),(R u37 Z2296 37)⟩,(R u121 Z3150 121),(R Z4588 u36 36)⟩⟩,⟨⟨⟨(R (R (R Z270 u5 5) u8 8) u38 38),(R Z4888 u8 8),(R (R (R Z270 u5 5) u8 8) u38 38),(R (R (R Z270 u5 5) u8 8) u38 38)⟩,⟨(R u94 Z1542 94),Z6827,(R u94 Z1542 94),(R u94 Z1542 94)⟩,⟨Z2477,Z7786,Z2477,Z2477⟩,Z3372⟩,⟨⟨(R Z639 u5 5),(R (R Z5764 u36 36) u56 56),(R Z639 u5 5),(R Z639 u5 5)⟩,⟨Z1765,Z6981,Z1765,Z1765⟩,(R u37 Z2708 37),Z3689⟩,⟨⟨Z793,Z6088,Z793,Z793⟩,⟨(R (R (R (R Z2037 u8 8) u36 36) u38 38) u56 56),Z7364,(R (R (R (R Z2037 u8 8) u36 36) u38 38) u56 56),(R (R (R (R Z2037 u8 8) u36 36) u38 38) u56 56)⟩,(R u121 Z2938 121),Z4080⟩,⟨⟨Z1201,Z6584,Z1201,Z1201⟩,⟨(R Z2350 u38 38),Z7647,(R Z2350 u38 38),(R Z2350 u38 38)⟩,Z3198,(R Z4720 u56 56)⟩⟩,⟨⟨⟨(R (R Z402 u71 71) u104 104),(R Z5038 u56 56),(R (R Z402 u71 71) u104 104),(R (R Z402 u71 71) u104 104)⟩,⟨(R u27 Z1571 27),(R Z6857 u104 104),(R u27 Z1571 27),(R u27 Z1571 27)⟩,⟨(R u114 Z2579 114),(R Z7812 u104 104),(R u114 Z2579 114),(R u114 Z2579 114)⟩,Z3454⟩,⟨⟨(R (R Z692 u10 10) u30 30),Z5850,(R (R Z692 u10 10) u30 30),(R (R Z692 u10 10) u30 30)⟩,⟨Z1860,(R Z7010 u104 104),Z1860,Z1860⟩,(R (R (R Z2779 u38 38) u50 50) u56 56),Z3756⟩,⟨⟨Z820,Z6260,Z820,Z820⟩,⟨(R u74 Z2162 74),Z7392,(R u74 Z2162 74),(R u74 Z2162 74)⟩,(R u121 (R u114 Z2980 114) 121),Z4244⟩,⟨⟨(R u57 (R u27 Z1267 27) 57),Z6664,(R u57 (R u27 Z1267 27) 57),(R u57 (R u27 Z1267 27) 57)⟩,⟨Z2380,(R Z7665 u104 104),Z2380,Z2380⟩,Z3247,(R Z4765 u8 8)⟩⟩⟩,⟨⟨⟨⟨Z88,(R (R (R Z4828 u8 8) u36 36) u90 90),Z88,Z88⟩,⟨(R u91 Z1392 91),Z6730,(R u91 Z1392 91),(R u91 Z1392 91)⟩,⟨Z2431,(R Z7743 u104 104),Z2431,Z2431⟩,Z3291⟩,⟨⟨(R u27 Z518 27),(R (R Z5460 u56 56) u86 86),(R u27 Z518 27),(R u27 Z518 27)⟩,⟨(R u94 Z1634 94),Z6920,(R u94 Z1634 94),(R u94 Z1634 94)⟩,Z2630,Z3577⟩,⟨⟨(R u94 Z717 94),Z6006,(R u94 Z717 94),(R u94 Z717 94)⟩,⟨(R u101 Z1901 101),Z7036,(R u101 Z1901 101),(R u101 Z1901 101)⟩,Z2845,Z3861⟩,⟨⟨(R u84 (R u82 Z1028 82) 84),Z6344,(R u84 (R u82 Z1028 82) 84),(R u84 (R u82 Z1028 82) 84)⟩,⟨(R u44 Z2235 44),Z7452,(R u44 Z2235 44),(R u44 Z2235 44)⟩,(R Z3103 u108 108),(R Z4539 u56 56)⟩⟩,⟨⟨⟨Z172,(R (R Z4863 u8 8) u36 36),Z172,Z172⟩,⟨(R (R Z1469 u21 21) u30 30),Z6787,(R (R Z1469 u21 21) u30 30),(R (R Z1469 u21 21) u30 30)⟩,⟨(R u44 Z2447 44),Z7766,(R u44 Z2447 44),(R u44 Z2447 44)⟩,Z3313⟩,⟨⟨(R u44 Z583 44),(R Z5702 u56 56),(R u44 Z583 44),(R u44 Z583 44)⟩,⟨(R u37 (R u1 Z1678 1) 37),Z6942,(R u37 (R u1 Z1678 1) 37),(R u37 (R u1 Z1678 1) 37)⟩,(R u114 Z2684 114),Z3639⟩,⟨⟨(R Z772 u71 71),Z6062,(R Z772 u71 71),(R Z772 u71 71)⟩,⟨(R u37 (R u7 Z1971 7) 37),Z7340,(R u37 (R u7 Z1971 7) 37),(R u37 (R u7 Z1971 7) 37)⟩,(R Z2908 u104 104),(R Z3984 u8 8)⟩,⟨⟨Z1155,Z6536,Z1155,Z1155⟩,⟨(R u101 Z2311 101),Z7478,(R u101 Z2311 101),(R u101 Z2311 101)⟩,Z3172,(R Z4636 u56 56)⟩⟩,⟨⟨⟨(R (R (R Z296 u66 66) u69 69) u86 86),(R (R Z4900 u8 8) u56 56),(R (R (R Z296 u66 66) u69 69) u86 86),(R (R (R Z296 u66 66) u69 69) u86 86)⟩,⟨(R u94 (R Z1550 u86 86) 94),Z6842,(R u94 (R Z1550 u86 86) 94),(R u94 (R Z1550 u86 86) 94)⟩,⟨(R (R Z2486 u104 104) u108 108),Z7791,(R (R Z2486 u104 104) u108 108),(R (R Z2486 u104 104) u108 108)⟩,Z3378⟩,⟨⟨(R Z644 u5 5),(R Z5772 u36 36),(R Z644 u5 5),(R Z644 u5 5)⟩,⟨Z1791,Z6996,Z1791,Z1791⟩,(R u101 Z2734 101),Z3694⟩,⟨⟨Z805,Z6096,Z805,Z805⟩,⟨(R u121 Z2100 121),Z7368,(R u121 Z2100 121),(R u121 Z2100 121)⟩,(R u121 Z2943 121),(R Z4108 u56 56)⟩,⟨⟨(R u84 Z1232 84),(R Z6609 u104 104),(R u84 Z1232 84),(R u84 Z1232 84)⟩,⟨(R Z2355 u38 38),Z7651,(R Z2355 u38 38),(R Z2355 u38 38)⟩,(R u94 Z3202 94),(R Z4734 u8 8)⟩⟩,⟨⟨⟨Z406,(R Z5111 u56 56),Z406,Z406⟩,⟨(R u91 Z1585 91),(R Z6861 u104 104),(R u91 Z1585 91),(R u91 Z1585 91)⟩,⟨(R u114 (R u82 Z2583 82) 114),(R Z7817 u104 104),(R u114 (R u82 Z2583 82) 114),(R u114 (R u82 Z2583 82) 114)⟩,Z3469⟩,⟨⟨(R u94 Z700 94),Z5953,(R u94 Z700 94),(R u94 Z700 94)⟩,⟨(R Z1868 u108 108),(R Z7014 u104 104),(R Z1868 u108 108),(R Z1868 u108 108)⟩,(R u114 Z2796 114),Z3789⟩,⟨⟨Z824,Z6272,Z824,Z824⟩,⟨(R u44 Z2171 44),Z7424,(R u44 Z2171 44),(R u44 Z2171 44)⟩,(R u57 (R u27 Z3015 27) 57),Z4380⟩,⟨⟨(R (R Z1330 u10 10) u30 30),Z6688,(R (R Z1330 u10 10) u30 30),(R (R Z1330 u10 10) u30 30)⟩,⟨Z2389,Z7675,Z2389,Z2389⟩,Z3259,(R Z4770 u8 8)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),(R Z4777 u8 8),(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R u91 Z1380 91),Z6715,(R u91 Z1380 91),(R u91 Z1380 91)⟩,⟨Z2403,Z7681,Z2403,Z2403⟩,Z3265⟩,⟨⟨(R u65 Z447 65),(R Z5187 u56 56),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R u91 Z1596 91),Z6872,(R u91 Z1596 91),(R u91 Z1596 91)⟩,⟨(R u114 Z2588 114),Z7837,(R u114 Z2588 114),(R u114 Z2588 114)⟩,Z3538⟩,⟨⟨(R u94 Z705 94),Z5968,(R u94 Z705 94),(R u94 Z705 94)⟩,⟨(R u37 Z1885 37),Z7025,(R u37 Z1885 37),(R u37 Z1885 37)⟩,Z2824,Z3816⟩,⟨⟨Z829,Z6310,Z829,Z829⟩,⟨(R Z2217 u108 108),Z7430,(R Z2217 u108 108),(R Z2217 u108 108)⟩,Z3052,Z4416⟩⟩,⟨⟨⟨(R u65 Z116 65),(R Z4842 u8 8),(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R u27 Z1400 27),(R Z6771 u104 104),(R u27 Z1400 27),(R u27 Z1400 27)⟩,⟨(R u44 Z2436 44),Z7754,(R u44 Z2436 44),(R u44 Z2436 44)⟩,Z3299⟩,⟨⟨(R u91 Z546 91),(R (R Z5484 u56 56) u86 86),(R u91 Z546 91),(R u91 Z546 91)⟩,⟨(R u94 Z1645 94),Z6927,(R u94 Z1645 94),(R u94 Z1645 94)⟩,Z2644,Z3596⟩,⟨⟨(R u7 Z732 7),Z6020,(R u7 Z732 7),(R u7 Z732 7)⟩,⟨(R u101 Z1939 101),Z7301,(R u101 Z1939 101),(R u101 Z1939 101)⟩,Z2856,Z3875⟩,⟨⟨(R u84 Z1034 84),Z6456,(R u84 Z1034 84),(R u84 Z1034 84)⟩,⟨Z2276,Z7460,Z2276,Z2276⟩,(R u121 Z3132 121),(R Z4556 u36 36)⟩⟩,⟨⟨⟨Z185,(R (R Z4872 u8 8) u56 56),Z185,Z185⟩,⟨(R u94 (R u85 Z1481 85) 94),Z6819,(R u94 (R u85 Z1481 85) 94),(R u94 (R u85 Z1481 85) 94)⟩,⟨(R u44 Z2452 44),(R Z7772 u104 104),(R u44 Z2452 44),(R u44 Z2452 44)⟩,Z3326⟩,⟨⟨(R u74 Z602 74),(R Z5716 u36 36),(R u74 Z602 74),(R u74 Z602 74)⟩,⟨Z1712,Z6973,Z1712,Z1712⟩,Z2690,Z3647⟩,⟨⟨Z777,(R Z6070 u104 104),Z777,Z777⟩,⟨(R u101 Z1996 101),Z7356,(R u101 Z1996 101),(R u101 Z1996 101)⟩,(R u57 Z2929 57),(R (R Z4012 u8 8) u36 36)⟩,⟨⟨(R Z1170 u21 21),Z6558,(R Z1170 u21 21),(R Z1170 u21 21)⟩,⟨(R u101 Z2322 101),Z7483,(R u101 Z2322 101),(R u101 Z2322 101)⟩,Z3187,Z4664⟩⟩,⟨⟨⟨(R (R u7 (R Z324 u5 5) 7) u8 8),(R Z4917 u56 56),(R (R u7 (R Z324 u5 5) 7) u8 8),(R (R u7 (R Z324 u5 5) 7) u8 8)⟩,⟨(R u27 Z1558 27),Z6847,(R u27 Z1558 27),(R u27 Z1558 27)⟩,⟨(R u114 Z2568 114),(R Z7805 u104 104),(R u114 Z2568 114),(R u114 Z2568 114)⟩,Z3386⟩,⟨⟨(R Z669 u69 69),(R Z5811 u56 56),(R Z669 u69 69),(R Z669 u69 69)⟩,⟨Z1813,(R Z7001 u104 104),Z1813,Z1813⟩,(R u101 (R u85 Z2745 85) 101),Z3746⟩,⟨⟨Z812,Z6235,Z812,Z812⟩,⟨Z2117,(R Z7374 u104 104),Z2117,Z2117⟩,(R u57 Z2952 57),(R Z4175 u56 56)⟩,⟨⟨Z1237,(R Z6616 u104 104),Z1237,Z1237⟩,⟨Z2367,Z7657,Z2367,Z2367⟩,Z3219,(R Z4749 u8 8)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z4783 u8 8),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u91 Z1384 91),Z6722,(R u91 Z1384 91),(R u91 Z1384 91)⟩,⟨Z2414,Z7687,Z2414,Z2414⟩,Z3271⟩,⟨⟨(R u74 Z492 74),(R Z5269 u36 36),(R u74 Z492 74),(R u74 Z492 74)⟩,⟨Z1614,Z6878,Z1614,Z1614⟩,⟨Z2600,Z7842,Z2600,Z2600⟩,Z3563⟩,⟨⟨(R u74 Z710 74),Z5984,(R u74 Z710 74),(R u74 Z710 74)⟩,⟨(R u101 Z1891 101),Z7029,(R u101 Z1891 101),(R u101 Z1891 101)⟩,(R Z2831 u56 56),Z3824⟩,⟨⟨(R u91 (R u84 Z971 84) 91),(R Z6320 u104 104),(R u91 (R u84 Z971 84) 91),(R u91 (R u84 Z971 84) 91)⟩,⟨Z2222,Z7444,Z2222,Z2222⟩,Z3074,Z4488⟩⟩,⟨⟨⟨(R u65 Z130 65),(R (R Z4855 u8 8) u56 56),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R u91 Z1426 91),Z6776,(R u91 Z1426 91),(R u91 Z1426 91)⟩,⟨(R u44 Z2440 44),Z7758,(R u44 Z2440 44),(R u44 Z2440 44)⟩,Z3304⟩,⟨⟨(R u91 Z555 91),(R (R Z5505 u56 56) u86 86),(R u91 Z555 91),(R u91 Z555 91)⟩,⟨Z1649,Z6931,Z1649,Z1649⟩,(R (R (R Z2668 u36 36) u50 50) u56 56),Z3616⟩,⟨⟨Z751,Z6026,Z751,Z751⟩,⟨Z1958,Z7305,Z1958,Z1958⟩,Z2887,Z3881⟩,⟨⟨(R (R u85 (R (R Z1091 u69 69) u81 81) 85) u86 86),Z6470,(R (R u85 (R (R Z1091 u69 69) u81 81) 85) u86 86),(R (R u85 (R (R Z1091 u69 69) u81 81) 85) u86 86)⟩,⟨(R u37 Z2285 37),(R Z7465 u104 104),(R u37 Z2285 37),(R u37 Z2285 37)⟩,(R u121 Z3142 121),(R (R Z4576 u36 36) u56 56)⟩⟩,⟨⟨⟨Z247,(R (R Z4885 u8 8) u56 56),Z247,Z247⟩,⟨(R u94 Z1529 94),Z6824,(R u94 Z1529 94),(R u94 Z1529 94)⟩,⟨Z2464,Z7782,Z2464,Z2464⟩,Z3352⟩,⟨⟨Z618,(R Z5748 u56 56),Z618,Z618⟩,⟨(R (R Z1737 u38 38) u50 50),Z6978,(R (R Z1737 u38 38) u50 50),(R (R Z1737 u38 38) u50 50)⟩,Z2700,Z3663⟩,⟨⟨Z784,Z6082,Z784,Z784⟩,⟨(R (R (R (R Z2034 u8 8) u36 36) u38 38) u56 56),Z7360,(R (R (R (R Z2034 u8 8) u36 36) u38 38) u56 56),(R (R (R (R Z2034 u8 8) u36 36) u38 38) u56 56)⟩,(R u121 Z2934 121),(R (R Z4036 u8 8) u56 56)⟩,⟨⟨(R u85 Z1187 85),(R Z6570 u104 104),(R u85 Z1187 85),(R u85 Z1187 85)⟩,⟨Z2339,Z7643,Z2339,Z2339⟩,(R u94 Z3194 94),Z4704⟩⟩,⟨⟨⟨Z393,(R Z5014 u36 36),Z393,Z393⟩,⟨(R u27 Z1565 27),Z6853,(R u27 Z1565 27),(R u27 Z1565 27)⟩,⟨(R u114 (R u82 Z2574 82) 114),(R Z7809 u104 104),(R u114 (R u82 Z2574 82) 114),(R u114 (R u82 Z2574 82) 114)⟩,Z3443⟩,⟨⟨Z675,(R Z5847 u56 56),Z675,Z675⟩,⟨Z1847,Z7006,Z1847,Z1847⟩,(R (R (R Z2774 u38 38) u50 50) u56 56),Z3752⟩,⟨⟨Z817,Z6254,Z817,Z817⟩,⟨(R u74 Z2152 74),Z7385,(R u74 Z2152 74),(R u74 Z2152 74)⟩,(R u121 Z2975 121),Z4224⟩,⟨⟨Z1247,(R Z6626 u104 104),Z1247,Z1247⟩,⟨Z2377,(R Z7662 u104 104),Z2377,Z2377⟩,Z3237,(R (R Z4755 u8 8) u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),(R Z4815 u8 8),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u91 Z1389 91),Z6727,(R u91 Z1389 91),(R u91 Z1389 91)⟩,⟨Z2427,Z7738,Z2427,Z2427⟩,Z3280⟩,⟨⟨(R (R u74 (R Z509 u66 66) 74) u90 90),Z5295,(R (R u74 (R Z509 u66 66) 74) u90 90),(R (R u74 (R Z509 u66 66) 74) u90 90)⟩,⟨(R Z1629 u30 30),Z6882,(R Z1629 u30 30),(R Z1629 u30 30)⟩,⟨Z2621,Z7847,Z2621,Z2621⟩,Z3572⟩,⟨⟨(R u94 (R u74 Z714 74) 94),(R Z5998 u104 104),(R u94 (R u74 Z714 74) 94),(R u94 (R u74 Z714 74) 94)⟩,⟨(R u101 Z1896 101),Z7033,(R u101 Z1896 101),(R u101 Z1896 101)⟩,Z2840,Z3841⟩,⟨⟨(R u84 Z1021 84),Z6338,(R u84 Z1021 84),(R u84 Z1021 84)⟩,⟨(R u44 Z2229 44),Z7449,(R u44 Z2229 44),(R u44 Z2229 44)⟩,Z3100,Z4524⟩⟩,⟨⟨⟨(R (R (R Z164 u8 8) u20 20) u36 36),(R (R Z4859 u8 8) u36 36),(R (R (R Z164 u8 8) u20 20) u36 36),(R (R (R Z164 u8 8) u20 20) u36 36)⟩,⟨(R u91 Z1430 91),Z6783,(R u91 Z1430 91),(R u91 Z1430 91)⟩,⟨Z2444,Z7763,Z2444,Z2444⟩,Z3310⟩,⟨⟨Z565,Z5529,Z565,Z565⟩,⟨(R u37 (R u1 Z1666 1) 37),(R Z6938 u104 104),(R u37 (R u1 Z1666 1) 37),(R u37 (R u1 Z1666 1) 37)⟩,(R u84 Z2680 84),Z3633⟩,⟨⟨Z760,Z6044,Z760,Z760⟩,⟨(R u37 (R u7 Z1962 7) 37),Z7337,(R u37 (R u7 Z1962 7) 37),(R u37 (R u7 Z1962 7) 37)⟩,Z2894,Z3891⟩,⟨⟨Z1111,Z6484,Z1111,Z1111⟩,⟨(R u101 Z2304 101),Z7475,(R u101 Z2304 101),(R u101 Z2304 101)⟩,Z3155,Z4592⟩⟩,⟨⟨⟨(R (R (R Z271 u5 5) u8 8) u38 38),(R (R Z4894 u8 8) u56 56),(R (R (R Z271 u5 5) u8 8) u38 38),(R (R (R Z271 u5 5) u8 8) u38 38)⟩,⟨(R u94 (R (R Z1547 u86 86) u90 90) 94),Z6828,(R u94 (R (R Z1547 u86 86) u90 90) 94),(R u94 (R (R Z1547 u86 86) u90 90) 94)⟩,⟨(R (R Z2482 u104 104) u108 108),Z7788,(R (R Z2482 u104 104) u108 108),(R (R Z2482 u104 104) u108 108)⟩,Z3373⟩,⟨⟨(R Z640 u5 5),(R Z5765 u36 36),(R Z640 u5 5),(R Z640 u5 5)⟩,⟨(R Z1786 u36 36),Z6992,(R Z1786 u36 36),(R Z1786 u36 36)⟩,(R Z2722 u21 21),Z3690⟩,⟨⟨Z796,Z6090,Z796,Z796⟩,⟨(R u57 Z2076 57),Z7365,(R u57 Z2076 57),(R u57 Z2076 57)⟩,(R u121 Z2940 121),(R Z4084 u36 36)⟩,⟨⟨Z1203,Z6592,Z1203,Z1203⟩,⟨(R Z2351 u38 38),Z7648,(R Z2351 u38 38),(R Z2351 u38 38)⟩,(R u94 Z3199 94),Z4724⟩⟩,⟨⟨⟨(R (R Z403 u71 71) u104 104),(R Z5051 u56 56),(R (R Z403 u71 71) u104 104),(R (R Z403 u71 71) u104 104)⟩,⟨(R u27 Z1572 27),(R Z6858 u104 104),(R u27 Z1572 27),(R u27 Z1572 27)⟩,⟨(R u114 (R u82 Z2580 82) 114),(R Z7814 u104 104),(R u114 (R u82 Z2580 82) 114),(R u114 (R u82 Z2580 82) 114)⟩,Z3456⟩,⟨⟨(R (R Z694 u10 10) u30 30),(R Z5869 u56 56),(R (R Z694 u10 10) u30 30),(R (R Z694 u10 10) u30 30)⟩,⟨(R (R Z1865 u104 104) u108 108),(R Z7011 u104 104),(R (R Z1865 u104 104) u108 108),(R (R Z1865 u104 104) u108 108)⟩,(R u114 Z2784 114),Z3757⟩,⟨⟨Z821,(R Z6262 u104 104),Z821,Z821⟩,⟨(R u74 Z2163 74),Z7393,(R u74 Z2163 74),(R u74 Z2163 74)⟩,(R u57 (R u27 Z3003 27) 57),(R (R Z4332 u36 36) u86 86)⟩,⟨⟨(R u121 (R u91 Z1293 91) 121),Z6668,(R u121 (R u91 Z1293 91) 121),(R u121 (R u91 Z1293 91) 121)⟩,⟨Z2381,(R Z7666 u104 104),Z2381,Z2381⟩,Z3251,(R Z4766 u8 8)⟩⟩⟩,⟨⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R (R Z4831 u8 8) u90 90),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R u91 Z1393 91),Z6764,(R u91 Z1393 91),(R u91 Z1393 91)⟩,⟨Z2432,(R Z7744 u104 104),Z2432,Z2432⟩,Z3294⟩,⟨⟨(R u27 Z522 27),(R Z5461 u86 86),(R u27 Z522 27),(R u27 Z522 27)⟩,⟨(R u94 Z1635 94),Z6922,(R u94 Z1635 94),(R u94 Z1635 94)⟩,Z2632,Z3589⟩,⟨⟨Z724,Z6008,Z724,Z724⟩,⟨(R u101 (R Z1904 u69 69) 101),Z7295,(R u101 (R Z1904 u69 69) 101),(R u101 (R Z1904 u69 69) 101)⟩,Z2850,Z3866⟩,⟨⟨(R u84 (R u82 Z1029 82) 84),Z6346,(R u84 (R u82 Z1029 82) 84),(R u84 (R u82 Z1029 82) 84)⟩,⟨(R u44 Z2236 44),(R Z7453 u104 104),(R u44 Z2236 44),(R u44 Z2236 44)⟩,(R u57 Z3106 57),(R Z4540 u56 56)⟩⟩,⟨⟨⟨(R u84 Z173 84),(R (R (R Z4864 u8 8) u36 36) u56 56),(R u84 Z173 84),(R u84 Z173 84)⟩,⟨(R Z1470 u30 30),Z6788,(R Z1470 u30 30),(R Z1470 u30 30)⟩,⟨(R u44 Z2448 44),Z7767,(R u44 Z2448 44),(R u44 Z2448 44)⟩,Z3314⟩,⟨⟨(R u44 Z584 44),(R Z5710 u36 36),(R u44 Z584 44),(R u44 Z584 44)⟩,⟨(R u101 (R u65 Z1692 65) 101),Z6943,(R u101 (R u65 Z1692 65) 101),(R u101 (R u65 Z1692 65) 101)⟩,(R u114 Z2685 114),Z3641⟩,⟨⟨Z773,Z6064,Z773,Z773⟩,⟨(R u37 Z1972 37),Z7341,(R u37 Z1972 37),(R u37 Z1972 37)⟩,(R Z2909 u104 104),(R (R Z3992 u8 8) u86 86)⟩,⟨⟨(R u7 Z1156 7),(R Z6538 u104 104),(R u7 Z1156 7),(R u7 Z1156 7)⟩,⟨(R u101 Z2313 101),Z7479,(R u101 Z2313 101),(R u101 Z2313 101)⟩,Z3175,Z4640⟩⟩,⟨⟨⟨(R (R (R Z298 u66 66) u69 69) u86 86),(R Z4901 u8 8),(R (R (R Z298 u66 66) u69 69) u86 86),(R (R (R Z298 u66 66) u69 69) u86 86)⟩,⟨(R u94 (R (R Z1551 u86 86) u90 90) 94),Z6843,(R u94 (R (R Z1551 u86 86) u90 90) 94),(R u94 (R (R Z1551 u86 86) u90 90) 94)⟩,⟨(R (R Z2487 u104 104) u108 108),Z7794,(R (R Z2487 u104 104) u108 108),(R (R Z2487 u104 104) u108 108)⟩,Z3380⟩,⟨⟨Z647,(R (R Z5779 u36 36) u56 56),Z647,Z647⟩,⟨Z1799,Z6997,Z1799,Z1799⟩,(R u101 (R u85 Z2736 85) 101),Z3696⟩,⟨⟨Z807,Z6098,Z807,Z807⟩,⟨(R u121 Z2102 121),Z7369,(R u121 Z2102 121),(R u121 Z2102 121)⟩,(R u121 Z2944 121),Z4112⟩,⟨⟨(R u84 Z1233 84),(R Z6610 u104 104),(R u84 Z1233 84),(R u84 Z1233 84)⟩,⟨Z2356,(R Z7652 u104 104),Z2356,Z2356⟩,(R u94 Z3203 94),(R Z4740 u8 8)⟩⟩,⟨⟨⟨(R u74 (R u65 Z434 65) 74),(R (R Z5153 u36 36) u56 56),(R u74 (R u65 Z434 65) 74),(R u74 (R u65 Z434 65) 74)⟩,⟨(R u91 Z1586 91),(R Z6862 u104 104),(R u91 Z1586 91),(R u91 Z1586 91)⟩,⟨(R u114 Z2584 114),Z7833,(R u114 Z2584 114),(R u114 Z2584 114)⟩,Z3470⟩,⟨⟨Z701,Z5954,Z701,Z701⟩,⟨(R (R Z1869 u104 104) u108 108),(R Z7015 u104 104),(R (R Z1869 u104 104) u108 108),(R (R Z1869 u104 104) u108 108)⟩,(R Z2803 u86 86),Z3799⟩,⟨⟨Z825,Z6282,Z825,Z825⟩,⟨(R u44 Z2175 44),Z7425,(R u44 Z2175 44),(R u44 Z2175 44)⟩,(R u121 (R u91 Z3029 91) 121),(R Z4384 u36 36)⟩,⟨⟨(R u27 Z1363 27),Z6692,(R u27 Z1363 27),(R u27 Z1363 27)⟩,⟨Z2392,Z7676,Z2392,Z2392⟩,Z3260,(R Z4773 u8 8)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p27615 ok27615)
