import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H3_R1_H4_R1_H1_R1_H4_R1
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
private def s29796 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 1144008873016803372) (lf 57349) (lf 57349)) (node (lf 131404458762415) (lf 1062947930162167856) (lf 131404458762415) (lf 131404458762415)) (node (lf 6241869907) (lf 8707746011679214305340) (lf 6241869907) (lf 6241869907)) (lf 2039929)) (node (node (lf 14295474323) (lf 9150395794262824747036) (lf 14295474323) (lf 14295474323)) (node (lf 8120639541) (lf 6493884492663606050824) (lf 8120639541) (lf 8120639541)) (node (lf 1843297) (lf 8781695135152958406748) (lf 1843297) (lf 1843297)) (lf 141304358887615)) (node (node (lf 12684861581) (lf 9372062976718496792620) (lf 12684861581) (lf 12684861581)) (node (lf 9298023808193998979228) (lf 7231817308207136849932) (lf 9298023808193998979228) (lf 9298023808193998979228)) (lf 57731273498665) (lf 3244337)) (node (node (lf 125356406571170) (lf 630578718045208584) (lf 125356406571170) (lf 125356406571170)) (node (lf 876611) (lf 8191201130125690634266) (lf 876611) (lf 876611)) (lf 132507192090799) (lf 3342701))) (node (node (node (lf 1543577607) (lf 1135012668878323776) (lf 1543577607) (lf 1543577607)) (node (lf 106114751783081) (lf 1153024870713393212) (lf 106114751783081) (lf 106114751783081)) (node (lf 1810525) (lf 8781650081564498575420) (lf 1810525) (lf 1810525)) (lf 16980599019)) (node (node (lf 14429659287) (lf 1135039057962696732) (lf 14429659287) (lf 14429659287)) (node (lf 1531963) (lf 8559982879317617229832) (lf 1531963) (lf 1531963)) (lf 6913040483) (lf 70926889590881)) (node (node (lf 1826975) (lf 1144046258828066868) (lf 1826975) (lf 1826975)) (node (lf 17114325167) (lf 9445525676248111906828) (lf 17114325167) (lf 17114325167)) (lf 9150666052578913616040) (lf 3375425)) (node (node (lf 15637749927) (lf 1044933528968298504) (lf 15637749927) (lf 15637749927)) (node (lf 7449862223) (lf 1153006175592775706) (lf 7449862223) (lf 7449862223)) (lf 141303419347177) (lf 3187075))) (node (node (node (lf 147337511018500) (lf 139654084034686) (lf 147337511018500) (lf 147337511018500)) (node (lf 483379) (lf 120952453726259) (lf 483379) (lf 483379)) (node (lf 139103322218709) (lf 8781641078763290329156) (lf 139103322218709) (lf 139103322218709)) (lf 68727329366109)) (node (node (lf 32437673631771) (lf 1080987067146305576) (lf 32437673631771) (lf 32437673631771)) (node (lf 35738222026781) (lf 8560136001704948105224) (lf 35738222026781) (lf 35738222026781)) (lf 130307766132963) (lf 9482770504547611443392)) (node (node (lf 15101075615) (lf 9298167925027583557696) (lf 15101075615) (lf 15101075615)) (node (lf 12953526449) (lf 990868890010124300) (lf 12953526449) (lf 12953526449)) (lf 59930565189677) (lf 3293515)) (node (node (lf 1342104577880981538) (lf 1112510063635562508) (lf 1342104577880981538) (lf 1342104577880981538)) (node (lf 1744981) (lf 8117414165925346115632) (lf 1744981) (lf 1744981)) (lf 2007219) (lf 131952938606636))) (node (node (node (lf 11879456909) (lf 1080987066072563736) (lf 11879456909) (lf 11879456909)) (node (lf 1515699) (lf 999920075568562268) (lf 1515699) (lf 1515699)) (node (lf 105785658228184424664186958) (lf 1153042459476590672) (lf 105785658228184424664186958) (lf 105785658228184424664186958)) (lf 139104127525053)) (node (node (lf 51131384569883) (lf 9150449846254446313516) (lf 51131384569883) (lf 51131384569883)) (node (lf 68723570745373) (lf 8191345235418162102280) (lf 68723570745373) (lf 68723570745373)) (lf 9003074085041039229124) (lf 3162395)) (node (node (lf 319523) (lf 9150593984532266614870) (lf 319523) (lf 319523)) (node (lf 125358554284229) (lf 8781695091172493295628) (lf 125358554284229) (lf 125358554284229)) (lf 139104127590573) (lf 3277151)) (node (node (lf 11879686285) (lf 135800021450778) (lf 11879686285) (lf 11879686285)) (node (lf 1108007568553951382) (lf 1153018270220681264) (lf 1108007568553951382) (lf 1108007568553951382)) (lf 16712114405) (lf 1134992877669023772)))) (node (node (node (node (lf 155655) (lf 131953476108340) (lf 155655) (lf 155655)) (node (lf 1071961176731410598) (lf 1153057306105086000) (lf 1071961176731410598) (lf 1071961176731410598)) (node (lf 6376087579) (lf 999902477678149692) (lf 6376087579) (lf 6376087579)) (lf 136905641238713)) (node (node (lf 14295670937) (lf 9150422815860589019164) (lf 14295670937) (lf 14295670937)) (node (lf 3825541145) (lf 8117197971152999383048) (lf 3825541145) (lf 3825541145)) (node (lf 6510338129) (lf 9445804943405474496604) (lf 6510338129) (lf 6510338129)) (lf 9445881521099734106334)) (node (node (lf 14832345229) (lf 1080987067548958766) (lf 14832345229) (lf 14832345229)) (node (lf 8523358271) (lf 8559982881516640485388) (lf 8523358271) (lf 8523358271)) (lf 132506789404901) (lf 3391797)) (node (node (lf 11745435815) (lf 806229004821676040) (lf 11745435815) (lf 11745435815)) (node (lf 1925325) (lf 9445579727140221845530) (lf 1925325) (lf 1925325)) (lf 131407411994799) (lf 3285391))) (node (node (node (lf 1188963496369373188) (lf 136352864796792) (lf 1188963496369373188) (lf 1188963496369373188)) (node (lf 106114751766697) (lf 107760126132292) (lf 106114751766697) (lf 106114751766697)) (node (lf 68725987057749) (lf 8781713131959281877052) (lf 68725987057749) (lf 68725987057749)) (lf 17114816731)) (node (node (lf 963857191877664914) (lf 9372080982320913285148) (lf 963857191877664914) (lf 963857191877664914)) (node (lf 94905178124558541550665754) (lf 6936768480020026228744) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (lf 15772459235) (lf 14167680482238421467232)) (node (node (lf 14966579355) (lf 131954818629690) (lf 14966579355) (lf 14966579355)) (node (lf 11806208975238779568176) (lf 8191201122429109239820) (lf 11806208975238779568176) (lf 11806208975238779568176)) (lf 7449960547) (lf 3522881)) (node (node (lf 12416589993) (lf 806241099718197260) (lf 12416589993) (lf 12416589993)) (node (lf 184724396580942) (lf 8781641055673546145818) (lf 184724396580942) (lf 184724396580942)) (lf 1153054011731837160) (lf 3416479))) (node (node (node (lf 112160656195725) (lf 6346382606463792283672) (lf 112160656195725) (lf 112160656195725)) (node (lf 1466531) (lf 122057803939920) (lf 1466531) (lf 1466531)) (node (lf 9298167940976811344076) (lf 8781650085962545086532) (lf 9298167940976811344076) (lf 9298167940976811344076)) (lf 141304224768237)) (node (node (lf 10404368998033204142098) (lf 1135039058768003112) (lf 10404368998033204142098) (lf 10404368998033204142098)) (node (lf 68723570860085) (lf 882780299124572168) (lf 68723570860085) (lf 68723570860085)) (lf 15906676963) (lf 3318163)) (node (node (lf 12953297041) (lf 1144046259633373248) (lf 12953297041) (lf 12953297041)) (node (lf 565315) (lf 1071933684510752780) (lf 565315) (lf 565315)) (lf 13429788191944845590572) (lf 3244369)) (node (node (lf 1417261) (lf 1044912086343639052) (lf 1417261) (lf 1417261)) (node (lf 121510330785989) (lf 9445579739234849751088) (lf 121510330785989) (lf 121510330785989)) (lf 2056403) (lf 131956428505155))) (node (node (node (lf 9731940489) (lf 6420178592157042720796) (lf 9731940489) (lf 9731940489)) (node (lf 2023609) (lf 1112518865097424988) (lf 2023609) (lf 2023609)) (node (lf 123710025195735) (lf 1153043558988234832) (lf 123710025195735) (lf 123710025195735)) (lf 9445872513899808129212)) (node (node (lf 1286299) (lf 7896161321232462676012) (lf 1286299) (lf 1286299)) (node (lf 103916399599773) (lf 9445723832432693313544) (lf 103916399599773) (lf 103916399599773)) (lf 13208400242012188368934) (lf 3326235)) (node (node (lf 11611218083) (lf 1144046261780856928) (lf 11611218083) (lf 11611218083)) (node (lf 1753288) (lf 9445804899425009385484) (lf 1753288) (lf 1753288)) (lf 9298240007368016167084) (lf 3391845)) (node (node (lf 130304007577741) (lf 999897533902471194) (lf 130304007577741) (lf 130304007577741)) (node (lf 8120967255) (lf 9445723854422925869104) (lf 8120967255) (lf 8120967255)) (lf 16980549845) (lf 1008898685172187176)))) (node (node (node (node (lf 548883) (lf 131953878761530) (lf 548883) (lf 548883)) (node (lf 35737416622121) (lf 135802303152188) (lf 35737416622121) (lf 35737416622121)) (node (lf 16846135515) (lf 1153024867290447932) (lf 16846135515) (lf 16846135515)) (lf 1153058410315284664)) (node (node (lf 116560313385106) (lf 9298023790048298139676) (lf 116560313385106) (lf 116560313385106)) (node (lf 12416622745) (lf 8781280757807751200776) (lf 12416622745) (lf 12416622745)) (node (lf 8657838173) (lf 9445795937305731367006) (lf 8657838173) (lf 8657838173)) (lf 9408965512754617893054)) (node (node (lf 1288081174635470870) (lf 1080966177230372916) (lf 1288081174635470870) (lf 1288081174635470870)) (node (lf 8523341855) (lf 6936768482219049484300) (lf 8523341855) (lf 8523341855)) (lf 136905372803301) (lf 3424567)) (node (node (lf 15503581351) (lf 882803942382665736) (lf 15503581351) (lf 15503581351)) (node (lf 15906480325) (lf 8707745992987516633114) (lf 15906480325) (lf 15906480325)) (lf 1080995317913796782) (lf 3359091))) (node (node (node (lf 110512261177481) (lf 131956428898400) (lf 110512261177481) (lf 110512261177481)) (node (lf 132503030800529) (lf 999906877402497092) (lf 132503030800529) (lf 132503030800529)) (node (lf 12839366271999406669852) (lf 999906875724660804) (lf 12839366271999406669852) (lf 12839366271999406669852)) (lf 9372081034554964132026)) (node (node (lf 1253527) (lf 1135039058096914462) (lf 1253527) (lf 1253527)) (node (lf 855787295844221082) (lf 8191147077034557440008) (lf 855787295844221082) (lf 855787295844221082)) (lf 1876069) (lf 141304359002337)) (node (node (lf 10671595665) (lf 1117024661466447930) (lf 10671595665) (lf 10671595665)) (node (lf 12953575613) (lf 9445579719443640451084) (lf 12953575613) (lf 12953575613)) (lf 16040960235) (lf 3227973)) (node (node (lf 15637881001) (lf 1112496869495832588) (lf 15637881001) (lf 15637881001)) (node (lf 6107603027) (lf 9445732849527552720922) (lf 6107603027) (lf 6107603027)) (lf 1153054011597586608) (lf 3408255))) (node (node (node (lf 11745353873) (lf 9150359763266782461976) (lf 11745353873) (lf 11745353873)) (node (lf 12685090997) (lf 129749620490291) (lf 12685090997) (lf 12685090997)) (node (lf 9298154428528259072156) (lf 9445777908613570691140) (lf 9298154428528259072156) (lf 9298154428528259072156)) (lf 141304224719069)) (node (node (lf 102815008792731) (lf 7084360466799689891884) (lf 102815008792731) (lf 102815008792731)) (node (lf 35738221977645) (lf 8781532959386884407304) (lf 35738221977645) (lf 35738221977645)) (lf 15906709733) (lf 3227913)) (node (node (lf 15100747921) (lf 1117015866312949856) (lf 15100747921) (lf 15100747921)) (node (lf 1459221260487139394) (lf 8707854071681992327180) (lf 1459221260487139394) (lf 1459221260487139394)) (lf 139104127639725) (lf 3227993)) (node (node (lf 4094009357) (lf 1062947927746248716) (lf 4094009357) (lf 4094009357)) (node (lf 14832804037) (lf 8707746005082144538672) (lf 14832804037) (lf 14832804037)) (lf 1728691) (lf 131951597060120))) (node (node (node (lf 1812127763) (lf 7084324429206577840156) (lf 1812127763) (lf 1812127763)) (node (lf 1564839) (lf 1062971565098647603) (lf 1564839) (lf 1564839)) (node (lf 122610245099679) (lf 1071986461069115472) (lf 122610245099679) (lf 122610245099679)) (lf 70927023824991)) (node (node (lf 10537361549) (lf 1080987067414741036) (lf 10537361549) (lf 10537361549)) (node (lf 139101174472861) (lf 9445732839631948070920) (lf 139101174472861) (lf 139101174472861)) (lf 16040927463) (lf 3162411)) (node (node (lf 15369412771) (lf 1080990369707769956) (lf 15369412771) (lf 15369412771)) (node (lf 13490495625) (lf 8117360110635189665818) (lf 13490495625) (lf 13490495625)) (lf 9298240007367613317292) (lf 3457383)) (node (node (lf 1062952877965025420) (lf 846775148047990832) (lf 1062952877965025420) (lf 1062952877965025420)) (node (lf 6510256153) (lf 9445732861622180626480) (lf 6510256153) (lf 6510256153)) (lf 9298276040562678857908) (lf 1144006673993547816)))) (node (node (node (node (lf 1327250) (lf 109964048859200) (lf 1327250) (lf 1327250)) (node (lf 1369129474381430824) (lf 999902479355985980) (lf 1369129474381430824) (lf 1369129474381430824)) (node (lf 14967070875) (lf 8781641074365243818044) (lf 14967070875) (lf 14967070875)) (lf 8389615675)) (node (node (lf 2080579607) (lf 9298167905236374257692) (lf 2080579607) (lf 2080579607)) (node (lf 12416524441) (lf 7231817306008113594376) (lf 12416524441) (lf 12416524441)) (lf 15101321437) (lf 70927023841345)) (node (node (lf 14966579355) (lf 9298023803242437673012) (lf 14966579355) (lf 14966579355)) (node (lf 12819325103) (lf 8191147079233580695564) (lf 12819325103) (lf 12819325103)) (lf 136905372803241) (lf 3440955)) (node (node (lf 31339370061833) (lf 990890333439754248) (lf 31339370061833) (lf 31339370061833)) (node (lf 15906480269) (lf 999883785980477466) (lf 15906480269) (lf 15906480269)) (lf 141303419363565) (lf 3252619))) (node (node (node (lf 109962438312073) (lf 131956697333860) (lf 109962438312073) (lf 109962438312073)) (node (lf 8855301943827497320592) (lf 1071964471440556100) (lf 8855301943827497320592) (lf 8855301943827497320592)) (node (lf 139103322218715) (lf 1153029265336959044) (lf 139103322218715) (lf 139103322218715)) (lf 70926889558125)) (node (node (lf 1515673) (lf 8265006128515753967656) (lf 1515673) (lf 1515673)) (node (lf 1126004372998078618) (lf 7231970428395444469768) (lf 1126004372998078618) (lf 1126004372998078618)) (lf 59930430971973) (lf 9482770506747171700960)) (node (node (lf 12953313433) (lf 131954818678848) (lf 12953313433) (lf 12953313433)) (node (lf 12953559225) (lf 8560172032700990390284) (lf 12953559225) (lf 12953559225)) (lf 16846282987) (lf 3162443)) (node (node (lf 128105521160329) (lf 135799081926668) (lf 128105521160329) (lf 128105521160329)) (node (lf 14295916691) (lf 9445795899922336022554) (lf 14295916691) (lf 14295916691)) (lf 2023669) (lf 16107307075))) (node (node (node (lf 11678236816) (lf 8265096191712208519192) (lf 11678236816) (lf 11678236816)) (node (lf 16443220149) (lf 130853897093200) (lf 16443220149) (lf 16443220149)) (node (lf 53332690001951) (lf 999920069864292432) (lf 53332690001951) (lf 53332690001951)) (lf 141304224522429)) (node (node (lf 981886983818403986) (lf 1080966176693501996) (lf 981886983818403986) (lf 981886983818403986)) (node (lf 68723839311917) (lf 1044909887320621064) (lf 68723839311917) (lf 68723839311917)) (lf 134706081079493) (lf 3244301)) (node (node (lf 1008911880251736216) (lf 8265105231896812109908) (lf 1008911880251736216) (lf 1008911880251736216)) (node (lf 125908377215173) (lf 8707863078881247084556) (lf 125908377215173) (lf 125908377215173)) (lf 139104396091597) (lf 3277149)) (node (node (lf 59927477755949) (lf 1112519959240359948) (lf 59927477755949) (lf 59927477755949)) (node (lf 1761367) (lf 999895880608383024) (lf 1761367) (lf 1761367)) (lf 8121131061) (lf 837755302262030364))) (node (node (node (lf 10403111059) (lf 9297933718055750565916) (lf 10403111059) (lf 10403111059)) (node (lf 2023591) (lf 1071986465699643500) (lf 2023591) (lf 2023591)) (node (lf 1008928926708973726) (lf 8707863122861712195676) (lf 1008928926708973726) (lf 1008928926708973726)) (lf 115457138711701987074490430)) (node (node (lf 121508719730843) (lf 1117024660526923820) (lf 121508719730843) (lf 121508719730843)) (node (lf 9298023808194401697964) (lf 9445795890026731372552) (lf 9298023808194401697964) (lf 9298023808194401697964)) (lf 16040911015) (lf 3309867)) (node (node (lf 15369412781) (lf 1135039062928752742) (lf 15369412781) (lf 15369412781)) (node (lf 647235) (lf 9445525683944693301274) (lf 647235) (lf 647235)) (lf 13503516619794991923246) (lf 3195245)) (node (node (lf 7449485359) (lf 990890336124108848) (lf 7449485359) (lf 7449485359)) (node (lf 1549304248285167640) (lf 9445795912016963928112) (lf 1549304248285167640) (lf 1549304248285167640)) (lf 2040055) (lf 109962706681900))))) (node (node (node (node (node (lf 155653) (lf 837768496401563700) (lf 155653) (lf 155653)) (node (lf 16040468655) (lf 1112518862144634928) (lf 16040468655) (lf 16040468655)) (node (lf 6241869851) (lf 8781532987974186729532) (lf 6241869851) (lf 6241869851)) (lf 8658034793)) (node (node (lf 14295670931) (lf 9297969746852769595420) (lf 14295670931) (lf 14295670931)) (node (lf 4362543145) (lf 6936606350433440595976) (lf 4362543145) (lf 4362543145)) (node (lf 6510338141) (lf 9445777921807710224476) (lf 6510338141) (lf 6510338141)) (lf 141304358756543)) (node (node (lf 14832345229) (lf 9372080991117006307372) (lf 14832345229) (lf 14832345229)) (node (lf 4362592315) (lf 693631313797922828) (lf 4362592315) (lf 4362592315)) (lf 66527500754985) (lf 3309873)) (node (node (lf 125356406571176) (lf 806221308240166920) (lf 125356406571176) (lf 125356406571176)) (node (lf 876635) (lf 8560136011600552755226) (lf 876635) (lf 876635)) (lf 140203907735783) (lf 3162479))) (node (node (node (lf 2617319431) (lf 1144019868133081152) (lf 2617319431) (lf 2617319431)) (node (lf 97318524493969) (lf 1153057306910392380) (lf 97318524493969) (lf 97318524493969)) (node (lf 68725987057755) (lf 9445732868219250393148) (lf 68725987057755) (lf 68725987057755)) (lf 16980599003)) (node (node (lf 10671546515) (lf 1144046257217454108) (lf 10671546515) (lf 10671546515)) (node (lf 4094124059) (lf 8707556831907562078216) (lf 4094124059) (lf 4094124059)) (lf 7181475939) (lf 70926889590849)) (node (node (lf 14966841503) (lf 8265006138411358617658) (lf 14966841503) (lf 14966841503)) (node (lf 17114325151) (lf 7231970430594467725324) (lf 17114325151) (lf 17114325151)) (lf 1925227) (lf 3408193)) (node (node (lf 97318121824393) (lf 1062947927477813256) (lf 97318121824393) (lf 97318121824393)) (node (lf 184724396580942) (lf 8191345245313766752282) (lf 184724396580942) (lf 184724396580942)) (lf 132507057856689) (lf 3219847))) (node (node (node (lf 147337511141389) (lf 1135043455203901560) (lf 147337511141389) (lf 147337511141389)) (node (lf 417827) (lf 120958292295760) (lf 417827) (lf 417827)) (node (lf 123709890928797) (lf 9445723865418042146884) (lf 123709890928797) (lf 123709890928797)) (lf 68726792364093)) (node (node (lf 50031738724379) (lf 1080989266169593896) (lf 50031738724379) (lf 50031738724379)) (node (lf 68723839311931) (lf 8707709954294892953608) (lf 68723839311931) (lf 68723839311931)) (lf 128108474425541) (lf 9482761497348356702400)) (node (node (lf 10537345169) (lf 9371954901322555981888) (lf 10537345169) (lf 10537345169)) (node (lf 17248559289) (lf 999876089399083020) (lf 17248559289) (lf 17248559289)) (lf 1639378441399517284) (lf 3342667)) (node (node (lf 1342130966160048162) (lf 999876089398845452) (lf 1342130966160048162) (lf 1342130966160048162)) (node (lf 5704933445) (lf 8191201142220318539824) (lf 5704933445) (lf 5704933445)) (lf 2056439) (lf 131953475477556))) (node (node (node (lf 1187977) (lf 9150593950447406153752) (lf 1187977) (lf 1187977)) (node (lf 1564857) (lf 999920071542030428) (lf 1564857) (lf 1564857)) (node (lf 105784551419033653416149022) (lf 1044957166320730192) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (lf 9445872513900345131228)) (node (node (lf 51131384569869) (lf 9298023798844391161900) (lf 51131384569869) (lf 51131384569869)) (node (lf 106115557187765) (lf 8560280116893024223240) (lf 106115557187765) (lf 106115557187765)) (lf 1892455) (lf 3195163)) (node (node (lf 811043) (lf 1080990369439334496) (lf 811043) (lf 811043)) (node (lf 125358554316997) (lf 9445777877827245113356) (lf 125358554316997) (lf 125358554316997)) (lf 130307497500845) (lf 3318163)) (node (node (lf 15906250925) (lf 990890334647713818) (lf 15906250925) (lf 15906250925)) (node (lf 6510272597) (lf 8191345257408394657840) (lf 6510272597) (lf 6510272597)) (lf 16712114389) (lf 963857191340261406)))) (node (node (node (node (lf 286727) (lf 1135006071808557108) (lf 286727) (lf 286727)) (node (lf 1450033) (lf 103359462211635) (lf 1450033) (lf 1450033)) (node (lf 6107586587) (lf 1044938474622943292) (lf 6107586587) (lf 6107586587)) (lf 141303956185273)) (node (node (lf 14295670941) (lf 9297996768450533867548) (lf 14295670941) (lf 14295670941)) (node (lf 8120639513) (lf 8190984947447971807240) (lf 8120639513) (lf 8120639513)) (node (lf 8657838175) (lf 8707908159957497610334) (lf 8657838175) (lf 8657838175)) (lf 9445881521099734106302)) (node (node (lf 14832607389) (lf 1144046258425413678) (lf 14832607389) (lf 14832607389)) (node (lf 4228341791) (lf 8707556834106585333772) (lf 4228341791) (lf 4228341791)) (lf 136904835916005) (lf 3424565)) (node (node (lf 15503532199) (lf 1112473779482869768) (lf 15503532199) (lf 15503532199)) (node (lf 1925339) (lf 882790194729222170) (lf 1925339) (lf 1925339)) (lf 140203773485231) (lf 3309935))) (node (node (node (lf 1188972292462395396) (lf 1008923973939626070) (lf 1188972292462395396) (lf 1188972292462395396)) (node (lf 132504104607917) (lf 135802840023108) (lf 132504104607917) (lf 132504104607917)) (node (lf 68725987057693) (lf 9445795918614033694780) (lf 68725987057693) (lf 68725987057693)) (lf 17114816699)) (node (node (lf 1253401) (lf 1080958479172468766) (lf 1253401) (lf 1253401)) (node (lf 105016045559963) (lf 7231916385199915925512) (lf 105016045559963) (lf 105016045559963)) (lf 15772475619) (lf 14167680482238421270592)) (node (node (lf 122608365592731) (lf 1080987068354265146) (lf 122608365592731) (lf 122608365592731)) (node (lf 11806492703664705601592) (lf 8560136003903971360780) (lf 11806492703664705601592) (lf 11806492703664705601592)) (lf 8255299691) (lf 3547567)) (node (node (lf 11879653513) (lf 1112485874379390988) (lf 11879653513) (lf 11879653513)) (node (lf 184724396580942) (lf 9445723842328297963546) (lf 184724396580942) (lf 184724396580942)) (lf 1085498367919587504) (lf 3539325))) (node (node (node (lf 112161729937549) (lf 7822194189957278826520) (lf 112161729937549) (lf 112161729937549)) (node (lf 1466515) (lf 135804584968272) (lf 1466515) (lf 1466515)) (node (lf 8265136760400524181660) (lf 9445732872617296904260) (lf 8265136760400524181660) (lf 8265136760400524181660)) (lf 141304224768189)) (node (node (lf 10404369013426501156891) (lf 1144046258022760488) (lf 10404369013426501156891) (lf 10404369013426501156891)) (node (lf 33539064438813) (lf 8117450172732132589576) (lf 33539064438813) (lf 33539064438813)) (lf 15369789637) (lf 3547567)) (node (node (lf 15100780689) (lf 1008922878186094676) (lf 15100780689) (lf 15100780689)) (node (lf 680003) (lf 1152998479011381260) (lf 680003) (lf 680003)) (lf 1639378441399468076) (lf 3293521)) (node (node (lf 4094042157) (lf 1044933529236733964) (lf 4094042157) (lf 4094042157)) (node (lf 14832804051) (lf 882802289357127728) (lf 14832804051) (lf 14832804051)) (lf 2056371) (lf 136355548954691))) (node (node (node (lf 11879456909) (lf 9297870667660967264284) (lf 11879456909) (lf 11879456909)) (node (lf 1564851) (lf 1153042462899437660) (lf 1564851) (lf 1564851)) (node (lf 140202833862871) (lf 1062977062656868432) (lf 140202833862871) (lf 140202833862871)) (lf 9335178535360133824700)) (node (node (lf 10537361549) (lf 8265096202707324796972) (lf 10537361549) (lf 10537361549)) (node (lf 139100906021037) (lf 8560289124092278980616) (lf 139100906021037) (lf 139100906021037)) (lf 13208400242012121219110) (lf 3375389)) (node (node (lf 15369314467) (lf 9298276029010826690656) (lf 15369314467) (lf 15369314467)) (node (lf 1884360) (lf 6936768489915630878746) (lf 1884360) (lf 1884360)) (lf 8855504637150434525356) (lf 3457381)) (node (node (lf 12684992653) (lf 1112511164086730778) (lf 12684992653) (lf 12684992653)) (node (lf 6510272537) (lf 8560289146082511536176) (lf 6510272537) (lf 6510272537)) (lf 16980549813) (lf 131952670801960)))) (node (node (node (node (lf 548899) (lf 1116994971833925690) (lf 548899) (lf 548899)) (node (lf 35737416605737) (lf 990895278289027123) (lf 35737416605737) (lf 35737416605737)) (node (lf 14832853147) (lf 8191345264005464424508) (lf 14832853147) (lf 14832853147)) (lf 1121531563521933496)) (node (node (lf 116560313417874) (lf 131954818383900) (lf 116560313417874) (lf 116560313417874)) (node (lf 16711622837) (lf 9445363544462503018504) (lf 16711622837) (lf 16711622837)) (node (lf 70925010313297) (lf 9445804944504986124382) (lf 70925010313297) (lf 70925010313297)) (lf 2105473)) (node (node (lf 10671579287) (lf 9297996781644673400884) (lf 10671579287) (lf 10671579287)) (node (lf 12953575611) (lf 7231916387398939181068) (lf 12953575611) (lf 12953575611)) (lf 132506789388489) (lf 3473719)) (node (node (lf 1035923583082487970) (lf 1112496869227397128) (lf 1035923583082487970) (lf 1035923583082487970)) (node (lf 13758931085) (lf 8781532969282489057306) (lf 13758931085) (lf 13758931085)) (lf 1144046262788374702) (lf 3391859))) (node (node (node (lf 92369178460297) (lf 1117015862554853472) (lf 92369178460297) (lf 92369178460297)) (node (lf 7084346957107568115856) (lf 1112511166905303108) (lf 7084346957107568115856) (lf 7084346957107568115856)) (node (lf 12839492374438441861148) (lf 1044942872669454404) (lf 12839492374438441861148) (lf 12839492374438441861148)) (lf 2072701)) (node (node (lf 10268893321) (lf 8264916056523206393896) (lf 10268893321) (lf 10268893321)) (node (lf 1126004373065261234) (lf 8707655911099364409352) (lf 1126004373065261234) (lf 1126004373065261234)) (lf 59930430972003) (lf 141304359002305)) (node (node (lf 12953313437) (lf 1135039059975962682) (lf 12953313437) (lf 12953313437)) (node (lf 12953575601) (lf 882782498147827724) (lf 12953575601) (lf 12953575601)) (lf 15906726115) (lf 3260741)) (node (node (lf 15637749897) (lf 76971183071244) (lf 15637749897) (lf 15637749897)) (node (lf 102157552558725185994768402) (lf 8781695098869074690074) (lf 102157552558725185994768402) (lf 102157552558725185994768402)) (lf 1007715) (lf 3178881))) (node (node (node (lf 11678236816) (lf 1008916277895102488) (lf 11678236816) (lf 11678236816)) (node (lf 12685090997) (lf 129754385449040) (lf 12685090997) (lf 12685090997)) (node (lf 9298167940976408625308) (lf 8781713136357328388164) (lf 9298167940976408625308) (lf 9298167940976408625308)) (lf 141304224719037)) (node (node (lf 837756402579759250) (lf 1080962878158569516) (lf 837756402579759250) (lf 837756402579759250)) (node (lf 35738221977629) (lf 9445615746041636225032) (lf 35738221977629) (lf 35738221977629)) (lf 134705812644037) (lf 3326217)) (node (node (lf 15101075601) (lf 131956697792612) (lf 15101075601) (lf 15101075601)) (node (lf 1459212463387459588) (lf 8781641047976964751372) (lf 1459212463387459588) (lf 1459212463387459588)) (lf 139104396091621) (lf 3342681)) (node (node (lf 7315365933) (lf 1062926485860220940) (lf 7315365933) (lf 7315365933)) (node (lf 16443482325) (lf 8781532981377116962864) (lf 16443482325) (lf 16443482325)) (lf 9224480056518695862450) (lf 756690508969213980))) (node (node (node (lf 1237139) (lf 8264916049926136627228) (lf 1237139) (lf 1237139)) (node (lf 1564823) (lf 1062971565836959838) (lf 1564823) (lf 1564823)) (node (lf 140202699612319) (lf 1153051255569743952) (lf 140202699612319) (lf 140202699612319)) (lf 70927023726687)) (node (node (lf 12684861595) (lf 9150593961442522431532) (lf 12684861595) (lf 12684861595)) (node (lf 103915996946589) (lf 8781695088973470040072) (lf 103915996946589) (lf 103915996946589)) (lf 131407277777063) (lf 3195179)) (node (node (lf 12148121769) (lf 1117024664285020260) (lf 12148121769) (lf 12148121769)) (node (lf 15638012041) (lf 8191147086930162090010) (lf 15638012041) (lf 15638012041)) (lf 1957999) (lf 3539303)) (node (node (lf 1433647) (lf 1112492473865175088) (lf 1433647) (lf 1433647)) (node (lf 8120868889) (lf 8781695110963702595632) (lf 8120868889) (lf 8120868889)) (lf 991351) (lf 810742500590780460)))) (node (node (node (node (lf 872488965) (lf 1008911879311720512) (lf 872488965) (lf 872488965)) (node (lf 1369129474381414440) (lf 1112511166368432188) (lf 1369129474381414440) (lf 1369129474381414440)) (node (lf 14698569883) (lf 9445723861019995635772) (lf 14698569883) (lf 14698569883)) (lf 8523833435)) (node (node (lf 1677910023) (lf 9371954881531346681884) (lf 1677910023) (lf 1677910023)) (node (lf 16711622825) (lf 693629114774667272) (lf 16711622825) (lf 16711622825)) (lf 17248821471) (lf 70927023808609)) (node (node (lf 1302679) (lf 131954818580532) (lf 1302679) (lf 1302679)) (node (lf 12819325087) (lf 8560081960708442816524) (lf 12819325087) (lf 12819325087)) (lf 132506789159081) (lf 3506491)) (node (node (lf 57727649128457) (lf 1112510063367127048) (lf 57727649128457) (lf 57727649128457)) (node (lf 1062970472097415308) (lf 1044919782925271066) (lf 1062970472097415308) (lf 1062970472097415308)) (lf 132507192107185) (lf 3408249))) (node (node (node (lf 1155085) (lf 131956831551590) (lf 1155085) (lf 1155085)) (node (lf 8855301943827497287824) (lf 1112519962998456388) (lf 8855301943827497287824) (lf 8855301943827497287824)) (node (lf 139103053766869) (lf 8191345268403510935620) (lf 139103053766869) (lf 139103053766869)) (lf 70926889492573)) (node (node (lf 12416393353) (lf 1080969474959999016) (lf 12416393353) (lf 12416393353)) (node (lf 1548349) (lf 846751502105542664) (lf 1548349) (lf 1548349)) (lf 64328745918533) (lf 9482770506747171700928)) (node (node (lf 15100797081) (lf 8486511185782886891584) (lf 15100797081) (lf 15100797081)) (node (lf 12953559217) (lf 8707745985290935238668) (lf 12953559217) (lf 12953559217)) (lf 1126030764565946594) (lf 3195211)) (node (node (lf 8560118009301034123400) (lf 990868890009886732) (lf 8560118009301034123400) (lf 8560118009301034123400)) (node (lf 14698602707) (lf 9445804907121590779930) (lf 14698602707) (lf 14698602707)) (lf 2056437) (lf 774704902311346204))) (node (node (node (lf 1425566) (lf 9150539907251877609496) (lf 1425566) (lf 1425566)) (node (lf 2007221) (lf 135805658841168) (lf 2007221) (lf 2007221)) (node (lf 69825498701855) (lf 1044956066809086032) (lf 69825498701855) (lf 69825498701855)) (lf 139104664527069)) (node (node (lf 1286173) (lf 9297996777246626889772) (lf 1286173) (lf 1286173)) (node (lf 68723839311901) (lf 1062924286098538504) (lf 68723839311901) (lf 68723839311901)) (lf 16443613413) (lf 3260685)) (node (node (lf 1008911880251736208) (lf 9150548947436481200212) (lf 1008911880251736208) (lf 1008911880251736208)) (node (lf 1026937276964864197) (lf 8781650055176219508748) (lf 1026937276964864197) (lf 1026937276964864197)) (lf 139104396091565) (lf 3342685)) (node (node (lf 59926672416781) (lf 1153019920293822476) (lf 59926672416781) (lf 59926672416781)) (node (lf 14967038163) (lf 1044931877553176624) (lf 14967038163) (lf 14967038163)) (lf 8389566565) (lf 864776900026302492))) (node (node (node (lf 12147957907) (lf 6862999529118679597084) (lf 12147957907) (lf 12147957907)) (node (lf 9076653869361316282518) (lf 1112519965682810988) (lf 9076653869361316282518) (lf 9076653869361316282518)) (node (lf 1144037465621479582) (lf 8781650099156684619868) (lf 1144037465621479582) (lf 1144037465621479582)) (lf 141304358985967)) (node (node (lf 1286285) (lf 1135039059036438572) (lf 1286285) (lf 1286285)) (node (lf 9298023808194401697948) (lf 9445804897225986129928) (lf 9298023808194401697948) (lf 9298023808194401697948)) (lf 9076870068535266394278) (lf 3326251)) (node (node (lf 98967590600866) (lf 1135043461646352504) (lf 98967590600866) (lf 98967590600866)) (node (lf 745551) (lf 7231970438291049119770) (lf 745551) (lf 745551)) (lf 13503584176538449985582) (lf 3244397)) (node (node (lf 11879702695) (lf 1112510066051481648) (lf 11879702695) (lf 11879702695)) (node (lf 1549304248956256280) (lf 882808886426894396) (lf 1549304248956256280) (lf 1549304248956256280)) (lf 2089207) (lf 1008900884195442732))))) (node (node (node (node (node (lf 286725) (lf 864790094165835828) (lf 286725) (lf 286725)) (node (lf 16040452263) (lf 1112519961656279088) (lf 16040452263) (lf 16040452263)) (node (lf 6376087635) (lf 9445615774628938547260) (lf 6376087635) (lf 6376087635)) (lf 113643749955258445950943288)) (node (node (lf 12147990681) (lf 7084387479601361141788) (lf 12147990681) (lf 12147990681)) (node (lf 4362543129) (lf 7231754255613330292744) (lf 4362543129) (lf 4362543129)) (node (lf 53332690051153) (lf 8781713149551467921500) (lf 53332690051153) (lf 53332690051153)) (lf 140204578824415)) (node (node (lf 14832607389) (lf 8265006131814288850990) (lf 14832607389) (lf 14832607389)) (node (lf 4362592303) (lf 8117261023746805940236) (lf 4362592303) (lf 4362592303)) (lf 66527500738601) (lf 3326257)) (node (node (lf 2751782919) (lf 630578722608611336) (lf 2751782919) (lf 2751782919)) (node (lf 1486246157188972610) (lf 8707709964190497603610) (lf 1486246157188972610) (lf 1486246157188972610)) (lf 132507192058031) (lf 3211631))) (node (node (node (lf 1122313) (lf 116561655496788) (lf 1122313) (lf 1122313)) (node (lf 132503030849705) (lf 107757508788275) (lf 132503030849705) (lf 132503030849705)) (node (lf 51133398294557) (lf 8781695117560772362300) (lf 51133398294557) (lf 51133398294557)) (lf 16980598971)) (node (node (lf 14429642899) (lf 9298275991627431346204) (lf 14429642899) (lf 14429642899)) (node (lf 4228341787) (lf 8781343808202534502408) (lf 4228341787) (lf 4228341787)) (lf 6778806307) (lf 70926889394241)) (node (node (lf 10671579287) (lf 1080969476167958586) (lf 10671579287) (lf 10671579287)) (node (lf 1581121) (lf 846753701128798220) (lf 1581121) (lf 1581121)) (lf 7449976939) (lf 3440961)) (node (node (lf 128104984289447) (lf 1112518859460280328) (lf 128104984289447) (lf 128104984289447)) (node (lf 184724396580942) (lf 8560280126788628873242) (lf 184724396580942) (lf 184724396580942)) (lf 141303419347121) (lf 3375485))) (node (node (node (lf 1206988891270258692) (lf 1144050654458658936) (lf 1206988891270258692) (lf 1206988891270258692)) (node (lf 1482931) (lf 120954265763920) (lf 1482931) (lf 1482931)) (node (lf 139103322218701) (lf 8560289157077627813956) (lf 139103322218701) (lf 139103322218701)) (lf 114852675792889672658419772)) (node (node (lf 50031738740763) (lf 1080990365681238056) (lf 50031738740763) (lf 50031738740763)) (node (lf 33539064504365) (lf 8781496930589865377800) (lf 33539064504365) (lf 33539064504365)) (lf 15638241507) (lf 3227907)) (node (node (lf 12953297049) (lf 1117024661869101120) (lf 12953297049) (lf 12953297049)) (node (lf 17248559281) (lf 1044912086343876620) (lf 17248559281) (lf 17248559281)) (lf 1639370194860933164) (lf 3178833)) (node (node (lf 1342130966965370924) (lf 999897532962947084) (lf 1342130966965370924) (lf 1342130966965370924)) (node (lf 6241820741) (lf 8707709976285125509168) (lf 6241820741) (lf 6241820741)) (lf 2023635) (lf 131954280783936))) (node (node (node (lf 11879456905) (lf 1135039057694261272) (lf 11879456905) (lf 11879456905)) (node (lf 1515687) (lf 1112511168515915868) (lf 1515687) (lf 1515687)) (node (lf 105785658228184424664121374) (lf 1062971565098647632) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (lf 9445872513900345131196)) (node (node (lf 1279072875734867994) (lf 9371810775139363586092) (lf 1279072875734867994) (lf 1279072875734867994)) (node (lf 139101174472891) (lf 8707854069482969071624) (lf 139101174472891) (lf 139101174472891)) (lf 108203214782563847118798886) (lf 3277083)) (node (node (lf 1368227) (lf 1117024664016584800) (lf 1368227) (lf 1368227)) (node (lf 15503909065) (lf 8781713105571002810380) (lf 15503909065) (lf 15503909065)) (lf 139104127393965) (lf 3514795)) (node (node (lf 103915728511117) (lf 990876588403556378) (lf 103915728511117) (lf 103915728511117)) (node (lf 8120885333) (lf 8707854091473201627184) (lf 8120885333) (lf 8120885333)) (lf 16712114357) (lf 1008893187614048286)))) (node (node (node (node (lf 548871) (lf 864793392700719162) (lf 548871) (lf 548871)) (node (lf 26941189365801) (lf 103366106153020) (lf 26941189365801) (lf 26941189365801)) (node (lf 14967087323) (lf 1062952873400860732) (lf 14967087323) (lf 14967087323)) (lf 1153058410315284712)) (node (node (lf 98966516727954) (lf 8265006121918684200988) (lf 98966516727954) (lf 98966516727954)) (node (lf 12953526453) (lf 8559919828922833928200) (lf 12953526453) (lf 12953526453)) (node (lf 70925010329681) (lf 8781695136252470034526) (lf 70925010329681) (lf 70925010329681)) (lf 9445881521099733975230)) (node (node (lf 1302559) (lf 7084387492795500675124) (lf 1302559) (lf 1302559)) (node (lf 8523341883) (lf 8781343810401557757964) (lf 8523341883) (lf 8523341883)) (lf 132506789404873) (lf 3359031)) (node (node (lf 11745419427) (lf 1112485874110955528) (lf 11745419427) (lf 11745419427)) (node (lf 15705260236) (lf 8117450182627737239578) (lf 15705260236) (lf 15705260236)) (lf 140203773452463) (lf 3342703))) (node (node (node (lf 1188972293469052934) (lf 131955757809750) (lf 1188972293469052934) (lf 1188972293469052934)) (node (lf 132503030833297) (lf 999906875724562483) (lf 132503030833297) (lf 132503030833297)) (node (lf 68725718556701) (lf 9445804925813288452156) (lf 68725718556701) (lf 68725718556701)) (lf 16846250171)) (node (node (lf 1677910025) (lf 131954818400286) (lf 1677910025) (lf 1677910025)) (node (lf 138001528627387) (lf 792708306576998408) (lf 138001528627387) (lf 138001528627387)) (lf 15504007331) (lf 141304359002361)) (node (node (lf 14966841503) (lf 9150593969139103825978) (lf 14966841503) (lf 14966841503)) (node (lf 11806492703664705601584) (lf 8707709956493916209164) (lf 11806492703664705601584) (lf 11806492703664705601584)) (lf 909419) (lf 3178821)) (node (node (lf 15637815465) (lf 882782497342382092) (lf 15637815465) (lf 15637815465)) (node (lf 22549364817) (lf 8707863086577828479002) (lf 22549364817) (lf 22549364817)) (lf 1153054011731837104) (lf 3359103))) (node (node (node (lf 918828892453732493) (lf 7895981166252251250712) (lf 918828892453732493) (lf 918828892453732493)) (node (lf 1387141674337476658) (lf 127555362160720) (lf 1387141674337476658) (lf 1387141674337476658)) (node (lf 9298167940976811344028) (lf 8707908145663846449220) (lf 9298167940976811344028) (lf 9298167940976811344028)) (lf 139105067180221)) (node (node (lf 10404369013426366930962) (lf 1080959579623637036) (lf 10404369013426366930962) (lf 10404369013426366930962)) (node (lf 68723570860077) (lf 8191237149027105013768) (lf 68723570860077) (lf 68723570860077)) (lf 134706081112293) (lf 3383707)) (node (node (lf 15101075613) (lf 131955624050772) (lf 15101075613) (lf 15101075613)) (node (lf 811075) (lf 8191345237617185357836) (lf 811075) (lf 811075)) (lf 139104396091627) (lf 3342673)) (node (node (lf 3288702989) (lf 1044912087350706188) (lf 3288702989) (lf 3288702989)) (node (lf 14295916741) (lf 8117450194722365145136) (lf 14295916741) (lf 14295916741)) (lf 1859795) (lf 139654083887171))) (node (node (node (lf 11879456905) (lf 6641602571436743295004) (lf 11879456905) (lf 11879456905)) (node (lf 1466535) (lf 1044957171353976926) (lf 1466535) (lf 1466535)) (node (lf 123710025162911) (lf 1071984262045827152) (lf 123710025162911) (lf 123710025162911)) (lf 9445872510601273245884)) (node (node (lf 12684861595) (lf 9150539918246993887276) (lf 12684861595) (lf 12684861595)) (node (lf 139101174472885) (lf 8707863076682223829000) (lf 139101174472885) (lf 139101174472885)) (lf 131407277777123) (lf 3490077)) (node (node (lf 12148121763) (lf 9372063005305799114848) (lf 12148121763) (lf 12148121763)) (node (lf 1884374) (lf 7231916395095520575514) (lf 1884374) (lf 1884374)) (lf 9298240007368015970476) (lf 3408231)) (node (node (lf 15906349229) (lf 1071955127940530202) (lf 15906349229) (lf 15906349229)) (node (lf 8120885273) (lf 8707863098672456384560) (lf 8120885273) (lf 8120885273)) (lf 16443547861) (lf 1116985076229275688)))) (node (node (node (node (lf 9518817198302440767492) (lf 1135009370343440442) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 1369121227842879528) (lf 999902477677985843) (lf 1369121227842879528) (lf 1369121227842879528)) (node (lf 14967070931) (lf 8560280145480326545468) (lf 14967070931) (lf 14967070931)) (lf 1153058410315186360)) (node (node (lf 116560313417880) (lf 1080987066340999196) (lf 116560313417880) (lf 116560313417880)) (node (lf 12953526441) (lf 6493947543058389352456) (lf 12953526441) (lf 12953526441)) (node (lf 8657838161) (lf 8781713156148537688168) (lf 8657838161) (lf 8657838161)) (lf 70927023841401)) (node (node (lf 1302683) (lf 8265006135112823734324) (lf 1302683) (lf 1302683)) (node (lf 12953575599) (lf 792710505600253964) (lf 12953575599) (lf 12953575599)) (lf 136904835899561) (lf 3522871)) (node (node (lf 1384489) (lf 98415418146824) (lf 1384489) (lf 1384489)) (node (lf 15906611405) (lf 9445615755937240875034) (lf 15906611405) (lf 15906611405)) (lf 1144045712696983726) (lf 3473779))) (node (node (node (lf 109961364504713) (lf 1135030261064368224) (lf 109961364504713) (lf 109961364504713)) (node (lf 8855301943827497320616) (lf 1062957276212330564) (lf 8855301943827497320616) (lf 8855301943827497320616)) (node (lf 12839492372788973043740) (lf 1062957271447371844) (lf 12839492372788973043740) (lf 12839492372788973043740)) (lf 70926889607277)) (node (node (lf 10268893321) (lf 1080958479843557416) (lf 10268893321) (lf 10268893321)) (node (lf 9224227824150620029082) (lf 8781442887394336833544) (lf 9224227824150620029082) (lf 9224227824150620029082)) (lf 59930162520133) (lf 141304224751809)) (node (node (lf 15100797085) (lf 1144046259230720058) (lf 15100797085) (lf 15100797085)) (node (lf 17248559295) (lf 8117450174931155845132) (lf 17248559295) (lf 17248559295)) (lf 16846266603) (lf 3293509)) (node (node (lf 101716705222793) (lf 98415686582284) (lf 101716705222793) (lf 101716705222793)) (node (lf 14430150867) (lf 9445777885523826507802) (lf 14430150867) (lf 14430150867)) (lf 1007667) (lf 3309953))) (node (node (node (lf 1294480) (lf 131954818351128) (lf 1294480) (lf 1294480)) (node (lf 1515701) (lf 129750358917200) (lf 1515701) (lf 1515701)) (node (lf 1826911) (lf 9445795923012080205892) (lf 1826911) (lf 1826911)) (lf 141304224653533)) (node (node (lf 981871590655615122) (lf 9297969755648862617644) (lf 981871590655615122) (lf 981871590655615122)) (node (lf 68723839311925) (lf 990866690986868744) (lf 68723839311925) (lf 68723839311925)) (lf 16443580645) (lf 3178765)) (node (node (lf 864778000343957648) (lf 136355549610104) (lf 864778000343957648) (lf 864778000343957648)) (node (lf 1459221259480481796) (lf 9445723834631716569100) (lf 1459221259480481796) (lf 1459221259480481796)) (lf 132507057823949) (lf 3178845)) (node (node (lf 7315234829) (lf 1112518859728715788) (lf 7315234829) (lf 7315234829)) (node (lf 16443416773) (lf 9445615768031868780592) (lf 16443416773) (lf 16443416773)) (lf 8389599349) (lf 774704907478728732))) (node (node (node (lf 1269907) (lf 1080958479038251036) (lf 1269907) (lf 1269907)) (node (lf 2023615) (lf 1071978769118249054) (lf 2023615) (lf 2023615)) (node (lf 140202699579551) (lf 1153052355081388112) (lf 140202699579551) (lf 140202699579551)) (lf 70927023595583)) (node (node (lf 14832345243) (lf 9298167914032467279916) (lf 14832345243) (lf 14832345243)) (node (lf 139100905971885) (lf 9445777875628221857800) (lf 139100905971885) (lf 139100905971885)) (lf 15638257831) (lf 3244331)) (node (node (lf 15369347241) (lf 1135039062794535012) (lf 15369347241) (lf 15369347241)) (node (lf 128106595131529) (lf 8707655920994969059354) (lf 128106595131529) (lf 128106595131529)) (lf 13503584176538450182222) (lf 3309929)) (node (node (lf 3288719399) (lf 98418102501424) (lf 3288719399) (lf 3288719399)) (node (lf 8120967193) (lf 9445777897618454413360) (lf 8120967193) (lf 8120967193)) (lf 1040503) (lf 837764098355052588)))) (node (node (node (node (lf 4630585349) (lf 131954281414720) (lf 4630585349) (lf 4630585349)) (node (lf 97318524526737) (lf 1112518862949941308) (lf 97318524526737) (lf 97318524526737)) (node (lf 16846119067) (lf 8560289152679581302844) (lf 16846119067) (lf 16846119067)) (lf 8523833403)) (node (node (lf 5838675991) (lf 1080990364875931676) (lf 5838675991) (lf 5838675991)) (node (lf 16711622809) (lf 8117261021547782684680) (lf 16711622809) (lf 16711622809)) (lf 17248821469) (lf 70927023808577)) (node (node (lf 14966579351) (lf 1080987067951611956) (lf 14966579351) (lf 14966579351)) (node (lf 17114325179) (lf 8707655913298387664908) (lf 17114325179) (lf 17114325179)) (lf 136904835670185) (lf 3522875)) (node (node (lf 11879653543) (lf 999897532694511624) (lf 11879653543) (lf 11879653543)) (node (lf 6376005711) (lf 1062934181703188506) (lf 6376005711) (lf 6376005711)) (lf 141303419363561) (lf 3449251))) (node (node (node (lf 24740957888517) (lf 136355549151352) (lf 24740957888517) (lf 24740957888517)) (node (lf 8855301943827363070096) (lf 1153029268759904324) (lf 8855301943827363070096) (lf 8855301943827363070096)) (node (lf 121510733455517) (lf 8560280149878373056580) (lf 121510733455517) (lf 121510733455517)) (lf 70926889492541)) (node (node (lf 12416393353) (lf 1008916278968844328) (lf 12416393353) (lf 12416393353)) (node (lf 35738222026805) (lf 8117414143935113560072) (lf 35738222026805) (lf 35738222026805)) (lf 13134604257418583777378) (lf 9482770506747171569856)) (node (node (lf 12953313425) (lf 1080987068756918336) (lf 12953313425) (lf 12953313425)) (node (lf 141300197728433) (lf 8781532961585907662860) (lf 141300197728433) (lf 141300197728433)) (lf 1941613) (lf 3244363)) (node (node (lf 7181131821) (lf 990890333708189708) (lf 7181131821) (lf 7181131821)) (node (lf 14430134419) (lf 7231970450385677025328) (lf 14430134419) (lf 14430134419)) (lf 2007267) (lf 1035913683047833628))) (node (node (node (lf 9731940489) (lf 8265105198911463276568) (lf 9731940489) (lf 9731940489)) (node (lf 516153) (lf 140749501890640) (lf 516153) (lf 516153)) (node (lf 69825364451359) (lf 1062970465587003472) (lf 69825364451359) (lf 69825364451359)) (lf 139104664527037)) (node (node (lf 33537051025421) (lf 8265006130714777223212) (lf 33537051025421) (lf 33537051025421)) (node (lf 33538661785629) (lf 1071931485487497224) (lf 33538661785629) (lf 33538661785629)) (lf 15906676933) (lf 3293453)) (node (node (lf 1008911880117485712) (lf 9150593983432754987092) (lf 1008911880117485712) (lf 1008911880117485712)) (node (lf 116561924391109) (lf 9445732841830971326476) (lf 116561924391109) (lf 116561924391109)) (lf 132507057627309) (lf 3162463)) (node (node (lf 59927477723149) (lf 84667764465690) (lf 59927477723149) (lf 59927477723149)) (node (lf 14430134423) (lf 1062946276331094064) (lf 14430134423) (lf 14430134423)) (lf 7852564565) (lf 131951865495580))) (node (node (node (lf 14295441555) (lf 7084360458003596869660) (lf 14295441555) (lf 14295441555)) (node (lf 4362543157) (lf 1153051258992459884) (lf 4362543157) (lf 4362543157)) (node (lf 1144037465621446814) (lf 9445732885811436437596) (lf 1144037465621446814) (lf 1144037465621446814)) (lf 141304358985951)) (node (node (lf 1548445) (lf 1144046258291195948) (lf 1548445) (lf 1548445)) (node (lf 9298023808194401632412) (lf 6493947545257412608012) (lf 9298023808194401632412) (lf 9298023808194401632412)) (lf 1908841) (lf 3178801)) (node (node (lf 125355869667490) (lf 1144050660901109880) (lf 125355869667490) (lf 125355869667490)) (node (lf 876623) (lf 846761397710192666) (lf 876623) (lf 876623)) (lf 13503584176538181550126) (lf 3260781)) (node (node (lf 131403519221927) (lf 999897535378866224) (lf 131403519221927) (lf 131403519221927)) (node (lf 1794139) (lf 8117450201319434911804) (lf 1794139) (lf 1794139)) (lf 2023655) (lf 131952939237420))))) (node (node (node (node (node (lf 548869) (lf 1008905282241953844) (lf 548869) (lf 548869)) (node (lf 16040583343) (lf 1153019922709741616) (lf 16040583343) (lf 16040583343)) (node (lf 8255168603) (lf 990895278289190972) (lf 8255168603) (lf 8255168603)) (lf 141303956283625)) (node (node (lf 14295474329) (lf 8264979100320919928860) (lf 14295474329) (lf 14295474329)) (node (lf 8120705081) (lf 630578719991365640) (lf 8120705081) (lf 8120705081)) (node (lf 70925010329693) (lf 9445795936206219739228) (lf 70925010329693) (lf 70925010329693)) (lf 140203773386943)) (node (node (lf 12684861581) (lf 1080969475362652206) (lf 12684861581) (lf 12684861581)) (node (lf 4362592287) (lf 8191048000041778364428) (lf 4362592287) (lf 4362592287)) (lf 1621361843598311464) (lf 3375413)) (node (node (lf 6912548903) (lf 1112466082901360648) (lf 6912548903) (lf 6912548903)) (node (lf 1794253) (lf 8781496940485470027802) (lf 1794253) (lf 1794253)) (lf 140203907735727) (lf 3260783))) (node (node (node (lf 9740061028098481635332) (lf 16107765904) (lf 9740061028098481635332) (lf 9740061028098481635332)) (node (lf 132503030849681) (lf 107764152664132) (lf 132503030849681) (lf 132503030849681)) (node (lf 68725718605853) (lf 9445777904215524180028) (lf 68725718605853) (lf 68725718605853)) (lf 17114816747)) (node (node (lf 14429708439) (lf 9372062967922403770396) (lf 14429708439) (lf 14429708439)) (node (lf 8254873627) (lf 9445426594857286320136) (lf 8254873627) (lf 8254873627)) (lf 15504023779) (lf 70926620958785)) (node (node (lf 12819095707) (lf 9298023806540972556346) (lf 12819095707) (lf 12819095707)) (node (lf 70922862567473) (lf 8117414146134136815628) (lf 70922862567473) (lf 70922862567473)) (lf 893035) (lf 3506497)) (node (node (lf 128104447402121) (lf 1112519958971924488) (lf 128104447402121) (lf 128104447402121)) (node (lf 22549241934) (lf 8707854079378573721626) (lf 22549241934) (lf 22549241934)) (lf 141303419314353) (lf 3391869))) (node (node (node (lf 94568470151309) (lf 1144052853481914492) (lf 94568470151309) (lf 94568470151309)) (node (lf 1532083) (lf 135804450734160) (lf 1532083) (lf 1532083)) (node (lf 139103053717661) (lf 8707863109667572662340) (lf 139103053717661) (lf 139103053717661)) (lf 114852675792889672658288700)) (node (node (lf 10404224882845128286226) (lf 1117024660258488360) (lf 10404224882845128286226) (lf 10404224882845128286226)) (node (lf 33539064504349) (lf 9445579717244617195528) (lf 33539064504349) (lf 33539064504349)) (lf 130307497681093) (lf 3252619)) (node (node (lf 15100780697) (lf 1135039060378615872) (lf 15100780697) (lf 15100780697)) (node (lf 9445602264933595545776) (lf 1062926485121794060) (lf 9445602264933595545776) (lf 9445602264933595545776)) (lf 1639378441399517228) (lf 3211601)) (node (node (lf 1342130966965354530) (lf 999876091076919308) (lf 1342130966965354530) (lf 1342130966965354530)) (node (lf 7852433477) (lf 8781496952580097933360) (lf 7852433477) (lf 7852433477)) (lf 2056419) (lf 16107765827))) (node (node (node (lf 1450129) (lf 6346391615862070296604) (lf 1450129) (lf 1450129)) (node (lf 1515671) (lf 1062970470351863900) (lf 1515671) (lf 1515671)) (node (lf 105785658228184424395685918) (lf 1071978764487606352) (lf 105785658228184424395685918) (lf 105785658228184424395685918)) (lf 9445872513900345000124)) (node (node (lf 10478164998020038606860) (lf 131954818514988) (lf 10478164998020038606860) (lf 10478164998020038606860)) (node (lf 139100906021045) (lf 8781641045777941495816) (lf 139100906021045) (lf 139100906021045)) (lf 13208400238713586335782) (lf 3293467)) (node (node (lf 1859747) (lf 1135039062526099552) (lf 1859747) (lf 1859747)) (node (lf 15436792008) (lf 9445795892225754628108) (lf 15436792008) (lf 15436792008)) (lf 9298240007368016167116) (lf 3375461)) (node (node (lf 130304812916909) (lf 1112510064575086618) (lf 130304812916909) (lf 130304812916909)) (node (lf 5839167513) (lf 8781641067768174051376) (lf 5839167513) (lf 5839167513)) (lf 16980549861) (lf 1144001176435408926)))) (node (node (node (node (lf 286739) (lf 1008908580776837178) (lf 286739) (lf 286739)) (node (lf 35737416622125) (lf 103362079621180) (lf 35737416622125) (lf 35737416622125)) (node (lf 14832853203) (lf 1071960072789819452) (lf 14832853203) (lf 14832853203)) (lf 9445854497302812360888)) (node (node (lf 116558702772370) (lf 1080969474154692636) (lf 116558702772370) (lf 116558702772370)) (node (lf 12416622761) (lf 8707493781512778776584) (lf 12416622761) (lf 12416622761)) (node (lf 6510321745) (lf 8781713150650979549278) (lf 6510321745) (lf 6510321745)) (lf 9445881518900173848766)) (node (node (lf 52228882915351) (lf 8264979113515059462196) (lf 52228882915351) (lf 52228882915351)) (node (lf 8523341871) (lf 9445426597056309575692) (lf 8523341871) (lf 8523341871)) (lf 136904835915977) (lf 3408183)) (node (node (lf 15503515811) (lf 1112492471180820488) (lf 15503515811) (lf 15503515811)) (node (lf 14832738501) (lf 8191237158922709663770) (lf 14832738501) (lf 14832738501)) (lf 1144046262788374758) (lf 3482023))) (node (node (node (lf 1188972293469052932) (lf 1144031962760986710) (lf 1188972293469052932) (lf 1188972293469052932)) (node (lf 106114751733905) (lf 999906881429028932) (lf 106114751733905) (lf 106114751733905)) (node (lf 12839492374438441861204) (lf 990899676335702084) (lf 12839492374438441861204) (lf 12839492374438441861204)) (lf 16846119099)) (node (node (lf 3825410057) (lf 1080987066475216926) (lf 3825410057) (lf 3825410057)) (node (lf 138001394393243) (lf 8117360100739585015816) (lf 138001394393243) (lf 138001394393243)) (lf 1053968771944571042) (lf 141304359002353)) (node (node (lf 10671595673) (lf 9298167921729048674362) (lf 10671595673) (lf 10671595673)) (node (lf 11806492703664571351088) (lf 8781496932788888633356) (lf 11806492703664571351088) (lf 11806492703664571351088)) (lf 1007723) (lf 3195205)) (node (node (lf 12416524425) (lf 882803942651101196) (lf 12416524425) (lf 12416524425)) (node (lf 1728595) (lf 8781650062872800903194) (lf 1728595) (lf 1728595)) (lf 1153054011731804336) (lf 3383707))) (node (node (node (lf 112161730035853) (lf 8264916047727113371672) (lf 112161730035853) (lf 112161730035853)) (node (lf 11363716799950966136882) (lf 135805256138832) (lf 11363716799950966136882) (lf 11363716799950966136882)) (node (lf 9298167940976811278492) (lf 8781695121958818873412) (lf 9298167940976811278492) (lf 9298167940976811278492)) (lf 141304224719085)) (node (node (lf 10404369013426501148690) (lf 6862999537914772619308) (lf 10404369013426501148690) (lf 10404369013426501148690)) (node (lf 68723570860061) (lf 8707745983091911983112) (lf 68723570860061) (lf 68723570860061)) (lf 130307766132933) (lf 3211529)) (node (node (lf 12953264273) (lf 131956429357152) (lf 12953264273) (lf 12953264273)) (node (lf 1613893) (lf 8560280119092047478796) (lf 1613893) (lf 1613893)) (lf 139104127639781) (lf 3342675)) (node (node (lf 7315267629) (lf 1062926485121556492) (lf 7315267629) (lf 7315267629)) (node (lf 134705007206597) (lf 8191237171017337569328) (lf 134705007206597) (lf 134705007206597)) (lf 1859763) (lf 109961364504600))) (node (node (node (lf 1204243) (lf 6862963500321660567580) (lf 1204243) (lf 1204243)) (node (lf 1466519) (lf 1112516666208354398) (lf 1466519) (lf 1466519)) (node (lf 140202699612375) (lf 1153049056546455632) (lf 140202699612375) (lf 140202699612375)) (lf 2089087)) (node (node (lf 14832345243) (lf 9150548925446248644652) (lf 14832345243) (lf 14832345243)) (node (lf 139101174472877) (lf 8781650052977196253192) (lf 139101174472877) (lf 139101174472877)) (lf 15638257891) (lf 3490079)) (node (node (lf 15369347235) (lf 9372081019704308629600) (lf 15369347235) (lf 15369347235)) (node (lf 15638012101) (lf 792718202181648410) (lf 15638012101) (lf 15638012101)) (lf 9298226494919463764140) (lf 3424615)) (node (node (lf 15906218125) (lf 1112519960179884058) (lf 15906218125) (lf 15906218125)) (node (lf 8120967253) (lf 8781650074967428808752) (lf 8120967253) (lf 8120967253)) (lf 16443416757) (lf 1134999474738790440)))) (node (node (node (node (lf 1335443) (lf 1144016569598197818) (lf 1335443) (lf 1335443)) (node (lf 1369129474381430828) (lf 999902483382517820) (lf 1369129474381430828) (lf 1369129474381430828)) (node (lf 16846151899) (lf 8707854098070271393852) (lf 16846151899) (lf 16846151899)) (lf 8523849851)) (node (node (lf 1237015) (lf 9150593952646429409308) (lf 1237015) (lf 1237015)) (node (lf 16711688377) (lf 6936669400828223897608) (lf 16711688377) (lf 16711688377)) (node (lf 141302345490653) (lf 9445804952201567518828) (lf 141302345490653) (lf 141302345490653)) (lf 70927023841377)) (node (node (lf 12819095707) (lf 1080969475765305396) (lf 12819095707) (lf 12819095707)) (node (lf 17114341567) (lf 8117360102938608271372) (lf 17114341567) (lf 17114341567)) (lf 136905372803273) (lf 3359035)) (node (node (lf 26940786663433) (lf 135798813491208) (lf 26940786663433) (lf 26940786663433)) (node (lf 14832738445) (lf 990876586591518746) (lf 14832738445) (lf 14832738445)) (lf 132507192107241) (lf 3539315))) (node (node (node (lf 109962438246537) (lf 1144037460319125600) (lf 109962438246537) (lf 109962438246537)) (node (lf 8855234388183685070992) (lf 1112518863486812228) (lf 8855234388183685070992) (lf 8855234388183685070992)) (node (lf 123709890978005) (lf 1071964470836330564) (lf 123709890978005) (lf 123709890978005)) (lf 68727732019293)) (node (node (lf 1253513) (lf 8264925063722461151272) (lf 1253513) (lf 1253513)) (node (lf 1126003273486450842) (lf 9445525674049088651272) (lf 1126003273486450842) (lf 1126003273486450842)) (lf 64328745951333) (lf 141303956250817)) (node (node (lf 10671562897) (lf 1008916280579457088) (lf 10671562897) (lf 10671562897)) (node (lf 106115557171377) (lf 8191237151226128269324) (lf 106115557171377) (lf 106115557171377)) (lf 16040943843) (lf 3342661)) (node (node (lf 128105521225897) (lf 76973800554508) (lf 128105521225897) (lf 128105521225897)) (node (lf 14698586323) (lf 8781713113267584204826) (lf 14698586323) (lf 14698586323)) (lf 111830139851395718072385586) (lf 94567664214060))) (node (node (node (lf 1425552) (lf 7896161310237346398232) (lf 1425552) (lf 1425552)) (node (lf 1548469) (lf 135805524607056) (lf 1548469) (lf 1548469)) (node (lf 69825498701911) (lf 9445804930211334963268) (lf 69825498701911) (lf 69825498701911)) (lf 141304224653501)) (node (node (lf 981886983952629915) (lf 7084387488397454164012) (lf 981886983952629915) (lf 981886983952629915)) (node (lf 35738221912093) (lf 999873890375827464) (lf 35738221912093) (lf 35738221912093)) (lf 15638241477) (lf 3195149)) (node (node (lf 1008893188419813520) (lf 139654084493438) (lf 1008893188419813520) (lf 1008893188419813520)) (node (lf 117111747322053) (lf 8560289126291302236172) (lf 117111747322053) (lf 117111747322053)) (lf 132507057823917) (lf 3195229)) (node (node (lf 33538393350157) (lf 1071955127001006092) (lf 33538393350157) (lf 33538393350157)) (node (lf 1098999269653364932) (lf 990888681219424304) (lf 1098999269653364932) (lf 1098999269653364932)) (lf 8121131109) (lf 783712106733486108))) (node (node (node (lf 1728659) (lf 9150359765465805717532) (lf 1728659) (lf 1728659)) (node (lf 1368215) (lf 1071984262045827123) (lf 1368215) (lf 1368215)) (node (lf 1144037465621479638) (lf 8560289170271767347292) (lf 1144037465621479638) (lf 1144037465621479638)) (lf 115457138711704186634747966)) (node (node (lf 103914386186381) (lf 1080990365949673516) (lf 103914386186381) (lf 103914386186381)) (node (lf 7084401006900703232156) (lf 8781713103371979554824) (lf 7084401006900703232156) (lf 7084401006900703232156)) (lf 16040911075) (lf 3260715)) (node (node (lf 15369412777) (lf 1117024664419237990) (lf 15369412777) (lf 15369412777)) (node (lf 127556839309448) (lf 8781442897289941483546) (lf 127556839309448) (lf 127556839309448)) (lf 13503584176538450182190) (lf 3178861)) (node (node (lf 4228259887) (lf 135801497845808) (lf 4228259887) (lf 4228259887)) (node (lf 1549304248956272724) (lf 8781713125362212110384) (lf 1549304248956272724) (lf 1549304248956272724)) (lf 974951) (lf 864785696119324716)))) (node (node (node (node (lf 4630618117) (lf 1116998270368809024) (lf 4630618117) (lf 4630618117)) (node (lf 132503030849709) (lf 1071960077420576828) (lf 132503030849709) (lf 132503030849709)) (node (lf 9224371956933029675162) (lf 8707863105269526151228) (lf 9224371956933029675162) (lf 9224371956933029675162)) (lf 17114833147)) (node (node (lf 10671562903) (lf 1117024659453181980) (lf 10671562903) (lf 10671562903)) (node (lf 9150449853405299277976) (lf 8191047997842755108872) (lf 9150449853405299277976) (lf 9150449853405299277976)) (lf 140752589668572) (lf 70927023611969)) (node (node (lf 1564831) (lf 9298167918430513791028) (lf 1564831) (lf 1564831)) (node (lf 12819226783) (lf 8781442889593360089100) (lf 12819226783) (lf 12819226783)) (lf 9150666052579048063144) (lf 3350935)) (node (node (lf 11342766217) (lf 1112511162878771208) (lf 11342766217) (lf 11342766217)) (node (lf 7449747535) (lf 1071941381092147226) (lf 7449747535) (lf 7449747535)) (lf 141303419363505) (lf 3473785))) (node (node (node (lf 147336437276676) (lf 138554572406908) (lf 147336437276676) (lf 147336437276676)) (node (lf 434227) (lf 1153057307447263300) (lf 434227) (lf 434227)) (node (lf 123709890928845) (lf 8707854102468317904964) (lf 123709890928845) (lf 123709890928845)) (lf 70926889361469)) (node (node (lf 1269787) (lf 131954818482216) (lf 1269787) (lf 1269787)) (node (lf 35738222026797) (lf 8191201120230085984264) (lf 35738222026797) (lf 35738222026797)) (lf 13134604255219359170628) (lf 9482770506746634698944)) (node (node (lf 15100797073) (lf 9150593972437638709312) (lf 15100797073) (lf 15100797073)) (node (lf 17248559293) (lf 9445615748240659480588) (lf 17248559293) (lf 17248559293)) (lf 68726792478821) (lf 3260747)) (node (node (lf 7181033507) (lf 990868891822161932) (lf 7181033507) (lf 7181033507)) (node (lf 981902380739747986) (lf 846773492338098224) (lf 981902380739747986) (lf 981902380739747986)) (lf 2007251) (lf 837764093187670060))) (node (node (node (lf 1187981) (lf 9150548914451132366872) (lf 1187981) (lf 1187981)) (node (lf 93696104730989123072213014) (lf 999920069864292403) (lf 93696104730989123072213014) (lf 93696104730989123072213014)) (node (lf 69825364418591) (lf 1071977664975962192) (lf 69825364418591) (lf 69825364418591)) (lf 139104664395965)) (node (node (lf 51129237069837) (lf 1080969475228434476) (lf 51129237069837) (lf 51129237069837)) (node (lf 68723570810925) (lf 1152996279988125704) (lf 68723570810925) (lf 68723570810925)) (lf 16443547845) (lf 3326221)) (node (node (lf 1335331) (lf 1080987070233313366) (lf 1335331) (lf 1335331)) (node (lf 125358017413317) (lf 8707908114877520871436) (lf 125358017413317) (lf 125358017413317)) (lf 139104127590605) (lf 3211615)) (node (node (lf 12685025453) (lf 98416626106394) (lf 12685025453) (lf 12685025453)) (node (lf 14967038103) (lf 1071953475720052784) (lf 14967038103) (lf 14967038103)) (lf 16980582645) (lf 1116978479159509020))) (node (node (node (lf 12147990675) (lf 1080962877084827676) (lf 12147990675) (lf 12147990675)) (node (lf 3825639449) (lf 5682227753418909384712) (lf 3825639449) (lf 3825639449)) (node (lf 1144036915530088606) (lf 8707908158857985982556) (lf 1144036915530088606) (lf 1144036915530088606)) (lf 141304358887647)) (node (node (lf 1810589) (lf 9298276000423524368428) (lf 1810589) (lf 1810589)) (node (lf 9298010295745849426076) (lf 6936669403027247153164) (lf 9298010295745849426076) (lf 9298010295745849426076)) (lf 66527500755045) (lf 3211569)) (node (node (lf 125356406538402) (lf 1144052859924365436) (lf 125356406538402) (lf 125356406538402)) (node (lf 745539) (lf 8117414153830718210074) (lf 745539) (lf 745539)) (lf 140203907735787) (lf 3309933)) (node (node (lf 12819243183) (lf 1112511165563125808) (lf 12819243183) (lf 12819243183)) (node (lf 6376104027) (lf 8191237177614407335996) (lf 6376104027) (lf 6376104027)) (lf 2023639) (lf 1135001673762045996))))))
set_option maxRecDepth 524288 in
private def p29796 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0xe1c2408d688f4f1e7c6b082b107f20e7c1be8481070e1e9c23d805500b619fc0f98c5318060774033806317a62b4400d80410dba1d8c3bf87030df2151c10b82c303891e9e09082b08f3f0ac41cf8481070e1e7c1c783971ad22cf23cfc2b109020e1c3cf83931ac91e7e1cf8481070e123c6b48b528f3719fc23d47538c96194c2e9460586e20daa1fcc48105620e1c6b483f88b6734c419543f989020e7c1588d61091e0e1c1fc838f190a048402a805b00ce018c0f98be715ce076c66a8c8106de0dac27a847b0d0608221fcc03b05760ac43498d61073e0df4240838718a60e6c51c8659067e0484082847900aa016c0ac844d07b2019c03181f301560f045e98ad103b6006c66a80410dba1b7c3b1871f0efe1c0c3a985470a8a08541fc85d7033218143cf879b0f1e1ea43b587a7097e16cc3234d7586de0dac0c882089ae703f46a24d719ac60102158cd6101360ac26b7c1df0465329e32181dd01c6151c6538042866b0cd41a1827a9ad7092c12480189ac7329c2a34d2f833622fa3bacd5500b513ae02b8585104d026e1ce8393071e1dcc6b7894d1a5e13ac02b8055040608146b5839d091e026c5328a6115c235541b880bd00691dce2478b4c89d70e741c780671ad6018c6b18d6f129a34bc04dc01b03360e741cf837d091e31e452f8a6303b6010466a86dd0dae1d8c3d1877f0e061dd43678545043600ac01784b3060a026c01180af07ea097c28387150ee613aa6b7c39d073e123c63d4d6b891e2f8a6b1c48f15c1335600d819b19a934be2478c76929b13c41b7836a85631a4c6b0839d073e0df46238c491ac60e5c59b82b100aa016c0f98203179e076c0318acd003635bc02086dd0ec61dfc38186f90a8e151410b8215038a070c2ed819906060b0c0b184bf065634bc3b442b1873a358c1cf8c490562015c4a6859f0b3a2f3c1ce8d61188e0e5c59b81db14660df424083870236018c0988acd06ee006c02083690dba0f843b183b50efe1134517c6330a8d25361ce82b100ae28cc1cf8c4907121644278811b00c604dc1bb885506d20fc41f083b512990ac61ce8d63072e0e7c6248d61090201441018205063e28bc51981151aaa0d0c1588659020a057414e86c30b0e1af2158cb8f188e2cdc5e781db145e07c45ff82b105461fd26b0cd61072a0e442478495188535861ca8391073a35ac6b04d6f803607cc1018bcf0336073466a4d6d8ec61c0a6b5c395072212041c38d659aca35a633f8d67824211ea6b2c39f091e31026b1c39d1ac3123c61d4d5f824211e26aec74d0eb60e941bd84309ab735646ad8489091e31f26adcd5918c2120c6344d59891612542488c589aaf0e3c1e8835c9aab046c08f827a9937061c64d4d538ec61dfa2bfc57f0719354605283e09a2717ec18e8d128d1b17ec3464d4f80ea00626a6c29b03751bae12386ea9a9712642274d498082351e36f871f0e9a0e9a3a1c7430709351612b82fa9a870d2400f83a506a6350639787469a7f007c69ec0410f5f0e9438bc6df0e3e1d32375c31b056118462fc861081cb1c5c3d786eb01c934ee171808c90bf17e442f4d3980821b6469bc02b0da31e6436846158bf2185269ac7a30ef132de2fc8cb69a2b345412742a9848203041544d3384820aa2698c7210f5b1ebc3d64d2f8f521c8a696c5f90536183a397c7a30e5d34ae67483549a5332a436a4d258692007c692803e90bf147442f4d2786920104692c3531a471b7c38f87369a431d743d087448e531ca439587aa8e171e743854d1f8f5e1c5a68ec5f90a2a183a68dc3210b21093e11f824e9a3317ec30f86888cc7171c3314d178bd6199a365c6cb0e511dc63c787708f2317e42f282930c1d1b3636687910b6d345639187098f521c22689c62b0d191c36366870d04bd34462e5827a8ee71b2c3b94d0f8c3e174a686c1d50a4e151a685c61f0d15342607f815c9a0f21441f7884a832705940c9466d88260352334c66d0b7619a2682c2470c4a0ada681c5ff01420ed41f04d018bf2178442b4cff848e0ac267dc5f919f533f62f4866a9963097c658872090b317e442c44ad8bfa063c25684fa99f70a6c2f1861299f325144bd869912f933de07f83d1089533d603a80d499e717b42704cf1853206ea677c0fb00911b26364877499db07bc1cc804a99d7331c6648ce98ef6339e3cc873099cb0a540dd8ce384e20d1a670c39719bf04240244cdd852e185266dc5f910bd218e1c9804a90bf0a6c30a485d8b7617241eb485b83c2012a42bc29b0c250f8e42b885b10be0f8c4314859853a184a42bc3e910ba0f9442c43e987d20fbc42b4cd98322129c27d4cd78bc2183223ac0a708ea0c8c1f085c90d1933560208cd3842a334636b87a30dfd333e02a8057006e00d4053831f05323292666c7a10de1332e0cd821499930d2425c801d06a91b1e02086d90d8e1cc41aa4cc789721512662c6db19871e243ac4cc18d921be265fc531071932f63b18734997710542e946f38f461bca65cc52d03f2070a65bc5df0c2132d63d487929967149c2a2470784be1c1c658c7af0e1932be37887a10da932b61be81c2995702d413d4ca98f421b82653c77f0ec61b72652c5fd031609ea651c31d0c560ad2650c16b0031327e1c9835e92ef25dc28088c6993b02841f041a5836e069413d4c9b8942139264cc1690031) (ReplayFast.packedGroup 6 0x149c0e240c5841630345be805b03e6081c67f80c50a4e07140e180c300261d0a3d4c5270e851e8e36e8d53084214942a385450bb607e42698d6d042e08542bd830905061a6430b832b0e52191a3d0c075011d1e761e8838f19ee1e6671a8363081e104426585d28f2f18ac18e82b28f2b005c04640c5981a00ec0f885270f7621bc43380c50e211e4e24c8d8a8f1f13c41b5478380ce01523b5c3491bbd1d960ed8d7a8cf317dc64d43e987ea0fa2273c5f709cd13a62fb84e889cb17dc272435386920d4a1a8c34906a10d561a483548cef17d433c424d8bea19da11fc23f04991cae0748d7c8e3f091c6d6471d8e561c72362c79d0d891bee38f86fa8dd31c7c37447398f461ce2376c7650dd91da63c7876a8ec71ea43c9475d8f521da23a8c7630f6900563cc80148e9f1e643a847118f421c423a0c7a10f051cfe3d0875c8b6f1e5c2db473d8f2a16da1d9c74f07650e1639f83848e771cf41c247398e760e12389c74107091c4639c838484bf1c4c12f46c58e22097a00ac6c5002934761de8d509a1717ec6854d018536347223ac5fb08e9335e2fc8cd699bb17e466e48578bf2215a66cc5fd19b11a262fd86888573091c15c42b7848e0ada348c5fb0d211a2e2fd868a8c2717e4309460f8bf2183a306c5f90c191a3e2fd868e89f717f427d4c9d8bfe32721f0c5ff07c1145628a8d008f130f042254787977e30345088a0d00ce015c02a81f303f6080c0868115024235546078b7d18120d04293840901fe1e1c05c815c8f0f120424e8c110ce61d862bd84650f0e1e243b04e3d84f602e471dc255011938e639786ce9c6f07546064e35871e0f3c70bc4df06c508862088e16836b02dc0d5c1ab0065068e03380b7006606d40d18d5504420552719c63308991e2e0fd827a89a71d8c3c544c38986134c2e94e318ce615ea6afc40d0932357a110cd5500ce088402946d78f461b5a717c0b700651b5e36b8e2d83aa0102715c5250af538a60358ce09c4f07540224e2599d21512711c01f1c451b4e38f86d299bf0e3c66f4e239a8e00fa710c5e70cc932d632184328e1f097c2db8cb50e1d1bde1bd86f69c3f06c413d4e1d83e2060a70dc20500ad3866092827a9c2f103c2e94e15801e0332363c01f0d8d06e60dc827a9c273304373471584be1cac38a46e38f461b8a708c0170121383e0cd80009c1b1b3c705c7a30dad38265108a2304f5381e5fe863b1809328e1238ca28eb31d643c487329c0b38145a680e1160d381606e80e3174535f608a8d7c9c0718a43464e018c86151a6ffc63d18f937f600d819b008237ee668821a8563006c1584df999a2085a6fbc1f111f536461be837b0c8636426fac82310361a6c40f42b5848e0ad26f9c00503851dfe132820886f30df41bc877e9be3182c360476f8f3a1dba382c71f0e0937be0778d7c9bdb0ed42e9402d805a2fea6f5c1af017600ca6c8cd910a8d1e4e3c985b69bd3057c0be4de39bc603326f3c2a3153537961518ba08ddf1d943774de3801e071a6f0c005038d377e00f84b90d8d37762188da38eae1d1a6bac1291ae91de63bc87a30e8d32f635f8da30b251cc600f86f18e9a0102017c38f197900b61be8379198e12e43bb877b0f421e643788731038600141aa4001805e00040164ddb81c637661e28d249a57331c25c8d2a9baf0f441b14cbd88920f3c1e48dca8eff331c25c877f197a0d426eac18904110ace12382b29ba7002c0144dd1853a09ea6e7c05d00ad352e2068d4a9b9b01746704dcb871a372629c85370ba5371e090879a8def363415186f707f2032a6e2c3d108a5370e0f981c49b8306540bf4dbf84aa09ea6dec1f31b77043402d4db9839e151a6dbc19b005536d6055808e8f37126c3cd4db38d0e11ea6d8c5bd0b8e19aa6d7c49919ef0e3c67b4dad8c4a0aca6d5c48708651b861bd87770efe1e843b186e10dba032400180449b1b0df46c64da9999a1dda6d3c0bb04f5369605b80349b4707cc19282169b4307cc0e14d9f854207126cec3c108691b7e38f86de9b3703740214d998dfe085a6cbc6f10f421bf23abc7a30ead3656070848f0865364e3bc87a3147136463be8cc30865363e1be81f31b1b0a8c0e24d8b881a11ea6c3c40d0cfe361a6c4c40d1b0f125c23d4d8589260eb26c1c05d00a936061c98d7f89ae0d7a6bec0750cd935ee00d87a69af312541d64d7780c601526bac075083203526b4c0430e9b1b7c38f874d075935961cb8d6180be337a698c1d90a8d322600d8040947f0eb410d8a3d9ada1d2a51cc74707591e9e1be8d7088ef0e1c2ff85fb08ed1be6096832100b50ac601f86d50dae1e843d186e10d9e0324004802a8137026c37c848f056235841cf812100aa016c033806303e612541c7839319122d546438be915d225340ed8cd51905026e37c8d6101351be624a86f88f3f019c381c20300ad1be624782b11ac20e741cf837d0902310c62b8c4b18aa0e5c59f8a3f147a0e241c3812108f611e402a805b0d0a1a1c1ef83db00ce018c0f982050b1a161c13d8bd515a60dac0ed801b06ee010436e87630efe1c0c37c8545042a070c258819502be147c25786098c12174a372c01b00550fe63c486e485631e9c158879f07f235841cf8481070e28e4090847b0d06123c1c78c19190a015402d81dd00ce018c0f98be715ce33546ba8c809473)) (q (ReplayFast.packedGroup 6 0x3a2608a80709d0f05f400b808e9d0b0c6438f4e5d839a3222728c53103c63972665c4dd1b591dc607d8b251996394406d806300aa04bc39d8bfb003e011436c8ce70ee1193e32785d29d070e5473ec6550acd1dc61a983c50ee139ce1c883711cb713741af4caf995e32e2665c0fb1cb62aec59280db199639cc5fd4ccb805a0e4473b81f3164a006c72880db1cfa2efc26e804506be1b741b78d6d19953a0636a80449cff13741b14e7d83c600b273dc6c30d8239e630f86909cef015c098805a9ceb0c7431586909cb7396c5fd8b2501b639ce6ec877181fe301a3b4c4a709f51cf625e87690e79097e3b8825e9ce307cc10a4e5b9cb62c92737cd5500a9396e01683911576006c72880db141a284426e836306be0f041b78c0b1cda2efc0cd80450dba1b6436d8cc10da2330c372800b1972303c07f8531180e15bc72d8633086939b6033879f00ae01540fd8121023635540d4817d095a0db4734c3b507c139762cd856a9ca303ec59286e100ce07240168a0d1422015402b812f0266047c08d81fb04f606a412a823d0306393e14f85a50b46335a6d0c0bd195530361ff8e5c8f471b7c01f479b872213642b785e906c51b860e68bbe885b17a4333402d805a2c9402f8a11141a10b402a86e1181e386c08f8c0d005a2c943d1884917f61ea402b879f177e073c0f98d5506fa095404a83c10f361ddc3bd8ccd19ce39440e1479b981a10b46d08c07005a2c943d1884917f601543708c0f0f3e2efc0e78e1b06fa28345088e59198e30447378c0a8e770dc401a44ed8b3a1e6c33f84ec885b1e8c0168b2500be393c086811516fa048460484091b42301c4248bfb06923034293838507f2011c3898d530e76339c3a186fb1cd2046c08f8a0d142207845df8e59198e30446058e6d019239bc70d8c0f1972151c2168e509cdf046c08f8d55066a1ea412a860b03620a7a736ca0d142201bc0078e3d1972386c6074e6b81460062734c1c9008d399e1c98cee9ccb01ac47b4e63864a0562730c3931cbf017c6774e5d890610c272dc3fd0719396631d85469caf0d7401a8e559a060da2665cccb1815394e71c83549ca300141a94e4f805a2c946f4c05f00a9375e38887769b4300b46b28b24915722ac0e148f783c2011a455c6fb0e8521261c980488f4700b407d8b248dc30e840908c0889db0e2c2c7430d81be010a0ccc16709d901c60748cf4805b00b46038c0d00760754186837b06fa06640868121022a30245be83a101be1b8460785470c76010c08a8b7d021a1b7436a8cc119520324065800f00e236843cf81f1177e04545be8a0b141e015c0988137027a070c152884910e207d43b7c28519611006392832a83330c341be8c0d03aa00b4603803b0f0635dc5df8abb0eca322431d86dd00b630446a98d6d198207cc2a2821519aa085c0cc819718161dbc607859d129a13c40f888ab17f623dc0e2830b096a10023b7cc0d061a1e0c5df8d771576016c0f981d519121b746b68215032a0df46a98545198200ec2588bbf03e237a465c430d981a07540168c07061a043408a8b7d01be1dbc36a80428edf00b460380df181a149c6be430d805a301c606830d177e076c3d18c0d005a301c1868bbf03b61b7436a8d530ede303c6bb8abb1c9e149c2a387110c76375c6084e4f86922fec02d894d03e63354605476f8dba354c1868bbf03b614942a385450c7635dc55d8e4d0dba134c6b6857b0af2335410a8217094206640cb830908030cac392876f09cd0c363c38067181e07541868401008a036c06f8b7d00ea33d4069871d8c5e01642dbc1ff05651006033801b036a2aea186c5251416283c36e86df1aa6134c66085470a8a18dc320805303e615ec2bc84a103860714009830d0e8610042db84030e3a34ca726c1f300b5392e00f8e49878a0d4a723c165003139161e685d29c870d142cf823a9c8303a43d04e3f8996137c2e94e3788321e6a658ccb106551b2e36585b69bbf19fc35f4dd787fa0ffc3cd8c08806f0dc401b4d7d9952100c6be80c89b8b32a420180cd1afb004438840c5803600fa016c0c506fa03fc6068e371afa048408d8c090742303c6e28c891576018c05b8057006a07cc1b98371005a302a6e2ca110dba1b646a98ce70a8a151c25886331b5a2fec00f8cc7181613c41b683531a3a0f841e083bb089a04ec0474dad871e375a6bece37018a0df46068a110f0635dc5df8abb0eca322431986dd0db2016c6a98d6d1982339c0f98545042e335410a84b1064a302c0ca8d7d093230241d08c0f09e20db40e18d1d02be00626bec0c500b635dc55d801b0f0603fc01d8a0d142205646be8c090742303c103820509e207c41b6818301420a4413d4d7d881a352c226838f07820d4c5fd4d7b803e0d4a6a8c1fb0f51326e08e827a90cf0dbc6ab47bb89e216423dac1db19111ea605880b904f513b626284ed095d1e1e033820300b103165068a111c6e03143c38c891576018c05b8033033e06bc6aa4787981a031471b811516fa04846048409021a1e1c10580ff00761b5436f873f0f6a120409f849d08ca118c60883d90ce6303c1b680570b0a07c43e087a88f6b303429386dd1aa61b543888547069218cc5fd838f1b89031671b80c50f4732246bb8aba818b1e1c71b80ff181a1b7436a86df19821e8c60780c50826035c150805b03e6) (ReplayFast.packedGroup 6 0x24a7bfc01d00513df600f80409ef7091412580929ef3041432c844c9eef041419f865905f53dd625c83549ee7166478c44c189820882153c01f054d1eb605280188b6b13dc1b6430f8ca217b4226424d8f5a17d4187824d0b6a1c327b8c4891edf0e741d54d279a820e9a4b0c01f1a4d25762fe85fb0b1d256e039808c92b324a444980c111590f8e1f183e907d725641f583e712b925664ad83f112c10fa61f983e907da256276dc095011e091476d4f6d917e254c28289549ed714941cf87109ed314946534f67821a0f642334f659dd60ea27b1c1db0a8d3d8607e833f02b13d7e15080ca9ebb037c20180c89eb733142184f598e8e0e9a7abc39d08a63d563a38f5088a70ffc1ce8738889b11341c384529ea70c7c1044f51891e0e927a7c6e71e9b33040e2478d8a5a07542bd80450dbe1e326b1cd63008908e619d82388cdb03bc3364f4b8832046423c4f4986e2333a7a3c75908693d1615187430df607127a1c0b9068205727a0c3530eb210c26a1c4891a853cfe29381c69c67007c0208e0b0e8e1b64673838706a60eb41d383c1090238cc3d34f3d891e0f141d28f3b9a820d4a79cc0df10af007c01f45719b460ea228ec51d10ad15a62b483890ae13cde2c28f35832213ea799c41901ad3cc600c8d6b031a09ea311c6210c460e32126c30f04993cbe1038f2d823e0162795c1f903893ca61b9878e9e4f0e3c1c64f258a2a33ec1b046c786921b1a791c13100ad185e30b824c8d5f1abc19085871a153c8634c830986120caa78fc30706553c761ce83a31a42118278dccc919d6339c1be8749074d3c66298856c9e2f187c3464dab87fe36aa78ac40d07193c4e1d3837d0a893c461cf83a69e1f0c8c3484f0d89260e8a785c6330891395e38887770a8d33d672b8cf49e13103423c4f07871615aa782c109009d3c0e29a85331c8b0f54722410381e233d2026c1030099378606f84030861030e3798e0b0a4e075439c80430082030c6f04f01998610ba77fc0e91db13bf6033811502ad3bee2fc851e9df3048402a4ef78242056a77ac655093a113c1c585669de7173429d4ef183e60162777c74707493bb629a8533079e0f242e94eeb8e221d12774c74507453b9e32a84489d5b13747564ee588061ce2771c1210f0d3b860338787040635541a081a9046534ae1a48d2a9c9300747244edf8a62164a76ec1af033e326476dc07304f53b660948cf49b030dbc6c04ed7856618b41c64cc7839e331a76ac417082a38ea6dac01d1b693b4e29387389da3360c18f8dce9d9f149c0e781c29d9b149c0e14ccf86d6333c1b44ecb84ee0822764c44f089617a431085d29d8f18ac18e868a9caf0c6c06c41e986e2395a025c1e9009538ee26384d90ba506e61b88d56834f069c0dc40bb817638ea663c527198d3b162048ec387421c423c5c0550f16015a760c41d06320aca75fc15f19713af60e68cb89d770814103827a83570f2c252406580ca06aa3c5c31f0f153ae607a8eb780ea036275ac38d01b218b415943bf80ee0f6c1df417182e20062759c40901911c3e1c8870e9d630e1c20e841b1d5f38fc1b14e19824e3862756c1e303053aae252838c9d5314942a24771872a196c1e984508e1f137472842a7897a00fa016c487085d0056016877118160052152c2a5054e1c3a751c3991cbd302e1cc81ef009d01361cc806b03d20132370c5e50dc1301e04685ef011d28360d7819f1cdd005600a80b714192fee0908d769423018c70d8bfa941b00545068a1100c600cc0cf81af17f735546bb4bbf893a113a5bec3d9164b138c1b64abb808212f66918354894b14d429985d2834b0e547514015964a00b455d84bd181606945df8015180e2df42528bfa9d4307342968c890dbe1d0a00ac1a5177e00b45068a1106d613bc750801517f53a9e32d82209d4b08842e9853507193a861ca84cf06b60f241e782210ba614d460742898b2e14c426882889cb7133c6d64c0b897a2c946058c071d42396c5fd8abb177e129600d84a4981f0e441c64c0b981612f455d8b25005a0e547508bbf06d2073474e8c0f0a620e34207840d19aa0f840f9811b00b53a8e2b5856f0caa16ba750c06700aa015c1b583690f3e048408d81fb1d3f13ec2e683e09b6b0d4c01483c11b693a6e0ca802a9cb7283c0164b7d8722133c1af4a0f8722396a3ddc5310b2e1eea505c16709de12ba370c2930c2114be00b817c897b2c9455d801b0dc20dbc5fd81a5177e005460384a5878a0d4c39b86df1cb900561a484fd003600b45068a1109a2073464486dd0db23304673835506a617741e083c30e562df400a800b1972303c29885970513066474640158da21dc4016853d1416283c01580290512065c05580ad011e01bc00a84a5097a1d9c38686cd054a07dc29781c4834b00b45068a1100ce168c02a8057023e046c0fd81a51aaa0d040f1823c9c1b322470686e49cdb382c604c1cd00811b861bb8b251cda3a6c6038abb18162efc0cd802d072213741b183c10dc2322436e86db1ada330c6048e7100b53026090811518122df406f8c0c9d3b07e466a4e9b805a1dc45068a111d333a546d64e97822a016a74ac391098e13641ac822108a2153c1c64e6d805a2834508839109ba078c73683629d27106c2e94e919c163972747c76d0eba12f2746c3950ace3a2e32d82210719))) (q (q (ReplayFast.packedGroup 6 0x30d46298065006a16aa05ac1d701c6010a01ac027159e02d459d805d016e00d428d8032816b02d43798e0b00ca2f4427580051d7913ae0328c0917a101267368746804f012459d8c3500ca2f4400d8ff51812382c3a380270b3a3f5a013c02506ee01945e88c4d033616c47fa80491676009c7ba836b06d23cdc275805b021a046c08a8121027e2e446238409056203746008e691ef13fd60248b3b00ca2f440e68ff49fef068427a81929feb30d4629804916763fce00d8ff180823fbe70580b58e8e3c42013c049167630fc0328bd1004e30040eb8c891c161d1c61a8fbb188e02d46268cd51fd707cc289c12100b502d60248b3b00ca2f440138c0103ae32247058747186a3fac7888c52804f012459d8c3f00ca2f4405a81c919121b747058cc10e8e009c0ca819b189a095c7f58c531972057c0bf85090a260daa7f5c59d186a3f5e6bc8c54804f012459d806517a2072464486d90da21b546548feb042a07cc12b805b021a009c5c880f300ea3f5c04640278036100c7e3806f00123fbc0134bb980422ee27f7c0ab1fdb03f404640b5987e3fb40248b3b1fde0ff47f5806517a2073410a81f301693fbe12b8fee816b012459d806517a2006c02d810d1fe6037c01f86dd0daa33046548fc7001e073465c8c53016a3fc27f9c11517213fc60248b3b01be3fc205ac06517a206540cd8c4d0f1e095c05a4ff180920ac459d4fed80922cec61f8feb00ca2f440e682571fda2e4406f84031fde08540f9805b021a0ac27f7c0491676006c0328bd118121b7466081cd032a066c0bd8183189a057c2898cb90f1e314a7f6c25700922cec00d806517a2302436c86d10dba33040e680f300ea036404682a11fc2314c7eb81950336060c62685130f1d3fae37f8e0b00ca2f440248e5d16753f9e32c8fcc809303ec02f8d65187e01240238c35070e07240f58c011fce3ee43a387450dc63fa47cb8b909fd3100c1518113001e3bc27f3c0e11d122e427f2c12700ea3ad27f1c1eb009d3f862968f2a9fbf01541b4810d07b2118a7e0c1c306fa0e9a77ec74b1f82134c1c185749b8b0f641b64da38406018402b41e5854614b46e2406580ca2cec07d81e49aa30e7c249863f1e1a08ce6d1843283cb01947328b3a817b07940838061008d01960338064816b144c0c14065844a28d451b80b5017a2b3c119805303fe07ec6d08064846704ec01940bd816a120461a822500360eb43a387451c161cfc0628041039201540868141022a04841198b91188e080c06f8409073a314c61f8465093a19cc62a40b5986a28d451b80b51fbe0eb43a38e0b018a02f402b81ff1aa102f606d815d1dfa0cec5c880dd180102d656780b5044a00ca05acacf146a28dc05a80bd0f153f7e0338fdf1df2311a7efc48918693f76296857a9fb72cec0e88c00980f301c1eb808e9fb312b41b542318d3e15ea112c2250462015a7ebc0ab0001334e66980428dcf073459d438186fe00441c0811305461b9c7eaccc1038d044e15180e1019901e603c811301a93f4e08080469fa3095c0bd4fcf81e635d27e6c0fd067e0c027e5c19f02ca05ea7e4c073016602427e3c0df01913f1666280429f87136c26485d28ec3015402b810d03e61d827e0c74b0e8a134c39f846508c204341ec805b06da07cc271857c9f7f052c09a80549f7b016c09f80569f7712147b74fb9874e026c1d64fb7873e0e746244f07870e3c1a7dac6430a4a358a7d9c18709cd3ec612b817f002e09247d7c1651c7919de188867689cf12842734f7589ee0daa693c39f07511c4e2938cea8a571494295873c87f3349c7ba43858a4e074c15183850e260fe46608fad819a003c79f4ef19952333406581c1021a3bc27d5c1cf0a4e0ea43bc85449f5300741a9454d872a0e2c2a684509f4f076c0204fa581b61e227d1c1db0f4d3e861a98759085d3e7e1da8f9d814e0f827cdc4d10ad13e662848cd89f2f045402a47a388661d6e3d1875a9eb73d6c0224f9583361b927c9c05f1df135fe1b78d7e9f23195c2b44337866e06a411e4ee7881a125c7734f8b9eb6010a507c36f141d3e261c9835c875712541d54e1d839a1cc25dcc0230e1923ae70881808cbf23cc1f988ea8ca31ebc01f45eb9f1a024a16ec65b0ca23e4c57c85e70bd6197c61582dd1f2202ac70e8ce116ce3e2400d80410daa1b6465486d10052002402a8115177203747c54e1d80be019c70e4f93816e3e4616e85eb0bd2179c7c7c0911f1b005c0bf4f8b80aa043409080c9081232427c4c1c903053e1e15f88048d9f0e3c1b142dd8bd217ac16e80ff01290b7632f865b0ca2179c05b82dd0d9e36b462a46cf98561b3c02f8b6701ba2ee409b8dee8d9f02ac57c83330d9e382c00e803f00be2d9a199c19500010b7632d8651016e2be42f3865f1856065405585eb00021b3c7058dad18aa00742e085b919c22d9c01f804101b603740eb82dd05ae2ee40588bf9100a01d40ce83331c792346085809490e301f400c43e387c20f8a404c809103a0af4408486d85ae0b74165890c85a70b4c163886d057a21c2163c2d305820b1c4684f8583c63c6246bc4f1119f0f841b642d390de233c16988d69eef091c1228f769f072b0c06e8aa291b7041417e48d59f06238c46a82bd11b53e0e7c188d7059223427c1c2c305aa233a729c01d1ca63dfa7c0c0ff07a2) (ReplayFast.packedGroup 6 0x95c475818301560cca112c22503053b0e1ff852d1d8540de0d49012a06b100c1ff8b98848f091412382fea067092c12380d88147028c04f808c9c73060c0c08195002e023404980ab0782000471c8fa8a063007c6a4502f878a2582816c3c11f1540ae03a80f304ae024a749c41d1d2536960318da49713007c25e8b88a0530d4c6a0cd410759409e1ce8f3ca04b0e1c1c5856e9fcb37bc07a8fe4a047045c7238e3c87f7180c1fd502186ee0daa80ec12100b1404e12881829faf0be407682b89fab01541b68fc18bfe029c13d4efb8bfa3bea7dac0fd0f5205527d9c1d1017d388e1cf8e229f4b0e5433081051a953c163a087449c630e8471848018ce6200277ac49f02b5028605280a083cb03840f24d2983ba3ed2689cd191a2500d60e5803490db037c69445d58d461752163c86d058d3b761ca8ef49db30e7c78641138806044a51ac49b14690e0600983809da3073c3894d9b83ba366a1f4c0ab07d10ece1a583b29cbf017c7cb4e538a023eca71bc49d1ef1389608c8e368cf3140433c4e099c4a0d526bdc3971e0934761c98362833314dc0cc4d1b8bfe3472680c5e11a01211e12b81828487090412188458a5a071a411c84510461a8c4234c2d985a0e9a682c3951fad30b66a0835498571b742968fd4984f12341d44c1b882603bc2274c11839a2582603c3551a823c42602c3ff08c52f266908464814302841ee8c069663346c2c74ac78932112a511c2571c8e28863d4808c8f43135c1b041a39af63e9442b40d381da0aac08b80d2817f30440d18747017e2b1c0318ef92039068e6138b311c161e846028857034630ac5e441a381b602fc5638a231442068a3d0c0bf158e018c77c87a118360e3c0f44c2b984e2cc45c4c01f18111e8605f8ac7016e1e8460280630e751e867058c2716621cbc42b8f391af6036c5c483c10f4106d600f8f3c80db01b40da4c27984e02fc5638a23144202dc07d804700663b4476e4c27817e01745634c239ed63ba20c5cbb90e420caa05fc0bf1662062c6b28c1a8317062c60283c5017e2cc402f818b180a00547d48ce70e923eec77c8c228a830e9416eced30e8d055e1e28c0c817f30440c58c0502ae1d1c3978fa907820074705803f01b634d41e28c1b184e11343198d0d18560e5422584131712062c60281570e8e1cbc7d483c518360074705803f01b60f04613844d06aa12c402081c90e921b443a2873f0692288c51083fd081a308c1ce84890e72150416e8221017e00040ca81831d0e059c496c07b003102fe05f83c101b602ac1f383f3012a118c3708d05018224b2613c18b180a055c3a3872f1f520f1460d801d06aa12c4705804103920d2424c8c23073a1cac5c484090e72148c2a08c2b072a15bc21cc4390719055e80e81570016062c602801d02423be402d806703e62f2460481cd0dba33047e0415782ae12c40c58c05003a0e9c1be839d073e308c61681210f0e016c5e481f3040e081460481cd0dba1b6466086d1038600ac0af81950336309c0bf825509e2006470480a506d9055e80e818b180a00741aa87370dbe0a9c06d815718363ce472f8b89070e3b620abc18b180a394c00e83550e6e1b4c01586df008202ac15380db1446288424c812102ae019c5e481db1e22066c6158c2d0512309a6dfce471b7d1e960e68cd48c8f1b343d286469abb076c3b54839803a3cf20c5c18b00be404a416c007001a00aa0c5d0130316327c41684d71aba062c2d88826905b404c3e8c39310b5062e809839310b635741b78c272026218c0128bc90b62066c3f5817510be20e441e84ff10760d940c5882d19e20fb43e8501f8bc6183280cc3c9086e372a809cd5d18562cc400d801520262f247d38e0b0e8e406480ecf7118454066598801b1aba30ac8098bc91f4e382c3a381db002a048402d81f31e223354616894d184d404e0338b31202600546ae8c2b00360dbc613901917921c0c616901b873e0e9c36bc6d70e8d40660ed8cd5202f07cc02b501396620054809801b1aba30ac71684d706be0d3c80ace0b0e8e3ee2809cd5d1856209c2d881d50ff2087c02b45b7883a01642db90089cbf397c59880c501be2e2477fc4191dfd38ee1c883628ae310c41ce85709abb357459880fb1aba302c5984d5d9996306c00a848f0722288c510801b1cfe0f341ea83c1094a0e346ae8041018a072406f8b89083a199c71d856e9abb382c36f87471aba0e9406d80df073a2e246ba8c22a023019c77c4f5581be03147058f549cff0e4473f500f8de63b3a806c3ff1d85402e2588dac85d70bac742404f8732013a804c07501a5401e0358cec9a271a3c689831705f940162c5838ca0071864323500185ca3412322c257030114762f1851c8bab0a1c2ea82c30c320cac39486448a33146466d46b58d6a0a5c65b4fff820a3fe2385c5df0c19093e385824e9ffb18646994ffb86421a3a7e3c2fb1c2b0c6415c46c58632164a200c6c50d4a10020e0cccd195207140e083831c2934a62018fc71a52010a7fcc659089d3e162cd8f849feb12c415345e58bca0a4c3094fd78cc215b2709c4810751334610b8cd1008928de2f18858946b1a0c091847a806b100c15181131c263f82013c027159e00d451a8a371d7b018c736cdeb1421146e193863f0d5513ae08a8d8285070854141821680cb30040eb8b3a806b)) (q (ReplayFast.packedGroup 6 0x403c00e83ab074e1d1c397835509621bcc1fc8025069e41148668f3d137a2d3c5a68121025a0f7c02d84f303e641ea6dac63b217d27461d5900f13a236d41d387470e5e0d2400e87451a6a1bcc3a58d6d09a63ea41aa85dd096a42540f990cf1c5617d486350cf874e1d141a4872b219e2c3284ac3a70e8e1cbc7d483c11a6a1d141a48fbd00b639dc02b844d1d2e04dc31990ef0a4a40e42a388d103b22bfa6dac455074e1d1c3978fa907821d2436886f31a6a1d14012834f219a346c244909503e603fc767800b1b69439e3d4808ea12b0f6439f805b1f7a39dc086844d08c618cc1c18db893a30eac807801d074e1d1c3978355096a12c47d485dd07821d2c2698d6d0de634d43a283f90692274487590450242357c24c840d07be016c23d81f3064219bc71589d716c21cac07f84f3161a3ec42268ca30d5e342c4ac86ad1fbb0d9428f49d1a01e0e9c00e87470e5e0d542588fa9078200941a79045219a27164e889c51a3603fc585c08f1c8e274e05c87a90eeb081c3ba49d1869e0094866904502421264206812d07b60f7c02d847b040a1a142c3858d06d60ddc4e7c1991ad6128e13d84f30945182613d84f30332128e304851e8757403c00e834f0692274c4e78f3d16a20eac5ac8489074a1d1c3a287490dc61cbc39f86d11f520d541e083c707861cac07f8b0b2072128c4e88b650a5600941a784fd03360ddc00083690156346c04749d1881212244e889d5004a43341ec8463021a016c10382050f52439a1d5c01d1e7a2d440908499081a11ec33783ab0e8e1d2c39784d30ea23ea402d83c10df207cc07f844d0c66398c7ee8b649cc703fc0908499081a11ec33789d113aa361c1028b670f52125473186aa87573c441d59094a1e7095c04a50f18c86038421950e7a1ce025412b8b2ca1df1d1c74b8349161a43b62048ed2a1d7271c8638b5aa1cf025412a808f13aa439c10382051db5439e037805b021a0a8c0675095a12a2d92807d0e3151e403c8738a88a01f14fc8078a8a8a7f0f1424783491ee21d1c29f8452a01f123c090805b03e643241d68005201e1d1a873c3490e5629fc8738a8b21d30e7416ecf7108120b72873c0ff0242357c24c840d00b611ec0f9866f21ce2a441cf8f058a4a3c44782857aa1cf1be4090805b03e6260c4c3834f040a16342c387a907be0dac0e7909d02b209ec1bb84b1052a0a5c28f466d822a19b2872c1930ee9438e05b90daa1c3015c02a811f1aaa437e798819121bb346c1b650db80c637ac0199045033e35ac73750d98ef2152a86bc315068d28360318a0d1c5d435618a82088a93190c29385488e33093c38c4ce986aa33a42a450d38c66113264ec3b5193a023270fc257020e025404980ab002e00040ca8e1ea15b35b485650d1862e1a3a867c52720713fa60708fe8a19b0da41b684f106ed05b60b68018a19713e41b650c9878a123c81450c7839e090c36550c5a176430e3a3872f1c9111d62c885950b3a11d2232c10d08c928be0e48a2ea183059c25750bf8a4e36e285ec1c91af542ee24783ac8f1310343c450b989e20db285bc1d90c8642d629285468a7f0e0c397875706a214fc21750b38d0a18c2858c017012542be2588350a15b07e40e58216a15716341b64f218126005c0c04e8f81e23ada272c4a11d1e1392365c525039e07e47f087110a8e085c141857b0c320b0c1d886cb1e4142a612a8f8e8cf31d8c3b68678a14f1d1c379907ba0f64232852c66f0b29331e39a8d53198d428e2018f6a9847123c2018c22a143149481c909f8e8a3dc2765c2731d9542762938cb31c121ddc0028ccd1d9d426e122824902fd3f4e0f58fd2a1330e9c51eca3d0429138612282490b82173c270817ea12f02cc039808ea12b361c5b35093835e067c13d508f89624232079c3d30ba5036607980d8916f073c659908f1971083e109820f116d424604f827aa11f12c40af908d82fe05f412b81f0a11740ec3a25089816601cc0544da98972149c0e78da9000a3822843cf1109c61d2c842c4d320d5386670c8deea10714947045081880603841c24da9998e36a4767507f86320822835c52d20d536fe00b817a91a3095c4684125840e016a07ac0f51bde01d40498125024e36fa83ec1d91c01029609280a500b600640f9907b82be3b3a83ccd1b003132ce0e78cb2a0ef07e42bd4e578a4a395a096c207025a016a83acf6b0e89387e0f58fd089e7068470f419389e6064a839c07501e60232838c1eb202541be20980d6a0db13542e94ec99d920e327a9c0551ea6015a835c1f90af13f962098fe49d73104c75c506985462e7a833c01f01be418c832ccc50089418e20180df086541862fd85ff024211fa82ec25720b9417e0e88ac4a0bb03f482dc33b060141661c3838b0ad906760339059030606040ce81a9049239ba82cc067048a095482a505780ce415602a811b0f1541162fe85ff06d92e1e5c380dd01c62ea25c3cb8701be306277dc1e30b4613440d68efb030609148225053872a15a42a6856ea0a30ed41eb504f873e0eaa691c0451a460d4a615c01f01ba0a8c6158044a09b019c0ff8f2ca097100c1ff8a9ea0930e7c1ce8c7aa08f12142498af0a08b019c82081fb1cde410e1a081b7047941060338056a07f079c6824ea5872a3a9281ec3950ace0e2c224503b873a40e620487108667) (ReplayFast.packedGroup 6 0x330c21784310c66190c06d89d7178512d600e90c913ce26ec4f289e71aca26ec00e805f069203ec02381c914ca0e7c2928f111c121d1c3a58745097612d469a86f30e5e35b42698fa91f26297c53186ca94cb3e4c63d49e7803a432402f8d651cbe26ec1a48a65073a0e9c3a3872f1f520f0407d8f7b1c363cbc4f38e6f0f520de2532cf9300be386c7978d651cbe0074012834f14ca29845d18e6f04ce149c0e78ed11c1231dc25884f3219a41c41f08c1319fe16fc2e482a30cd6204440a859d1bfd27e61da808e93af3cbc70d8e6f0f52094c19c809505f6217415c49bb80be27e41ce8a67137612147dd87450e7e275a4ddc4551aca397c1a489ba94cf27e41ce801d1e7a017c70d8f2f13f20e7422a8d65004a0d3c5348a6709120e943a3872f1f5243341e08d1b01f6439a53ac39f1e7927e66b290c51f2631e24f2c01d073a0e9c3a3872f06aa12d47d485dd0e8a1d2c2698d6d0692397c6b289a90de634d44fc85252072279486349f9a1da2ea24f5c10d00a927a61ec810d1809275e02a80571ea604340c88dc5180927462938e089353430c7dd48ab87b230121bcc2550129069e15a8349034e275c1bc89d111562ad472f8d65152a308c55748ab93ae069c1bc8e5f1aca26a47c9853f115526a66b28e5f13ae069c1bc834915ce2a742928f9313522b821bcc34917f6373472f8379134b269429f8b7317de278e24790a30a8126965f1904916e242845f343799cbe017c1bc89e28a830e7c774437997f614fc1e2848f039e15041cf837914ea333c64645418a7e2fec1a489a50a82100c4f48a0c93c7397c6e689eb17f641241a489e71ee21d1c87689e3141927ae6e68bfb14ca298450649d7834e27ac57b89d10692397c6b28aa315ca100c4eb49eb9cbe37345fd8349137627ac242839d13f20e8a667c373199d27e61a487451d8629e453d8a0c93d72eb46478403073e275e24789c58a5a3d924ddcc79190a2e9c8248409134714b47758f70834f069c4d1805f137635944e28aae8a830d242a049c59df214fc55849bb80be3cbc70d8d83023626ec6e6853f13f627e46d089d7006526ee5fd89ff13fa34c24d1c05f1c363cbc5598a03140234c20d3c1a7134526a68458f70834f069c6b28e5f069226a429f90e9153926a602f805703e6015408d8ef91c363cbc4cf899d138a073c73784f3213a12c407d84eb9c7a09547c641a780be386c79783491b9a360c275811b13520e7429f89bb13ce069c16e89e293cf0e7416e89e6937726a46e68dcf03e613ac4dd8409073a0d2424485409353360c08d8dcf03e63ca45fd805f1352361a4d2c9eb0806123c2a041a79b42069c01949a39b663e4c5768d6515ca397c551840300be3cbc70d89a3134a39bc1338f71069e1d1c7158e579a364332715cae5078a123c4d289a30eae10c46dcc0db1c7936ce02f8d83023636a66b58bfb1b0f41146f590e09a63368486d49db84aa0a7a4ebc9fb13f2424a4e8c39f073a3e4c57748ab91560e7c57748ab86922bbc54f8ae10a4a07e420190a3039e22ac39687451cae00141d1842906a5273e2ff85fb08f927166d48aea8a9307642a449bb9b522e924d4cda914d921c620486098e721e1215ac2b50c122a0400e8871073e0e7458f8b191352432458b49a98242016c102812d069e43341ef83db150200744d58499081a0eac23d8b210d0a16342c38d7906d61d1c1bb872f06aa12c44e74871856a18245408b1d13522c6443882b5163a182454089a9163212244dd83a4937f3b4c3af49bb963a26a458c83490e8e1cac8768afc935300744d48f3d162d26a60908499081a11ec33789a9163e016c0f98f049353048424c840d08f6357c00e89ab075636cc3428b21092a0e8c3a3872f19920d5458d84b107b60f7c278805b040a161c4e748718a7e2c5a304c2b5135226ac50643ab8242361a15ad00f003a0eac1cf82b50c121ca68648b528c13403c00e83ab073e0e744dd82b5208a00941a790cd219226f45a68121025a0f7c02d81f3039e3b4484e8b4f096213c427984ed16aa429c6bc42b5a01e0eac1cf839d13760df4822860916b6275c0908d5f093210341ed83df00b611ec0f986f9137e1bfc3a38d7916d219f415a87351aa603fc39483d30ba6059c4388159064a0cfc10b81d9165d1ca671b872908990ad602d89d7208a00747d48cc906aa0f045b084b10e5603fc71b84f3161a113415a86ad0d5e3f744ac49bf93ae007469a872f1f5233241aa83c116c212c407f84f3089a3ec4394c6331a622cba304d00f07560e7c1ce89bb08420df4012834f219a26fc39a8ce71aa635b46608749075a35e424086091a3619b458389c503e6073c84e90bf0506071410b8d8d09760c0c80187290655271602d8e7702360f841da844d0c6636e2304c34f219a4114090812d081a0f6c1ef805b1b0e11ec0f982050b0e16344ed868506d6073c84e8377096218224dfd00f004a0eac1ce834f219a411400e8fa906aa0f0425889c4937700745b28b59024204b402d89bb21922d424ddc121003a12646c38b67092a35e4814874b07821d4407f90d31cc50eae807801d06920eac1d387470e961d1469a86f30e5e35b42698fa906aa177425a89d11c563cf44dd89bf0d962d4a715c9d1201e0eac1d387470e8a00741a48e2b1e7a149c769903907fa3a245824e2b93a2)))) (q (q (q (ReplayFast.packedGroup 6 0x3e9c36e8d531ada33044df4a6589321dea3bfc525097200a40ed90e3030a0d2409081150efe2b646318a6517351dfe08d8121023e00a40ed90451ad60f8c02b877f21c10f8e0988137027e25841e0808f00ee346c1f1850f86da143c1b44a6599123b1436a4a6180c636a2521d08d02be32e479f8c5f054210a475c90690029283675f908c89db076c363442984ae042c858908c862304842764185805207340148311030a007c02086d91c161d1c78886d10dba33044b083c5078228bc6a48731090212541f883ef08523e8c31990451ad628343bd8ae71efe002c82489d78a261abe0f98ecc8853323c6428c9702423bfc07f844d1c6e362402d8bb718521abc35680dd113d061600f834f030a076c7d386c71a92258436e86d91c1612c41ce8fa3078235b466086d10e8e18cc1d68481085212541f890e313ae4114278877b14c2356c570859d1efe000400581950a3e182c76681f321c9275e09089cf09e204b402d90cd09da07cc10283df042a06543bd8a6b0f5242a413d489d854607020c2cf2913ae073400f90c90ae613f40208d4912c21cc436c839d07820f1c24a83f10da2339c63c8c9115da13c47bf800106aa1cac07f859d1c6e06145d68c1f09ca037444e49d7803e43241a7812100b641140968205219a275c24a8e1c93af13c42768a7d13ae321a188c3110052007c52181db1f4e1dac6a489611c160e7c7d183c10e8e18cc1d690c909021dec6404a4380520c440e68a4294c706246a64a43803e01046a489610e621b641cf83f10da2325453d8a79141a383c57b43118052007c52181db0ed643246a489610e620e747d183c1090218cc188877b18ed290e01483111485297e0e68d3e94870d3c508837706d6138c0e6801f008235244b087310dba0e741f786c919162bb40cd85069423411433bc0631bd635ac50845b39c161d1c7b8431180520d3c5fd8377024211542b98f7500b60dac0f9858d1e6e22b44ab81cd0622007c01d80410e62239c36e849503e235b433b82bb050616cc10b4a2f873a122469f49fd9c322dba4f3c0ef20dd26ee19f80ed02b122de7208b9d00b6144c73b810d18ca025420482570562037400a477b81fe113225dc03b0d8e12ec37242ef83e2041429482ef02b11d6684286dc8e0b059c00c46f584a209ea15ac39f056914be1cf90308a5707445e2433387821cac1998b7501ba2f12294c10508991356294852a809301247884385873a323a0d3c36b014b015c0c88f528053069c01480a5070a017c72f8b9d16de27844ef8b9f0a4a35947e98b97002a41f43bd8a0d19ce392454d4385814a00a40d38b47162a2c0c5a48115137226d41a4872b16820e14724852e870b073c29287350e5a354c6608ec320fa3f845a18015054203b479940a58052069c0528e5f173a2dbc02f8e1b1e5e397c4ef89e11cde099c4dd40a58052069c5a38b15160604546bb8a870e562d04724873319861cd46608d53137226d41a78527039e39645a58e251686055c06d805b219a081410380a51a3638f2014c02900be015409086f50052359402f81a71fa6005438290e3070a2f5c5ec84d515591c16014805f023604848228f531ad60994870438580be3f4c00a81211aca0d2487183850e0a0f1420180e10c863d1c724470580be386c08d811f1aca0d3c5238a431cde3b4462d819909e603ec3d48255012a38f442e801700ee41b40bf438583b22b5c56a840901c2120c6c883848deb00a40d38de9024231946b28c5d14ae294c02f8fd3141a005456d84d581c239243ac8156805300a426a80548a5f283454344d5834e2d1c58a84d5169214944dc89b50692047c090811b168610241d090390e861ddc39686fb141a2a1c6648b4509e622da014c1a7168e13545a48b150a4a14bc0318a87069207e40e78ed1213a00a45a284b10dea2d0c20483a10e861c4438286fb0eee26fe10a8195116d1bd64dc89b50932357c206847b00b60f7c37c820909e60634846452f80c62a1c00e8525137226d41a4811f0242046c09f8131026e2d0c20483a10e221ddc3968e4906aa0d4c6648b4109620f045a2808f089a13cc517852e8da707c447344d5834e26fc6bb8a87162a2d1c37a8e4d00532d0472487370da60d245a3852708061cb4388873519822c547688b45039e00741a78ecd1b1a002c0af8015005600a40ca80ab01fa095c846808d012a13544f2c07707ad1bd66bb8a871da22d1400e89b9136a0d3c02d81f3040a081c86689d71a3600640af8ecf0dea339c1a983c101fe439a4ebc4f10332126420683df07b611ec34285870ba6135425149bf834e26e44da834f023e048408d8b43137e386c4eb8b411cda2a1c7248733198643340ab8d1b1b71275e4dc89b51c3639bc1a78deb219a346c07f8e3c937f069c0318a8700a204c4090811b023e26e44da8b15168e0d3c7688b4509e6064c72b8e3c9377017c70d8d65172e277c4f08fd3002a149c0e7864301f639b471e82551536005c00e8ed119d22e6c25884f302fd26961518fe08d970a8431982fa8977065484744b58b0e163428f42b58a4a15e20d3c2b5034e26ec25a84bb0692397c6b28f93134912ee7c984bb073a122429f8d651cbe017c012834f06922dc420486cb00aa04344df84628d970f6486644bb9aca397c02f834f17c627fc4fe8b731c920f1424784030e66) (ReplayFast.packedGroup 6 0x8ac033834f06ee1fe2214c1d5044a08ac0f980670a4e007c6958c2506663e5c5d9423b945e3232115c22503aa08ac0338429035a08ec2e74429835a019c11581d5044a173c2d38429068a07fc0fd81f3003e3be48228055022a046c3898e6f13da0ccc50f45cf803e0d2463a852700821b5477c80551926045481d8bba844b019c112805684770d142d3823a8a5f038c06e8b96844b1e1c11581d5044a1d040f980670a7a00ec1a78ef9208a015408a852f03be0cdc82b85d10b96173c7bb853b0736107c1c6452f8a4a007c297801506662e6c6758a9a8f0f0754292801f043e38242588a548e83149400f8e09097214bc63744ed9d86038c7404225835a07fc0f9852503aa08ac033801f1df2411402a8115044a13b41a285a70e26415c29780150666277a389c60b1cf604ec4ed44ed89da02fa112d04500ce077c2148e090962089481b824520ad13b600f852f146d13ae0748a428457438c3a0822b03aa13ac00f84ed0f0e04540338e1b149e29345cd8ee10a4e077c53e44eb83aa08ac3a084eb18da1c4c56e44eb8e8208ac0ea801f210612c425c8a4d149e019c77c805720ae318c0f981a90ce60e84275878c8457438c033874103aa08ac53d8703069e0ddc349853d0b522bcc25c860312a6335c4aa422b803e0d3c012903113fa0ddc3d380410ff208ac70588190e8e1a941d64a7b803e406a4fec025097527d60ef903693a30ad445bc4d30e963c423a0c74103aa22dc31d80671df2015402b8115040627d42439067145e2e7a45bc74103aa06b400f908307de12c429788b68e83019c38181d5003e1d044e848278e8e413a3a0c1ad03aa019c00f901114f610a43a089f5145e317c00a852713fa1cac5cf4741835a019c53d8429096240440ea801f0a4a14bc00a863d0a8e209c3bb8741202e38c253dc4b114f5209e4138c5895770cec6b748278e56209c5cc8a7d93fa005253dc067208a015c10f819c93eb27d46334a55a08a06724f7c40914a927b64f689ef04f529e631d90b489d7098c1328267149a293c06d84ea94d7077c11a4a6987be0db2533c4990a5129961ff842e94ab41d47884a5389c60ad2528c383085d290e03a8e3c946f0ccc5d046b582ba1ad42264a01882601e45004a0d99121b746a98d0c940303fc209807100ea408a4fec63d01ba358a4fcc3c11c8127d624a873088530cec21449d78e92413a4e9c4b1157523ae2fc85fb0d8122de00a882783be211a3bfc1d519111dae2268a370d851abe0ef905c8a570b543f944ed8a4e34aa25dc377104d11d679d83a68853077c11e43ef81c634a21f1cf0f02b10f0e7e880fd04ae1e52199c2a301ba070474041a39c161cbc0d142ef803e112422783c101b6348a153c41301f2113a0c2c25720e500a617781c9030a0f0c5ee8029003e438c559852b04ae03f471c84b106aa339c3a482a71ee22fb2153c18507862f74014801f05de14ac07e90e31566072412b8e3909620d546738749054e3bfc5ba80df17ca3f9c6bc8bf885df06141e18bdd1402280c014801f0076438c5598961008228bc1e083c50db22fb45f286d119ce048407f849906aa12c428983e3075608145fc89d3092a0bbc199887287c70f0c0c2802917ba28bc5f6801f008225841e28be501fe0484206849908f61be41e08eff16ea2994705874700762fdc685839f1ef21ab41d28bc507de03740f88876878f27e41f043c3805207541e1802907c600940c2801f069e3c6c4b08041145e0f041e286dd198210a486683c713ae2fac5f184f101fe3b340f98474885300a41e183e3003e010436e8cc11fe228bc0c28bef0a2607cc1e38ecc87c700a40ea818521c60f0c0148961145e0f041e28ab1155e03fc24c840d1c66112a1e1c02903aa0f0c0c28029003e258402083c1078a1b745eb8cc10e562dbc1e38f3f1d9a0a8c0f9801500ae016c09b88d0878f007c02086d90da212ea1e1c185155a27dc4fa8029003e00ec0ea804112c21b1c3b586dd07820f142588bdb19822f5c0d98429211a07c400a815f02ca060c79f8255054627f20c2c029030a438c1f18adb069e295c529801f0786073460489610db20f041e28ce718ba0d5407f84b1219a1dfc0e68a5714a6144c27681f319aa31aa1e1c18507c600a463881cd030a0f8c01490e315b62954528801f069232244b086d50db20f041e383c507861b446738c5d06aa1cac2588b9d0d5e319476284d50336335400081f3015622da357cc890dba330452b8a53007604842898499081a357c0f9847b07be335437c8c6b09e6283223ac05b1f7a046c1f083bb08960e2423a44ed825a0f7c2898ebb09e6095405c8f8e87c713b41f1802903b6438c1a788eb1912258436e83c1198241148668d6b1a36391c00c815f13a6023c3578e7691d713b41f190e3030a23ac01449bf81fa3ec2475c997132a076c1a7896107820f1456a80ff219a1dfe68d8b0a89db00a487183e303b625841e086c70962048401d834f208a04b4866805b07be35ac1028ebb0f520954475809501fa07c21f1c02909da12e4258802903b6438c0c2803b0efe2b7452c8a5b18da32244b086dd0db20f041e28cc10da226fc1f1805b03e63b3425dc00b02be12ea1f1c11b07c643841328f52937f317c52d8a590242357c24c840d08f60f7c37c84f314851dfe01481db003e00ec3bf805b03e6)) (q (ReplayFast.packedGroup 6 0x59c27b84ae880310040e68bc2884b169432a9059177d07fe0ff8b2900be07820ffc1d503fe100603381e083ff005455f801b0082382c3a386d90da2285450c8bc303fe307466a8dfd03360eb46a483051a7200043b2802300420a1420041ff8a7a00a45ff8e0b0e8e00544a6878e83c32afc0f081fe884703ec47b41e183c23084211839507320e446098b2917fe1c0c6088bc2884707846108c1f08462ca427286c7002a006c80a8fa688470784610839317fe1c0c01441e1884a108c0e4903716520e4c5ff81e10051108e3bf842316511dfe2128c1f07260e5c5ff8c1300520d2400a839f074e1d1473290a301e22e02211c015084a307c292801b09ca2ffc1c78c131c5a075436a8e0b1ae21edc7b587470846349a272c2250051109600a839f070e0e541cc839118262ca45ff8e89170214b47bc41ff802a285c2728bc30efe10945ff870318420e7c788874b09a6015c0f981ff03f614b42bc84e31cfe3f541b682671cd1109641d8abf09ca2f0c3bf8015183a216c594801d0692285c3818c21073e3c44603852d0e8e1d2c3a287111c161cbc269805707fa03141a981f303fe07ec1c680db084a0f042bc84ab1826140427f8fd50a9a1fac14d883c907713945e18efb0efd1e3e7888c208eff005460f84e517862afc3c78c211e221d1c705885b0efe2ca23c7c4e50d8f1c0c5e144e584161e3c5ff802919de2afc3c78bff19da2ca402b81f30a7a307400e8015039a25846a48cad0d8e17741cf819709ca30842cb84f1107533be55f878f17fe082c014805703e61e946768b288f1f2afc6778b290f1e403c60e478f965207341b790370f1e308281bcff30029375e2928dd71d513d8e2928f62a06713740ce502399ae407c1b1500f80ae07cc3d24f998b0a3e62236c46d1cd130461e28c1085a716e41699092a0173f7467c4ff599f23fd47eec69d1fb93fd634a89469fbb1a8c4bf45d18d2a1a6c4a0426f84de17441f04fd991be23ec34c88fc9c971b646738e4a9f6316240c884aa81b3107406c4cdf80be337a5dfc655177d15c624283ff0ae13e462588d1c9c87019c1018e429eff402c6594daf881a36ba7bdceed1e4d3de600f834908061c4436a8de29ee71ba43a14f47825211ea79dc2a31021377e24d8dde9e67195c7b94f2188de42aa773c36d0b0a20c2442c0df01891ade0f9889c81ef03dc7f14679872a3b9a288c6b70a22183a2e2c51119ad17062fb84a10cf116e62dc85c485a717442e083d6858f0b4c163888510f60afc43e488585a20b14442409f813e0152410c69510413c6e1158836895f14cc2574f0b871e3c52782c057063e01526f1c0df007d1bee06e81d7008918462f186108dd31ba437d8de28187382c716800701853bce0808c0a849717042e8824504960f5c0494eeb9e221d1c6a486f31dd3001465c4ee18c22147a656c2150dfe1c046b686f30da21d2c01583a7001632b26dcc0ef1b713b4629883951e293a060348cec9cdb01b40144bb997721c82731c24504963e02704c26d04c2382473181e30375398e124824509ba05fa6cbccb903f2365c10a4e5783da0be2267c391099e159a71ec37b1e8138e60f68e089c67082c0144805900a203416488209c570e0c21a4e1d83aa386600d8d489bff042c6ff4e098492091426e81808fa301843e84cb787220dbc65b4dff8cc2091a6fac1d11a7d37a61ca8cbe9b9f224416488849b9b34d46864db9882640ca615c01f03a2011461586d5001e044e65481128523023c148809289db07442764db386ee36ae1b48fd920f136a60068f6a9b23006c80d4a7d899614ea157cca903a629f40f240d980ea0abc06c4d8d843a016a6c4c6c30d7e182c341827a9adf35bc02a4d878c6635c26c1cd411e4d35be113805a9a830f842e48ef28e4f39a422844ab895613ea377c6ef0e4d13363a58f50898313342604d31821619841238d2b821634a674c8d569a231d2c7dd4ceb8252016a674c1d10089333e1c78e350d9e12c4265854304423c2a664c6cd0ece12fa153c395054d32de267835a80970e640254c97894a1e32648c2a11d7120a62d2882888cf348423347798ef23aa211dc1d30475321e1cf839d16b530961a2849d02b9308e1dd83e095e7007c705872f007e0d541a980db15e50cf60f385a506790a9e33082a697d7170c6884bdb81fa095c17b4bbb879601dc0474ba384ae2e8a063c0c70196003c1c181c697672ecc06e80e3174d2ece5c280df182d280607f8a0085e70bcc04843fb892a0fea5d1c35506a612c41e08f2096170d541a98af389620f048294ac78caa127481e49db872a15a482c89db089d29f61518a4e846f079c1004235846a054c11b4a7ba08e2b842468ae894ab005c70881430125293e1bd837d1bc5290e84b8093049609ea51bc40d01fe2b1a4fec01f01c641944fe4a1f81fa0cec0ae49fd8c7e36aa414c655093a1afa3e7c82907e61f3a4f6c1e71f21277e1c5845093b7036c7fa481980ea03a404647f99a820d523c6c661072a15ba2e2c5c507ad1e1e66190628403198482941fd83fa080219ec33d04791d0615c82f88e270914124817a8403080413d45cf996e18442f18450885335d4552423b85463cfc00780c6845719bc6fa869d0d3e20ca112d0e30f3e019c214901d045608940ea801f0a4e382425c823b18d910a621481df03aa) (ReplayFast.packedGroup 6 0x117e41b882b08be1f925b5c5f90bf61ae2588cb111c0e0782588c63f0c7a30fa554ce4709f527ce0e98b2292ef04e40a7805492e702dc1bb45058a0a25dc4b9405383f6014a4f8c50d0b55019603281d903b62c8a3c0c78116fa2ef4733801517d201745be8bbd16d62f046ab8dad01fe2f845548b11003627cc4f88bb297ab3cd41b64b6b97d201742418b1117c22aa400d8781002a0e741d287471c16378c7cb8b6a96fb2fa402e8be1155200745be8bc1204e00525bec78117aa2fa402e8015073a2df40144be98f023be25f0c85b033e06bc3c089f313e239ba5eacce116212efe29c838c8f03018c02f8b11155200545df8bc1091e1e043a680c48f03017c5888bbf1782036c06f8b6b022a3a24804838700b60c643c04bc78b0a016a3bcc7791e212f0e2088e3e977f2efc6b28b10977f00ec00a8bbf177a00a45e18b7c977f2c445df801496fb0d244f989f101fe1cac5b58bc500ba10245ea8be1017e12345be8d3f074a2f1c0e4874715e6196c257822097c3127432a877b0782350a5bec48d0ce6413c78e8b7d09c92f561ca8a17071a02fc291848d1ec92f161ca80ff081a357c3b8838d07b612925e1c39f073a2f1c02e8ed100512efe6ab83711b5a355c4f989f11552006c07f8daf00ba2ece1ce8e95091207845c2c1d51a7912f600e84bd19112e063068cd70bbe159a5bcc6f31da607e4596c0131d9d2ca66e585a8956f189c3444a0982160802503c3c51c7a3cf24fcc395081a195433c844f078227e24b8c3491d8525060028f3e923f127432a844c918b247c15e8940918717342e3841e87af17342de83d68a0b141446184ff11891416282850312e11e0667f82b300ea107475a412b8dd21e02081ced51d5503de20c81031d1e04ac07b8ed68e7718cc86c43f9820e3f8a012cb2d1642009439d8be8804b0fe45ea8025072a00a2012c02517e228dc0128bf1081a0f2c1e983f917aa281c5048eab005127e606d8d248e770fe45ea8e4b16421cec1fc885717a91cee0128bf101be3bfc5bc43f987f22fa45908be1004a2fc477f8b790e762adc20088848e7700945fd8bf087f300946d78bf0804b2e041fc8ab717c200945f480b700c61cec4fc8bd487f32f841ce802517d211545038a09093e3d443a38e0b110a03145bc80db01c601d474b8115017e00640698b29031a1ea2197c6df1bc500fe03a80d305490096197802517ea219c5ea8b2d164200fc5f0432f804a2fd44338b84804b2f845968b21073a009455b81b917aa0cbc00f83f917f10cbe0128ab703722f545968b21007f3dc4517874703922bcc3308fb2804b2cb459080ff08aa281c504802500361cac5bc8f710e8e382c397803f008203740e480bf065e346c5d98d2b0cc22c2c5ea4bb380522f5412b8f80865f072427e8a0906d20ddc698832e970b00a45ea45419ed615025c0cb21165b03ec751805f005221245ea4b2980ea056469d900893f3007c7dd87471c161cbc79c835313f22de2561cdc91e152afe20e841b09850cbe0ea8bf8851f0914147827a865b0c8473c425d865e0974196490d85be0b344864a238d3a231a50ec4551ab5244e15f82d905a2244a50dca1b19f23f744a4403986e200e20ffc1d103fd286e3378ff48ba31a742e84a17872a2efa0d0c2851e3d064e0d08192866f077c19b45d5a08a415a1f5c3030ba90fa61f483ea895f13242574511852e144250ac07519e90efe20a83be93db16944f6485b80c638ba236c5e320a1029e053846c8ec30e843b0443f887e4062152c0fd1445090612082a489cb0e8477e44238c4e0e320f0c0150846300442d8a151586078460b84e500ba0e7450b8f551709285e50b8bc5143304543c14a178416285456181e1182e139402e839d1ea21d1c70581ff191128562118c0111ef0dc46d244e589ca2fec56144e589ca3e4c59644e583c2305c2728401018907862118c0103c236bc02e41e1873a12241d287471c1635945968489084630041c7845503c22b0c00d804111ee019c0ff48f79aca2cb42118c01071e115484f81e11586006c020873f073a015c02a8f97021a2e142048fdf08c60dbc1ec8dad06da336438181fe90b7398459641bd807e010c20180030e7206f4066483b80c63e5a3c7c41307a237bc67b813b1c81108e014806708461c0c61444238052019c2118ef900b9108e1cf8e6d158600a42118b2d003a28742448d3f074a07243a3872f06aa12c40ce4423805201ae03584228eff017c363ce1b1cdd139677f8bb28803382c144c747217507fe0ea81cd178907a61d483c11bb9078603181e880bb07fc0f0805d00da2f0a02ec1e100ba2ffc0d983710ae636aa0d9c3710366135c01c8e5506c1017602e8b29003e012400a405d83c201747408c1e80bb078429e8e6d17fe078450b805d1e9107fe0f08a171842286c75e41e183c207fc02f8b2883df07bc6bd41ff83c22afc00d81ff008207340338bc283ff382c3a381ff183e00541448bff09ba0eb42478dad18250a2655f86d91c161d1c6738015003607fc60f8a1b142e0d4c1aa83c10962100427281e317863c446108531095e1b1c60982891d1a30742ad8cd5075a07cc2408e7708991b1e36c8ce71c922afa272c0150db2339c55f801b06aa12c4705874703fe307c50d8a171e22308425784e51c92304a272c531072a37a4753856e895f))) (q (q (ReplayFast.packedGroup 6 0xd243a1429985321aa2332c61f0bbe1ab433243f59a0e0fc41fa88ec91cb10647a345e183aa37cc716425d9a2a0972174c2e9185108a614a8229068d14462f085108e37351c02140e581ca3ff2376c6ed0e3517f62fe819104f523861c884dd0ad51f9e29386dd0daa33045968710845b18ec249822c8f3314c42cb858e8f132384472403d807a2a6a3b8c4870ed70f147d0473b8cae095c0f68fcc8e63007c7258fa68d530624656459f83da15a210ec6610439152e0af8dc088cb07b464b44398ee2277a21bcdad113638fa1f1c4110c46114210ecd050ee22f8201ec03d153a038c54b821d03da00f454e80e3152e087421c843707c62a6425886af17122a5221cc4371532007c1f184b10cae2a9c24987f8886f13741f1c98b13120f8c8128bb31532303c7818e3a885704840ac442584ae42c46fd43e3931626241878bb315310c3e326865d1cfe13741e687e71bf5087601e8a9d061e123c10e430f807a2a740718a9704ae036c187833f15460754319842b05f60a841d687471c161bcc4a08040861f2a8c55384930c760872116cfa30f5d08765518d931a1900f606d84371542119454a821d1546089454c8dad1b5e12c454f839d061e2a9c61387471a6a00f42a586330c7a1abc54b403d9546036c01e81dd045a2a5a187c465152a089454c8dad071e0f444c58989093a112c2078bc2843b2a842328a95131626241ca8439154e12741a28a17084a169476e830f0caa0e2c20684110442129c3b583e30b2208740ae44399542119454a86930c0610e41e083d1203e2a641bb8955003e0d4c2cd8ce713ae2a9221ccaa108ca2a5424a83951316262451b8a9f1ee21d1c3a5872f0ea210e42cf8d571532007c0f18b0a8b3f3a641bb44399542180c34983950c66196c354860d0ce62a942cd853108722592232c98b131211945518d5d03b62a646d683d1071e36bc71a84b109962a7c1108f710e761142232c1cd072a11946658a9888cb1cc4517896109021e2454f44379316262406d84370982396c5538a99003e119454a84950e6240a43fc81c903ae0f042588a09152d119677d8437954610dc54a822510ce2a6221bc20b10ce00a454c43fb873a309a1e7c96512ce1a8c49e422d95422a6c551822d152a076c6ae8d4915320e747d1838f1a962a7a116caa115362a8c19d822515321e641e78b2907fa1034208843b086e2a7c7b887450e921cfc3a783fb154e11943b588590b3e1af47878e7502b608b446d446580ce30921fdc489073a0f04349860307f6407c49f80ab12d61a64232815896532a8c1128a9915361e641e783c9071e37345948aa69b9b12747fc4b2995422a8c4c589890d26180c80f81df03aa2ca447c47999546089454c838f0f32112c22884990c662a7c7b88dcd0e8d1e661c7898b13121e62260ca170b4213021f1c49d0d7e1dac1f142ad855a0bea736c4890f5d160e2c186bc9ccf076c6a44e5599ae407c36747af8f5e3e9a729c33f1bbd13062608edc9c7b1e147184d4b8c66352a717c3c91c0f088476443678bfe17f41b3496f844a07821adc38f081e1044261835b079e0884277836a92db1d1c4a1c1c915e5240e4b6896f0d46250a480c4f7218123fe11083c91b923c9a471c6570b4215a22a7c54f0abe0e32470c8ff11c61a5447048ff8d3a1a6447f48e59206239435189009c0b19845f042f385e6023a372c00b0dc9380600e8c2c9bf707b4322402d87fe18ec016427184e2098c0dd49d3803e198468285670392274a238c4711f3937be15c82fa9bbb10347ff4abf80e20e1c55f835e9a8704540748e891d8240222dbce89022a03a403385b6913701dc44d48a787b60db244dc10b04ae0f2c04948979136229c34f889691371a74353889a8ee30e2c3b881aa93f3125c4fc48c78c06231a69dc4f906d51d663ac8c08888f3c043be444383a2352221ec52703a63802017c443087a111c0174d39873e20e221fc3cf087d34c60e68ee9181134ae00f80df08063d02690c3911c760efc0814cf98c861e8a67bc37706d133d61e6808e99df0e740e68d3c8de307343784445888a10e2676c6ad1e2d17ae12b85ea995b0c7c8484c2981a21baa2b6cab71a3215b2610c1cb1fc1307e1e08f90983b0ffc241843289c309b413081bb09c1305e2348e688a0b184c282471384da09840dd8712982712640908d8a8a1b0da4286836c8edb394c3aec4a10eda1d7425f4c07864e085a600c0c31eb12ffe1ce8d4897f306ec84d4101820221225fac39d091a0ea46908462902b202c15e8814906f1254012410389b2040a419c833106a1a5441b4bf1839e07545894b2b96b2073c58c48898fae22243ea489f912a2cac44f47f18d2a1fc25f4c5af09a216b25f0c9df1a092f0618b868c977b18a465d4b21964218ec58e478b80522f4213cc2790f152ece00f90c8861730240e68dfa85530c2c1544889841a1f4a43bc889114a0b3443b46978d421a5c4534ba583c2072c58e47e782ce174a3f1ca9d1512037455e445f8f02038c0708afc88b30e1c23d445788be11643f384570fc520be702805c88b702fc02e848d0029116622c845b105d0cce0e8833291531a6c4544899912e226434a889a96571a844504b0996122cac0708b4e96fb03740718ba493bf0e244ef482b8faa1f6416687e08fcb1f9440a82cb0ffd1f9617082cf0fe9) (ReplayFast.packedGroup 6 0x35ac298895d12e62064046809519fe005c039807702fe424c6d3822910f6016c446837706d60da42c689271126286c44fc88b017d22365d88e6919ed21ee6d3887b02ba029c67b422992ba08a41a1833511033294656487b8a7a35ac298895d095e04f409f805102423b7c43e86c310f620bc44188811117222c4468b549117038c06e8baa91071b0c05f8881891a0f3a43ec5e91a1d21ee361889f017e02ce445888110fa220c1f5887a815301cc05080b3014602a2297c52f1f9a2d024b9c97318f93d665a08f591685415e74980d4a0a32174823cd0719ed3f2682880a89b4f11b467b4c7d9a761ea25d8c67f09361b02587c14b129d249e2f4905092332ec45ae8fff18f9244e4b489650d3a24f2446c0e1161d221e4438873057e223240dc05d017e123440d490d8b1e0d9423f48d59c8e09ec050836921120dda41acd0319ed203e38f88d5121a24641628926900f41441b447fb9c223f246d3471f864a244c46a42df900e1fec16f82c5106a1c7c4074fc19f820da281ec65d0add40de31782b294cb29947dd412382461a1c23e40f18b0a4082027c0f1009d40a6349849ea0333a4c65f50158fe61fd415e87f69f430e447d08566a01f07cc7de500b8e2e2212378c48f0de12f261ce8bc90749402654c81f306662ae27ffc0df08060ac245fca3d075911861ec8460917b0dac45f88bd0b0a3ef27fec00310d9216e0ca885a9ff310046f14ff580de006228ac65d05f50cf619e85150d753fb607186509ce335b47384fe98a6229a408e83df09ee163423f838720b219747ce4443803e110a7f1c0e10225364e0de874692b7095c07e80b112b5044e20183c5091e364c089843094cb1d1c3ab8a649fbb2f2c58a8fdb16dd3f5e7eb905a9fb7007c1994fd583da404a68bc6231a2d3d6e20180df1eb530765df86d48eab307456a41138eaa000c0894fcd81c22c0a7d0cfa106c53ece0f68f39002e19127d1c1151a153e863118e449f3b262465d4f59890e2d2a3cdc3910a621e6c2b5856f0b323d627c8c07700ea107a7c0c8c307193dae3588f169aaf188c6ab8666925b059c382817f125a01fc04183789eb3188c33347cf997e26243e74f5587fa3a220dec6e31c16037c0de4f4989ba167a7a3c03d01be1f8a7a0c0df0079325e0e68c969e7f075c6034f319e62016a072c2cf01c93ce612b8fec9c07076c7058041000a1bcc69a90bf1e7e0b3c7014eeb839a3baa78fc89d0da9036606c8e4520550c3e73f83d5079a12941c884dd061d225e0318f529037225c44647e98fd2084c40d459f8cc2167a0d5c3d3035510de1e883e3086d3c76330810b03da095c17f830106260ae23c6c1ed0f193c3e32084b70a8539f61ca85991cf929962428a649e0710747444dfb84ae03f40468095002e0f048578dfa9e03100c87849058a6a241277ec52d20ed3b562968ed49def01b454842a7893a0a9a774c4b114153b760338ef69db710441c64ed7893e20c276acee51dfe29fa11cc1e704712bee24a8afa9d9b0f4471b4ac78b422b1a715c6431c56329a6d2c78d0f010dd61ba8da49d93006c7334df18cfe37c2761c1db0e3508ce1ff848504663eea261c67d09853b0602f8fd29d7b19545b584c09d6b1ea41bcc3791db5365620186431b2929463218a5120f9241620b838c841b08344824eab83da211a753cfcf0f013a660b2907e9d2b0e641c98c3e9d1f38a40144e7d8a6239f2746c3971e293a0e34c88408873154421c4e8183f23b3a73cc6231977257465d838c846308c410b4e5b8b36079c3268f189c97124c3284e2f8c46107a187c1ed061e15ba68ac56f0c463452239c4730845380e3798d35217e030c7698ecd1e7e109c0fb80e49be707b47cd4ded9e2237763a38dcf9c161bcc6984dcd83e60cca374c1d1145d1aa637486a89b833b4c7ac42b78c5e0ada6dcc3812101364e1e2848f1e8136263c2906a887f1684741402f9c6a0e3c1af835d099600bc21f8e2e9abb13742b44cb581c632d26abc5bf083d062e142818a9a9734d421e4d1582fa060c0b385ef0ba5342e07490088c1314b40fc86091c612aa6190858d1a150f5e2998c0f07ad0ef61dd83bd197e2aa2683c5ed1bd9040602f8100902f00a45e746ed8d321a7442142a9901e205c34d881281cf030407386ed055134161e4844a831f063c00c4a6386423cc2211ce0308461a322c1c5830d85294e02b81f314a60db2111c22314c5338e7dd89710e8932b60c48590845f00c411781ba84d309a413a8346992f07443c04c2b8bf217ec35d4c2784ce09dc0dd42af81c20aba4d2c1cb13492fc60828dcc892f125c6ee4bbd8bf62ef2486c2d912192f86192900a9417007c1aa44c5898a282a0c9c205032511c61dd8470978723ac6c44bbf99523fa2157cccd055d2e2606e8c2a940336e450042e386260a3417183468e331c6415445178a2e407a373cbf10dce2f424f9cfdb03aa27ca5bdd0ad0e952cb600a82a317152ca618d805a954f015c09e805a9543099467149e5a0ca10ca4ebc0df16f508ee37186f30475031e15180c686a7007c1a987370dbe33a24c5c3c51a55262620b8bbe82070e44081488b9b9e0af416a888a928319ec31844498892022c22748f9812a2794046477187fe1dc2412c4030f451f3e20a8fc28ed31f3c412474391f223f434d88f08d5b12b43b4817e8d53)) (q (ReplayFast.packedGroup 6 0x20743fe82130fd508a6298831f12ba020426d84dd049608a44b9825511f1146634a896887d7145c05f82b70a321fdc3ff83eb0fe9116e28b845a88cf207441e869d1081116e05f82b70fee14ac3ff42d98fb61f8416c87d4864702fc41f883d0d46207216fc0bf08b620ca16ac781017e116c3f482d485a7346c1b4428d85a240520accd3b1f81045e35f86c30d02374205bcbcd01c62c4a059c01505be0b4a051c7970d8a33fa044c28d027a435c02d40818f3e02046b585990146096c12a879102b202144bb8089016e39fc1bb8d3b06ce1ea40dd852f0ab212bc298853d0ab6056c191831b022e145c059888b08cd156e2ac813b093e15c41df86870ba6145c14c8025017e222c18c87d70fb608443e94559826e04920acc0810b32028c0ac852f8ab2345a0acc0a304aa35ac0ac90450d8d146640988430586207a28bc8230dda208440f44738fde1fc43f644678fb21f7c3f083eb0fb5056604080a302b2022c73f8063035d0b5647a88f30d4623720d7c0f11ced056603180a302b239fc3cd808302d9056682280a304aa02046b5847302b2020c7238775035d05663cf80810146145c8128e890a6241142cc879104aa096c6b584af011e33dc743807300ee0f640ca827119ca3aec2e98cff02b2144c318810d0cde119c22d82d50a5e21dc28c86a70d42224228ccde5056e21ba16aca7b05aa20bc246889e85ab21dc28c82d50d4221e228cc919056e0e74242871b16a9119e28c88870aca119c4174519802a0174233c3ad073a119a28bd04504aa35ac0b6807300ee3aec67b851307c111ce0788fbc85ab12342498b4d039a2f8a15bc025039602fa115c01f1a4504d644c869711522292051ca11014502ce00a80bf092a1742051c79f016609c425780810b324114051817f030615742ad80e9197e0adc782813514a902ce059822b00a9021e0438e7f12e50a6620b90b28457028c0748cff010239dc2c282991cee16142cc9045095e15742ad81351cfe408209acd6b0292052c73b85850b0e0dac81085171c8a26246ad85d105aa02fa059c0a301d233fc04080b3014604cc09a8131010216643cf8e771c3616142c38d4d04560a663cd90208457156c4028768816704bc0998135026203a467f859903063e3c2ae855b197e201405f8473203e08aa051c0a3024a028c3cf9045010216646b58893030205fc2ae8c2719ca35ac65f805b0b0a08141b687a9012a305c0ac40a3823e028c3cf9045010216646b584eb19fe200c0c0817f0aba156c67285191ad6028c27585990a7a02cc6b580570b0a0a641b68095014e0572059c927027e048421185d101661594246882e816702cc3244803802e3eba275c0751c8e13aa093c1270249174648185d112d61a6449f4769845602fa324c81b002908ae11588228ae301d482b44bb892a123c64140818a62257433b808085a30b441628f8685a3200c168880c85bf1e0402e857111a90b5616a88c5125d0b5616f82d50592248a16fc90f05862452169c01500ba0e742b8871b164d0206298831f010102a61bb876881031e7c3ca80a9111a0b4c040825b04aa01fc045808500aa1794298895d095e052c73b8cf702da3aec1ee856907be174c1bb86491ab625444a583f310a502063cf8795111a14c44ae8973110202046a68da71f1d0206298879f0f2a02a40748cff111a25744b982d31106020416f84ba910309940b280bb02fd0b7e1e0853112ba1e7c0a4814b1cee00640f990210b1a1b0416f81690ad6116444042dfa04216340f9829f1d763f241bb85e91eda286c16f80be91031b042b4863311a600547ee888103961d0a469c6c11442234c4888917058a2492469c8d311b20af446f4a218f02017405f8a650e8623560e68b26910702a4074879f0f2a2234298895d12e60b4c7c780550a621e7c05d829519fe052c73b8cf703e6220c2c786c106ca235400a8fdd11020c9c49c48d582961b0446a891b12520af449c48d5817e125458748838b1a4082440cba118723f6c5a542df976a2bd46288b63003a0cca169c79f01520b7c3ca825500fe223472382d285bf1e7c3ca888d0a6225744b982de8f2b09b43ca42df911a22046d3812101522204040879f111a04cc09a813101d233fc298895d095e220c79181f3193215a446a86c1144200547ee801505be3d640eb901494431b0451087fd12222072510c05d017e123478d491185a20afc48848d58b1a21f41da836c910722340bf829f02ca0b4a440c88d01520244039807702623be440ac3e119ed2016402881505860b54401487b91060172327c6c30cf6193a3cac26117f10b4e1bb8fc0815314c418f80a8848b2c245be8b8301be3052054c0a9048a223416945658a5e005227cc27b06ee34ea169c0a9048a0954114c53112ba06bc039827b1d7613e42c841af9c8e355446a40bb984e22040dd40a9815214c418f40a98a62257405480bb1c12223205dc79f0a62257405480bb184e21ec00a84af0a7a092c4b98819011a0254297801700ee369c67f8181045202cc2b285e90c46174a05dc53112ba426c0bf888d12e61e52054ce730176067c0d78a4301520b4a05dd09b02fe005c0b2808d017632aa43dc53110f60c7e18f8124924f02fc44580b2863f0c8c18f859290f735ac446853112ba21ec0c08893802e0594510488d8a6225742578fa090f7) (ReplayFast.packedGroup 6 0x1fa042c9650a32259a03fc07f03da12bc29880850122048c078807f012202241c883771a7606ec75540f180fe024404482651faa33c47d940918112021403f811709ba0244044808500fe15542af8165023a03c419c807e823b155403f808902ca157c26e8091010a0474078ccf70a62257426e846b07b603c42c98fc306320a6208ec07f0abe07b412880fd06010246042807f03da12bc2988091023a048e2b78d6b0cba193409190450ba5048e20a838c823b0214048807f0112045e0b290450f9d02460428391012240842c285128123021423b807f0112059404881ed0ad21974257864d0ba60f6c1c88cf681e30f7c27c40a38f22336c0c1409180fe02240b2808508ee0e1c04886870d0a3f0c1ed90cb08f2047413d833900fe0214044816501221a1c23b86851f860f6c865838708f2047413d82511e96157c0f6874081230e1c6b34089810a12bc298859b1ad603c40428d6b0a62166c4ae870f00fe07b425780890ad2197432685d307b633da044c085011201fc2af8d6b0e1e166c0f6837701463b7c11a81770121028e19d85310b3625740f680a302960c047f4825103f9028e11e833702d6028a044c0850a62166c6b584af011203c672884db1f390226042807f1ad60e1c298859b12ba07b425780890ad227d432e864d0ba60f6c86584790246326a044c55f0d5d0216097808500fe07b40448f330a620594078856f0c9a0bb45e08117030503c603f812f02ca02140f680891e6612bc29884dd09b603c43268553178225742c785d3077a33da078c4dd00fe04bc0b28089010a07b478c904506721b1c09e80f100b5045e14a8116825f021403f8089095e14c42cd8e5b1ca23e146b5895d09b60bc417683230ba5022e56680c5166d0216044808b02e201fc0f68531029a022c03f808902e213740bd812f0c9a021420f412f80fe07b4044808b02e205ec12b82f90c5e04bc15c417b811232fa0b8c07f03da12bc2988cbf208a106c20e81651d263f0c81e416583da0924130826d03763f420a6c56f0c9a32fc20f83bb076e39fc67b41478b8a145a045c5310b3625746b580891ca201fc72d8fc300ee166c650808a828b30bc2438c3082871e446968182825f0c6c092411784e2309c0dd8ca503121652068c0d1090e124c5ec40d197c612345eb40bb8bca1aea059c83d10821a5441f40a992d2259c34c893c81230cec17c831d0c560242051c1fd0f5a0da2048c33b1fad022603f80fd0111022e1018a6a811301fc1c8808904ae07b404882ff06020c4c045859b0aaa3aac32282b9184e0a540b28bea811702441c8808a812301fc12b839103da19742af8645002e02a2045c53100fe095c0f682470ad20c0426d879f0a5602ca044c185106a40aa03fcea300fd02161dd8cf681032ec4360826f0d02368203fca11010a16643cf808b04d21e7c04285990116339404085110aa615542ab8d6b09b613742579019011205240a6807f028a05c426e84af0122411c65f862f131218a416f80a3056e0aa416282cd10150226672808901660954171834721ae0c5c05d8781017e2224239824503363d1c54140bb8fca20aa059cdbf015102260a780891b7e0232045c081010a022c26e81ae811741140458081010a154c2aa85570b3235ac3cf853d016601dc65f8fc30c5e18a405d879107d502ee6df8d0108b502ce257808109b602142aa8d6b2032022c2a985570b3213743cf80a90f2202cc15f82d90f2e145c44540b38aa6166405f851702ee15542ab8d6b09b612bc65f8bbd093e0b52054c09306ee201a045c081010a15546b584dd208a1f3c045807700e62052045d04502e20064046855911250216114852f0a621e7c04287130a5601fc0408171045214bc298879f010a1c4c295807f028a257404084dd095e022a051c7ff0fe60b243fa407f80fe36fa045d0510121021e40e8811058620fa042c0bb0452021c12a80850116020426d84dd0c2602a2043c52f0f3e1c4c05d853112ba020426d84af01a2157c80c80a3051a0204068855f0a5e1e7c38980bb0452136c25785310a9e39e43118f91095e020426d853112ba157c80c80db0f3e153c73c86231aae01740598fc307820eec048812f028e021c340845681a314bc114853101a2203c07480a281a314bc82c879f0e2602ec11480810a62092c08b80a301a2015208bc0db0a622574040879f1bbe02cc1e082cb1c8e02440a380b1022d02ee1148081017601fc0b840bb8a621e7c11480e9014614bc3898143010205ec40780ba82f714c44ae84db09ba12bc2af854f1cf2188c7c89047012102ee00a85310f3e08a407480a30a5e1c4c18f81430296257404085611c2202440bd807701760a6c7e1829910f5158604084dd0a621e7c11480e9014614bc38980db12ba12bc1e09047053202ca297c2290a5e156e0a4813300a914be29884af0102136c4ae8d6b0ac64064051856102f214bc402852f0a6212bc04084db1ad6158c114856102de32fc7ce80191f2218a42ad80bf0abb2074741883e8ab73efc35f452f84520204298895d1ad6158c2b0817902de05d40a581431cee0c7c65f87cf003208147c8807317d618a414f86bf17010b2e03b89411f850afe15f852f05ae0b2c406452f8fea0b043fb42bf8fb21f5415f87da8a5709c414a80ba864701dc04983b70a9d092e3c083231a02))))) (q (q (q (q (ReplayFast.packedGroup 6 0xb3414982df05260b3402c80d117960acc1ca80310cc2041415e8b6f08263ae474b807920fe1c9c0c8836c857b14b4330801f06923b1439681ed16150a4e166803101a20aa402c86731ad61cac03386930baa015c82683411ff60a4a127d03508122e5a068c2cd00b219cc171824f01a22f5c1ff82bd162a017c17042bd859a0164339852d07fe0d241d087390f0a3de42bd8b6f03e63a5a127c6730d2600c4826868f049d0a4e4a4801519fe0b0449a8277057a0a4c49042e3859a01643398bcb185e051403383ff05c314b43b042b3802a0e541a483a10a5a07447be86d50e2240e41fe8b6f071a3ae429a82b306323a5a16fcea316290b660318373034d0b5e03385d503ce410a166c69300620b3416ac68f1ff6047c02d42cd80b212343398969091a3ef40f983ad059712341d086730e961d1427284d30e7e138c718836d07061182164c52d03f2373c71e42c19f7e015c02a88a30282252416b82db058223f44bf82eb12690b16031869300aa069c7a9814106e6099430a8a1a84c3019c0368a192012015a12ec6eb00a9093e0338840833f018c0cf4239a08a05320cfc68f1ff63cb20a1c2e105ae1aaa02cc0590286067c00a8031186e3a8c5a481d7049e00c461b8ea31692007c00a872b173e102419980dd054607cc02286d5195236ec065419f828600c40cf825d0471067e0f6803114b6067a11cc14300b200c40f6869301fa344c76b81ed00623bcc5a48a59039a23c40a9815104c23f620a1c0590062050c11c42478d263b5a11cc39d091a08e452f839d091a3a8c59783271d462cbc1d2874b1ada072c10b81f31f7a2a9c49e423998060c9c7518b3d03ae0ea43a3874b1c1635b4644821b10b62b420a1cef300b20e742468031028608e412389d90591091e33083a90e8e382c4a18f7c847300c402c848d073a050c779869314be2d4c4d48a9100c63b5a0a1cef3167a0ea43a38e0b03da28ec6b582571cba2b440318deb1aee3f2c6aa4059806235ac0a18bdf047200540188c3700da2b7400e8067200e078c5a481d1049e1cac07f8b9f05460ccc06e886f03e61bac02c42398062296c0a6c067047207ec19b8e6e82870b140a6839d091a00c4165814305aa37d43c0414386920e541ce848d0062019c02681431dee078c00e83fb0e8e1d143978355096215ac7cb852320762c320a1c03100ce0e5434983a51a7e1d1c0e4872f15e615b477d8a0b0cb612c40a1824708cd053601882cb059a2f9c3c0814d05ab3a8c58f414d8c7e0532166c2cd1d463bdc00e8b53165e18fc3b842cd80da0e7424682cd15ce2b1482f89fc859b0e943a38e0b018a28645c342cb97a6300c033900703c62cf40e887fc858b00c416282a900622814164c1ed033d0b166b5803105920b147798b1f003e409c5f342c99ad600c45e982c580ce0cdc2ea42bf9216434448342b792d2434449e41af835e0f044ef42a98d26198481f810503ce0cec82d8ab70dc2286a14cc4931fd9093e1278c5e850322ec51188ca81130fd404442799cfe2384310842c84ef244c13b86a70d3e25f213bc91312921a6c4a2426181fa07b432682611f6509d600d801f159109ce24982730f460dec72542738036007c55c904b1aa22b42136c93912aa1a744ab426983a22d6a130c25717b6023404a881905720ee413a8fc281af035406b82e71b7d097662f848718cd096e6ad849f1225093e4fe8c6684971a3c34482630b76183a123c0550282091a124c01b17fd091e418883d0d362102122c03b1e8d08d60368896834b0a040d2419f9bfe067a051ccd7014508be2fd887c845338e4187421d8bfe341a107c295045d05961368164841b14e414c41fd872e3a520d7c39513a506962eb824e833f042c10e419384fa097207ad04501e905ee01881a482e31a4c588416b8a4e17820b4c36f06b5059613b827882b3123c503414d87fe007c24280e30f4504be0cd8ffe824716f42e38666813f083c10688b88107020c7c6403380aa027c7358169006504767c6808c80ff067c4bb8032806300c403f8d6b09e21e6430f85970a622cc44ae84d1095e047453484f30a3e177c45385d2823b165c29884f116621e644ae84d10f7612bc78b8f6b19da1acc25a864f09e60f741b6407f9ad600c42cb853109a213c43cc8b3112ba12bc03f8a690cfe1a14279851f0dc23e341b683db1c8e128a03fc0310b2e14c42688f9b09e21e64598895d095e01fc33d80f0822f432c68d8e4681e313c40c9836d1a36326428f860b0c0e09ec1ee85d280ff13c4598868d0b9216ec278836d11ae346c1338c991dc100c603f8ed11ad600c2048c14902a6113a03dc489179d00c603f83950a62024482284af1d160e34208840f1f8615bc73e8221006237ac30a80f102e605b403d803281e3045c03f40318122411403f83950a6212bc745838d0822103c7e18e7d0ade08840788c9900620b4a078c411208a103c7e180f104b6045e1e985f081e31044822840f1f861e4430a901f02fe099413187fa812301fc768809100fe09ac13980f10b7e0472078d04501e10246048807f072a39443ca8116823b0f8471a8cf6822f024403f8531208a0e54078865b1c6a159c1bb811702b22f1c1b541178b7e099c1f0836881e301fc25782211bd1024626d807f095e41140488d6b044102466f4807e8113197c427407f9422) (ReplayFast.packedGroup 6 0x6c66a86dd0db21b6c6b181f31aa61b4466185230b22164c2a48e2b0cca1ac425883c106c20d941f4800081d7188c3358cfd1c2d035e3198bd9149604045a180d70cee2b5a06bc1db141902ce63380b317b231946318c6901ae01740ec8c590c8623ec091848102da10f43be8cc301a23c0456b8b99033603ac464884902e6054440c416d98ca01743218b4301c604f6450814b107d048e5ec8c6518c601740ec864311f62924634812301a22b5c0cd88c902ea09c461389751a3a327c28e86c312f60d0c27f8ca512f1048e5ec8c6500ba07643218df681af035c6328bd918c604045a181db01a22b5c8078cd481af319462c8bd918c60cfc08086bf168619ec34081db01a22b5c3da8cd50daa07cc654805b00ae3a5c086813117320ae47ae82fd05f601bc0b640d1949619da059cc5917b231946318c3109720f146638350810b013450780b30d260214026849f088239fa059c031091a053433986750ce217d44188693010a3464068804d0166048c03180d7098e36b2091c031091a034404286931a3220c40a686710ce602cc33a85f50246018c06bc6930e16259413b813d029e2a8467288af10c213ec46080990516258c281818709d229dc12f40b38d26197430680a98576259413b82f105da0b9409e814f112a247449588af10c209fc2ec8718810b01340cf84cf00621a4c06b8d6b010a02cc24f85f91dda39fa042c48d0d2602a404282970c2232da0cfc031009a12340cf83910d2640a40d380b3156e13742b340b39436054c059419f8d26259c0a6819f0d2a33744b241a7809a1a4c72a414d8d2625a48688d190299067e349819e81a3078c068419f8152053612583ce81a30134665804d01a21a4c13c8d5c828b127c3a140d7956e346426740d180620aa4349848d093e019c41840c783f207346e78d9881170744063407f9b1a015203ccab70d1218a41c640598ce60e7424687450596139439f81f309c6016c7b3836c809b016403c808b186201343958145173200c46338bd9003e01fc02e81d701ba011436e8cc1134901fe0188bd90d2619840e680d115ae067c03181ed1fb201fc11a40d1839a00c463381f919aa37cc631404d80b200c40458c3100f201b403382a9009a1cac56b805d16862e6400e8138811701e4395807900b200c404580d101ae0174193823100ba2dec78840d780b2022c06b8ea31631035e018805900f2022c068805d1ad6013458382a300ce1a4c2ea805700aa0d047fd86eb126a2494494869f0d321a7449589331262217c22285510479034677982a90cc2321c59b80d115161a4c0cf80630166157419c81a706e61852068c01d185a12c42cf408b80b200c4045805d01a20c9c0eb80d7003e3df436e8d6d042e07cc7f88baf01ba2a9c73b888e81a30174068801f04d22fbc5d780670273405c19940d180ba2e3c5e7806705460974408408b80f20164018810501a2035c045801f020a1984154869318121b64673814d15de018c0cf82351aee02cc2ae82c504ca04e430886b4829b19840d78fa881af3edc7758c4881a301e401882a900b22f3c5f7810501170e7c00f8661035e11d203cc05900f2022c6188c5901a2017472f8ddb1685034672f8b43022a1a4c076814d17b2034441d8ad681a307340188c6703f233546e78c630dfe134410a81ed1be6065478380d6811701e402c803101a2079472f803116b62d342498c871eaa022a0a6c0ed022a05320f2c03100b201e406881e500ba08e482484428473007c249863f01c60a641bd87a283cb00c402c807901a208e413981e517c509ce03c803100b22ecc068423981da0454349814d80ce0cec77a40d19cbe2cdc61d80d100ba28645e780b50e2e08e2068cc491cbe2cdc0688ddd047103465198d6b029a2f3a03cc05900f230c45cc80d1028b3a8c5a140d198b2034402e80311712319a068cc591de62d0c00f803118ce3bcc5a180df01a22f6434981cd03f2011436e8d6d03da233443a8ffb1f7e23f40a288f081a3292c524814c80f30164018807901a209cc7518b4c84e703441188ea300ba20bc58384031aa108c67518b5a81a3017401d882f0462075c0218e0b0e8e08e400f8ff101a108e67db8f0d187508c602e8231047209a61cf8442847300ec63d8baf092618fc1349066846300ec417805d179e30ec036863f04e501e602c80311de601e45a68b07190e2cdc5ad84930806022e1a489c480f33bcc02c803100f2022c0f2c01f039a302436e8e0b1ada134c3a380d1073e14b40fc82310759051634f821681a340bc63d408b989230ec5c78ed901be1d1c70580fd0116018c3ee407980f214b403c839f1ad6016411c8be3179e3de45b940799ad60164018823917dd016602c872b028901660f2834900b201e416686730d2600c406882b31de62c0c204829285670054193820b03f20afc7fd82c083cb051439582cd03ca3a8c59941e5859a2e2c02c80790ce61a4c01881e5002a0c9c06e82bc83cb10240f681cd0f820a4a0a2c079059a0b5400a832701a201643398693006205141a482b31cbe3d6424f82b6828b0b3416a801501a2016403c83a10ce630bc0a28b330a36397c3d981e517150b560688079059a01647798b4116660ffc1a4829285832524550820b03f2435448542bd85aa228c2ad89488567093c149c3a10c11034602c82c900f3)) (q (ReplayFast.packedGroup 6 0xea43a383ff049d097e1ab84ab1f023cd2127c6f31da6004c3dc8ecf027e393209dc39d07521d1c70581db008604ec7d3424b810201a41ce818b04962a245a789c1137a12240cd87c9118209c461384eb05ba2c12125c39d090a08fe1ff87c91b81062e1ce83a70e8e076c38d8d490277001c70140819cc20202099c2a1067e35ca040c08118e635ac52b813301ae3172099c081030e23dc6358b47039a2d1c56d8d6b14ae33540f9805b1d2e39dc086811f02362e7406cc8031fea21b2057c6f71b7102067308080815b3ddc19f849d11d6048a040c0ad010226d45a589b901ad020604080ad015e2b7c4cb899501ad02be0c38081015a036400a81d9208a35ac09980af18dd04ce6b5904501ad036609980d915be265c4ca8122826726d45a589b9024503660ed90451ad604cc057ccd503e63ef43ce40ad8102061c03480ad002a07640578a8715aa190c07180430db6330c3aa40af80d2061c04080ad027602bc00a8b41137226d40cd81d9090607c445a88f104e2309c7df84eb0aca21d2057c069030e020409d819b015a00540ec8cd503e602bc02d8e97021a093c2b282b1172d02be3da86db19860ffc2418cb4815b04ec15d80d9033602b45a08a451482076c6fe801b0f6a335436c83050da200040c5802a815b073c1ff80d9057604ec8228d6b04ae03f4049836906da138c1258b4b136626dc19f8483034e2d242da90cb015a163410382a50f5201dc03980950ea617f41ac808305361aea056cfbd121208c449e891d060a07d405780ad0e0e08fa125c19b1bfa006c3da8cd50dba1b640f983050d921b4402d8e970a0e00ac08685f3050e3ffc19589dd177108c67de805700b604dc43041e58d861afc2f2867b1bdd036615d8adf150e265c4ca8ad5067e0ffc241825701fa024c1b684e3034e2b7427b80d91536037c44a887f111e3ef413e858d047e228c38487230611069e1d08b791b11024e68d8c9d012504ee6378ad9168a316c0ed87b507fe1b7436d8d531982330c2418cb5002a095c19f80fd027607cc293814fa17e1b2c0e2413b968a3a5c7de8b9b01be2252075c0e301d502060c3806906e2073c040836106d2346c68180391932239a040c1b906e20da426f84cb06e217fc68d8ca1006e00e40a88859029e181472384fb129e020450e413398de293409140eb9f8a32d2059c5250f724032043c2a105f501a60348817016601a45f689ff1ad6009447b808701ae2fb45f1848f020201746a58a38810f27fc6b58025010e2ac458c801b0dae42ea043c0d717c501a604381a7010e01a409d80eb046200a402f8e5f1aca28cc566805700aa3f4c5c78c3b0336046c08f805d01c21fac3ee8189026630a4147880881d702cc09d808700d208c401480d118962b340ed801b0f6a067c0cd8dfd19aa38346a487a70dba120419281f3001218cc364805b1d2e39dc361810d02362e3c12e886d089a30ea043ce61016604ec0438c8b00d22bb40cd8a7314e22d6400d81cd0616302466a8e0d1a920c1436a86d903e607d4004802106f632a4368805b1d2e00040868bad050a032406e8cb0810f0794080805d0726017c66f884910c60154174813301d6021a0f2c0b300d207948228d6b04962d745458b2b01ae066c4e389c3169a1dcc85d8a3f0e8e1d2c3a48d351ada1b4421e8215000207dc0fa80ad0edd092e059806903ca35ac822824b04be09a66b59045033e12043ce425f81ae2bc2125c1db069e092c0cd801b0f6a067c6fe8cd51cce1b74240809b064a07cc1be87651aa61b2402d86330a8a046c258836304ba1b0c6ad425d8c02141c7348b2484972b8424783ad0e8e382c379804302d6037c0f98e97153d0796059806902762d5c57587b51c161d1c36e8d530036076c5368a6f03ca42ec73383ad18ee0df42408e35005e333c1ac8241879223fc11ccdc9120101a647b8239034e01a47e9805d03b200ca11cc8f7034e23dc068823583b600ce0318a6100661ff2118c029188907966468ff315d5067e3a687b482db0f4c1e58e06827704ec0c388168277067c0d3813b1aca02cc0cf813b00522cdc625816d159a1ed470587470dba33046b68d530dbe006c24e81db14623fcc7338fb918920dec1be876509e2151431985db06da306c5c781e5089a38dc73b8d8f00b907961ec83c1076a0f8404b811b00b607cc7678283038a003c0b08163076609020b4c38f1eee2fc419f88eb02d1067e433813b833e04ec6c081a6835f41f402e413b835e02cc0cf80291876017c02a811b0f72397c5c789e3091e312441884f11f7e04ec1b68d1b078d06be730819f833e061c0d3c029188d067e0c380b302da00a459b8c3b02fe2b320c3c36f129a0da426b8361076a0f8408d8ecb00b505fe20087b482db3ca416c40d180522cda059c0d11cc202cc0b68c6718ca2f645a181db06ea2b5c3da86dd19820dbc1b48ebf20f105b64a680b381660342091c6591c6a0e3c19f8bf11c6e1274208840f04421b0c71f81670bca33ec0bf40b3816631a45258a4901af12743ce40b38166034462c8c6501ae040402e8bd9216e1ddc1578e5f1731035e6328bd91686076c63188f71d3a2b5a059c0b301a300a461840b38166319c5ec8c6518c631a406b8c6500ba076462c80d1168610f43bb8e5f00be2efc5cc40d198ca01740ec863301c6034456b87b50336) (ReplayFast.packedGroup 6 0x189413ace1500ad09ce3398760849f18bc1c6424d8d261674034424b871e125a124c1d5047f329c1c180ea846b0f443bd416f82de11d2119c489189108c6321844720f908ae0e781ff174907f6311858283eb16c401885ae83cb075c6fc80428373124c2468c7882e306e44b340ad9fa61a4c0b880ac8373054c4a341a185ea02542f488f883270ce4198827a83170cfc77f82571bdd05be1e0877a82d30d942c74123878a08aa078c2db042d01ee03d8bfd01ba2e3203dc0e313ad018e0eb8c18806f00cc01b8063007d01a601980370f15018e730878a807f00dc0198025007e12745018d6b0f3a1e2a01fc03700662f746b5806917ca018c2428b1d073a280c47b8ab300360e943a38e0b018a378c0718b75007e0782031cbdd17ca2c741ce81b517a1011e0b78d1c806f00dc7308069006600dc0318047005235945e64047873a14fc02f80fb008e072403d8fd30f0101ee72f8db916d9018e7308062806f03c4034839d006e00cc6b5802500f612240148b1302462c5c1ff816882f318bc17d416987461d1c0b4836f129a05e20b4cd35004a0cfc15d8b1b04ae149c7698f0f0f8a064c3e1407ba1c601a4078839d006e00cc6b58025031600a403d81238cb20cfc24e8c2b02d2048a03dcaab00f606820c5d0e301e201a4019839d0366062c55741b39ee21d1c705852702ee38b20d2c0fd1745068600d86e71a79062e244801b170905e658f87c70a8103c60198037004a03c403181791d9a2f5a0bcc18701fa095c0498b1504ae03f4556801b13ee35ac1b4836d0a4e075471686dd0db23304368817903e606940e181950dc905e658a89f71ad6016c74b810d023e2dbc09dc86d00de0a92078c03311ee018e0148bca806f00cc0128069005200dc031878103a6122424e824a80cb07541244063806e2f2c24e89f71ad61e7201bc0631ad60e743c0803713562c5c58983ff0c8612141d482330e8e036c22f8757085e0f0472080b109d63ac450a4037873a1e040ea8037179a386455781d506e21b4a031cb1503aa1e045eb83ff090603aa01bc1d507fe1214075403380d200dc031802900ca00cc21081fd1ac100ce59d86e7186a0e740198e19159d0296293839d1ee21d1c6e086f30026071a032c0631aca0294034839d21c600a4031803700ca04ec0788ad31d922cfa078c659093a0cfc35f810501e239d46a240f18cb212745b58f7701e104ee0828413022a3adc33682a10dce04ec5698b3f0a4e1ed402d86dd03e63d3209dc49d1c6e01f44dd4065814a01a41ce90e3005200dc032813b15a6386459f413b80c61274052827300d10296871802900c600dc0348c3915922ccc0ed8c890dba134c5138a2b093a1cac0528659067e1afc337852701e230dc1d0907681e3196424e833f0d7e0414340867b0572079446d82fb033205e407840a5971610245648b3303b6322436a8ca90dba330400a80dd165a3eb2031c03700d2018c0148c3f21c630d4567839d1ea21d1c3a28e0b014a397c02f8b9100ae3f4c0f981e101c203ec02381c91139029659d86e71911018e01b80630052029472f805f00aa2e347e986eb1e762ff2059c19b0275029603483ff014a0e740318fbb01661d1a09dc5251b5205dc01540d988c60f6452940b39da6017c3dc40ad8cd220fa052c063006e00a46178e5f00be2e2c7e9801503b203846dc805700aa07cc08686f6813b0f0417940638052029404e8069006e02b459a8fbb0e8a26c433b806301662cf2056c235014b00a404e8069006e029459a8fbb0e8e0ffc242839d1da6093c3e440a580d2027401b839d02762b2c00d8e6c813b027401b8029046a2cca04ec09d006e01a40148b33185e09d47d383ff0db6330c2418cb5002a095c07e809306da138c27881a7186d027601b809d18662d143988c5a813b13840149045166630bc56481db19aa07cc74b805b1cee2e2c086811f0236036201bce61013a06e401b40819ea6029486e8e46806f02744338037013a35ac0408b6713aa035a040c081006e027403484891ee21d1c70580ad1cba2be2056c49d015a07c40ff88f0813b23dc0c38037010202740c5806903c20e741d487470e96382c6b681a116a22b940eb8c888343078405a8a8f16be066c0f88ba5042a403c478409da08a0aec0c58081006e35ac034839d07521d1c3a58e0b1ada03f412b809303420da41b683ff013a07cc0c881a5032a09c4678821506f2224c0e483590c8906960c886ad040e1ea41bc8359023902761ce83a90e96134c1b684e320d608c45538fbd00b624f44af8909021a0c14142832b013a07d45e4824d0e4106865a88e5d15c9062e040848900d105de0038f5682eb066c41641738a92307c52840379cc200da09dc39d090a0ffc7dd80398f5e1d1c0038ed2806f01a4040813b06e212244a78037039e239a01bc371036607c415d8039006e0b4c64c403986e2054409f81530072215445689391e4a05cc0ba81a112aa246c4a981a50e4904ee040813b00d2062c54981871ee22d8c3a4819b0da20004055823f1b5a0f4407f88d1012a02fc0bc817703b222d211fc489073a2d5424f823e831701a40c5808084f30da44f4805a8277061c04080690276127405682738912073c125c1f111e104ee0408069073a092c24083a9027609cc5448b4f03361d2c6b681cf201e0852139c481073a))) (q (q (ReplayFast.packedGroup 6 0x391450d85e706c501c603882888223144c82283df1d76081409687a901fa064c129842b02060254234853706ae0e32038c7571c161e0422f80c5163a365457e4051813200c48228d6b026a0da469d8d1b02e2081c0a687a900a20a9485d874700e204420b8c05700b639dc08d813705c904d604c8031208a35ac09a8207040a1ea40a6805100e242ec3a3811101fa3ce40398d1b1d76064c2da810280e301c47d1881904ae40da0a6c099040a081c4a68031208a10846b580550d8e046c16885b506da3cdc01b869309263b5a09ac099006241146b58e9700ae016c73b8aa7023604dc17290cb0b6a355409a810384a602541ab83cd07aa39146e5862302f102a658f8059163102660548a0f020639841b7836b09ea13bc2718369208a35ac0c582bb030e115428981211df20f7c1ed81f3027a064c0b88025106e42ec3a3874b029a1d5c269822f049202642178aa907820d84285826c8493009431d8b2101be2dd2117c37b0706100c2bc8b768317283c0818e6106de0dac271845f026a144c0f9814d217505c624d833505362f0c722822f08b2188a0a6c7470e96382c26980c5163e0ad458e413d89de0dbc2d6850909360a6c1af8e450cfa116209ac2890223117c3c08e0b0eae031458c8afd163a1214780410386de41146b58115157d03b676590450412099486f40a98152035602f8f93010102a608180d5015203b4289853d0b5641146b582b7026a009431d8d850e8e34d4293818f0a8e150c0e484b1108d02664b3817111620544183886501320a1408886ef065104d607e849b067e10ac05c80b1031e04d4329864b10b21b04531807d1c7e17aa09ac33f093603f435f867d0642062a076c53d0b561e04321848f217603b4124874509362c7c57e87c9214502a629e85ab084235ac01f8693092618ec0768693208a03f409a8ffb093e05344b3870b04b60ce480082ed1256024c30e836d0152064473741358d26016c5538fbd023e259c347870b04b503b6210845f0cd204f44b340d582063bfc08a8e970a7a16ac210803f0d26124c31d81350cd203b476580d51e6a16f433141358d26127c4b3410385c2040c58e8bf704be2dd2081c1350722241428990451ad60adc69081031c8a063c12cc0830e09063e1388dd4826b04d421090451ad60b9c6b5808101fa411402d8aa71f7a046c09b811f058a3554172836d031e01dc12c8c0f1f2216ec32686290c261af40fa825b0049096629a84a50572096428a42e59a3633d41f0413588be10846b58391208a0204174805b1cee2a9c7de8137058a35541728c0f08e20db40c78f910b76188c31486130d7a04d401242e9a08a0b9e76582e5181e230c79a8c2306d90b9629a85331c8a39fa171c059007d0b861708e9681ab0db468d83e108360352170cfa31d32353a16ec1f321490b665418a7f05322a3a16bc1151d121c747d1426181be100c16c413b84c21f443cf813a85a70eb416b8746837b0b4c0de83a8857f0e7c82582dc827735ac130813b0842175416582be85bf134c3a58d268597019c02b904d1432175480882ca857f28648088421057e2bbc5528ac5073a0a6457b82cd81720b1215fc39f00ce099c50c90112096108405c82c505ba0afc16642c5941e0b1216ec421151e0784551824505b314b40e882a307023dca162c26504ce0e4415f82c485af382c0ea830c85ab075470580c3007a010a0dec747000e06f2169c3a90e8e382c6f1803d0ca102ee0f386570b4a02ec18042c188320b0215ec48f073e150400386508277098409d8d6b05a60af2127c62d049d0b4e6b590110baa10842b98a1900ce015c82682cb84ca099c82280fd04a61ea4168809506d20db41ab836f05950b463d482be859b0e7c52984d309990b2e79a8fb11f010afe68d83e100320f3412a8e10857b0afc3c1810d0ae6108403385d5057a3eec3a5874509a61cfc52983d9017d0af680882bd00b90b161b684fb09563e02160c391120a34841eb8e44857f15cc2ea904508420af40ce81e0857b02e450c904d19fe0d04133806700ae40440d48255053e3ab440285df0cd236c4335860b1e6a172446742b7879a0efa14dc36f06c20d741df84c308b1097e8058f10827704ec13041fb83ba0a6a09dcd6b00ce1e7c09d82b71df217547308b5b073a019c02a805703f6286477c8421161a0a6459780b904a603f450f8095014e0da41b6836f04bd0ade09d85d50fa206a45b282551d590ace2d182d68277019c00d904505663be402b80550baa286482681f3021a046c15b8baf0666075409d805c856f06a400d8421073a121470c86510392036c5c388031fa10ace82280671df20acc0ce8c8e856728648228fbb0e8e382c442819d176d02fe1ce84851809021605f808500b90aa624287c91ead03ae0ee80ea853703ac1bd8d3c84c301ac130429983a636e2146c06714323be45808b370a5a40ea145c2ab0f51098613e8d6b04c21e7c59e839f1646019c2ea8a1900aa0d0412a8b010dd60b441468db903c62cea130c28b1572019c50c805504c22a6408681d11ff90a2e1459045033a0a5a11ec1d11c3106760f180670baa06741a081a901720954727823c852f0e7c4f98e188517006c3cf82879806019c50c80571b9a2e4a13fd02b00ea06141558e470b721ea213ac067143209d213ec1df0d5e0cec0338a1917b6) (ReplayFast.packedGroup 6 0x6760ce81bc83f70d3c8088efb010906f6642801d0692019c8088a1900ae31e45d381f30a5a0ccc76281e10e5a077c0d240518096014400e9011190e3cf2028cb53073e0d24808852d00a21d1405b83a480cb012c1128065037a404464341bd844a20e45a94065844a00741a4839f0a4a3c443a28f3d00a3404450c8b4d1d8a2c12025c0650096014455781bd19be2aaa0dec04b00ca2aac0288aaf131a35ac0de8031156638d40f481fb156106f6025806515560144557838f156a0e7c6658d7f156616ac1d387471c161bcc11781bd156108be540851303ff07cc0b5406580ca012c0288bcd1aca019402581ff00622c4c0288bcd0dce322470587471af23dc401283ab179d07fe025806517a60e7c5898051179a07fc5e88395045e0ddc7888e1906d60da43a3874b09c6382c26980c501b614b40e885790f0207cc330805b1f7a11c4227422f80ca012c0ff8bd117a60e7c0288bcd09a208bc3c081ed11c600941d380591f4a2f3a117c06500962f4c1cf823d162507fe025806517a6364458940659cc201920dec059006d01960258065037a41140188d6b045e2c7400d8e3503d22fb47b88489073a1d1c69e8e0b03fe031406d823b871e10da117c22f03aa322470587470dba354c6d684b11e2508be8228d6b1c6a07a458c81fb9ee21d1c69a8e350a4e0e3c6d684b10996151411081d31b96226c3c041e9a08a0e3c78a85131586162445341bd809601946658867037a36bc5fb85ab17da0b8c78841bd80960194433853d0b5606f401f81e910ce38d4349860d0a7a16ac8228d6b07a236b407a84cb04423c9c2918d9117e62fbc5bb84950c060e7420487cb1ec907a658f80a91e2106f66d780648177144c1b7836b09ea08241908c1280cb012c0288b17017600c45f281bd00ca2f8a0dec05100962c5c05d803117ca006c28981f303aa149c71686dd1c16354c66087470a8a070c7dc84b10016057c1b18e0d0032065404140bb8096014458b8d6b17ce0e7c05d8be51e2238643a381c91c1603145078e7f09ba0e444fd822907aa0f343c084a51a2a03741388c2709d62dc205dc04b00a22f9c1cf8e1d162d01861a6834b1991012e030804b00a22b2c6b5879f017606f477d8ace837b2b4429281e9143240440338ad315322b34204848d04e503665008a98817b0a846e140618fa21e7c6b5804b00a201840fd8daf199603fc57b8aed0baa019c7b880b900b2309457c40618f3e01845729011037901ee2448ae080c32b9c4cd90110baa0b2c0338a19209a099c1328abd00aa2a743f182d1021a08ec3c28a52809701ec6d1807b00a21f447148061017a012c61f40bd9882018402a810d1e221d1c73280db1cbe02f45c6823b17f901ee3cf807a81330e3c4c49045071e026203dc0511ad6036403d80bba02202161bb829a80f709fc03d801b20223edc0428a19050e31245c982b303d2314c62b80c3091a3bba042c01b2022019c50c805703e607a405d85a3056601340428333172902ee2ea834104ce404405d8c4718aa06de02c8f708177019c14b822f1fde0f8464485c9039209d45ed407b803631041cf81b7074e1d1c70580c501b61d2c269839f00ce40442ea8a1900ae30ec1a0807b03e60164296901b0af6310c61f866f017506de62090450036019c2ea8a19209a015c1328341036e2e340f9833317fa0acc07e87a904a630fc04a829f08da08ba13fcb35167a09fc146429b8baa0dac1b4826704ca3a7a146d011166e019c1cf837709123dc43a2873f051a0dfc7ef4289820a0cec24c8edc84ff2cf48088b371ee2016459f81e9893a0d142d390110baa41343058e7a81b301440f480d884bf0e7c1c241e9a022219c66581e8849312245ab41e99ad607a211cc39f0ca107ee43381fa845f22dc52941fb8a7a40440f4d04500ce1754826805700aa099c13281a903d20db479a8cd9125907a62388d8281b335ac06c81e90036019c50c805703e606745d38333059607820f4cb51033b41140ce41bd8baa286416640d981b2006c0de901118f616cc71641bd9b2203665a98067202228645a68b05081201540868b4d073e02dc7b8874b0e8a134c39f80d8823304644f3418b9cea344c32b82fc82f311448228220829b1224645413b891231e205bc4890ee5014609d80511556398405b41359312026205bc051027602dc09a8a95150200c4559848f05a504d654080311566149c0d98ca71d4e2ac205bc13b00a22aac730813b00a22ad454080b715660b8454a840301be0af205bc13b00a22aac5408ab5073e26342108d6b016e2ac42478135152a100c06f81e91a4104d64c68d6b058102de5408ab5073e121417081bd1529014605b8f930276014424780b7026a2f3c7dd87450e7e017c05fc3ff073a01547ef810d06ee02fc2788dc4816f014409d8b13003604d40188bd1091e02dc0fd839d0f022f3c7e78ff916d904d6028813b17a60e7c06a80b780a204ec2108d6b16263d443a38e0b018a221405b8b6d0f0209fc7d140518276014204cc2b700e33abc71f83d504723912028ce6100a1011e68d83e100320ed402340518132014477c8513040a0484096894d006241146b58eff0f5201c407e813507be044475d819306d6094c21585850b1a025424d901f04da009209ac5b506da3cdc2c4858d08fa11fc24d8153070e105c01290231976)) (q (ReplayFast.packedGroup 6 0x13c0188ae715223bfc55280df01510146788804f00c601447d280c515160e5402c8a9317e20a9c2088f1c818b018c0288661003e3c444b68ff080a3013c0288d6b069e0194105898700c604245458a83072a3c443a380590de62a4c32a849d1836269453f405180a20192031c04f00ba2a24089805d009e0d245448f110e8e0e7c76a405d9bda0192028c20b003e325c7f8404f80a23bcc02e8051009e018c0188c870cc200740828e0108ea12c41e089df0f1901760278fa500a3013c0f79045009e018c028820b1ad600c41a7805d0212321a02ec051074e1d2c6b6801d08ea0f04031805d00622cbc0e59045018a2da4193821b042e066c0f98b6100ae016c7fb8131023e04dc1bc40c5809e00740b7405d80a20e7c70084b1009e007423a83c100ba14f406281c914110316788874b09a635b43a3801d073e11d40628e0080bb0144027805d217a06d202ec1bf00a200741cf847507823c443a2804f072a018c6b5834901ea072c2968aff146e3b1402e40c586920642027c0630062013c06290c503f5031678887470e5e0074027815903920692027c15900a200c402780c503963062062c04f02b2031400e81bd1815031603180510062072c597404f840201441cf8e0102b234e4788874b09a6007423a85dd0e8e072429e834f0692013c0e58a1316fe07e4296906b0e72138c205902109fa0312100cd3900a2056403181cb164d07ee7798b5282b305640df8063003a00c4779872882b306fc03181fb003a05620fdc06300623a8c5a941599d4600c45978f3d02b2321c0708eff161906fe02881b5803a14f41a4839f1e22380423a87470e9635b426981918bba14b40c883b10e71064637981f9048641ac10a85010189018e02881cd00a2322470587470db21b444b083c1097a12c40c5904500c6082c6b58031069e042481883ad073a12541f8827f1c1e2b1c646418b9bda0142031c05100c6073425e896109620f0407e8424818b031426a87390af615e430d84a10e7903162fa85f70af9018e06280510316014400e80310a7a06441ce8a2f1e7a018a0c8c05d1bb607ea062c0510a263bfc0f9803103162e1c06286d50db2339c0c881d7113a39245d441919c9230620c5c01d0091050e1458d0a810b079c0c586570b4a0cf44f6407b891e01ea032c08504fa019207bc0fd0172094c7a180a70129021607b872b01ee0194714819101ee0194028804b1ad602140a18031158a017454b83490a5a3b143a2839d131e384c143408583220194028804b1ad602140338a7f15160e741a481b5151e074c2939017045d06d65458409073a0d2401889a3152102160d18225003e019c0428aa315da0e742048333054607443548045037e3bc436a4085869e3bec04241a381ba00f20c8d01100c903de032806b01ee16dc032414392de2a0a07bc04b00a2019407b814320220644545839d05b10646025805100ca03dc0a1901100ce08940c8870315ed0646028804b00ca089415f41439512089457240f780ca401c025806501ee014416b814315122a0c7f18a7e828700c41228dd91c462b9a089cce3151503de033806481532a4400f815915cd0196054806519c2017c0544065809600a40288aaf01ee2ac4028803100ca2ad207bc051155e014405483990096302c1fc80f701b61e040898a9481530a5c0548051150201440188ab5073e012c00f81911562068c012904f091a19cc11c874b1a7e1fe423a80db0ea2072425883c1028608020d1c01f0caa0e9c4b68d4883230e5420689f90932068a084cc130322357a054c051155e00c455a839f009606d4540406599c6012a028c051009600a47518051021200c40548bef163e0b14032804b003a03fc395816f16ee00942468d3f0ca211d470081c901ba0f04258820184021e02054c051006204241628065009600741a780ff0e5605bc012804d209e11d470080590e8e02a41e084b116e6382c42b8f7d0a9a03740e48da482df127432a816e821301941468e8d1ad6411408484391af50a360328051051a012a0d1c1a3104e00920c8c40d072a0e3429989050062144c1ed8321094a1a2c6ea82090cf206442f1821d2042168428f428d9f4a1e042068395006228dc07f8eff0782285c7d4802519ce1d248278b1f16ee0374692406580a2012c0148ea300a2012c014829b00a201945f18f71051a0094018805917cd0a6e028828d004a012c1598b171c92339c3a48ed905362c7a159c051051a20dc02582b3005201441468025009600740188be7073e413c11c8d3f0e8e036c0e4872f1dfe2dc406e8ba30f010ace41c82c1053700c4014428d8536014402582b30062007415e873b05190b161cf839d17dd0a363c0801d051a1ba45f142bd857a2c5a159c29b0e760aca160c39f1dfe376406f8b76856701443c0829b0062012c00e82b3051a0af653a8b1e856701440258b170a263bfc0f98781003a0ccc5b8429b80a20a5e014804a851b038c0ac428781fe019c7a1905484ff0e7c1ce8c9280a301440258d6b202209fc1a780858f3e021213fc1ad0baa03fc05c834104aa024c287829e84eb0a8c0e98a4e847b019c80e422f88123d120fdcc7b006231e2028c06b00a106f606d8158833b04345e440518f3e0142032d0c500950146032804b1ad601440fd819d069234e48088a1904be323c5db8d931f75) (ReplayFast.packedGroup 6 0x1d1c0ed820b00c6386429e839d1f6e09346bc8c4a80c700fc013804f0096144c0ed87b50dba35b40f982170242382c3a3853d041638641d68fb90eca18cc352806309e201241888793091e310a031c48118ae123c620840d1826125c60d84491946300c0f8871e807f009c292804f0096411429e820b031600fc06881cf00c6001c0bb8b35140227bc5804063807e009c29e804f0096082c0c580d1036e01a427e8489004e013c02587791e221d1c69a90b50bb61d2436887450a4a018c45f802b03e6003474b8ec51601018e2b9853d0416065c02c89d103e608447de8aa7127627c449b40598eba139a01fc04f0316009c292839f0096144c0f98f110e8e1d2c269857b0cde304c59a8eff1602100c5bc4033806609346ad83ac806731047dd8c48804f00fc013804f159e3984019403f9d4600ce82280271ad6013c0258033159e2a3c0e68ded15ee00fc576839d00b22b941c7871b01b608ec7f28f8280b32bb4027804b1ad63eec3a38e0b008602d418680db03c22a8c12b81271126353a01fc04f009635ac0138033159e2a3c6f68af7039a00fc04c8ae4807f123c1d687471c16010c18680db1aea2a8a019c03f006600c41c88d7f1cfe013c025820b199641141e683d5094a02b460784ad02ce018a019c03f00620e446bf8e7f09ba013c025820b0a262414019403f8062013c0258a851bda2b42013c027007e337c027804b004e016401f806501ae35ac05480f5a08a017c3bf884900ae218c1338fbf008e3b9a06bc20b00be0202032cf93007d01267909004807f0164027804b01ea41140138d6b041601244a68065022e00fc1388112807f25348228d6b029a082c01f80d703e905be71a90450b0a16041b68f271a361c14110403f8336082c01f86931caa231a0a6cb5f1916053400d8cee82270f4407f8eb480cb009c02c8049129a013c02580f51ad6082c0548113022e0eb40cd87490da200040558065184e09c40dd8d4d052a027c0fa816f1cee3ef408b904505ca0de41b4836d0b6a0d5c0fe8e44813f00fc349849f04b63c5c1e74065809e012c02c80270092253407a8113033602a41d687490da200040558117208a35ac10588bd02b205bc02d8e771f7a2a9c04f811f0236355403281f1137e132c081416f822602a41d6874b1ada066c8228d6b041607cc1038215045616141b68d1b0549056601f90291181019605483ad11661d2c7388fbc80930164027804b01ea009c10581590b5600fc3498065071e01e472a813b031e012209dcfbd154e09da024c20b0b5600fc0f980ed02760c54024819b0501019610585ab007e097c0dc83a90e8e3a440324159804e03d4088c04f0096082c0c340f581ea144c01381111826162c78541119df2016401380f5129a013c025820b0a260814096904502b2309c11181bb051e0a54090812d129a41146b5820b1dfe01c46e381f5022605bc1b5836d022207840f88cff0cd2203a0b7c1f30b121634486826d0f4a2d9a0acc121025a25348228d6b04160adc77f80711b8e07d40ac836b06da29a40888ebb03e233fc3348255041a38fc0c141598b1216344868d2f022501c615b8387082e01c2089cb5f18fe006c37840f5809e012c105851303e6009c02c80f501761034609818f0b5604ec79386f90c4e01247d882090a7609942de84a90a0903d602c804f0096082c28981f3004e03d40c7811302772d943d28c948227082c1cf8f110e921b44024819b213200040e4822b01560f0a024cb5f0036012207ac12103e641141058d7f09ae0dbc1c3836106d613d4104907f04c61be418a8a350b5a184429081951afe11642408389098a0dbc26b8361070e35ac72286310cd22f6c0e488be80b301640138391006241146b5804f0096082c6658e7f1afe0f341ea80ad094a12b40b3838d00c70db47498062815b0f541e680311b560d646a78391208a12941c68031059a018c20f88c30c260db431186291f423cdc2d78fbd154e1af2031c2e902e101660138391120a00c4027804b1ad6082c28984dd1cfe35fc019c18f208a0964722402780b2013c025820b00c6009c07a803300be338405640f59f260162031cea300b3013c0258d6b0416016459d86e71912382c3a380f5188e018c7b740f5809e012c6b580591676082c3738c890dba37b46298e0b0e8e35b401390450a2607cc66a8217189a0c9427883ad14d2120424a8ebb1be2315202cc04f009600c402c80f5167a313c0e681099c3233547f58fb681eb0e7c02c804f0096421c81040598062013c0258059167a006c6048e0b0e8e03d47db8233075103d60189045009e012c10590bb0212310202cc4d1009e012c07a852d03f20e7c7758b3709120eb43a3874b0e92016426986d1167e3bf42d0866f02262cd41ca843f093a19541c5883101221afa089c6f302ee114c1548013001a1ee40a981c30056084c3e240f58a5a0e7c2689045009e012c10581091dd60e9c59a87470e921bcc3688eff16023b944d28007001a2c8c01581951d5503160f982788153123c09d406596b2082c2d58b6500b200ca031c20b004e311c2468032809f013c719806480a318f41938547042e1aac29182dc809f3a8c018804f00a22a4403281cd00ca082c0188051009e2a4403189a71ad60d3c0848a2f15dd018e0188051009e2b9c548801f00c6409c577406380a2)))) (q (q (q (ReplayFast.packedGroup 6 0xbc258821d15c632cc4c48d531a222baa004c001001200345468a911516321c00b88671511005e1b584e3004e3eec242874b0e8a134c39f80c5056900366c08daa80130dac2718001009e012c10580271f262a345488513017607cc54482b5091e0b7a000c027009e012c00b87b50db21b4436a8ca90dba354c00d81db008e00340cd8dfd1c32067c66a8db700020a141bd837d073a1e9c0f983050012008401185450d4a016c2898e97096e04345168a31171e0ac406787151eba0b6c3d59002801b009c027804b002e1ed47058747008e00340308f71188901860308027009e012c00b87b51c161d1c36e8d6d0036076c023800d0a26408405285850b12163461e8d49075a08b43d3848118a218cc65e4061809e012c013801703b6011c00680610212313a030c18b002f005c023800d009e2ce4025819b004e082c29e8061013e029459b839d074e1d2436886e7213207cc74b8b01081205d46e040a5808e003428990210b1a304a04fc017008e0034027804b0416009c29e85ab167a027c01f8b36813f011c006809f004d018600b8047001a013c59c804b0336009c105853d166a018459b839d1f7612143a2873f0dce42640f9837704f101860238017009e2cd40308b3d0096003459c819b004e082c29e8513204207cc2c286e7042a149c37f8d3520fa396485f8b23167e18cc7294061802e011c006804f1672012c013820b0a7a0184068809f8a2640840f984e313a101861ff804f0096009c1ce83a70e921b44059874480b3091c01b404780b2411403080471c6a045c6b58033011b081c0894033871e411402b805b027e046c09880330b6a088447f844a808f018402c838f008e013c025819b002e0034013820b0a7a16ac01b869300f2395409d81f3011a086437f8d6d1c161d2c3da8c87074d023609d8325031e0a02030c059071e011c006804f0096009c28980610092304a030c20b0a2610347938fb106da0f6c822853d0b5638d46b5818f18260c8431382091c7e09942824059808e013c025819b001a009c105853d00b2076c00d8cd50f6a37f470c819f03e61b74192837d0f4e120404d805b0a26354c36485450c661a9408d8d5b096200dc2d5836304ba160c35e836d08e215fa02cc01700b2018405b83ad0e961d246b686d1009e012c01381cf008e013c025819b042a086c1928d6b022e41140f9805b1aaa046c08f8e77009e012c1058017008e066c00080ab004e14f408b8d6b208a0b94401837904aa0da42da8359020607c40c0406180b235ac8228047009e012c0cd80270a2607cc0e782151ada1d2c7dc813480b3013c02580470336005c0068027041614f42d580591b5602dc01b81590d2609c466d849f0d1e027c418820f031204ea02cc047009e012c0cd8017004e144c0f9805916a60e7c0e7909880b3144c0238027009e012c0f981cf009e012c0cd80a8808f013c0258027008e09a400b800d1396011c1c79045009e012c0138e3500b207a45ab8249073a3eac258824106c5016600b800d009e012c013805916c1011e0238d6b009e012c01387b51c161d1c1d6801b03b635241ce8ff1001a12ec030808d00ca31da046c027009e012c0bf804680c342ec6404047801a005c5a7804716c2013c025802721761d1c69a89c9139a272c0e78527217e32cc72c86410c6e2d8c0328b5700c23d5a032d04500e2371a023d0bb0e96134c3a386f31a6a123c0524033871e0f842388d04802f35940238065009e012c0cd8027002e073c02f8f9300ae07cc10a90990dfe0df41ce8d35035e30ea00bc107008e0194027804b033600cc00680270a7a07ac1fc82571f721d2436880011c3e02ac810808d09ee005c679864480cb0034027804700ca359461e4065808e00cc006804f091e42ec3a2873f00be3e4c05f8c44808f337c0234051804e013c7bf804a808f41140198d6b00be1b1c133886300ae3e4c006804f0096009c105853d01ea011c6ac85b506da3cdc01b403f836e00da019c04f0096082c06a400d806600fc088800c8067359401f80b509e2013c025820b004e14f406b824d0ae6019401987470e961d1469a8d6d0ea21cfc073805f1fa602fc0e78bfd00a2310a073cc3b1b6a312a06bc94d016b013c01f80d7009502b607d8290807f04847c9800d06de0dac27a84e3009e012c105851303e635ac4a687a1078235fc1c3886706ce00fc013853d1f7227443a38b530eae34d42478a51165e3a2409e80fd161a41fc4ac40a9947a42ea02cc39f1e221d1c3a58d350de6134c65990bf0bb63a0402c906a814b0e7c013804f00963eac0fc90bf1d9e41ac320805982c20162034c027009e012c1d487470eae34d40b94065809e012c10580270a7a35646ad80638b3a00da01fc03b001a009c027804b0f6a382c3a38fb91afd00ae0cb8058801b00fc0278063167a42e41ec84f10096082c013853d0dce26b403280d1049a346c1ce8f7109122cfc3a3874b0e8a1d2469a8d6d0ea21b440288b230a4e3eac85f8e590bb618d459a866d020a2c04204903917ea0294003800d0696039c01585c10f7901960278063007e2cf485c84f10096082c013853d0dce26bc822851307be0c440f98ebb167e35e424a85270e8e1d2c69a86f31ada1d4485f8e59038a085c0288633166a0a841928b23020a094417d4063804e013c02587b51c16) (ReplayFast.packedGroup 6 0xf342528c0f07fa086c0e880450db6330c60680690a263bfc0f98333008d086e07181d719121b7436d8cc1198610d461082c3018d068607181a10216048e0e881228343038c0eb8c891bb21b7466089a50422068210ccef900ae0154461847117a9084e03385d500ae0dac19b81a91f323f52108c1cd00360e841ff8ea11812004c657420f81fe34a2104c0310175080613a829883b30764603402d998a00b20ffceff00b107f60f68bda83f701ac08340638d26018a0fbc047004a037c31d8491104907be871803883d7438c06241e98a4e07546b841e18a4e07546c3416988de05a204ece2f071901be037809c838f149c6538014837f438c06141bd8eb630320ddc19d02cd06e64ad89be836f00c4126408b81ba022a0dac49d036905961328164836b168475e41b3890608c20d7c4d907aa38ea0d2c6c1065a1b0a0d0c0611dfe02d20cfc1611dfe03420cec135044a030a000c0010ac906460009034831f00046f3418d80022cb20c5c001132906260008c70830f000463641838002265a0c0c00113c105fe0008a5682fb00045234015800200520bbc001136905d60008b4882e700045a3416f800229720b5c00114b1059e0008a8682c30004581415980022d2a0a6c00114b504f60008a4a82770004635413580022b6a094c00118c9049e0008c72822300045ee410b80022f2a084c00117bd041e0008bd681f300044fb40f580022d02073c00118b903960008c5a81b3000463040d780023162068c0011685033e0008c68818b000456b40c380022b2205fc001144902f60008a288177000461a40b7800230ba05ac001186102ce0008c388153000461940a58002289a04fc0011455026e0008c3681330004633408d80022b7203dc00118bd01c60008c7480d300045ec406180022e2a02ec001173901660008b9e80a300045cc404f80022e5a025c001174101260008a9a808f00045b7403f8002318a01ec00115a900ee0008ade80730004556403380022cca017c0011629009e0008b44804700044dc40218736401200bcceb01f204a405e906e801b042c11d400982be353a000d0e30001001e042849e8003013c0008009000e2b34244804f001200040038acd073a00345428027002e264c1d4874714020b52003c04f001200040068a85000e005c0138513075607cc5698495005d00366b28016800f013c0048001001a2b3400b8d65150a12240278009000200345668ad1073e009c29280171326012c69387af0e8a001c81d80d8801b013c004800115a2012c7c9800c802f013c00080091596123c004804f00022b2c0138017159a00840d98a848043013c0048001159a0e74013804b1cbe017c54c81cf1b723f4c55c40178012013c0008acb1322264c013804b0a7a3e4c2898a850736076c11f8ab9002e2b440968205131243341ef819304f63bfc3d480fd04a60ae417d81a105ed005e7c9804f00960024000800d9bda2a12004c009002e0e7400680010042267c4ce8e350066045c04640219b5e002600b800d009e0004004848100f6026c82281210a26012423d8021133201c2010c48f0013005c1ce80090002009c01c8ae1075a1d1c0118e0b0de600847a040398012009c28981f3005f0eb43a38e0b0de605aa011c04f0096002401381db1ad1005e01180171a8e1084027804b0012009c0ed8041000a0e9c3a386f31a6a076c29380c3005d008e011800d00120004013807b007212546008ae91c4a2a7201cc48f004500be0b581c71a1a07dc0724023804e00241d487471c161bcc00082d5004307fc74b401780420022006c00d009e012c004803b0002082c013853d002e0e7c1ce8aef15f6144c2478ae71826103412586830cfa3c9c0f882091baa14ec0c684a902f9005e00b805d00110086027804b1d86009a00bc00d09020024000802715f612242478aef15ce04846c5824b0f2e04646008aa4801b013c0258009004e076c0008017073e0e74577874d0086003406d80df0851005e027804b0012009c0ed800107521d1c3a58e0b1a6a35b4269804301b6005c1c185450a8e176c3198427208a35ac01781f3042e008c16d8021158900be2898fbd005e3a5c204803c805f08d45704023809e012c01381db042a0ad4280876c804308ec5734017809e012c013800900720ea2006cae71b5e2bba004c001004e013c025820b0a7a002427e800d002e260c545839d0042008c544838f039e38d401983a7091207cc103816f0e8e1d2c7d580371a6a35b42588693217e085c1b18423203e18cc5f04023801213f40068017004215cc0008a8b13022614013804f00963eec3a386f31a6a0ffc242839d039e149c65990bf1b82396478784b30c6e004c1a58ecf0ec607cc0fb87b100b6185c0ce402180022a2c027804b0416009c29e85ab007e2a4200bccdf002e000403d8d6b01e9005e27e8027009e012c105853d0b56337c013853d009e012c105800100f6017c02c400d80023e4c4c1800d01323e4c000804f0096009c0068527039e260c544848f075a1d1c69a8e5900ca2a4a006c00900023e4c548804f0096009c788874b09a61d1c69a839f039e32cc0fc906b0a024262004c00100120dbc5468f9315d63dc43a38d35001a0144571400d800212241ce806902022b02004d0450002009c027804b06d200244a68f7513422a341c98c9f1f12)) (q (ReplayFast.packedGroup 6 0x19c808801900aa015c06b8015000204340f98409054614b40e88f4f0195004e02780f5016e0894073834900da00f400d8d6b00ce175480880570172035c0f9852d06663b1400a872d1bf50016001806b000a000a003c10d00fd001650c8005000e004c6b5801981fa019c2ea805500ae094c05c80f7012a0da41b6836f06ae3ec410c838c802716dc0009011002a004c0b9817502c203441d0829880270054033806d0026023402480c507420982009c01b0322015c0f9801900260ccc02c401986660142009c3a10906098467c805c800f0014033839100260cec07e800700320cec11e89051c2a07f200cc0fd0676019c6b58085093e3d0c2ea40138b6e00540008013003200140b082a302ea019c1d084830806283c02a80570432043460780cb1f621b8c1b6875f1155004e002806d0026060c0f190328027019c808801b000200540e880450daa004c5df8058802700540e880450daa004c5df8050802714b400a81d1008a1b7466084ed0026405c0e1400580ce35ac002833b003a00d408a8d0b0556014c7da817f013e0894011403580da06ec03380350176026c01980610a4a006c06f8e270daa404402a80b5021a026201ac06d037603f419d8e490e5a00d40218e490e66330c1e2822501be34ac0ab84811dba04a2003c1151dfe001c0ad401d803a0012021c17512e2006201ac06700b225c477c8050803b35ac0368efb06ee084a002c0150b6e000400281750246026a002c06700da0014061803300c2006c0e88c1d0089001603680051c920074399873719861b7c0ab8ce900334044068400582ce2e2402440038006001400c80f51de6040401480b68033438c01e81070032039c0ed87b50dba01ec12b8082803303f4871810702fa006411480b6803300f400d807b03da2e8c39a873719821b7c69840058006001400c8029008600d40178e610215010e87181671cc206fa01ac02900be010c7e7807501a600d202fc1751cc2026a021c029008603f4822806900be00cc0b082570806073c0fc80810a26021c37f8215032a066c01384d71afe06e408e8387064205446b340878a4a34d43798a790a8e3f840ac8633010d020e0fc8d531ada33047548215197212c42a5408181a2024c59281a680d33be40404043817604040b94019800a000c871895b0032060c0a690e3003200e404680fd026a095c7a0804903f207540638043064a1b7436a8d5303821b2c7b1401981fa01a412b80ab021206240ed87b50a4e1b746a98e59003207fc09e401981be04240c487b50dba330429381db01aa144c0f980c90386002c0af8083003102ae4ad80ed01f202ac0a6c115030a01d468582ab01723cc2055c0ed022203f40ea85250036095c02380df008a1b7436c81f719821b44349833f027a144c24d81f30856070c0558dd2827b024c01b850d0b5503b64ad80ed022a06147e780751a160aac05c8f31042204f2076c0fd04ae03b40a64087867e021a0a6c01b00ba14940ed87b503f2031c6b886dd064a18cc6608d9f05f503b6822801b01fa01a412b80df1bc61b746a98d6d01aa144c0f980ed03b63aa47b18cd3042e12c43198195064a3f1c15681b881db006c6f186dd1982073465c800b02be00640418cd50275020e00d8de30db21b4426b836f06c23a6c04140d581260da41b689f1006e1a4c248849f112903260ed8cd5030d02661d08d7c80d303f4014809b021602ec0df852503b61ed400d8d710dba18cc31d8cc101660cfc12b82fb05423caa002c003000a07b4779802321c6059c0bb81750e7603f412b822902b200cc248801d1c921cb44b880d11dfe0584201876b0c660c0419882a50a2637546df400580060014084814d0452304404d4005800602640f7801b01f208a40858e49000a1cb40238fcf12e201a204cc099208a08a204cc73b21c6026401d81bf09220d244c580491f9e3a240f583fd0525026612b873b03da026460880611f9e084405a4099803603f420180df1bc6376436d80b31986124483184310c660f041808977012900d60768e96800b07bc724832f0e6d000e00280290006039c05b80351cc203d201ac107002a438c01e87b50dba330403d803505c2013a01ac9a5020d002606e80cd01920b0c0868e4d03c9000e001800901aa05d2004c0150006002400a8e6102e605dc011802f0a4a00d40b08e891dfe0ff475880d1078206ca01ace61005e005485b82af0eed000e014801521c6000c04681090312026c3da86db1986190c0b5814d01c600d402c8e8907fa367475840358f6a1b5465486dd1982038c1004003802a000c0f7811100360fba001c01521c6000c7b48134800700540e68c890dba354c85b8003006a0172004c029016e026c019810b0176397c85b864300c21df420180e1198610cc2418f930169001600a8ea3001203d4751802f21c602640e58ea3005e438c0b38175141e009c0cd81a1000a365a04ccea302ce05d40198e490e6a1cb46608971134a067a004d0e3013201ec083803d001200520d0c1f9033608546cb8701001634da004c1d719121b7466089a5197200240274099802a438c07181a1011a042400d81d71912376436a809b1cfe0f040de80991dfe01647f5889c834306848718039002a000c02480359a863a5a001c1f9006a000c19941a1802a006c07190451ad6068473f81af0782) (ReplayFast.packedGroup 6 0x16ec561803d08fe26246e38f931dc600c4009851303e60f041ab8f03129a07d430683df1d76095414f8195002e09b40ac401783ea006c02086dd0db635b466180171436085431981e90221005e06c8de10095002e771803100523e4c09080330032005c005885d0d0a1e4a00bcee3006200a47c980330032144c09083b7076a11fc6af802080173b8c01880290412144c0f98f9300662fec061810b0f6a1b7466086d90da23b3c005806f0332027c05280190026018c2e9849b0bd217bc00b80b280df3e5405440639dc600c401482091f2600cc085809f014a006400981990ba617a42f185ef002e02cc031859d0d71005e7c9803317f6030c3da86dd198235b46a985270a2607cc72c8f3f042e02dc00a8325002e04147e34013802601ba01dd0e3007502064ed81c91efa0bbc36c838b19ce3ba42b340078546001a03ad0451ef501ce70a8b290571004e0e68012808b0f4401e400f800a00ca003c527087a100c0954005801e001c05a80050216438c061801b00320114349800318263b1c039811900fe0052039d0e30186001c05a80190006006c7d28a6703c202ea022c0b30032011471b8002808b00640078007016a001487180c30216005424d801b00fe23943cb8119000500660078007016a001408590e30186006c10481db0f6a1b746608019016638940228081031a082419f81e11bbd011610481db0b3a33540544019800a042c87180c304121ed436e8d6d1aa6076c0078007016a006c0ec80150a4e07a472c863314ce02da007c0071fd602d2003c455000a042c87180c3003601cc00c8015001e036c02281e9041202ec04d8211016e07b471b8661000d011687180c3000a042c0398019001e036c00a84550c66011410480bb0136084405b81ed1c6e001e82984d1000d011606d8015000a042c0e690e301861ed429386dd1aa635b42a28215096206542f5400f802a073400d80bd017e011436e86d51aa635b42698cc11952085414182170102065c0cd8303015201d429381e90a8a3b3c30c85db001e058c25f87671a3e1c34699810f1d6501d610480bb013607b4268852d1c62238c059401980e6001408590e30186006c15d807f010607a4104809b042201d405b811500323ae407788691d0a21aa041c1cd0106020416182cf19a1020e6608ccd0dba1bf4078804481033f840e2809b0a4e082203fc2bb039a01840c686fb01ba070436a4073800a042c87180c3003607cc0fc809b04121ed436e86d5198232a403f80151d2e01cc030407f800a042c0fc809b0412438c061801b03d218cc0f9807f000a042c87180c300b63a5c04190b9021a018405b812f015101fe002810b21c6030c03f809b04121ed436e86d5198232a404081f300b63a5c02b810d00c204c409b808b21e60052041c05b00ae04fc2944081a1c6030c00d807f013608240f480050216073429387b50dba354c2a285db198235b422a80bd017e335410a8283042e3b3c0e2819702c60c0c30c84bf0ece1c343668097075e0f8203fc0050216073487180c3003602f405f83a103f2084405b82c9016601fc05d87b503d2031c3ac86dd0fce354c6608405080e3aa47f085db09420b0c3234075800a042c87180c3042202dc0fc852d039a006c03a80bb00fe02cc71887851c161bcc0228fe10542030475c806080ff001408581cd21c6030c00d8e37123e005406d80ef008a3c7c030407583f20e843da8dcf0fce1e1422e8efc80230e8422a836d06d2138c4f885750ce600da004cca908123b1400880088033038c39580b6800f01d405940058032018403f8067010202ec2928083002a077406e80050daa001c05a86b72039001e6548ec500221edc0038eb2810701fc04080bb0a4a019c00c80610ae6438c061801b010a02d42048083016e38dc05980878ce6122c3b040838742149406f8de30daa27ac6be4081803201fc2b990e30186006c0408085010602d2042c2890005020e87180c3003601fc00c808100c215cc22a8085016e037c6f180830da9021619d81e700ce04143308e371a2608dc70281470165020e204833b00ce029465485d500aa27d41288337021a154c7af8e568103019c0308015031a03740e880450dba1b546608ca9038221140f9800f203a033420480b48033027c0528067003101fe3cf809a80f719e4001407583ea0132039c3331b7a022a037c02f039e05ca031c67f00c501a6034884d11de0fcc474406980d2212c1f688ec80d30f9c1f28850807b017c01e80c3005201ac0dd403d80e6000c018813503aa00f40348003018a120c1ff8075021a00c409a81830316046c08f811500923d0403780570d8e386c0f9807b015e005203dc0b901fa064c00e815d014e16d4081836880df043409f8131026e03ac4368f8b10e601bc00a4075806204d406283ff0306062c02d8125040a03ac00a80fd0f5206141bc8f41205901a6001803d00d2398403a81830316048424d8f61017202c475d851280eb059c01881c7026901a603480739cc2059a034c031026a0754293803d0076124431d8e591dfe1df43c3804880bf00c400140538362404a021c5cd0b7a132423240358a4a38c200ec08f012a01cc37a401383aa0442002cd9b01ba215c05d40038006082c00281fb0025006608a80530b6e03a419d814302a9004e50c807b0026013c07a807b1ad6))) (q (q (ReplayFast.packedGroup 6 0x3682280591cc6003202cc02d21c60ddc02e80590065017602e90e306ee076c031802280bb0174032cd6b208a003610783d1071e03fc1f18d6b1b5a38d4006879d09961274710817880bb438c016801906ee0da402e8063005200cc0078cd500163e7c72640638062002c6d5405d815201660058029006236aa016cd6500be3b0400a80291cc202dc0118e5f00420182002c043016a0014019401ba1c6006400d8d70800b00a40118005016e02cc3da83c10059008e01480ba8023008c00840138046004a029c023036d00de011803680a3008c613402580460092014c0230051013e0118eca8093008c0bd404780460442022c02303e9010e011810a8083008c083403d8046011a01dc02303e100be01780238016008a01cc0ff0369008e011803100da00ec77d8db28047010c01c800b0f3e008c11280b500060e3c6b58a19007a005419d81df020a1754826825100560bda01ec039001628640288067004601b400c801b027100e601c84091ad6008c02180670f3e08942ea80030076026c020803d016500ee3cf800300ce05948268d6b208a044a01cca19007235ac02180670f3e17540018059008200f4025403988aa1e7c1fe8a190086008c112806100763c9c6b580670baa0594133803910ce12aa021ca1900ba1e7c0c4800b00ce04a4204852d0086021c09340439ad61754033879f000600f624e80ff1e8500ee0c880d70812013a011c79f0076008c035803d002a28640b0817302ea002c06883a10546074c03385271ade015c37581f3043e1efc117403d8076008c19d806703be286412b86af17b6189470a82b915763cbc0d680031fce16a2011c06b00ce00ec0b98a1902c2008c6b5870300aa015c0b281751aaa002c1a080d10812000c01e804102b2069414e8d0880831494043403d801603442928481093a09cc0ac403b8062000c1ca8a191d46058400580d1081200c40ba80671ad6175482683410a5a00ec414808702b100ee34886271db500d624183ff006900e66a0836c806b006c4f2402181c2001e0e98006803300f401080390032023401a802901860e3c0c5818300860d8c07f83e31c7e01dc5dd829102a21b1a00cc0190073008401e8035005201040614019801603141d08573007a00d4010802901860e3c00c8167007204d40ed8043093a16b401d8673008a012420483630962375c03c87cc808b00f4010803500521e3c0614043806a00840228029018500d60108135007a002c00c8035008641041018ffb043e089c0298167018a00ec0ea880080a74104101808c808700640b38021033a1274020cd6b03061e7201ac00b0306062c0338035093a0d140209041034a010c14e80ff1849010e0c585d48083019c36381a91c8500d63cf803b0032059c010819d071e019c00580c5011a14941d0867300ae286403c81f300921f3443880348057093c15c40218032008401e81670306062c00a83950056127432a8c1b03461e743bd80c307820d4a015c03b0062023400581eb0ce60e8401080150032059c01e81d1005600e477e87850de626947f08c91009100ae018808d0a5a002c0f583a1007a0e540c581830042078c0158e7f09ba3bb42b7843b00e900ae00c8167002a074400581eb007a030c39583490092068c0c784091ee5008601e81830316198408281ed0086008450b8e37044217b48124021807a07b408286610062002c01d8d130056008401c8efb00ce0cec051851680573d240264021841607b40058031007a0414689803b072a198400c816703ea2fa402990250b9e113c0e687890122050402a401f8caa020200cc0191d4604d200cc03d19be00f429e8e8f0185005e00f801b0185002e0108019001600ac00b840d1e4e189c37c868a8057002c01580031aca00cc01080190016404437c80290d160e54482402b804217ec33780410032002c5fd81212022016c37c81f30d1617242dd85c700063a9401480b30136042c05d80c30a4a076c3da801b1ae2335436e86391aa635b42698ea9042a00ac2bb402180160082020c019001609ac2e5868b0043304c00140198936048400c800b0006362c33e8021076a273c6b580f31ad6002c80880030242016c0f98f930082008424d89cf17f61c1403e8eff178a3d8401480150186042c019801b00fd01066d780168043048424d800b004239fc001840d1b161b3c793867d14f900860058f931df2019c007807b0051006624d81211e12005e001800b8242144c0058017081a1e4c1c79004802f3e4c7718ef90062144c102812d0042006400b815102960254370809500260de412b85ff03e201a200bc019004235ac09080171dfe01cc7c98ee31df200c40098513040a04b44e787a906f2052407e801503e219a404486e1101d00660058d6b002e00641c3835720c23dd472240198042005c018800b07aa0f341e08d6b1dfe2fec01e8f931dc6004c00c848100ca39146e48063071a06640204065804606040be801b1eb5018e265800a8033002c6b580170242273c7228019001635ac1e683d50242273c6e4801712023912020c35f03ea05a42da4021801635ac032401986b2129c1b54017802e3be420b86851ace052c0a88dc70b96170c2e4800b0b762b0c0188513040a04b4781801d0cd233fc10640179df2105c3428d6702a60544240812117f6172c2e185c90016) (ReplayFast.packedGroup 4 0x8143d4801d06ae004c0c2802a802741146b5800d0006001c10282070f52000407e801d079a009c1ab83d51b92002c7d1809d1a8a256c0c94007800203f40138d6b001a000c005904502e23a5c02b805b154e432c08f8137005e3552000c02d001a000c0229045002a00ec0008e9700b62a9c73b86eb058e35ac005811704aa3552000c015005a011400990e30032003401081f31a86000401a8cd50082011c003803c806b438c00c800b01ca04ec01f86430069009e6b5802d001a000c0228013001641141b5836902e2346c10385850b1a0a9401b803b0d26028c0a24021805a002c0068003008a00a40198177208a01240138aa71d2e016c73b8171023e04dc08d8369219609ec0168161001601140b9800d005200cc07a8177208a008400a802f86f209541ea83cd06ae3724015809d05f5009e016802f004e438c00c819b008a05cc00680f503e6004c10a85270dfe34d4379843d217e39640e280150c6604cc0ac4049805a00bc01390e30032066c0228173001a03d40bb904500aa015c70d86c7023604540f9801304aa058410a852700421bfc00a8d350de603f40c9814e808b017c006c02d208a00346b5802f00ca010c014839521c6002c07f8045093a247c1e081ab02da25841bb81c906d6129c0244045808600a4022804d0049)) (q (ReplayFast.packedGroup 3 0x64005800110ce359439580070052008c02180b5013600cc007806103b614943da801b0dba1b5400484d3002a004468d8d031e71001e07f80010016001c286800d0236013c02d400d872a39a41f0854d07760e32003c0ff0002219c0058007009a00340128d6b03690036751803100060e54006816f02ee127400f400d9d4600c400180ff0e560d2487180190016000482284c1019e01c40ac804b0742102475040078002283c005804d00620294059803900050006871801900160114014800d005a000c0008043016e02a405a800f06ee066c2418369117a01447344001801a000c8228d6b004e000407e8007040e) (ReplayFast.packedGroup 2 0x10016438c00c8003006242e44a6805300520f640118043016a02cc24580051aca00cc00780170f6a076c1e08f9f0dba1b6402d8d6d0e9e07cc10b83f70d4607a2002c0010006002c85c8d1b04de00c4014894d00a6438c00c9045000a03ec3bf80a11cd202b2001c00321c6))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok29796 : (runProg 6 (evenMask 217) (s29796,get4 s29796 0) p29796).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012556.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H3_R1_H4_R1_H1_R1_H4_R1.H4 := by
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
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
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
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z381 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z387 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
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
  have Z671 := (m.sepC 13 (by decide))
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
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
  have Z724 := (m.sepC 14 (by decide))
  have Z737 := (m.upC 14 0 [12, 10, 46] (by decide))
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
  have Z770 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z830 := (m.sepC 16 (by decide))
  have Z842 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z859 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z910 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z913 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z914 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z916 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z918 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z935 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z944 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z973 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z977 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z1006 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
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
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1051 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1055 := (m.upC 20 0 [22, 16, 52] (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1066 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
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
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1149 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1150 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1152 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1182 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1183 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1202 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1225 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1226 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1230 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1231 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1233 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1234 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1237 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1243 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1244 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1246 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1248 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1249 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1258 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1269 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1284 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1295 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1296 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1352 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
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
  have Z1393 := (m.lowC 26 1 [27, 24, 30, 18, 10, 58] (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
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
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1467 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1477 := (m.upC 28 1 [29, 30, 60] (by decide))
  have Z1483 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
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
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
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
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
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
  have Z1621 := (m.upC 31 0 [29, 23, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1878 := (m.upC 36 0 [38, 32] (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
  have Z1882 := (m.upC 36 0 [32, 44] (by decide))
  have Z1883 := (m.upC 36 0 [32, 52] (by decide))
  have Z1885 := (m.upC 36 0 [44, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1957 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1960 := (m.upC 38 0 [39, 36, 46] (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2032 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2036 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2037 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2131 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2162 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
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
  have Z2247 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2249 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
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
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2350 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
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
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2403 := (m.lowC 46 0 [47, 44, 42, 38, 62] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2407 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2436 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2438 := (m.upC 47 0 [46, 45, 63] (by decide))
  have Z2440 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2441 := (m.upC 47 0 [46, 43, 63] (by decide))
  have Z2443 := (m.upC 47 0 [46, 39, 63] (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2447 := (m.upC 47 0 [45, 43, 63] (by decide))
  have Z2449 := (m.upC 47 0 [45, 39, 63] (by decide))
  have Z2452 := (m.upC 47 0 [43, 39, 63] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2497 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2542 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2552 := (m.upC 49 0 [51, 53, 57] (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2558 := (m.upC 49 0 [53, 57, 33] (by decide))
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
  have Z2594 := (m.sepC 50 (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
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
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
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
  have Z2828 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2831 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2948 := (m.upC 57 0 [56, 59, 49] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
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
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3069 := (m.upC 59 0 [63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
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
  have Z3160 := (m.upC 61 0 [60, 63, 53] (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3169 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3174 := (m.upC 61 0 [63, 45, 29] (by decide))
  have Z3175 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3188 := (m.upC 61 1 [60, 63, 29] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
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
  have Z3214 := (m.upC 62 0 [63, 60, 46] (by decide))
  have Z3219 := (m.upC 62 0 [63, 54, 46] (by decide))
  have Z3221 := (m.upC 62 0 [63, 46, 30] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3240 := (m.upC 62 1 [63, 60, 46] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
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
  have Z3288 := (m.lowC 63 0 [62, 61, 55, 47, 31] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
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
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3887 := (m.bitC 63 0 (by decide))
  have Z3891 := (m.bitC 63 4 (by decide))
  have Z3991 := (m.poolC true [7, 21] [32] 0 0 (by decide))
  have Z4035 := (m.poolC true [7, 55] [32] 0 0 (by decide))
  have Z4131 := (m.poolC true [13, 21] [32] 0 0 (by decide))
  have Z4171 := (m.poolC true [13, 50] [32] 0 0 (by decide))
  have Z4323 := (m.poolC true [21, 28] [32] 0 0 (by decide))
  have Z4355 := (m.poolC true [21, 55] [32] 0 0 (by decide))
  have Z4455 := (m.poolC true [25, 55] [32] 0 0 (by decide))
  have Z4539 := (m.poolC true [31, 55] [32] 0 0 (by decide))
  have Z4575 := (m.poolC true [35, 55] [32] 0 0 (by decide))
  have Z4659 := (m.poolC true [47, 55] [32] 0 0 (by decide))
  have Z4711 := (m.poolC true [55, 59] [32] 0 0 (by decide))
  have Z4719 := (m.poolC true [55, 62] [32] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 28, 55] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 28, 59] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 28, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 42, 62] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 49, 55] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 50, 55] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 55, 61] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 55, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5953 := (m.poolC false [3, 5] [24] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [24] 1 0 (by decide))
  have Z5955 := (m.poolC false [3, 5] [58] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [58] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 12] [24] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 12] [58] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 23] [58] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 29] [58] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [24] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [58] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 39] [24] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 39] [58] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 45] [24] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 45] [58] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 46] [24] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 46] [58] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 51] [24] 1 0 (by decide))
  have Z6018 := (m.poolC false [3, 53] [24] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 53] [58] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 54] [58] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 23] [24] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 23] [58] 0 1 (by decide))
  have Z6061 := (m.poolC false [5, 33] [24] 0 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [24] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [58] 0 1 (by decide))
  have Z6069 := (m.poolC false [5, 39] [24] 0 0 (by decide))
  have Z6070 := (m.poolC false [5, 39] [24] 1 0 (by decide))
  have Z6071 := (m.poolC false [5, 39] [58] 0 0 (by decide))
  have Z6072 := (m.poolC false [5, 39] [58] 0 1 (by decide))
  have Z6077 := (m.poolC false [5, 45] [24] 0 0 (by decide))
  have Z6078 := (m.poolC false [5, 45] [24] 1 0 (by decide))
  have Z6079 := (m.poolC false [5, 45] [58] 0 0 (by decide))
  have Z6080 := (m.poolC false [5, 45] [58] 0 1 (by decide))
  have Z6081 := (m.poolC false [5, 46] [24] 0 0 (by decide))
  have Z6082 := (m.poolC false [5, 46] [24] 1 0 (by decide))
  have Z6083 := (m.poolC false [5, 46] [58] 0 0 (by decide))
  have Z6085 := (m.poolC false [5, 51] [24] 0 0 (by decide))
  have Z6086 := (m.poolC false [5, 51] [24] 1 0 (by decide))
  have Z6087 := (m.poolC false [5, 51] [58] 0 0 (by decide))
  have Z6089 := (m.poolC false [5, 53] [24] 0 0 (by decide))
  have Z6090 := (m.poolC false [5, 53] [24] 1 0 (by decide))
  have Z6091 := (m.poolC false [5, 53] [58] 0 0 (by decide))
  have Z6092 := (m.poolC false [5, 53] [58] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 54] [24] 1 0 (by decide))
  have Z6096 := (m.poolC false [5, 54] [58] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 63] [24] 1 0 (by decide))
  have Z6261 := (m.poolC false [12, 39] [24] 0 0 (by decide))
  have Z6262 := (m.poolC false [12, 39] [24] 1 0 (by decide))
  have Z6264 := (m.poolC false [12, 39] [58] 0 1 (by decide))
  have Z6270 := (m.poolC false [12, 45] [24] 1 0 (by decide))
  have Z6271 := (m.poolC false [12, 45] [58] 0 0 (by decide))
  have Z6272 := (m.poolC false [12, 45] [58] 0 1 (by decide))
  have Z6274 := (m.poolC false [12, 46] [24] 1 0 (by decide))
  have Z6276 := (m.poolC false [12, 46] [58] 0 1 (by decide))
  have Z6286 := (m.poolC false [12, 54] [24] 1 0 (by decide))
  have Z6288 := (m.poolC false [12, 54] [58] 0 1 (by decide))
  have Z6450 := (m.poolC false [23, 29] [24] 1 0 (by decide))
  have Z6452 := (m.poolC false [23, 29] [58] 0 1 (by decide))
  have Z6462 := (m.poolC false [23, 39] [24] 1 0 (by decide))
  have Z6464 := (m.poolC false [23, 39] [58] 0 1 (by decide))
  have Z6470 := (m.poolC false [23, 45] [24] 1 0 (by decide))
  have Z6472 := (m.poolC false [23, 45] [58] 0 1 (by decide))
  have Z6474 := (m.poolC false [23, 46] [24] 1 0 (by decide))
  have Z6476 := (m.poolC false [23, 46] [58] 0 1 (by decide))
  have Z6482 := (m.poolC false [23, 53] [24] 1 0 (by decide))
  have Z6484 := (m.poolC false [23, 53] [58] 0 1 (by decide))
  have Z6488 := (m.poolC false [23, 54] [58] 0 1 (by decide))
  have Z6490 := (m.poolC false [23, 63] [24] 1 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [58] 0 1 (by decide))
  have Z6501 := (m.poolC false [29, 39] [24] 0 0 (by decide))
  have Z6502 := (m.poolC false [29, 39] [24] 1 0 (by decide))
  have Z6503 := (m.poolC false [29, 39] [58] 0 0 (by decide))
  have Z6504 := (m.poolC false [29, 39] [58] 0 1 (by decide))
  have Z6509 := (m.poolC false [29, 45] [24] 0 0 (by decide))
  have Z6513 := (m.poolC false [29, 46] [24] 0 0 (by decide))
  have Z6514 := (m.poolC false [29, 46] [24] 1 0 (by decide))
  have Z6515 := (m.poolC false [29, 46] [58] 0 0 (by decide))
  have Z6516 := (m.poolC false [29, 46] [58] 0 1 (by decide))
  have Z6524 := (m.poolC false [29, 53] [58] 0 1 (by decide))
  have Z6526 := (m.poolC false [29, 54] [24] 1 0 (by decide))
  have Z6530 := (m.poolC false [29, 63] [24] 1 0 (by decide))
  have Z6532 := (m.poolC false [29, 63] [58] 0 1 (by decide))
  have Z6537 := (m.poolC false [33, 39] [24] 0 0 (by decide))
  have Z6538 := (m.poolC false [33, 39] [24] 1 0 (by decide))
  have Z6539 := (m.poolC false [33, 39] [58] 0 0 (by decide))
  have Z6540 := (m.poolC false [33, 39] [58] 0 1 (by decide))
  have Z6549 := (m.poolC false [33, 46] [24] 0 0 (by decide))
  have Z6550 := (m.poolC false [33, 46] [24] 1 0 (by decide))
  have Z6551 := (m.poolC false [33, 46] [58] 0 0 (by decide))
  have Z6552 := (m.poolC false [33, 46] [58] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 53] [24] 1 0 (by decide))
  have Z6560 := (m.poolC false [33, 53] [58] 0 1 (by decide))
  have Z6563 := (m.poolC false [33, 54] [58] 0 0 (by decide))
  have Z6564 := (m.poolC false [33, 54] [58] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 63] [24] 1 0 (by decide))
  have Z6568 := (m.poolC false [33, 63] [58] 0 1 (by decide))
  have Z6605 := (m.poolC false [39, 45] [24] 0 0 (by decide))
  have Z6606 := (m.poolC false [39, 45] [24] 1 0 (by decide))
  have Z6607 := (m.poolC false [39, 45] [58] 0 0 (by decide))
  have Z6608 := (m.poolC false [39, 45] [58] 0 1 (by decide))
  have Z6610 := (m.poolC false [39, 46] [24] 1 0 (by decide))
  have Z6612 := (m.poolC false [39, 46] [58] 0 1 (by decide))
  have Z6614 := (m.poolC false [39, 51] [24] 1 0 (by decide))
  have Z6616 := (m.poolC false [39, 51] [58] 0 1 (by decide))
  have Z6617 := (m.poolC false [39, 53] [24] 0 0 (by decide))
  have Z6618 := (m.poolC false [39, 53] [24] 1 0 (by decide))
  have Z6619 := (m.poolC false [39, 53] [58] 0 0 (by decide))
  have Z6620 := (m.poolC false [39, 53] [58] 0 1 (by decide))
  have Z6622 := (m.poolC false [39, 54] [24] 1 0 (by decide))
  have Z6624 := (m.poolC false [39, 54] [58] 0 1 (by decide))
  have Z6626 := (m.poolC false [39, 63] [24] 1 0 (by decide))
  have Z6653 := (m.poolC false [45, 46] [24] 0 0 (by decide))
  have Z6654 := (m.poolC false [45, 46] [24] 1 0 (by decide))
  have Z6655 := (m.poolC false [45, 46] [58] 0 0 (by decide))
  have Z6656 := (m.poolC false [45, 46] [58] 0 1 (by decide))
  have Z6662 := (m.poolC false [45, 53] [24] 1 0 (by decide))
  have Z6664 := (m.poolC false [45, 53] [58] 0 1 (by decide))
  have Z6670 := (m.poolC false [45, 63] [24] 1 0 (by decide))
  have Z6674 := (m.poolC false [46, 51] [24] 1 0 (by decide))
  have Z6676 := (m.poolC false [46, 51] [58] 0 1 (by decide))
  have Z6677 := (m.poolC false [46, 53] [24] 0 0 (by decide))
  have Z6679 := (m.poolC false [46, 53] [58] 0 0 (by decide))
  have Z6682 := (m.poolC false [46, 54] [24] 1 0 (by decide))
  have Z6693 := (m.poolC false [51, 54] [24] 0 0 (by decide))
  have Z6702 := (m.poolC false [53, 54] [24] 1 0 (by decide))
  have Z6704 := (m.poolC false [53, 54] [58] 0 1 (by decide))
  have Z6706 := (m.poolC false [53, 63] [24] 1 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 46] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 23] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 12, 29] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 45] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 46] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 12, 53] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 54] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 12, 63] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 45] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 46] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 29, 46] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 54] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 29, 63] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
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
  have Z6873 := (m.poolC false [3, 45, 63] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 46, 53] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 46, 54] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 46, 63] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 29] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 12, 53] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 63] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 29, 46] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 54] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 46] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 54] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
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
  have Z7332 := (m.poolC false [12, 23, 29] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 23, 33] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 23, 45] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 23, 46] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 23, 53] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [12, 23, 54] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 23, 63] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 29, 33] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [12, 29, 39] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 29, 45] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [12, 29, 46] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 29, 51] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [12, 29, 53] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [12, 29, 54] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [12, 29, 63] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 33, 39] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 33, 45] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 33, 46] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 33, 53] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 33, 54] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 33, 63] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [12, 39, 45] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [12, 39, 53] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 39, 54] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [12, 39, 63] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 45, 46] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 45, 51] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 45, 53] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [12, 45, 54] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 45, 63] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [12, 46, 53] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 46, 54] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [12, 46, 63] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 51, 54] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [12, 51, 63] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [12, 53, 54] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [12, 53, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [12, 54, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 29, 46] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 29, 54] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 33, 46] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 33, 54] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 45, 46] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 45, 53] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 45, 54] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 45, 63] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 46, 51] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 46, 53] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 46, 54] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 46, 63] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [29, 33, 46] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 54] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [29, 39, 46] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [29, 39, 54] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [29, 45, 46] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [29, 45, 53] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [29, 45, 54] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [29, 45, 63] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [29, 46, 51] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [29, 46, 53] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [29, 46, 54] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [29, 46, 63] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [29, 51, 54] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 53, 54] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [29, 53, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [29, 54, 63] [] 0 0 (by decide))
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
  have Z7759 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 46, 53] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 46, 54] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 46, 63] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 53, 54] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 54, 63] [] 0 0 (by decide))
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
  have Z7813 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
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
  have Z7839 := (m.poolC false [45, 51, 63] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [45, 53, 54] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [45, 53, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [45, 54, 63] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [46, 51, 53] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [46, 51, 54] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [46, 53, 54] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [46, 53, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [46, 54, 63] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  intro h8 h21 h36 h38 h44 h56 h71 h74 h80 h82 h85 h99 h104 h108
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u21 := posOk (f:=f) (i:=21) ((cell (p:=z) (x:=20) (s:=0) (by decide) (by decide)).mpr h21)
  have u36 := negOk (f:=f) (i:=36) (fun eq => h36 ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u71 := posOk (f:=f) (i:=71) ((cell (p:=z) (x:=6) (s:=1) (by decide) (by decide)).mpr h71)
  have u74 := posOk (f:=f) (i:=74) ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mpr h74)
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u82 := posOk (f:=f) (i:=82) ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mpr h82)
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u99 := posOk (f:=f) (i:=99) ((cell (p:=z) (x:=34) (s:=1) (by decide) (by decide)).mpr h99)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u66 := (R u82 (R u74 (R u65 Z69 65) 74) 82)
  have u67 := (R u99 (R u71 (R u65 Z127 65) 71) 99)
  have u7 := (R u71 Z300 71)
  have u10 := (R u74 Z459 74)
  have u16 := (R u80 Z777 80)
  have u18 := (R u82 Z883 82)
  have u27 := Z1360
  have u91 := Z1361
  have u35 := (R u99 Z1765 99)
  have u37 := Z1871
  have u101 := Z1872
  have u103 := (R u101 (R u99 (R u71 Z1997 71) 99) 101)
  have u57 := Z2912
  have u121 := Z2913
  have u5 := (R u37 (R u21 (R u1 Z213 1) 21) 37)
  have u69 := (R u101 (R u71 (R u65 Z233 65) 71) 101)
  have u97 := (R u101 (R u99 (R u65 Z1698 65) 99) 101)
  have good : Claims4 f s29796 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R Z4812 u8 8),(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z1183,Z6482,Z1183,Z1183⟩,⟨(R u37 Z2281 37),Z7694,(R u37 Z2281 37),(R u37 Z2281 37)⟩,Z3052⟩,⟨⟨(R u74 Z492 74),Z5124,(R u74 Z492 74),(R u74 Z492 74)⟩,⟨(R u27 Z1398 27),Z6719,(R u27 Z1398 27),(R u27 Z1398 27)⟩,⟨Z2435,Z7838,Z2435,Z2435⟩,Z3246⟩,⟨⟨(R u80 Z711 80),Z5507,(R u80 Z711 80),(R u80 Z711 80)⟩,⟨Z1552,Z6922,Z1552,Z1552⟩,Z2651,Z3547⟩,⟨⟨(R u82 (R Z934 u66 66) 82),Z5953,(R u82 (R Z934 u66 66) 82),(R u82 (R Z934 u66 66) 82)⟩,⟨(R u37 Z1883 37),Z7348,(R u37 Z1883 37),(R u37 Z1883 37)⟩,Z2836,Z3817⟩⟩,⟨⟨⟨(R u1 Z90 1),(R Z4857 u8 8),(R u1 Z90 1),(R u1 Z90 1)⟩,⟨Z1232,Z6530,Z1232,Z1232⟩,⟨Z2329,Z7725,Z2329,Z2329⟩,(R u121 Z3136 121)⟩,⟨⟨(R u91 Z548 91),(R Z5188 u56 56),(R u91 Z548 91),(R u91 Z548 91)⟩,⟨Z1447,Z6775,Z1447,Z1447⟩,(R u57 Z2490 57),Z3276⟩,⟨⟨(R u80 (R u71 Z759 71) 80),(R Z5649 u56 56),(R u80 (R u71 Z759 71) 80),(R u80 (R u71 Z759 71) 80)⟩,⟨(R u91 Z1597 91),Z6981,(R u91 Z1597 91),(R u91 Z1597 91)⟩,Z2699,Z3614⟩,⟨⟨(R u82 Z1019 82),Z6014,(R u82 Z1019 82),(R u82 Z1019 82)⟩,⟨(R u37 Z1972 37),(R Z7376 u104 104),(R u37 Z1972 37),(R u37 Z1972 37)⟩,Z2896,Z3866⟩⟩,⟨⟨⟨(R (R (R Z270 u5 5) u8 8) u38 38),(R (R Z4900 u8 8) u56 56),(R (R (R Z270 u5 5) u8 8) u38 38),(R (R (R Z270 u5 5) u8 8) u38 38)⟩,⟨(R u57 (R u27 Z1267 27) 57),(R Z6605 u104 104),(R u57 (R u27 Z1267 27) 57),(R u57 (R u27 Z1267 27) 57)⟩,⟨Z2367,Z7757,Z2367,Z2367⟩,Z3175⟩,⟨⟨Z621,(R Z5399 u56 56),Z621,Z621⟩,⟨Z1503,Z6835,Z1503,Z1503⟩,Z2568,Z3315⟩,⟨⟨(R u80 Z813 80),Z5736,(R u80 Z813 80),(R u80 Z813 80)⟩,⟨(R u80 Z1649 80),(R Z7010 u104 104),(R u80 Z1649 80),(R u80 Z1649 80)⟩,Z2760,Z3668⟩,⟨⟨(R u21 (R Z1063 u5 5) 21),Z6080,(R u21 (R Z1063 u5 5) 21),(R u21 (R Z1063 u5 5) 21)⟩,⟨Z2117,Z7637,Z2117,Z2117⟩,(R u121 Z2934 121),(R Z4355 u56 56)⟩⟩,⟨⟨⟨(R u71 Z382 71),(R Z5038 u56 56),(R u71 Z382 71),(R u71 Z382 71)⟩,⟨(R u91 Z1378 91),Z6654,(R u91 Z1378 91),(R u91 Z1378 91)⟩,⟨Z2403,(R Z7807 u104 104),Z2403,Z2403⟩,Z3204⟩,⟨⟨Z681,Z5461,Z681,Z681⟩,⟨Z1520,Z6869,Z1520,Z1520⟩,Z2588,Z3441⟩,⟨⟨(R u21 (R u1 Z842 1) 21),Z5820,(R u21 (R u1 Z842 1) 21),(R u21 (R u1 Z842 1) 21)⟩,⟨(R (R Z1762 u66 66) u97 97),Z7032,(R (R Z1762 u66 66) u97 97),(R (R Z1762 u66 66) u97 97)⟩,Z2797,Z3754⟩,⟨⟨(R u82 Z1133 82),(R Z6264 u104 104),(R u82 Z1133 82),(R u82 Z1133 82)⟩,⟨(R Z2219 u108 108),(R Z7666 u104 104),(R Z2219 u108 108),(R Z2219 u108 108)⟩,(R u121 Z2974 121),(R Z4766 u8 8)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),(R (R Z4834 u8 8) u56 56),(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R Z1196 u85 85),Z6492,(R Z1196 u85 85),(R Z1196 u85 85)⟩,⟨(R u37 Z2291 37),(R Z7707 u104 104),(R u37 Z2291 37),(R u37 Z2291 37)⟩,Z3093⟩,⟨⟨(R u74 Z501 74),Z5135,(R u74 Z501 74),(R u74 Z501 74)⟩,⟨(R u27 Z1402 27),Z6725,(R u27 Z1402 27),(R u27 Z1402 27)⟩,⟨(R u44 Z2440 44),Z7842,(R u44 Z2440 44),(R u44 Z2440 44)⟩,Z3258⟩,⟨⟨(R u74 Z715 74),(R Z5568 u56 56),(R u74 Z715 74),(R u74 Z715 74)⟩,⟨(R u27 Z1560 27),Z6928,(R u27 Z1560 27),(R u27 Z1560 27)⟩,Z2674,Z3564⟩,⟨⟨(R u91 Z967 91),Z5966,(R u91 Z967 91),(R u91 Z967 91)⟩,⟨(R u101 Z1892 101),Z7352,(R u101 Z1892 101),(R u101 Z1892 101)⟩,Z2845,Z3823⟩⟩,⟨⟨⟨(R (R Z163 u8 8) u36 36),(R (R Z4865 u8 8) u36 36),(R (R Z163 u8 8) u36 36),(R (R Z163 u8 8) u36 36)⟩,⟨Z1238,(R Z6539 u104 104),Z1238,Z1238⟩,⟨Z2341,Z7730,Z2341,Z2341⟩,(R u121 Z3143 121)⟩,⟨⟨(R Z560 u67 67),Z5192,(R Z560 u67 67),(R Z560 u67 67)⟩,⟨Z1470,Z6818,Z1470,Z1470⟩,(R u121 Z2519 121),(R Z3285 u56 56)⟩,⟨⟨(R u71 Z765 71),(R (R Z5668 u36 36) u56 56),(R u71 Z765 71),(R u71 Z765 71)⟩,⟨(R Z1627 u16 16),Z6987,(R Z1627 u16 16),(R Z1627 u16 16)⟩,(R u37 Z2712 37),Z3619⟩,⟨⟨(R u82 Z1026 82),Z6054,(R u82 Z1026 82),(R u82 Z1026 82)⟩,⟨(R (R (R Z2035 u8 8) u38 38) u56 56),Z7386,(R (R (R Z2035 u8 8) u38 38) u56 56),(R (R (R Z2035 u8 8) u38 38) u56 56)⟩,(R Z2906 u104 104),Z3875⟩⟩,⟨⟨⟨(R (R Z295 u66 66) u69 69),Z4906,(R (R Z295 u66 66) u69 69),(R (R Z295 u66 66) u69 69)⟩,⟨(R u121 (R u91 Z1295 91) 121),(R Z6610 u104 104),(R u121 (R u91 Z1295 91) 121),(R u121 (R u91 Z1295 91) 121)⟩,⟨Z2376,Z7761,Z2376,Z2376⟩,Z3186⟩,⟨⟨(R Z640 u5 5),(R Z5413 u56 56),(R Z640 u5 5),(R Z640 u5 5)⟩,⟨Z1507,(R Z6840 u104 104),Z1507,Z1507⟩,(R u82 Z2574 82),Z3326⟩,⟨⟨(R u80 Z817 80),(R Z5749 u56 56),(R u80 Z817 80),(R u80 Z817 80)⟩,⟨(R u37 (R u1 Z1666 1) 37),(R Z7014 u104 104),(R u37 (R u1 Z1666 1) 37),(R u37 (R u1 Z1666 1) 37)⟩,(R Z2778 u38 38),Z3691⟩,⟨⟨Z1095,Z6085,Z1095,Z1095⟩,⟨Z2148,Z7642,Z2148,Z2148⟩,(R u121 Z2940 121),(R Z4659 u56 56)⟩⟩,⟨⟨⟨(R u80 Z390 80),Z5059,(R u80 Z390 80),(R u80 Z390 80)⟩,⟨(R u91 Z1382 91),Z6664,(R u91 Z1382 91),(R u91 Z1382 91)⟩,⟨Z2409,(R Z7811 u104 104),Z2409,Z2409⟩,Z3208⟩,⟨⟨(R u80 (R u74 Z698 74) 80),Z5473,(R u80 (R u74 Z698 74) 80),(R u80 (R u74 Z698 74) 80)⟩,⟨Z1534,Z6873,Z1534,Z1534⟩,(R Z2619 u35 35),Z3449⟩,⟨⟨(R u82 Z910 82),(R Z5849 u56 56),(R u82 Z910 82),(R u82 Z910 82)⟩,⟨(R (R u99 (R (R Z1813 u67 67) u97 97) 99) u103 103),Z7036,(R (R u99 (R (R Z1813 u67 67) u97 97) 99) u103 103),(R (R u99 (R (R Z1813 u67 67) u97 97) 99) u103 103)⟩,Z2801,Z3776⟩,⟨⟨Z1137,Z6274,Z1137,Z1137⟩,⟨(R u44 Z2229 44),Z7677,(R u44 Z2229 44),(R u44 Z2229 44)⟩,(R u121 Z2978 121),(R Z4792 u8 8)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R (R Z4845 u8 8) u56 56),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z1206,(R Z6504 u104 104),Z1206,Z1206⟩,⟨(R u101 Z2310 101),(R Z7711 u104 104),(R u101 Z2310 101),(R u101 Z2310 101)⟩,(R Z3101 u108 108)⟩,⟨⟨(R u74 (R Z509 u66 66) 74),Z5146,(R u74 (R Z509 u66 66) 74),(R u74 (R Z509 u66 66) 74)⟩,⟨(R u91 Z1423 91),Z6729,(R u91 Z1423 91),(R u91 Z1423 91)⟩,⟨(R u44 Z2447 44),Z7847,(R u44 Z2447 44),(R u44 Z2447 44)⟩,Z3263⟩,⟨⟨(R (R Z749 u7 7) u16 16),(R Z5594 u56 56),(R (R Z749 u7 7) u16 16),(R (R Z749 u7 7) u16 16)⟩,⟨(R u27 Z1572 27),Z6971,(R u27 Z1572 27),(R u27 Z1572 27)⟩,Z2684,Z3575⟩,⟨⟨(R u91 Z980 91),Z5990,(R u91 Z980 91),(R u91 Z980 91)⟩,⟨(R u101 Z1937 101),Z7359,(R u101 Z1937 101),(R u101 Z1937 101)⟩,(R Z2855 u103 103),Z3833⟩⟩,⟨⟨⟨Z186,(R (R Z4885 u8 8) u56 56),Z186,Z186⟩,⟨Z1246,Z6551,Z1246,Z1246⟩,⟨(R Z2351 u38 38),(R Z7743 u104 104),(R Z2351 u38 38),(R Z2351 u38 38)⟩,Z3155⟩,⟨⟨(R u80 (R u74 Z592 74) 80),(R Z5308 u56 56),(R u80 (R u74 Z592 74) 80),(R u80 (R u74 Z592 74) 80)⟩,⟨(R Z1494 u85 85),Z6824,(R Z1494 u85 85),(R Z1494 u85 85)⟩,Z2541,Z3293⟩,⟨⟨(R u80 Z805 80),(R Z5702 u56 56),(R u80 Z805 80),(R u80 Z805 80)⟩,⟨(R u80 Z1635 80),Z6991,(R u80 Z1635 80),(R u80 Z1635 80)⟩,(R u101 Z2729 101),Z3635⟩,⟨⟨(R u82 Z1030 82),Z6064,(R u82 Z1030 82),(R u82 Z1030 82)⟩,⟨(R u57 Z2070 57),Z7391,(R u57 Z2070 57),(R u57 Z2070 57)⟩,(R Z2911 u104 104),Z3882⟩⟩,⟨⟨⟨(R u71 Z334 71),Z4963,(R u71 Z334 71),(R u71 Z334 71)⟩,⟨(R u82 Z1344 82),(R Z6617 u104 104),(R u82 Z1344 82),(R u82 Z1344 82)⟩,⟨Z2380,Z7765,Z2380,Z2380⟩,Z3196⟩,⟨⟨Z647,Z5432,Z647,Z647⟩,⟨Z1511,Z6846,Z1511,Z1511⟩,(R u82 Z2580 82),Z3353⟩,⟨⟨(R u80 Z821 80),(R Z5771 u36 36),(R u80 Z821 80),(R u80 Z821 80)⟩,⟨(R (R Z1733 u36 36) u38 38),Z7024,(R (R Z1733 u36 36) u38 38),(R (R Z1733 u36 36) u38 38)⟩,Z2788,Z3727⟩,⟨⟨(R u21 Z1103 21),Z6090,(R u21 Z1103 21),(R u21 Z1103 21)⟩,⟨(R u74 Z2161 74),Z7649,(R u74 Z2161 74),(R u74 Z2161 74)⟩,(R u121 Z2944 121),(R (R Z4747 u8 8) u56 56)⟩⟩,⟨⟨⟨(R u1 Z417 1),Z5091,(R u1 Z417 1),(R u1 Z417 1)⟩,⟨(R u91 Z1387 91),Z6677,(R u91 Z1387 91),(R u91 Z1387 91)⟩,⟨Z2421,(R Z7815 u104 104),Z2421,Z2421⟩,Z3214⟩,⟨⟨(R u74 Z702 74),(R Z5490 u56 56),(R u74 Z702 74),(R u74 Z702 74)⟩,⟨Z1542,Z6877,Z1542,Z1542⟩,(R u99 Z2626 99),Z3517⟩,⟨⟨(R u82 Z918 82),(R Z5853 u56 56),(R u82 Z918 82),(R u82 Z918 82)⟩,⟨(R u99 Z1848 99),Z7337,(R u99 Z1848 99),(R u99 Z1848 99)⟩,Z2805,Z3789⟩,⟨⟨(R Z1145 u85 85),Z6450,(R Z1145 u85 85),(R Z1145 u85 85)⟩,⟨(R u44 Z2236 44),Z7681,(R u44 Z2236 44),(R u44 Z2236 44)⟩,Z2998,(R Z4798 u8 8)⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69) u97 97),(R (R Z4849 u8 8) u36 36),(R (R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69) u97 97),(R (R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69) u97 97)⟩,⟨(R (R Z1226 u8 8) u56 56),Z6515,(R (R Z1226 u8 8) u56 56),(R (R Z1226 u8 8) u56 56)⟩,⟨(R u101 Z2317 101),Z7721,(R u101 Z2317 101),(R u101 Z2317 101)⟩,(R u57 Z3112 57)⟩,⟨⟨(R u27 Z518 27),Z5176,(R u27 Z518 27),(R u27 Z518 27)⟩,⟨(R u91 Z1428 91),Z6769,(R u91 Z1428 91),(R u91 Z1428 91)⟩,(R u80 Z2465 80),Z3268⟩,⟨⟨(R u80 Z754 80),Z5606,(R u80 Z754 80),(R u80 Z754 80)⟩,⟨(R u91 Z1590 91),Z6977,(R u91 Z1590 91),(R u91 Z1590 91)⟩,Z2691,Z3593⟩,⟨⟨Z1006,Z6006,Z1006,Z1006⟩,⟨(R u101 Z1941 101),(R Z7372 u104 104),(R u101 Z1941 101),(R u101 Z1941 101)⟩,Z2887,Z3854⟩⟩,⟨⟨⟨(R (R Z191 u66 66) u67 67),(R (R Z4890 u8 8) u56 56),(R (R Z191 u66 66) u67 67),(R (R Z191 u66 66) u67 67)⟩,⟨Z1251,Z6563,Z1251,Z1251⟩,⟨Z2358,(R Z7747 u104 104),Z2358,Z2358⟩,Z3169⟩,⟨⟨(R u80 (R u74 Z603 74) 80),Z5366,(R u80 (R u74 Z603 74) 80),(R u80 (R u74 Z603 74) 80)⟩,⟨(R Z1499 u85 85),Z6829,(R Z1499 u85 85),(R Z1499 u85 85)⟩,Z2553,Z3311⟩,⟨⟨(R u80 Z809 80),(R (R Z5713 u36 36) u56 56),(R u80 Z809 80),(R u80 Z809 80)⟩,⟨(R u80 Z1644 80),Z6997,(R u80 Z1644 80),(R u80 Z1644 80)⟩,(R u101 Z2740 101),Z3661⟩,⟨⟨Z1035,(R Z6072 u104 104),Z1035,Z1035⟩,⟨(R u121 Z2100 121),Z7396,(R u121 Z2100 121),(R u121 Z2100 121)⟩,(R u121 Z2930 121),(R (R Z4035 u8 8) u56 56)⟩⟩,⟨⟨⟨(R (R u71 (R Z350 u69 69) 71) u103 103),Z5022,(R (R u71 (R Z350 u69 69) 71) u103 103),(R (R u71 (R Z350 u69 69) 71) u103 103)⟩,⟨(R u74 Z1352 74),(R Z6622 u104 104),(R u74 Z1352 74),(R u74 Z1352 74)⟩,⟨Z2389,(R Z7803 u104 104),Z2389,Z2389⟩,Z3200⟩,⟨⟨(R Z669 u69 69),(R Z5450 u56 56),(R Z669 u69 69),(R Z669 u69 69)⟩,⟨Z1515,(R Z6859 u104 104),Z1515,Z1515⟩,Z2584,Z3375⟩,⟨⟨(R u80 Z826 80),Z5789,(R u80 Z826 80),(R u80 Z826 80)⟩,⟨Z1752,Z7028,Z1752,Z1752⟩,Z2793,Z3746⟩,⟨⟨Z1110,Z6096,Z1110,Z1110⟩,⟨Z2170,(R Z7662 u104 104),Z2170,Z2170⟩,(R u57 Z2950 57),(R Z4756 u8 8)⟩⟩,⟨⟨⟨(R u65 Z443 65),Z5100,(R u65 Z443 65),(R u65 Z443 65)⟩,⟨(R u91 Z1391 91),Z6702,(R u91 Z1391 91),(R u91 Z1391 91)⟩,⟨(R Z2430 u103 103),Z7834,(R Z2430 u103 103),(R Z2430 u103 103)⟩,Z3236⟩,⟨⟨Z707,(R Z5503 u56 56),Z707,Z707⟩,⟨Z1548,Z6882,Z1548,Z1548⟩,(R u99 Z2639 99),Z3524⟩,⟨⟨(R u82 Z927 82),(R Z5864 u56 56),(R u82 Z927 82),(R u82 Z927 82)⟩,⟨(R u37 Z1878 37),Z7342,(R u37 Z1878 37),(R u37 Z1878 37)⟩,(R Z2829 u56 56),Z3811⟩,⟨⟨(R u21 Z1152 21),Z6470,(R u21 Z1152 21),(R u21 Z1152 21)⟩,⟨(R u44 (R Z2247 u36 36) 44),Z7686,(R u44 (R Z2247 u36 36) 44),(R u44 (R Z2247 u36 36) 44)⟩,(R u121 (R u91 Z3029 91) 121),(R (R Z4803 u8 8) u36 36)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z4826 u8 8),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u71 Z1184 71),Z6484,(R u71 Z1184 71),(R u71 Z1184 71)⟩,⟨(R u37 Z2285 37),Z7695,(R u37 Z2285 37),(R u37 Z2285 37)⟩,(R u44 Z3069 44)⟩,⟨⟨(R u74 Z495 74),Z5125,(R u74 Z495 74),(R u74 Z495 74)⟩,⟨(R u27 Z1399 27),Z6720,(R u27 Z1399 27),(R u27 Z1399 27)⟩,⟨(R u44 Z2436 44),Z7839,(R u44 Z2436 44),(R u44 Z2436 44)⟩,Z3247⟩,⟨⟨(R u80 Z712 80),Z5508,(R u80 Z712 80),(R u80 Z712 80)⟩,⟨(R u27 Z1554 27),(R Z6924 u104 104),(R u27 Z1554 27),(R u27 Z1554 27)⟩,Z2656,Z3550⟩,⟨⟨(R u82 (R Z935 u66 66) 82),Z5954,(R u82 (R Z935 u66 66) 82),(R u82 (R Z935 u66 66) 82)⟩,⟨(R u37 Z1885 37),Z7349,(R u37 Z1885 37),(R u37 Z1885 37)⟩,Z2837,Z3818⟩⟩,⟨⟨⟨(R u1 Z91 1),(R Z4858 u8 8),(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1233,Z6532,Z1233,Z1233⟩,⟨Z2332,Z7726,Z2332,Z2332⟩,(R u121 Z3137 121)⟩,⟨⟨(R u91 Z550 91),(R Z5189 u56 56),(R u91 Z550 91),(R u91 Z550 91)⟩,⟨(R u21 Z1455 21),Z6776,(R u21 Z1455 21),(R u21 Z1455 21)⟩,(R u57 Z2493 57),Z3277⟩,⟨⟨(R u80 Z760 80),Z5656,(R u80 Z760 80),(R u80 Z760 80)⟩,⟨(R u91 Z1598 91),Z6982,(R u91 Z1598 91),(R u91 Z1598 91)⟩,Z2700,Z3615⟩,⟨⟨Z1021,Z6018,Z1021,Z1021⟩,⟨(R (R (R Z2032 u36 36) u38 38) u56 56),Z7383,(R (R (R Z2032 u36 36) u38 38) u56 56),(R (R (R Z2032 u36 36) u38 38) u56 56)⟩,Z2898,Z3868⟩⟩,⟨⟨⟨(R (R (R Z271 u5 5) u8 8) u38 38),(R Z4901 u8 8),(R (R (R Z271 u5 5) u8 8) u38 38),(R (R (R Z271 u5 5) u8 8) u38 38)⟩,⟨(R u57 (R u27 Z1269 27) 57),(R Z6606 u104 104),(R u57 (R u27 Z1269 27) 57),(R u57 (R u27 Z1269 27) 57)⟩,⟨Z2368,Z7758,Z2368,Z2368⟩,Z3178⟩,⟨⟨Z628,(R Z5404 u56 56),Z628,Z628⟩,⟨Z1504,Z6836,Z1504,Z1504⟩,Z2570,Z3316⟩,⟨⟨(R u80 Z814 80),Z5737,(R u80 Z814 80),(R u80 Z814 80)⟩,⟨(R u80 Z1651 80),(R Z7011 u104 104),(R u80 Z1651 80),(R u80 Z1651 80)⟩,(R (R Z2774 u38 38) u56 56),Z3670⟩,⟨⟨(R u21 (R Z1065 u5 5) 21),Z6081,(R u21 (R Z1065 u5 5) 21),(R u21 (R Z1065 u5 5) 21)⟩,⟨(R u44 Z2119 44),Z7638,(R u44 Z2119 44),(R u44 Z2119 44)⟩,(R u121 Z2935 121),(R Z4455 u56 56)⟩⟩,⟨⟨⟨(R u80 (R u71 Z384 71) 80),Z5039,(R u80 (R u71 Z384 71) 80),(R u80 (R u71 Z384 71) 80)⟩,⟨(R u91 Z1379 91),Z6655,(R u91 Z1379 91),(R u91 Z1379 91)⟩,⟨Z2404,(R Z7808 u104 104),Z2404,Z2404⟩,Z3205⟩,⟨⟨Z691,Z5462,Z691,Z691⟩,⟨Z1527,Z6870,Z1527,Z1527⟩,Z2594,Z3443⟩,⟨⟨(R u21 (R u1 Z849 1) 21),(R Z5843 u56 56),(R u21 (R u1 Z849 1) 21),(R u21 (R u1 Z849 1) 21)⟩,⟨(R (R Z1763 u66 66) u97 97),Z7033,(R (R Z1763 u66 66) u97 97),(R (R Z1763 u66 66) u97 97)⟩,Z2798,Z3756⟩,⟨⟨(R u82 Z1134 82),Z6270,(R u82 Z1134 82),(R u82 Z1134 82)⟩,⟨(R u44 Z2224 44),Z7673,(R u44 Z2224 44),(R u44 Z2224 44)⟩,(R u121 Z2975 121),(R Z4776 u8 8)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),(R Z4836 u8 8),(R u1 Z10 1),(R u1 Z10 1)⟩,⟨Z1201,(R Z6501 u104 104),Z1201,Z1201⟩,⟨(R u37 Z2294 37),(R Z7708 u104 104),(R u37 Z2294 37),(R u37 Z2294 37)⟩,Z3096⟩,⟨⟨(R u74 Z504 74),Z5136,(R u74 Z504 74),(R u74 Z504 74)⟩,⟨(R u27 Z1404 27),Z6726,(R u27 Z1404 27),(R u27 Z1404 27)⟩,⟨(R u44 Z2441 44),Z7843,(R u44 Z2441 44),(R u44 Z2441 44)⟩,Z3259⟩,⟨⟨(R u74 Z716 74),(R Z5583 u56 56),(R u74 Z716 74),(R u74 Z716 74)⟩,⟨(R u27 Z1565 27),Z6929,(R u27 Z1565 27),(R u27 Z1565 27)⟩,Z2675,Z3566⟩,⟨⟨(R u91 Z971 91),Z5968,(R u91 Z971 91),(R u91 Z971 91)⟩,⟨(R u101 Z1901 101),(R Z7354 u104 104),(R u101 Z1901 101),(R u101 Z1901 101)⟩,Z2847,Z3824⟩⟩,⟨⟨⟨(R (R Z164 u8 8) u36 36),(R Z4876 u8 8),(R (R Z164 u8 8) u36 36),(R (R Z164 u8 8) u36 36)⟩,⟨Z1242,(R Z6540 u104 104),Z1242,Z1242⟩,⟨Z2345,Z7731,Z2345,Z2345⟩,(R u121 Z3144 121)⟩,⟨⟨Z565,(R Z5218 u56 56),Z565,Z565⟩,⟨Z1476,Z6819,Z1476,Z1476⟩,(R u121 Z2525 121),(R Z3288 u56 56)⟩,⟨⟨Z766,(R Z5689 u56 56),Z766,Z766⟩,⟨(R Z1629 u16 16),Z6988,(R Z1629 u16 16),(R Z1629 u16 16)⟩,(R u37 Z2714 37),Z3620⟩,⟨⟨(R u82 Z1027 82),Z6056,(R u82 Z1027 82),(R u82 Z1027 82)⟩,⟨(R (R (R Z2036 u8 8) u36 36) u56 56),Z7387,(R (R (R Z2036 u8 8) u36 36) u56 56),(R (R (R Z2036 u8 8) u36 36) u56 56)⟩,(R Z2908 u104 104),Z3879⟩⟩,⟨⟨⟨(R (R Z296 u66 66) u69 69),Z4957,(R (R Z296 u66 66) u69 69),(R (R Z296 u66 66) u69 69)⟩,⟨(R u121 (R u91 Z1296 91) 121),(R Z6612 u104 104),(R u121 (R u91 Z1296 91) 121),(R u121 (R u91 Z1296 91) 121)⟩,⟨Z2377,Z7762,Z2377,Z2377⟩,Z3188⟩,⟨⟨(R Z642 u5 5),(R Z5414 u56 56),(R Z642 u5 5),(R Z642 u5 5)⟩,⟨Z1508,Z6842,Z1508,Z1508⟩,(R u82 Z2577 82),Z3339⟩,⟨⟨(R u80 Z818 80),(R Z5754 u36 36),(R u80 Z818 80),(R u80 Z818 80)⟩,⟨(R u37 (R u1 Z1677 1) 37),(R Z7015 u104 104),(R u37 (R u1 Z1677 1) 37),(R u37 (R u1 Z1677 1) 37)⟩,(R (R Z2779 u38 38) u56 56),Z3694⟩,⟨⟨(R u21 Z1097 21),Z6086,(R u21 Z1097 21),(R u21 Z1097 21)⟩,⟨(R u74 Z2150 74),(R Z7644 u104 104),(R u74 Z2150 74),(R u74 Z2150 74)⟩,(R u121 Z2941 121),(R Z4711 u56 56)⟩⟩,⟨⟨⟨(R u80 Z393 80),Z5071,(R u80 Z393 80),(R u80 Z393 80)⟩,⟨(R u91 Z1383 91),Z6670,(R u91 Z1383 91),(R u91 Z1383 91)⟩,⟨Z2414,(R Z7812 u104 104),Z2414,Z2414⟩,Z3209⟩,⟨⟨(R u80 Z699 80),Z5474,(R u80 Z699 80),(R u80 Z699 80)⟩,⟨Z1535,Z6874,Z1535,Z1535⟩,(R Z2620 u35 35),Z3451⟩,⟨⟨(R u82 Z913 82),Z5850,(R u82 Z913 82),(R u82 Z913 82)⟩,⟨(R (R u99 (R (R Z1814 u67 67) u97 97) 99) u103 103),Z7332,(R (R u99 (R (R Z1814 u67 67) u97 97) 99) u103 103),(R (R u99 (R (R Z1814 u67 67) u97 97) 99) u103 103)⟩,Z2802,Z3780⟩,⟨⟨(R u82 Z1138 82),Z6276,(R u82 Z1138 82),(R u82 Z1138 82)⟩,⟨(R u44 Z2230 44),Z7678,(R u44 Z2230 44),(R u44 Z2230 44)⟩,(R u121 Z2979 121),(R (R Z4795 u8 8) u56 56)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R Z4846 u8 8),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z1212,Z6509,Z1212,Z1212⟩,⟨(R u101 Z2311 101),Z7718,(R u101 Z2311 101),(R u101 Z2311 101)⟩,(R Z3102 u108 108)⟩,⟨⟨(R u74 (R Z510 u66 66) 74),(R (R Z5153 u36 36) u56 56),(R u74 (R Z510 u66 66) 74),(R u74 (R Z510 u66 66) 74)⟩,⟨(R u91 Z1424 91),Z6730,(R u91 Z1424 91),(R u91 Z1424 91)⟩,⟨Z2449,Z7848,Z2449,Z2449⟩,Z3264⟩,⟨⟨(R u80 Z751 80),Z5596,(R u80 Z751 80),(R u80 Z751 80)⟩,⟨(R u91 Z1580 91),Z6972,(R u91 Z1580 91),(R u91 Z1580 91)⟩,Z2685,Z3577⟩,⟨⟨(R Z985 u67 67),Z5992,(R Z985 u67 67),(R Z985 u67 67)⟩,⟨(R u101 Z1938 101),Z7360,(R u101 Z1938 101),(R u101 Z1938 101)⟩,(R Z2856 u103 103),Z3835⟩⟩,⟨⟨⟨(R (R Z188 u66 66) u67 67),(R Z4886 u8 8),(R (R Z188 u66 66) u67 67),(R (R Z188 u66 66) u67 67)⟩,⟨Z1248,Z6552,Z1248,Z1248⟩,⟨(R Z2353 u38 38),(R Z7744 u104 104),(R Z2353 u38 38),(R Z2353 u38 38)⟩,Z3158⟩,⟨⟨(R u74 Z593 74),Z5320,(R u74 Z593 74),(R u74 Z593 74)⟩,⟨(R Z1495 u85 85),Z6826,(R Z1495 u85 85),(R Z1495 u85 85)⟩,Z2542,Z3294⟩,⟨⟨(R u80 Z806 80),(R Z5703 u56 56),(R u80 Z806 80),(R u80 Z806 80)⟩,⟨(R u80 Z1640 80),(R Z6993 u104 104),(R u80 Z1640 80),(R u80 Z1640 80)⟩,(R u101 Z2732 101),Z3637⟩,⟨⟨(R u82 Z1031 82),(R Z6069 u104 104),(R u82 Z1031 82),(R u82 Z1031 82)⟩,⟨Z2086,Z7393,Z2086,Z2086⟩,(R u57 Z2923 57),Z3887⟩⟩,⟨⟨⟨(R u71 (R (R Z347 u67 67) u69 69) 71),(R Z5014 u36 36),(R u71 (R (R Z347 u67 67) u69 69) 71),(R u71 (R (R Z347 u67 67) u69 69) 71)⟩,⟨(R u74 Z1345 74),(R Z6618 u104 104),(R u74 Z1345 74),(R u74 Z1345 74)⟩,⟨Z2381,Z7766,Z2381,Z2381⟩,Z3197⟩,⟨⟨(R Z665 u69 69),(R Z5439 u56 56),(R Z665 u69 69),(R Z665 u69 69)⟩,⟨Z1512,Z6847,Z1512,Z1512⟩,Z2581,Z3359⟩,⟨⟨(R u80 Z823 80),(R (R Z5775 u36 36) u56 56),(R u80 Z823 80),(R u80 Z823 80)⟩,⟨(R (R Z1734 u36 36) u38 38),Z7025,(R (R Z1734 u36 36) u38 38),(R (R Z1734 u36 36) u38 38)⟩,Z2790,Z3732⟩,⟨⟨(R u21 Z1104 21),Z6091,(R u21 Z1104 21),(R u21 Z1104 21)⟩,⟨(R u74 Z2162 74),Z7650,(R u74 Z2162 74),(R u74 Z2162 74)⟩,(R u121 Z2945 121),(R Z4752 u8 8)⟩⟩,⟨⟨⟨(R u74 (R u65 Z434 65) 74),Z5095,(R u74 (R u65 Z434 65) 74),(R u74 (R u65 Z434 65) 74)⟩,⟨(R u91 Z1388 91),Z6679,(R u91 Z1388 91),(R u91 Z1388 91)⟩,⟨Z2424,(R Z7816 u104 104),Z2424,Z2424⟩,Z3219⟩,⟨⟨(R u74 Z703 74),Z5491,(R u74 Z703 74),(R u74 Z703 74)⟩,⟨Z1543,Z6879,Z1543,Z1543⟩,Z2627,Z3519⟩,⟨⟨(R u82 Z920 82),(R Z5857 u56 56),(R u82 Z920 82),(R u82 Z920 82)⟩,⟨(R u99 Z1854 99),Z7338,(R u99 Z1854 99),(R u99 Z1854 99)⟩,Z2806,Z3792⟩,⟨⟨Z1148,Z6452,Z1148,Z1148⟩,⟨(R u44 Z2239 44),Z7683,(R u44 Z2239 44),(R u44 Z2239 44)⟩,(R u57 (R u27 Z3003 27) 57),(R Z4800 u8 8)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),(R Z4852 u8 8),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R (R Z1227 u8 8) u56 56),Z6516,(R (R Z1227 u8 8) u56 56),(R (R Z1227 u8 8) u56 56)⟩,⟨(R u101 Z2320 101),Z7722,(R u101 Z2320 101),(R u101 Z2320 101)⟩,(R u57 Z3117 57)⟩,⟨⟨(R u27 Z520 27),Z5177,(R u27 Z520 27),(R u27 Z520 27)⟩,⟨(R u91 Z1429 91),(R Z6771 u104 104),(R u91 Z1429 91),(R u91 Z1429 91)⟩,(R u80 Z2471 80),Z3270⟩,⟨⟨(R u80 (R u71 Z755 71) 80),(R (R Z5613 u36 36) u56 56),(R u80 (R u71 Z755 71) 80),(R u80 (R u71 Z755 71) 80)⟩,⟨(R u91 Z1591 91),Z6978,(R u91 Z1591 91),(R u91 Z1591 91)⟩,Z2692,Z3595⟩,⟨⟨Z1008,Z6008,Z1008,Z1008⟩,⟨(R Z1957 u104 104),(R Z7373 u104 104),(R Z1957 u104 104),(R Z1957 u104 104)⟩,Z2889,Z3859⟩⟩,⟨⟨⟨Z247,(R (R Z4894 u8 8) u56 56),Z247,Z247⟩,⟨Z1252,Z6564,Z1252,Z1252⟩,⟨Z2361,Z7754,Z2361,Z2361⟩,Z3172⟩,⟨⟨(R u74 Z605 74),(R Z5369 u56 56),(R u74 Z605 74),(R u74 Z605 74)⟩,⟨Z1500,(R Z6831 u104 104),Z1500,Z1500⟩,Z2558,Z3312⟩,⟨⟨(R u80 Z810 80),Z5733,(R u80 Z810 80),(R u80 Z810 80)⟩,⟨(R u80 Z1646 80),Z6998,(R u80 Z1646 80),(R u80 Z1646 80)⟩,(R Z2748 u85 85),Z3663⟩,⟨⟨Z1040,Z6077,Z1040,Z1040⟩,⟨(R u121 Z2102 121),Z7397,(R u121 Z2102 121),(R u121 Z2102 121)⟩,(R u121 Z2931 121),Z4131⟩⟩,⟨⟨⟨(R (R u71 (R (R Z352 u67 67) u69 69) 71) u103 103),Z5026,(R (R u71 (R (R Z352 u67 67) u69 69) 71) u103 103),(R (R u71 (R (R Z352 u67 67) u69 69) 71) u103 103)⟩,⟨(R u82 (R u74 Z1353 74) 82),(R Z6624 u104 104),(R u82 (R u74 Z1353 74) 82),(R u82 (R u74 Z1353 74) 82)⟩,⟨Z2392,(R Z7804 u104 104),Z2392,Z2392⟩,Z3201⟩,⟨⟨Z671,Z5452,Z671,Z671⟩,⟨Z1516,(R Z6860 u104 104),Z1516,Z1516⟩,(R u82 Z2585 82),Z3376⟩,⟨⟨(R u80 Z827 80),Z5793,(R u80 Z827 80),(R u80 Z827 80)⟩,⟨(R Z1759 u97 97),Z7029,(R Z1759 u97 97),(R Z1759 u97 97)⟩,Z2794,Z3749⟩,⟨⟨Z1111,Z6098,Z1111,Z1111⟩,⟨(R u99 Z2207 99),(R Z7663 u104 104),(R u99 Z2207 99),(R u99 Z2207 99)⟩,(R u57 Z2951 57),(R Z4757 u8 8)⟩⟩,⟨⟨⟨(R u74 Z488 74),Z5115,(R u74 Z488 74),(R u74 Z488 74)⟩,⟨(R u91 Z1393 91),Z6704,(R u91 Z1393 91),(R u91 Z1393 91)⟩,⟨(R Z2432 u103 103),Z7835,(R Z2432 u103 103),(R Z2432 u103 103)⟩,Z3239⟩,⟨⟨(R u80 (R u74 Z708 74) 80),(R Z5504 u56 56),(R u80 (R u74 Z708 74) 80),(R u80 (R u74 Z708 74) 80)⟩,⟨Z1549,Z6883,Z1549,Z1549⟩,Z2642,Z3525⟩,⟨⟨(R u82 (R Z930 u66 66) 82),(R Z5869 u56 56),(R u82 (R Z930 u66 66) 82),(R u82 (R Z930 u66 66) 82)⟩,⟨(R u37 Z1879 37),Z7343,(R u37 Z1879 37),(R u37 Z1879 37)⟩,(R Z2830 u56 56),Z3813⟩,⟨⟨(R u71 Z1180 71),Z6472,(R u71 Z1180 71),(R u71 Z1180 71)⟩,⟨(R u44 (R Z2249 u36 36) 44),(R Z7689 u104 104),(R u44 (R Z2249 u36 36) 44),(R u44 (R Z2249 u36 36) 44)⟩,(R u121 (R u91 Z3038 91) 121),(R Z4806 u8 8)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R Z4827 u8 8),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u71 Z1193 71),Z6488,(R u71 Z1193 71),(R u71 Z1193 71)⟩,⟨(R u37 Z2287 37),Z7696,(R u37 Z2287 37),(R u37 Z2287 37)⟩,Z3074⟩,⟨⟨(R u74 Z497 74),Z5127,(R u74 Z497 74),(R u74 Z497 74)⟩,⟨(R u27 Z1400 27),Z6721,(R u27 Z1400 27),(R u27 Z1400 27)⟩,⟨Z2437,Z7840,Z2437,Z2437⟩,Z3251⟩,⟨⟨(R u80 Z713 80),Z5535,(R u80 Z713 80),(R u80 Z713 80)⟩,⟨(R u27 Z1558 27),Z6926,(R u27 Z1558 27),(R u27 Z1558 27)⟩,Z2662,Z3551⟩,⟨⟨(R u27 Z944 27),Z5955,(R u27 Z944 27),(R u27 Z944 27)⟩,⟨(R (R u37 (R Z1888 u5 5) 37) u38 38),Z7350,(R (R u37 (R Z1888 u5 5) 37) u38 38),(R (R u37 (R Z1888 u5 5) 37) u38 38)⟩,Z2839,Z3820⟩⟩,⟨⟨⟨Z141,(R (R Z4859 u8 8) u36 36),Z141,Z141⟩,⟨Z1234,(R Z6537 u104 104),Z1234,Z1234⟩,⟨Z2336,Z7728,Z2336,Z2336⟩,(R u121 Z3138 121)⟩,⟨⟨(R u91 Z554 91),Z5190,(R u91 Z554 91),(R u91 Z554 91)⟩,⟨(R u21 Z1461 21),Z6777,(R u21 Z1461 21),(R u21 Z1461 21)⟩,(R u57 Z2497 57),Z3280⟩,⟨⟨(R u71 Z761 71),(R Z5659 u56 56),(R u71 Z761 71),(R u71 Z761 71)⟩,⟨Z1606,(R Z6984 u104 104),Z1606,Z1606⟩,(R u37 Z2703 37),Z3616⟩,⟨⟨Z1022,Z6020,Z1022,Z1022⟩,⟨(R (R (R Z2033 u8 8) u36 36) u38 38),Z7384,(R (R (R Z2033 u8 8) u36 36) u38 38),(R (R (R Z2033 u8 8) u36 36) u38 38)⟩,Z2900,Z3873⟩⟩,⟨⟨⟨(R (R Z272 u5 5) u38 38),(R Z4902 u8 8),(R (R Z272 u5 5) u38 38),(R (R Z272 u5 5) u38 38)⟩,⟨(R u121 (R u91 Z1284 91) 121),(R Z6607 u104 104),(R u121 (R u91 Z1284 91) 121),(R u121 (R u91 Z1284 91) 121)⟩,⟨Z2369,Z7759,Z2369,Z2369⟩,Z3180⟩,⟨⟨Z634,(R Z5408 u56 56),Z634,Z634⟩,⟨Z1505,Z6837,Z1505,Z1505⟩,(R u82 Z2571 82),Z3321⟩,⟨⟨(R u80 Z815 80),(R Z5747 u56 56),(R u80 Z815 80),(R u80 Z815 80)⟩,⟨(R u80 Z1652 80),(R Z7012 u104 104),(R u80 Z1652 80),(R u80 Z1652 80)⟩,(R (R Z2776 u38 38) u56 56),Z3689⟩,⟨⟨(R u21 (R Z1066 u5 5) 21),Z6082,(R u21 (R Z1066 u5 5) 21),(R u21 (R Z1066 u5 5) 21)⟩,⟨(R u44 Z2128 44),Z7640,(R u44 Z2128 44),(R u44 Z2128 44)⟩,(R u121 Z2937 121),(R Z4539 u56 56)⟩⟩,⟨⟨⟨(R u71 Z385 71),(R Z5052 u56 56),(R u71 Z385 71),(R u71 Z385 71)⟩,⟨(R u91 Z1380 91),Z6656,(R u91 Z1380 91),(R u91 Z1380 91)⟩,⟨Z2406,(R Z7809 u104 104),Z2406,Z2406⟩,Z3206⟩,⟨⟨(R (R Z694 u10 10) u16 16),Z5463,(R (R Z694 u10 10) u16 16),(R (R Z694 u10 10) u16 16)⟩,⟨Z1530,Z6871,Z1530,Z1530⟩,Z2616,Z3446⟩,⟨⟨(R u82 (R u65 Z859 65) 82),(R Z5847 u56 56),(R u82 (R u65 Z859 65) 82),(R u82 (R u65 Z859 65) 82)⟩,⟨(R u99 Z1799 99),Z7034,(R u99 Z1799 99),(R u99 Z1799 99)⟩,Z2799,Z3763⟩,⟨⟨Z1135,Z6271,Z1135,Z1135⟩,⟨(R u44 Z2226 44),Z7675,(R u44 Z2226 44),(R u44 Z2226 44)⟩,(R u121 Z2976 121),(R Z4777 u8 8)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),(R Z4838 u8 8),(R u1 Z11 1),(R u1 Z11 1)⟩,⟨Z1202,(R Z6502 u104 104),Z1202,Z1202⟩,⟨(R u101 Z2304 101),(R Z7709 u104 104),(R u101 Z2304 101),(R u101 Z2304 101)⟩,(R Z3099 u108 108)⟩,⟨⟨(R u74 (R Z506 u66 66) 74),Z5141,(R u74 (R Z506 u66 66) 74),(R u74 (R Z506 u66 66) 74)⟩,⟨(R u91 Z1421 91),Z6727,(R u91 Z1421 91),(R u91 Z1421 91)⟩,⟨Z2443,Z7844,Z2443,Z2443⟩,Z3260⟩,⟨⟨Z724,Z5587,Z724,Z724⟩,⟨(R u27 Z1566 27),Z6930,(R u27 Z1566 27),(R u27 Z1566 27)⟩,Z2679,Z3572⟩,⟨⟨(R u91 Z973 91),Z5984,(R u91 Z973 91),(R u91 Z973 91)⟩,⟨(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u103 103),Z7356,(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u103 103),(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u103 103)⟩,Z2850,Z3825⟩⟩,⟨⟨⟨(R (R Z166 u8 8) u36 36),(R (R Z4879 u8 8) u56 56),(R (R Z166 u8 8) u36 36),(R (R Z166 u8 8) u36 36)⟩,⟨Z1243,Z6549,Z1243,Z1243⟩,⟨Z2348,Z7732,Z2348,Z2348⟩,(R u121 Z3149 121)⟩,⟨⟨(R u44 Z574 44),(R (R Z5273 u36 36) u56 56),(R u44 Z574 44),(R u44 Z574 44)⟩,⟨Z1477,(R Z6821 u104 104),Z1477,Z1477⟩,(R u121 Z2529 121),Z3291⟩,⟨⟨(R u71 Z770 71),Z5690,(R u71 Z770 71),(R u71 Z770 71)⟩,⟨(R Z1630 u16 16),Z6989,(R Z1630 u16 16),(R Z1630 u16 16)⟩,(R u37 (R u21 Z2716 21) 37),Z3632⟩,⟨⟨(R u82 Z1028 82),Z6061,(R u82 Z1028 82),(R u82 Z1028 82)⟩,⟨(R (R (R (R Z2037 u8 8) u36 36) u38 38) u56 56),Z7389,(R (R (R (R Z2037 u8 8) u36 36) u38 38) u56 56),(R (R (R (R Z2037 u8 8) u36 36) u38 38) u56 56)⟩,(R Z2909 u104 104),Z3880⟩⟩,⟨⟨⟨(R Z297 u69 69),Z4958,(R Z297 u69 69),(R Z297 u69 69)⟩,⟨(R (R Z1328 u10 10) u18 18),(R Z6614 u104 104),(R (R Z1328 u10 10) u18 18),(R (R Z1328 u10 10) u18 18)⟩,⟨Z2378,Z7763,Z2378,Z2378⟩,Z3193⟩,⟨⟨(R Z643 u5 5),(R Z5427 u56 56),(R Z643 u5 5),(R Z643 u5 5)⟩,⟨Z1509,Z6843,Z1509,Z1509⟩,Z2578,Z3341⟩,⟨⟨(R u80 Z819 80),(R (R Z5757 u36 36) u56 56),(R u80 Z819 80),(R u80 Z819 80)⟩,⟨(R u37 (R u1 Z1678 1) 37),Z7022,(R u37 (R u1 Z1678 1) 37),(R u37 (R u1 Z1678 1) 37)⟩,Z2781,Z3696⟩,⟨⟨(R u21 Z1098 21),Z6087,(R u21 Z1098 21),(R u21 Z1098 21)⟩,⟨(R u74 Z2152 74),Z7646,(R u74 Z2152 74),(R u74 Z2152 74)⟩,(R u121 Z2942 121),(R Z4719 u56 56)⟩⟩,⟨⟨⟨(R u80 Z396 80),Z5089,(R u80 Z396 80),(R u80 Z396 80)⟩,⟨(R u91 Z1384 91),Z6674,(R u91 Z1384 91),(R u91 Z1384 91)⟩,⟨Z2415,(R Z7813 u104 104),Z2415,Z2415⟩,Z3210⟩,⟨⟨(R u80 Z700 80),Z5478,(R u80 Z700 80),(R u80 Z700 80)⟩,⟨Z1539,Z6875,Z1539,Z1539⟩,Z2621,Z3456⟩,⟨⟨(R u82 Z914 82),Z5851,(R u82 Z914 82),(R u82 Z914 82)⟩,⟨(R (R u99 (R (R Z1817 u67 67) u97 97) 99) u103 103),Z7333,(R (R u99 (R (R Z1817 u67 67) u97 97) 99) u103 103),(R (R u99 (R (R Z1817 u67 67) u97 97) 99) u103 103)⟩,Z2803,Z3786⟩,⟨⟨(R u82 Z1139 82),Z6286,(R u82 Z1139 82),(R u82 Z1139 82)⟩,⟨(R u44 Z2233 44),Z7679,(R u44 Z2233 44),(R u44 Z2233 44)⟩,(R u121 Z2980 121),(R Z4796 u8 8)⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),(R Z4847 u8 8),(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨(R (R Z1224 u8 8) u56 56),Z6513,(R (R Z1224 u8 8) u56 56),(R (R Z1224 u8 8) u56 56)⟩,⟨(R u101 Z2313 101),Z7719,(R u101 Z2313 101),(R u101 Z2313 101)⟩,(R Z3103 u108 108)⟩,⟨⟨(R u74 (R Z511 u66 66) 74),(R Z5174 u56 56),(R u74 (R Z511 u66 66) 74),(R u74 (R Z511 u66 66) 74)⟩,⟨(R u91 Z1425 91),Z6767,(R u91 Z1425 91),(R u91 Z1425 91)⟩,⟨(R u44 Z2452 44),Z7849,(R u44 Z2452 44),(R u44 Z2452 44)⟩,Z3265⟩,⟨⟨(R u80 (R u71 Z752 71) 80),Z5601,(R u80 (R u71 Z752 71) 80),(R u80 (R u71 Z752 71) 80)⟩,⟨(R u91 Z1584 91),(R Z6974 u104 104),(R u91 Z1584 91),(R u91 Z1584 91)⟩,Z2688,Z3579⟩,⟨⟨Z989,(R Z5998 u104 104),Z989,Z989⟩,⟨(R u101 Z1939 101),Z7361,(R u101 Z1939 101),(R u101 Z1939 101)⟩,(R Z2858 u103 103),Z3839⟩⟩,⟨⟨⟨(R (R Z189 u66 66) u67 67),(R Z4887 u8 8),(R (R Z189 u66 66) u67 67),(R (R Z189 u66 66) u67 67)⟩,⟨Z1249,Z6558,Z1249,Z1249⟩,⟨(R Z2354 u38 38),(R Z7745 u104 104),(R Z2354 u38 38),(R Z2354 u38 38)⟩,Z3160⟩,⟨⟨(R u80 Z596 80),(R Z5323 u56 56),(R u80 Z596 80),(R u80 Z596 80)⟩,⟨Z1496,Z6827,Z1496,Z1496⟩,Z2547,Z3303⟩,⟨⟨(R u80 Z807 80),(R Z5704 u56 56),(R u80 Z807 80),(R u80 Z807 80)⟩,⟨(R u80 Z1642 80),Z6995,(R u80 Z1642 80),(R u80 Z1642 80)⟩,(R u101 Z2734 101),Z3639⟩,⟨⟨Z1032,(R Z6070 u104 104),Z1032,Z1032⟩,⟨(R u121 Z2093 121),Z7394,(R u121 Z2093 121),(R u121 Z2093 121)⟩,(R u57 Z2925 57),Z3891⟩⟩,⟨⟨⟨(R (R u71 (R (R Z348 u67 67) u69 69) 71) u103 103),(R (R Z5017 u36 36) u56 56),(R (R u71 (R (R Z348 u67 67) u69 69) 71) u103 103),(R (R u71 (R (R Z348 u67 67) u69 69) 71) u103 103)⟩,⟨(R u82 (R u74 Z1347 74) 82),(R Z6619 u104 104),(R u82 (R u74 Z1347 74) 82),(R u82 (R u74 Z1347 74) 82)⟩,⟨Z2382,Z7767,Z2382,Z2382⟩,Z3198⟩,⟨⟨(R Z666 u69 69),Z5441,(R Z666 u69 69),(R Z666 u69 69)⟩,⟨Z1513,(R Z6857 u104 104),Z1513,Z1513⟩,(R u82 Z2582 82),Z3372⟩,⟨⟨(R u80 Z824 80),(R (R Z5783 u36 36) u56 56),(R u80 Z824 80),(R u80 Z824 80)⟩,⟨(R (R Z1735 u36 36) u38 38),Z7026,(R (R Z1735 u36 36) u38 38),(R (R Z1735 u36 36) u38 38)⟩,Z2791,Z3742⟩,⟨⟨(R u21 Z1105 21),Z6092,(R u21 Z1105 21),(R u21 Z1105 21)⟩,⟨(R u74 Z2163 74),Z7651,(R u74 Z2163 74),(R u74 Z2163 74)⟩,(R u57 Z2947 57),(R Z4753 u8 8)⟩⟩,⟨⟨⟨(R u74 (R u65 Z437 65) 74),(R Z5098 u56 56),(R u74 (R u65 Z437 65) 74),(R u74 (R u65 Z437 65) 74)⟩,⟨(R u91 Z1389 91),Z6682,(R u91 Z1389 91),(R u91 Z1389 91)⟩,⟨Z2427,(R Z7817 u104 104),Z2427,Z2427⟩,Z3221⟩,⟨⟨(R u74 Z704 74),Z5492,(R u74 Z704 74),(R u74 Z704 74)⟩,⟨Z1544,Z6880,Z1544,Z1544⟩,(R u99 Z2630 99),Z3521⟩,⟨⟨(R u82 Z922 82),(R Z5858 u56 56),(R u82 Z922 82),(R u82 Z922 82)⟩,⟨Z1860,Z7340,Z1860,Z1860⟩,(R Z2827 u56 56),Z3799⟩,⟨⟨(R u21 Z1149 21),(R Z6462 u104 104),(R u21 Z1149 21),(R u21 Z1149 21)⟩,⟨(R u44 Z2242 44),Z7684,(R u44 Z2242 44),(R u44 Z2242 44)⟩,(R u57 (R u27 Z3012 27) 57),(R Z4801 u8 8)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),(R (R Z4855 u8 8) u56 56),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1230,Z6524,Z1230,Z1230⟩,⟨(R u101 Z2322 101),Z7723,(R u101 Z2322 101),(R u101 Z2322 101)⟩,(R u57 Z3118 57)⟩,⟨⟨(R u27 Z522 27),(R Z5183 u56 56),(R u27 Z522 27),(R u27 Z522 27)⟩,⟨(R u91 Z1430 91),Z6773,(R u91 Z1430 91),(R u91 Z1430 91)⟩,(R u80 Z2477 80),Z3271⟩,⟨⟨(R u80 Z757 80),(R Z5634 u56 56),(R u80 Z757 80),(R u80 Z757 80)⟩,⟨(R u91 Z1592 91),Z6979,(R u91 Z1592 91),(R u91 Z1592 91)⟩,Z2693,Z3596⟩,⟨⟨(R u82 Z1016 82),Z6010,(R u82 Z1016 82),(R u82 Z1016 82)⟩,⟨(R u37 Z1960 37),(R Z7374 u104 104),(R u37 Z1960 37),(R u37 Z1960 37)⟩,Z2890,Z3861⟩⟩,⟨⟨⟨Z264,(R (R Z4898 u8 8) u56 56),Z264,Z264⟩,⟨Z1253,Z6566,Z1253,Z1253⟩,⟨Z2362,Z7755,Z2362,Z2362⟩,Z3173⟩,⟨⟨(R u80 Z608 80),(R Z5375 u36 36),(R u80 Z608 80),(R u80 Z608 80)⟩,⟨Z1501,Z6833,Z1501,Z1501⟩,(R Z2563 u18 18),Z3313⟩,⟨⟨(R u80 Z811 80),(R Z5734 u56 56),(R u80 Z811 80),(R u80 Z811 80)⟩,⟨Z1647,Z6999,Z1647,Z1647⟩,Z2753,Z3665⟩,⟨⟨(R u21 Z1051 21),Z6078,(R u21 Z1051 21),(R u21 Z1051 21)⟩,⟨(R u121 Z2106 121),Z7633,(R u121 Z2106 121),(R u121 Z2106 121)⟩,(R u121 Z2932 121),Z4171⟩⟩,⟨⟨⟨(R u71 Z380 71),Z5029,(R u71 Z380 71),(R u71 Z380 71)⟩,⟨(R u27 Z1363 27),(R Z6626 u104 104),(R u27 Z1363 27),(R u27 Z1363 27)⟩,⟨Z2398,(R Z7805 u104 104),Z2398,Z2398⟩,Z3202⟩,⟨⟨Z679,Z5457,Z679,Z679⟩,⟨Z1517,(R Z6861 u104 104),Z1517,Z1517⟩,(R u82 Z2586 82),Z3378⟩,⟨⟨(R u80 Z829 80),Z5799,(R u80 Z829 80),(R u80 Z829 80)⟩,⟨(R (R Z1760 u66 66) u97 97),Z7030,(R (R Z1760 u66 66) u97 97),(R (R Z1760 u66 66) u97 97)⟩,Z2795,Z3750⟩,⟨⟨Z1115,(R Z6261 u104 104),Z1115,Z1115⟩,⟨(R u99 Z2211 99),(R Z7664 u104 104),(R u99 Z2211 99),(R u99 Z2211 99)⟩,(R u57 Z2954 57),(R (R Z4764 u8 8) u56 56)⟩⟩,⟨⟨⟨(R u74 Z489 74),Z5116,(R u74 Z489 74),(R u74 Z489 74)⟩,⟨(R u27 Z1395 27),Z6706,(R u27 Z1395 27),(R u27 Z1395 27)⟩,⟨(R Z2433 u103 103),Z7836,(R Z2433 u103 103),(R Z2433 u103 103)⟩,Z3240⟩,⟨⟨(R u80 (R u74 Z709 74) 80),(R Z5505 u56 56),(R u80 (R u74 Z709 74) 80),(R u80 (R u74 Z709 74) 80)⟩,⟨Z1550,Z6920,Z1550,Z1550⟩,Z2647,Z3545⟩,⟨⟨(R u82 (R Z932 u66 66) 82),(R Z5870 u56 56),(R u82 (R Z932 u66 66) 82),(R u82 (R Z932 u66 66) 82)⟩,⟨(R u37 Z1880 37),(R Z7345 u104 104),(R u37 Z1880 37),(R u37 Z1880 37)⟩,(R Z2831 u56 56),Z3814⟩,⟨⟨Z1181,Z6474,Z1181,Z1181⟩,⟨Z2276,Z7691,Z2276,Z2276⟩,(R u121 (R u91 Z3040 91) 121),(R (R Z4809 u8 8) u56 56)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R Z4831 u8 8),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u71 Z1194 71),Z6490,(R u71 Z1194 71),(R u71 Z1194 71)⟩,⟨(R u37 Z2290 37),(R Z7706 u104 104),(R u37 Z2290 37),(R u37 Z2290 37)⟩,Z3089⟩,⟨⟨(R u74 Z498 74),Z5131,(R u74 Z498 74),(R u74 Z498 74)⟩,⟨(R u27 Z1401 27),(R Z6723 u104 104),(R u27 Z1401 27),(R u27 Z1401 27)⟩,⟨Z2438,Z7841,Z2438,Z2438⟩,Z3257⟩,⟨⟨(R u74 Z714 74),(R Z5538 u56 56),(R u74 Z714 74),(R u74 Z714 74)⟩,⟨(R u27 Z1559 27),Z6927,(R u27 Z1559 27),(R u27 Z1559 27)⟩,(R (R Z2672 u36 36) u56 56),Z3563⟩,⟨⟨(R u27 Z945 27),Z5956,(R u27 Z945 27),(R u27 Z945 27)⟩,⟨(R u101 Z1891 101),Z7351,(R u101 Z1891 101),(R u101 Z1891 101)⟩,Z2841,Z3822⟩⟩,⟨⟨⟨(R Z162 u8 8),(R (R (R Z4864 u8 8) u36 36) u56 56),(R Z162 u8 8),(R Z162 u8 8)⟩,⟨Z1237,(R Z6538 u104 104),Z1237,Z1237⟩,⟨Z2339,Z7729,Z2339,Z2339⟩,(R u121 Z3142 121)⟩,⟨⟨(R u91 Z557 91),Z5191,(R u91 Z557 91),(R u91 Z557 91)⟩,⟨(R u21 Z1467 21),Z6778,(R u21 Z1467 21),(R u21 Z1467 21)⟩,(R u121 Z2516 121),Z3283⟩,⟨⟨(R u71 Z764 71),Z5661,(R u71 Z764 71),(R u71 Z764 71)⟩,⟨Z1621,Z6986,Z1621,Z1621⟩,(R u37 (R u21 Z2710 21) 37),Z3618⟩,⟨⟨Z1025,Z6024,Z1025,Z1025⟩,⟨(R (R (R (R Z2034 u8 8) u36 36) u38 38) u56 56),Z7385,(R (R (R (R Z2034 u8 8) u36 36) u38 38) u56 56),(R (R (R (R Z2034 u8 8) u36 36) u38 38) u56 56)⟩,Z2903,Z3874⟩⟩,⟨⟨⟨(R (R Z294 u66 66) u69 69),(R Z4903 u8 8),(R (R Z294 u66 66) u69 69),(R (R Z294 u66 66) u69 69)⟩,⟨(R u121 (R u91 Z1293 91) 121),(R Z6608 u104 104),(R u121 (R u91 Z1293 91) 121),(R u121 (R u91 Z1293 91) 121)⟩,⟨Z2374,Z7760,Z2374,Z2374⟩,Z3181⟩,⟨⟨(R Z639 u5 5),(R Z5412 u56 56),(R Z639 u5 5),(R Z639 u5 5)⟩,⟨Z1506,Z6838,Z1506,Z1506⟩,Z2573,Z3322⟩,⟨⟨(R u80 Z816 80),(R Z5748 u56 56),(R u80 Z816 80),(R u80 Z816 80)⟩,⟨Z1654,(R Z7013 u104 104),Z1654,Z1654⟩,(R (R Z2777 u38 38) u56 56),Z3690⟩,⟨⟨(R u21 (R Z1067 u5 5) 21),Z6083,(R u21 (R Z1067 u5 5) 21),(R u21 (R Z1067 u5 5) 21)⟩,⟨(R u44 Z2131 44),Z7641,(R u44 Z2131 44),(R u44 Z2131 44)⟩,(R u121 Z2939 121),(R (R Z4575 u36 36) u56 56)⟩⟩,⟨⟨⟨(R u80 (R u71 Z387 71) 80),Z5058,(R u80 (R u71 Z387 71) 80),(R u80 (R u71 Z387 71) 80)⟩,⟨(R u91 Z1381 91),Z6662,(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨Z2407,(R Z7810 u104 104),Z2407,Z2407⟩,Z3207⟩,⟨⟨(R Z695 u16 16),(R (R Z5469 u36 36) u56 56),(R Z695 u16 16),(R Z695 u16 16)⟩,⟨Z1533,Z6872,Z1533,Z1533⟩,(R Z2618 u35 35),Z3447⟩,⟨⟨(R u82 (R u65 Z866 65) 82),(R Z5848 u56 56),(R u82 (R u65 Z866 65) 82),(R u82 (R u65 Z866 65) 82)⟩,⟨(R (R u99 (R Z1812 u97 97) 99) u103 103),Z7035,(R (R u99 (R Z1812 u97 97) 99) u103 103),(R (R u99 (R Z1812 u97 97) 99) u103 103)⟩,Z2800,Z3775⟩,⟨⟨Z1136,Z6272,Z1136,Z1136⟩,⟨(R u44 Z2227 44),Z7676,(R u44 Z2227 44),(R u44 Z2227 44)⟩,(R u121 Z2977 121),(R Z4783 u8 8)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R Z4842 u8 8),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z1203,(R Z6503 u104 104),Z1203,Z1203⟩,⟨(R u101 Z2307 101),(R Z7710 u104 104),(R u101 Z2307 101),(R u101 Z2307 101)⟩,Z3100⟩,⟨⟨(R u74 (R Z507 u66 66) 74),(R Z5144 u56 56),(R u74 (R Z507 u66 66) 74),(R u74 (R Z507 u66 66) 74)⟩,⟨(R u91 Z1422 91),Z6728,(R u91 Z1422 91),(R u91 Z1422 91)⟩,⟨(R u44 Z2446 44),Z7846,(R u44 Z2446 44),(R u44 Z2446 44)⟩,Z3262⟩,⟨⟨Z737,Z5591,Z737,Z737⟩,⟨(R u27 Z1571 27),Z6931,(R u27 Z1571 27),(R u27 Z1571 27)⟩,Z2681,Z3574⟩,⟨⟨(R u91 Z977 91),Z5988,(R u91 Z977 91),(R u91 Z977 91)⟩,⟨(R u101 Z1936 101),Z7357,(R u101 Z1936 101),(R u101 Z1936 101)⟩,(R Z2853 u103 103),Z3830⟩⟩,⟨⟨⟨(R (R Z167 u8 8) u36 36),(R Z4882 u8 8),(R (R Z167 u8 8) u36 36),(R (R Z167 u8 8) u36 36)⟩,⟨Z1244,Z6550,Z1244,Z1244⟩,⟨(R Z2350 u38 38),(R Z7742 u104 104),(R Z2350 u38 38),(R Z2350 u38 38)⟩,(R u121 Z3150 121)⟩,⟨⟨(R u44 Z585 44),(R Z5294 u56 56),(R u44 Z585 44),(R u44 Z585 44)⟩,⟨Z1483,Z6823,Z1483,Z1483⟩,(R Z2537 u97 97),Z3292⟩,⟨⟨(R u80 Z804 80),Z5691,(R u80 Z804 80),(R u80 Z804 80)⟩,⟨(R Z1632 u16 16),Z6990,(R Z1632 u16 16),(R Z1632 u16 16)⟩,(R u37 (R u21 Z2720 21) 37),Z3633⟩,⟨⟨(R u82 Z1029 82),Z6062,(R u82 Z1029 82),(R u82 Z1029 82)⟩,⟨Z2064,Z7390,Z2064,Z2064⟩,(R Z2910 u104 104),Z3881⟩⟩,⟨⟨⟨(R (R Z298 u66 66) u69 69),Z4959,(R (R Z298 u66 66) u69 69),(R (R Z298 u66 66) u69 69)⟩,⟨(R Z1330 u10 10),(R Z6616 u104 104),(R Z1330 u10 10),(R Z1330 u10 10)⟩,⟨Z2379,Z7764,Z2379,Z2379⟩,Z3195⟩,⟨⟨(R Z644 u5 5),Z5431,(R Z644 u5 5),(R Z644 u5 5)⟩,⟨Z1510,Z6845,Z1510,Z1510⟩,Z2579,Z3352⟩,⟨⟨(R u80 Z820 80),(R (R Z5770 u36 36) u56 56),(R u80 Z820 80),(R u80 Z820 80)⟩,⟨Z1712,Z7023,Z1712,Z1712⟩,Z2784,Z3706⟩,⟨⟨(R u21 Z1099 21),Z6089,(R u21 Z1099 21),(R u21 Z1099 21)⟩,⟨Z2160,Z7647,Z2160,Z2160⟩,(R u121 Z2943 121),(R (R Z4741 u8 8) u36 36)⟩⟩,⟨⟨⟨Z406,Z5090,Z406,Z406⟩,⟨(R u91 Z1385 91),Z6676,(R u91 Z1385 91),(R u91 Z1385 91)⟩,⟨Z2420,(R Z7814 u104 104),Z2420,Z2420⟩,Z3211⟩,⟨⟨(R u80 Z701 80),Z5485,(R u80 Z701 80),(R u80 Z701 80)⟩,⟨Z1541,Z6876,Z1541,Z1541⟩,(R u99 Z2623 99),Z3465⟩,⟨⟨(R u82 Z916 82),Z5852,(R u82 Z916 82),(R u82 Z916 82)⟩,⟨(R u99 Z1847 99),(R Z7335 u104 104),(R u99 Z1847 99),(R u99 Z1847 99)⟩,Z2804,Z3787⟩,⟨⟨(R u82 Z1140 82),Z6288,(R u82 Z1140 82),(R u82 Z1140 82)⟩,⟨(R u44 Z2235 44),Z7680,(R u44 Z2235 44),(R u44 Z2235 44)⟩,(R u121 Z2982 121),(R Z4797 u8 8)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R Z4848 u8 8),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R (R Z1225 u8 8) u56 56),Z6514,(R (R Z1225 u8 8) u56 56),(R (R Z1225 u8 8) u56 56)⟩,⟨(R u101 Z2316 101),Z7720,(R u101 Z2316 101),(R u101 Z2316 101)⟩,(R u57 Z3106 57)⟩,⟨⟨Z512,Z5175,Z512,Z512⟩,⟨(R u91 Z1427 91),Z6768,(R u91 Z1427 91),(R u91 Z1427 91)⟩,⟨Z2464,Z7852,Z2464,Z2464⟩,Z3267⟩,⟨⟨(R u80 Z753 80),(R Z5604 u56 56),(R u80 Z753 80),(R u80 Z753 80)⟩,⟨(R u91 Z1586 91),Z6976,(R u91 Z1586 91),(R u91 Z1586 91)⟩,Z2690,Z3589⟩,⟨⟨Z995,(R Z6000 u104 104),Z995,Z995⟩,⟨(R u101 Z1940 101),(R Z7371 u104 104),(R u101 Z1940 101),(R u101 Z1940 101)⟩,Z2886,Z3841⟩⟩,⟨⟨⟨(R (R Z190 u66 66) u67 67),(R Z4888 u8 8),(R (R Z190 u66 66) u67 67),(R (R Z190 u66 66) u67 67)⟩,⟨Z1250,Z6560,Z1250,Z1250⟩,⟨Z2356,(R Z7746 u104 104),Z2356,Z2356⟩,Z3166⟩,⟨⟨(R u80 (R u74 Z602 74) 80),Z5333,(R u80 (R u74 Z602 74) 80),(R u80 (R u74 Z602 74) 80)⟩,⟨(R Z1498 u85 85),Z6828,(R Z1498 u85 85),(R Z1498 u85 85)⟩,Z2552,Z3308⟩,⟨⟨(R u80 Z808 80),(R Z5710 u36 36),(R u80 Z808 80),(R u80 Z808 80)⟩,⟨Z1643,Z6996,Z1643,Z1643⟩,(R u101 Z2738 101),Z3641⟩,⟨⟨Z1033,(R Z6071 u104 104),Z1033,Z1033⟩,⟨(R u121 Z2096 121),Z7395,(R u121 Z2096 121),(R u121 Z2096 121)⟩,(R u57 Z2929 57),(R Z3991 u8 8)⟩⟩,⟨⟨⟨(R (R u71 (R (R Z349 u67 67) u69 69) 71) u103 103),Z5021,(R (R u71 (R (R Z349 u67 67) u69 69) 71) u103 103),(R (R u71 (R (R Z349 u67 67) u69 69) 71) u103 103)⟩,⟨(R u82 (R u74 Z1350 74) 82),(R Z6620 u104 104),(R u82 (R u74 Z1350 74) 82),(R u82 (R u74 Z1350 74) 82)⟩,⟨Z2388,Z7768,Z2388,Z2388⟩,Z3199⟩,⟨⟨(R Z668 u69 69),Z5443,(R Z668 u69 69),(R Z668 u69 69)⟩,⟨Z1514,(R Z6858 u104 104),Z1514,Z1514⟩,(R u82 Z2583 82),Z3373⟩,⟨⟨(R u80 Z825 80),(R (R Z5785 u36 36) u56 56),(R u80 Z825 80),(R u80 Z825 80)⟩,⟨Z1749,Z7027,Z1749,Z1749⟩,Z2792,Z3743⟩,⟨⟨Z1109,Z6094,Z1109,Z1109⟩,⟨(R Z2164 u108 108),(R Z7661 u104 104),(R Z2164 u108 108),(R Z2164 u108 108)⟩,(R u57 Z2948 57),(R Z4754 u8 8)⟩⟩,⟨⟨⟨(R u74 (R u65 Z441 65) 74),Z5099,(R u74 (R u65 Z441 65) 74),(R u74 (R u65 Z441 65) 74)⟩,⟨(R u91 Z1390 91),Z6693,(R u91 Z1390 91),(R u91 Z1390 91)⟩,⟨(R Z2429 u103 103),Z7833,(R Z2429 u103 103),(R Z2429 u103 103)⟩,Z3233⟩,⟨⟨Z705,(R Z5499 u56 56),Z705,Z705⟩,⟨Z1547,Z6881,Z1547,Z1547⟩,(R u99 Z2632 99),Z3522⟩,⟨⟨(R u82 Z924 82),(R Z5863 u56 56),(R u82 Z924 82),(R u82 Z924 82)⟩,⟨(R (R Z1870 u104 104) u108 108),Z7341,(R (R Z1870 u104 104) u108 108),(R (R Z1870 u104 104) u108 108)⟩,(R Z2828 u56 56),Z3810⟩,⟨⟨(R u21 Z1150 21),(R Z6464 u104 104),(R u21 Z1150 21),(R u21 Z1150 21)⟩,⟨(R u44 (R Z2244 u36 36) 44),Z7685,(R u44 (R Z2244 u36 36) 44),(R u44 (R Z2244 u36 36) 44)⟩,(R u57 (R u27 Z3014 27) 57),(R Z4802 u8 8)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z42 1),(R Z4856 u8 8),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1231,Z6526,Z1231,Z1231⟩,⟨Z2325,Z7724,Z2325,Z2325⟩,(R u121 Z3132 121)⟩,⟨⟨(R u91 Z544 91),(R Z5187 u56 56),(R u91 Z544 91),(R u91 Z544 91)⟩,⟨Z1446,Z6774,Z1446,Z1446⟩,(R (R Z2482 u104 104) u108 108),Z3274⟩,⟨⟨(R u80 (R u71 Z758 71) 80),Z5636,(R u80 (R u71 Z758 71) 80),(R u80 (R u71 Z758 71) 80)⟩,⟨(R u91 Z1596 91),Z6980,(R u91 Z1596 91),(R u91 Z1596 91)⟩,Z2695,Z3613⟩,⟨⟨(R u82 Z1018 82),Z6012,(R u82 Z1018 82),(R u82 Z1018 82)⟩,⟨(R u37 Z1961 37),(R Z7375 u104 104),(R u37 Z1961 37),(R u37 Z1961 37)⟩,Z2894,Z3862⟩⟩,⟨⟨⟨(R (R (R Z269 u5 5) u8 8) u38 38),(R (R Z4899 u8 8) u56 56),(R (R (R Z269 u5 5) u8 8) u38 38),(R (R (R Z269 u5 5) u8 8) u38 38)⟩,⟨(R u57 (R u27 Z1258 27) 57),Z6568,(R u57 (R u27 Z1258 27) 57),(R u57 (R u27 Z1258 27) 57)⟩,⟨Z2366,Z7756,Z2366,Z2366⟩,Z3174⟩,⟨⟨Z618,(R (R Z5378 u36 36) u56 56),Z618,Z618⟩,⟨Z1502,Z6834,Z1502,Z1502⟩,(R Z2565 u18 18),Z3314⟩,⟨⟨(R u80 Z812 80),Z5735,(R u80 Z812 80),(R u80 Z812 80)⟩,⟨(R u80 Z1648 80),Z7000,(R u80 Z1648 80),(R u80 Z1648 80)⟩,Z2758,Z3666⟩,⟨⟨(R u21 Z1055 21),Z6079,(R u21 Z1055 21),(R u21 Z1055 21)⟩,⟨(R Z2112 u97 97),(R Z7635 u104 104),(R Z2112 u97 97),(R Z2112 u97 97)⟩,(R u121 Z2933 121),Z4323⟩⟩,⟨⟨⟨(R u80 (R u71 Z381 71) 80),Z5033,(R u80 (R u71 Z381 71) 80),(R u80 (R u71 Z381 71) 80)⟩,⟨(R u27 Z1377 27),Z6653,(R u27 Z1377 27),(R u27 Z1377 27)⟩,⟨Z2401,(R Z7806 u104 104),Z2401,Z2401⟩,Z3203⟩,⟨⟨Z680,(R Z5460 u56 56),Z680,Z680⟩,⟨Z1518,(R Z6862 u104 104),Z1518,Z1518⟩,(R u82 Z2587 82),Z3380⟩,⟨⟨Z830,(R Z5819 u56 56),Z830,Z830⟩,⟨(R (R Z1761 u66 66) u97 97),Z7031,(R (R Z1761 u66 66) u97 97),(R (R Z1761 u66 66) u97 97)⟩,Z2796,Z3752⟩,⟨⟨(R u82 Z1132 82),(R Z6262 u104 104),(R u82 Z1132 82),(R u82 Z1132 82)⟩,⟨(R u99 Z2214 99),(R Z7665 u104 104),(R u99 Z2214 99),(R u99 Z2214 99)⟩,(R u121 Z2973 121),(R Z4765 u8 8)⟩⟩,⟨⟨⟨(R u74 Z491 74),(R Z5123 u56 56),(R u74 Z491 74),(R u74 Z491 74)⟩,⟨(R u27 Z1397 27),Z6715,(R u27 Z1397 27),(R u27 Z1397 27)⟩,⟨(R Z2434 u103 103),Z7837,(R Z2434 u103 103),(R Z2434 u103 103)⟩,Z3245⟩,⟨⟨(R u80 (R u74 Z710 74) 80),Z5506,(R u80 (R u74 Z710 74) 80),(R u80 (R u74 Z710 74) 80)⟩,⟨Z1551,Z6921,Z1551,Z1551⟩,Z2649,Z3546⟩,⟨⟨(R u82 (R Z933 u66 66) 82),(R Z5871 u56 56),(R u82 (R Z933 u66 66) 82),(R u82 (R Z933 u66 66) 82)⟩,⟨(R u37 Z1882 37),Z7347,(R u37 Z1882 37),(R u37 Z1882 37)⟩,Z2834,Z3816⟩,⟨⟨(R u71 Z1182 71),Z6476,(R u71 Z1182 71),(R u71 Z1182 71)⟩,⟨(R u37 Z2278 37),Z7692,(R u37 Z2278 37),(R u37 Z2278 37)⟩,(R u121 (R u91 Z3041 91) 121),(R Z4811 u8 8)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p29796 ok29796)
