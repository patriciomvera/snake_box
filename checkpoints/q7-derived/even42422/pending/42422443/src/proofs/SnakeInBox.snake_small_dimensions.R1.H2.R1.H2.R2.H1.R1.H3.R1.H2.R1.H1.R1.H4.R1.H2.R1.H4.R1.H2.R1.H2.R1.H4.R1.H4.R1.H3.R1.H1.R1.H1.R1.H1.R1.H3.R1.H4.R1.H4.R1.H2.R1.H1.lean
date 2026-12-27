import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H3_R1_H4_R1_H4_R1_H2_R1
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
private def s43652 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3195179) (lf 999920069864292366) (lf 57349)) (node (lf 59927477723173) (lf 1008908580441292858) (lf 59927477723173) (lf 59927477723173)) (node (lf 1843407) (lf 1135002771931398190) (lf 1843407) (lf 1843407)) (node (lf 13429734148749317144620) (lf 1044942877702815812) (lf 13429734148749317144620) (lf 13429734148749317144620))) (node (node (lf 1216014783430647814) (lf 3162467) (lf 891802890870751264) (lf 1216014783430647814)) (node (lf 1368215) (lf 1026943873429831776) (lf 1368215) (lf 1368215)) (node (lf 14832853147) (lf 1035953266137808996) (lf 14832853147) (lf 14832853147)) (node (lf 8389599349) (lf 84664543035400) (lf 8389599349) (lf 8389599349))) (node (node (lf 8043618172539877081226) (lf 963853892469833752) (lf 8560289139485441769508) (lf 8043618172539877081226)) (node (lf 103916399665325) (lf 1026930676404617240) (lf 103916399665325) (lf 103916399665325)) (node (lf 6510338141) (lf 108863664209932) (lf 6510338141) (lf 6510338141)) (node (lf 114852675792889672658419772) (lf 84664140283916) (lf 114852675792889672658419772) (lf 114852675792889672658419772))) (node (node (lf 55528894308389) (lf 963877533915988008) (lf 8781713150650979549278) (lf 55528894308389)) (node (lf 11953940565910645915652) (lf 9150620974244193681436) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 131407277777123) (lf 1044933530176258074) (lf 131407277777123) (lf 131407277777123)) (node (lf 141304359002337) (lf 1044956066809085964) (lf 141304359002337) (lf 141304359002337)))) (node (node (node (lf 1138823) (lf 3506491) (lf 846761396367786010) (lf 1138823)) (node (lf 130854635823270) (lf 1008911878976176192) (lf 130854635823270) (lf 130854635823270)) (node (lf 6241820741) (lf 864793390553235514) (lf 6241820741) (lf 6241820741)) (node (lf 62129856897071) (lf 1062970465587003443) (lf 62129856897071) (lf 62129856897071))) (node (node (lf 12147990681) (lf 3260781) (lf 990899676335603744) (lf 12147990681)) (node (lf 16711622837) (lf 1117018065000661092) (lf 16711622837) (lf 16711622837)) (node (lf 12839492374438441861204) (lf 12012601352) (lf 12839492374438441861204) (lf 12839492374438441861204)) (node (lf 16980549813) (lf 122052099178504) (lf 16980549813) (lf 16980549813))) (node (node (lf 120958896808090) (lf 774704907143184412) (lf 8781541995173441486908) (lf 120958896808090)) (node (lf 9298010295745849426076) (lf 9150611964845915668504) (lf 9298010295745849426076) (lf 9298010295745849426076)) (node (lf 7181492323) (lf 98416625664014) (lf 7181492323) (lf 7181492323)) (node (lf 139104664527037) (lf 891797393312530444) (lf 139104664527037) (lf 139104664527037))) (node (node (lf 8412490009117514285188) (lf 878307491996762156) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 8486430125394151096454) (lf 9150593953745941037086) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 66527500754985) (lf 120958292295712) (lf 66527500754985) (lf 66527500754985)) (node (lf 3252619) (lf 846761396367736846) (lf 3252619) (lf 3252619)))) (node (node (node (lf 4630618117) (lf 3342661) (lf 7231970438291049119770) (lf 4630618117)) (node (lf 417811) (lf 117661167542358) (lf 417811) (lf 417811)) (node (lf 122609976631447) (lf 9298276011418640646208) (lf 122609976631447) (lf 122609976631447)) (node (lf 1144045712428351662) (lf 1071984266676387944) (lf 1144045712428351662) (lf 1144045712428351662))) (node (node (lf 2080563219) (lf 3252619) (lf 1153042459476590624) (lf 2080563219)) (node (lf 855787295844221082) (lf 1135043454868357240) (lf 855787295844221082) (lf 855787295844221082)) (node (lf 9298167940976811344028) (lf 135802974158856) (lf 9298167940976811344028) (lf 9298167940976811344028)) (node (lf 113643749955258445950943288) (lf 999902477677985800) (lf 113643749955258445950943288) (lf 113643749955258445950943288))) (node (node (lf 122608365592731) (lf 1116999920441557020) (lf 8117459212916736180292) (lf 122608365592731)) (node (lf 12819325103) (lf 9150341751067296202780) (lf 12819325103) (lf 12819325103)) (node (lf 64328477483077) (lf 108859637678094) (lf 64328477483077) (lf 64328477483077)) (node (lf 141304358887615) (lf 140746078552076) (lf 141304358887615) (lf 141304358887615))) (node (node (lf 22542605918217) (lf 1135014320024813612) (lf 22542605918217) (lf 22542605918217)) (node (lf 1925325) (lf 1035920280788975656) (lf 1925325) (lf 1925325)) (node (lf 136904835899593) (lf 140746078707744) (lf 136904835899593) (lf 136904835899593)) (node (lf 3293453) (lf 130849265942542) (lf 3293453) (lf 3293453)))) (node (node (node (lf 13356032135) (lf 3227993) (lf 9445624763136495632410) (lf 13356032135)) (node (lf 9002857885867424759972) (lf 1008922877850550356) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 8120967193) (lf 139651399532656) (lf 8120967193) (lf 8120967193)) (node (lf 2023669) (lf 127550328242184) (lf 2023669) (lf 2023669))) (node (node (lf 12349284502) (lf 3441023) (lf 9445579732637779984420) (lf 12349284502)) (node (lf 35738221977645) (lf 9371702677753190219800) (lf 35738221977645) (lf 35738221977645)) (node (lf 140202833862875) (lf 3422666764) (lf 140202833862875) (lf 140202833862875)) (node (lf 16980598971) (lf 1071965570347876360) (lf 16980598971) (lf 16980598971))) (node (node (lf 10625756967207516225564) (lf 86870747643934) (lf 8781713136357328388164) (lf 10625756967207516225564)) (node (lf 17248559293) (lf 900825489059872796) (lf 17248559293) (lf 17248559293)) (node (lf 134705812644037) (lf 130849266098190) (lf 134705812644037) (lf 134705812644037)) (node (lf 70927023808577) (lf 1071960072789655564) (lf 70927023808577) (lf 70927023808577))) (node (node (lf 7181033517) (lf 109963243511860) (lf 7181033517) (lf 7181033517)) (node (lf 15906480325) (lf 1135017068803883052) (lf 15906480325) (lf 15906480325)) (node (lf 876643) (lf 1062939679999754276) (lf 876643) (lf 876643)) (node (lf 3178785) (lf 1062952873400696846) (lf 3178785) (lf 3178785))))) (node (node (node (node (lf 155655) (lf 3326251) (lf 1153042459476590606) (lf 155655)) (node (lf 15906218149) (lf 1035935129162006586) (lf 15906218149) (lf 15906218149)) (node (lf 123159128408264) (lf 900825490670485556) (lf 123159128408264) (lf 123159128408264)) (node (lf 130307900350637) (lf 1071964470836232243) (lf 130307900350637) (lf 130307900350637))) (node (node (lf 1812127763) (lf 3424613) (lf 1062939679260966944) (lf 1812127763)) (node (lf 4362543157) (lf 123158389456992) (lf 4362543157) (lf 4362543157)) (node (lf 14698569883) (lf 1117019159479058534) (lf 14698569883) (lf 14698569883)) (node (lf 8389566565) (lf 891797393312530440) (lf 8389566565) (lf 8389566565))) (node (node (lf 51129505521691) (lf 1026904287253135384) (lf 8781695104366632828964) (lf 51129505521691)) (node (lf 106115557138589) (lf 1144024266716463128) (lf 106115557138589) (lf 106115557138589)) (node (lf 6510338081) (lf 122057803939852) (lf 6510338081) (lf 6510338081)) (node (lf 141304224768221) (lf 107756703039500) (lf 141304224768221) (lf 141304224768221))) (node (node (lf 88255274414894044026257412) (lf 1026927928699289640) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 7822338331541218279556) (lf 8264916051025648255006) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 131407143297191) (lf 98417296834592) (lf 131407143297191) (lf 131407143297191)) (node (lf 141304358772929) (lf 1044957166320730124) (lf 141304358772929) (lf 141304358772929)))) (node (node (node (lf 1204363) (lf 3350935) (lf 999883785980084250) (lf 1204363)) (node (lf 12953444521) (lf 1035935129564659776) (lf 12953444521) (lf 12953444521)) (node (lf 14832804051) (lf 954873085050912832) (lf 14832804051) (lf 14832804051)) (node (lf 69826438291503) (lf 1112519964609069148) (lf 69826438291503) (lf 69826438291503))) (node (node (lf 14295474309) (lf 3285391) (lf 1071964470836232224) (lf 14295474309)) (node (lf 16711622825) (lf 1144039662764933220) (lf 16711622825) (lf 16711622825)) (node (lf 12839492374438441811996) (lf 98416625664008) (lf 12839492374438441811996) (lf 12839492374438441811996)) (node (lf 991351) (lf 140746078552072) (lf 991351) (lf 991351))) (node (node (lf 52229017165851) (lf 878304192388087836) (lf 8707854098070271393852) (lf 52229017165851)) (node (lf 4362592287) (lf 6346391615862070296604) (lf 4362592287) (lf 4362592287)) (node (lf 15772459235) (lf 16576151566) (lf 15772459235) (lf 15772459235)) (node (lf 9445872513900345131196) (lf 1062934181702746124) (lf 9445872513900345131196) (lf 9445872513900345131196))) (node (node (lf 3154452519) (lf 954857688331354156) (lf 3154452519) (lf 3154452519)) (node (lf 15638012103) (lf 8264979106917989695528) (lf 15638012103) (lf 15638012103)) (node (lf 66528037642281) (lf 127550328561696) (lf 66528037642281) (lf 66528037642281)) (node (lf 3547567) (lf 999883785980035086) (lf 3547567) (lf 3547567)))) (node (node (node (lf 13221798021) (lf 3260743) (lf 8707709964190497603610) (lf 13221798021)) (node (lf 1466515) (lf 126457260105830) (lf 1466515) (lf 1466515)) (node (lf 1108003719927611542) (lf 1135023667752697940) (lf 1108003719927611542) (lf 1108003719927611542)) (node (lf 70926084186217) (lf 1153051255569743923) (lf 70926084186217) (lf 70926084186217))) (node (node (lf 10268893319) (lf 3449251) (lf 1062977062656868384) (lf 10268893319)) (node (lf 1126004372998078618) (lf 1144052856904466556) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 1826911) (lf 122057803939848) (lf 1826911) (lf 1826911)) (node (lf 1153058410315284712) (lf 1153024867290284040) (lf 1153058410315284712) (lf 1153058410315284712))) (node (node (lf 122058542669978) (lf 878294296917508126) (lf 9445624786226239815748) (lf 122058542669978)) (node (lf 17114325167) (lf 900814493943431196) (lf 17114325167) (lf 17114325167)) (node (lf 59930162274341) (lf 120954265763854) (lf 59930162274341) (lf 59930162274341)) (node (lf 9445881521099734106334) (lf 990882084149297164) (lf 9445881521099734106334) (lf 9445881521099734106334))) (node (node (lf 57728185999369) (lf 963865987097739310) (lf 57728185999369) (lf 57728185999369)) (node (lf 1925327) (lf 6862999537914772619308) (lf 1925327) (lf 1925327)) (node (lf 1117020816129425608) (lf 846766893926080548) (lf 1117020816129425608) (lf 1117020816129425608)) (node (lf 3244303) (lf 891802890870751246) (lf 3244303) (lf 3244303)))) (node (node (node (lf 1188972292462395396) (lf 3195229) (lf 8781641055673546145818) (lf 1188972292462395396)) (node (lf 93696104730989123072213014) (lf 1117009268907638868) (lf 93696104730989123072213014) (lf 93696104730989123072213014)) (node (lf 1549304248956272664) (lf 9150548947436481200212) (lf 1549304248956272664) (lf 1549304248956272664)) (node (lf 2007219) (lf 84664140283912) (lf 2007219) (lf 2007219))) (node (node (lf 32437673615379) (lf 13422911555) (lf 8560172045895129923620) (lf 32437673615379)) (node (lf 68723839311917) (lf 9297933715856727310360) (lf 68723839311917) (lf 68723839311917)) (node (lf 140202833862863) (lf 98416625664012) (lf 140202833862863) (lf 140202833862863)) (node (lf 16846250171) (lf 1071977664975962120) (lf 16846250171) (lf 16846250171))) (node (node (lf 2617548835) (lf 1135014319085289502) (lf 8707854103567829532742) (lf 2617548835)) (node (lf 581699) (lf 9298023790048298139676) (lf 581699) (lf 581699)) (node (lf 134706081079461) (lf 140749501890574) (lf 134706081079461) (lf 134706081079461)) (node (lf 70926889590897) (lf 999906875724562444) (lf 70926889590897) (lf 70926889590897))) (node (node (lf 1342130966160048162) (lf 1026919680415924276) (lf 1342130966160048162) (lf 1342130966160048162)) (node (lf 7449731143) (lf 9371909854331165917228) (lf 7449731143) (lf 7449731143)) (node (lf 16846266603) (lf 891816085010481203) (lf 16846266603) (lf 16846266603)) (node (lf 3326241) (lf 990899676335603726) (lf 3326241) (lf 3326241))))) (node (node (node (node (lf 548883) (lf 3424565) (lf 1153043558988234766) (lf 548883)) (node (lf 1433647) (lf 1116999922454822970) (lf 1433647) (lf 1433647)) (node (lf 14430150867) (lf 109963243290676) (lf 14430150867) (lf 14430150867)) (node (lf 1135037413930598604) (lf 1153057307447263300) (lf 1135037413930598604) (lf 1135037413930598604))) (node (node (lf 1728659) (lf 3424615) (lf 891816085010481184) (lf 1728659)) (node (lf 4362543129) (lf 1135030264486920288) (lf 4362543129) (lf 4362543129)) (node (lf 68725987057755) (lf 9372081032898448162936) (lf 68725987057755) (lf 68725987057755)) (node (lf 7852564533) (lf 1062934181702746120) (lf 7852564533) (lf 7852564533))) (node (node (lf 33537319477261) (lf 83572212760600) (lf 8117450201319434911804) (lf 33537319477261)) (node (lf 139101174472861) (lf 9150539907251877609496) (lf 139101174472861) (lf 139101174472861)) (node (lf 70925010313249) (lf 129754385448972) (lf 70925010313249) (lf 70925010313249)) (node (lf 139105067049149) (lf 127550328258572) (lf 139105067049149) (lf 139105067049149))) (node (node (lf 99517413531813) (lf 1116999921246863400) (lf 99517413531813) (lf 99517413531813)) (node (lf 12027736550504854511682) (lf 8264979101420431556638) (lf 12027736550504854511682) (lf 12027736550504854511682)) (node (lf 9076870068535266164902) (lf 103362079457312) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 141303956119745) (lf 1062977062656868364) (lf 141303956119745) (lf 141303956119745)))) (node (node (node (lf 1597587) (lf 3473729) (lf 1153006175592382490) (lf 1597587)) (node (lf 1417385) (lf 1116999922857476160) (lf 1417385) (lf 1417385)) (node (lf 16443482325) (lf 8265096213702441074752) (lf 16443482325) (lf 16443482325)) (node (lf 140203773485287) (lf 1062971569863491678) (lf 140203773485287) (lf 140203773485287))) (node (node (lf 954862087519273106) (lf 3457393) (lf 1044943972181000224) (lf 954862087519273106)) (node (lf 4094124059) (lf 1135033563021803622) (lf 4094124059) (lf 4094124059)) (node (lf 139103053766813) (lf 7986216968) (lf 139103053766813) (lf 139103053766813)) (node (lf 2040055) (lf 990882084149297160) (lf 2040055) (lf 2040055))) (node (node (lf 52231030448159) (lf 954870333855924252) (lf 8707863105269526151228) (lf 52231030448159)) (node (lf 8523341883) (lf 7895918118056491204636) (lf 8523341883) (lf 8523341883)) (node (lf 15772442787) (lf 103358119960590) (lf 15772442787) (lf 15772442787)) (node (lf 9445872510601273245884) (lf 103358119804940) (lf 9445872510601273245884) (lf 9445872510601273245884))) (node (node (lf 15503532199) (lf 1026915282369413164) (lf 15503532199) (lf 15503532199)) (node (lf 876623) (lf 1035937876733116456) (lf 876623) (lf 876623)) (node (lf 13282196226605860044840) (lf 129749620252704) (lf 13282196226605860044840) (lf 13282196226605860044840)) (node (lf 3227913) (lf 90162369658894) (lf 3227913) (lf 3227913)))) (node (node (node (lf 2617319431) (lf 3195211) (lf 8191237158922709663770) (lf 2617319431)) (node (lf 11363716799950966136882) (lf 13423370352) (lf 11363716799950966136882) (lf 11363716799950966136882)) (node (lf 8120885333) (lf 1117015866312949856) (lf 8120885333) (lf 8120885333)) (node (lf 1657395039200723048) (lf 84664140267528) (lf 1657395039200723048) (lf 1657395039200723048))) (node (node (lf 10671546503) (lf 3219847) (lf 1153051255569743904) (lf 10671546503)) (node (lf 35738222026781) (lf 7822131139562495524888) (lf 35738222026781) (lf 35738222026781)) (node (lf 69825498701855) (lf 135805524606984) (lf 69825498701855) (lf 69825498701855)) (node (lf 1153058410315186360) (lf 1044942872669356040) (lf 1153058410315186360) (lf 1153058410315186360))) (node (node (lf 53328528793629) (lf 864777999202385950) (lf 8781641078763290329156) (lf 53328528793629)) (node (lf 35738356260897) (lf 900815593455075356) (lf 35738356260897) (lf 35738356260897)) (node (lf 128108474425541) (lf 135804584968206) (lf 128108474425541) (lf 128108474425541)) (node (lf 9408965512754617893054) (lf 1071946878649925644) (lf 9408965512754617893054) (lf 9408965512754617893054))) (node (node (lf 11342766245) (lf 1035935128356700206) (lf 11342766245) (lf 11342766245)) (node (lf 1925339) (lf 7084387488397454164012) (lf 1925339) (lf 1925339)) (node (lf 1117020815994978472) (lf 990890335318802468) (lf 1117020815994978472) (lf 1117020815994978472)) (node (lf 3391763) (lf 1062939679260966926) (lf 3391763) (lf 3391763)))) (node (node (node (lf 1269899) (lf 3342685) (lf 9445732849527552720922) (lf 1269899)) (node (lf 1515671) (lf 1026938372113596502) (lf 1515671) (lf 1515671)) (node (lf 6241869907) (lf 9150593984532266614870) (lf 6241869907) (lf 6241869907)) (node (lf 2056419) (lf 107756703039496) (lf 2056419) (lf 2056419))) (node (node (lf 10404369013426501156891) (lf 878296495538143256) (lf 8117459195324550135844) (lf 10404369013426501156891)) (node (lf 68723570745373) (lf 8264952076524132401176) (lf 68723570745373) (lf 68723570745373)) (node (lf 140202699579551) (lf 7986216972) (lf 140202699579551) (lf 140202699579551)) (node (lf 68727732019293) (lf 1071978764487606280) (lf 68727732019293) (lf 68727732019293))) (node (node (lf 811043) (lf 878296496611885096) (lf 8781713137456840015942) (lf 811043)) (node (lf 1630403) (lf 8265105201110486532124) (lf 1630403) (lf 1630403)) (node (lf 9003074085041039229092) (lf 98416625713178) (lf 9003074085041039229092) (lf 9003074085041039229092)) (node (lf 70926889525313) (lf 1153029265336860684) (lf 70926889525313) (lf 70926889525313))) (node (node (lf 1417261) (lf 1116999922052169780) (lf 1417261) (lf 1417261)) (node (lf 7449731087) (lf 9371954890327439704108) (lf 7449731087) (lf 7449731087)) (node (lf 1941613) (lf 1071960072789655603) (lf 1941613) (lf 1941613)) (node (lf 3309861) (lf 1071964470836232206) (lf 3309861) (lf 3309861))))) (node (node (node (node (lf 1138821) (lf 3424567) (lf 1071986461069115406) (lf 1138821)) (node (lf 61026049777679) (lf 109964048818240) (lf 61026049777679) (lf 61026049777679)) (node (lf 8043744303020015894674) (lf 9298167918430513791028) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 9298226494919463764140) (lf 1153030368271532102) (lf 9298226494919463764140) (lf 9298226494919463764140))) (node (node (lf 10537345171) (lf 3309929) (lf 1062952873400696864) (lf 10537345171)) (node (lf 8120639513) (lf 1035953271707844708) (lf 8120639513) (lf 8120639513)) (node (lf 68725987057749) (lf 12012584968) (lf 68725987057749) (lf 68725987057749)) (node (lf 16712114389) (lf 103358119804936) (lf 16712114389) (lf 16712114389))) (node (node (lf 12684861595) (lf 1135014318682636312) (lf 8781532987974186729532) (lf 12684861595)) (node (lf 139100905906333) (lf 8412724187497681911832) (lf 139100905906333) (lf 139100905906333)) (node (lf 17248821471) (lf 135805658841100) (lf 17248821471) (lf 17248821471)) (node (lf 141304224653533) (lf 84664543035404) (lf 141304224653533) (lf 141304224653533))) (node (node (lf 125906229502117) (lf 810742500255236140) (lf 125906229502117) (lf 125906229502117)) (node (lf 127008023060679) (lf 109961766895646) (lf 127008023060679) (lf 127008023060679)) (node (lf 66527500755045) (lf 107760126033952) (lf 66527500755045) (lf 66527500755045)) (node (lf 1157564758855778496) (lf 1153051255569743884) (lf 1157564758855778496) (lf 1157564758855778496)))) (node (node (node (lf 872488965) (lf 3195205) (lf 8560027925209495666714) (lf 872488965)) (node (lf 1466419) (lf 1144021520621748288) (lf 1466419) (lf 1466419)) (node (lf 5839151175) (lf 9371954901322555981888) (lf 5839151175) (lf 5839151175)) (node (lf 1144045712696983758) (lf 1062977062656868403) (lf 1144045712696983758) (lf 1144045712696983758))) (node (node (lf 1237015) (lf 3391859) (lf 999920069864292384) (lf 1237015)) (node (lf 94905178124558541550665754) (lf 138547794247792) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 139103322218653) (lf 135802302988296) (lf 139103322218653) (lf 139103322218653)) (node (lf 2039929) (lf 1071946878649925640) (lf 2039929) (lf 2039929))) (node (node (lf 52231030431771) (lf 1026927927893983260) (lf 8781695117560772362300) (lf 52231030431771)) (node (lf 12953575611) (lf 9150296715071022415900) (lf 12953575611) (lf 12953575611)) (node (lf 59930162520101) (lf 107764152565774) (lf 59930162520101) (lf 59930162520101)) (node (lf 115457138711704186634616894) (lf 122052099178508) (lf 115457138711704186634616894) (lf 115457138711704186634616894))) (node (node (lf 15503581351) (lf 107213927350316) (lf 15503581351) (lf 15503581351)) (node (lf 1486246157188972610) (lf 9150593959243499175976) (lf 1486246157188972610) (lf 1486246157188972610)) (node (lf 128108608659625) (lf 130849266098208) (lf 128108608659625) (lf 128108608659625)) (node (lf 3178765) (lf 120952453333006) (lf 3178765) (lf 3178765)))) (node (node (node (lf 4764852231) (lf 3342667) (lf 9445615755937240875034) (lf 4764852231)) (node (lf 12685058213) (lf 139651399639166) (lf 12685058213) (lf 12685058213)) (node (lf 8120885273) (lf 126457259884646) (lf 8120885273) (lf 8120885273)) (node (lf 958563) (lf 107756703023112) (lf 958563) (lf 958563))) (node (node (lf 18143619768329) (lf 3441021) (lf 8117414159328276348964) (lf 18143619768329)) (node (lf 68723570860085) (lf 900812294651707416) (lf 68723570860085) (lf 68723570860085)) (node (lf 105784551419033653416149022) (lf 140746078707720) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (node (lf 8523833403) (lf 990900775847247880) (lf 8523833403) (lf 8523833403))) (node (node (lf 35736342732825) (lf 1008893187278503966) (lf 9445732872617296904260) (lf 35736342732825)) (node (lf 11806492703664705568800) (lf 9297969746852769595420) (lf 11806492703664705568800) (lf 11806492703664705568800)) (node (lf 125909316706469) (lf 129749620252686) (lf 125909316706469) (lf 125909316706469)) (node (lf 70927023841377) (lf 990895278289027084) (lf 70927023841377) (lf 70927023841377))) (node (node (lf 128105521160357) (lf 1135014320159031342) (lf 128105521160357) (lf 128105521160357)) (node (lf 1679557) (lf 8265006130714777223212) (lf 1679557) (lf 1679557)) (node (lf 8255283307) (lf 1044933530847346724) (lf 8255283307) (lf 8255283307)) (node (lf 3293467) (lf 891816085010481166) (lf 3293467) (lf 3293467)))) (node (node (node (lf 1206988891270258692) (lf 3277151) (lf 9445795899922336022554) (lf 1206988891270258692)) (node (lf 1466519) (lf 1117010368419266646) (lf 1466519) (lf 1466519)) (node (lf 8255135771) (lf 1135030259722092640) (lf 8255135771) (lf 8255135771)) (node (lf 1859763) (lf 127550328258568) (lf 1859763) (lf 1859763))) (node (node (lf 6862900449933387776138) (lf 878307490654584856) (lf 8191345250811324891172) (lf 6862900449933387776138)) (node (lf 95509714830349899516968988) (lf 7822284261949826400280) (lf 95509714830349899516968988) (lf 95509714830349899516968988)) (node (lf 9371954918371161129118) (lf 103366105989132) (lf 9371954918371161129118) (lf 9371954918371161129118)) (node (lf 68727329366109) (lf 1153049056546455560) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 1351717) (lf 878307491728326696) (lf 9445732885811436437596) (lf 1351717)) (node (lf 55531042021381) (lf 8486529180390187106332) (lf 55531042021381) (lf 55531042021381)) (node (lf 9003074085041038983332) (lf 846775146571595802) (lf 9003074085041038983332) (lf 9003074085041038983332)) (node (lf 70926620958785) (lf 1062958370958917644) (lf 70926620958785) (lf 70926620958785))) (node (node (lf 4094009357) (lf 878307492936286266) (lf 4094009357) (lf 4094009357)) (node (lf 14966972615) (lf 8486367060699206123566) (lf 14966972615) (lf 14966972615)) (node (lf 62129722662957) (lf 1112497972765573188) (lf 62129722662957) (lf 62129722662957)) (node (lf 3424553) (lf 1044943972181000206) (lf 3424553) (lf 3424553)))))) (node (node (node (node (node (lf 155653) (lf 3244331) (lf 1044956066809085966) (lf 155653)) (node (lf 59926403915789) (lf 1008913531397734458) (lf 59926403915789) (lf 59926403915789)) (node (lf 1679561) (lf 7084387492795500675124) (lf 1679561) (lf 1679561)) (node (lf 13429788193594314407980) (lf 1112516664463523908) (lf 13429788193594314407980) (lf 13429788193594314407980))) (node (node (lf 1216014783430770703) (lf 3309923) (lf 990882084149297184) (lf 1216014783430770703)) (node (lf 2023591) (lf 1035951072684589152) (lf 2023591) (lf 2023591)) (node (lf 14967070931) (lf 9150621013826612281444) (lf 14967070931) (lf 14967070931)) (node (lf 8121131109) (lf 738675003700232200) (lf 8121131109) (lf 8121131109))) (node (node (lf 1286173) (lf 963877532842246168) (lf 8707863092075386617892) (lf 1286173)) (node (lf 139100906021045) (lf 109961364242456) (lf 139100906021045) (lf 139100906021045)) (node (lf 70925010329693) (lf 135802974158860) (lf 70925010329693) (lf 70925010329693)) (node (lf 114852675792889672658288700) (lf 2147598348) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 55528894341157) (lf 1008898684836642856) (lf 9445804944504986124382) (lf 55528894341157)) (node (lf 125908377215173) (lf 1116978477548830748) (lf 125908377215173) (lf 125908377215173)) (node (lf 128108608643271) (lf 1062947928685772826) (lf 128108608643271) (lf 128108608643271)) (node (lf 141304359002305) (lf 1062970465587003404) (lf 141304359002305) (lf 141304359002305)))) (node (node (node (lf 1204359) (lf 3195197) (lf 882790193923620890) (lf 1204359)) (node (lf 11745468585) (lf 1008913531800387648) (lf 11745468585) (lf 11745468585)) (node (lf 7852499029) (lf 9150449853951027707962) (lf 7852499029) (lf 7852499029)) (node (lf 69826572574767) (lf 1062970470351863900) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 14295474329) (lf 3309933) (lf 999906875724562464) (lf 14295474329)) (node (lf 12953526425) (lf 1135032459752079460) (lf 12953526425) (lf 12953526425)) (node (lf 12839366271999406669852) (lf 7986069512) (lf 12839366271999406669852) (lf 12839366271999406669852)) (node (lf 16443547861) (lf 127550328406024) (lf 16443547861) (lf 16443547861))) (node (node (lf 1302559) (lf 878296495806578716) (lf 9445624781828193304636) (lf 1302559)) (node (lf 9298023808193998979228) (lf 1116976278525575192) (lf 9298023808193998979228) (lf 9298023808193998979228)) (node (lf 6913024035) (lf 3422814222) (lf 6913024035) (lf 6913024035)) (node (lf 139104664395965) (lf 990876586591076364) (lf 139104664395965) (lf 139104664395965))) (node (node (lf 8412526037914533249156) (lf 109962706640940) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 8486466157489704943750) (lf 1026907583976079390) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 66528037642341) (lf 135804450734112) (lf 66528037642341) (lf 66528037642341)) (node (lf 3293443) (lf 882790193923571726) (lf 3293443) (lf 3293443)))) (node (node (node (lf 4630814725) (lf 3162439) (lf 8117414153830718210074) (lf 4630814725)) (node (lf 1482931) (lf 123158725681248) (lf 1482931) (lf 1482931)) (node (lf 122609976533143) (lf 9372062987713613070400) (lf 122609976533143) (lf 122609976533143)) (node (lf 62129856946281) (lf 1112519965414375528) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 5838725143) (lf 3375481) (lf 1044957166320730144) (lf 5838725143)) (node (lf 1126004373065261234) (lf 1135043458626453624) (lf 1126004373065261234) (lf 1126004373065261234)) (node (lf 9298167940976811278492) (lf 120952453488648) (lf 9298167940976811278492) (lf 9298167940976811278492)) (node (lf 141303956283625) (lf 1044938474622779400) (lf 141303956283625) (lf 141303956283625))) (node (node (lf 104464276209814) (lf 1134992877333479452) (lf 8560181070686570725444) (lf 104464276209814)) (node (lf 12819325087) (lf 6641602571436743295004) (lf 12819325087) (lf 12819325087)) (node (lf 57731139018789) (lf 135802974158862) (lf 57731139018789) (lf 57731139018789)) (node (lf 141304358756543) (lf 846766893925957644) (lf 141304358756543) (lf 141304358756543))) (node (node (lf 57727112241161) (lf 1144021519279570988) (lf 57727112241161) (lf 57727112241161)) (node (lf 1679499) (lf 9150620980841263448104) (lf 1679499) (lf 1679499)) (node (lf 136904835899561) (lf 140749501890592) (lf 136904835899561) (lf 136904835899561)) (node (lf 3326221) (lf 140746078552078) (lf 3326221) (lf 3326221)))) (node (node (node (lf 108862792450183) (lf 3277145) (lf 8191345245313766752282) (lf 108862792450183)) (node (lf 466983) (lf 1026937272601968724) (lf 466983) (lf 466983)) (node (lf 1549304248956272724) (lf 1135043458961997944) (lf 1549304248956272724) (lf 1549304248956272724)) (node (lf 2056437) (lf 129749619933192) (lf 2056437) (lf 2056437))) (node (node (lf 1269787) (lf 3473791) (lf 7305793448880598712356) (lf 1269787)) (node (lf 35738221977629) (lf 6862963498122637312024) (lf 35738221977629) (lf 35738221977629)) (node (lf 123710025195679) (lf 12012601356) (lf 123710025195679) (lf 123710025195679)) (node (lf 17114816747) (lf 999920069864292360) (lf 17114816747) (lf 17114816747))) (node (node (lf 10625756967207516225560) (lf 107212987826206) (lf 9445795923012080205892) (lf 10625756967207516225560)) (node (lf 17248559289) (lf 8265006121918684200988) (lf 17248559289) (lf 17248559289)) (node (lf 134705812644005) (lf 130853897093134) (lf 134705812644005) (lf 134705812644005)) (node (lf 70927023743073) (lf 1153024867290284044) (lf 70927023743073) (lf 70927023743073))) (node (node (lf 7181131821) (lf 109964250480692) (lf 7181131821) (lf 7181131821)) (node (lf 15906611405) (lf 1144024268058640428) (lf 15906611405) (lf 15906611405)) (node (lf 1007723) (lf 1153019921904435236) (lf 1007723) (lf 1007723)) (node (lf 3211553) (lf 1071960072789655566) (lf 3211553) (lf 3211553))))) (node (node (node (node (lf 286727) (lf 3440943) (lf 1044957166320730126) (lf 286727)) (node (lf 15906349229) (lf 102263910432826) (lf 15906349229) (lf 15906349229)) (node (lf 1728595) (lf 8265006135112823734324) (lf 1728595) (lf 1728595)) (node (lf 139104127639725) (lf 1071964475467087940) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 10109185075051814371347) (lf 3457381) (lf 1071946878649925664) (lf 10109185075051814371347)) (node (lf 3825639465) (lf 1117015862219309152) (lf 3825639465) (lf 3825639465)) (node (lf 16846119067) (lf 1135043453861691504) (lf 16846119067) (lf 16846119067)) (node (lf 8389566549) (lf 990876586591076360) (lf 8389566549) (lf 8389566549))) (node (node (lf 33537051025421) (lf 1026927927625547800) (lf 8781713118765142343716) (lf 33537051025421)) (node (lf 139101174472885) (lf 7896161310237346398232) (lf 139101174472885) (lf 139101174472885)) (node (lf 70925010329633) (lf 135804584968204) (lf 70925010329633) (lf 70925010329633)) (node (lf 141304224768189) (lf 108856348885004) (lf 141304224768189) (lf 141304224768189))) (node (node (lf 99517145063587) (lf 1035935127954047016) (lf 99517145063587) (lf 99517145063587)) (node (lf 8412634141899923931268) (lf 9371720695450234617886) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 9076870068535266394310) (lf 90167939727392) (lf 9076870068535266394310) (lf 9076870068535266394310)) (node (lf 141304224751841) (lf 1062971565098647564) (lf 141304224751841) (lf 141304224751841)))) (node (node (node (lf 1335435) (lf 3375425) (lf 1044919782924877850) (lf 1335435)) (node (lf 1433769) (lf 105562445316160) (lf 1433769) (lf 1433769)) (node (lf 14295916741) (lf 963880284305670208) (lf 14295916741) (lf 14295916741)) (node (lf 110621361578709332567834702) (lf 1153042462899437660) (lf 110621361578709332567834702) (lf 110621361578709332567834702))) (node (node (lf 14295670941) (lf 3309935) (lf 1153029265336860704) (lf 14295670941)) (node (lf 16711622809) (lf 126453166243942) (lf 16711622809) (lf 16711622809)) (node (lf 123709890978005) (lf 135800021008392) (lf 123709890978005) (lf 123709890978005)) (node (lf 1040503) (lf 846766893925957640) (lf 1040503) (lf 1040503))) (node (node (lf 18144022421519) (lf 878307490923020316) (lf 8781641074365243818044) (lf 18144022421519)) (node (lf 8523358271) (lf 6862900449926877265948) (lf 8523358271) (lf 8523358271)) (node (lf 15369789603) (lf 90163376324622) (lf 15369789603) (lf 15369789603)) (node (lf 9445872513900345000124) (lf 1071941381091704844) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 6912548903) (lf 954870334929666092) (lf 6912548903) (lf 6912548903)) (node (lf 15638012101) (lf 900825489865179176) (lf 15638012101) (lf 15638012101)) (node (lf 13282196226605860044900) (lf 127555362160672) (lf 13282196226605860044900) (lf 13282196226605860044900)) (node (lf 3383707) (lf 1044919782924828686) (lf 3383707) (lf 3383707)))) (node (node (node (lf 1105927) (lf 3293511) (lf 8781496940485470027802) (lf 1105927)) (node (lf 1482805) (lf 126457260564582) (lf 1482805) (lf 1482805)) (node (lf 1108007568553853078) (lf 1026943873765376096) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 13577380161132323242088) (lf 1153051255569834092) (lf 13577380161132323242088) (lf 13577380161132323242088))) (node (node (lf 14429659287) (lf 3473785) (lf 1071984262045827104) (lf 14429659287)) (node (lf 1548349) (lf 900805697581842456) (lf 1548349) (lf 1548349)) (node (lf 69825498701915) (lf 127555362160648) (lf 69825498701915) (lf 69825498701915)) (node (lf 9445854497302812360888) (lf 891820483057057800) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 122058542669974) (lf 774706006654812190) (lf 8191345268403510935620) (lf 122058542669974)) (node (lf 17114325151) (lf 8264916049926136627228) (lf 17114325151) (lf 17114325151)) (node (lf 107598678076773038304280644) (lf 135804450734094) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (node (lf 9445881521099734106302) (lf 999889283538255884) (lf 9445881521099734106302) (lf 9445881521099734106302))) (node (node (lf 10920724715757726105608) (lf 1008901983371526190) (lf 10920724715757726105608) (lf 10920724715757726105608)) (node (lf 1695883) (lf 7084360466799689891884) (lf 1695883) (lf 1695883)) (node (lf 1117020816129425576) (lf 846775147242684452) (lf 1117020816129425576) (lf 1117020816129425576)) (node (lf 3260687) (lf 990882084149297166) (lf 3260687) (lf 3260687)))) (node (node (node (lf 9740061028098481635332) (lf 3244381) (lf 9445723842328297963546) (lf 9740061028098481635332)) (node (lf 1515699) (lf 1135023667417153620) (lf 1515699) (lf 1515699)) (node (lf 1549304248956256280) (lf 1008922872280514644) (lf 1549304248956256280) (lf 1549304248956256280)) (node (lf 2056439) (lf 2147598344) (lf 2056439) (lf 2056439))) (node (node (lf 50029859659795) (lf 125353654517827) (lf 8707745998485074772004) (lf 50029859659795)) (node (lf 68723839311901) (lf 9371720692151699734552) (lf 68723839311901) (lf 68723839311901)) (node (lf 140202833862815) (lf 135800021008396) (lf 140202833862815) (lf 140202833862815)) (node (lf 16846119099) (lf 1153042459476590600) (lf 16846119099) (lf 16846119099))) (node (node (lf 303139) (lf 1144001176099864606) (lf 8781641079862801956934) (lf 303139)) (node (lf 680003) (lf 9371810766343270563868) (lf 680003) (lf 680003)) (node (lf 130307497435301) (lf 140746079264782) (lf 130307497435301) (lf 130307497435301)) (node (lf 70926889590881) (lf 1044942872669356044) (lf 70926889590881) (lf 70926889590881))) (node (node (lf 1342130966965370924) (lf 1026927929504596020) (lf 1342130966965370924) (lf 1342130966965370924)) (node (lf 5302181903) (lf 1008900882047959084) (lf 5302181903) (lf 5302181903)) (node (lf 16040943843) (lf 990895278289027123) (lf 16040943843) (lf 16040943843)) (node (lf 3178789) (lf 999906875724562446) (lf 3178789) (lf 3178789))))) (node (node (node (node (lf 548899) (lf 3473717) (lf 1062977062656868366) (lf 548899)) (node (lf 3154436111) (lf 1135009370007896122) (lf 3154436111) (lf 3154436111)) (node (lf 14698586323) (lf 1135017069340753972) (lf 14698586323) (lf 14698586323)) (node (lf 1135037413930598572) (lf 1112510067527876678) (lf 1135037413930598572) (lf 1135037413930598572))) (node (node (lf 10403111059) (lf 3457383) (lf 990895278289027104) (lf 10403111059)) (node (lf 8120705081) (lf 1144037459983581280) (lf 8120705081) (lf 8120705081)) (node (lf 68725718605909) (lf 16576307214) (lf 68725718605909) (lf 68725718605909)) (node (lf 7852433461) (lf 1071941381091704840) (lf 7852433461) (lf 7852433461))) (node (node (lf 51129505521677) (lf 107212585173016) (lf 8191237177614407335996) (lf 51129505521677)) (node (lf 103915996946589) (lf 9298113859841822457880) (lf 103915996946589) (lf 103915996946589)) (node (lf 8657838113) (lf 135805524606988) (lf 8657838113) (lf 8657838113)) (node (lf 141304224719085) (lf 129749619949580) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 125905692598437) (lf 1135014319756378152) (lf 125905692598437) (lf 125905692598437)) (node (lf 12027664488512300269574) (lf 8265006123018195828766) (lf 12027664488512300269574) (lf 12027664488512300269574)) (node (lf 9076870067985174806694) (lf 135802302988320) (lf 9076870067985174806694) (lf 9076870067985174806694)) (node (lf 1157564759124410592) (lf 1071984262045827084) (lf 1157564759124410592) (lf 1157564759124410592)))) (node (node (node (lf 1597603) (lf 3522881) (lf 7231862351899992031258) (lf 1597603)) (node (lf 1581229) (lf 1135012668542779456) (lf 1581229) (lf 1581229)) (node (lf 16443416773) (lf 1008911877164236864) (lf 16443416773) (lf 16443416773)) (node (lf 140203773485231) (lf 1071978764487606323) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 954862087250788484) (lf 3482023) (lf 1062958370958917664) (lf 954862087250788484)) (node (lf 8254890043) (lf 1144040762276560998) (lf 8254890043) (lf 8254890043)) (node (lf 139103322218709) (lf 16576151560) (lf 139103322218709) (lf 139103322218709)) (node (lf 2089207) (lf 999889283538255880) (lf 2089207) (lf 2089207))) (node (node (lf 52228882915351) (lf 963877533110681628) (lf 8781650081564498575420) (lf 52228882915351)) (node (lf 4228243487) (lf 8264852999531353325596) (lf 4228243487) (lf 4228243487)) (node (lf 8634112179769926238370) (lf 103366105989134) (lf 8634112179769926238370) (lf 8634112179769926238370)) (node (lf 2089087) (lf 107756703186956) (lf 2089087) (lf 2089087))) (node (node (lf 11745419427) (lf 1026927928967725100) (lf 11745419427) (lf 11745419427)) (node (lf 745539) (lf 109962437984296) (lf 745539) (lf 745539)) (node (lf 13282196226605860028456) (lf 129754385448992) (lf 13282196226605860028456) (lf 13282196226605860028456)) (node (lf 3260681) (lf 103358119804942) (lf 3260681) (lf 3260681)))) (node (node (node (lf 4764803079) (lf 3244363) (lf 8560172040397571784730) (lf 4764803079)) (node (lf 11363716797751741530148) (lf 136352864755832) (lf 11363716797751741530148) (lf 11363716797751741530148)) (node (lf 5839167513) (lf 1035953272043389028) (lf 5839167513) (lf 5839167513)) (node (lf 1657395039200706664) (lf 2147581960) (lf 1657395039200706664) (lf 1657395039200706664))) (node (node (lf 14429708439) (lf 3375485) (lf 1153052355081388064) (lf 14429708439)) (node (lf 68723839311931) (lf 7895918115857467949080) (lf 68723839311931) (lf 68723839311931)) (node (lf 52232909938719) (lf 130849266098184) (lf 52232909938719) (lf 52232909938719)) (node (lf 2056315) (lf 1062957271447273480) (lf 2056315) (lf 2056315))) (node (node (lf 35736342749209) (lf 109961767116830) (lf 9445723865418042146884) (lf 35736342749209)) (node (lf 35738222010401) (lf 6862999529118679597084) (lf 35738222010401) (lf 35738222010401)) (node (lf 128108474425509) (lf 127550328561678) (lf 128108474425509) (lf 128108474425509)) (node (lf 2105473) (lf 1153011673150554124) (lf 2105473) (lf 2105473))) (node (node (lf 15637749927) (lf 107214061568046) (lf 15637749927) (lf 15637749927)) (node (lf 1794187) (lf 900822191598682156) (lf 1794187) (lf 1794187)) (node (lf 1925227) (lf 1112510065246175268) (lf 1925227) (lf 1925227)) (node (lf 3162395) (lf 1071946878649925646) (lf 3162395) (lf 3162395)))) (node (node (node (lf 147336437276676) (lf 3162463) (lf 8707908122574102265882) (lf 147336437276676)) (node (lf 2023609) (lf 1026938375871692886) (lf 2023609) (lf 2023609)) (node (lf 8255152219) (lf 1026943867859796064) (lf 8255152219) (lf 8255152219)) (node (lf 2056403) (lf 108856348885000) (lf 2056403) (lf 2056403))) (node (node (lf 10404369013426366930962) (lf 783709907374686232) (lf 8560181053094384680996) (lf 10404369013426366930962)) (node (lf 95507501207548606221221916) (lf 9150395792063801491480) (lf 95507501207548606221221916) (lf 95507501207548606221221916)) (node (lf 9371954918371161194702) (lf 16576151564) (lf 9371954918371161194702) (lf 9371954918371161194702)) (node (lf 70926889492573) (lf 1153043558988234760) (lf 70926889492573) (lf 70926889492573))) (node (node (lf 11208532131) (lf 878297596123529256) (lf 9445795924111591833670) (lf 11208532131)) (node (lf 1728707) (lf 8412724189696705167388) (lf 1728707) (lf 1728707)) (node (lf 8707908163813707907236) (lf 84670381555738) (lf 8707908163813707907236) (lf 8707908163813707907236)) (node (lf 70926889394241) (lf 990900775847247884) (lf 70926889394241) (lf 70926889394241))) (node (node (lf 4094009381) (lf 1135014320561684532) (lf 4094009381) (lf 4094009381)) (node (lf 1695943) (lf 1035922479812231212) (lf 1695943) (lf 1695943)) (node (lf 62129722712165) (lf 1153024870713393212) (lf 62129722712165) (lf 62129722712165)) (node (lf 3326245) (lf 1153029265336860686) (lf 3326245) (lf 3326245))))) (node (node (node (node (lf 1204357) (lf 3506487) (lf 1153051255569743886) (lf 1204357)) (node (lf 11142328850567594819598) (lf 109964250579008) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 1744981) (lf 1116991671688364084) (lf 1744981) (lf 1744981)) (node (lf 1135037413527748780) (lf 1153057307581481030) (lf 1135037413527748780) (lf 1135037413527748780))) (node (node (lf 12147957907) (lf 3178861) (lf 1071960072789655584) (lf 12147957907)) (node (lf 12953526453) (lf 125353654616164) (lf 12953526453) (lf 12953526453)) (node (lf 53332555767837) (lf 7986053128) (lf 53332555767837) (lf 53332555767837)) (node (lf 16712114357) (lf 107756703186952) (lf 16712114357) (lf 16712114357))) (node (node (lf 14832345243) (lf 711654512359882780) (lf 9445615774628938547260) (lf 14832345243)) (node (lf 7084401006900703232156) (lf 1008889886931681304) (lf 7084401006900703232156) (lf 7084401006900703232156)) (node (lf 17248821469) (lf 140749501890572) (lf 17248821469) (lf 17248821469)) (node (lf 141304224653501) (lf 738675003700232204) (lf 141304224653501) (lf 141304224653501))) (node (node (lf 125906229436549) (lf 878300894926897196) (lf 125906229436549) (lf 125906229436549)) (node (lf 127007083520135) (lf 1144024267119116318) (lf 127007083520135) (lf 127007083520135)) (node (lf 57731273498665) (lf 135802839924768) (lf 57731273498665) (lf 57731273498665)) (node (lf 1157563659344150720) (lf 1153052355081388044) (lf 1157563659344150720) (lf 1157563659344150720)))) (node (node (node (lf 2483101701) (lf 3227973) (lf 8707601877799440515098) (lf 2483101701)) (node (lf 434227) (lf 116561655455828) (lf 434227) (lf 434227)) (node (lf 6376054855) (lf 1116998268758130752) (lf 6376054855) (lf 6376054855)) (node (lf 1144045712696983726) (lf 1062977067421630568) (lf 1144045712696983726) (lf 1144045712696983726))) (node (node (lf 1677910035) (lf 3424627) (lf 1044956066809085984) (lf 1677910035)) (node (lf 105016045559963) (lf 138551552344176) (lf 105016045559963) (lf 105016045559963)) (node (lf 139103053717661) (lf 107764152565768) (lf 139103053717661) (lf 139103053717661)) (node (lf 8121131113) (lf 882808885621522440) (lf 8121131113) (lf 8121131113))) (node (node (lf 86441664369572614550798358) (lf 1035935127148740636) (lf 9445777904215524180028) (lf 86441664369572614550798358)) (node (lf 12953575599) (lf 8412471988117571960860) (lf 12953575599) (lf 12953575599)) (node (lf 55531981545509) (lf 107760126033934) (lf 55531981545509) (lf 55531981545509)) (node (lf 141304358985967) (lf 127550328406028) (lf 141304358985967) (lf 141304358985967))) (node (node (lf 15503515783) (lf 1116987274916986924) (lf 15503515783) (lf 15503515783)) (node (lf 1695949) (lf 8486529186987256873000) (lf 1695949) (lf 1695949)) (node (lf 136904835915977) (lf 130853897093152) (lf 136904835915977) (lf 136904835915977)) (node (lf 3195149) (lf 122052099178510) (lf 3195149) (lf 3195149)))) (node (node (node (lf 4764917767) (lf 3162451) (lf 8191246166121964421146) (lf 4764917767)) (node (lf 134702859460773) (lf 139651400097918) (lf 134702859460773) (lf 134702859460773)) (node (lf 8120967253) (lf 1117019164847833190) (lf 8120967253) (lf 8120967253)) (node (lf 1007715) (lf 108856348868616) (lf 1007715) (lf 1007715))) (node (node (lf 1677910025) (lf 3539325) (lf 8560136017098110894116) (lf 1677910025)) (node (lf 33539064438813) (lf 8264898033328603856920) (lf 33539064438813) (lf 33539064438813)) (node (lf 105785658228184424664121374) (lf 140749501890568) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (node (lf 17114833147) (lf 999907975236206600) (lf 17114833147) (lf 17114833147))) (node (node (lf 53330676293657) (lf 1008913529518686238) (lf 8707908145663846449220) (lf 53330676293657)) (node (lf 12953575613) (lf 9371756723147742019612) (lf 12953575613) (lf 12953575613)) (node (lf 134706081112293) (lf 129754385448974) (lf 134706081112293) (lf 134706081112293)) (node (lf 70927023841345) (lf 999902477677985804) (lf 70927023841345) (lf 70927023841345))) (node (node (lf 15637881001) (lf 1144021519413788718) (lf 15637881001) (lf 15637881001)) (node (lf 1810637) (lf 1035937877001551916) (lf 1810637) (lf 1810637)) (node (lf 893035) (lf 1044925281490239524) (lf 893035) (lf 893035)) (node (lf 3326235) (lf 990895278289027086) (lf 3326235) (lf 3326235)))) (node (node (node (lf 25840603750407) (lf 3318163) (lf 9445804907121590779930) (lf 25840603750407)) (node (lf 1564839) (lf 1135024766928781398) (lf 1564839) (lf 1564839)) (node (lf 14967087323) (lf 1144037459111051360) (lf 14967087323) (lf 14967087323)) (node (lf 1728691) (lf 129749619949576) (lf 1728691) (lf 1728691))) (node (node (lf 8043492070650799079562) (lf 109961364463640) (lf 8560280132286187012132) (lf 8043492070650799079562)) (node (lf 106115557187765) (lf 8265006119719660945432) (lf 106115557187765) (lf 106115557187765)) (node (lf 9371954918370892693662) (lf 107764152565772) (lf 9371954918370892693662) (lf 9371954918370892693662)) (node (lf 68727329366077) (lf 1071986461069115400) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 55528088969251) (lf 109964250382376) (lf 8707908158857985982556) (lf 55528088969251)) (node (lf 1459221260487139394) (lf 1026906484464451612) (lf 1459221260487139394) (lf 1459221260487139394)) (node (lf 1892455) (lf 882803943590625306) (lf 1892455) (lf 1892455)) (node (lf 70926084087873) (lf 1071965570347876364) (lf 70926084087873) (lf 70926084087873))) (node (node (lf 7315365933) (lf 109964250529850) (lf 7315365933) (lf 7315365933)) (node (lf 16040714439) (lf 1008916279371497518) (lf 16040714439) (lf 16040714439)) (node (lf 68727060930605) (lf 990899682174271556) (lf 68727060930605) (lf 68727060930605)) (node (lf 3457321) (lf 1062958370958917646) (lf 3457321) (lf 3457321)))))) (node (node (node (node (node (lf 286725) (lf 3260715) (lf 1062970465587003406) (lf 286725)) (node (lf 59927477723149) (lf 1026922978950807610) (lf 59927477723149) (lf 59927477723149)) (node (lf 1843405) (lf 8264979113515059462196) (lf 1843405) (lf 1843405)) (node (lf 13429788191944845590572) (lf 1062957276212330564) (lf 13429788191944845590572) (lf 13429788191944845590572))) (node (node (lf 9961593105864873598982) (lf 3375461) (lf 999889283538255904) (lf 9961593105864873598982)) (node (lf 2023575) (lf 123154631360608) (lf 2023575) (lf 2023575)) (node (lf 16846151899) (lf 1117018059967430756) (lf 16846151899) (lf 16846151899)) (node (lf 8121131093) (lf 846761396367736840) (lf 8121131093) (lf 8121131093))) (node (node (lf 18143888236557) (lf 1008889888743620632) (lf 8781650068370359042084) (lf 18143888236557)) (node (lf 103916399599773) (lf 1117002668952191000) (lf 103916399599773) (lf 103916399599773)) (node (lf 53332690051105) (lf 120958292295692) (lf 53332690051105) (lf 53332690051105)) (node (lf 114852675792889672121417788) (lf 90162369511436) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 88253503491431971867082756) (lf 1008913530189774888) (lf 8781713156148537688168) (lf 88253503491431971867082756)) (node (lf 125907571875973) (lf 900814494077648926) (lf 125907571875973) (lf 125907571875973)) (node (lf 131407277777095) (lf 1071941381091909658) (lf 131407277777095) (lf 131407277777095)) (node (lf 141304358969569) (lf 1071977664975962124) (lf 141304358969569) (lf 141304358969569)))) (node (node (node (lf 1335431) (lf 3277117) (lf 891797393312579610) (lf 1335431)) (node (lf 12953444525) (lf 1026926277485690944) (lf 12953444525) (lf 12953444525)) (node (lf 7852433477) (lf 9150593969139103825978) (lf 7852433477) (lf 7852433477)) (node (lf 61030076833839) (lf 1071977664975962163) (lf 61030076833839) (lf 61030076833839))) (node (node (lf 12147957893) (lf 3342701) (lf 1044942872669356064) (lf 12147957893)) (node (lf 16711688377) (lf 1135032463510175844) (lf 16711688377) (lf 16711688377)) (node (lf 12839492374438441861148) (lf 16576004104) (lf 12839492374438441861148) (lf 12839492374438441861148)) (node (lf 16443547829) (lf 129749620097032) (lf 16443547829) (lf 16443547829))) (node (node (lf 18144022454295) (lf 878300893853155356) (lf 8191345264005464424508) (lf 18144022454295)) (node (lf 4362592315) (lf 1143997876692451352) (lf 4362592315) (lf 4362592315)) (node (lf 106993846205060452603936802) (lf 12012748814) (lf 106993846205060452603936802) (lf 106993846205060452603936802)) (node (lf 139104127525053) (lf 999883785980035084) (lf 139104127525053) (lf 139104127525053))) (node (node (lf 8412526040113556504708) (lf 109962706051116) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 13490512069) (lf 1116979577060458526) (lf 13490512069) (lf 13490512069)) (node (lf 62129454227497) (lf 122057803939872) (lf 62129454227497) (lf 62129454227497)) (node (lf 3318163) (lf 891797393312530446) (lf 3318163) (lf 3318163)))) (node (node (node (lf 1351813) (lf 3211591) (lf 8191201130125690634266) (lf 1351813)) (node (lf 1532083) (lf 125357748478052) (lf 1532083) (lf 1532083)) (node (lf 1108007568553951430) (lf 9372081002112122585152) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 70926084202605) (lf 1153049059969204328) (lf 70926084202605) (lf 70926084202605))) (node (node (lf 10268893331) (lf 3408249) (lf 1062971565098647584) (lf 10268893331)) (node (lf 9224227824150620029082) (lf 1144050654123114616) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 9298154428528259072156) (lf 120958292295688) (lf 9298154428528259072156) (lf 9298154428528259072156)) (node (lf 136905641238713) (lf 1062952873400696840) (lf 136905641238713) (lf 136905641238713))) (node (node (lf 122056462254230) (lf 1135014318951071772) (lf 8707755023276515573828) (lf 122056462254230)) (node (lf 17114325179) (lf 6862963500321660567580) (lf 17114325179) (lf 17114325179)) (node (lf 64328745918533) (lf 120952453488654) (lf 64328745918533) (lf 64328745918533)) (node (lf 140204578824415) (lf 882795691481792524) (lf 140204578824415) (lf 140204578824415))) (node (node (lf 31338833158153) (lf 878300895061114926) (lf 31338833158153) (lf 31338833158153)) (node (lf 1695939) (lf 1116985074618597416) (lf 1695939) (lf 1695939)) (node (lf 128108474212521) (lf 140746079264800) (lf 128108474212521) (lf 128108474212521)) (node (lf 3162383) (lf 846766893925957646) (lf 3162383) (lf 3162383)))) (node (node (node (lf 9740061028098481635332) (lf 3342681) (lf 8560280126788628873242) (lf 9740061028098481635332)) (node (lf 417831) (lf 1026937276360065108) (lf 417831) (lf 417831)) (node (lf 1549291054145634328) (lf 1144052857240010876) (lf 1549291054145634328) (lf 1549291054145634328)) (node (lf 2007267) (lf 130849265778696) (lf 2007267) (lf 2007267))) (node (node (lf 32437673631771) (lf 3539327) (lf 8117450188125295378468) (lf 32437673631771)) (node (lf 68723839311925) (lf 900814493674995736) (lf 68723839311925) (lf 68723839311925)) (node (lf 140202833862871) (lf 7986069516) (lf 140202833862871) (lf 140202833862871)) (node (lf 17114816731) (lf 1044956066809085960) (lf 17114816731) (lf 17114816731))) (node (node (lf 10625756967207516209176) (lf 1116979578335592478) (lf 9445804930211334963268) (lf 10625756967207516209176)) (node (lf 1153027620231151800) (lf 864776897878818844) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 128108474179749) (lf 135805658841102) (lf 128108474179749) (lf 128108474179749)) (node (lf 70927023743041) (lf 891820483057057804) (lf 70927023743041) (lf 70927023743041))) (node (node (lf 3959808035) (lf 963877534721294388) (lf 3959808035) (lf 3959808035)) (node (lf 1695823) (lf 8265096202707324796972) (lf 1695823) (lf 1695823)) (node (lf 16040960235) (lf 882808893070671932) (lf 16040960235) (lf 16040960235)) (node (lf 3244321) (lf 1153024867290284046) (lf 3244321) (lf 3244321))))) (node (node (node (node (lf 548871) (lf 3375413) (lf 1062971565098647566) (lf 548871)) (node (lf 130304812884133) (lf 107214866874426) (lf 130304812884133) (lf 130304812884133)) (node (lf 5839167571) (lf 9150449850652492824628) (lf 5839167571) (lf 5839167571)) (node (lf 139104127590605) (lf 1112519962998456388) (lf 139104127590605) (lf 139104127590605))) (node (node (lf 1237139) (lf 3359079) (lf 1153011673150554144) (lf 1237139)) (node (lf 8120639541) (lf 1117015865977405536) (lf 8120639541) (lf 8120639541)) (node (lf 9224371956933029675162) (lf 1144050653250650224) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 8389566517) (lf 999883785980035080) (lf 8389566517) (lf 8389566517))) (node (node (lf 51129237069837) (lf 1035911486507892760) (lf 9445795905419894161444) (lf 51129237069837)) (node (lf 106115557073053) (lf 8265096191712208519192) (lf 106115557073053) (lf 106115557073053)) (node (lf 8657838173) (lf 127555362160652) (lf 8657838173) (lf 8657838173)) (node (lf 139105067180253) (lf 120952453185548) (lf 139105067180253) (lf 139105067180253))) (node (node (lf 125905424130211) (lf 107213658914856) (lf 125905424130211) (lf 125905424130211)) (node (lf 8412670172895966150788) (lf 7084360459103108497438) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 9076870068535266394278) (lf 135800692178976) (lf 9076870068535266394278) (lf 9076870068535266394278)) (node (lf 141304224751809) (lf 1071978764487606284) (lf 141304224751809) (lf 141304224751809)))) (node (node (node (lf 1597579) (lf 3408193) (lf 1062934181702795290) (lf 1597579)) (node (lf 1581231) (lf 107215269527616) (lf 1581231) (lf 1581231)) (node (lf 134705007206597) (lf 1117002671636545600) (lf 134705007206597) (lf 134705007206597)) (node (lf 110620845065368920025317422) (lf 1044957171353976926) (lf 110620845065368920025317422) (lf 110620845065368920025317422))) (node (node (lf 810733705035399300) (lf 3408241) (lf 990900775847247904) (lf 810733705035399300)) (node (lf 1531963) (lf 126456924340326) (lf 1531963) (lf 1531963)) (node (lf 139103322218715) (lf 3422814216) (lf 139103322218715) (lf 139103322218715)) (node (lf 974951) (lf 882795691481792520) (lf 974951) (lf 974951))) (node (node (lf 52229017165847) (lf 109961632899100) (lf 9445723861019995635772) (lf 52229017165847)) (node (lf 4228341807) (lf 7084261378811794538524) (lf 4228341807) (lf 4228341807)) (node (lf 15772475619) (lf 98417296834574) (lf 15772475619) (lf 15772475619)) (node (lf 9445872513899808129212) (lf 1153006175592333324) (lf 9445872513899808129212) (lf 9445872513899808129212))) (node (node (lf 6912598055) (lf 1008900883859898412) (lf 6912598055) (lf 6912598055)) (node (lf 127556839325892) (lf 1008916278968844328) (lf 127556839325892) (lf 127556839325892)) (node (lf 13282160193960349040680) (lf 127551335628832) (lf 13282160193960349040680) (lf 13282160193960349040680)) (node (lf 3178761) (lf 1062934181702746126) (lf 3178761) (lf 3178761)))) (node (node (node (lf 1006706695) (lf 3342663) (lf 9445579727140221845530) (lf 1006706695)) (node (lf 33538930286629) (lf 13422911600) (lf 33538930286629) (lf 33538930286629)) (node (lf 9076798001593970114710) (lf 1035951073020133472) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 1657386792662171752) (lf 1153057310265835630) (lf 1657386792662171752) (lf 1657386792662171752))) (node (node (lf 10671546515) (lf 3539321) (lf 1153049056546455584) (lf 10671546515)) (node (lf 35738222026805) (lf 6862900447727854010392) (lf 35738222026805) (lf 35738222026805)) (node (lf 69825498701911) (lf 135805256138760) (lf 69825498701911) (lf 69825498701911)) (node (lf 1153058410315284664) (lf 990899676335603720) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 999903581552459926) (lf 810734803673841694) (lf 8560280149878373056580) (lf 999903581552459926)) (node (lf 9371810785588751483038) (lf 9150359765465805717532) (lf 9371810785588751483038) (lf 9371810785588751483038)) (node (lf 107598678076773038304280612) (lf 122052099334158) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (node (lf 9445881521099733975230) (lf 1044925280483049484) (lf 9445881521099733975230) (lf 9445881521099733975230))) (node (node (lf 10920940896786378440740) (lf 1026916381881040942) (lf 10920940896786378440740) (lf 10920940896786378440740)) (node (lf 1794243) (lf 8264952087519248678956) (lf 1794243) (lf 1794243)) (node (lf 1049465172316979368) (lf 882803944261713956) (lf 1049465172316979368) (lf 1049465172316979368)) (node (lf 3293455) (lf 999889283538255886) (lf 3293455) (lf 3293455)))) (node (node (node (lf 1188972293469052934) (lf 3277149) (lf 8707863086577828479002) (lf 1188972293469052934)) (node (lf 1564857) (lf 1144030866671910996) (lf 1564857) (lf 1564857)) (node (lf 1794139) (lf 9150593983432754987092) (lf 1794139) (lf 1794139)) (node (lf 2023651) (lf 90162369511432) (lf 2023651) (lf 2023651))) (node (node (lf 10404224882845128286226) (lf 878287699444989976) (lf 8781532974780047196196) (lf 10404224882845128286226)) (node (lf 33538661785629) (lf 900815593186639896) (lf 33538661785629) (lf 33538661785629)) (node (lf 140202699612375) (lf 3422814220) (lf 140202699612375) (lf 140202699612375)) (node (lf 9372081034554964132026) (lf 1044957166320730120) (lf 9372081034554964132026) (lf 9372081034554964132026))) (node (node (lf 6644080675) (lf 1144021518340046878) (lf 8707863110767084290118) (lf 6644080675)) (node (lf 811075) (lf 1135017067730141212) (lf 811075) (lf 811075)) (node (lf 134705543946405) (lf 140754065293326) (lf 134705543946405) (lf 134705543946405)) (node (lf 70926889590849) (lf 1062957271447273484) (lf 70926889590849) (lf 70926889590849))) (node (node (lf 1342130966965354530) (lf 1035935128759353396) (lf 1342130966965354530) (lf 1342130966965354530)) (node (lf 7449862223) (lf 9150593961442522431532) (lf 7449862223) (lf 7449862223)) (node (lf 16846282987) (lf 990895284127760444) (lf 16846282987) (lf 16846282987)) (node (lf 3195173) (lf 1044942872669356046) (lf 3195173) (lf 3195173))))) (node (node (node (node (lf 9518817198302440767492) (lf 3359031) (lf 1071984262045827086) (lf 9518817198302440767492)) (node (lf 4228243471) (lf 1135014320964337722) (lf 4228243471) (lf 4228243471)) (node (lf 14698602707) (lf 1008905280094470196) (lf 14698602707) (lf 14698602707)) (node (lf 1067481769849749676) (lf 1044943977214443590) (lf 1067481769849749676) (lf 1067481769849749676))) (node (node (lf 14161207443) (lf 3539303) (lf 999902477677985824) (lf 14161207443)) (node (lf 3825541145) (lf 1144037463741677664) (lf 3825541145) (lf 3825541145)) (node (lf 51133398294557) (lf 127555362283624) (lf 51133398294557) (lf 51133398294557)) (node (lf 16980582645) (lf 1153006175592333320) (lf 16980582645) (lf 16980582645))) (node (node (lf 51131384602653) (lf 1116976279800709144) (lf 8560172059089269456956) (lf 51131384602653)) (node (lf 139100905971885) (lf 8265105198911463276568) (lf 139100905971885) (lf 139100905971885)) (node (lf 15101321437) (lf 130849266098188) (lf 15101321437) (lf 15101321437)) (node (lf 141304224719069) (lf 130849265795084) (lf 141304224719069) (lf 141304224719069))) (node (node (lf 125906229469349) (lf 1144021519011135528) (lf 125906229469349) (lf 125906229469349)) (node (lf 12027736546106338197510) (lf 9150449838557864919070) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 1908841) (lf 107756703342624) (lf 1908841) (lf 1908841)) (node (lf 1157564759124410560) (lf 1153049056546455564) (lf 1157564759124410560) (lf 1157564759124410560)))) (node (node (node (lf 7158066364012550996100) (lf 3547567) (lf 8117306067439661121562) (lf 7158066364012550996100)) (node (lf 1581225) (lf 1135014321366990912) (lf 1581225) (lf 1581225)) (node (lf 1098999269653364932) (lf 9150593972437638709312) (lf 1098999269653364932) (lf 1098999269653364932)) (node (lf 140203773452463) (lf 1112519964743286878) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 954862087519223940) (lf 3539313) (lf 1071965570347876384) (lf 954862087519223940)) (node (lf 4228341787) (lf 136348770959472) (lf 4228341787) (lf 4228341787)) (node (lf 123709890928797) (lf 98417296834568) (lf 123709890928797) (lf 123709890928797)) (node (lf 2023655) (lf 1044925280483049480) (lf 2023655) (lf 2023655))) (node (node (lf 34636696870927) (lf 1008913529384468508) (lf 9445732868219250393148) (lf 34636696870927)) (node (lf 8523341871) (lf 8412426952121298173980) (lf 8523341871) (lf 8523341871)) (node (lf 1876069) (lf 135802302988302) (lf 1876069) (lf 1876069)) (node (lf 70927023726687) (lf 108856349032460) (lf 70927023726687) (lf 70927023726687))) (node (node (lf 15503515811) (lf 1035935128222482476) (lf 15503515811) (lf 15503515811)) (node (lf 876611) (lf 1117002670025932840) (lf 876611) (lf 876611)) (node (lf 136904835916005) (lf 129750358917152) (lf 136904835916005) (lf 136904835916005)) (node (lf 3293449) (lf 107756703186958) (lf 3293449) (lf 3293449)))) (node (node (node (lf 1543626759) (lf 3260747) (lf 8707745992987516633114) (lf 1543626759)) (node (lf 12685090997) (lf 136352865214584) (lf 12685090997) (lf 12685090997)) (node (lf 8120967255) (lf 125357748256868) (lf 8120967255) (lf 8120967255)) (node (lf 974965) (lf 90162369495048) (lf 974965) (lf 974965))) (node (node (lf 14429642887) (lf 3391869) (lf 7231970443788607258660) (lf 14429642887)) (node (lf 33539064504365) (lf 8264852997332330070040) (lf 33539064504365) (lf 33539064504365)) (node (lf 69825364418591) (lf 130853897093128) (lf 69825364418591) (lf 69825364418591)) (node (lf 8523849851) (lf 1071964470836232200) (lf 8523849851) (lf 8523849851))) (node (node (lf 53328528793625) (lf 954849991749959710) (lf 8707863109667572662340) (lf 53328528793625)) (node (lf 70922862567457) (lf 7084360458003596869660) (lf 70922862567457) (lf 70922862567457)) (node (lf 130307497681093) (lf 127555362160654) (lf 130307497681093) (lf 130307497681093)) (node (lf 70927023841401) (lf 882808885621522444) (lf 70927023841401) (lf 70927023841401))) (node (node (lf 12416524453) (lf 1116988374428614702) (lf 12416524453) (lf 12416524453)) (node (lf 1925259) (lf 8264979109117012951084) (lf 1925259) (lf 1925259)) (node (lf 7449976939) (lf 999897534573559844) (lf 7449976939) (lf 7449976939)) (node (lf 3195163) (lf 1153011673150554126) (lf 3195163) (lf 3195163)))) (node (node (node (lf 147337511018500) (lf 3211615) (lf 8781695098869074690074) (lf 147337511018500)) (node (lf 1564851) (lf 1035945575126450262) (lf 1564851) (lf 1564851)) (node (lf 6241869851) (lf 1035951067114553440) (lf 6241869851) (lf 6241869851)) (node (lf 2056371) (lf 120952453185544) (lf 2056371) (lf 2056371))) (node (node (lf 10404369013426501148690) (lf 837753102903230488) (lf 8707755005684329529380) (lf 10404369013426501148690)) (node (lf 95509714830349899919622172) (lf 9371756720948718764056) (lf 95509714830349899919622172) (lf 95509714830349899919622172)) (node (lf 8265145767599913156766) (lf 98417296834572) (lf 8265145767599913156766) (lf 8265145767599913156766)) (node (lf 70926889492541) (lf 1062977062656868360) (lf 70926889492541) (lf 70926889492541))) (node (node (lf 15235063971) (lf 878300894658461736) (lf 8707863122861712195676) (lf 15235063971)) (node (lf 1859779) (lf 1008892085954936860) (lf 1859779) (lf 1859779)) (node (lf 9003056068993060733092) (lf 135800021057562) (lf 9003056068993060733092) (lf 9003056068993060733092)) (node (lf 70926621089889) (lf 999907975236206604) (lf 70926621089889) (lf 70926621089889))) (node (node (lf 3020201997) (lf 1144021519816441908) (lf 3020201997) (lf 3020201997)) (node (lf 1827023) (lf 1116987273641852972) (lf 1827023) (lf 1827023)) (node (lf 68727060930667) (lf 1153057306910392380) (lf 68727060930667) (lf 68727060930667)) (node (lf 3375401) (lf 990900775847247886) (lf 3375401) (lf 3375401))))) (node (node (node (node (lf 1335429) (lf 3522871) (lf 1153052355081388046) (lf 1335429)) (node (lf 16040452263) (lf 954870336271843392) (lf 16040452263) (lf 16040452263)) (node (lf 6241820755) (lf 1144013269855240244) (lf 6241820755) (lf 6241820755)) (node (lf 1957999) (lf 999920075568562268) (lf 1957999) (lf 1957999))) (node (node (lf 12147990675) (lf 3195245) (lf 1153024867290284064) (lf 12147990675)) (node (lf 12416622761) (lf 125357412712548) (lf 12416622761) (lf 12416622761)) (node (lf 68725987057693) (lf 16575987720) (lf 68725987057693) (lf 68725987057693)) (node (lf 16980549861) (lf 108856349032456) (lf 16980549861) (lf 16980549861))) (node (node (lf 121508719730843) (lf 878288799225069596) (lf 8191246184813662093372) (lf 121508719730843)) (node (lf 9298023808194401697964) (lf 9150593950447406153752) (lf 9298023808194401697964) (lf 9298023808194401697964)) (node (lf 140752589668572) (lf 140754065293324) (lf 140752589668572) (lf 140752589668572)) (node (lf 141304224522429) (lf 846761396367736844) (lf 141304224522429) (lf 141304224522429))) (node (node (lf 6641602578041397330052) (lf 837764098019508268) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 8486466157489772093634) (lf 8412724190796216795166) (lf 8486466157489772093634) (lf 8486466157489772093634)) (node (lf 66528037642343) (lf 108863664209952) (lf 66528037642343) (lf 66528037642343)) (node (lf 3162371) (lf 84664543035406) (lf 3162371) (lf 3162371)))) (node (node (node (lf 4630585349) (lf 3260741) (lf 8781388854094412939290) (lf 4630585349)) (node (lf 483379) (lf 116561655914580) (lf 483379) (lf 483379)) (node (lf 5839052823) (lf 1135012667536048192) (lf 5839052823) (lf 5839052823)) (node (lf 1076488969238724782) (lf 1062977063395098728) (lf 1076488969238724782) (lf 1076488969238724782))) (node (node (lf 2080579607) (lf 3473779) (lf 1062970465587003424) (lf 2080579607)) (node (lf 138001528627387) (lf 139647305891952) (lf 138001528627387) (lf 138001528627387)) (node (lf 9298167940976811344076) (lf 135802839924744) (lf 9298167940976811344076) (lf 9298167940976811344076)) (node (lf 8658034793) (lf 891816085010481160) (lf 8658034793) (lf 8658034793))) (node (node (lf 86441664369572064459407374) (lf 85771236016156) (lf 9445795918614033694780) (lf 86441664369572064459407374)) (node (lf 12953575583) (lf 8486258964412544385052) (lf 12953575583) (lf 12953575583)) (node (lf 59930430971973) (lf 135802839924750) (lf 59930430971973) (lf 59930430971973)) (node (lf 141304358985951) (lf 129749620097036) (lf 141304358985951) (lf 141304358985951))) (node (node (lf 8486285992611741450374) (lf 1116999921515298860) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 1679555) (lf 1026913081534218280) (lf 1679555) (lf 1679555)) (node (lf 136904835915945) (lf 130849870561312) (lf 136904835915945) (lf 136904835915945)) (node (lf 3244301) (lf 127550328406030) (lf 3244301) (lf 3244301)))) (node (node (node (lf 4765048839) (lf 3178841) (lf 8707755000186771390490) (lf 4765048839)) (node (lf 16443220149) (lf 963886881576763476) (lf 16443220149) (lf 16443220149)) (node (lf 6510256153) (lf 136352864600176) (lf 6510256153) (lf 6510256153)) (node (lf 1007667) (lf 120952453169160) (lf 1007667) (lf 1007667))) (node (node (lf 2214797321) (lf 3359103) (lf 8707709969688055742500) (lf 2214797321)) (node (lf 68723570860077) (lf 8412471985918548705304) (lf 68723570860077) (lf 68723570860077)) (node (lf 105785658228184424395685918) (lf 140746079264776) (lf 105785658228184424395685918) (lf 105785658228184424395685918)) (node (lf 16980599019) (lf 1044943972181000200) (lf 16980599019) (lf 16980599019))) (node (node (lf 10625612834976808796184) (lf 1026907585788018718) (lf 8781695121958818873412) (lf 10625612834976808796184)) (node (lf 17248559295) (lf 7084387479601361141788) (lf 17248559295) (lf 17248559295)) (node (lf 130307766132933) (lf 129750358917134) (lf 130307766132933) (lf 130307766132933)) (node (lf 70927023808625) (lf 1044938474622779404) (lf 70927023808625) (lf 70927023808625))) (node (node (lf 1044936279962468516) (lf 878304193998700596) (lf 1044936279962468516) (lf 1044936279962468516)) (node (lf 1941709) (lf 109962706419756) (lf 1941709) (lf 1941709)) (node (lf 8255299691) (lf 1062939679261089828) (lf 8255299691) (lf 8255299691)) (node (lf 3440927) (lf 999902477677985806) (lf 3440927) (lf 3440927)))) (node (node (node (lf 1215997190170861574) (lf 3342687) (lf 846766893925957664) (lf 1215997190170861574)) (node (lf 1564823) (lf 1144031966183538774) (lf 1564823) (lf 1564823)) (node (lf 14832853203) (lf 9298276029010826690656) (lf 14832853203) (lf 14832853203)) (node (lf 9224480056518695862450) (lf 130849265795080) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 8043618172539944263818) (lf 109964250251288) (lf 8707854084876131860516) (lf 8043618172539944263818)) (node (lf 106115557187741) (lf 954873082366558232) (lf 106115557187741) (lf 106115557187741)) (node (lf 9371950412022486253726) (lf 135802839924748) (lf 9371950412022486253726) (lf 9371950412022486253726)) (node (lf 68726792364093) (lf 1153051255569743880) (lf 68726792364093) (lf 68726792364093))) (node (node (lf 29140078370853) (lf 954855489308098600) (lf 8781713149551467921500) (lf 29140078370853)) (node (lf 1459212463387459588) (lf 9150611967044938924060) (lf 1459212463387459588) (lf 1459212463387459588)) (node (lf 61029942616135) (lf 990890334647713818) (lf 61029942616135) (lf 61029942616135)) (node (lf 116061638501487749844697152) (lf 1153030364848504844) (lf 116061638501487749844697152) (lf 116061638501487749844697152))) (node (node (lf 7315234829) (lf 954870335869190202) (lf 7315234829) (lf 7315234829)) (node (lf 16040845519) (lf 9150620984139798331438) (lf 16040845519) (lf 16040845519)) (node (lf 68726792429613) (lf 999906881429028932) (lf 68726792429613) (lf 68726792429613)) (node (lf 3522857) (lf 1071965570347876366) (lf 3522857) (lf 3522857)))))) (node (node (node (node (node (lf 548869) (lf 3309867) (lf 1071977664975962126) (lf 548869)) (node (lf 12684992677) (lf 1026927929907249210) (lf 12684992677) (lf 12684992677)) (node (lf 1843401) (lf 9150422829054728552500) (lf 1843401) (lf 1843401)) (node (lf 139104127639781) (lf 1112518863486812228) (lf 139104127639781) (lf 139104127639781))) (node (node (lf 1204243) (lf 3391845) (lf 1044925280483049504) (lf 1204243)) (node (lf 9076653869361316282518) (lf 123152819290179) (lf 9076653869361316282518) (lf 9076653869361316282518)) (node (lf 14967070875) (lf 1135032458745348196) (lf 14967070875) (lf 14967070875)) (node (lf 8121131061) (lf 882790193923571720) (lf 8121131061) (lf 8121131061))) (node (node (lf 33537319477275) (lf 1008913529116033048) (lf 8707908128071660404772) (lf 33537319477275)) (node (lf 139100906021037) (lf 1135017067461705752) (lf 139100906021037) (lf 139100906021037)) (node (lf 8657838175) (lf 135804450734092) (lf 8657838175) (lf 8657838175)) (node (lf 141304224768237) (lf 103358119657484) (lf 141304224768237) (lf 141304224768237))) (node (node (lf 88255274378863047984037892) (lf 1026913083346157608) (lf 9445804952201567518828) (lf 88255274378863047984037892)) (node (lf 8412670172896167502018) (lf 7895981169550786134046) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 131407143526599) (lf 1153019921233346586) (lf 131407143526599) (lf 131407143526599)) (node (lf 141304358969537) (lf 1153042459476590604) (lf 141304358969537) (lf 141304358969537)))) (node (node (node (lf 1597575) (lf 3309885) (lf 990876586591125530) (lf 1597575)) (node (lf 1433773) (lf 1026927930309902400) (lf 1433773) (lf 1433773)) (node (lf 121510330785989) (lf 1144016568390123578) (lf 121510330785989) (lf 121510330785989)) (node (lf 69826438324271) (lf 1071977669606621276) (lf 69826438324271) (lf 69826438324271))) (node (node (lf 14295670937) (lf 3211631) (lf 1062957271447273504) (lf 14295670937)) (node (lf 12416524441) (lf 1144039659006836836) (lf 12416524441) (lf 12416524441)) (node (lf 12839492372788973043740) (lf 84665818103816) (lf 12839492372788973043740) (lf 12839492372788973043740)) (node (lf 16443416757) (lf 130849265942536) (lf 16443416757) (lf 16443416757))) (node (node (lf 18144022454287) (lf 837755301926486044) (lf 8560280145480326545468) (lf 18144022454287)) (node (lf 4362592303) (lf 9372062965723380514840) (lf 4362592303) (lf 4362592303)) (node (lf 15504023779) (lf 7986216974) (lf 15504023779) (lf 15504023779)) (node (lf 9445872513900345131228) (lf 1044919782924828684) (lf 9445872513900345131228) (lf 9445872513900345131228))) (node (node (lf 8412526040113757855876) (lf 109964250415148) (lf 8412526040113757855876) (lf 8412526040113757855876)) (node (lf 128106595147973) (lf 900814494748737576) (lf 128106595147973) (lf 128106595147973)) (node (lf 66527500738601) (lf 135804584968224) (lf 66527500738601) (lf 66527500738601)) (node (lf 3326211) (lf 990876586591076366) (lf 3326211) (lf 3326211)))) (node (node (node (lf 1613957) (lf 3227975) (lf 8560136011600552755226) (lf 1613957)) (node (lf 1466531) (lf 125357748936804) (lf 1466531) (lf 1466531)) (node (lf 1108007568553951382) (lf 1117009269243183188) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 70926084202601) (lf 1071986461069115443) (lf 70926084202601) (lf 70926084202601))) (node (node (lf 10671562903) (lf 3424633) (lf 1071978764487606304) (lf 10671562903)) (node (lf 1126003273486450842) (lf 1144050657881211000) (lf 1126003273486450842) (lf 1126003273486450842)) (node (lf 9298167940976408625308) (lf 135804450734088) (lf 9298167940976408625308) (lf 9298167940976408625308)) (node (lf 141303956185273) (lf 1071960072789655560) (lf 141303956185273) (lf 141303956185273))) (node (node (lf 999903581552459926) (lf 1144021518205829148) (lf 8781541999571487998020) (lf 999903581552459926)) (node (lf 12819226783) (lf 7084324429206577840156) (lf 12819226783) (lf 12819226783)) (node (lf 64328745918501) (lf 120958292295694) (lf 64328745918501) (lf 64328745918501)) (node (lf 140203773386943) (lf 891802890870751244) (lf 140203773386943) (lf 140203773386943))) (node (node (lf 57727112224777) (lf 109964250431534) (lf 57727112224777) (lf 57727112224777)) (node (lf 1794255) (lf 900815594528817196) (lf 1794255) (lf 1794255)) (node (lf 136904835670185) (lf 140754065293344) (lf 136904835670185) (lf 136904835670185)) (node (lf 3211535) (lf 882795691481792526) (lf 3211535) (lf 3211535)))) (node (node (node (lf 1188963496369373188) (lf 3178845) (lf 8707854079378573721626) (lf 1188963496369373188)) (node (lf 516135) (lf 116561319690324) (lf 516135) (lf 516135)) (node (lf 1549304248285167640) (lf 8265105231896812109908) (lf 1549304248285167640) (lf 1549304248285167640)) (node (lf 2007251) (lf 140746078388232) (lf 2007251) (lf 2007251))) (node (node (lf 50031738724379) (lf 3309953) (lf 8191237164420267802660) (lf 50031738724379)) (node (lf 35738221912093) (lf 8264916047727113371672) (lf 35738221912093) (lf 35738221912093)) (node (lf 123710025162911) (lf 16576004108) (lf 123710025162911) (lf 123710025162911)) (node (lf 17114816699) (lf 1062970465587003400) (lf 17114816699) (lf 17114816699))) (node (node (lf 1335331) (lf 1116999920575774750) (lf 8191345269503022563398) (lf 1335331)) (node (lf 565315) (lf 9150449837458353291292) (lf 565315) (lf 565315)) (node (lf 134706081079493) (lf 140746078707726) (lf 134706081079493) (lf 134706081079493)) (node (lf 70927023611969) (lf 990899676335603724) (lf 70927023611969) (lf 70927023611969))) (node (node (lf 1342104577880981538) (lf 1008913530995081268) (lf 1342104577880981538) (lf 1342104577880981538)) (node (lf 6375989319) (lf 8265105209906579554348) (lf 6375989319) (lf 6375989319)) (node (lf 15906726115) (lf 1112496872717058108) (lf 15906726115) (lf 15906726115)) (node (lf 3277089) (lf 891820483057057806) (lf 3277089) (lf 3277089))))) (node (node (node (node (lf 286739) (lf 3391797) (lf 1071978764487606286) (lf 286739)) (node (lf 129754989961380) (lf 1116994971498381370) (lf 129754989961380) (lf 129754989961380)) (node (lf 102157552558725185994768402) (lf 9371810779537410097204) (lf 102157552558725185994768402) (lf 102157552558725185994768402)) (node (lf 139104127590573) (lf 1153029268759904324) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 1269907) (lf 3408231) (lf 882808885621522464) (lf 1269907)) (node (lf 4362543145) (lf 1135030260728823904) (lf 4362543145) (lf 4362543145)) (node (lf 1810525) (lf 1144052852273938544) (lf 1810525) (lf 1810525)) (node (lf 7852564565) (lf 1044919782924828680) (lf 7852564565) (lf 7852564565))) (node (node (lf 51131384569883) (lf 1035935126880305176) (lf 7305793462074738245692) (lf 51131384569883)) (node (lf 139101174472877) (lf 954846691403137048) (lf 139101174472877) (lf 139101174472877)) (node (lf 6510321697) (lf 135805256138764) (lf 6510321697) (lf 6510321697)) (node (lf 139105067180221) (lf 122052099031052) (lf 139105067180221) (lf 139105067180221))) (node (node (lf 125906229436579) (lf 1116985075893731368) (lf 125906229436579) (lf 125906229436579)) (node (lf 1630279) (lf 900822190659158046) (lf 1630279) (lf 1630279)) (node (lf 9076843046387410583718) (lf 103358119960608) (lf 9076843046387410583718) (lf 9076843046387410583718)) (node (lf 141304224555201) (lf 1153043558988234764) (lf 141304224555201) (lf 141304224555201)))) (node (node (node (lf 1335443) (lf 3440961) (lf 1071941381091754010) (lf 1335443)) (node (lf 12953428137) (lf 1116998270033264704) (lf 12953428137) (lf 12953428137)) (node (lf 14832804037) (lf 1144024269400817728) (lf 14832804037) (lf 14832804037)) (node (lf 110621361578709332567638062) (lf 1062971565098647603) (lf 110621361578709332567638062) (lf 110621361578709332567638062))) (node (node (lf 954848893111255172) (lf 3441009) (lf 999907975236206624) (lf 954848893111255172)) (node (lf 4228358203) (lf 1117019164512288870) (lf 4228358203) (lf 4228358203)) (node (lf 123709890977949) (lf 12012748808) (lf 123709890977949) (lf 123709890977949)) (node (lf 974935) (lf 891802890870751240) (lf 974935) (lf 974935))) (node (node (lf 52229017165839) (lf 109964250284060) (lf 8560289152679581302844) (lf 52229017165839)) (node (lf 4228341791) (lf 900806797361922076) (lf 4228341791) (lf 4228341791)) (node (lf 15504007331) (lf 135800692178958) (lf 15504007331) (lf 15504007331)) (node (lf 9335178535360133824700) (lf 90162369658892) (lf 9335178535360133824700) (lf 9335178535360133824700))) (node (node (lf 11745435815) (lf 1008913530458210348) (lf 11745435815) (lf 11745435815)) (node (lf 745551) (lf 1026930677478359080) (lf 745551) (lf 745551)) (node (lf 13282196222757368004648) (lf 135805256138784) (lf 13282196222757368004648) (lf 13282196222757368004648)) (node (lf 3211529) (lf 1153006175592333326) (lf 3211529) (lf 3211529)))) (node (node (node (lf 1543577607) (lf 3162443) (lf 8117450182627737239578) (lf 1543577607)) (node (lf 93091568025198314593337380) (lf 13422690371) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 6510272597) (lf 123158725001312) (lf 6510272597) (lf 6510272597)) (node (lf 1657395039200723052) (lf 939622408) (lf 1657395039200723052) (lf 1657395039200723052))) (node (node (lf 14429642899) (lf 3187075) (lf 1071986461069115424) (lf 14429642899)) (node (lf 35738222026797) (lf 900806797093486616) (lf 35738222026797) (lf 35738222026797)) (node (lf 53332690001951) (lf 129754385448968) (lf 53332690001951) (lf 53332690001951)) (node (lf 1121531563521933496) (lf 999906875724562440) (lf 1121531563521933496) (lf 1121531563521933496))) (node (node (lf 18144022470681) (lf 837756401438113822) (lf 8707854102468317904964) (lf 18144022470681)) (node (lf 1581121) (lf 6641611578635998052380) (lf 1581121) (lf 1581121)) (node (lf 130307766132963) (lf 122053777408014) (lf 130307766132963) (lf 130307766132963)) (node (lf 9445881518900173848766) (lf 1062939679260966924) (lf 9445881518900173848766) (lf 9445881518900173848766))) (node (node (lf 10920940896786378440712) (lf 1026927929101942830) (lf 10920940896786378440712) (lf 10920940896786378440712)) (node (lf 1925315) (lf 9150395803058917769260) (lf 1925315) (lf 1925315)) (node (lf 1117020816129196200) (lf 1112496871106445348) (lf 1117020816129196200) (lf 1117020816129196200)) (node (lf 3326223) (lf 1044925280483049486) (lf 3326223) (lf 3326223)))) (node (node (node (lf 1188972293469052932) (lf 3293533) (lf 8781650062872800903194) (lf 1188972293469052932)) (node (lf 1515687) (lf 1008923977362178134) (lf 1515687) (lf 1515687)) (node (lf 6376104027) (lf 1008923971792142422) (lf 6376104027) (lf 6376104027)) (node (lf 2023603) (lf 103358119657480) (lf 2023603) (lf 2023603))) (node (node (lf 10404368998033204142098) (lf 711652313336627224) (lf 9445615761434799013924) (lf 10404368998033204142098)) (node (lf 68723570810925) (lf 8264925054926368129048) (lf 68723570810925) (lf 68723570810925)) (node (lf 140202699612319) (lf 12012748812) (lf 140202699612319) (lf 140202699612319)) (node (lf 2072701) (lf 1062971565098647560) (lf 2072701) (lf 2072701))) (node (node (lf 319523) (lf 774711504212951080) (lf 8781650087062056714310) (lf 319523)) (node (lf 1614019) (lf 8265096193911231774748) (lf 1614019) (lf 1614019)) (node (lf 9003074085041039229124) (lf 84665818152986) (lf 9003074085041039229124) (lf 9003074085041039229124)) (node (lf 70926889525345) (lf 1071964470836232204) (lf 70926889525345) (lf 70926889525345))) (node (node (lf 1342130966965370914) (lf 107214464221236) (lf 1342130966965370914) (lf 1342130966965370914)) (node (lf 6375989263) (lf 9298167914032467279916) (lf 6375989263) (lf 6375989263)) (node (lf 1126030764565946594) (lf 1044938475629772860) (lf 1126030764565946594) (lf 1126030764565946594)) (node (lf 3227941) (lf 1062957271447273486) (lf 3227941) (lf 3227941))))) (node (node (node (node (lf 1106053) (lf 3408183) (lf 1153049056546455566) (lf 1106053)) (node (lf 7449468943) (lf 1144021520219095098) (lf 7449468943) (lf 7449468943)) (node (lf 14430134419) (lf 9150593965840568942644) (lf 14430134419) (lf 14430134419)) (node (lf 1135037413930401964) (lf 1071965570347876403) (lf 1135037413930401964) (lf 1135037413930401964))) (node (node (lf 14161240211) (lf 3211625) (lf 1044938474622779424) (lf 14161240211)) (node (lf 8120639529) (lf 1035953267949748324) (lf 8120639529) (lf 8120639529)) (node (lf 68725718605853) (lf 3422650376) (lf 68725718605853) (lf 68725718605853)) (node (lf 16712114405) (lf 90162369658888) (lf 16712114405) (lf 16712114405))) (node (node (lf 51131384569869) (lf 1116999920173121560) (lf 8707746011679214305340) (lf 51131384569869)) (node (lf 139100905971869) (lf 9150548914451132366872) (lf 139100905971869) (lf 139100905971869)) (node (lf 141302345490653) (lf 130853897093132) (lf 141302345490653) (lf 141302345490653)) (node (lf 141304224719037) (lf 140746078404620) (lf 141304224719037) (lf 141304224719037))) (node (node (lf 125905424130181) (lf 878297596391964716) (lf 125905424130181) (lf 125905424130181)) (node (lf 98531217821735768159698950) (lf 1008916278297755678) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 62129454243941) (lf 107764152565792) (lf 62129454243941) (lf 62129454243941)) (node (lf 1157564759124213952) (lf 1071986461069115404) (lf 1157564759124213952) (lf 1157564759124213952)))) (node (node (node (lf 1089541) (lf 3178821) (lf 8191093043734633545754) (lf 1089541)) (node (lf 105564794618024) (lf 1144019867797536832) (lf 105564794618024) (lf 105564794618024)) (node (lf 1761367) (lf 9298167925027583557696) (lf 1761367) (lf 1761367)) (node (lf 140203773255855) (lf 1153043562411065438) (lf 140203773255855) (lf 140203773255855))) (node (node (lf 954862087519273092) (lf 3359091) (lf 1153030364848504864) (lf 954862087519273092)) (node (lf 8254873627) (lf 136352529055856) (lf 8254873627) (lf 8254873627)) (node (lf 139103322218701) (lf 135800692178952) (lf 139103322218701) (lf 139103322218701)) (node (lf 2023639) (lf 1062939679260966920) (lf 2023639) (lf 2023639))) (node (node (lf 52228882915343) (lf 1026906486276390940) (lf 8707908141265799938108) (lf 52228882915343)) (node (lf 8523341855) (lf 711654510547943452) (lf 8523341855) (lf 8523341855)) (node (lf 59930162520133) (lf 107756703342606) (lf 59930162520133) (lf 59930162520133)) (node (lf 115457138711704186634747966) (lf 120952453333004) (lf 115457138711704186634747966) (lf 115457138711704186634747966))) (node (node (lf 11745419399) (lf 94567329038380) (lf 11745419399) (lf 11745419399)) (node (lf 876635) (lf 1008898683024703528) (lf 876635) (lf 876635)) (node (lf 128108608659657) (lf 135805524607008) (lf 128108608659657) (lf 128108608659657)) (node (lf 3326217) (lf 108856349032462) (lf 3326217) (lf 3326217)))) (node (node (node (lf 2617368583) (lf 3293515) (lf 8781532969282489057306) (lf 2617368583)) (node (lf 12416622757) (lf 138551888470140) (lf 12416622757) (lf 12416622757)) (node (lf 6510272537) (lf 1117018065336205412) (lf 6510272537) (lf 6510272537)) (node (lf 1007733) (lf 103358119641096) (lf 1007733) (lf 1007733))) (node (node (lf 1253401) (lf 3416479) (lf 7305757420083579682852) (lf 1253401)) (node (lf 33539064504349) (lf 9150296712871999160344) (lf 33539064504349) (lf 33539064504349)) (node (lf 105785658228184424664186958) (lf 135805658841096) (lf 105785658228184424664186958) (lf 105785658228184424664186958)) (node (lf 8389615675) (lf 1153029265336860680) (lf 8389615675) (lf 8389615675))) (node (node (lf 53330676293663) (lf 963877533244899358) (lf 8781650085962545086532) (lf 53330676293663)) (node (lf 11806492703664705601592) (lf 810733702350274588) (lf 11806492703664705601592) (lf 11806492703664705601592)) (node (lf 130307497681061) (lf 127551335628814) (lf 130307497681061) (lf 130307497681061)) (node (lf 70927023841393) (lf 891816085010481164) (lf 70927023841393) (lf 70927023841393))) (node (node (lf 15637749925) (lf 1116999921649516590) (lf 15637749925) (lf 15637749925)) (node (lf 8634058124478226382986) (lf 9150422824656682041388) (lf 8634058124478226382986) (lf 8634058124478226382986)) (node (lf 7315742819) (lf 1044925280483172388) (lf 7315742819) (lf 7315742819)) (node (lf 3277083) (lf 882808885621522446) (lf 3277083) (lf 3277083)))) (node (node (node (lf 147337511141389) (lf 3244383) (lf 9445777885523826507802) (lf 147337511141389)) (node (lf 1466535) (lf 117660831318102) (lf 1466535) (lf 1466535)) (node (lf 6376087579) (lf 1117015860944175200) (lf 6376087579) (lf 6376087579)) (node (lf 1859795) (lf 122052099031048) (lf 1859795) (lf 1859795))) (node (node (lf 102815008792731) (lf 864774700667502616) (lf 9445624768634053771300) (lf 102815008792731)) (node (lf 95509714816837451367415836) (lf 8264979098121896673304) (lf 95509714816837451367415836) (lf 95509714816837451367415836)) (node (lf 9371954918371161194654) (lf 135800692178956) (lf 9371954918371161194654) (lf 9371954918371161194654)) (node (lf 70926889361469) (lf 1071984262045827080) (lf 70926889361469) (lf 70926889361469))) (node (node (lf 1017911383462019235) (lf 878304193193394216) (lf 8781650099156684619868) (lf 1017911383462019235)) (node (lf 1613893) (lf 9150593952646429409308) (lf 1613893) (lf 1613893)) (node (lf 9003074083391570215076) (lf 846761396367941658) (lf 9003074083391570215076) (lf 9003074083391570215076)) (node (lf 70926621089857) (lf 1044943972181000204) (lf 70926621089857) (lf 70926621089857))) (node (node (lf 7315234853) (lf 864793392365174842) (lf 7315234853) (lf 7315234853)) (node (lf 1958095) (lf 900825490267832366) (lf 1958095) (lf 1958095)) (node (lf 68727060930661) (lf 891820490371940420) (lf 68727060930661) (lf 68727060930661)) (node (lf 3408169) (lf 999907975236206606) (lf 3408169) (lf 3408169))))) (node (node (node (node (lf 1597573) (lf 3359035) (lf 738675003700281370) (lf 1597573)) (node (lf 16040583343) (lf 963877535526600768) (lf 16040583343) (lf 16040583343)) (node (lf 5704933445) (lf 8265006138411358617658) (lf 5704933445) (lf 5704933445)) (node (lf 69826572574823) (lf 1044956071842349148) (lf 69826572574823) (lf 69826572574823))) (node (node (lf 10537345157) (lf 3244397) (lf 891820483057057824) (lf 10537345157)) (node (lf 12416622745) (lf 1117018061242564708) (lf 12416622745) (lf 12416622745)) (node (lf 68725718556701) (lf 3422666760) (lf 68725718556701) (lf 68725718556701)) (node (lf 16980549845) (lf 120952453333000) (lf 16980549845) (lf 16980549845))) (node (node (lf 14832607389) (lf 878294296783290396) (lf 8707755018878469062716) (lf 14832607389)) (node (lf 9298023808194401697948) (lf 9298167903037351002136) (lf 9298023808194401697948) (lf 9298023808194401697948)) (node (lf 6913040483) (lf 84665818103822) (lf 6913040483) (lf 6913040483)) (node (lf 139104664527069) (lf 882790193923571724) (lf 139104664527069) (lf 139104664527069))) (node (node (lf 8412526040113757855906) (lf 878304193461829676) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 7896134315035445444742) (lf 1008893185466564638) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 62129454243881) (lf 135802974158880) (lf 62129454243881) (lf 62129454243881)) (node (lf 3227907) (lf 738675003700232206) (lf 3227907) (lf 3227907)))) (node (node (node (lf 2483134469) (lf 3293509) (lf 9445471640749164757018) (lf 2483134469)) (node (lf 417827) (lf 117661167083606) (lf 417827) (lf 417827)) (node (lf 122609976631495) (lf 1144019866925006912) (lf 122609976631495) (lf 122609976631495)) (node (lf 1144045712696787118) (lf 1112518865902731368) (lf 1144045712696787118) (lf 1144045712696787118))) (node (node (lf 5838675991) (lf 3539315) (lf 1071977664975962144) (lf 5838675991)) (node (lf 138001394393243) (lf 139651063988336) (lf 138001394393243) (lf 138001394393243)) (node (lf 8265136760400524181660) (lf 108856349188104) (lf 8265136760400524181660) (lf 8265136760400524181660)) (node (lf 8121032761) (lf 990895278289027080) (lf 8121032761) (lf 8121032761))) (node (node (lf 122606218076311) (lf 107212853608476) (lf 9445804925813288452156) (lf 122606218076311)) (node (lf 17114341567) (lf 756690506821730332) (lf 17114341567) (lf 17114341567)) (node (lf 59930430971941) (lf 108856349188110) (lf 59930430971941) (lf 59930430971941)) (node (lf 141304358887647) (lf 130849265942540) (lf 141304358887647) (lf 141304358887647))) (node (node (lf 1384489) (lf 1135001673426501676) (lf 1384489) (lf 1384489)) (node (lf 1794253) (lf 9150611973642008690728) (lf 1794253) (lf 1794253)) (node (lf 128108608430249) (lf 135805658841120) (lf 128108608430249) (lf 128108608430249)) (node (lf 3260685) (lf 129749620097038) (lf 3260685) (lf 3260685)))) (node (node (node (lf 13355901063) (lf 3211609) (lf 8781541976481743814682) (lf 13355901063)) (node (lf 16443154597) (lf 1008922874092453972) (lf 16443154597) (lf 16443154597)) (node (lf 8120868889) (lf 138551887888496) (lf 8120868889) (lf 8120868889)) (node (lf 111830139851395718072385586) (lf 122052099014664) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 3825410057) (lf 3383707) (lf 8781496945983028166692) (lf 3825410057)) (node (lf 68723570860061) (lf 9150341748868272947224) (lf 68723570860061) (lf 68723570860061)) (node (lf 123710025195735) (lf 140754065293320) (lf 123710025195735) (lf 123710025195735)) (node (lf 16980599003) (lf 1062958370958917640) (lf 16980599003) (lf 16980599003))) (node (node (lf 10625756950164884652056) (lf 1035914785042776094) (lf 9445777908613570691140) (lf 10625756950164884652056)) (node (lf 12953559225) (lf 9297996768450533867548) (lf 12953559225) (lf 12953559225)) (node (lf 130307766132901) (lf 135805524606990) (lf 130307766132901) (lf 130307766132901)) (node (lf 70927023808609) (lf 1062952873400696844) (lf 70927023808609) (lf 70927023808609))) (node (node (lf 3959808045) (lf 878307492533633076) (lf 3959808045) (lf 3959808045)) (node (lf 14832738501) (lf 1117002670294368300) (lf 14832738501) (lf 14832738501)) (node (lf 909419) (lf 1062947929356861476) (lf 909419) (lf 909419)) (node (lf 3490079) (lf 1044938474622779406) (lf 3490079) (lf 3490079)))) (node (node (node (lf 1216014782356905990) (lf 3514795) (lf 882795691481792544) (lf 1216014782356905990)) (node (lf 2023615) (lf 1026943869671735392) (lf 2023615) (lf 2023615)) (node (lf 16846135515) (lf 9372063005305799114848) (lf 16846135515) (lf 16846135515)) (node (lf 2007157) (lf 140746078404616) (lf 2007157) (lf 2007157))) (node (node (lf 8043618171440365453450) (lf 954870333587488792) (lf 8781641061171104284708) (lf 8043618171440365453450)) (node (lf 139101174472891) (lf 1008916277895102488) (lf 139101174472891) (lf 139101174472891)) (node (lf 1843297) (lf 108856349188108) (lf 1843297) (lf 1843297)) (node (lf 114852675792889672658419804) (lf 1153052355081388040) (lf 114852675792889672658419804) (lf 114852675792889672658419804))) (node (node (lf 55528357437477) (lf 954870334661230632) (lf 8707908159957497610334) (lf 55528357437477)) (node (lf 1459221259480481796) (lf 1035913683719208988) (lf 1459221259480481796) (lf 1459221259480481796)) (node (lf 108203214782563847118798886) (lf 999897533902471194) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (node (lf 141304359002361) (lf 999920069864292364) (lf 141304359002361) (lf 141304359002361))) (node (node (lf 33538124849165) (lf 963877535123947578) (lf 33538124849165) (lf 33538124849165)) (node (lf 1695945) (lf 9371981913024715604014) (lf 1695945) (lf 1695945)) (node (lf 13429788193594314408036) (lf 1112511166905303108) (lf 13429788193594314408036) (lf 13429788193594314408036)) (node (lf 3162411) (lf 1153030364848504846) (lf 3162411) (lf 3162411)))))))
set_option maxRecDepth 524288 in
private def p43652 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1adc35984f2a55b09dc33c858ca5570f041dd92a98b0a18f2953c0730f721eec46788d10fa61ebc077800900d11f5e01c80688e2f22a43eb470b8e161c5c33e52a5a53a01d2951c6fd040a045c30191a300ed4a86451886ea53f09241238034a53b468c301529b8b0a0e9c1d05299875e128a94bc04707be10bc1c4529583564622451c87b114513ee15380e089ef13ec1e384f6a5270f241e884f4a523033c22352458d660d14922474d8d661d32560c6d50d561d5c3118736858301c412282c094671a6405a4a2f946628bc560877115694a3e0b591a0a50b01fc91ac0670f8b1f1446787ac82934a140a4923515154a36026928b80ea4a263dd88d10f5e019a42cc859077149b615080ac85830d0c16046cd8d621b328ffc6b123fd249e3de80690f6323043d846d18d621b42178c2f1124e0b7449042f185be0bc44ce48ef87a60f2c27c88ef09e5491e468889ca3871ac48e14901a48e094247bc90511ee2402510c2ab238523de22a891491df01c419e80d3028505560aa8a2124da24120aac15511de23da0aac15b02a92c56016802b003200841e580cb16292af63aa876915792b16562875715690ae611e82b8a50f01c44b5c27104da050a46fc3250656253c549896a91bb237c46e5285829228ba941c477026e03ba940d27100e949fe3e3883991a220e293ec843113549ee8d487b8a4f30d9c939c04124e601ca8ffc5c723fd49de2088448a4eb0d9c03a927386fa49c63e18829108149be42388c10f91236e1f5805900ee46b403f4833906620d446d48119192204240fc8df103d23be0ab88eea4db054c0ad8958a4d701c479c8f19026e3c0a934c071060648a2933c10d1d0149960d8858ea4b7153c33e5241951e094291cc6b1055249028fec6b10b861b2a1a4c3490c7928ae8fe8a85156a1de451551fda47247f43ba8a20a3fb1ddc3bc8a84946f28dc8fe51bb839a09a48dd87f4946f496c51b4a93868a2a4a128c23b04a1498e35986db0e914986158894e957301c40148019015e02cc18b8120946728cc3b68769145528ce55c877714651fee45987faa4bf01c42758144952701c412286e7059128de51b87791525497641788c79192231a4a8c69d0e5505560aa8950a4b71d7c3b08a20a49b01c4122924ca4b31b6c3945257a0fa07e47974a8f901e23120a4c149151e1db451041498ed61de45194145828a09f40a4525582be494e3dd925191a21f8a0a6c34b0299493e350872a8f531ea4419524d86720b020a6c07101a60532449c8b31125492e3588697249209bc36548b78d621a6c15086ca8f571eac45b865ea493149c2c75247905a203e46b880ea48b1b9c3a648158f5620541345243905e1fe646487f8911b237c44652418d2a1b2a458c8b3116148fe36d867ca47b050c27a523b8db61c9c105872aa47328bc3bd8a8a829b13c40a65199848a466291bc2450d661b9c33e4999933205fc0be89e8933326c40c0899884c3090c13051998dce466291ac773158148ce44688df0fe948c60fe85db0c0548be36d874aa45b39540fe8eb6a4572b9c58d85f916311cc624080fa8e5b1cc4331872ca453091437082c6a44f1ac434b8b16a44b19c42b85223848a0b0290cc6b12431260e34f872e92fb260c4c7845b12f94886193921f86b2487613491bb105547be35891ee8af31ad40da852f0b1915ce2b986650af1486e006800108de045c8dac3b900f246d4427521985521a643675217987231ec3bb8c7ea42b0a9c070828103b9484e136827b03b9484661d8c8b0eb63232907c6a30add48365ec876117e1482e3c4833f0e9922661b1835d050d1e963d28898a41347948f39207913e20ee460883aa40b0a94368480b97721ac440552039072234442f480b95b647c45dc421b843609a440588c910310e861b883a0a4031ac48ffc2a90da147f65628a8b0ece28ba44bc5b3113a234444b51fb8cc619cc21a51f9854e47de06580e0a3eb1cfc28c863f07a213ca8f9c1b10b212c5e15486ce962b031c06284f507a600d2588cb1516222c5c2278b1ca3e30aac36851ef85561b3a58acb0b162a11445864b0b88aa116c58551ed8d2e1b228f5c0d309e20d2c22386730e9947a646787fea3cf0d9c29e803d06fd1e8603a87bd0f4220ec1bf51e58a7a18028f1c29b06c947863df91df915221b28eec3670a920dfa8edc3670a92010c1bf51d98076071c03448078f4a201a8ebc3dd006600ac1fb85e507ad4756021836706fe06248e9c83f0fe321ec3f851d1890619f28e7c5e50c2920064688800a39b02048d2d1a51001472e24383d6a34300fc8d08074a3931bf430251c787ee18f28e2c05300d1470e34a86cc8927124c30251c191ae22e2421c8cf108546fe3f691bd91a21eba8ddc8df102946e601980250b0a0e828dbc7ff236b233c3dc51b380b202025edc57d17b5466e1a586db233546c61048614a35f0ec40f451ad8f7246ae46787c4a353233c3e951a78faa469646887c6a347228c43d87c0a343061c8cfc7bd0fdf23043f7519d89321a2c381519b8d6613ac3c0874ca3330d141644197868a1b9c162418d831a065c01a51978546038231ac6b30c6a32260dc85929787465c64485a51785465e2cb859b178946560d8858ca327165c28f854ca323032c223518f83b6074c143518d80be0e8a8c5c289059a0d5a8c4c51f0afd) (q (ReplayFast.packedGroup 6 0xe5431693859156212a9c1c04d00cd4e0604780faa6ff00e4039536387be011c217838ca65301041be530988762b12972c5db102d4b7e1d39296a5b7013403f45818aa6160429952c9809a4af610b8080a53701340405295811e02ba941c4f923eb1b9c1a282c2a31704dc9419189801201fa585c58507412b1602c8392957b01343dc91ab0101239e040800b03d1235e01c936291ab091499448d187fa4b92467c0c701c123261b3930891830ff48fa47a186ce1e8245fc5ed259122f61fe92de91772af456248b98d5a4a52459c461161522a635691888aff1ab42bf437d86ce0df21c0c36707010dee1b3837a86ff0d9c1bf46c18d521b0239cc6ab0e711cde3558736872f0da41cb439186d20e421cac3690729093e11d824e84a708ec129439386d20e4a445c3252315222612292da910f0fec94d483587fa4af23fec8350ff9215646488548fa323243e848299192222200ac8290029202641488088fe720a43f947db90521f6a3e7c8290f9d206e468881a8fdb23443f648839166222a440c8d71171022e46b808a90f7235c46a487391ae221a292c87b0a49218e43d88e6904f21ec41348619152218a3cfc8c10f3d216e4608860908f23044234851919e2142207c8cf081d205e46788168f3b233c3ce4857919e21ca32fc8bf0cbd215645d865e90a722f432f452591061492428c8810a49103e42d840e877321541dc484f90a60ee240dc8510771206642b83b8902f213c1dc4269903609a23e8c81904d11e9e40b826881171f4404540158f4e00523d1c7a300291e7e3cf80148f3b1e7400a537780e205128d9c3eb236528863588a2095830cd456052658d6a4992948c417252148be359922ea3fb0aa48fe524b8b6a492a924c6b52491482e359920a8e6301c439851eb8d6647aa8f8c6b123e147b635891eca40b1ac49024b178d622c5a8f9c6b523e503f603880fc81f301c407c40ff80e203fa080c07102010e8e1b883a2873b0dc41ce518d86e246323a4c6b30e910b2612282c8858f091416347518d661d423a5c6b30e9503ee03880fa88330dcc20c46cf8d621b3a365c6b10d951b2635886c887130dbc1c4474f8d661d3a2c7c6b50b1d322635a8c888b271ad42c9458b8d6a162a8cac6b52329163635a858c8b231ad42c8439f86e20e7a299c3750a650e1e1b78386871b0dbc1c6438b86de0e2a0bbc24702ed46e61fd91b8a3231adc8c844458d6e1112226c6b70899111e35b844688971adc22552ad86de4dda337c66f2559237e19488dea44f170c913537d883612fa43cc8a910f14dee41c87aea6f3075c0d0537780920f7c216856d07194dd61fd83d6a6e71cd4646534d88fe4d329b8c53503414dbe21d83b9072621444688844915721ec455536d8aa2158433e536b8e6a18ba3ddc8d10f754da602281a0817f01641b487af0f8e2114033806900fe02041c980bf066606a49b147a18082080c2a487a08f771eec9b3c1fd00e94d9646887bb26c14d8e3eb8067052a46ea2d5c57d0b554d860fe8078a46748cc0e6535fa40e18029aec45300cd4a5e1b792968f6f20a43db535b8d3a1ca29acd0b307ce43129abc3af26ab1bf4252535380a61f5a9a8c0dd0a1e05928e0c0532649069e134865f2382205a0cfc1a7003a067a9a7c69d0e5d4d3623e867ca697003c079534980821e829a3d2e70c711f6640387d8903b09a441a881ca5bb1e5c96e8798a61703c43eac8d10fa91f9e98587e6a4a300bc0594869a4a221a2436d30b10d94d16214867ca6870dbc1ec8388a683410c7988f1d02123d62821d341020a044c8215341a1260434810533f8f5e4cf646887baa6770dcc1eb533986de01241c55337a2221bcc88d5335a64e01ca95ac0712569065e1228196a667288c51c875f14614cc643688a910794cbe23d84bea65b1174253532b8dca1d32977c6fd0c054a9e01c92a68fff4bbc3ff5329a5b6130a162c24506860b12993c7bb11a21ebc992c0dd00cd4c8e9918111020e04547915323a646045c0878f18a6473cdc0859026a6434b0c27b531f8562307a98ec51109494c6e12282c4a63319f4973837507ad4c5e00281e8912323244485315882219f2989c0dd00c922e645c865ea6234c44079487f804a06823efc87f0fbd4c4600781eca61f00140f6530d820e4b32985c8a90f654c26020853d0f414c1e20d93058a1e128a981c0dd00d94c0609492ff8a124bc606e815e80df0f7c978406d80de000403652fd87b20eac20452fb884249e2978c36f25e212f297cc42d084e4b9a979c36f25e54bde0639196a5eb1efc9638164a5e7011c1c652f1885a109c975444989e61adc0698448a5df233c41b42c3848a0b0a3e9c7d3119e1f82976c2ab050d1fa641487e8a5d74b9c1eb52778d6e49da974d2230dd94b9e2f685eb0cf94b9623d92bd24b213e28dec50d094122768de889ca5c700c41eb52e181ae02ba96fc73f0c7d4b7634a872ea5b71b8416152d986ea19f296bd2d10c05208e4688822a5ab140c25252d3885e02ba968d1e911354b3e10881e8904b22a441252cd85620bd23e1c8290f854b2e0858076a5931cec31f52c791521f9a962c8d110d14b0e35b8448a583477c25252bf88f613e295ec47b0e7e145c27c52bb8d3e1ca295cc11509494ade038808f0e614ad6047848701f54ace01c8074a5631adc35984fca55f) (ReplayFast.packedGroup 6 0x145c9e6539788664e5aaa1c0392a83044c039553f8f6247029e6c3fd27994f269e487aca61f043423a84a281cf200499e85db03fa206c03b807501ce4c3aa9ec3b923be1282a0cc55f283154ee35885caa8a3186c30a86dd28a154e63cf87bca9a34ee423794d0aa6f1f7c09d442d8bd2179c2169535884e19f2a99c12700fd1fce3f988a4aa634e242ea94fa8117022c3d344f78e7e13da947c1f5251d54be0e381f5234154b638c84bca93315aca4c552b8f821ee43f88843072a167c2cb8186aa5305ac0c35527a85e4b9aa92c0392a4718048d18074a5d70dc4975552187f20e82a8fd1ab010554768d594fcaa37121c0a55519807a4e6aa8bc7cf10b1545601e83eb25b649fc1bf54f18d4a53c2a88c1c72a21544e0468286a9f3205ca7c5511807614fca34950fa37e061aa86c03b2761542e21d84d8a3a7474c0c3409d806a02740d25509807a1084982933106f950d61f49434aa0f1edc03455058a4e19f2a81c4850906534a9d5d3ab0c0154060218549070153f602c94fca9ff0fc403f54fd87d601faa7dc847109d53e64339304a5c300f41be92e100cd53de8ef9304a5c3106c97054f58a1204bc1f780590876136443e94f38f9e51e2a78c19904c1520606e9480a9df176c40d54ed89b210dc1cf52eb87f64baaa75c5db03d153a607f946d01f5539e1be933127d1539637985110951538e14686c0a9c3085c8d954df802a21041bf43458dce0d143a554dd82464b6aa6dc34301fd536643d8700a43b48741ab54d78fce057a9e0c21727815356245848929a715542b3867ca9a3477c1dc54cfa7d251e43e78870a99b4e7c8d291b2a997048c04154c991561f32a63c12725b552060269480a98b15940d1530588424c12a61c1b50a5e05daa60c46d094552fe0919380a97b034c225520386fa480c23253a988ea527428291a9275152ee2b49452a97311dca5bc3ed102d52d608284770252136443a88770faa211c0778009072552cea2a8078a96310a4a2954af88a6057a20bc41725854fa628293e8a95b046c04780fea95752948e053b1a382014c1f3843b276152a61eb80ff0dd20b0aa53c47b097952963d7933d26fd11062208418a9470244a50c43f0831063e0c78034a93f06fc2e8549d825211dc077549b8bbe07a2a35c3e128d54e261f49388a93308240cf5497a8a60f5a919c1ab246622e2a4ac2090341524e8fa84fc8fa711d409380ef0fa6057aa48c04d264d4f1e23a8127278e03baa47c36928b5523640a87f5039d522e97391caa913176c0fe81ed236e01daa43d33f238152168d28082a8c30dc4a305483824601faa40c12f0a1251e4a3fc15f258e1f2aa3ec7ad235651e294ac11b252951ee0308286a8f30fbc097807ea8ef0d0c161547580b20fac093810528e701fc8d68072a8e30f8c38f8431098951be2f291cb80e2472aa36c343111151ae2b591b0a8d3071c8e2546781ba4e0aa32d45500e523260fe88c896170fec58542b78a06128215ac2b5056e069aa31c5850b9951862f29374a8bf1c648e154318d3650c2a2ec43b28b1516e2109272831701c404780ad031600d2a2cc3e90afa0e42a2bc07528ab49c41bf54538bd251462f3867ca6e71af49b9544f815a02bca26c6a704c1512e30b83d70dde11b42535449872a08442bd863ca88f211c435544588760e4aa21c1f5273f177c0b5939ea8831ef43d89352a87f4d3433e85e907ad50f62ae9362a877206c43a543986de0f841eb543787d215f41ca8845286b177c40d5433808e0e2aa15c3e128554aa62f283fb255150461f79410a8630a84366542f81221062a16c02f034150ae2b59338816f0e5493791b2816302dc00d80b0a8534cfc3eb542783ea01d2a12c1f100e9508e01c81c727c64dec3eb542183ea4acaa0fc4890cf9507699f8074a8370f8c308933b8e3e1c349a6933b0cf9506610481d7282f01140d0802f015d50561a08888a36317948d85413a67e4acaa08c13700fd503e0fa92b30f7250368d592c8a81715ac9b15409a67a01e2a03c3e3280b1c6430848e78f821ee440391ab11cd500e3e3933d00ed105620a84ed088d50063778610a7ff1ee403c53fd809215ac1c653fb8f361e6436d8750a7f30d143738750a4b7156c92d53f78a4e16328d7d1af25354fd63bf872aa5930fc496453f387760f2430a53f1a36e07a23f7c7ef0f7a01e29f7c411088d4fb69c58866a7d711d407953e988de128a9dcc46f27714f9e3e18072a7cb210c41b53e38a860dfa9f0c17f06fd4f7e2af8614a6e30dfc0b39370a7bb13649edc87910914f66422933d00e54f5e34f872aa7ab210c3d653d387c2157430a53d18a9205ac30292d103d14f3e41d837ca79b1cfc27942c58dd60b129e5c0cd01a200d29e4d1ab00fd4f1e38b87cb00fd4f1620d837ca7871bbc30253c1810a4efe8d281e8a77b05ac0f453bb8b0a0e729dcc5010945472e1fe91caa76f1a8c2b853b5a6f60dfa9d9c29f04c14ec63d693af90860e4a9d6c46510b621aa9d5c81711354ea643384a28b0305d42c053a7870602ca9d2c881111d4e8e2d28068a743197c0e2881ca73f085c0f4539d80824e6e210837ca73305cc01a5397885619f29cac3b709494e4e2ac856d0cf94e4634b85b50a4e15c29c5d1a908ea4e2c077538f8836128a9c6d1a908ea03cc9c5c011102d4e262be8394a70f))) (q (ReplayFast.packedGroup 6 0x2e369c18ea496e3035c08183551e7a0104abf87bd0f622dbe75293831f7d0b5e081909926c6046c88b8f5f209255fc3df92c702be049c7f042c5818a0934350871f0d3e1c5439180b107b612fc23d8481058a426489890490a162dbc0828f5e858b1a8434a866316e20b145c682d705da302c119956d179a0b6c60242ed8eee305216bc66305c60b5c1768b95183e032498d4b95846655b45ea4b8d982e0b8c1768c3504662fb2162c6a10d2a198c5c682c5172a30343bd8c1a972b08ccab68bcf05b6301a162c2e305ae0bb416282332ada2f5a162cc23058a49145ca8c4302a213448624b8d8d42198c3bc875f0eea2e3416b8c03187e49146104c03854655b419f8c26971b2e34151833f18392e366079561248a0d2c6018b8d01ca05448164b7196de144c28390c496c32d841198b4896df1a7c34a866716ee2dbc8c8845116e14b8e0be90eaa5170cfc1515137839a552c12940c58d421a7c25c80c5016130b61b89374818b101c0624c2b820a55fa614c3fb2775031606286670d2a1c8c34e871f049a4a2c6148355226d30a639187150d2a1a7c06482a30cce30b46148451185614548c842a385460d92966c0cb2585032613e826d01c1031634a87230e2a1a7434f871f0d4212e425680d70cc606fc15384fb23f209f406380c9018a0d9407d80b52636011490a82310b9215ec96695a125c651dc28a9358ab4310041cf52cd9d8a4b34731547780a60e549ea806ca6b30facad052e3a23e3de4966c1f916854a2e06b8ea50a2a101c20090c523224a2c0df84fb00da03243d6839f108642cc9ac80532889463627d91f923194a2e2e88baf219144de2e88baf226d43460bf818105f141e697180fe849b1c8c38a869d0e3e1a84ae7824d01ae44f47cc90d102223bf401c95d100f21ef43d893832035392e0268039251539261ef838c849b1a8434f824d01612bce07f947701f5093638f871521a2573c391913d0d421a7434a86ef020612e4aef910d26c6046c8b18f9920f2010cae880790f821ee43de882723521ec441d8af3259a09340218e491c960b341a88efd27c64c94004804f00a25754076881502ae230ca718b1c95e74d8c8b18efd06ce49ccaea8af308b62bc2aefd5cf0d421a7c34e95dd808a02ccaedc02f034557460f881ff033e4432ae7c71f0e2a1a8434f869d2ba2573aaecc4372baf0fac56255cf9dfa4d8c8b1803d2bae1ebc99e95ceabaf5754ae655cf8162040cae755d581ba4342ae8c7230e3e1c5434e95d126c6458aae8d13d2ba23e6408890d0aba704dc96d55d19dfa00f406b95cd0f5e4cf4ae7c0731f3157360df806cab9707fc03c55c98e4a1c8c2b755c7823e02c2ae2c4b30d3e1c9aae1c4eb06961d3aae0d5c11f8e3f3c29e8fd0ab8357042a18549202557067f7853f1fd954869619521088d316e2238b1097934e4c5a3c04907190b9e17382ed05b6300a5a1cbc917962d0c1668b4697972f2416882d717952ec662d8bb50b3a2ec2adfc2092ac54f2602693c900d12e3e09b82b1171d2f460fc81fb1e512f265a28bc905c62f42adec1f903e63d3aaddc0c9018a00d2adcc03d00cd56de0208074a46b013491a8080ab6b00f401d8dccab67152429f8f6aa31746a48d583ef231556c602680591cb551960209464ab5f033c01a55ad8b0e0e8a32ec8dd0d560cd4abc865d1029538e34394e296ff16845bf48d3903e234a62dc5a90b3e316a93ac04124e956ae1e883c72b531ad43598638ab4f013403455a580be0e82ad1c045015931c61e683d304f2018c94f4c6d8b761b3a634c53d0a7e3732588cb111166319e633845708a631b2633cc6908ba31c2459c45f1166116463355138b6e492262ac045016202bc1219512975f2ebcad18c550b4e3172ad1c5a50b52315a5d7cbb3176a168c5d755a187ce4032acfc3f70811566eacd83d921d1566e1ed90fb0842566aacec2f705ea0a24129559b9e9a0f6c87d9087022649e2accc12309e953dea7b87beab2f478425144c780b20e52260c4c1077e131aacac0412a81564e963815eab23477c254558f8e6a136a94ed29d00f1563699884a6ab17085c884558986fa4cc425155878072013494d807f0fae019c19980bd0352235aac2c5db03d9560e0298392ab030434abfc04100e555f63a7874904da490e33186cc8c37171c58b46138c260f0430d520b8db6139490546df890e03f20d9c035253e06cc1434359a4860d6236ec6dd0dbe0f5aabdc2ab01c155e619a8736aaef005c01281a4aaeb0dbc1ef83d6aae71e643cb8695162d548e01f853f2a454d261b39348aae31b6c3c08726aadf1b6415c556d86724c6aab5c30906c955a636a8736aacf428437990a6aacb432486686f32175314e6298bb5176216645d74c53aaca169c2d08c52aacb316c2cd8c56aac7179430b55618db61d32aa6c3dd08114b5623792d4aa2f04dc23b951700fd47763de933d10764774aa6837eaabf11ec1fe83d6aabb00fc1018074aab70004039555980ea002ca145557840614fc8d0553186d254c22d6c5ad0f4a212aaaac41928a1554e37784bcaaa30f2494984f306961d2aaa7c16f035a07a23fbc17102de1fdaaa6c0530f5e21140338069072a0a54919554b8ff6204aaa4d4a929b7536c9c047f7839a1fdc2a6487387a218523fbc8730fed551e2fc837ea4bb1b0492e8356aa8b) (q (ReplayFast.packedGroup 6 0x17ec38287010846497e0558a6291d7497c9bb962d154d1b66ab786d9057107960f28a7f0f47101c52247038112006401581a1136208ac0ef89cc8db32a9c36b878115450796522963d2c7e171c54f40899536598c36c96612cca20bc3fc8089041e05e4b198231044e261c4e6828f035259b40e68a9f0b2a5872044d6630db25984b32882b103e0c944178811118e1fe4b378aa30dae0ae4416887b047a1d4c1188227130e273414781a903ca59c454f878514fe4674531869901121654b0b8655acd627a2044c7f9102207c447581cd039e00ec38186550d1a1f44176818901121fc43d147038e06127449b831304a227a2b38c6810b521b02b37c7530efe2a7c149966d062a27a4a7185a90462261ab36c20f02f208c41138987139a16a4b33c1a90399598616982cd05a22a8c4f489370f021dfc0508a7f2cc22a7ab32c3250ea659a236cc3250ea62a9c36c88e50f52599449b82d12cd1599619287532cce29fcb328aa305a659a2b35c68d04a159a61188357051e261ab32c31909725992b33c34f2cc613fc3cb8319041e5994b1984bb0142298c22e89088db31b6411389ccacc701c41ea83c30c221c6c9148a050e32598c512966580e2048449b82d12681598e1ea83c304661852b30c4611211597e4198700acbb01c491182c704da198c367565b8d0e093ab2cc29b2caf1a8413056558f1a0a948e156539212117c5315287a50e233ab21c02b00320694797802b003226c40d29642aca3077c4d847058bf61dc4382564f9e6207f484c564d903e0ae2b25cfb305623e72b24c0c70285591e0fa964583ee3cf2b21c1fd2111590634a86c88db3188c3b286d92af1582e038960aac7f58f454f869b162d58f622d846114c6029c484563b868218fab1cc02b003258dea189201034558d634a923aac6700ac00c81a50462068ab18c71d063958be038830724514d2e8f491a903d6079c1db934aac5b1324b13548587e252149cf55e587e257928cfc075233e0622b15d53900e953ce23a94f324f601da969c01900524b4ab14c2810441589e36c8738ac4b01c418b84b90241529601c804d294a01a2b11c53528c9588601c9408ac3f0ea4585561d8d36585ab08d61101dd586e19e8364a35f1ee48d587c1100e46bab0cd37702a90d6614783590399585e15086ceac2b0a8434d8260ac270fac40c482582160ac403c82f7104a1efab08c3af00fd583e38d8616ac1b23743fa560b8682488ab04c7250c2d581e41d884eac0b0dc41b992ccac071dfc8e156018d3247baaffc05924de4e22ae8d5d109b121f63e7887caa1711bca8555fd822601daafdc7230cf957de23d83f52bed0bb602782ecabf3130c25f83d70e461c4421492d8abef145427c55d387de574aafac67d25ce0dd4aaf55f38f624c0aaf2d5e5010157c68d594e0abdf01649c4538d8562177c9c655ed879e00d202ac055025601faaf5c4b3016957a67b681f9222d579e42687cf29c121fe00b887eabcb1f34455862eabc700942bc83a0a8d300eca3455e187d230c2aefc18121d55756293858aaba321f43e7807eab9f4f5403555bd88ea049c0785599807e509aacbc7ad257b46ac95e51c580a647149ea9388aadb201c0f6554f824e05843f187e10faa46ac041807d075e0024077552d84b20672a79c10d01dd53b68f08076a95715a42ab867c90e70efc439547b87e60eb2a3bc6fd0baa4a72a24c12f279141e6038848b057e41e2562c3eb1589508e1d4840909ca30a299cc3d926714f9e2f283e32abe4cac1eb481980b246ac421944901011c5e0d0819f02ea096c33e43b98bb607ec15883b910321c5c40380f3001e56129ddd30900b253cc426537580a610ec9ee8392a6b311d408480eea6630454282846f26a94c6e0888078a4a30f641d28386a41b11bc42b91ab0a0a51e4097804b29d92b1642191ab00b22b1403f84372b314646aa788a8a26f0134a114c3180a60e52613c5550ace4d3425e4c2382064df2610c8410f6e01b260fc039022652aa60ec37d2662128260dc1132a11305e2af8612982b0f641d28388981f1294606d3e710e12bf606e8afc980f0f74602c5190811300eacb807897cb21ac5ebc83b06f52f5693d807286bf0d7c11b4bcf8e36184a5c6c47b0a2e54b25b8c11316df565c03b4b1980be51ea577c0c709e92b6e23d83f909e50b16085918a818b093438f80c5058a144c79e42c58d3a1c7c12680c5058a144c9b190a685db014440a42c5858a040cabf87bd0f62010438f824d018a144c7df927908ba2e3216bc3e907250316162871f0d3a1c8c06282d72132037476240c58d2a1c8c34e869f0e3e1a8412680c5058a2dbc176867f15b62bbc1198c3508be30c2577c6950e461a7434f871f0d42093406282c516de19fc56d8aef15e256f257dc02f003a02ca578c04524a20692577cbed08be2f92176c10306aa4d8c08d90a71e7a0bb40fc8aee85db0bb4a324aef869e2f345f6920d059a065c5ea42ed846257748448aef03020bb460b4aef97721ddc5db4adb96322c745788adb15f61ddc58d4adb851a08cc116823515ce2bbc56d817d0352169c89b4b6f96de035c9b18f6d02060b5c853835502ca1f8c99e807300723b4a5b7c0d705ae040c5b88b6f02ca1f8c3f2933d0f6255fc7318f13172b00f4a334b6f82063cf4abf87bd0f623cf402080d716dd) (ReplayFast.packedGroup 6 0x20ec8f3913b0f6214d42a490e101ba47040369123037e0ea40cf8a71a8621742126d13f03e2093489d83dd151e446c7b1803d1bea37cc0fa90e127be075c2af8a7107920f541e783d1033e184c3e386a1267a51440398103020a41340489548aa5f4e04a22c343295144fe547911b007a51147b14a9b88de1292538d52f227d093689f8a8f22363d8c01e824d00ea555c3dc424daade14d4547911b1ec651f4870913f0bbe0f742f883671bea37cc0f886131fca013454d83f114e24b2412691350f8e1f24a28951710721ec40228091209a55e608d92e0aae3044c97d556f951e446c89f803d06fe20dcaabd1ab2a5f4b247f2547d82d6150ca97543787ae4b661b992d8a27f44fca3e913d0bca0f74547911b1ec600f4a1b884106fe14d430a81f1288950de3db9436aa0f57cc3de547d951e446c7b1803d03fa511603a87bd0f6250de7f28a8f172a446aa1ac8410f6e47029fec04d28fa4c929ccc6990d914ddeb0987ac951f2a3c89183a51ec63f9494b8a9a951f3d8c01c909d1fca2a3c9d891348acb0eac2b293389333071c4cc534186d211bc1f38816a4d318f431d834b0bda13ac3a6525f87c24bca92ec053106149361d5954ca4170f841d5855d0715474e0298369286d4676a1a8844a30f014c3dc8843106144361f7920c954f0f849fe4a8f9ec629c654d8a8f0f5e20e499e847b0a2a0f6c01c8073020612fc20d842f14e12a8e8e9837e953f04bc1f7850508de574254dd09d225a550c3de87b1151d2a5e0478100951f427453fc03928cd29c6994911a94c70fbc03f4a45aa0e2102512c515081128161d5929693d30164a9849cd88de52da4d8c5d50c8618024ccc16b2aad261e20d895d808e0e2249bc3ab2865242629a93628c830c1ca0a463b8c820f2431d48ebacb62a3ca7148e5811e03e246fc37100c24e62418c3e7288918de319863707ad207e34486d70bee1c023fcc0710f474c8c9a04705835a1884454470385d217f438046558d06169c1a0c2970d810b063e0807483cb46dca75408987aa0f0c0158019079602240f289b105822a7c32a8987046a08ac5128a9b0c2a27343bb81df0e0628141a08a93034a2a9c31f92690c462a8c2fd91868db309640d2465583ca26c404483d50786195436c86150e0707d40fb8f988db319540f28019005606fc0d089b101120f541e18615068119560f283d50786185454d82c1153e02243bb87690eea1d745128aa314fe2a9c90586db14e257142288a62858307944d8808907aa0f0c01580192862069454d861505822a8cb2a869523862894154898713320d043b2877b154e29fc54986db2ae21ca425c831a868344340fe8f5285830f0c1ea81e50c2a2a6c4d88089079617ec1608341130e08d411585bd144a273454b863d0ee218848c34341858216540f289b1153617ec044943113d21a3417783c307aa18540158019034a0a2c4cc824f221a204c3b887fb144a073411681a913990b060f289b1153617ec1e183d50c2a00ac00c8089286206949009205130e28944cc8771221907960448233144a0794551962f140a0b0416682d113d224dca1880a10156594c54f42c18466289411389cd064e08c44c3828f153602241a082c1153e16a43bb83570caa20bc2f887f92cd90b061a081e5154608cc5128231130e0a3c54d8227139a022401580190d2a50c436481a30b2a083c2f886550eca0b045534655864e0d5c7f28831042e22c4325434183ca2a8c1198a25044e27341938a9b0462261c044801900520c5418c89e906822a7c51080ac86830a3c2d486870eee4972160c08907aa0f2c34a91c30d9209b4917863d0b7629120f2c233144a089c4e683270462261c1478a9b01121dc40f28357105e20444639671153e50c432a41e587aa0f0c3778611046628941188987051e2a6c11389cd01120b2c16982e5140a27a45499431154e2a7c560960d2cd902263a99663011228145498aa703ca58bc55182310466089c4c38a25139a2a6c3ca828f03520cac56088e111ca1fe43d496690596083cb2e81790b2a07320f2c089140a07949268a251362582c4e6807124522a8c17482c111be2a4c5538753068227a41448357153620ac46e8ac086830224502807103ca0b1c331922304da49344d8802b00321b640d0826083cb26c40448a0515262a9c3a982cb06c2289419581e524d22a8c36c8987051e0d5c41588dd2ad2187438183411536088430f81b9152d1c0e0f28361136208dc36cc089140a49a45518a93154e598c1ea83cb04562a6c31f8795139a17ec34d96170c463e5c0eb81f5221507960448a0515262a9c1b08a2506560b2c3a989e905120d5c417882b102223740f2822b1536273431195790cae09420f2ca2515262a9c195875313d20a241ab882f102201c44c38999049e1a3455186e105920d0411b4089811228941198089144a594411689cc81131e8c0448a7e829b1a6430d4089829a0224b3181e502ae056c4ae9287121107964d896472c85053604489b1059e0c94b31875300e21c0c0f28987051e0d5c415882d103e237443d86d914fe1c144ae93770992589c553814d069629c40a18457162a2422382ca7f02ae0b3c038964f0e0a24dc0728f19205a080c80f470594fe0b3c3a9831715461b5c8ce925e8db30b3c19287530db223ac4ae80e5126e589455186d71536)))) (q (q (ReplayFast.packedGroup 6 0x52daa00c053271134c623b812901e134ae1218245064132fe124824501fd033606680c72b450b06841810d203d01ee0d7807b041634c465f807b07ba06bc1048d2b041634c40f8823d047e08ec020807905821f0429a8807104e07b417b85d3280137ae20d8b6e9b0b0464a5f4d1f811e046468f4d77811e347e02282590169334e245941e8fdf0f4426142c180821fba0d7c07b035e34c416083dd0c2a14d4a328cbf8222348a160c0410ba607e41608dc899271af423541af80f606bc6a980411bd634ac1ee8cbf0a6a15a41bf946510821f0c691810300f6324c11c9595020a351468f8725194e1204a5884c4997f0f7403d81af1aa637ac6958c93047221cc30986150e421c94a298d4519a6347c04b811904b203ec0cf95a3169f031c27d41af80f601040d785350abe35dc69541af80f60f746c28cbf192608e411d88730c26185439087250e36514c6a28cd31a3e025c08c80ff05760c0c91781af169e044c69141af844209bc0d7960d8372470c2e54d8587ba473c03d823f047614d42af8d851a55582e00f8033033958263528260abe7198c3388574aa771adc069828681ef0c7407b832296b71c6cab04b578d6a54ea5a7cb5b16ae188c5a7536b87da4daaae8c69d0ae9545e08b94649547010c55149e987d227a2412c1f910494e36087938ca8ef0814a3b542387e6508aa79c3ef2a2d4f1e08493c6831701140c553d183ee4f423e9c1090fa552d61f394b48e071a243815485842e5212a24c10d29e54dd61f39374a7770fac9dd4bcb87de5122173c2e71795548e1019522a75304249d455bd807a4c92475c28d11d556e608495bcab5b47b4b1c55818ed259c2984c3eb26114c6e01c931aa597081496548b381ae22ca638c27718e155ae14d956aaaf70d1c0a553e380864f8aaa4c03b27c54f7e10493de8a4b0db4292485186da2142207c36b081d38ce2988e32a9ef0cf415147058b2e1c12263c3eb098d301e1fa8c06a9bf0fecad64c6d8d3231b29e2c0cb2af522e62cd88b8a6bf4d7c1bf5291861659628fec78b1441358606592768b0317ac2c04d158d6e4a42661c69723f932fe00a8d608f3f0f2430b407b80f6082c68a80410f3e14d49e28367048208fc65f8cc28f3f3454020836707ba473c00a83f1278a330c10b804d0f3d37ae2a18deaa78b537c2f2801507a2174c03d872507c6010411e823f042e07bc401880710761f04abf8103278a1312a6fc07b234f1c941f1820b0c2d467e12c819e9c2f177c0f64deb808235de11f823b03ea467a65fc04d29bd03d68d380f4994f0f8cb04407b9bd635dc70b83e300f601041b38241047e07e403a87c10f72201c3ce8dc92a9201342e98015194e53dc65f556f86e20f5aaa4c5df1b9153de038848118591e7e120823f0f3e1f2404054cb8f82177cab64deb9aee01041b38241047e01646f54e179a2a01041b38241047e330c0268deb8f3a1ee40fc80749bd350c42e54dc9847a08fc0fc81ec9aef01ec68a80411bd635dc1f180710902385c0f882091b92532c6f49461002a0b04a2154cb9c2e07c411f804106ce0904aa44e179a2a37ac03d8d77090201c41f18041047a08fc70b8de928c200541f885df042e07bc40387cd0236532c9c04e1787c60d9c120823f00b21e7c4018e170a6a53da70bc23d047e18548e785d31c2e0052a9cc0c7029553de1b38241047e0164a6f407baa720d9c120823d047e0d24abf87c10f72201c8d480ed01e601eca7b5539820a042c6c754f7876e07ba983c73509b949ee392913c9c8f11bc26c4e338dd217ba712d4f72b29385e10b81ee9c1349c4abf4d1586ce3454a2d4df18d4a15ba6dcc3dd239d36160fa91d49a2b044c0208367048208fc2109329106e1e740268cac99a70434ac0927b048208f49f54349848208fc02095392afd07861a48638802b385c70483671a2a0104120823f002a55fc3dc8cd30f39005668a8e171c1201041b38241047e040c669879d0f3e1ee43e48075260e361400a812300fe0fbc7198db92b2a04447128df107b614547234015a60e361468a8e171c1201041b38241047e334c3ce87b900ea1e7c3e4801502064e0423684871c660fbc42c81e101014c1e68a81051b71334e0268cd29c8f120426187251c8d385e70b8cd2a32b149c2dc91949c2f3454ab78e2500720134120823f008e36e4aa181130f721efc3ce91df06d20ecc70b9307182955be68a8039009a090411f842f008e305470b83690f3a1eb49928db88fdf07fc3f7956eaa5b0114a964e4783fa391aab7c23f047600fc0c44c23a652308cabf52b782364ada160c8070581555e28d8408aa930164b15513f80a656e289ec481023a131246ac3db0a2a235289dc54328c93b26284843b07ce1362126c24d1d9144d615586cca25b032c1cf512387f20f5a249d5010926206a88dd35d0725427621093b8849b093484e50e1809a53fa04dc09b00693f9625683d69ec7106c93a4df38d724132547c1bf0d721742126ca8f22363d8c01e824d227a37cc0f880750f7a1ec441d885b23ce44ecab785351fca03749cd9325238201b4896804b224606fc1ed83a90ba210241cf86b909fe413621b84689fcb3d8c547911b007a37cc0f880750f7246ac1fa8fe5226a37d602694789be7093489e8a8f22363d8c0fe9349049a44f4547911b1ec600f40fe80750f7a) (q (ReplayFast.packedGroup 6 0xea45ab87b9108646ac21091dd009a4a34b6084530496097caeb9091215a4b241ed90b50b024d3420384bd097e1bbc08d9715904a40928eecfb71f663ee4029925d07b65b047dd824b294e145423d86ef097e209408d8f9c951f01040fe80750f422a3cbc58fce951f01040fe8075269214d48ee87bd0f622e5402080750f7a1ec49a485350f425e1cade804b00a63f241f9839f086e1ec40209303151e5c528eec7bd0f621ee48d587a11f624b24026908b23ba1f5c84081bf28c55e2e3d090870f7a1ec45ca571590b620ec06e971508d20f6cbc4c4ff08115e1e1d491c11f915e1629a837f10821edcade57838082467c12c952d0a6a00bc1bf95a31082035cbc0c7b7270505be06e9284824b5dac1588333024a5614005816f11ad5dfe1038af0aefb011412c919f2a5a00bc0ba920f01695dee1b08322aef3040c07f4553a33e52b421484310aa65dde15f867caeeb05acac2577382220374ade930302ba013c028828f06a246eabb8c8430f71494e9298072aedf108476c56e9add2467abb6c7a11d2d5dae08597698562561400780ecaecf1e2ca18576586c208dabb1c0dd25195d8637a835505f15d7e31088432bc15d762ea853d0c864d7abadc46d02015d66a5b811727fd5b8e4e696e2aeaf52dcb7147ff8ffe526abaac5db24115ac637a96b0ada75b4ca8c4495892a0df2ba9c5492da95d462c28c292b4a18e40f084470ce61d32ba7c3ef102d5d3637996b0ae97081c11b57498ce61c9aba3c69d0e4d5d1605e8072999733346658286ae872c6422183a2ae834f3c401573f8baa19142ff573d8baa190c2ff5285809a4a1212ac255050d5b2612c96c8ae770c0c07f401d805e007405a57398f5e1f1cac357378486091418d573588423ac2a31c3a928c55c5e02097171dd15cce2378ec0ad935b24a9651dd80824772b98c47b15895cbe73780412e2e39d2b8ac37d23b65c52b58c6452d5d47761f591dc94e30104940837f2d6214d4538572d914648c2a2bc53528ad5cae35886b30f31467e103919eae5307f495940bd87e201343dc87bd23561ec403f8081017a019ab93c6ef0f355c962109002ae230fec2c297112b4a08648c7572387523abab90c3f12e3f085c473c8e700e95c766698100ae371f244239308a36b11d48da571980825c5e210811724e151de08b9476ae2b10847e54d4988423f6a159c1e903d6002c0b782b300ce01a414a81cd0fea10846a4841f0f555c4e2b186a1033d5c461fd85851616173cad280610d8e0a1c10cc21f0e8218ea05ec0bd0666086446b56d3ada620da9a5c2b102164d2c9ff570fa67a20e4611570d87b6146cacf531d8de64c72b85c041097a130cb84c41b020649c2b83c481023a130ab82c5d1278a2c0ab31c2592cc51d0e3a187988a4b05c4292511b80a6446ab81c3db2aad59a608d9668a94f0f6c28a94a6ad6301041bf93290a6a5ac29aed62500a64d72b80c5092d1552be22794aeadff04140af4a9b8a0a2a6aaedc04504b2576c08f808d01695bf6158934aadf7042c0829098a3cb175432191e4ade31bcc94e4bd5820a2f54b7856f986ea05d401a56f78b4e2deab7ac1b90b215bce2408100ade30414a4e56ef8d3a15dab76c53515e15bae41c91daadd314d49a456e7ab564ac2b72c4212b1a5462b71c8372a315b860488434adbf095c05856dd8e3a1e6ab6dd65701615b662ed8604adaf0ab4a5656d586fe481c30256d390864972b68c5d513995b3e09192b6ad9b1f54a4e56cb8d4610d2b64c02f2b455b1e2ea83e9102d5b162ea83e91035576e02295db2cf15b0e19f874ead83019c03480d7037e5772aedd5db01c157d639a8c608e2b1c2438a95f4ad7f0abc10d5591ab2220f2b5ec6e9058d5aee2c483a2ad73041c698c2b11a615ade01e91c0ad6b21043db9302a3ef345405a80af053e47dab59c1750a655ac620d95dcad5f175430156ad88423afab55c0b5005e0692b54c4211dcd576e08f825906fa0dfc20d85352cf202d415395daad4f11dca1d84d8ad4b0c4c0d156a3800646a49ac56a18a922a8a9e8c5db27a15a7e17288eaad3b2004a75569b8486091c0d156998492090c059569780064d62b4ac243048e19a433c856f03455a4e95b8f28ad230ab40f753a58a6e4e92b47c4310cf95a3608c80fead1710ec26c568990864e22b43c11f097d5a169d29190ad07476c41f88072d03176c0fb93bcacff108485d567d88360deab3dc02f033959e612c95c6ace311d4b3856778bb654a43f98604aceb059443484a8ace7096418e56718212128ab37c0c701261cc2b36c867266159a624084c4accb228c30244d9825211dc26c5663811e0464ad14a97890e2a5ab30c2b12b0959760888160a95b1204a56419b8a220d540b0418f8336063aa16c01b2859596e0ea8257033d596664483a90b194c8e65f80ff012e514a821d3232085594e54b8120aca311d408684a4ac9f0efc1e88616ac8f426c08b90beac87104421a527180f249c41be54cb8082042c15894cb00f1437e0fa81f921bd58fe23a846f1d1958f610596398e4a184a3f7c3e30e4a1fbc8d3562f898202c4392871f04c158b62a1962b82d62a8aa4dc16b293550fe1f1943ea7d3044c9f4562787c618441e884bc8f3f0eec3cf562587d2560ab0bc1f91d8552fe0fa908695e30964578819f01ae5732a5bc46f0bbe) (ReplayFast.packedGroup 6 0x4140898fad200a46442a98d76acdf598cb3784faaf1f096408281131f56400cbc6d663256e1c94bbdd2f701ed5dcebc29638aedb21043db9324aed707d47584d2f83e2041408981f51a5e34b47e58f9f2c721c941f191a70ab652c489e576183ea41f2b97c1f51d5543760fa90dcae4707d47e2572180825e0c0df95a6ae2f07d475a571583ea441ab82c1f51f9d5ba60fa8eb6ad6307d47d85267a4ce3a7a6eecde11bba5ce475b558f824a46429d2c211037e08da24ac839092a206a8c8c1f51fa111e61f88477026e563a0aed3a52321015e02a812708f2057403f888106a6015c3d356ad867e18fab42d1a503d555e685694ad2e29505e1a1814aa6930dfc1be85350836505a5e3c21d178d4a4e08c93809ec71ad435885ce9b930104b904cb18486091c0ce4cada56e2fde09194fc978f087c14348c9819a0382179c37f06fa14d420d8818824b232409241cf8836529a092c12503fa0bcc73c9275039e2d462108ee495db46cc31084c6839f0f6c02081251d4601d43dc91a90f82201c93a841b269214d40e788191d860444b4181351d1d2066022820704b2047cb5542f383fa4d2429a81cf008a07f465682f303ae0494020919f2e5e01d493a87c10f72201c8d591a910861e84b569683103217342bd84c719622bb410b971728c65dba576c04529d62d445e3800b02ce08cc03e81a317ee02840a98aec99630844a758167044e068240cc04100ea1f0440385db1b921ee442191ab269214dc2a2927506ce0ea440c8211042e5c5cbb783eb29fa131caeb8817024615ec3569191081a11b431d888f23ea2204b29847311ca3a2a40cc3a923665dba3d0c11102263afa17bc5151db50bce0e781d7024a01043d080790f821ee43de8807104e46ac8d4884310760dfc1be85350836467c7b182f3196255e410b82f7295a5a0c74983f728c63a241f5805929fa575c40c9479024610dc746851525255a0e093976885ef01141ed82ad23ea5614005816728f2068c12582f70dde59a4a5382c71de21ba4b26c3f70c7d55e62ed83db03d653ac9a591b311ce0ab400583e507e20fbca56807d1d1a3a4c74481230a2a11eca1184f8996332c410b8ec72af218ec2e691f5075252b475e94751d0955e62bd8585098e3af2179c0451cde0bcca568e691a620ac473b9585294e059c37781a328db092c17b42f39cde0ab48fa958502ce068c125976105e60bdc73f834f0dde146c3cb4f6383ae467c1088cb11ec646cca3685db03d64d2c15694ad1d1151b60eb83a907e61744b8182272862067a7b1c5db03d64d2c6a2c2ad295a39a2658ce6f0bb607aca7582ad001652b403e81271d091e861ed81cf03ae049408881052dd21e847424cad83fa04940208e6b1a8a01e43de883b06fa55e4092946d008201e43de883b06fe14dc2a2853506fa1ee442187c1100e176c6588cad039e075c1b3919f1d323d8c10b8ea72c9a18ec2e691f5075252b474e8e8107d6131c20f83b908f25a12b26c57b0b0a131c74e4f6383d60ab47b1546d808201e43de883b06fe14d41be87c1100e176c0e78125042207ac156946d2af3108474f546d83ae01047b1d19f295a3a649a58e809a8b04940e781d71a8a3a7c08b96e91d31351609281cf03ae0f6cb748e9902163a043d0d4ad256e0d0c4448f632cd10b7eb8186cd0ba1073e4648125008207f46a285db0f4215248ed816b2d065b5441f88412d42475440387c303520a2cac28079039e0cb416f86d7020a59343fa47a1824a35142ed957903fa01041b38eb51cda01d493a87b92356210ca3687a107ee5ac41f5805929fa575c40b9479024610dc2368eb309ea1454b9a56b187ee3abcb9192ab0b0a2c2c61484090c76012c27294791d6551b6736821728d955e60fe812500820844abc87a1043e176cb418eb5196e32d473688e726920fac29a8eaf2e46161458585cd03b62c623d0c7a11d7155e610881fd024a01042ea87a128db39b41f888e69a8b5db4092c8c902492c260e39528951f081cbbd4a71837e4c0a159d1c30d9a1a642624135a56e52b4a369668824b07f454782b3026a010403a87bd0f6249d420d93490a6a5dfc3df92c70f7246a43e088070f4203742109325251a002c6a98d5720063f7cbb9812329d64adc0928faa826b010403a87bd0f6249d420d93490a6a5dfc022883b0f42425c7de804d0fae5b041258135205617ccb3f413580ea1ee48d487c1104e201c085976b26960ac4412813503520bcc37a83588be7023cabc42b3808207f403a87bd0f6249d420d8a8f269214d4bbf81d72f1e17442e696b10f82201c29b85450f42037421093252f1a4a3402583f30b0a0e7cb8293c50bee17ccaee8a71160e095cb8196031a92351480382b30c462c22bc7c3a92d624d2429a804100ea1ef43d8927508365dfcbc6c04100ea1ef43d887b923521f0440392750f4203748e08421264a4a340058d411a7e3fd47ec94eb2b0a0494bc3c2ad295a3e92b58c1d7269214d4bc385cd0ba2010403a87bd0f6249d420d977f0af6010403a87bd0f621ee442191ab24ea106c9a4853508425ac48ee804d098e5b04856943125925c3485a56b180ea1ef43d887b923561f0445183f30b0a5ac402696c128625c0cbc5d2c9217d5ac67d98fb91f825c0cb588fc2af0f4d2429a81d7008a5a6c02080750f7a1ec493a841b2efe))) (q (ReplayFast.packedGroup 6 0x433c816865f0a2a1774a7990c483cf02f409280411cf6079c03c87bd0f6220ec1bf837d0a6a0bfc0928fbf0836010424a83db024a010406e91c126060c1c7fd81bf1f5a0fcc1d485d12cd210248fe8aca892b046c7d6830787b64c948e080091ff62f541f983a9144a403217fc4212009079e0928fd10206079c1078fbf020a044c7d6900524ea52b424083db08360c1c26241e78206049473d804102d63efc088810502263f847d6900500ea49d4a56848107b61f043de841b055a131440387b103ce0bfc9d29302869301040d7d49100e502f60fc8495017a0d242a98fdf1d8637bc0f881af07ba01040268d3328ca529429a817f239e5d1489c4d338082040c0828113208e449ca5692b709020d0cbcd88d50a6a44bc1bf927f28f1154e0f8834907ba02f424a804106ce154c699927328ca01cc20d85350f724fcc8e786130c2a46ac42185e91a6a01140eb942d2cb632c4b898b572aaa10dcaeb8d4907520b7caa685d10f161caa6a4cebd2592448269ad0df25925cba699c55307ba07c402083671cde34d4699927328ca01cc20d85350f724fcc8e7861310863f8cb9181d7285a596cb899555086e58947ec83a905be35222a9c3dd03e2010408181050226154c832804503ae157c60b93df285a596c8d893f310e606845ab971307aa0f3c2f3817320e6410ca979322a0e71c6416f91c30752164c2e55065ae5e01341ee80412f0a07c48e78ddd21bd3786a2292b69bbb0fc4697c0dd042e48d22a9ce6f1f423f6ca5692b709020d0c46a8fdd02964ec406980d11fb20fcc1d4839e869302f424a81251fc23b14020804d266a040c0828113209244a4a5692b70902048c1a188d501ba44c415dc3ef2509074e0819622817b12540f8804106ce074c15d83dd035e0d242a9927328ca01cc20d85350f7a58f48e787b1017a5dfc5a840bdae2e0104a52817f1bb602f4884455383e201041bb8103020a044c2a9804504b234bc42087b72e423a3cbc68ee49b1f4bdc1914d2f86fe5e6429a963d20c9154e0f8979d0e4a58f48d3964f0bce51c42ba43498576074c24a81f100820d9c73c834924e65194039841b0a6a1ef43d881f515e23f3a1a4c1f12f1e5c1215dc1d3092a04940208ef520260aec0df8bcb2b4e52948bf87af02060414089883920e645ec1be848107b614549be42bb824a0aeca52946502fe14d48cf9106857707c409281032f065c520e9c49503e20d9c1a481bf03ae074c0ed8d2f07ba154c6f083dd03e201046c795a7294a1ebc3d68103020a044c41c91ab06fe0df429a841b239e21cc30987212f2a023c65f968d27020aec091953b25b655541f88e288aa7075c2a94d2f8692075c09296e9092a0d240df81d72b1e0494a52945b07b64cba1a4c49503e20d9c1a483dd1abe34bc6ee8de19bc249cca3285352c7207d4b9a4de18206044cbb581f12c721c948d3855b1a56593c262842928a607d465b4ddd892a01040269335008207c46c783dd022604140268d5f03e20104bca9785011e473c43986132d1a1c6c15d82ff046e0884137943e9b1f0134bb94d2f9abe154e69781f128ca14d4b1c81f525f63f2a1a4c49503e204942a98349008a0964658952d233e00bc29585350ac65194081810502265e0c05a8e911dce3344214977729590d2609296e9024a12542a98d8f00820d9c026932f28b60d24a328073294a14d499e817f1bba3784ba283eb2216518c87a545b824a044cbc9532f809a010408f9103265e041499a5103a56e120409181f5009a010406e9325250a1ebc1f7933d1072440c28a8c22a65f013499287af0f5a20e48d5837d28f2106c8368d918a2a4cba6c7c36707b6516cbc94553824a010473d855328ca01cc29a87bd233e1ec47e8817f2605125624a8d8f212e075cbb04d8f892a07c409280411d323ecc84c8d8f1b220f74b58810328ca5294039853502fe02f48e7909aad63049424a909907ba3ecc6c88d8f212e07c4020976102f2157c8e7909b07e2085c91a973901ae4d2641c9348ac1b0fac1f7911ca87f473c309960d0441125624a943f02063a8c7de94a528ca06fc29a817f233e421aa1fc495287e3ef41ee849503e20104b5881bf1d46569c3d787ad107246ac1bf8535239e5e4696490caad6307c47519783297d50fe24a812521911256b5897a307ba1254081943e892b5e8c1ee96b1092a50febc881d7287d5e461ee8d5f287f51940f881af0a6a473c0fa8d8b80823a5c6c5974521151256bd1943f07ba5ac4bc881d709294ed629a93b4af235e8ca1f83dd2d62357c24ad7912f4e07d403881f1035e010474b8d8b092a14d41bf8837107246acb9c92c907d60fbc8459081210a17942438c2c892b362c0f881af00820d9c8e786152116174c1f884952e715e9e0fa82c0a87f0f740f896390e4a469c2af854f0ab634acb27879f07aa0f3c2628429287e07d46c657a3ad620494bd181031d4a5294a3281bf0a6a05fc8cf9088af4b4deca8c57a3ad620494bd181d71aed5e8e0f881251d4a5e0c6bb57a187d60fc4859979fa8c6433aaaac8732aa95ac60928fbf2f3e075cb58579f9abe5ac2a2dc11328b54d660939358af3b07d487d579b9112184abccc08f06fe0df429a841b10e6184c07f9797860602d2bcac1f520695e4e0fa90fcaf2307d48414d7783ea42226afc55f233d154e6af8d5b0206) (q (ReplayFast.packedGroup 6 0x15e05e804128ae134c2ee80bd00ae010493a8b512ec659fa03dc029003202d49d980ae80af134c05e80bb0bba0f8c3fb963d00f6010403a87b92356178c1048233044e11f402b84950c221794312928d01ba5e4224ac3e306ee1c7c38c860b096212e43648495081228ac5b04057808201d43de87b10f72210c8d5927507e60fdc1fa80571a8a30425b0d47b2ade0eb224ac041219a5d8c77c447da4ea106c1f18b61092a49d420d83e30e32182c23e83f70c7e102428a956104da0324b6d447d8e321c7c3649275008201d43de883b0f621ee442191ab07c61894946804d01ae3514609847d06e20fcc25683d7005200649704b61a4ea010420d83e306ee51ec2039627097e1c7c38c860b08f61b2423e80d701924a34995863f0c4911f61f1841b097e11f423d962f04e2316a2f1c0bd008249d420d84d3017617741f187f72c7a21cc30991cf0e3e1c6491486c90bc612e4312928d08be11745f6462583ce3bda2f1c4bf0a2a101c0a2926316922f745e98bdf170a2f8c072875d20ed154e64485ca89a702ec2ee80bd00822d8426994570c4a0f74020807524ea1f043dc976f0aa6201c8d588432366131c10482110af6178c2f291c68c4b49d402083dd00ea1f044038553041208c4a3185e3884234d22a9c615239e174c2108dc91dd1134e05e804128ae02f405d85dd16c201ecb1e87f70aa6015e020836700ea49d43e087b90f7a1efc40391ab2352210c41d92c706fe1a3c6c583eb098e575ca7e91b30d5a147c0d6840d066636c46da8057102e1894454888f0bc6220202bc40d09a63b047508e8d08a6015a6d8c3f50a2a5cc26c5cd8b1d7a3a246048e9c8aa71fdcb1e83dd00820fcc1d484090a2a01d493a81450f821ee420d88071b62082411894630ba237842a9810323163a0ca218e928aa7154c8fe84949bc33acca218ef09b63184c5c284b924522d245e98db101ca04bc7404db59b164c246d8cec102163a326c5cebd02163a225b0c0bb0bba02f4020928d25661ee43de92750f6220ec1bf8b611b1636c2608c04d182251e4964916e9b630104946927525661ee442187bd0f62351495987bd1076546406e90ac9b1702f42ee804125661ef441d837f0a6a4a343d895a7037e1ee48d594632a320374bc54d4984da08825b0d1ab1086123c6a285350fee58f41ee80412b4e106c5b08d490412362a6a2c0411a89362e29a8c130bca1844377922901ba4244abc81812101352642191ab0082473c6a28c1381ba304696490b496c314d4b1e83dd0082569c0df80d7009a01ec1f983a928c65c0c20485d12862154cb6081030972184c06e91ab1b164b240c08b6121a630443b88c129a8b0fac88d4d359dd2510c7584c098562049c1d8918901d90ec61d783b1262117762ee80bd24ea02ec20d804100ea1f0441387b923521ef441d837f0a6a3ef460497249a67082c309872128a13026b1e87f71fbe3eac08882b11a62402ca5386ef0e320bd41aa9016979f044c08b8fb296c314d41198231175617440c0961518112b2e1568a96944b1bdc96a47f787c652b495b83430fed235e30583d68fef58f416188890bd218422eec0bb017a010403a92750f7a10843d8883b10b60dfc29a85dd1cea3ee48e08ff507e60ea43fb84ff2a99177605d83dd008202f403a87bd10760dfc29a87bf258e216c3d887b923521f0441388072c7a177446b8a251cde04445b08acb1cfa179430886ef0e3239fc289835502c20bd409182b1256e39a25b0c16702d639b402281d729292b2ea658d451c2d289602080750f7a20ec1bf85352c7a1ec43e08827100e4c948e0930300163f640888a251ffa17948d886111f921bbc38c90d106aa3ffa512d4cb2f0e385a46bd63d07e60ea4aa6970309fe14543fb8e6f1cee39fc08883551a622d8408d8e688fef0ea41f980dd264a4c0c02581bf073e37cc2e845dd817602f493a841b008201d43de883b06fe14d4b1e87b10f72210c3e088070842109403d81250fee39ac69391dd1f663edc88d8fb10bba014c9a9935d076207149de8067035207b406d96be8fef02ec02080bd00ea1ef441d837f0a6a58f43d887c1100e49d4212812507e60ea4b81954d0a2a39ac7d985dd0fee3f042f297508fef532c70b96d71f391776005816b00ce01a406f87f68aa750640589615286214ee1058bce892b1844183c3d10989079e2ef8dc8817702f4092804106ce079c0bc83071c7238f48098ef5251a4acc02687b90f7a49d43d8883b2b4e0dfc14a868f0fee1e748d780bb04261252183c1e7017a0c1c29d81d7024a010494692b30f721ef493a91ab108620ec1bf853501ba114caeb90b325925e7a24ac21511ad0c1e0f380bd024a39ec020807524ea1ef420d84210f6220ec7df900523820c1c1ed95db1ff63eb41b883f300e2023ca56811b090237820f3c0bd024a01040f390131dea4a3406e90c883cf02f40f384950a770494020807524ea1ee475288572356108477383db0a763bbc1f79479277604bc284804b1dbe0fcc1d48b0b2e061024ad08efb1dfa10dc983453b87b60fd428a847b158a10241d48ede892b0494020928d25661ee43de92752356210c3d8883b2b4e0dfc3478535052a06fc026836701ba107ca8c845301b636c48448db52f4242f4aeb81c10a76020403f83db2166048c19983f30752518c95b881d0812) (ReplayFast.packedGroup 6 0x5aa612282490246049c0978d7b2cfa37f2b4ac245049235f4b3e8e1cad1b4a5c6d054c5848e090ca62567fa26e015a575c3e1074e2baa695c7251a554cd61f194609b9707d40fc8dca97ab2f5408280092669222e14482cd1202222ab3ec48702012da65b482d916b959be08e966eace70384056566f890232fab1cc0af053e02d2b17c1f92eb1589e10581d70abe305c18b819eac470f8ca28871f0c2557ee1038725182d576e11b95d184de09ec1b255cf81ba572e0e3806cab3b5ccc75f4011820a00429e1c535278612f2acac7b92b29535ea6b806ca93b1f840af4011a35252e4008949cab1f023c15f968ca2430454890557d8836347aabcc2072ce541362bd85a1209a0e8aab7c52d0b195566352867ca37705940af828f065246ea610cc2123cd55568f084a8aaa7357c0fc8ebaaa7714d4b3e5531a3e65754a97c5790341547e0478120a93707cc9de402f808a081c0eb8259005d525639a8d319a62212aa43c437285d51b61f080470aba0e342158d32a8b700e4a22d48726cd00be05a802f2a59357e0eb8d5ea87f00cc71983d6a86f00ec9925419900e53aa9d9c1fb1e614e961ef92ad0092392429a85590bfe4d34aa9537d8dde12a29aec7192c4d4d261b096dc99270f8c649532f8e32184a991d48726352bd6156810095d715741c34ae195d62b840be8af4a63b0fa421d925d0e6a4c1e424887909ad49f60f9927ca3bb00ec8ee52e1811e5a3293fc18905b23be293ec2b11df149ce23a81092639499e02983e92a6147760e391c4a38f0da423791b7a9f649728cec36924ba11bc8ce43538dea0d4a88dc03b223546468f39189a7ca50028bfc6f32e7d45ee00781ee8b5b15f432181c70a7e16b4af0513980a6071cae79388a24f4e2493e8600839b0a5c0e651218dfa12a288dd1c104065072885c1fb1ead440e65882092d2916c63d285b08fe71fcc30044dd87d21cd4283843b09b943f601f95ca8c57133431550f58a5217bc3318570a1bb1af463b50d18c1e1bb2839c1f703fa3d12832c43b00f25dc4a2c5049933606044d950438ce61ca281dc0cb08953d76108949a9df305ac70b487783f207d486a41b783ee54a2077c43b0252136423b810710ea21dc3ea8847036e03ba761c6fd1e393ace0fd97689c7b1f640764e3983ee5d726f9cceb19d20a1a6f7c375077a0f3c30b95d10c2937860f98f569b9307cc67c4db59eba041c79d42c182260b026c5c10520d13576386871f0c1650da6acc1f503f2436a69acdb31b6e0a1a3f7c11f0fdd34c6455862a8fff1ffc9f14c938e4a5c1a609d1b729351c4638895fa982307f4649431b84b20c6a604c1f91d312f3e5e78fb902223f6a5e5c429012202ba412c25910492ec69338113020a3a2a578cd8902263742464cbb118ba31642d08bb2904b011460845f38d4610d433b85748a8303b4078800f076e07b217fc3550a26058205ec2ff119202f402b9275024a1504b54812517c6010494680dd25f642f22a0c541008a010403a87c1104e49d420d812507b617cc7628ea517962094748811b011e52b4b3480b5055a1bbca36482580ea1ee48d491ab0f82201c60445f3808a010403a87bd10760dfc29a87b10f7249d420d8125009a4a34b6085f304962bc4609882501ba40b2412c41b2316037486288250dde529a578d6fb209204448164541808201d43de883b27c61ec40928af086a70d5417a42ff824a02f493a82ff07b6015c09288c91fc23efc08894650a8216541bb95c10a8614d405e804100ea1ef43d887b923521f044139275083639ec1a981351f590d4e0888d591aba34c4158900d294e1bbc412959d05ea092c406835306a20bb4b6048c99b1634d410380570b2a23226c5c125017a34d41038e7b008201d493a87bd08361ec441d96ed06fd3526a8d80fe9a8b0c4c0594d35817a015c09280411a6a01d43de87b110764f8c578ceb715e2422269ac0bd00ae1654092804106ee39ec7e895c1038e55645514c9383f24372611c50d192523561ed8db10a2a1ee441b8c2290330fac942447d87e24a120eac1d503a20a1a05ec819017a015c46a859503e22324092847d008201cc3de87b1024a07e4609c04d264a426246ac0570b2a07c405e8819119204945e588d517c72f8c088811721792f8e84c811322512f2e75281111d89235609296fb0206206405e81f1008207e40269099209252b424092b706862354898814b179651e406381bf26921f1a464c12500820d9c4648be328ca01cc93985350f7a106c3d8977f2d512f8e12c8045024a01040818be32e421ebc41c8c1186fe0df429a841b2d552f8e75281131dcd232612c812500820ddc08f82f32efa21040df81d50f861edcad380731d4a041474892b71192598a578c04128cd206609280bd03ea010475b9089009a4cd4089810521fa40ec1ed9102817b049473d8125103240141b38fbf022649cc20d94650a6a56543de87b1232207c457880bc9033049405e80570b2a04941bb836717c65194939841b10312f8e08f8fbf03e204148c88fad2cde5df240cc535103257025efc2fd02012f4eabe8c60836f002441841b3836606dc1434b858f72049ca8f4b5183f25c8a312c1f92e5d178e0fc824c8bbb08dc269c26f1a9112560cf942d10e65cea0e9c3e30c26593c0e984c288fb07e476240bd83f23f8205dc10d2315))))) (q (q (q (ReplayFast.packedGroup 6 0xa0407054d781ba535a2d8c5b110955ac62a48c1a987b1ccc61e565980925ac26f7c36f1bdd37260fa8dc898cf06e4b2c48b39166319ab60c5572e31536e04794da9af304446bc54a386c25b022f0c483294514962f08524ad470ff4b7355f98d32590a60bc209182d560614b9580aaf7031cabd4417819e105a05fc3eb017d52a608f95f8a75f01c4a5442b5847a0ad238bd69b0e2d0276022809ca2531ec441d93a306fd447e9d787b8a22f1b8c1eb50998f4a1ed27f0c50f16dd3d7e093850f084211d498295892d46219a762cec5222e02f47af4ec5a1325dfc88f8f5f1fc23b1401c93b123821cc43d787ad267a36c4aa19128a27300ec89c577fa1323d7c7f08ec5007244c48949777a922550aaadc42b26d94836af394009037483454f87b92ab5078e39d863881e701cc03b84750006206c0f180f2aee7048c07d575d80b21cfc1fe80b78c7e18e4108857b016d5d661f791ab102e0034a3c572f8a321cc2b63c3692d8d5c7e08683f1024e4e2c3dc95410002000c9e3571982ea161cb9156ed8fba04ea9f0c3a72e21449601e87b110764f84ad350958cee15c27eec63903c24caa7adc0472dd93b068fd93d68e633d6c3989125212a3b04aa187bd0f6200e4a338fdcae2f1f04b52c8072885583601d805301ba46fe03591bf1611566e10186450baa5c5aa41d1ed27324bca899c3ab2b3d44c62179113808e3052822c3a92b3d1cc684a8f5b1fba1cc482281052262444c020957f0f7a1ec4a338ec0a2633f743989045024e10bc0238c152c1a3b0488ec03902dd1cc67ee8ec10e62583488e9113212a00f406e96cf2509447684a848100e2566caba8ec101ba447489985e522623f747ad912f807207f4946511d9fba1cc488e83e91d82014c94b83ab225e57bc42687cf29064adaad9c1fd2e3d566e398911d07ee3f748998a05225e563eaf395ee8e6352b424083db00e20dc41f983d70dd20b0c1a192b68127017c049839f01a61cc2ac3c39d27df56949f74c2f987a375c6175385901202ca880d431015943ee08b90fca1e700fc03a50e9a4de575a843d5ef270a190c2be85d507d218b281cc4750a0204dc9ee4fcf9086575a7a6d20f0d4619dc21a4eb5ad4a06826edd5b31e89375e64792111923323c6484c3d9bae48446478c3c9baf1d743b28757188132463b88c90991f1ddc3b08c8e987b1d743aa8c3c991f1db46474d5984f219ec2234c1b9e9a5d647e78d592202306c6eb8ddb1d6a40e41d290f3261221343db87cf2b0d40e681c90fb1ab2440402393431f9e106ca679086a0735ddcbac92971d6a35648808fcf210e04bc53187c900ae1ec481c90e8ab17120408d84bea99f4fa408994cf10e200049edc7c32a8146ee245958e9d9320c49ed8ec8a2135cbc89e4d599ab23f3a883c487252535666ac90fb1836375c6ed90871d6a3d3408995430a1e037402680390f721ef43df91ab0f624b1c94d805500ca06a48dd50db8b0e4eda6accf4d1d6a00e48438d59220e049487490db20720e943d68db121e5436e7a68d59220e0494bae5039874a47048794d599ab240e4bb987b92356306c7e79087298e3ad236fd6530dbd356624380712ee61ee48d58d5925263f3c09190da9ab3121c03897730f7246ac7e790db02463d341fa8d58a1b7306cacd808329fa085c8799461221135666ac8fcf21b65dcc3e08807256e2a5c87d82ad2e32174c2f2958b03d55c66243807128725c648745123890e01c41b89122a34b46940f75773aee63d34bbbc0391d695dce7a6807500e6040cbb990fb2a82421abb9d59b08f6145426187251ab15d36afe91a32e995a1e28a9686aee310dcbb7c67d08561062bb6c01700c24fdc1c5576b86c21e5abb4d5192ec700f4026976ca5f34be4b8a575da52e43a29c7c71b2ac5306e8438f4d2eba3f3c1f590f307de44041f283af2b363ad420484ff0a2a43ec60d9543022643a43df804723be4e3c60a57618a32567abaecf4d1f9e0fac87983a52eb3015c87457458a2a11ec392973f823e130ab9dc725294d5ce601c8078971b0f8c5c6452f836a14bc2c75733824e53f2b98c0770f821efc45191df272b4e54302572f823e023cbcb94aca7bb0fbc21d93dd2bad5c962d494e2ad3f0a9434b87910d9931fe3b6969e96bb0f7430b4b438cf619a421a42e796860b9c5ae8b53059e2d525aec2e105aa2d7261ccc392e4a30d43b28c7eae4b1d8c3bd8c4298731ddc3ba875d18711b6602286d8ae47179c299569dad3a1f1ab90d37b27c55c5e37992a4ae2b0dbc1ef955e89d313a427083d6ae270f8c38c9562a62304340394a63809a298a404c6990d991f6e3ed880926215c1e19f83390dd9531602481d72989039e99e9367000e039ab82c843098d5bee10481d70abe067a720c247048601140d14dd99bb2510c72056f38bca0f8caaf42ed85da20aab58c2092d615b06122824304165b02b76c3e10aba0e9c1c54ce999c6049c67447518ea21e4ab74c3e10aba18426f6c41d10a935e61228113020a37b4a568d78adbb09ac13c8243049259cab6dc7b123b15b5e12282492de5360e12282491b0659f4718551b808e10bcb4c4d2b823e34aa674c123048a09246718ce9025e04042438d08997f09d413c8245049203e4a8d8cbead831c6c18e56bf83f2079aa8ed51d0f715ac612382430ad60692b55c123152d) (q (ReplayFast.packedGroup 6 0x294c2ce8a48b01719a413585950d9e09e4070849f1192504e1c1840716210e162ca827704d60e1294cc1dd119148f602681f52826476281cc1dd0ae2127a1c2c04903ba0e1446443cba5320eac6868385074a340413c867b258609ac1b7827704ea338c03198111a0a31c494f83cb00e237cc81c8d09080e48f21c2c3ab04ee09ac024838503ba602ac08d299074a09e433d92c30cd209ac1d586cf080e03842178b10a5334a5c1ec895d1a0a0f6420d8ce319de33a4c0883f3081213fc64c804d19de09ac13c82430492011c07080dd015a040c0af87e30fc24b148d5929900fd60466778c9906de09dc135827900c6011c070929f01ba23eac07c2b1159957b633c8277048e09e4124858f00c657b431e4c45987a375c6224afd88422bf2c06c3db2efd602e2ca86790cd209dc13583a50d9e163c24f5809875615742e6580383fa600ac03c6790cd2091c121819d033e01242b7580383f633e2c00c1fd19f52ffe01e92c90f8e1f2441c87b130060dfa5fec03925492fe65fc8bff0ec22ff26eccd551bb23432634cc693002306a55ecabd256560162828e46b00331a4c00493787b224dac01c59b2b4d2e2e1468b8ab003152470057ff8de6318abfec4f10696034c3a6867308995fee4438017074e30a41e085ed07120e2c208936c8fcf159c3f357f989da4caa4d4c9a9135a116c4dd528180824a041c057f78dda4b62bfac48725c15fce1b783bd0c2e15da183c307194d5fc60fa82c0afdf0cfc3a64d7783fa35daa0fd2e12376507aaf6c3d52bd95fb61e983cd00695916b228f2e87870f0c1e984c4afd70f841c64bc39272022401a4b79925a24bc01a4b3d967a2f0c5be4b3d96f22cec2cc8b3c96f316842d38b7891c717dc325c8e30c955fa62e0961cafcf16a41a04c538b2a163c62957e587860f4c25f534b83f24d2ab5dc06107f65aeabeecff300ae3c5a4eac1110216408a4a1c173034124f650789d503be26ea178c93d12420f541e182f10c2e5f744a155b387e21754ad9430787820c1a823d18f0ba136d68238db51e4d411ebf29047022240aabf2c10b020a425abf1c6b10d661e4abf0c5df2e3d4cde2af85d097032e0499b8ec497031bdc37a914e8ff31fe44964b7f8b2a127c0d091cf0af1284e5098b7f167a167459f4b7f8b522dfa509cb411706167c5c042f185e226fc50982db12855f7e07c814297830eb41ec8b46977714d45e08bba9a9307ec7aa4c83824a3b125e1cb810b362d0207ccd4901f12f062d385a313192eee4c88ab70b4a2a8224fcbbb178632145e08c82893b127c24e8a60a583045410086fd25814da61199368afbb17ec76257db840a1bf4b9857d986720b0abebc4211d75063e1cc92c2814b063cb04409b814a026aa23d09d288e20c2beac6bd17695276093918b29395dde01c9776a7bb04bc282846f27b9182e305872ca7b74f6c43857d390e21fa40af45f58bea2a6a97ec51925f95f4620d9112a65b11d49969650af9f14343799650af9b1bcc96a57cb88662f22551c543038e2a8abe4c04d153d0aee09782baaf8f0facaeb975d086e0f449e657c5ab7a5f0e6d887ac91ab11ec46a5455807a515495940b780b20fac05b52f58d9247b434a8610853b550c08992f48323064414e46838d06168c36057c18dc61d22ab6c5db2ad95e6e1f1847b0e322e34261841b2f355efe1b394b6a9b3536446257bd80760192bddc5490a7e45321dcc47707de0d9c1dc53e5a6124f948ed53c18bbe4f02077c3e701dd5b3610b9086ad17142423b812907ce5a2c764887500125b32bdcc37106de0eb2912c2b120a540ce86a82b1206514ae331922482ef14ac0bb57b78cee19c42465395a58a491c9ca560d838e5832584c03b16114b462ed816b0c0a4b440f657b58562408abd9d56b01652f962108be509514b068ed9753107a0edc960575380865d4a8e3c137204e40b474090250bb6471abd8c3e7238d5eb633186710aed320633b866508692f062cf8bbe977b0dc4bd64bbb977632045de8599178132062d385a119012eee2d4859d0b462eea2a9c2230aa55ebe2cb97a6af5b0fcc1eb45bd8b7a4992bd5c59f2f4f187cbd357a98c465e9e39b865111c722c447157a38c4219444578891118e15fc32c86c0af4309341589076a92f060460d47e786de540ca4b47db8fb621c23e9c1090fa6049c001815f0fce519abcfc42b08665142bced50310e55e6e0819278a7b300e49ec84c6af3317941fe9438af2f106c9be5795874a50aabc8c63f0c7206e42c7578f87be11ec9b1842f06de0fd4b4394a72aea1a7436e86070e514c06084930090370fbc089881aaf1b011ca69838aa82f44343dc954281274adca56811b0126505a615c10523161ee4615578b8252041492a8c2aaf0f37d43e4884724b959b623796c72cd95e1601c93b0abff57fcb995715a5ce5c52bc1c1f7273d5dfe28a972387ea1022b8cd70f0f5d5b662c19722a4830db40b6879ca43f122c244936ca423569c3d788392a9131fe45196d891a7224445748338ee20b4c1ab8833103d1c0636b870111a60ae25f8c5a7030231fa14ec29d2cad2fa6356828f0356487a5f3ca5308b228fa5c5c6872482538a5c4c7610eca2f125c3cb8717ce2e2426a8bf0970f2fa45c384cd17152fa626784d117d1323e61e9211191e30fa608cec5182207dc7a156e784de) (ReplayFast.packedGroup 6 0x1ef4403883b031e10241e383f507e60fdc118814b0b26594c25e860f28be173c6298dd8831f0104334827704d619ec13c805706fe165429a86cf03ba2c440c7849e995f09ac13c8caf03e25b7465a80412e1132be135827904860924b39826b04f232bc65ac0e12d3132be07c86690cf610d425a84bb03a53256259843498d3177c1f4885885bf0b7c6348125193233bc01e8c9506fe21043db946719c5325612185350a922c8c67a4c69824a19a407c85f10cf215bc64c8d0d007a479c42087b719c601348ec95a719ea06fc720449384661e6a16fc2df0a6a049464c803d06fe21043db8ce328ce33ba16fc2df03e203e464a8c690926049467a8d0d038e58aa64ac2311c810b7e16f81d71c81124e0928c9885bf07c411882df024a326467a8cef1a02338c2a48ce92a290b7e334826b07e60ea4a3182df024a0d9c64c8cf519de34146718d170a9233a42ea83f125b61f1c923883909252e26a1a91da9647075c0cf4af183f605ac2a485db23b65d4c8ea883f05b255b2570c1f503cd1ffe10b81f50ffd292610b803f03ea239a3ddc1f52c5919beb0987b8848f048ca8e42398b2a015a07cc0f91492091c60d96591c760f2c135827704f209d46658039192a08e46aa866f074a38543dd80be8cdf35541e5826b04ee09e413a8ccb0072011c1ec92972686387c20d8dab0cde2b84aa194cf1c2a1efc71683f323be1024a7285191c89292602383d9079653141d5920b196a4a5c9a18ddf1a5a374420d8d8915e2550ca6787bf1baa477c1fa94e5081214646f140f987b2091c1e5803f14920eac07c8ca1008e4a5c9059343198a333c20d820300ea32bc3df8ae1299e477c66494e507ea301466d40f9848e292407c83ca95c3040c0898105197e4a5c6be4acf84061bccb9840f984f209d407c814b075609ac0708acf15c2550c28787bf23be2c8c20d804726852c8e089824504924fa4251846d08ea04046bf4ae184f209ac07082430492011c94b80ad0206504a567c3ab1b4a5a3413b827504d609e4121824908de140402380b3241602b420d8d350206080c5b740f987560f641b7866904ee09ac33d827907ea5dfc204851901c21b3407c80632586011c94f8be711f503e6334826b0d9a13fc01f827704ea09ac13c8acf1a4a36846e1804d01f235c40868475181e1bcc7ad8d3481f3349413a8279048a092407c848702060404039812309ce1ee461491ab29fe36ea567c4ff007e091412480dd159e351c6b481132a860a743df92c723be057c0918ae12ca2303cbad8d2095c31dc43b68b22959f037427f8ae1159e040c0828cbf1af92b3e06e84ff09922b3c09184e702be30a43f08e2723564382567d695024e2b3a570c04d0992091412481132a861ef43df87b1258e5ef40af81bf0246049c2e885350aba360c10197310de659f46c34a4987b20f2c13b827504d609e412282491aaa332c52483f3074a102427f8dab15c238b4bbf8e1f0226550c06e87bf258e057c09181272cfa3602570cdab074a0fcca0b91311c3d29261e5826b04ee09e413a8ccb007e3854337cd551b5619bcbbb94672f86387a337cdab2f0a38b2318d1ad14c50e1639f92dc848f0f641e585950cf209dc13a826b048e09e41228243049203841c2858f0cde0fcc1d2840909fe18c4010801900e20f4c1ea839f182a050c6ac841b2efe1464272863f015a0844113822d0456040cb29831d033a1bbc5c48ae1181a12a2318c6790b2a09dc1c2858f07e60f641d284090cde19a413586cf06de18c41cf929f1ab2137c024946103ba15c45d746318cf2165413b83850b1e0fcc1ec83a5081213fc337827904d603841e5836f0cd2090c1248017182a0e2c20d86310ae251842f2846d095602b40818a4928de146427081210c7e082c1088b8915c23034a254ae184f209ac07086690b2a1b3c5704b89807200fc65a4ae184ee165413581dd0486351c6d08cc51afa3744715954f01ba071c5c48ae0949313fc28e94a31b962dbca0946318cf2165413b83850b1e005c60a83f307b20e94204866f0cd209ac36783cb2cb218c4c0381f1040e08cc524977f2e1a12cc617c67504ea1d346178d6919b6370c71b8d792901292627f827904d6038433485950d9e19d412282430492260c0568103024201dc3de87bf0f62477c5248519152e13ac6178d6919b629fc6e14a498206106c13a8279048a052cb2994c1282518c6b2c86790b2a09dc1c2858f002e305420d804b07e60f641d2840909fe19bc13c826b01c20f2c33a8275048a090c12481bf045608d41188a4929ae1d3431887810a362ef418e846d015a040ca0984a316de21acc0187b10fae333aa6bc27904ea052c1ec84090cd209ac2ca86cf048a092431f85d307a20404a6b824504865c3425a84b32e6e0b9c617824ca9af106c27f827904d6038412182490a3a02b43ca81030dde504c254886710d61ec43eb8ca1195e3324b1f9758a827351c6d08cc529023872524d65909fe09e413580e10cd2165436783d90cea091412182492efe146439380ad2af2040c0908a97024613ac6178cdb29ae370a1c2c66904d6165436783d906de19e433a8277070a0fcc1d288c9073a0e84204822b03ba356401084df2cb213941eb863b0bdd0e16334826b0b2a1b3c1c2827901c20dbc13b867b04864b0c031929f30160774b199413149a))) (q (ReplayFast.packedGroup 6 0x387e70f8f029c4f083436c4e1f86de02f47da41e3879e0dd41b983c50ac616dc0f1867c9c2b1c1c38992d89c1315f45144df3a3fe286a390c70f0e424b626f1c3b70bfd0ade23786f3056d377e36e92ba9bb307d4a424ca780821c94653861103e2515a410c5432a511f7e0d481cc865f06b431488a885730cbc15c813b0fbe20826eac46f07da54f26e8c3d9070d372e164831e9b9317941ee92f49b87121c07d4da5842e07dca664d8782d654426c1c3f5180936062cf859b2a492dfe2ea8b7e97ff4b243e688ab0f9200e402685df042e0fc45ff91290c5935fe08d8481256e536c0a54d7d861a0d926bbcd772c8903d609b95d308ee03d26bcc091008a047c12c8429016935d61fa848307ad35ce1e894712961162628b979a80c301842c483a089ef048c21b84f69ae31bf4a8c84212b2135be023920a9ad31614ac34d358bb607ec9774d2d86c21e52682c1c7242126962f291a6933300fca0e94688aaf155c74046378baa190c89345578c6e40944d2901f0aae40b44cc83f520523c648c38d0184064aca4cccf9d0c6e40944d2901f0aae40b478c820321e61ee44cc8d6f1ae6584c2e9826896ff190ca9146379e323e747408637133340bc4d28d008c6f155c81686372046049478c463787e60dc46ba8d7107b20e94740899920565c442c297fb110e30a431c81e10c7a0084bfc863693333c644d2901f0aae266481649a58aae40b478c8b7f205e0fdc0fe85db1a0a40947408039024a408c1ec83a50aca4ce4204902b0a6a3e749b395250f821ee432488a32062181428d9761204e40a423786fd2e9e408410389a484d300e495983eb251a1ee447380db01be46ac4218215042609a4a7e93092a6d34162ab902d1e3234145bf902f1d0200e41fb840726ce3e743dc88432c264c241e88ac52051341678c8b7f205e155c8168d05205604948118e8100720f641c785db03fa0fdc99c84090a6a3e74a92936707d619243dc90312356146cbb094fd238e40a2682cf190aae34148164b7f9e32155c8168b7f1a0b1594092902296ff155c81685d51e3240ac3218b7f204a3a040929023074a4ce429a81fd2a492dfe8158557205a5b347ce45578aae3a02401d4431006211caf745579f3a155c8178b7f203e503c78c4b7f96fe0fcc8128f9d0792155c81783dd27be48348154cf58ad65e7c5534b7f8aae40bc78c8f9d1d0200e45bf90231a0a4b243e3933d10724accabf837f19ea348629a963c96ff2dfc2038e811f3a3c642ab902f28563406a07901e96ff3a0478c80390aae40bc1ee954d1a02408c1d583a5205640948e291dd037e407c1049499009215acb0e8b7e9a03155c8178f9d1d023c64b3f901f041234146908d01204d348639281d29a0b5afc810455787ee155c80f8f9d1a0a40ac78c8e811a4249346964d219d023c64682902b1f3a155c80f8d211a5b59fc8114d21880e17941fb83dd06de482c9e9855d2dd20064105822704620e1c2e886dd096e18fc3bf93d69a0b3a047ce8557203e341481191371e3134162ab901f038e00ec2f283f71a0a0e948128f9d1a1b014c9bb80689a0b155c80f8e81038e3c6401f8f9d009a01a43d7933d1a0a4a5c8134d05a03e071c78c848f294a5fc495945579e3251ac81185571a0a409a2abcf1907ba46c42ab95bf0d3a17949ef902b04120fdc6ba8d71234e5c4c386934d204240c496c81f907ae56b435e89ba9a0b3a042478f9d008235d46b88421024a4beca8c9275205a040c3d188412cfe07c41ee87b7203e56fc8e7938304b21c3c06b94ab0122568a680cf9d2a32503441b4cf986ce5d5a67ac1f11e3201043d1902702062094bf84ce987b20eac1c54ccb8082043423a9588998b0f8402397eb0bc21f9a657c6fd181d12de25b8fe499330a9436540fd86ca586c19c80fc98a71a6489a4c2f890a13ca589c0d52b5d2c3e4418812961b5f04931861695f307cc77c48d7815e02cc12c81208cf3141c98e42df8baa5ec20c7c2110bb60fac47341478dde303a04fc09f05be03e413b827504d609e412280e10cf200f46888cef01ba235c0c78d0915f252b46f98147056233e41058d2a95f319a433d8243086a3414058810329cd063e04f827904d6038416f8d110cf233bc06e88d701f219a433d824315f210d468280b12a32143c41e8b0d10c21464235818f1a352be6677827704ea09ac13c8245295a14546f987ef19d2050cc078cf891af0f7413b827504d609e412282430492106c21080b30162341400c801f008a047ca568cf519f237246f982b115c6051c1fa847b11ae529a0a3c26b04ea09e413b8df319de09140a38d0902522b3233cc09f1931063e58786750cd21da43bb8b1315f20c44395409f817a32bc00b809f008a007c00c83dd01f219e4334827704d619ec13c824301c202c421a818f0956145428d8401080e356436695a107ae17942c980570b2a4a620c7ccaf008a027c121827904d60384058867b01f219a421a841b0fde372c93a40a98a6a4a0204fcc53195e0114054809f031e040c334827504d6332c97d8cc5023e12e428d83650d9a30ba66dc059288d332e1ee977f25f633166628d472cfe3742629ccaf008a02a404f8407031f040c6298ccb1c12063a665c3dd01f219e4334840927e608e42ba4c5382060f74020867904ee09d41358279048a07c410580790f82) (q (ReplayFast.packedGroup 6 0x6a60c78055041602f20c7c36f1fe60dbc0c7915f00aa3dc41b8914903e20fac02c820b040e458c877955d0bb600fc0b5952b2a45063e02a836f1ee20dc48a4818f02463fcca7e87c70416081c99e91632aba43ba0c7c36f00620f3402a81a9060a040482c818f0af642ac1b891491fe6131c9379732835301540d4836f21560f3401880fb123a41640938ff283530dbc7b88e112156383c1de8113020a0c9c8a9905925b2535c218913c831f0dbc0d491650b2a3dc41b8914900aa07c41e783c50416081c8b190ef0c7a5f7401f818e864f0dbc7b890ab079e0ef41e28103020a41e482c41a986de0dc48a480550416081c8b190ef1b4a3fca02ac22700aa33640d490f7049a07c41b783271b8a42ac76b8ff322ca4c6c3dc91ab10862bb26e2ccd900ae1654bdc48158b2a0dd41b78dc5131616942d48a99102a2aba193c05519b206a487b824d03e208c419395b70f7a20ec02080572a3a25ea193c36f21563b5c8b28327138e5d7c3dc405599b243dc12681f1253633648168227079e0f1431e837506e249942c7826f04f60d94bdc897b143601544e3529b879e0dbc1e290ab1fe619bc193502da05a336487b824d03e20dbc2ca97dd00ae131c8558ed7108a4cf498d5235a4de4a6a816ccd921ee0f3c1b783c50af618f41088223205a165402b97dd21563b5c1f580dd244300e491a502d99b206a41b78dc500ae457a6e2c37506de16742cf8597132220544c44dc18b3a167c4c84cdd879e0f1431e8aaf044616a44c54cd99cce3c5c87b81a919ba1eb466c4cdd879e0f148d588432c262bb47cd4cd99e820dbc5ca8f70902b1a5c98e4327a63656dc76b41cba8824c6a0d4d0f7049a07c41198231044e28b44c689d3264601547a08f171cce0fac01e8a51080e2a240ab815b250901560d4828f21ee09340f895b70f7246ac42180551b823714692922129fa030caeb405583e256dc3de883b0f7246ac0d48327051e04449ec8cdd19b239fc1f58055102a40b43fa93e303954f660f895b70f7a20ec02b80bd27b24f8c1048fd4a6470dbc8558f711dae00e499150f783e20dc47be836f2292010485b824d022201e43de883b21ed56be0d88592a1ef0dc41b791491efa015c05e93e3041243daad1c9df05b227e2ac8ca9d131216a4550556d80764a12aa5d54b13420b544ef554b859e0b344cd5537aa6e266c4f982dd13b954dea9b899f05de2852a9bc2d505b22702726c3cf078a3932a8ec5a506fd4f66a5293d90b365192716c3cf077a082c7164e4dab523932a8bca3513e60b3450a5515a86202caa88ca43089e1174a7fca412c0a23f2a73c43b080e2902813c5d5204e4d7aa6bc37506de0dcc7078e110e21129e03c91e1094d29a65308a69299b0dcc1b8846108aa23fc9668a5ca98b1a742b754c18876140453742498b2a0eb2007c00f001646a48d5824896d307dcb3b47e787c21f9a5afcb69059a0b945af4e27823e389a99ac07109024cd2821c66720852bce2f2964c812f025c57940ef8a1203baa4cc3dd293105260a48a2307ad52661048616a92b12f405584c2a91b02c4b7080ac8493049cb0840978492025ca55545f888e448c961544ba8023dd2281c46f0a063072a12d4170b1550762378c1ca82f0fdca09c1b9249218e28c4d18906fd31462d48c50a81b1214a5553d380ae3fb29c3c27b0b1e078270fce1f07c20e2a32bc76505120d5c417882b1022237412886570e714d3e2c785910a5a1d1c1fe863e9a8b02cc6a29614a63b15d4104856ea633022452685a314a54c5e92e978110994bbe1d38c28915325acb0d489187d24e1a132c51f1122215413288a891071b6c34a877f0e511c0e25d93d68cb705fc2fe86890b4e195446588c5110621ec2a6865b0e05365e04f80f91b2d4aee370872ea5330a7c0ce4bd783fa4c5c9b3484f97ae213a946c68d02fa093caa59666a3271e4489a4b0f849e2c3c8c95281901e094a908c77106ad1c162cb8704a41b183c9a74191862a06428e3c32706ad47162d488d382fa23aa382c6210e0a234c32851ad88f6130a894c029003202b20a8c0e502a2155a48fc91f124a060449c5127902259aa884c031003e02b20dcc639037218fa626cc4f175a167c62650f3807e07fc03a50e187c25e32818c3e1071140be297858f06ea00d2816c32703520a3ca46502b885210c498c5029a29e5eec87250278a7a5ac2812c0431041408e2108c1c9953040c2ab8bb102223a148118ca91d0d35ce5858c29002e47da654ccab19520494748820b060f469c6b98306a0470f6c2ab842f226236447448e8d277639a2810c5e10cf9389e12c801d1c4d31e663b8c790eda30ca80fc8072ee902a620d80a89a6315f469894009fcb1adc35a839c9f3b0fcc1d4954c9e33014c41883e70afa5252740c5872d6539161ee86149c8309c4136814a8c1b181c30683d6860f1c941834d459a8a02ba71dc04707be10bc8844e1faa065e62692ce1f06de3ed47818041079e0ef41ba802d078a34a46928e4106fe21043e18e450c2a1844a0d81f10e4238ea722ce4106de3ed478183cf077a0dd41b98d291a4a391430b87210d3a3ecc33e870d2a2e3ee2722c36f1f6a3c0c0208e4106fe21043e194249c8314d4781836f1f6a0f3c1de861500ae08242a18fb09c772f3c03c4e37a84a185a716c7210c2d38ae2ed81f70c01) (ReplayFast.packedGroup 6 0xdbc00f83711bde469c7168d97220632ec6fb8dfb037e014c67d94292a85052602a83cf077a0dbc9ef8149234e082c30a86170a6a1bbc7a98e2d1b2e32ecada8dcd1bf614440b58cfb03ea044caa189230f8246846078311100e06fc1db92cf046d3d4e105836f0d621acc6e7826906de07d467e4eb3879a007c01886db23ea4f5c51080b51d66288a726c6db17f1386e0f88055153a386c5168e4d156e1d8455f86db23ea493c51089ee9c9b585434a89ef25b21b845104e1b845e4a444c6818113dd02fe01c92b3267a02fa70cc3cf079a0a94b8383649afb386455d8ab70eda28b266cccd9151a2a443b48a889a37251449f87691281336666c8abb0eea2b0a66cc76f0ed62ada521ca4314ae1dbc5284a2180aa0b344cf8a0d0eca1ddc50b963514210be6377805513360be44f787650eee27d4b1a89f08bc71b6c5fc8abf0ec22ada2a9c9e70ece27d20a4c05506de154c0a48243048a09ac13a86690cea365c6f28cfb19b20d941aa89f913be24ac15882d91af628d408d872a8aa70f3c1de93df06de0f1467e8cbd1b9e56a4706940f1a7909a64e189b90eba26f20a4c3cf077a4f7c02a836f06e205247b28f451cb23d5401d85530c2e09a48fa85e31ece28841b78f3304660d542898a229443145479993b11ed1178e1b783cf077a185c02a82690c220f341e280310dee288455d8a1505623c7c07f81011a360d2c2758e191c8235f22a9c36f02923d541e783bd27be3d1402a8375005a0f1499d85e303e6386c2a989b91e660d54516822515e6274c78482171edd386e0a4836f00aa178c1e283bd06ea0f3c016933b1ece3d541e6837300621b6c92d86151442466c0808f1f021e0ac4b29892894430dbc799823306aa1444511455386de3d541e783bd27be3d1402a83cd006207cc2a9899f13860ac43b2875d1e3e26844de8101054a586a2a9c3cf077a4f7c02a860f0aa658541b780550c1e154c34a801f06e600c451045538aa62bcc1128bf99c9a1d943bb8ac68aa70dd41b783711ede154c1b78f09042e275c3ae89da8bc70f3c1de837506de0dcc1b886e125b2496c34a86150c8247d44448af304f60ce47848f6f0b26085c5fc89d30c3e276a0a4c3cf077a4f7c02a837506e2178c0a491f504d2183c32086e111122bcc96c827b0d2a164c6aec2310b9509a61348d5d046628b26aec2691aba1d5c1198a389abb09a41198a3484d309a43b28771159109a655f875b157505261e783bd27be178c02a814904d2184455d8233145a1db455b891f8b822942134c149079e0ef49ef801f0bc601541e6836f005a0f1401886ef1aba2bb449f8269123e594c516929129ee3b04059491f879a0dbc1b883552ca6435475d910f2222048c01f80530a22303c1d794731fad05261e783bd27be178c02a83cd005a0f140a48d5d15da386c48f877b0eca1ddc4a08a8d158e3ace8cd9652923f183c1e783bd27be0154759923b0d42247c8cd823314621dd4511491f879a0dbc01881012ca624a44959033045e247a759c05506ea0dc47268225045e2bcc2e595d10b25393651c875d1461386e00f83cf077a4f7c1b783730062585434a8a21886a2884059414980aa05241198a1b0ee2295a70cce11146a1da45184e118eee1dc45614149879e0ef430880550b82101c11981490ef6383e3bb8a8c82930f3c1e683bd078a05243b78a349a3717042da954d044e49a4ae14cd9879a0dbc018810301fe2752576c3cd06de00c40818aed29d24444086904095db0f341b780310206045c08594e9209d09a60f883cf077a4f7c1b7837120fe423c74d90a11b32365484f803f022e01e43df91df0a1a1294b2883b704d234922f1c055079e0ef41b783730c2a185c92d86db10ee26e44e187650ec61d744d089af2d3e26f202ac3cf077a0dd41b78373005a0f1402a8cd90bc6383c8558e111ee23b5c8b1803915da16549ef90ef0c2a185c716925b2676093436986e10db6454c0ff95411372267c4e182af02d65ea48d78ff295db0dbc2f18f711dae42ac66c91631c22383c5768055079e0ef41ba837306e2457c68d824d0c2a185c6f794ab0db607e4a1289b9039634762cf89b49a370dbc66c85e322c638447078e2c8bc7178c11c85e30b2a336402a83cf077a0dcc68d8d1d1f32185430b855f24b61c847a986d30dc21b6c12681f3134e26e44cf89c30b6e0abcbd389b48bc7178c733803d1f2a33647cc8d1d1a360dc45768055079e0ef41b983c50c2a185c6f7853529561b6ca0991891f35178e02b80bd15da027c70c8e1b00a6010402a83cf077a185429a837f106e210c9c48e4d0bc5386e66c8cdf1dfa178e71685e29c33010402a83cf077a02f4a2b861499b33364576836f1c3242aca2d8ed69c33049466c4dc5825e51ca66cc05506de00cc00f8f7119b214d429e85491f2a4de47a94cd986de3dc4733803d06fe21043db836f1ee22bb4733803d23823d02576c36f06e23df48a48aed024a45ca576c37106de45247be90b71c36386402a83cf077a2bb4390824d0222519429a861495db01541e783bd0c2d06a6aeb84372925063e3ea88011d6501560d480551f0e3d040c783711efa399c497c03d2f4a470248ec935080e24ba02ac055023e06a402a837506e6347468d8711077a0f3426183710a2a11141b88f7d0a2a539c7c74327877a0dd41b987112279)))) (q (q (ReplayFast.packedGroup 6 0x414c02a8269061a0cfc28a9560861734741128327029201541b7801f00620c3c188830b17762884134830d0db643beae280b49a3b5954112430d935e1dd44de42f98616478a112c22528620894193814900aa0dd41b78cd9046608d42038d1d0ba2414c35282590aed0896193814900aa089417c830d04663474829c36f14650c361b7830d1a3a2eec510d07314412eee0eb960a970f0f3c1e2833b86765ab217cc2f9054a007c018938490270a9419f92430e950be6152822505f2047c064836485f30a944678225054a0be41ad830d054a0c9c0a48055079e0f341de836f0066007c1e293c51026102427a822d046a17042dd819d17761b3431e864520e6198c3a58b8722ad204e19380d7069e052402a836f09fe464c34b8b23102627cc4e08aa520e635260c190ea90270dbcab3881320e6346e2fb89b290273db48a7829d1da50be61e683652c360ce4b294225844a44241e6803125ee03ea112d109064e16540a4805506ea0dbc00f8373006202d46298d1b086208943b4875713e22b1c19f923705460c841178207132215dc55085f72bbd089602a837506de0dcc4f98ac3051a1d743438ac9067e48dc1518321059608bc112820704a2264c17c857710262a943fd81810fbd346e02a9109003e00c405a8c531a360dbc3d191fb06b60b2411983209a3b27044de87691371326634f80b4982713ac9224a219eda07d48754327846608d4193814906ea0dbc1b8822d193228cc4b889971826162c68e8a2098270f3c1ba83c506e2304c31e90ef06c932661b789b9146757a40fe8d48864f052402a832714660c3418882fd06120dbc11a822d1246582c64c90eb209225c44bb81df12e5326632489b90bfb2a742fe8aba9777582c1b78f6d21d641240fa897094670c9c0a4801f006208cc11a8923177622dc5198c9897772eecac8492386ea0dbc019801f0ae615bc12d819c864f0dbc0a4915b214a43dc119836f1ed60c9c0fe8922864f0dbc8528e011c0604140899053229a46ec193843125b143de02a830d0a260dbc0a4915b1ed607f44d78407134d43be137858ea09341240be817f13d541e650d85c11af940b62e08a56923f247c6be4df99bf22b0c3bc8a909ea7007c01880b29d674e648f880b29c3711445374c958d3e32523adcac70eb62b0a704c34b245d37ee15491c28ed71dac5114df98eda1dcc5464dc186ea0dc4514926512f1337655785a31531304e1e78375078a0dc49c34aed9b822bb455b48158d661b6c96c459f893224d22cdc36f06e237e42be8e0c84530dbc1b8910f0afa4462111c6970ae905260a48dfb044633741b883750b1601541e783bd005a0f142cf82290c2a506c30882091c12304c40a8a9d0b32166c55b9239131920562cb88150b3a48e45504c1383e201542cf8cdd06de44548ae8c1b229a3dac70d81170c42304c87e4e09879e0ef40a48dfb044633741148615041207c430880550b3e00b41e2837528360dc42c5836f155a2a64704911522ba306c8a68f6b022e43f43e08807273e3fb2704c8150b4648e45574cdd86e20dd42c5805506de09ac13a8d971bca37dc7008e0b06ca0d547044229879e0ef402a81490446337430b8def0b3e37ec1b994ab205a08a22cfc37106ea162c1b78df91c063d4c70642298292015466e8def04520b6e019801f116e330c0ce4229879e0ef402a81490446337430b86e106e20dd42c58dfb079a0dbc01882691d662fe483c8229158e285c2ce911522ba0b6c16a92250c42251c4fa810113b60d1cab542298eba167c508822903be275a83ccaaf0eba2aca2cfc36f0eba187c4c8859f22b93ace02a814919ba09a41e783bd0c2e1b8455b8abf141a1d8451681df045a274a66ec37506de4c743078697046635f2576c5a1131928868ae82171fd90be64e989d70ed22762111cdfb029201541e7836f078a0dc4ad48cdd0446380483c82f9282640b46be833f06c90be683c814906de33741118e0106e2450c6fd9115078a0f3cad483cd077a0dd401680310c2a506c8d8861103e2595c60d86ef1ed6386c57690fd0f821ee441391ab05f23acc2c7827b1112288417a922502022fdc7f64eb383e201541e783c503c218f431c8889044a3acc5108775146141e60a4836f19ba088c7008dfb222a0f141e795a900aa0ef41ba802d06e209bc2c7863d0c7208447f69079205a4cec30a91b103e2306c7b5816b15da43f48d78ed0a0f30f3c1de8617044a35f266ec3cf077a4bd2111c3c5079e56a46fd83bd06de33742bd863d0c7247d4877859f0b3a165c55089911422088c1149563137a41e451850ef878a33742bd8dfb079e18e48fa863d2b520ef41b78ab7141a16642d08a9d131a088c1149563137228b483cd02d059e379266ec3c5079e56a46fd814900aa0dd41b88cdd155a49942c78bbb04ee06e454e902d14a2101c66c4cdd9bf605241ba836f003e0f141b88cdd04860914135827504ee3794af6858f06ca089caa58a0899bb0f141e795a900aa0dd41b88cdd24ca163c5dd81b921de2a848168cd9080e41e266ec3c5079e56a41de863919ba558c81691cea1df01543b485a9131240b44c9507994aa16a44bd502d879e0ef41ba802d078a4cec36d89509bf7052402a83cf06de0f146fd8e03205a40cead48e0ca05b0dbc1b88df90d6a3d4e2be8647155937ee0a4820b079e) (q (ReplayFast.packedGroup 6 0x94c159c14906060694112805504861a8440a8bf9145a090c35088150062040c1e680ff06de1d8450b82d10566090c350881506de0c5412c8a211385094e0d28103044a015400f803106e202d40568d6111da12cc1298a1f08aa288a476c1a50bc7040c00f8031016a154e34f836f06e610d218ec4b3016a06941128a3102920c74181c6a10dc20c0c394431d82060f341b7803101fe2844168825b0567410484781051ea9096e1b7831504b223b2129c7790eee2a220d2c25b034a094c159822500aa0c746be87770ef212e4544431d84b6069412982b300aa0c7425c84c58aa62a3218ec25b20590c4e1ba836f1be1096e18981a504a60acc0a4805504b612e44418317898a1dec3b28a9484b70c5c12d81a5044a052402a837506de00cc00f9431034624d434b8771123d0c5e02a81a5037e0c7418b43138bc6069402a82b30626096c49a8771044a05241ba836f0066007c75a8697123f247c2b745e3834a0154189831784b624d43b885e284b7094c159825b062e047cb0a431784b6069412982b3044a052402a8d7d00aa12e418b86a124b20b6a476ca211379096e112805504b635f412d81a504a60acc02a84b90ceb154c7078a888aa71dec3bc8ab685b70b6c54a876115190b6e3bc8767158d096e16d825b063b0acc12984b9034a01546fd831c898b2afc3b38a88863b26343bd898486271ac4129837506e61c4413591c284b70b6c34a82b304a612e412d8535034a052402a836f062619d46e6872906324122189c6950d620dd41b783730e224b6444186e10aa6060486a82cd14061d9c50b42db84b60b6c4f98a57062647fc4c94313834a0a240a4805506de06048758313183616ec55d8ab10c8a48ca189c0550c922aea16dc25b034a094c159805505b61dc41b789ef05ca060408f90d485b7069402a87711255096e0d282530566052402a825b06ea0dbc25c82db2dde2a043bc8aa085b723b4540877b1539096e0d2805504b62a943b88a9c84b701541b781490ae608940d288ed1c22247a0d2c225029201541ba836f034a096c2bb85730d3a41e212dc225144e069412982b3044a052402a836f145a096c51a8d7d0bee43ac16d8979030205fc4ef892513410b6e1128df284b70dd41b783730972288c3b18775147228c435988830e220c647029801134106961598033003e096c16d8313062e0c640d242db85b60c4e112825b00aa35f4189943109890c4e019801f2c6d0b6e12982b3044a052402a84b9144628b43b187751472220c518425b84a60acc112814900aa096c16d84b90d3a1ca451186db061b28e43b18a2c85b708940a4805506ea0dbc6be86970625096e10382b304a60474112814900aa0dd41b782db061a096c189d0790add0c3651a80550066007c18e819d198628c43aa919914710b6e1ba836f2b920c5c5dd4253856608940a480550066007c12982db146a1cb418b8319061a06740d2869d19861c9c7268a2c861b089416d8a3502921cb418c832713410b6e112814900aa0dbc16d830d0ae6289c81486f322b628b42cb85a51b810c361b7805502920b6c4918b81044a0c344768a2721ee25e40c0817f062543de2e38a1a8627268418989de85b70c3402a814906de2e043779431044a00cc00f84c5040e0b6c0d244c580aa00cc00f90791436171c0d1425385660dbc02a814904a62e042628313061a081c1b780550292248c3b888ed153a27bc0c0892b8bc62632491d0eb0de643922f1d1ff14a1131602a8771029213141b7805502922e043b886ef044a00cc00f85e31d6a247c49145e38066007c1868cc312560692186c0550dde0c32129c2b3044a052402a8033003e094c87b872d062e0c6488081a50d3a178c393510182921cb418c805506de28844de8777137143de129902d861a015268ec37506de05f40bf89f3154a0c3e3528576861b08946be425385660c34187893504a62496189961484a724d44f98289124a27cc0a488ed154a1a4402a836f132606048758d1d05561b4452b82530b76203455d8ab1111a191445c4d1d86de0dcc68e8d498d3210d268ec01f00623512476c37506de23b249ac14906ea0dbc49a8697205a15ba49ac033003e50c40d18925a3fe295a187c033003e0c3c49281a5034224ae0eb88b6924b00cc00f8cc328620672476c6970aed0c3e18689c102920c9a186c2b302920154396830d0eca0c5c18c8033003e1a5418781a5098b26e4193c36f14410c3615981490e5a0c5c18c8033003e1a5418781a50e4e1b6c1b789c313ea0c3455485f91a910c3e1ba836f0ade15dc2e1960a861b1a540a487270db62afa159c2250292015449582b3061a250418787730ece25144a386950db61c9a187c30d12820c3ca188924861f24d400f8031049602b41868941044a24ac02a91fd128a1dc449f430d844a24ac186805485670894495805505662504186c777127d0ace112892b00aa0acc49a877b127d0ace112892b061a47f447684b312620f341de837306e20acc13892c308a624ca186c055079a0ef400f8031128a13143b6894118a64402185cab7157e1d5455d42698ebe2ada112c149044a09a4119823513720dbc019952d144109a61128327029208cc4dc822d13a608d44c6826905360d9419c81df141909a64dc836f177627bc0be90eb03f64352112c2251a3a0c2c11981490e5a) (ReplayFast.packedGroup 6 0x28f2349c34f052e1ae4528837506e61bbcac089070f2a2314466880f0f5223b44fd86e7246e268435189e3147a0b943494dd788a2117ca7f4dc18d2a364640a8d7d84d6580a2dfc37506e216fa6bac2430d4219f26a4c10b0aad346e170899e9987330c5344cdd8db61a549fa4cd9943e113c50e46758bf227aa18bc675144628c43ba8a2c8293052418b8a2299331f7c53496051931330e546844f14f1326622d8e1a8ec70dd41b9870b0cfa0f3401886e10e1203fc3d1426984d21d8c3ae8a8c84d309a45444c9586de0dcc64a4c918f064a2a644c69f102931a64f7817d1371304e3ae8775152924961ba83710372162a314c629124a2afa314c6230c522ab25fcd0df03e63d424b4ca8308aa29d2226c4c909a213344b4844d14f52f0e19283569173223430f88b88d4f0dbc1b986a708692eee53585f714cd2e1e0cc830e936726cc4a24b81879e0ef430894f10c2d2c3e0d581cc95430104a594a61957627bc1728a2c922f245ca8b4a5d948606044f785f713e5290e4c985f7131906e61e7801f005a009c1e2803106e206e481786388447170411149d18b3a26f24d9c033003e009c0188bc30bee24fa187c37506de0c3a4d0c37506e6090caac4701864a1c0248fc9a105ca266a48bc91f2b45241e35886b30f2916664838ab7120e2ab42cc8a9c920f33742cb859d1541170e2e189b292070dd41b895ae8b7f06c42df858e8fbf29a43ef845f08ba2a323efc9070fbe245a47fca431206274447f4a439486274422b8a60948729bc22e8a5c947328e422c8a6f08c229e251cc907122e11544814a17879a0dcc1e28371088a279e96180d309f111361b9837101a6113222cc45908ae2a324e8c453089e241a112c22502fe28d211dc17f04762b224d9c3cf077a0dd41b782230d2e064c30b856e92cf17f44e08d1b137117f62fe85fb0bf22a92341c2930d0524d619288329257133c53e49258c422aca491c61f13a1247e17282d313b923b6147832505a64842471c59502fe1d4c1ba8371191216d430e8a4711c61cda447c32505a60d5a442cf550dfa3d9a409cf370dfa3cc2111c37506de088a19ac3352f5120361e89550863b09e418e424f867e093a0a4c4ff02911f7e22d94cc801f041400746938d2609423d5c3731ae91dce2d487de8edb082cb07476b86d231a2186c34f06191d963b28c908eb70f9cb80430988f60c223acc3f525f91d56020837e8d9b0fdcaa645e387b63642030c3fb00c105fe377817e8b7b0facbae454d83f65a0a262c3fb2ea10c761389742861b30f46eb430b82123d7a184c3db2d0d0b0624782c085b30da4b62419b822a066a168c1f929950a2e1ba83710b7905fe02a817f19b2101c0bf8a5500aa1da4528417f861a0a94358823b06ea0dc40bf8e1906ca09d413d833f06722e1c96c943113ea285c2c9867f0d2e0b6452d91ff051505fe184840702fd060e824898912ea060c4b8428b957e26545598aa913ea17dc1458181161d05fe11d8a5b061a08d435880e5013e38b416583cf078a0dc41168233240a165440982d101ca50c400f803303420c2c52889a7017a25ec2fb817f1e9d0c2e4e78989136627ac145928c8613015452180e5061a0a9402a823b0616027c19f86b1079e0f341b983c506e20c2490292cd0d9a16ec33197ef0e9613d431e80c7178d0c2618682a51012015411d830b067e0d9400f8031063a131418480ae898b279c3b789ee863b092c7a9430d844a01541868225080e286a18ac1370aad0c36511876f14590c2e55f876f15290c160c98572849f0f3c1e6827f06725fda11dc23b00aa1ccc185875d0eae2b0a11dc055060a0c3416d824f28620c544f98693240a5a7c2ca823b14ad0c5602a830d05b6093c3458757060a4814b4f859514a208ee8ff85bb0475093e535875714cd08ee02a823b154a2aec4f9899315620a2c0c0861f11724a04447423b8d561d5c36a89ef153a2634556823b0516060428f83152c0a29dc20687ab101a221412786f50a990c5620d8f52861b0c343ab875915110c3655d876315210c161128055146a1d5c51642b3a46e2852112c2b300aa08942038a5685b7007c0188c531012096c93642b3856601543b8840714a10b46925863c8567089402a425b86de0dcc25a8d48834b0c148fa4149862e0c32072c14901ca0694081801f006202d462980ac84a700c408183cd01fe2854548815112d108961128abb0ef62a42112c7710ee62a220a4d43101cb089402a8d7d04b6069418a8253142205240188103079a03fc02a836f098a466c4b380e51af6205418e86a10bc5094e129902c84b7089402a8d7d044a094c5184149844a01540a48a3114721d5451a825b11da08940a4825b1462015451c8755146a0b6c0d28103003e00c4af5425b80aa08940a48a3114721d541598a34829301541128bf902921d8455f414980aa0b4411282db034a05243ad831d04b6178a18ec1a50206007c018831c8eb706940818149003e00c418e872c862b069408182250292015400f8031062a0b6c3b5875b05a11dae02a8225062a0b6c0d281030292007c0188a3114721d5451a875b8dc20c0c87742db85b64cca18ac22500aa0dd41b99237062a1d6c6fc8a310ed628d23adc1a50206052400f80310606326218ac1a5020646641e6803101fe304c07d42d18eb61db43b08ac884a7))) (q (ReplayFast.packedGroup 6 0x93e0a6817f0e42052402a83cf079a0ef41b783730d621a643c3824f086a130c08f811b013e4ba496c414d8e42052402a83cf079a00cc00f83c51522170c5618699054a2aec0cc880918da05343c386cf093a2ac44c98a17159213cc31c85c113e6068c226861f154a060488245c380aa1c84548837306e2186453d92cd0b851866390805508aa2a422e1c4611231167e1b9837109e2111224ec3cd077a02ac26186a685fb270468e899283bf244c2fb890a829305240cc840704d105260a48055003e00c43c3817f045a08cc4ec89c1093a50c405a82fd03be2852189c36f0625127619f82a50f0e0d9224dc36f2c1615cc3494317862e29ac4a2849b15210c5e24e859f12610bee1e783bd0466185a0a4c7210292066211dc5c10c2105260a4805504761e4c17d8a1711fd0bee358823b079e0f341b7801f00620dc48cb83ad04f21b0c96c86ed05f60bf405a414980aa0f341de823b0f260f3c1b78373078a0dc40a492cd25ee0eb427984d10b2a170411980570c32259c7c5414980aa08ec3c982a50066007c01880b30d362e04b0a856f046a4da202ac1490332101c02a869f04d30dcc1b88c9914d21f7c546844f259a29e202ac1490332101c02a880f09a901560a48199080e01543c18a1704d228e40518c99198509a60a48199080e01543c18a1704d228e48cb8279050a1d8a134ca17123a250422a893280ab05240cc840700aa09a440785c3029206642038055062e09a434f87231189170e0a48199080e015413486b30db6190418b85c3003e00c43968553062202d2342c37506de53120a4d6550d2a364434280550e420522342c6850d620dd41b9809f0e1524a666c8a228663251c494893f066224ea441c5c103311a1649591c30b86027c481892b0d0a1b4c44189570d2a0f341de83c50ea61e2c38484090ade02f43678a170b2a16ec27989390206256c4c2896d1512280c541833186625e9a4c2c3711a4a3ce479a8cdb1e6d25b62848e5f1e1e5da47bf495b942e2a54536844f14f924e63a989030da6255c34a86b10ec6251c494893f127224ec19897ae8d0b1a148e1492b92560f3c1e683bd06de00b41e2878b0d8e2d84204492b8b86220c02a87211255170e2e18721880e06622e1c95b0db6170c6be89028b8725b402a895b0d660f3c1de8375005a0f1418b809f05164cec39085c292db256c359896c92b7256c3838985013e240a4c2c3c512b61c641e6837309aa285c2a984f3013e3854142919718b525b604f8e1492b70154134892b00a915be1ba836f0b8215ba4abc2450dc2240a33ac9ef0cea266a495d6550291247e11b941511f9240e358869525b123f6aa589f91a362772462cc910fbd20ae1ba836f2ddd1d5e1e683c50e7a13ca360c9851302133c4a4424b8d8228d412589de8d831b044f982e113811b06174891e862715cc189960a849f09d412742db85b62b0a349c183183509a61348ac718262afa342c7090aa5135618b879900a913462688a95125625b2268c4d112b613344ab44d189a21354537465b93222e2c4ba4655879a0f1450b84f28c97290c4c4464186ea0dcc6ba45c3879e0ef411986150e590cbe1b783732d950b6e55b85fb1379092e12582ef123d0aa6340829329b21b02145c69d102906660cc83bd078a10220ccc1990516295416d82a905260a641468a1b11fa278c0539197147a032c2288a4085530aa452a8a5114b61d7402a85c306ea0dcc1a787950d0a230c466888d0f52192c165865513f60914370832f13c61a8433e827f11110cbe32a89fb0dc20b2c52d83cf0066007c01383c500620b8c1708b79134e12e4320920d0c7e271c5238903065e292a32ac2cd059e278c0c889a68c970cac3ae835685b729440cc828b14aa170c16d87530f021e2452b8a1b0d020a4c36088cd0f5208c411589a7138e0ba48e345c386ea0dc42ca859d24ca292a16dc0550eee0aa611a8a1a85170a2c52d878502fe370452b428b83320aa41458a570f16470a145c19905162944525861f0dde05fc3ab85c30f22291c50d85f70b2e0cac3259568833329444bd865514aa0b6c52b817f0ea61e443c28a1b14b61b541958199124a0cd6bd58a4a8333195452a82db14ae05fc3c88a1b0f0a296c19586d512f6294414787530332484441588dd15821cdc4e3861f11c6292a0ccca5112f60b6c52b865514aa05fc3c88a1b0f0a296c36a832b0cb6278c2ca875305960ba4b0a89a7033217344718335138d196e147868d05ca240490842db8caa295400f803123fa1e2c16d9767016519564bd8a510066007c35c85a90d261744523865b14ae195402a87770eba286c52d833f05f2278c45cc1a3292d195652887530f02195452d8925118622e4525465b948e29442d483cf077a1bbc0bf87692b0217dc30888cd0f5223143c48a1b17e2196c47689e3134e27ec18091f4918b294452d89250372292c30f91848d271a4c528805502fe1d7452b8a5b0d3a203e04f88148d2729444bd869314361e3c3c48a5714b6560446188dd158208b44e346e78bf6194a349c75312f60a5c52885a906ea0dcc04f869314ae1a743c08a5b06561a1446687a906ae203c70a867d0e120b2c34e86e713c62e1c95d89a7059e27ea407ca51079e0f1435a95a91ec6390c30f8a4a8dcf0b2c34e82cd05c227ec4d3860f25751a163608685192a) (q (ReplayFast.packedGroup 6 0x7c42bd80c300aa03941e7837506de007c1b983c50d0a20ac2e28cb1131a0a2c31c89950c3e38348b0870b04a707ec88c40c7844a07c4061805501ca0f3c1de836f0c2e031c2e28e011c063852063c3cf077a07c430b8229003e031c658824e818f26342bd805501ca0f3c1b783c50516385431c80c71329093e02a836f03e63732114c05501ca1c6c1b78de51bce38520dcc59500aa03941e783bd06ea0dbc1b983c515da185c6f7869d0e36065411495a9037238543c1923711fa3792114c05501ca1c6c2cd82291c2a091411a88fc844b16540efd7b9018506661e6965282b3044c6e241518c52274c314892313b5030e0618a3d02a2030c51e951114a2015407287530f221e143c58a1b14b6295c19586d502b2489c4bd83350b6a24920acc05501ca1e2c52b878514b61b543c88a1b065629441e783bd06de0f143088a470bee05648ad819911c6271c31f862322c1066652d8a5100aa0f3c1b783c5149618e40adc61f22c1056652885950b2e249452541519bae29520a6c70925b105260ef89188267451421d9154818f187c70640c38186015407283bd078a555a061c05501ca1d4c1b783730aa60cbc21a86a70d32295c52a8a4714a2278c2d18b8b05ca0bbc50d8233134d015639080c300aa052411281990f36171c0a840c38c3201540a4822506ea0dcc1b88151049e1b0c06187210f2e48dc09992cd029a24a414780c714ee29ec539893513fd031e02a8149044a054412786c3120e031c06187210266027c96c86d306e20dcc966814d12520dd43cb92370b2a1d4c0ac8653115a22d443d87a902b6113c21084250dfe2a420adca6b11da27f20acc15914cd04ce0a48055044a1c843cb8151049e1b0c483837306e2027c96c873d088a23fc1ba8055029208940a8824f0d860dcc3908797246e031c1de83cf0c32184448383cd06de00b41e28435292a52a42268ec481871c8402a89930c32262434480c3129205244bc898d018e0544112824f0d860ef41e786110ea60f341ba836f06e606643cb85bb246e167c4c5897713021ab428f823d0dae0b4c762881f11b22154206897f2e7e10d2061c0c702a201540a48225049e1b0c1de83cf0c32184448383cd06ea0dbc1b9802d078a0dc409181330e421e5c91b815b088a094c061899312ee1b044bf82d31c6210d4a548ec484a7094c390813302922874511814d08ae23e2061c28f04a6030c0ad837500aa05241128151049e1b0c1b987210f2e48dc0cc85bb018e241c3a9809f25b21b4c12d823d05660b4c132888f0d12597a132c3290c3201540a482250ea62a041328a9885670ca402a8149044a1d4c5588a9104cb055c5f4425b8652030c1de83cf0c3201543088149044a1d4c5018a0902ae133c7178be884a7054402a8149044a093c1b9837102b611141ba86c30e421e5c91b861914ee287c53d898114e627fc194828f1065056e0a48055044a1c843cb812302a2093c3618907079a0dcc1e2837109ea04e639e92c304f24b62099c15b026601540a48225049e1e141b98371027214642224139884a107c21080c7049e05442ca861900aa0524112875314ee29ec5398a7d0d561b540cc86ff0b76236453a861f04c904ce0ad841b0246031c0a880550292089412786c3077a0f3c30c8611120e1d4c1e6837506e600c41b881990f2e12f42dd9237020210847118e2120ce4b6439e844522ea287c4c08a75026604a409c8be882b7108420d81230e4210dc0638055077a0f3c30c8611079a0f141b884bd09ea45a421d917482b3113c54440c780aa05241128151049e1b1c0ac80e102b205341b88373259a031c390861914ca29cc2278a80829b054402a8149044a093c36183cd077a0dbc1b9843501461c8426140c78a9201540a4822502a2093c361890704f24b640ac80c706e20dcc9668619079a0ef41ba8033003e2eec1bc8199080e1e5c3ab84bd246e056c0a6869b0142068c210837121f243c49d89082829b00c41e6810100aa0534129415b86ea01540a4822502a2093c36183730f2e48dc1e683bd097a056430c8033003e5cd40d1825901421a6c18b82531d7e0bac12d415980aa05440a48225049e1b0c483837306e2056422292c304f24b6439e85190f2d05660ad824f02a21864159825b02b206ac19285f70ec62a62192c24f02a21d8c556425b8c32052451685f7144d0566159815b00aa05241128151049e1b0c30c837506e6056419583250e4617dc5549237140d056e30c80550c95056630c82b303be18640ac8a7308ae06642038a8082b3093c0a8859500aa052411287530a9217dc1ac8a7702b605642298a890d36096c5dd42b38c3201540a4822502a2093c36185950ea628d44c98919154a29ec3c382b30a92115c2298359152229ac0ac825b12890ace1ba837306560c941598ac88f0f01544c9824f02a206ac55887638b760662391c37506e60cac1928abf246e283234dc61900aa26ca349d7931f0518660a88883049f01540a48225049e06622e1c98d161e2ab2226c14900aa245a127c4070f3505fe0be89ec82a35ee40cc414d8bee2a24506815112c505261de83cf00aa052422686a30c221c8424e814d02fe093c3c9823312ce08d411697651d8a47d4a9b444d80aa0524390814d02fe093c3c986b3079a0ef41b7837306e210d426180a3013e4b6439e84451471) (ReplayFast.packedGroup 6 0xf1431c805506de0544129417d818616dc4da805501ca0dbc1b88e07228a05f40f191611fde579c263417d80aa0dbc187817f21d5031e0ef817101860154072836f0066007c2e581a1018e259c8758183032206b414d836f00aa43ac17e80e5079a0ef41ba83710c6a1e24bb28ec5289a07cc25e89ab02fa26ba0c8c171018e077c2e5805501ca0dd41b881910f29031e0b8801f006606840ef85cb16ae015407283cf06ea0dbc1b983c506e2064c0638e05228a43ac38581832cae09bc2c980b71fdd031e0b881df16ae007c01981a100aa03941ba83730372090c35092910e160984063829f192a0a3c47889ab08be26f20dcc17103be2d5c2e58193003e00cc0d0859500aa03943a9836f06e2060c33a90e3049e37340dc92d90da61b8438490e5051e26f44e1899f29c60abc46188dd0e721cdcb36907e837305c400f80330342060c12782cb0d3e247c0b8805501ca1e3c1478c991379064e02a80e506ea0dc43c181918c6a08da0bec499229d05c61b8817106de07320b8c171018616dc02a80e50b7e1ad42038033003e00c411980c70f36068c134814d0aa609e4135934909760384a2741718186101c0138aaf15060dcc1b8896908c24b3448740c78486015407282b30f35009e01381710186101c24e8268804f05c4121857b00aa03941b7802703721c6c70a82731c06595c2af819102f9009e0b882430d42205401380c70af601541e7836f078a064c31c915b22c206f45c381918322172a0dec9b90c3e270a0b8c171037a08942bd805501ca0f3c1b783c50e321c4c1258e15102a56a4706972b045a0542125c36f05b906f60de8170839b0eb406141bd81860154072840705f61e6a0b8c02700aa0dbc7b68ed30af6009c1b780550326456c0638171020606f42e58371228a381c70280c301ca0dd400f803100a600e4b9c87b90f7a210c3d8806701ae02cc351857703c64584b12840708b106f61b7837100aa45140df8ed300a600e4493973883270dbc063859504962bb42b9819313a226e20b8c02702e106e612581b904622bb20b8c0c300aa03941e683bd06de007c01880b5015a101c0b88e051c0e0534261879b229e4bdc85380fb0a1e4154084891c82e3015407283cd077a0dbc1b98171086a1c642614171879e0ef434f86a30c21009e15485f1018e01540728753004e2adc4dc8b8713de05c457681bd10562e2c1198a60837b15ec2f882a9004e2adc06389b9170e05c457689ef00aa03943a994e311961fec0bc85c2835b101c3c9417181860dbc2e28304804f0aa4061836f06e2009c2e283ac804f0aa42f883130186009c11682270173056c145840709a9009e15485f1062620ac0bc869d15da15ec02a80e50ea60f3c1b783c50c7a009c5c38233040e06f405c897512f225cca7188eb0c4206b446182cd05c63dbc446948902e215fa0dec3cf0af60f1431e805506de28c44f889d70c420b6c88c8e0b25b20b343708a10817306ac02a80e50ea607343fa87fd111a2334b9297e7138a1964310857e804f00cc013857b037a0aa42f88313105605e4063805501ca1d4c4de897102b6265c11b829703560a2c310877306ba0d8c4e182db0fea0a1c05c865c86272bb406380c300aa03943a984070f3608b411989bd12e2265c14b81ab2f450aa6154896700aa0394112849285530dbc125805505520c4c70080c7156e26e4112823309aa322464c4313818e15ec6ae89b885671a8440a84d4855317c4159861f0c42092c2bd8033003e0c4c11382330462273c4ed82a90b9625cc36d864111722712189c24b018e15ec4e189970d661b6c11586410b96126a159c57b04960acc06182db080e053413442eb807234320a6c05501ca0dbc1b9869f029a10d216ecb4304d10b6e02a83cf06de0f1481942b380aa0f3c1b783c51c02382c2e5822b0c790aa6061805501ca101cb954225880e030a063c57b03e2031c0be824b044a17f4132428f80aa0c9a132c05506de456c2e581d714410896063824b03e205f42bd805501ca0dd41b78373044a172c1328e051c0e1c2c76281f303ae43aa132c1d703f607dc127c05501ca0dd41b783731b9a43546e7870a849715ec2cc422580aa03941ba836f06e6380c700915b0e1644541028f6a82fb0f3c1de8614818f07c41e783bd044a185c11280c7037e07c402a80e506de007c1b9870702fa2bb4658855f1c0652aa0bec22900aa039438d870703e20f3c1b78373078a37bc127925b051609ccad48e0d1b9e595c0be8c690c3e27d2112c0c7037e07c401982252a5a092a12dc05501ca0dd41b783730e16381c0fe8cfc84970154829422583e20894063837506de20acbd68577061e19fc12d82cb04965f64a9b425b851e099412d428f83e201541b782db25c627c2132c05501ca1d4c8e2834113e6232c45886e684b701540728753156e234c4f7415b86ea0dbc00f8669196215da063c1f1018601541e7837506de007c11280c704b6056c3348e012fe61714658415b818e096c061805501ca056c20382350f35056e063822500aa03943a9899102b60994187865a84cb263412d89930bf6056c02a836f1c0e07c418980c301ca1d4cb0581e3134245843698621055225cc116897882b701541b7898d04b6264c2fd8e0703e20c4c06180e506ea0dcc17782dd12ea25dc352830f246e078c0ad899484b7)))))) (q (q (q (q (ReplayFast.packedGroup 6 0xf341c2444d9d5a14fc7694445912615fa212c1270562041c2a0441f8b4201b2206d6df18a908ee29e823a836b0ff40da43cd87fa0f321ebc48504b50f3e1168798879b12142f6825a805f075c01743c582ce5a421dec6fd1bc60cba1dac28504fe050c9584379a7763e2a1bad3bb1e950dce1aa930c86e349f4780436f8faa20042a043598bca50121a0c0dd15fd0cd610086fd022a4e52198c42b23764db2197c6fd25710c9e35686af07210c9620d9120862f023ca6d828a847b08f40f6431387fa56ac957430f87fa56a48e8825a860b3f3c44d424380b2090a180c20b0e1e558a17ec2ad05f90ae63ce80c105710bf60808556832b0654059417f82fe18f200fc01f0c190bee00f8dde85c7007c25b42dd803e4f2a0d9c01f03650b6e00f8b12859b007cadd409b803e026a052c01f01490b1e00f946e8567007c27442af803e5bca154c01f27cd0a8600f929e852f007c36e428f803e557a145c01f275d027600f809c84d3007ca454265803e472a0c5c01f0315063600f818c84b7007c1eb4035803e00d2129c41b2fd5093e086855684970ab415894ad0aad09162438bdf1b850906104855f0481090e10b85df1121090660b942d10e653a211dc42106f508a60f9939e844b150c0ff8aa0844756341bd40c7818e163a0f1c2ad2fe900be8cf953b005d061e9a0889a8027004c1da87f3030d077e37582c6839b1fac8f481ec837b3cdc02b90a083771edca3441b988ea5bb20dac73f282503160628728836320e4aa341ad8bb607ec300419988f655120c9c56b0c25064601c803d1e6503a608b9354811703a4045418388ea155a0c0c23f04821e720bfc1b10b72492209bc13707de0434a39417d8bce50e4640417180e2122c975415b8d464c520a8d37b23b50536083854c829301641f593c7000651d209cc3e3026749ec09a410f803e0d14b79924481cb089c57340c7803e06d40dd80348187007c99591170e9902e65d79249119101561b4846f26dd00ce20d8dd080630414a019732805b15ecb82402787e60f641d2839f2eda0e7200fc031003e19fc0618027005a17c42b783cd077a0dbc1b980b9086a015401984072929015600f867f0186009c01685f10ade02e44b380c70d6201541e783cd06de0f14344868d0df62a7455489eb04860a8496c8c6d0dda18e454c83010c3e4462063c01f0cfe030c013802d0be215bc02a80e5079a0ef41b783730f0a1dfc05c8435292a00cc344868d13d502e600f80b9154a1a3c53540b9803e1a2c05c4033803e2a9434889f2805b0154072802700661e140168031003e19fc06183cf077a0dd41b780c722aa184430b85c12639031e00f867f021d00ce0618407006502e63448a64806700b4018801f0cfe009c061805501ca0f3c1de836f0f2e1954152915504761b3a016c03100660f3c1de861106de0dc402a91450992007c1b98445087600b453d40338186007c33f8027079e088c2b79499004e0154072878d018d00b63448a72803f030c20380330062009c061805501ca0f3c1de836f03be170436186110272043c00f802d02a2455409980310172115c2278149014e2eec0a64151877a0f3c01380c303be00c42e0861100aa0dbc1b881510876451405c8509213d054602a80e5004e077c36186b10186170409c810f003e4b6436985bb0b2a00c43a98a7714f629bc5398a750a0217dc28f86ff0a9620a446c401f806601541b7801f06e2090c6fb969b1bfa373421d8150821f04e401386b100aa03943ab810f25b104e601386b100aa03941b98371088a04e450b4033804e030c1b783710b8e0eb2016c031004e1ac4061805501ca0f3c1de836f0066007c1b885c10d8618440d192d90eae00b487590e321ce10ec099ca7714f617dc539402d80aa039401386b10d864b643ab8033003e030c2e081a3077a0f3c0188611079a0dbc1b9802d078a060c0a88133086a52a4107415193ca29cc0c0898082670ef41e780310c2201541b78371029a2974099414d9502113c532410f8062009c0618055079e0ef41b78033003e090c13c826b0cd21b3c30d85c1034618446e68e0514ba02e4539845701c20522018c0270186015407283cf06de007c1e2877f0f1a1a54063861b03be16ec31c80310486382cb4d81511b9a089c0c14031804e030c0ef85bb0b2a0154072878b0efe285c32a89570d621d4c1e6837506de0dcc01889030e160534369870911fe056c0a8957b09a204048a590510e62043c0cc833082b701540728027079e1dfc1e280c303be16ec31c878b142e19541b7837122a2451ca609156818f009c34a89570d62030c02a80e50ade1c1c114860f0c8223f205cca89152217dc5404027804e031c02a80e5044a1e6a013c0c70172009c114815b145205c4121824513da0b345044171804e056c1128a83017201540728713079a0dbc1e28e15102a1adc9578ab314ea13346ff415b81720154072871901861ad470a84070495031e05c805501ca031c3c7871902e21ad40ad417180aa0394063878301721c643c7822d02a2092c16d8e1482b7092c70a40c785f602e601380c302e2077c2ca80b90b8a16fc55689b5153217e413240b983be05c401380c3018e16dc0ad8aad131626d40be85fb15620a2c12d817f045a05c4063815b004e077c06185b7136a2ab44c5817d0bf602e4558417f879e) (q (ReplayFast.packedGroup 6 0x4eb489049498462184a476c369129117362e683fb074e3f9447645cd87fa0e9c97785851fca110c21f97fb0c7207843a2918f26da1732476c3a727c223b2074c20501d11f6e3ed832e92c705ac0f9950e92b74e2c3f0495788de5d624a4c5db12051f6e15887da928f0d8418d49458f62573a4a0c03f2e2e509a24ad627040e305c2af81d70929242e48592928dbf121c36f493f8f9e2fda49dc70f0c2d24e635e853f190924d639691bb0e4d24ce1ef93c31c9124c623a822292570e6431c478388421e0a3a8d7bf106d0cfe19f8750925300f49fe49278002511a492d3a30c0923ae0fe88ea9247190ca3b491f9e662754847491d9f6a3f5c0838fa285bb0b7495b4919858a1ee496549179cd604a47344913862a01fa487c481023a4adc485d4db2a72598a16ec48100e2011408d94db05b9240e1f391b684ef09e413b8063054123fe21094ce867f1e6c19f879291fb0fbc384c0390e1123e673c853f1cd923c629f89b091db5fec26248eba30e4aca471c86f114634d2074c11729da03a246ec6672129236606e8e4a91af0b64422945c91a703742848464919b11bc32a48cba5ce3a02462c3a70b0a0fec9f792ee8347587490c81a28e5f1cbc4c1856d0719064e1048192884f03e410492ad084d1b2e39a86ca884f0f842b5842728a1230ea078c1a8d97141c36548b9a11643fc0898f50916315acb0446cb8ea631ecb6192630d961da242ac85521be3d82456c3550dee59d2449c11916e91f66b5c87d924f91d26bdf95948dcb5f043a486e504b5224629a84b90c2521f6088937e8ef307c4183476784160c1a318c6312565126687991e109311d7eae9887d08f10bbe61c82ef0ebe1de43b38c8c8ebf0bbc61c8c3f0ebe30ea447c221046d22360fc945491071d5c911807104b51b2e3a7874904da198c365476fad7a1dba43dc3c71fb915beb37856e8173165405c470187d234c2169c2d30e0121561658bf890670414a4e43079a560c1a2cdc59b2c8d1e468f687908fbf0fe43ef47618d661d822e3c55f0b8d056e35b815a863b0fe418e482b89065282087ca93021d0256241809490530f8c99d4821808a235a32bc3e3194d0cae1958656903f149ca124307823e0c1a40ac27b269d203e2ed8bd68ffb07dc96847fb87e24f02220c27b00c5025604a84408ff350c48e181d9033d1fde33286710e551fd633b92c28fe75fb420c47eb8fd63fac851812720a11fae18a8fb502523e8a3efc44315dd1f16241940c8f2322dc900819e8d1f1e443478b830ef22d92347c77b0d1d1e465bb8b750eee2d8a3c6c01b2cf51dc63cb879b0e824bb23b7d1f52c76488a3b4cc790ed231f43bb8c368ed31dc43b7876918691e265af8b5316b20b4c5aa478794be2a2c22f89048f07010493840ff811e334c07f4775811e03ea3b2c5a50b462ee21a3c34b068e18fa3b0c69f247d03ee66980fa8c1b1a7cb2142ef9872485c63b876118650ba630682e90b525bda174cb830b4a2df2172cc3d188a323c3b2876918850b8617282e918320b8461b42e985de0ba460542e5979a2fbc1728bd8844710841114773809a0fbcad387638f8a02023abc6eb05851d0e8fa963b0585196637b8658839b010c0b58821056207320cdc6f703360d540918af505e91ce63ba97a08e6f541caa04723886e30a2390c10d08ea4a9a1afc20b06bd1c2602681588dff01348ec46e78f7e477c96387b910ae044c09783ef0dce4fa237dc2b117211bb6a578e468dbb1b747a381f921ad1b9ea5798048dc3089c5a446dd83ea378236bc6970d9d1b4e924863a8d8f21343e780848d87045c87e91e127711b06020934a8d7f045c0868fa08d7757cc2fc874d28251ab62118dec8d4f150c55046a18a6a1fda34dce4f00ae39c2348c475021a300a347c77516cd0c5609783148d0b016434240a987c6184405484bc8d1b56b45294689821a4cb2187c3cd061d1a16b8d94108cff00fca3a4675807204da337c66f2b31197698895410aad196e0fc8b6e8cb31434b28465582263f82329d5f32f6e123433385748c971d1439d851c8c830244047848c8c6b28fc51d845114a518a6038862382421fe201ac071011e00d2310c7812ac1187e63b840718b9186e03894d504b5186635e8bec881b0114059951f0819183659f8b3b0b462d022fec03d148a0dfa2fcc27b249207822fbd397285d171e10691ce8b8b01c404780f90092081c12c859f2df21564abb40f38faa4cf408680f28b8710bc09a45bf885e00722dcc2072ef90076103801c8b3f46ec9cb8d1e8b37044c088912a8b3357549b14597886252c22c7d3bb1f1115de08f802e8adf35e468f91bb2d1d0ce60918127256e3c92191c123024e5a4a190c42f1c7604d200ed52d023e096400e42c9885e4d34a939574835b14f40d6423f8e4a047c106825906420c8c19c82c8847b08fc11e4553820603ea1acc3e306b1153695680491c925acca9a40b78e8a02da213c427154d152e8d985cb0f9215ec4238c3087af17a41eb45418846107444041a78d7e1aec0d3451f906a0664091843721d253f2274c1f100ed135629a875489a31794b8991a70499133e2ed94f286bb0d743a142dd85ba052a266c0471c3d12de0fe95fc893b0ab4ac2449b83fa02fa24cc1171449124e2f288bc88c312ccb744459807a3412121c57d0485113e973825a870b) (ReplayFast.packedGroup 6 0x7b2114c2290f4e0dd401d8a0381ba0aeca338f75109757c43d647a7909603741f883f50a2a49343d38a3090970374425837500760aec7ba91391f11212e06e83f10a2a1a843d3c03b28ce4a143d787ad024e20046d88f2119261e9a350cc1b2b1e3d1a114d5b11caa396c3a782291cbe281472c883129ea010c422847710720dfc3508e508453187428a980d29c21f1c3e48801108e08a4aeb8e57086e58f48d385c10bd24d24406474f9cb6563c73045ab87b618742d58f051c9e3c4c06e884b1e1e280c1f98a1707525c0c78b86450e6a2444064874f18c1285e2d58f051e26393c4258a0300763c448988e391e11280e7878e4f1e1616b492e8f11108a20e48ed8a289097393c06e803b10963c44c0683a907563c2c5c48f089097393c2d681c71e1644c46108f088b5716ac42583a907e65c0c50189b9009a290452189291e8a285c7b64a439ed23e2c0a88f4a9483281442549b99cc6397c73392df0126396472883671029244648886e51649212e42585ab940616ac1ba8a051372037401d938305761ebc7b496eb1f1526e67318e5b1cb24f9472f45abab620dd42d580dd0076019c15d87ad108626e22d5d5b11cb628b472f843b0b5604bc284851b173e52f4637437586ea3d1a501ca03109628fe1d4980c909744c451e884b147a00ec06e946708fa1ebc091812710720c8c8ed92b71e3d212e7318a2d1096396251ecc1b1caa3d147a78a3baec6479a501ca03301a0eac51cd5b10a2a0fd423d8a31146a2b1472d8f791eca05460a895bc946b1eb441b94371cc6476c72c4a31ab6239547a297c51e8d280e28a83db14060eb4b9145b3807616ca2d5ce611cc6399c9c4853f0d7a16aa516ce610c86398a501c3db0a2a280c5168e5b01ba00ec23e812713123c82516ca032b6236c43d68da51cc647647c84a0398363d1c5018f4e945328147844a278a2a46b250ad3bb1ed1212e0218a148b57212c3d285aa942f41cc7b4816b025e1fea2a5cf89210e3e2a076c0ed0105137601d959728cd01a679b801d803a01a217dc5150bc60bec8d6447981a657da00ecf0308f2007479e980d1e7213741f9954d2e0613fc7a08e530ebe024c2ab44ddb01a3ce41f88f3500b24c2442687cf29fa5b3c489401d88f200741f997031e8219147a083db0c3a60345268f390dca57d200ecf03140a3ccc79a80591ca6064400e44799e06281479983a91ca63cd4ad88191003a3cf41d48f351ca60fc423c82170abe305c0eb82090e321fe42a5447987523cd47978a271e724c244228849100221e450b84ff0a363d0423c84dd2d9e155a513c51529c21f1c4008a1784521fbc798401d9e0617541b383db144a3cbc0eb8a171e724c24481884508ee20e42ab837d0836007409a4a17944a3cbc23d83f50a2a2b143d68837008a4e0c1be82f301ae106c7989295142e155a512d3e523b63ce46d888369413282427a4a1fabca1f2439988472bb213ca50bc5d507e2085c0fd82b12d0a0202034c0691e6d092eac78f7280d33c0c79d8e53009a0fc46798a1f1e6606445128a171e5e011410b820901020c1c3e387c91e62177c40088390f62092c03481ef037e4dc250bc04d07e2285a512cf33009a0fc479d8f3d23ce288e95e8836943f3cecac791311e69287639992be9437563c79a4a17ab2e476250ac1f7204d28463c88a0d8c8e4dca40ac3f10a0e2052504ce0909e516ce35e85b2940f57bca2e8f0e8b67071c29f806b213216ca501d6cd1c9e16b478249ff82462b2a4fed2b713bd27ee08c85b8938304a45cb481588ee270210cc21f102a08624fcc42108c927d67868f852d9a3dca462c9f1118927ce51989f1823e16e24f7c27d2c5108061008c1091c31ab447049ed8206536c3d149eb824e5bfa431d25302c91df6431877c8f4f3d5c1148f468a8315043d349e59eae557486b49e3abfa278c47346d98db24654a9649e3800a4fc24efc2171e01028e02380a30711277620d840c93b7121c12d49d9873213ca4ebc73f117a18ec1e88399279927564b683bf090a232a4e9c105195127465708eb093831754a1d84788d83394c36085568e2b47a44e045178902046c18b41ed8562049c1b787c72a66002c0048e3d03d90cf623d83fd076a145c0cc88350e7e110c21f81430e2a0cf24e7ce991d0a395c7378c2b0e61271e6418e5681db1f1c3ea880122f603b24e2c10b1951270e02b8e609383226c715433d867a1e5a4dec3fd087e16149a349b9a8963e224dacb4501422b8a4a1c7b12b9907360e381f3039923160fd8f06910f5c84ae547db8bb61f6a35bc1c72d6907460e88942874f0f7c44392ef074e005c01086b707124be446249b384063aba4bdc97b1df526beb4e808093570f344b688ca934f041c0939533031e1f1a4d0c12728fe531a4cfc1d5046d266e51092b2932f1d7c78f49958406081486c499380764ff24c8c1f51f952636217813893170c545314989885e562a3edc10908ea07ec3ed49858af200d238bd3930e2d232e5e493930866232c9cb4983a67a1f54b4b95408beb17d44ab49819a6a398a4bfc4d30365245e18a891692f73adc4bcc5df149125de7f2896892eb011c92f9639116202d24b9c0dd1e7925a61f0856712d1220e16186e91105233e0579639119d05f61f083d7198a05f49cb49718856111a4b6c42b0bc125a6a29861a92cf))) (q (ReplayFast.packedGroup 6 0x3d24786806902660dec1f88d6f1ece397423cc04d142d0dee0678f0d00d20dec7bf89931cb90fa601d82ba86f70fc41bd8f67008634bc72e437b87ea3e0430e8e5d01ba44e402691d91ee61ecc1d2802710c2301caa684371f0e13fc1b8c6bd08d104ce0678f4902663c3209ac3f30742561c00b8c1482673e0c1f88e5d009a03b610b91cd2f05033e0348133019e0f6c30e8209026a033c10480ed07b6187478883711e1e0cfc78b8b0d14210dc60768f11019e082428a83711e2e1e44289864721b90dc66738ce30e322e340cac59716b903b606783db0c3a0824076813583ae157c60b93df2bf64cbc3fc85e7266e172c1d4819481db03b4067861d067e08241f883db0c3a0dc41f9834b06f6013450b8cfd02690cfe104851b0e324cbc5ae85690bd20cfc91386cf054a17721bdce5f1cc218745868791141a399a1b8c74f140600f4a0581cd942a3d92076c0cf04120f6c30e847b07ea1454c0692af084e03b41d681d70abe305c9ef95fb265e1fe42f385cb032b319caed859281db11ec9578427039e08241f880ed009a037409a803d2b7a4a143d68123024e46ac27a8081088610fc4ef96232976517a09ac04d07e2085c04085df0f8e1f2440087b128ce00140f783070a2e3d541588f1e81db11ec95783f10bbe085c18385171cae394409382b1020e03b2067c0cf1e26175472783db0c3a065478783ed039a159478481351e160fcc1d497031e2e191439a8a4d0dca318209ac03d06ce3c3c28480dd0876497490196a7108a106c78088390aee04d20e6c0cf032a3c3c78985d51c9e0f6c30e8f11039a3c2c1f9834b1e120d9c8f3883729720d7478041cd8c86393c2ea83db00a64e248c8870110923c2439a88791e2e1d6c28d89891e0106560678e4f01ba187423d83f50a2a06542b281d71e12603401e83a91e160fa4029913f0f5e1eb441c884306fa0dfc1c98395083614d421b857b294e172c279877f141106560678f130baa393c06e8f110c8607348988f09032a48243d7806d037e23120e6cf131e22190c28a83f508f61754727861d1e1615f48c887011e121cccafb84f301a64b0c33986770bde162caba92871219033e06783f307b607341b8856507525c0c20489b909fe03741f8861d06ba1e9c01e899686e3073406783f307e20f6c30e834b06e203741ae87a7000600f47b48f1f0a1252043af80f50206041c7b882ad1eaa081c4a343718c3a033c0e6834b07e60f6c7318a2d1cbe3964097850906ce0d740a28e51102a399c28d8b9e86bb01c424082dd287e52b21a5c3f3074a4ce40248027182a15642088229888e0a042c695a4839b033c51f80cf22620fc40e6804d01ba08a401e95bd250a1ebc09181270646065495b8f268453037402683f11ed63db42ea8643042e579404087330f9257dc3d88123264a01b400281bf13e61fea0e7c09f19f5073606791310a2a0fcc1f88e631cc228b472c85d5042e06543e388a7010618bc0918a1c832b14f49238839039e5cf20c6c31d050d033e0678565031a065472d82291ee90656ad8819527763da442595bc832b0fc40e68e5e831b033c2b295b107e2063472d8a171ec9063628a83f508f615941f883db1b621eb441b818d2b7a4c947b680050baa085ca7083710f8e19144008f7129d607bc0f88a33055a0d8412c9630831b398c72c85770a2e395c4d38e50819f033cad8980d01aa0654c0680d50c3a085c0c6850917f608acb7a8c4c845324a47b2418d8a963dd2067c3ad01f20eb4ad880cf01aa06340cac51b0329063606a8217031906560ca86470c863e620cac24304510636ad883f107b602043e48847140e3de47ba8643025e14245cf8989028903562c78f76819f0eb4024861d042e11e48f980cf0d8e105c8fc842f032a4d8a067d2ad162e14541fa847b255e0d7411a81d5069655cc06a80cb01a6033c39e8155031a0dec2a64479875a18742d586c7085e4d8c2df94a720864d6c36d847925851b1e28a83f508f6282421794a68b570eb428a821707ea56c41f880810f8e1f2440087b1108e0d2c21b95d71cb63de4992800529d616fc885434b88f6187427984f506961cf41bd957500e24a1c0a189ef1392272c22b88f286f718742f7852926c50dc602c8a1f23650ce60978338839f0dec37781ce84530fc47bc8f751efa175410b812f26d6532404241cd825e20c410b86c6826701a41ed861d0b5608a47828e4f02663c2c1f981cd07526034b818f0f1e2e1cd40498f01028a04a44a986e51735073611485ab1e0a393c0998f0b07e603741ed8f1106e244c478488d30a361fbc78385170bbe073478048d39e1e3c147278f11038e187478b86470d7a1cd4488921523e22f121b8ce4f038e00ec8988f0900da150c3d787ed107240941c081f308365cec783413387b60dc4787843b24ba2124430887911a61d6c20d81331e0127f61d5855d1ba10dc601d83db07ea14548e087af10021fbc783851706e1265e7b489971ee11e9e15d92850673049c79242298f4e03742d5822907e227f4514803b05760ce49424a299e9624a48988f4493fb037402683f1301a0e94514803b28ce4a143d68123024e46ac4fe8080945301341f88f45142f565cade47a78b5608a472a87a71cbe04bc64e948503e207cc1838e568f4f0fcc1f883db0a2a177c3f785171cae39440f981ed820e) (q (ReplayFast.packedGroup 6 0x189c2108e630baa26047288c9d091e027c1bb82171126395c1038d1f023200bc8cf952d190220fc3518167100e5a44a0f4893a24216fc4358005279d0ef61f880cf1ca6143c31384211cc617544c08e5106ee28b473085ab0a7a08ec3e6883f107a228c8ef917f077a17fc7338e57092e14644494859819e3ca479389791e41198e29a86632c3a067a2dfd12103f6506443741338c4e0d9c1f8801d0266143c2108e551312395c2ef8217130239442df8e5f025e11bc42c87cf010516fe08c808f2fea370c15685be9313189c09984211caa010c0f99741273d1c56b97824c8c4f1c5431385651cb1189e72c871507b20f2c64e862712ef082467a46278e2a085c2ef80cf1ca6143c7308c9d008a0fc473190871cb6305420d89811ca2171472b89770c4d201679e8f352d9a3cea38ac0cf0e2a396400e850f07b2011c1e583ab19d20e24905841b1caa32747319783100a477c89096711cae0cc472847159cb200741ec80470796395464e87150e9e225c1d283f3182a0e2c215896921c2514c7288127290a07c40f986170e1e395a38ace611cc628b429f87148fcf0f641fa87ab0fcd2606084812727da59c24bcc9e9210e11d44ef4977a542448238ac7152f0525c628c8ece8cd730349dc423f8cd608fa365c61d0d95251e29f803b038e2da217dc3f505f5242e08c890a8e5f0124397490386d2240a49cc03f2b35244e1f7891290f70f9ca8541718ce605c2154c3f70551172e8f885ca826b0e9409a466987a221ea166c669059924362a796d891e70f7c4c448c587ba4e3a2e3c3dd0b8d0c061ee8300863b09f418e484f87ba56fa3b1c3dd2ac51b1e1ee91b08d530f74a3042c787ba0b1a331c535093d066e08a819a834f1aa40d3405587ce015230dc3e10c3505c633581708cc3288ca8c4627945a260472b45ab88420d9c42788170a7a20dca8c89c28a9b0a5c39342cd8cc2199c33197ca85734e648f68b4680c70b3403140e99622105c059407f842e488200ec45905721b1c00e807f057211644a0908301d235bc84440e9a10a14042378d891b1a153474b804d007203a409b907d0aae163e0238ce9066230522a6c5d521025ec474b445980fe033c79c84591e6633e47294459857211646b78f3c88b33cbc3b18e52857301fc00e82b908b2163c60d907f17fe3a5a22cc45912820f7430e90831b12306c842846f0a023a5c0268039026e155c023854d2102164e1f983a5004e30541c5841112ed15361f8862688b311642c985aa88b318748418c1b118a422484285d508de1cf484083f3074a009c74b95e3009a00e409b8557008e01c42a68c14857301fc7978f391e76394c01d81c7042e1dca03fc07f08b21b1c15c48d3958a427a2d8c057214d0ae622c84c907e2033c7978f3306ce010c729804d2a3220fc41b88072356085c2ef816b293607bc042881708ea11cc15c445980fe35bc00e807f08b225043ac9083211a422474b85d50c8a1bcc01c8d772549116603f80cf1ade3cbc3ac8f411e7a175432286f31aee4b5cbc1438798be293414b87272b8a15841c3407f803a11642d8807f0b1f15dc01f87ff11a610842a1858f0701234ea078e9a8fff428489b8e9e80ff0fc4841907f008210841be8837108246ac3e18e97009a4bec03f865d02061ffa462c0bd20fd16c622c89410b611ffe09192b48b630f641fa8d8d1b12306c02385b12b1e42041d2896d0716301c3f3908d0c8e29322d8cc1b1d2e011c1ec90890baa190cac79081074a0e2c29a8d772a4911660678f2f1e7616c479984591ca516c67978f3b1ca6071c3ff8f3d118a3d0432386bd0b623cd41d28bb3240231722d8d5ef0afa16c2462cc07074a477479a47ff838e0f642d6853f0ffe3cd47a083a51b05230e92d8e4490970b6c4b8454d88221532313c73d109657bc31392348027001c00948b787b21022455c6f3127214fcb208c86913f4a848bf48978ace10cc92f484b87e257bc21d93068f9b396472f836708421f323ffc6430d7a1ffa40ac5d506ce5b8a401c38b276e149c09a42df9cc23e447c482df1eed1ffe44b917e8ff7397c7ba85ad1f151fe672f8e671cb211bc37983672a791f36237884e8eff3df4bd88f8e8ec70134076475fae7a5b6c44f473d87e20da4a7d95ee81db0fc407646e5807256ca2dfc1230a9500762df8a05091e0074363c3f112f2165402b907e8b7f123c00e85bf0d8e15dc247801d0b7e1b1ca078bff20fd1b1e4619131281e563c84045bf891e00742df8577091e007474b85bf0ffe3a6a2dfd1311d4616fc74b462f817a3a6a316c0392509177609192b70629172e45b9399016116fe4018e9c8b57503c7514593a81e3a94101853f1362226c8f494428b1f5a9441f457780ae42922b4c20500f1153616d84468a970fc42ef821702d6469404144798076519a233c50929390deeb668eae8497049c94240cf80d2033c78683f10266085c125856508cd092e0678f0d02660dec034821707e2092c233cf671cba01343b195bc84973e04a1583a504950dee06781331e1a01a41bd85651ece39741f8847886f7033c7c1837b019e3e047c18f0d00d23d9c51d8e5c86f7033c7c086430baa04cc78683f100d218740248e5d009a03741bd8027182a10dc20d821701021f343e488ab0f62216c316806d0b42119a1bdc0cf1f0218744fa4133819e) (ReplayFast.packedGroup 6 0x7ac12f89ff1ed105ce01780cf00c603b404b81d7010a5da41f880dd0a1e091478f85d50c3a3d94bd88f69090e075410381192a5a4a4cb3194db02e6115a0eac3f1048a3c7c2ea8f55022a097c0918a97055a28cc10b968529c103b601780cf010a5da403183f101ba143c1228f1f012e013430e8f6b0c8604cc06496e70442085c076808113f6250c3e440edaed2037428782451e3e123c7aa8885022a520412f8f6902462a5c4448c00810b00bc06780630baa025c1f8861d1e660d9ca8c8421107e20dc4518817139a11b423a8f390aae01c40768f3503aa075c0428207008a023cb31929311be032422bd2f7111d021606783f11e660d9c2ea802f2a3220dc40b84750aae273479c91ab107e201c0268f31042e07ec04289ff03d50756799848f1e76190c29e973d22fe12447a0851918e63d3463540ed819e0fc479983670baa00bca8c8837102e11d42ab89cd1e7221043db88430322560c0ea80d72cc603b479841d5a70600ba076c08f2a3220dc8d584571ae2040ca6e8dc280c7025c067802f07e2187407680dd0a1e09142b28063040e0b7c79381d50c860fcc1d280270266578c220d1f92a590b7e2e29663050a09cc0704063805e025c07683d90aca0fc406780dd0a1e09141e580490c3a018c1f983a5182a0d2c0139339083615640ad82df011e448c1a286e9152d0b7e7938f1d0c86238c8904063812e0f6401780ed059a1594067850f01ba0f2c02481d506b60b7c321813301925b9c01a81752a72018c3ab888327020ffc0514063811e2394b8e81032902342a01ac07100c600d21adc08f00e20f6402483f10c3a0fd4243825b068a2a5c7198883006a09f42204345890e048c0a0825f02060a2a15ec48725062a5a0eac02f012e15941f880cf01da0374287824510b103b61e580970092033c2ea861d19e615941ec8f3b01da081c2e2855708ea1cf479a83f3074a30541a580272bc64ce4221952d0db215640ad81d507420d6c15e8021052e55e2076c0970aca3cec1e58049019e1754247802f009a0fc430e88131e6203b41d28c150696009c99c85350ab2056cb9e8485113646ac8f4938d042e07ec042855703d6048c0478af481db025c2b28804812f033c01783f1003a03742879769048a025c0768d131eda344479483d9008e0eac038808f07160e242a8921f06624e5c76281152902097c7c5812307ea0404374825a84bf51fc96d40ed819e025c017801d2ed201341a2825f01da3d1212fc3a907e63f941f8802f019e007406e850f048a01341ec804707963054204838b085610cc2a8867d04be03b42d6425f808e0f641c5853507e2033c00e80dd0a1e091412f803b28ce0aec3d79247066a45fc38a425f9e363d0c03881150dfa097a1a2c0cf0baa025c1f8802f003a037428782452ed2013430e854b1e8a3c7c51a8f650076210c9a096c72b0611f47b4846d086e048c1fa8a97158a13f428c83448a970fc401780cf003a0374287824507b2011c1e583ab19d20e2429a854b0b5a00eca3382bb08fa1ebc091924722fe16cc04783310232370c68545b38f4e1d6479645ad99ee0cc478d454b808e33a42a8853507560fc4067801d01ba143c12283e90076519c15d87af248e0cd48bf87310eb209321f4c04707b20e2467b8f1b1e860dd49cb8071022a1bf41fa825f852e2db40518b06812f0fc401780cf003a037428782452ed2187404b8f6d1e9e3e448ee82e11ef1025e1f8802f019e007406e850f048a013430e825f012e0b840768a3c85c30fcc06e83d9008e0e9460a80270716106c2158437276e1194293852910ca56943db945f28ce00ec78d409787e2033c00e80dd0a1e091404b82e10232023cbfa8dc3055a048c2a586a084bf033c017801d2ed2123c026825f147a3dac6ed88850ebd097e1f8802f019e007406e850f048a18741ec804704be0fa41f983a5182a009c1c5841b085610dc9db84650a4e14a442f95a5258a517c8908f1c87d3033c2ea83f1003a03742878245009a025c1f482df06ea1dfc32185b287d301c41ec80470c3a0fd4243825b0d4200ec23e8123152e0d1471984fd05b649dc96188dd0719097e02383d9005e097c1f983a5182a0e2c20493b70a32149c09a425f87e2033c00e80dd0a1e091404b825f05c30b7c1ba83e90ff5097e067801d0a1e0fd428c84870d4200eca3387af0f5a4cf45628f7713ca14fc19a424582122682099cb03080e2c6a04bcf1b1e4e3ca42d68f20805f189c1b38133019e123c2108e530a1e00bc1ee8209012e157cb7d8c171abe4f7c43993f304be1bbc72b85d30bd21cac6ea81151cbe12a4603851910ce0ea45628e5a812f04cc0178209008a394c31380cf091e0ddc1f8861d06163944038808f0e9e177c10b83f311be025cb318d1f01923204110858d231a3984331974b0f9a4bdc122409780e2023c02288df04120f7464e850f0842123c04f83671cae0454a688e5f224655bc18e809717ca12a429a886f10d6596c403883b031a0df40a080052d221b7a04bc3f300e20f741eb84871cae023c02288df0412327437786f70c26399ca5580970a3222642f080ab05c116fe1038d1f2376467ca968c8102b600941cf43bd8a1e2604728848f1cae045489081fb0b7e534443788670016397c40391ab010a07ac09182ad0dbd00be09983bd03ae0fc40678e530a1e)))) (q (q (ReplayFast.packedGroup 6 0x563c7698ecb04120c1c1f98ebb0a2e07e40f68e8683cf02040c9807f003600bc00e861d03ce085c1d480571d9601649dd94e100c63b3c3e48ed308f614541fa88470412157c60b82d7265e10dc50441e79da233340f3806303e2585c1838ef4842f02040c9807f003600bc00e8553301a018c7698eef2d7e30ac762890f1d21020600d807f0326085c04091310a51085e00d8565032601fc6668081084e3bd20c9c07f003600bc00e83f10c3a064c2a58593010216346638ecd1dce085cac796bf1db23afc1108bb11d162e14abf4221808a08240388173011e4a4c97096631216237c1a1813f09f60384110835e8b1b02042c9807f0326152c017801d00360fc430e81132ae232f4769820907ba177c10b958f2e3e278c7658e8703f201c40b98ebb177a179c0388595008a023c48592931a3e598c08c88df027e580427d858d1425164e017801d003601fc0c983f10102015c7688ecd1da6157c1048e450ba6085caa989e28aa7075c104855f2df6305c1ee933727e65d9c204454b813e32ea1adc0571d75064e03f801b005e00740c9808106b6152ca1583a50a51152e77397e11d210d6e2ca82df06b614a6ac783d901f233044bb8ede86b70f641f8861d06960e94891942b0ba63b9c762821706b5064e03f801b005e00742948565074a3b9476e81130a1e018ca708ef50f8e2a9c0c992c52f2d14a600d807f005e50ac2b280631de901fe017807f00391376a559622803700bc00e801b00ff03741f8807e892b524498d449181ba143c14e447d8662265222cc07708af468c4d8435b83f2278a140c6f52539079608892550ad10206017806387e2085cad981fd000a00044d7401b805e018c00d805706b5006e017801d00c60a0400d80810a1e044c1f8861d0bbe085c0f2897b0aba482c4fe80370836550447387bf03e2477c9be861283cb085cad981fd000a0794afe401b9dca3ac401f8dd9288607d457095b30246049c097880706b63b9c7458ee30f82482c24380790036154a1e2ccd317790dee74687591d290a061bd8063005e0074502805705010dee031802f003a306c01f8dd915c256cc0938ed11dea263474740819282306a031c02f003a0204031835b2ae227421adc9411d59018e0408063005e00741408ae1196e5afc0f387791d550a067568dd90246049c95b8e8682cf0eb4c06408180c6165430e80f907c202041f983a5004e3f940b38047112e30541c5842b28a64384121827f026a111c14093f684ff0f84023838b1fca540c314817c8487082c49d4167a262020601789412b1e3aba034c5130d7a2e82031c02f017a01a42ca861d008e018c1ec83f3074a009c60a838b08564edc2938529074256940108447177a137c2044063805e007403195ff2bde2114426933d0f9e53f40918081256e059c75b8ee703df00fcaa04167805e2dfc1bd40819d062dfc74840699d5a2dfc76940639dbe2dfc757401d805e00740318045010201a402b90a503ae07bc853820907ba157c6af93df0342423c2e9816703f24b2410b93be83df00bc372808080d300bc040801d00c607bc1048bff00d109062ca85352a5e198a034c03907e2366c96482170f8e488499e80d700d2423cb3183070cba42820f7c081005e00e403180bd2b66429a040c063005e02040f5c0571d35027608b86fd2aaa4d82040c02f003a018c1f8808104120f7474d8367008202741f985df042e07ac74f842106fa20dc8d5881708da11d42ab821707e25afc0418d851d3107ae65983071d32145c360409d805e187400e80630102082474d80410b2a0114a988cb31d3a0eb4af78bdb108a302441c830727363a7a040c0630c5e00ba031c01d1b2e0f642b28063041250ac1d28cf51b5e563c6cf4063805e00742b28063007202040f5802f003a018c01c8d9707e202741f983a51fca4ce42ac86e5217a4b2410b87c7157a4cf40fc865d0b3e3b120f5c02f003a15940318039010244c40178063013b1b94ac790b2812f42cc34290c4810b064c2b58aa70412109cb1e932f096609cc13f86b10d66371c1b282ee810356cc864406983f22af2031c01d1b2e0f640318209196633d2031c02f003a15947528ea30c86085c0fe82431d3a0e9499c85351362226c45291e90f86203a017c085005e01a406e8063009a0fc4067850f2ed20f741228f1f00e2025c7a28209042e02043e3880103d6075c2af849527be21fc7aa82410ba6045404e83c501d907ae0318085039e00bc06780692ed233f41f880dd0a1e091478f80971e8a08240b9804d042e02043e488470f621f1c400807107ba3daca339401000a3d940478bbd0ba607bc156977901d905ce244848b295621ca076c0dd2902097cb558f68812f00bc034803b1bb9021603183e107960214104942b0aca0e9467a8d0f2b1e340a042c06307e200bc067806901ba143c12283cb009a011c26e920b07c2187478d85930d4101a60428069005e01341f886611e65021603184590aca50ac79d83a51435018e01783f1019e025c03189731e7a344c688850f2ed209147b68f2907b201c42e28ec5022a520412f8f8b02460fd4243835b12da2a5c12d83a50dd24e4c99c4063812e033c247802f07e2175403181cf010a03742879769048a3c7c07681d702e60fcc1d482170b7e075602680810f8e200496282451e3e3d5451981152662) (q (ReplayFast.packedGroup 6 0x11c1ec83f707164d0c204841b0856533c2c6858f2ec20deca41852b276e57142f58527282e18f4159821d045608b451780b920ed0dee29a81130a1e5ddc7418acf06f5163e81b8e8d2236416a2c6c6a307ee0f6420480f905b63f949db92e70a4e18e409a84e50739018e0ac801b00c6415c00d84b78a523b52031c063226207f425b4571803614249dd905f1dc20374419456fa0de45bc778803928e912de00d88d91d2600c477040638036018c25b855fa0d23ba4294c105035f00e40d744b7896e143c3dc87bd0f7e46a43d891df07e207bc9ac967101ae1376043841b10410fc600d8a7f1d25018e00d83f10f7246ac26e844f13160fbc0318ee889bb006c1f887bf23be4b1c3de87b10f7246ac1ec83f50a5241a477484dd01ba0e94bc489ea8a53011c00d850f022614a42af973303de59c406e841b22263b822afc01b1d2640f437f90748a530eac3ac9343083659c4a72907a889f006c778917720de037428781ee823b01c408e85150bc60c4c97c43258a325f1a143d25500ed095e00d97771de107761ed851682b301c40ac81dd07ee0c9412b81ed1d9a32f41ed84810a2e15bc2f5825a84af05640ee832507ee01140478071091e143c08997770a9632f40fe85db2bfa1f043dc87bf104e255c96391df1d9e113c0918141027e057c46d80d71d96598c46f8ebb050e448412b89dc889f121c0479293057a3aec28c819b1dad0c961fb808f00e20f6407c82df059a145c11f832503fa23643d08cc71db201dc1b483eb00b24eec3dc92e51dc6210cb09846d079a0e4c2f59770864b08fc1fb83d90a2e0b342b280450a1e044cbbb81fd2bfa1ee43df884323be0c942278bc10a6a1564bed8ebd19720da41f5805907264b9421b959d08fb023c0388487079a5dba227d5fd0f7e477c287841b08561954890959d197209a2192c11307b24d0c204841b299e53948908714847f0f6416683f7074a444c0b88fe50856232a0eec01b03ba07b476a41dd80360f6416f81dd03da170c77441dd8036143c08997771d8e0814bed95fd0a6a1efc5a391df0649056611f815903ba11f42278ecd1d5a52b4101955d055a407c3e0447d81f2091c0f68321198e3b641ad93bb1dc50d6e1ec8071006a09941e685eb272d0c861ec832083bb056411f850f022607742b997771da23ab422682032aba5f6cb9887b90f7e3aec37991df02323b5c5bd8b730bea25c20eec0f92eee0d6c25b82472eee0f64089850f07ee01c43dc87bf23be077497985352fb600d4373847c806b0f649798047011e09942f585710d4a02ccb738177006911f68d5808f1db61cc4b0994fd02320f44bb941dd883610cc2158383094611b412d92e70d6a09cc14186b1199a077424f435b848e0f64023848f07ee10249a1838b083610cc21593b7299e19b42f5852704d2504c31e8eed0a3a1e1411588c8848f0f6402383f7074a444c7f2838b086610ac13490db0269056611f852902b20d6c2278ecd1d5a3b2c95b82472ab9113e0268039264e266a1adc3f700e2011c1ec8a0501f20eac67493430ac210ac1ad8cc7243e113a1adc42b0ac200e41ad955d2566374c23e435b809a1ee43de91ab0f6251e48e091671c2609a20acc59507ee023c24781130abe5ddc7568ecb007e080caae83eb00b2236c3e087b90f7e0564091882723564b1c7678dc3152e46cc2438119055a08441ad86fd03360bd476b834f0a321cfc45f92dc8abf044c287804707b203e41d58ce92686567c29a841b2fb6533c2af858d10e21f0c25b458d8756011c9a1841b19d2539425487150dde0cc435886b31a5a337a2afc1130a1e0374aa187bf258e477c0af84a329ca048c23692930e2914a61fb83a90b0a2c2c16b804b05b641cc2948ecd21ca4acc0b587b9235e46ac1089479255618eca11914a8a530b6c8398c29086e3f94047850f0226206cafe87c10f7a1efc40388270f624b1c27d854b1d5a3b3cb88848702d6561476b82ad03365fd475d44fb9616012c00b8c290b0a037401c806502be06fcb5485cf08f35c449e295f92a290b6e07c85cc847f006c16d847907b208fc27d832109b913ee00d850f02265ddc75c8ef71dc2080c29f93bb11b65f6c7788123220e3b1a11fc01b05b611e450283f10f7e477c11f84dd9dd243fc88d916a847f0eac00d850f047d11e68768ed52236451a11fc11300e2011c1ec80f919d24d0c2a8841b299e08fc8dd83310bde01fc71a42db803611e40f683f300e23b54013804707b20e94889838b2bc610ac87a82db28bd11e600d83a905ae0fc43dc87bd0f7e1ec48ef84dd21fe11e477444dd87520fcc00d850f02265ddc8868ed519aa444c1af841b047d0fc6aae8eb92a8643fa1afc3f307523f942c742d787e66034049423fa9ca448412687310eb24462110c39310922184234421783fa00c20f7c12713061f8c4f54161822646a401f81272b72003c0b0888b031107b606e912e83cf340499f86fe832703741018e4a81030d9ca7c407f87ea276a031c7bf258e1ee442b81130a1e04bc37694ce805f4cf40f7401d8a12144c28791788037079c2ca819307b601fc040854b003600bc00e861d00c602f410481ed08f614541fa858902ce4abc0e9870d141210fc26e41ed83da0c1c487823e83db07b4240811b011e145ca74879e83db5afc4e7406387b60fc465e85df00c6) (ReplayFast.packedGroup 6 0xe2428e842b02024e5c38592e70c9634b49c886388203342ca868d0280fb143c007806f079601f408087a329021cc43ed8f2482030f6416683f7047e040439893dd1ead0406047807101ba143c08a94811eea342c1f5825f024605841e885ed0bd60404bb782c304fa112a0b0c25b2c2611b4433832e80fb011c03e80dd009a143c0f683750076035415d80c50e6101f62b282db19d20dd429a807d2902543408a8f5680fb00ec2878f750e6201f48e0406f80363e1400d8e6501ba3464287815902c201bc7bd83eb048a3cac24392930b8a048cab68f5080df006c1e5850f01ba01bc0238d19182a009c20d843708ca217c96296711e561714170406f808e34641ec83ab19d20e2420d833100de3caa0b0c0470036399406e804d0a1e05641fa83d91ec2045437e81611f2603147a882cd03263dec1f5824504be3cac0918071090e01fc9c08a970dd24aec0d282c303f6032457441a58dd2069416185ef09fa09f43fa41938a1e3054013841b086e259a0b0c11507b20eac3ac83891f36106c1aa967482b3006c7c283cb0a1e006c7c68e65025e0fbca40846f2f920374122811526ea10dc7958f611ef60d7c013411d890e0fac06e83fd23824a143d6812310864a4c0d48a96818b14fc8ec807d866a1eba037c1272ce20424be94063879a0222007c0bd00c6003c0378105024e01f406281610a523b7cb9993bb0f963bbc963851f1dfa0bfc76280e3885e0c22062ced302b2451203ec06f00c6003c89885291da501be031800f00fa038c0378ed3075a037401c82bb301a4552037c00f02c20fdc07c81931d22334476f807109024eecaba8eef0bda145428f811d018a01ba0c9c03928ce1eb40c985151b6223cc82e41938072519c3d691ab01ba0aec8b68cad20d9058600d8efb22e2037401c82bb28ce5f0c8c040e380c60f6c007801b07e644c47028e0722c2415476980710902037401c8c2d057617b48aa851501131204038902b2b1501f6031800f00fa2814769914500725e148e097c322a901f6007806300fa0b6c1d482d720a901f600d8a0522c1018e03e8127001e058404480f907b2003c03183f7020a038c1d2840909fe444c0f6841b0156064c773948122e9064ea67852b1ddd02ae88983f707b20e9405540898326143c04441939dce45a40acc3eb223902260a4852b1dbd01f603e800f00c605841ec80f9032601c410b82730112056403f85eb00b20fac03182df059a3b145f1828319a211f40fc8437223e01da141c03923821ebc0fc962084e708fc0314217801e058407c821700c6022401a835b08661ad413982830cda1ac481c8e3e842f003c03181ed874a0f648898047085616341c5407d801e01f42b28161a29e5ddc769407d801e018c03e808902b205840c9ce912eee419a0b0c3eb00e2121c0b080dd00725ddca33862d0f5e048c99e92930d264c6c76241619da6333c66883d90756011c1e68ce92ab64d0a0acd1692eee3b7a044c089277645d4bbb8eee811345a476f88fd22d901f600782db07522c2c703914f1da6008c28781132a861ef43df87b1258e13ea031c01b1df65ddc8be400f817a003a018c73f0a325daa007c15900c6064c0f6810500fa022429481fd00ee00c43e087b91d96201c8d4800f23161094a758ecf1d760844c068515040e275c1d48ed71da2144c3248bea811307b409381050a521374766407d80c605640c981ed020a05841ed85290a963ab401f955d28ea1f043dc8ecb1146462c03e8ecf0ae63b442268089067a38ac3248ed682c3085c03e8160842f085c76581491d99085e01c852b28ea143c8a0407d875201f20b0c127020a14a47568ecd1da200fc101955d0a1e11d44c18c0f089a1f043dc87e302c101f609381050b0a2c2c839804b00ee1ee48d5918b00fa0844955863b0a52508c76741ed83da3a1a0c9c0f907b205640c9936322620bc42c782cd0ab204140d79131085e011c10b8cc1269a07f42ed80770f821ee4451918b05ee24ca2c7c105035e44c421780470b1e51d4018803f2459163e0828eaf040655743e087b91146462c76d847b0a2a176c49942f183da32a474493bb03fa3a3403b8db10f71064e07c806302b2064c1788127020a0f641fb858f0a5207f403b88db0f723b648c583a522263b8c055c0ab0811163e093810509bb143c23a81ef01ae07f4a2484dd16dd02aebb080aa85e3041402382f10b260e940d7858e8b2703e42d983d907ee0e2c9a1840911ba13fc2c685928b670f642e683ab2b3e13fc2c9c52b0b1f3ac433f8ed88a57041406e803924a627aa178c127020a011c07c850f029211d44c181ef0fc60374178852b074a3abc76e803f0406557429f8c0f0f821ee40b0c6f30df21fc40b0452b87b20e2c9a188dd083616344d9865485e317341d58eaf2686080c6f5419381f2018c0ac819305e207b474542f187b20b341fb82f1074a5ddc6558e8903fa57f43dc88432c26575c1bdc3d10bda0c962f592e7086e17da178c11307b20b342b2804707ee0e2c9a18409083610aca67821d2ec202acbbb8cab27264b9c3259416815710ac16680471fca232c973864b0c7e08ac11389ab00560674a9680ab0ede1cb4178421daeee3a320c9c21d1d16064c81a421d8a1e044c10e83a507565ddc7448e831d1e4f74101955d0a7e163cb9887b90de6210c1928e94843b))) (q (ReplayFast.packedGroup 6 0x146412f4035878217b42f593970719001ea3f94fc800b003c0028f83000a003c7b6800f1cc60374688801b1f2e143c3e98f29000e3e2ca4093dd022a3de410b8ec4800f01c41ec8e631a2634441e6807f034e17ac9cb91131ef200d41f585c50255001600780051ece001400781cf1cb203740378f6907de37d423787c729de001c15d40b99616008400b80231852110c2c29423137a18ec10f822b03661b142e7406f9cb20374026801b1ede143c3e98f1f090e01bc7b580b901da221451980f70782039406481010e7e146445e93cd045a4f143cc41019eaa3dac7b8872d054647c435e83551881039609986491ee2146407288bc81ef3d5408a8a330a1e396406e87d31e3e121c038801b1ede0fdc1e6831701ee04cc3248f710e7e1464573823325b903b6243966325262d3c4fd40b99ed63d146ed803b23b2071c0b0406f8a1e396406e87d31e3e006c7b783f719fa01bc0eb858101720f0403e8f55110a04540768f650b0a0ea4b88839d0b9e1cb49e28b0681db006c7b783eb016e1d0c076407da37601f205cc01b1ede01bc2c081d70a1e396406e87d31e3e121c03883f7079a01f47aa8317022a02e407bc0c91106594c07681232fa64d5a05cc88501ba006c7b78cfd01720fac7b283a92e221cb458340b99eaa0454442850f01ba1f4c78f807100363dbc1e6807f0bb6023c1fb80ed03aa0d14bec8211057a08dc28c84070c162c1a03ec48704b2598c68f9293040e467c97b86a302b603dc3938519279901be2878e5901ba1f4c78f8487011e013400d8f6f19fa3d1401d8a35023a4e0c8f48f650f5e1ecc1d4971110464b1c5108f7102d656140cd82ad2fea3d52002c005001e01bc1e58e5d00fa3dfca408df50f92211c92e8f7303da085c11f87a280fb00140078e5d01ba0134683806f07ee0f641e581011f02083c166807d01925b9c8f780b91eb208044418f7307d602dc4d3872f1e4609a40958a970856025427f851325ee1dc47c340b9808e397468383f70796031412c85c5040e3dcc79183eb016e531c3e487b1108e01b4aeb81bf086e467c05c87170f1a0e0c241841880fb0014007806f1cba0374080820f07b20b34023804d1a0e0fdc1e5807d1eb208047b983eb016e269c3978f23011e121c134812b0856106427f851326864bcc05982bd1f0e5fa4278879280fb003c03780051cba0374080820f009a341c1fb83cb018a17141038f731e460fac05b8193298e01f428987c91f0e211cbe3420f9cba341c1e58f4903da00ec7b9835b07d6092c79141019a0e0fdc1e582db034e02dc7b9407d89fe14640804005801e01bc03e800507ee0f64107873f0a325d841d28e5b04bf16f4be383d1109a24fc27c420f87ee0f6473386f3041e159416682b91cc2192435e824599162ad42a6420f9cce1bcc64e83f707b20f2c0f68e551cb602dc0d38e612906192435e88ab2e8e322a0d3c04707b20eac674955b0711064e10383f707d602dc080873f0a320d842de879907a21ae42798437044102de2f680b6820304cc0248101080e48ac573856d0bf61c9c58f410187b25c8c1c48ae52b8a17ec583400581ba01f4287800f00de0fdc1ec83cb008e001406281010aca0b7c10382cd04b21f4c7908ceb1e4e064c9a192f30ab2069c03681bf0f1a54b4059802b01920f34187867d07a2101c04a9197028613e4319974a834f0fac1b487af0f5a53bc421961308da083caeb419399d6106c21592e70b7a584c796885d1845040606e804d0a1e04040d383eb048a097c78d8f270076064c8ec425f86b6047401d8cf6834f01346818f771e8e0d6c8ec8f210f66049c08495928203011c06e850f07ee0f641d5875919d20e2429a86a3085604041f582450b5a00ec9c1811d0f5a33ac973961282033d1c7be803b0de6176c0fb9383113a1812062c3f707b20e944b681ed1fca232c16f820704b202ac4d589d50e8a040c0159129250e110427e400581ba01f4287800f00de0fdc1ec83cb0202080406282cd000a0fac122812b0f463c746758bd10dfa176c0d392f30a6a18149ca889b108a584caeb83d1041f521c97341a7883610ac89092e72c26219a095c3f707b201c403f808f068a0f342f596a3152e4e5c8fa82c325e609ec10f86d2800b03742878d0319fe3d5c7bb81150dfa176c3ed81fb1e42121c0478269081610ac20c92f3086e14d43029395113622843d787e310be477ca33806d26a2057c234832f000a070c1a8812b0b4211cc42881a6818b0374026850f041e0fac12280c519ee0d6c78d40c58a1e03741f58245009a00ec08e8f1d018a3c9a107cf571eee03147a3420183da08fc3d180aa8203011c06e850f07b20f2c2b283ab05b61d6467483890e5a1544107810107d609141f4803b040204747618be08203340c7ab86dd272e1bf44df83cc80fb003c03783cb00fa397c08088672662395c0db8217835207b20dbd5b11cb610ec54f4101825e143c1fb885710f6396c1d2910c80fb143c007806f0796037403e8101034a0b7c0d481b707de4f741228f20836f3dd479283eb048906a61ec82cd040e011c1fb83a522263f94204838b085614742ac88cb0e160d843258d2d2af2489c375952d00564baa0d2c1ed06ea00ec06a94670327071c29f81618f5e1fb40db4101808e0fdc1ec800f079615941d582db2b3e33a42a8856106ea) (q (ReplayFast.packedGroup 6 0xfdc12d848909160b1c13d40f5800a17941ee807107ee096c2408489091611b4163826505060e9412f80f504ae459c01c937728cd0a0e2f283f72b5203e4870425f874a097c12b4265800a17941ee807107ee096c240848909160b1c13287311c3a09ca132c0050bca0f7403883f704b61204244848b058e099413dc119197e09ce2f283f72b520f743b6820b1a6619a43b1869d2a09099675f89292221097ea7a8ed901ba097601c82ba84af3dfca7a8f728497412c3988c2b223107be28781ef07de533c22984d8841f083c08481131e55083e6c58f8483ab095c8bb41cfa0f6460c6159164836f049c097906e83673b5c775830b1d2906961ed83f70a2d066ebbb8ece832706dc72f414d87b209942f58119197e167c1ad40f59dc64eec76c40e5880e2e7a034cb33080e2cba007c3f7090259bc044800f01a9018e28a847b089257da007c515255d00160318005001e006c7cb80690a2a03d47b78e65009a10bc89888f306123dec79580e51ec103d600d8f971cca2e543d787ad107236c48f38f7b147e3e4a034c01b1f1a01a47b7913127763dea034c01b1f1a24a4732406380d2027c1bb8005001e0fdc1ed80f50a2a11ec957806303264114ad88a390b0206640a681271ca25f14790414d829a398c7bc80dd007a20620a6d5b103360374ade803d250a1ebc1f587d510023c840a68f56833756c47288e5701ca396a0ccc3db023e35e43888a26832700141ed83f701ea11ec034809f0a2a4abc031980d06ee003c1d6811d02c6064c09383231ca23cb47938f1d0c922f44baa4193800a0f6c1fb80f508f601a404f8515255e018c1bb980d075a058c3b7811d001e064c0cc810303363b147948f990a261bea0cdc19b138604ac73341998a2a0f6c2f18a27086223420c9c00507b60fdc07a847b00d2027c28a92af00c60ddcc0683ad02c61dbc08e800f12d622a43688193020606647628f291f320d54289931e833306640cdc04d01ba56f43d787b310724b1c8f3815f0a263e520ccc9c31cae399c1aa86bd0c9230ea0c9c51507b60fdc17d85e3144e00a41ea8431068e1ca4bef874501a630ba0b1c3f708f6145495783db023e0c24513843108521c4497592e70b0e00ac31e8533045616e42b940f5800a01a404f8367001e02240a28339032606940b1819901ee0ea407a8b0b098a066c08f804b0ba653cc39840f7867203da07ac3a901ea35ca0ccc3392e1a0ea407bc0f701ba00f4494928507d63dd20b1c1a50672073c0b1812b0365058e0d281930672058c0cd8198839f39844948f888367399c4948f8e82571af4095416387b6146c0b141a59cc624a47c5419b820e066c72f804d2b7a063c3d7419b820e0ee20ccc9c712521cc20c9ce5112523c920b1c11f06c21c749a484c30f2e587423f87411b9502261ed83f700e2120408d808f256e52b4a6d828b02960afca9c82852056022405896690a360c0a095c53d0c922e948f68ba2823b0ff40cc883501a6050c1a3821907aa0f0419e41018a261da207ac3f7075235a2076cad715a211445694081885e047cae38bcb25a60974b8a4069800a003c0348f6d226201841bc8f7880d30fdc002800f010244c40e78e59009a03740348f690a1204bc1f794811bea0aec08187cb000600ec9638f4502c60d3c0768f1f134e03d47aa82ad040e0c6a076c90f03b901a68988e5901ba33f41ed851508f641147b580d51e3e049c07680c90fbe050c0708835055601a47b840eda26233f406a8f1f07ee0f6c28a80ed0ede3d5415888f515ee0cf42898f7081db11ec28a913119fa0f6c08f8309235a10c4214871d25d63dc4289890481ab14541ed806387ee01c40314081801e02040e683f7000a003c1e5929726c6281406a8321028a0ce407b81a501da4ab42ac96e7207647bca8981011a063dd41648509080e2562080c0dd277653f468587c905921ec44af841f12c903de72f8e5b1ca211dca7a40ed86420ce4502842f252e56c406e81a52cf2101c56a85091e4a3dd439880e587d6269a040c00f2b6200141ed83f70a2a60341898061039e39647b283ad147203741f5851f016e16047b880890a263c7c4d089a702063d548d68d790e21018623d851507ee10bc9b188f3140a0c24a53869d11a201840cc84f30e8a4d6a030c0d302864b0c10c9042805b14fc0fb8b08800b0014007809f005a006c7c18f851cba0134ade803d12521ebc7bf87d5100220e48f391db06fe3e047a4853503ae518c8cf8f731eb207ec212811d1e4500b621097690a1e0ddc00d8e631cca00b472f83ef08de06dc03085db0b55018664e83a92e22176c3fc402daed2398c210850f06ee00b4730830b0476394441e848701ca477c72a912101da271a016d7691cc6006c73283f7193a0ddc01683a92372161403080b92e2230a418e83c12556399c5e381e104221bcc0ed93d10b9e3954afc9431278a089ca96840c805b5da4731801b1cca0fdc210850f06ce396c18583eb1ca2121c04083c101ca39540eb858100fa176c4e383bd22420844433802d0c7903960728e6281035da41858e51090e01c472d83eb0b2a398c00d8e65192e326c210850f06ce01fc2e985eb01ca39540eb807d138e0ef408a86fd2242084c0408be510ce11cc23885450a6e210c4298445098d0396a8092c103ee05ac41f89c7100e1274970406f8e7e) (ReplayFast.packedGroup 6 0x1b341fb85e50ec6213c11395f315e618f43a685870732032498e84311621098614585e507ee56a41ee82931b72184436382270e1a1c7c579863d0e9a161c13a826d0192506c130912885270a2c6e483f707ba179414983d32fca1dbc261860f059e586451580a705ce0932149c28b0bca0fdcad483dd04b619a42c3829310520a9402296dc85271d8c2608431263904be0038145025e1e8c0908b330a12143c8318ee30a523dfa145c3f70bca1c64a0397130466089c3cd863d0d2e161c98e407b803a001405a851d07ee0f742f2828b0c221b1c38f84b9096601ec171428b8a3a0a4c25784b9096a1aa43b1884f0052008400c95f305de0a2c05942ef8d4a53c498e82710cee111ca6f42938a3a0fdc149802100320f4ca3884072b420e848fb858709664c743b142cf86760d94151829b22510a4e28e83f707ba179412d82e308fe12ac33487630b0e4c7435280b1051703243a681df844e2bca05ac007028a001400d851b025e1e8c09083f707ba179448d825b166e146c3a985f10c9e22bc45a88c70f5202d43298611166a1e3c3c58b2d0d062ce205ac3f707ba179448d825b0ea6213c10481df0f1e1e2c5948b2b165a2ce414982cf178500760038145000a0f742f28323134a1db409780b50d5200744ac40b5800a17941ee83230eda372410587631b720c044d286cd000e11b43298669091a190402282590732104c05a80b31166040c18880c90e9a0bbc14584671de645e4bb49158851741c4796828b20d50c8e002831b134a147218dc00507ba17943b6420d841a5b22189c02100522de2181c3dd0bca36e418c861085f70fdc2f2817d0d7608343b142f787ba5d12178cb331672115459842e192a6096a16bc01b20d2415cbb48e928587006c2af42bf82fa1d8a152c69d0a4e15d2142c4e109da2c4213dc3f70bca124c603873f074a18e440f8277844e36e2132c6390c7a13b4278822d02aa096a110c3f70bca124c60385190e7e18e411085bb079d088660385190e7e088438983f70bca18e424995a9075a08ac1138587073236e42ba93cd008a440c3e2422187ee179431c83dd0c221e5c3c985b7054a1b5a10ec3f70bca3e742c287810c7104be093812f0672087483141d587ee17944fe8461249905f6a0985f92ac105be1d484c4806f0fdc1ee85e529321aec308402f80363bc49dd8ee0800f00dc0388005003605bc1f081d5090e09940478897008e0fd403f8d6f07ae179c0be828504ee001c06e8cd71dc23ba4bb7939707d6016421b8aa707263ae40178844800f001401b816f03aa099403883e100fe0fd41eb85e7050a121c0478d6f02fa09ec089850f008e01c413b85e7090e0f841eb8897011e006cbbb8cd71dee3b84bb7939707d60164003843724be048c110801f25262a5c35c86bd23ea5f643ca8efe84f705bc0238071000a00dc13281d507ea0f841eb807f0bce0a1413b801b090e023c6b7817d112e38a413d93970206233c3ba4285874a444c7f280f9272d05f61f083d7112e006c68c8d171cca3e4c0be976f272e3dec21b8aa707d6560c7a881bb8376213213dc3f500363ba48b5803923821ebc3d6933d158a01e40fa90ff080e50aa0eac01b006e05bc002826502b209ec0ea93bb07de3b84384916a83ab006c0ea425d9dc209748b7427b808e35bc1f083f3074a444c7f28027071610ac6ac896884cb0c840b7414b84f209d40a596d684bf006c7328f8d1bea1f24423925d22623dea0b7c037003605bc12b91511ede5ddc76a42578036095c020825f172a23643d781af03e207d441c81030b36209445c425faae23ba212bc01b1f0a5da473242538036064c129915122ae23f476a42538036094cbb4892922ed094e00d8ef111fe3ba20b7c00507ba05bc1fa85151926145a0b7d2b70246046c65f801b006e00141ee8d7f03260a140cd83e507e605bc8a391572f0e3b520b7c01b0082094c9dd816f1de1094e00d8ee1125245ba0cdc48100e2096c2cb81388327006c7328f6f12523e3207ac5351b7100de07a80050bca0f7403883f704b61224245846d058e066c12b8115032600dc12985e507ee56a4163977719923b6c30d96131b721ee427442538bca0f7403883f704b61224245825e806f001416385e507ba01c41fb825b08da122c244819b04ae03d408a81930a1e56a472f8d090c361844377825f1eea584c3d68867238212a401b825283270014a40828b0326097e1d2828284af066c07a80050bca0f7403883f704b61204244848b08da56a416382571c3a3dfc771861b007236e40f8849484af001412f8282833703d400285e507ba01c41fb825b08da0b1c12b811504f60994712819a857b14d4363427b822a143c0979481051609ec72c428b825e143ca6786e7010655043f08001295e2a7a13dd3050106219a12bc0f5000a17941ee807107ee096c240846d058e095c7718f7f229604441a442578a1204bc04187b904ae0444a40957f1d99095e72e89291ecd020e1f791ab10ae020c26d82110e662bca07ac0050bca0f7403883f704b6122424595a9058e03d412b804705060e9413b861b24be106c13d82730e6109ee23694cf29ea09cc7ab4257800a17941ee807107ee096c244848b058e095c13d873084cb397cbb48f6884af03d412b83ef04ca533c38497d684cb395cbb48f5484af00142f283dd00e2))))) (q (q (q (ReplayFast.packedGroup 6 0x4d8c308822724762bca053c09b000a01ec00e979901f235bc13d8dc900521b341d28047112e17941fb95a90aaa0e0ca0b85f90e8a534cbb78095014e032c119919715721d8a065c3dd134a12f415182f901d1029e002809b1ade007413d807b0d9a0e94bfe8dc928d6001c51580ed02aa049c8fc90771d2a40fc0e3897c81370074053847b000a0f742f2809b0c2236e403d8007044204bc1198231044e082c57987a309de13b466e868f05d20bc4093821c814f00141ee85e5013618446dc807b0d9a00741fb800704b600a400c822104661b1c113820b15e618f43a38745019616541d485bb1456087409380a701db5ff40aa895912ca358422d895481970fdc1ee85e504b6088400c80290d9a0eb46e48399014f13d40a9896b2c9222cc381944e8137001403d86cd003a17941fb95a9014e11ec24184850136156c2db85c124b610d431c827904d60384142409b814e001403d86cd003a0fdc2f283ad013613b4495409b800a01ec36683ad000e00741108dc9014e120c23d83d30a6a17941fb95a901361bbc34e843516220324b2480cb0c7a0c741d1821101c2008c00b9639020603b42898101024e553c072877717410406080904f1d0e5ddc78f4101a8ca2f9479140ed833a077c8a98ed72eee3dc2065c3d3054a0e6c02282a10f89026eb5d8dc90d9a0fdc2f28763109e08cc113820b0be605dc080863d0ede04843d1824d16220e6c04d8788814f001403d8007003a088429a86cd07ee0f742f2825b00520064053860f0d3a032c2ca83a90a9e16dc2e0863d03c208b451580ed036603740a9860d04ca2c540709639020608740ef85291ee1087682c80571e59054e27a964911ed03b600283f707ba179412d807b000e0074110863d045a28ac31c8a930e8a0784ad484d101da5ff41328b1501c20a7c0a9812720b2418446a8f2c81db03b427a40cb800a007403d80a707ee0f742f2825b003200a400382210a6a1b346e483ad019603dc10e91eb073218342218265232e03845159639033a040c09381df12be25844b2859d22bd08760658005000e0074110807b014e17941fb86cd075a03dc3a289510e8e372434e860f07ba096c00c80210052475c29a84f529be048cb24857504b254b405681bf046a040c515819d03be454c76b87211ee1077ea32830b1f0d067682c8f2d2ae241aa07bc9d90c71032e002807b0d9a0eb4003801d04423724053869d0c1e0fdc1ee85e504b60084ad489a50e1a1dbc065874701ee47ac1cc843f088609948cb80e1145609ac14f824d2956054c093907720b23cb474a9137207d054e4a6894f05aa252a07bc4f529be03b60a1964904f24d1458840cb8c720e6456d40a787ee0f742f2825b003200a43668763109e089c31e85270b6e15d41d686a50d460e64059928709e901ee002801d00f6001c0538483090a101c14140a7808e0f7405384070715029ebcc80210052475c02385150bca0fdcad48555080e40c407c9397060204843d18b7880f7001400e8515000e01ec6dc812f014e13840ef40a78a2a0fdc1ee85e523ae096c00c84070416067203dc005003a14541fb83dd0bca01ec2a7855b014e0f4c24184df09c6138418784350c7209e413585b501c2152c04f80dd2d5203b2053c00500f6156c00e851907ee0f742f2800704b6087420380a7226a470cb2a896b12a623ec0a98a18814f001420383f707ba179412d801d0a2a001c3118005080e087430783f707ba179412d91d700f6165400e80070be2006c1658301019613942758be701ee293452988fb0c9a029c45789e110221a1c146825081ef006401080290bca0fdcad487f312a6230c093809f1af5032e002840707ee0f742f2825b01ee007428a84c92b52001c579822d043e09843068ab9259a032c33d8bc7053e293452c8a1906562782130cbe709fa592447d421d800a0fdc1ee85e504b600648eb801d0a2a001c3b18407041604840cec7a3062501ee07b801d000a146428a83f707ba17946e483ad28261d1427284e10566475c00c807b0c1e254431a85f304b206740bfc22b02fd03de00e800501ee13845798277000a0fdc2f2801d01ee138431c858515e6137c24285190a2a101cad08227045600943b189512a5a0a9207bc01d000a1aa4010961f01ee36e420395a1044e1394579412f8606048207bc0050d5201ec34e860f003200848eb801d0a2a0fdc20395a107421394b218443054a2bcc55c80e104564a6203dc005003a001c3b18515041604843d184071259007600283f707ba179400e8d6f00f61b341d280f9016a04bc3b6820b057e36e205ac6cd074a35bc44b85e507ee56a41ee9363085e15549a684bd0e3205f203dc01d008e00142f283f72b520f7407c8407252e0e2c818851d0aaa4e5c325870700f62bca00ec007003a02d42ca80f700ae073476793bb1d95073606e80390a520aec82840f781ee073205ac01d000a0fdc2f28007075a1b3405a851d1b9200dc4d284b905c605f449693191b6902d618d80b4803b00142f2801d02de0874954807b844e1d8a00ec00507ba1794003801d00f604bc145826104ea36e43088233044e1c342588af30d521d34064961884eb0a2c1fb85e504ea1c3425d84b123ae1aa40148019052602ccb0c829b06760d92149c60f07ee179406480a10e9a2bcc31c822b033a0a9213ac28b1b92) (q (ReplayFast.packedGroup 6 0x425c2ab81ff0111026e003802f003a00dc04d8005140a430c05390c881974c5c34280d70aae011c2179294806f00145028ea2805f001c00e80050b2a00bc1fe847b006e039c2f282af04f660340428dc90a2a00641d29363085e17e40658a2b216e42340e382ea81cf00bc0038097b01a0e940304037805e001c2ca8005003a1454c0683a51d3a147c75486bd00c20abc04289a51b9228ac3128036805f00146cb8007003a00bc04d8097016a101c94b4097800a155c8988097000a0fdc6cb80a7215e07f49b183eb1b4e4acc4cc87b9210a210cb0992ad0ab2560c1ea84370591029e00280a70aad026e1908006805f001475083210aae05140178ea5010a269474b8e99007e07fc4e28089858a4ffa017c321062a00142ab80050d0a3a741d2970d1732192475440078112001c017847b07fa0074002857703d600e402b83db0a2a411446987b926ce16c42f293df134a21dc48f9738811300bc1fe80050b2a001c6cb811d01360abc6e489a50ede0224855908f0d7a5ed45074089805e001400e8595301a0eb41fe851508f6026c2f280f70e8a0abc00c89a5000e365c08e8dc907b6022401c804d076a44dcb8787af00ce035c073927524f207c492b81031b722f2ca5540e781ae106c22e878681370074002802f0b2a14540038d97023a022401c980d075a02f40b190a72156247c8478a330bb6192414040898b2a3a6c75480bd0d7a0abc6e489a51456302401bc2331375001e01782c7000d00be00e8005005e165401b80890aae015c00290a30d0a427a01bc02f07b6165400e8005208a587c28d804b02de174c2f285b1006e155c04d80572146029e1f7898b01ce1f1a04dce9b1d420d9ca79403787520fec049402f800a00bc0448557006e430c34290b0806f00740178089075a5c341fb809b0bca1b346e4803702fa4c64171408987b60fdc03d814b0bca0222017c005003a15dc00e8005005e0fdc04d8557134a029c07890a30e6244dc0859085057a5192078c557062a11dc4c587c70faa20e407a891f211e5ed407840f58c621d540f880f4814f365c4d285e52b52051474d8ea11d320c544e282251d2e213c10496c11812252c414409b800a155c05e8e9b21461fac853803907de24649e4908f037e071c4f8907e805f052c99a8088803b0014017801d140a3cea00ec005005e394c00e980d074a3cd40268db126c601843d6856b23b23cba00ec005001e155c0178f3922620072017c00507b60fdc0078557014e179404d802f0a2a088415790451e823cd405b89a527be1d0c7988f2f056207cc5008a0b133a1dec076c23313ed00be04d80a70bca0014007855707b600bc822851b02dd026e05380051e7603b428a8221055e37247a08a2b01361af41168233021e24f2076c0051ca60fdc0078557014e3ce418a802f07de051479d85e5032233bc67989a51e624f240e38f2f109e5b0491492611051029e002800f0aae394c799819107b60fdc0268f3d014e03b428a90451e6a147c5128db11e5e1eb441b81d705e6019c1be837f1e621dbc06b845f0836117429a82b12bba50c461240ed800a3ccc2ab83671ca601342678f38814f00147998f3d001e394c6778f3b23ce20fc45180a7301a04741d68f410c9206b40b18f30814f00147998f3d1e76479c41b91ab13163ce204dc8ef146d01ee038848104b500be0028f39003b1a1479a400f80e212041fb83db04b61794003c00f03490016003801d01360014017804700f603b405383f5112e0f8400d80f9058605242948cd71dc20e944b681018716514ca69824304fd03b600d90692eee3a4a03dc01b1e56399403d8f84814f006c10781b702b2113ca408e931dd2260c43a81ee813700bc002943d281610bc9b1801d0036026c23d94a706120fd45c685150c1e007cb2088551351026e0178007003a44c404d801b0ae215ba04dc02f003a097a03dc0dd0a1e1f4a017c007003a00bc16b801b0136007412b802f800e00bc00e800505ee006c03d9057013712dc7b7407b8a2a006c23d83e300f6049c04d970f0a52162408287e31d8e0bfc77f409b824e006c7328f6101ba00f45ca92850562041c3d783af261501ee00d8f2b2e320fc2017c02f000a001c00e82530326006c1e891a7049603b4088801b2afe06bc3dc8e93058a3bc2017c07b000a001c00e85950036029c7ce8193005e015c04d850922ad029e27f8595003a001c00d819301363a4c76a8c2b1de1026e00d80dd00ae415c419915680f7026c0538005000e00740a283dd003606dc0c982532c7a092c088810100f6144c1aa82ff173a2e7c5c987e3240a08d4b87876522b90406b1e83dd280e0cfc38c935d10aa5f8cb858e0b0b2d026e0538005000e007400d81b70326094c28d963d00f6092c088809b05fd029e0538535000a001c00e801b0326094c3f7824b02225194076c1cd1da9029e00d801d000e06dc0a280050326094c28d807b014e064c00d802f01ba18b41f5825c814f146c1ee84ff003606dc1f984071fca0b848f6801b036e182430397c1060e0c3412581112cba026e3f187e10fca4cf43d8957f07e20b148ab407b839e3e6a00ec0050bca0fdcad4801d00f61b3404d8897008e35bc1d280a708f6120c2428c7129a619f41ee85e50c220fdcad4827b1a661fda053c005013635bc44b801d07ba179413d80a71b72) (ReplayFast.packedGroup 6 0x21c055806f007201346cb85db03fa44bc9b380d70f821ee43de88a310861ec401b87d7037e01dc8488d93016e022203bc049040e09648cf878d274d01be018856501020f641fb8007000a3cd403782b901763d02017c005000e0fdc01880811b2e0f641668087015615947298cb31d4a3a740fe85db06d20fac06585192f8e21142de933d01e653bc03b8557092e00ba065cea505723aa405dc6bd0de6192455a8c8b079a1c9a055cda31e6e3a7c85e90ad007202dc9b387b9014f210c044d6132bae0f4419240878102001c0028087003a022402680810062001c0028f3d218a42cc01c81372612155c42282df267a2f8c0394089809a00c41ec82cd000a365c1fb85db010a00e40fe912f26ce035c3e087b90f7a228c42187b1006e0224bd896132bae369c1bd4089800a42bc8489663014d00760028007010e3a94750801d1d39021e79b8e9f217a42e447590ac810b3cd4bd88f38810300c40f6808100620e941ec8007000a159499c8ea31e76432485d8dab0a6a00e40fe80750bb61f0445186052aca1bf4bb08217212d020601883a507b250cc04081ed006102060188049182a106c2ac856d01020e941fb8fe507b2001c002840909fe365c042842b047e4e5c97385570c9611d4086863f094602ac108886f10ce21c440380bb0f86203c8624085800a00c41ec83a51b2e0fdc2048049182a3f94003842b272e4b9c325863f0456089c042802b2a5a18a2042cd97047e155c1d283f71fca0f6412d89ab0dd606a40a28f39171e3cc2040c031074a0f6400380051b423cdc74f90bd007207f42ed804d03ce4d9c84187c10f7208fc99c88a3235614d430089130c9242e4bb090c080fb02dc9cb406787ee16141d4839d0c72569420a4061810a0622018c3f7000a00c403085e500ce3ccc74d907f03ea05ac95987b90f7a46bc3d882110dfe18f485285852c26427a033c07d047201f403085e500620fdc00380050102021c2109329106e21043e180670112584c840406788424ca442087c307ba1794002913721f63a643b6820b00ce022e3778762811301041ee85e51d2e4acc32e81f103f201c41638db90ec641f45de82a50eda19a2043c7ff210501f603083dd0bca00c40028d9707ee001c79b8e531e5e54640b5883700fa2a8c79d80872c263cd2043c3f70bca56a41ee8f9d07525c44043407d8bca07c40f987631e621bbc3b6807c80c300c40028d97000e02246bb80611e66366c6ca8d991d3641fc02680391a0205ac3e087b90f7a46bc40391ab10861ec410882150426561437f90a5017e427c897836907d6560ca7e80df01b61e7421c808a817f0ea4b8892ab208a021e05c851c80c300c40028d770112001c0308125000a006c7298f2f0bb606440b585492d425d4c5788aa323aa4d7c042c1c50de6194489388ae80c3049479b4031800a365c1fb80070062018404485e507ba213c10486c72b521bbc29a801f0aae11d404282210eda1e8c04382231d36428c0268674810f3cccb728e52810b11d4002807d021a021474d90ab007214346074085adca019a00fc07102e6007a033c04108423aa428685031996019c750407d9e66394c7a08421032214342818c1d1e7211d4033c2c70aad01860188007000a428479b90bd1d3e010442786c7009a011434e85350eaa5154a32884103f2040c3db909300ce096406b948c806305e40038005003600c42ca81bd00c202146768cf11e663cd4729807d06ce176c1f581912a32204c798883f106e07ec403884325ca5b54618847308e215140ae408580ae36546cc909f010a02fc74d407d806216542c081d7000a001c2f881bd00c2365c7998f351ca60d9c1f595192da620dc79c92e500fa060a030c1d71b2e0fdc2c2961f0752173c1ce8023002e3f9423c4031810e001400385f100c2032c79980851d36392c95980d70f721efcb3191ab23be155c4c586892f9e428c37780312155032e10380050102001c2f88061017a08ec29e8e53108201340c885fd0f6e06fc0338259233e54b406b8175241e2bea043c0050102001c2f88061010e3ccc042908f1d36176c08b86fd00724acca52929d0f821694b3240878be2021a04dc6f30c9217fa044cf3d017a429a043c0bd276617c405e823b0a7a204c63f883e810b07f479940818aee3cea030d0a1017a3cda01ac46d006900de01c86fd124a4a8a01ad4fd024605ac972879d2b0a11d404382fc805f011c1e085eb006a0b3423e8535086e0c14302401d80b2176c02a4007800a006c003801d005e00dc86583ab301900de002800700363a9c017801d1e7e00e401b90b51b621ee43d694692116502c9b390ce806f44c4017c01b000a001c79f90a900ae0014003801b1d4e42a479f803907b6007428a847b2e1e1ebcad381bf226e422c05e8209008a0bdc120888d2135007600380050036431c0038005003600748548f3f1d4e00e401780cb216900be00280070036007489890a8803b0fbc00d8005000e3cfc75380390bba298c31893c90f8e1f240f881bf107244943aa908b00ae01141204007800e0f7c00e80051b2e00bc01b804d007202141fe847b0a2a603495783ab074a42c428f8db1219a1eb4033804726c610bc030978f2906035c04080e914560a6c4584085803a001c002802f006e00e41ef83f7013617940ea8085134a01ec8618c1b1b6a))) (q (ReplayFast.packedGroup 6 0x3c1210fc0051fa508760028fd0842f00147d84215800a3f52109c0051f91083e0028fca841b001480d4201800a39fa0f7c0051fd107b60028fcc83d700146ab41e7800a32820f0c0051a95077e0028d2683ab00146b541cf800a35920e6c0051aa106f60028d28837300146b641b7800a351a0d9c0051a4506be0028d36835b001469f41ab800a354a0d4c00519c106960028ce2833b00146aa4193800a359a0c8c0051ac506260028c9e83070f7c38c8c2682af28040ab80ec81bf550c3df92c701bd060603c83e70876140423787b90f7e215c9a091df10f6135c2eb85d927725f34252833711c255a2012c02529865482054c71907920f1c3cf81f1015105f6257825a82f3001473a4177800a3f2ca918f0c82b3056412d4175ad5e481c1be416f913e53920b1c5d50c861c020acc80d02b213ca0aec673090a05644f384f282b31214371825a82ab19dc2f787aa815f15f423785d50c861bf4b6382d910ce211445384a50c560e5a046c0af0162023412a41538a7a5cf20a5c3a501b7011c06d90e0829313fc348414797ba101c5f5413b80e20f1209bc3db097904be2ea82052391049e1bb8166821b17543218f1881ef10b48d340cb83fa032a07ac005202503c601f80f081e7045c65740f1840614fc22b807881d711dc48140e988da051cb2740e786ce581ca8c40df8a1e4bc206dc42b268503160628200810b176c04240cb8bb64eaa05fc2a32f6502ee1058db8816f1794ad4861a8157055c17a40a787f60ea47f2805fac3e008c1fd961f0b0a02fc1d4801700be0e745e397110456173cafc82ab2a290276089824e81131a7449a4087841205ca042c9252461020e02383a507e6444c01395e31095020633886db2f2101f6014897480ef0fdc1ee85e50aba504c2fc80c280c31084a0e404d87b244ca003c3b7000d00d6333974880635cb4437401d883614d46e8401ba73247b492840158a7e071c0fb91be800f1bcc8de40058036001400e8f3f000a007400d8ea7000e00541ee8dbb1b7e35bc8658977247a422a003c01b000a00748548f3f000a001c00d801d217e3a9ca8c88410f6e00f40268421002a1f5c93c9383037e040c2cd80d700ae083489b908a802b006c002801d1e7e001400e801b1d4e00c401a90a9219e001c85f801500c242d200ac01b000a00747538015219d018686583ab008e4d0c20d8ce90a6a15948458d010f821fc4451820300760f641f9840909fe176c0b5928f1c5602740308604806b001400d801d017a3cfa018c005003600748678f3f017a42a400d8005003a3cfc7538031216a00561f5836900720014003801b003a42fc6de80150bb607f489793672f62239c06f80db0f72085410991ab102e1f440dc94fc80630074002801b008e079c84583d90b2a0e941f9834b071614d42ed81fd2a4a1924204851921a50076018801d28d600d40038d6f183600146cb8ea31e7617941fb95a9297e05aca1087b9235e0844579863d00ee584c858407787b20fdc1d285870812192c01bd397222500d601b8035003a179401883f7000e001403b937728d101de6cb946b0bca56a479790830072584c3dc865d2566186c0f88db8806f00dc01a801d0062001479a946b247a420201bc035009a00dc8ec87af267a508400280070062007401a83a5006e071c02691d90f5e01dc3d6803b1b2e16542f283f72b5201f413d8dc91e821af452984cc80fb0f641fb83a5081213fc2f295a9026a161c79c846f01061dcc18a926b0422186ca1c8af324a21844209876080ef4cf4a108f36806f001400e80311b2e0f641fb83a5081213fca1585e52b52001c79790832226011c20d842b07160a0c30d82430aae0b0483e84750cb500d60028007006200742ca80351d3a394c2f283f728d619bc74b40359d3e394c1ec83f7074a1024a1584ff1d2e07d401f80750f7e477c01a8ea90a3a0b1c2ab86592ca23a64377820b0ec500d61d2942b1d2e394c2f283d904f61db47508e99005f5f44361401d810200c41fb8005005e35dc00e80351b6636dc79e90c91d4a42cc95987b92c2617b40d34035803a00140178d770102001c00d8035009a00dc01c92b30f721ef48d588430f6201dc1b483eb236653f492e832726a6060461895831c960ccc0d58295087a20743e888950fba15fc09d85230a421e74075881680ef4acc3e088070062001c0028d9d1b3e42c4840968100df084402cc3d90756567c1fb81a70bda192c31f4037800a001c0188081005e35dc00e803507ee33cc6778f371e6a3cec2ed8085016e069a01ace9f1ca63a5c74e803f06d20fac02c955d0f821ee440391ab006a4b9200ec005005e35dc040801d1e7a42247528999216500760028081005e35dc00e804d006e4acc0f387b90f7a420442187b10bb6131c6c087d6806f3cd46c38f2e803b00142ca8d97010200bc6bb8031000e3a7c7298cb31d2e3a7400e85db007e0da41f5835b0aae2ec48da402f810200c400281790aca00bc8588ea31e7643246d68da9093500be00280810062159402483d907ee365c017933926861564043842b2ec20ae401b86bd18ba1a3432483cd1b6e4e4a01bcdc700fa42da017c0051b2e00c42b2808107b20fdc00382cd010e02ac01780371b6e3cf48598039016e029c3dc80730cba05345f14037805e001400383f7006202046cb83d9059a) (q (ReplayFast.packedGroup 6 0x8be02182c905c2007418882230eb209ec17391dd05d108868e082e082a3082c3098519180e0d841d685c10f35010e111839b003a0c440a88043273621043db96b705c10546170801d06220e6c1118053044205441624221819e0ba41fb834507b60e6c1118043003a0c442f289a500f60c5419780ef020e0b0c28a828f0ede47040f982b10f5e26740ab836e81ff0174067401d85c20e6c06e822305c2007416480ff110e0b9a07fc223003a03fc1cd834505920b8428783a900760fcc09ad5190842037442092030f6e10dcade804b073d03fe247801d05920b841f982230736033c17480ff07525c0cb0f8585301a008402586692b7a1aa43d796eb058903fe111801d05920b9c2a182e1038e123c06782e9073603741ed83f301fe06a416f81350d7a144c8ff9213242a2c8448a8b1d0ae60abc35480c3095a593c593822f187906a624780cf05d20e6c06e82c900da1ebc3ea883923ce0b142f29335234e088419783152d720b0a09ac48f019e0ba4111801d05920b9c2a182e1038e0e6c06e82d905be1af4289880b026a2b7c5df898f019215cc354876705520a8c25682e4826b47c48f68adc81ff088c17082e7038e123c06782e907360374b8682df0d7a09cc8f8920115b100760d283a5003a03fc17483a72e1a06a207fc01d091e033a01bc0cf05d100761708223034a0d1400e85cd05d20e6c01b8f5b058900de0d285d501fe0b7c3ac82c3026a0fb42c18161065e00dc08a835f062900de2ea83ed02c20cbcbe883d9034a0b649dc88710fd24bfc0919113006e10cc047813b0dd25c720b0d301021204a44ad40ff834a0b64be880ff0ce2069a07fc6f3034a0b640239113086633a429a87fd02de0ab4081810901fe0cba00ec34502c20b841738223038e0e941f981a52a9a13fc1cd80dd00da1ed43d987a5258e21840d48c07058604d4980857b065e0a6435c846b003a16ba14cc27305322b645d796e7016e4fda14cd2151606168c58080b7232909ce1398bb483530b841cd80dd05ce088c0e383a500360b7c0d486bd04e74854582416185c2088c16282e70a7e071c01d839b01ba058403641a985ce0e9400d97d505bd053e0a7831508de0e6c08a950905c1053e210850108de1324b31825901ae0b8401e9519204620f4377886108d6053c97b831f068654e20a7d1bb2a3220dc02e831109924e041e884892f7e0ba403382e70d7a0b7c0a7822304b22a3a0a7d519107e1fc40d2802d04e60b1202ec4210a0211bc0d483a108760ebc02d837d00020e6c4188ec91092053c43089f880b710ec1f384210a0211bc41b883d1086215c43091df10620e4443d84d708c627e4250800900b6017419b86d50d020a649a0840f103a148432f43af88de249cac4434186820b82001c1092752000cac44341884200f4b6980dd06221c8c90142a785be567c1ec83bf053a0fdcaa682c52e1a0d141cd82a705861414170834105ce14f48f38c4b107a15cc8ef9331062a242c197814513810d0616f970d068a567c15382c3053a0b840d282d92e225b4c18842a785c2567c1df93cd0e7e0f0445e839b07b20a74b868345045a1e5c3cc860d278a2bf214ec3d9068209fc15382c907b607bc1ee8349080a0bac287829d05d6143c08983bf07760a34aa180df09221efc091834f23be13d4a7284a9278a5c9c14a4341854e0f6416483db03de140414e82eb022619ac155c03905190a9e1ec83db03de0bac2878403080a0d04146429d87ca0f641ed81ef08360ebc19d82c907ba0d2420184050776035c175828d019200e4aa1829d0f7a0d3c3d891c104c20fa415582a707d6029c1258c5117590fae1d7833b05261914321829504961e6c2e885cf0f324fec34e85270db640821f4c0c901c22c6489643e587b20f6c0f78403080a313c28782ea87c74f6c9f44005800a2d421efc00513210f4e002891c879f001447c43cb800a1afa1e4c0050d350f1600293d2877b0014b2543b9800a2f3a1dbc0052b81086e002821a876b00146ad43af800a34f21d0c00519c90e6e0028f02872f00146a64393800a3eba1bdc0051cf50de60028e7c86eb00148024365800a3e9a1adc0051a9d04f6002813c86a300147fd4349800a3fba1a3c0051f7d0d160028f0c867b001469d433b800a34e219cc0051ff90cd60028fe2866700147d04331800a3e8a197c0051e010cae0028e68864f00147d24325800a3e7a191c0051f550c6e0028fa8862b00147834313800a3f6a188c0051e150c3e0028e72861700147fa4307800a3502182c0051a850c0e0028e6e85ff001465142fd800a329217cc0051f8d0bd60028fc485e7001473642f1800a39aa177c0051f850bae0028fb485d3001478a42e7800a3c42170c0051c9d0b7e0028f1685b3001467342d7800a3eb216ac00520050b3e00290088593001478442c5800a3c4a161c0051e1d0b06002900e857f001480e42bd800a3f0215dc005200d0ace0028fd8854b00147ef42a1800a3f5a14fc0051f650a6e0028fb8852b00147f94293800a3fc2146c0051ce10a2e0028ff6850b00147dd4283800a402a140c0051ced09fe0028fea84ef00148004275800a4032132c005202109860028fe684bf00147fc425d800a3eda12bc0051ffd0956002901884a7001480a4251800a39e2127c005202d092e0028fec848700147de4223800a) (ReplayFast.packedGroup 6 0xe6c210809b1892314c58380dd05c1017e03084ff012a0b2401582c5003a0d1416f86f30736028400a85810a3a108404d81a505b202ac02f8c4918be1d7463281d709d6174429a856317ca10d40818109012203ec197405f812a028400e81a500c20b6427f82c900560b141a282df0de60e6c02f83110842026c170803d01ba54640298c1d108211d43db832f00d60224a4f40ab803a0d1404a82c90842026c05c80ab0d3e311a05cc01d068a026c01582c52ffe0b7a055c01d068a02541648421013600ac39391fb188d028604d8095059200ac162801d068a0b7c379806109fe0e6c173853d0d7a2f9408181090b960cbc62b808918c5026e2038060812b00ac162801d068a0b7c379806109fe0fdc00a83d90aca0b9c32482b90d7a0282030c061059202541fb88b6812b0e6c03082c905c2037400e83450a1e0e9418880150aca0f641fb802b058a0b642ed97b1058602e439f809b012a01c4243815d279a13e4069814d0e5e0e148cb8b1e812b018416483d907ee0e6c00e83450a1e02e4170801500560b141d283110bb65ec41618565034a0b6419780ab08364bcc1668094817300542b282e707b200ac16282df0572192486e4095836a1cfc10c83d125ce13e404a814281570e6c00e83450212018416482e1002a00ac16283a50622176cbd882c301ba143c2b282e72ce221ac438885b0fd2308c232815f09ee0b7a030c2e1003a0d141cd8061125e0c4204dc02b058a00741a286ef0dfa1e5c1b0831480c300f41cd801d068a00ac162809b05ce479c41e886123be143c21080dd224211ac61183150d720b7c1b0879b0f321bbc39f8060813700f41cd83f7003a0d141d482a70a2204d2030c0610585001e173801d068a00ac16282df01560b2429e823b084220fc41e88a323be001c04d40ab85ce0b7c35e801d068a143401582c50de600541ec82b9014300dc2b68244806f0f645a38ab518ee322c14b95c480570b841cd802b05d20fdc00a86c705b206944278209003e0cbc00e8345021211d4a3582c90dde5b92015c01d068a0054170802b006e15941d482c9062200ee01e9519286a0e6a01bc02b0c3a005400e82e1068a00dc16483ad28f61084a8c883d10820e6c43091df0f6e56f406e850f2ce227e4025832f086e0e8c0228984806f069416c801507ba25da015c015003a0b841ee83450aa650ac17382c9007a546441b884328020c441f9840909fe04d41cd401d891e00dc015801d002a00ec161980d075a51ac04b403b87360b84015831124ba212443c800f0eb60cba015c01d05ce069416c802b01aa0e6c08e82df0d7a144c01d8099a7325904a53403b8a2a00741738c771516192415782c480570b0c00a804507ee00741ed839b001e0b84197814502520374284802b062a1dbc1588107129e2b345c88b2b0192026428d84b90142030c16f8eb305460b92015c01505c244c4164801d05ce269416289f1037e06a409582de803b0f6c2478015034a0b6400e81bf019e0ba41fb802b06220ea4b888c290172587c2c294632b0e345400b85cf0ac644d4a8a402b802a159416482e1007a0e6c01593b5044100ae170848f019e0ba400a83db00860b14007832f0736037400e81bf0056467c01d96bd062a067c158810703f626d201dc015040e0c540f8848f019e0ba42f683d107aa0b8402983db00860b142ed8565059200f41cd83f7034a0b64007902b065e03ac15881070586529c11086ef0f5e1eb4b6a92470faa200441188432dfa180c1d883530e0a0e52015c48f019e0ba400a83db00860b142ed856505920b8401e839b0b020fdc00e81bf034a0b6403d832f01d60b0c28a828f03320114110802b062a1dbc3d781a10562041c0ab818e803b0b8400a848f003a033c174858107520c440298565059200f41ed839b01ba01ac3d6884324ba0b0c0eb803b058a010e2f293de8077145423d803d0736037403587af1072208c1ed8015034a0b641be841b001e066425f8137065e48a418a81030dde0ac40fd818f01562ea200ec01d062a0e6c00a848f019e0ba4b8682df0aa6075c1aa82c503f62eac1198ba6803b0e6c00a8565059200f424780cf01ba0ba42e382c500da075c10387af176606c45d34015803a0c4401d82e7002a0b0c11182e10376497201dc04300760d12021c043140a0b2201dc043059200741888015058635bc16285db2f620b8200ac11500860b2411181a505b20e6c00a81f100760ba417081f701ba0b141178d6f0bca36e41808dc92f3a0b7c17387e70ace155435e81c70052263c48a91f92edd00ee06782e1091e0e6c1fa804305920f6400e8311044600ec06e913905ce0eac3ac972305be08843d688432bc215ec05d82c50de619141c340bb875615744fe98090b92076c4044015803a0c441cd822300860b2408a801505ce0b8401d83ab04421ebc40092c5301a0d143ac82df1ade0b140b592732b0a078c197401587360b8400e83110446014c01d80dd2c1a44e400a853505d202ec162411580860b2400e831104460c5408a8345019e1454174804d05ce07cc170839b1212583208ac31500860b241ec811508360b8402392f3071214d41d582e70736088c0e3801d062200ec02980dd12c601aa08ac315003a0c441118115058a0b841cd803b2382143c4369120822b0b841cd80dd0a1e045411788ad05bd)))) (q (q (ReplayFast.packedGroup 6 0xa72055c0bd051901fe1ec805f824a0a32017c02f05e6017c178817903ce0bf417083dd2ae225dc146405f805e017c28d87192fc60b841798427182e213c1468589067d017e017805f04120bca02fc05f06060804178802f05c20bf4179811103f2109c289828d04721e44128807f0d7a2a844488b4c80ff1e4430c8250805f02ac03f802e815735bc017407f8b2a0f22017c003007e01fc01783030e36082c29d87630a6a07d41bc928f00ea06fc3e09765100e3d7203fc003015608041288647005e0c0c03f817905e2144410581f5028d02ae178803f00fe00bc181817904020de410587630dde4f6c288811325aa594414082c7065501fe017830300bf0bf43b3402f800607fc1ee8251015601fc1fb82f102221a9c146827b0502017c195968b061e0e94b81802f02f1017e08883f70bca079c05b807b0c2205e4377805f21f501fe055825103ce0bf41ee800303fe00fc1bc80ed07ea0bc428c81110d4e01e414687c10f7202cc4038843061e516421b889724fa0cac038807f090e023c1eb85e72edd03b61bc80ab04a2000c0ff803f05020bc408886a7051a03b40bc90fb08de1f043df87c323be4fa454d841b02121dac29a9251061d03b6140837904a2146c0599065061d02ce1f983a52a9902ae17880b307ee000c10083f5050212640bc80ab07e60c3c1e382cb02220d540768d7f295a046c13893f901fa2daa076c2812d160caa059c20107ba000c0ff80ff0bca0bc40888355021e05e403d832b01660a040a2850b122e01ec165876f05622e44595894f02f902ce16582af01660ac4076899c821f43ec24c85110dee1efc14091df058e594419540ff85e2000c100810f050212640bc837903ce0bf41ee87d901fd043e100825106f2191c00182f106aa144c35e810f022b05e428a809918ed043e87d86f70efa1f02084c8070fe205ac93f410780e201fa080c3dd0a361c6404640ff83360caa07dc46f1c49038620d88cc8013002404f800900060384a3e9571042d0386104848f07ea0024001803901f60dfc42087c32a8606f407087c528ca19741dc9293003e0964bbd966281c30024022820907ba165407040fb808a08241ee80090b2a14d4070c6152cb60744439956f00060384ab8825c81c3000c24780fb037a0c740c692fb01c227b4b31809c81f755c4001400981f6098400182eb2a861efc8ef87bd10b61ec43dc91a90f82044c1fa81af067a00e426480df0a1e124406e9303264a0ca40df81c90386071c0258009009e1f4417c904d0fba082409e80452ce259449f582410d16107429282b481f7123c07c80cf01a716541d28027087e0fd47f283e1008e225c08040cf81f20f84001825d060a550c3de87b12606071c4bb8212818f0a74b9140c38e7e22f4460863b07aa17ac20b80c6817702f41a440b980820aaa031c3db07ea11ec0ac815d02aa018a059c3db07ea043c44183432bed018e961806304fa1d2a057c5db2de102ae10082810e6a0de2051c04104ae093c051875526524f8c29a841b042a389c12681f902720e4c08582d100f2002cb4487b88147095c127883710865174093826481431a74645409b824225d204ac46f06d2205c02a87b900025502046c1d303e256dcb8587bd07a220ec26a861081131d4c37986490d7a1b24122405b80b64e72035d247085e4e92030d5fd00bf478454d405d918a0bec6dc403d813e0cea01dc5d508de00ec181830f022e081490d80ae807700e49338923056500ae8ee8216803b0a4c1db89b10495005619c825f11e2084a003c5090a260992001c05d062200741a28003059200ec1704003800e00f428c805d0622000c174802b058a00741a280150aca0b9c321857d05c20e6c28780dd18ea2c6cb738590807b0174188800305d200741a2802b058a005416180ff08de0b242b288d705cd001e00182e900ba0c4400e834505be001c161846f0cf20b82003c02b058a00741a282df0de6000c174864500ba0c442ea801505c2001c2b281d7059200f4a8c842102ea20fc41b81f11146210c2ff95e10a6a15ec6f48b22800f0fd416f802b058a000c1748645000d01761cd805d065e017c1648015074a4ce40248c15000615941a582e900560b1429a841b07b20fcc00e8345021205bc60282de80bb0054001805f059201740d28049182a0e9499c855902b615941a58485003a0f641f9802b058a0d1416c80710b3e0a5c18a831707360b8437e80a301ba2c1a02fc02b058a000c174801d068a005402f82e7084208ec41f883d1146477c0a991e50dde1bf40f8831500c20b0c12c839b0a1e59c419784870232598c6c7938080c300ac162801d068a0b9c00182e90ea208ea02fc2e107520fcc00e8345073600f4287813480bb15940134035a3f657e40ad85d0800700741a28061006a1464161846f00560b14170800311da0c42001c39b00c200d4170801500060b2428c82c309fe00741a281a52fa2017411f832e80bb59c443493008007018401a8519058613fc1cd801d068a0174188800305ce0ea41a04003803a0d14030803508421464161846f09fe0e6c01582c5002a08ec41e800323be0cbc84e8103029d00d604a802b003a018400a81a505b20284022805f286201ac01a872d23861a548fe826f04da076421a808d01660c643c6406b80be0254164802b058a00741a282df0de6) (q (ReplayFast.packedGroup 6 0xf740118029015756841eb843f24b6009201ac0010752154c00183f91fca00ac0028039091e0ee403987c1100e1ef43d88f5b1076018c156803d0f7e477c7ce84ff006a14d403f925b1056106c254838105f20424150407f87ba0fe42f483d7090a041c01081212b42248427290d0806b000c2ca848f0752301c7ad806d055a00f42a98f9d09fe0f741fc8025073a0e7c2c1802107ae00d2036c05705d500d600180010072123c1dc80730f7e477c01a841b1d82128c309846d046217446299431015a594c09180de806b000c0008039091e0ee403987bd0f620fe47f2882b0cfa00d42e886950d8a184c1f48d44806b06fc9894025855a0ea46038f5b007a0fe47f285531f3a10fc22184e509ce137c012890d006a594c03685d1208e08ac11a834c80db50c49e280b080c7385c77c800b042e56f417c40358c1a252401a402b87520fe47f28f9d07ba00ac07c855d24162bac699801708225682015c20b07f20ea47f285531f3a0f7401c803d04720bac17c954101ba12442ef81f50f821ef41a788070f624ef41088237037e4a3c0328535009634cc21f95a08037002414585950006015c7ad827e8013000402a800300360024015805f983e090a015c3dd2802211499e88392a864e74175802b1b2e06f44bb40098516002412f401b87e60e3c1ee80030002018c02f806d01f202cc1d280271fca01fc004851909ca10fc121824f003612441aa830d054a1c3ca698d3280ff00e41418285038e1cda036c38f00be0f140e380090f7609fa031c38f00060004bca83c5001209fca8c88410f86550c142405f83da002460d403b8002000c01c80550076087402f827507ea0d1caa087b90f7a210c42d806301ea02f4a00834906a20f641d28027180a10dc106850d01ba0dc202fc00300be018e2b280ba80bf11bc264800301ea02f41a4834b23a60d4201dc0030002017c01d80f5038e00e439b8346807709d400180390b2a015c1a48347022600ec024405f8002000c01c83472a821ef43d8805f23820d4202fc001000600e41a395410f7a1ec402f95cf01e9017e1a38001000602f41a483d907ea0e94602820d0a2200e4aa087bf23be4b1c08983b526a20d54762804906be106c98782d680ab000c000803900aa0aec15e805f04aa02f41499131085e0ce49d891c105821ebc2f18309267a040c2b4833480bf073c02a82bb00020af402f8293084e087c50291310ece094c19c8335038e07fc0e5405f81ba00e40e78101057e1d9c289833502220d5443140558002015412a80bd05260af41ec8039183e0ce41f983a52fa255043df91df0226539433582bf180a0b0202ac00100be0cd408b92fb052601546b7825280bf000402f82932a3221043e195430579017e0e7819100be51b4129405f8002015601c82bd01ba550460f87bd019e1ec4bca806d038e087a024c3d90756257201dc41b0cd500de0898782805f192401740318a2600be35e861e800300bc1bd800100620a0428482f08003017c01b825100fe0f6400083790c860154187803b0afa05e428d8c752baa47cc2bc8c73176e0f3c2d38049168e068c63b405580020de403f803704a2000c018834b16fe0bca01dc031050211bc01b825100020de432183ed00fe000c0fe830f00760da42be80cb079e0124103953117e5000603f800303fa176c02f803105020bfc0c4861d05e2018c28d81790226025418780550002060204ac0e12225018e17883f707b20a040018409074a0c3c1f3843b012a52d40bc800f0655017e001805f040200c4140806302f21bcc01b82510c92000c055886f056e106c88985db2462061c18740ab8402018c0bc86f3006e0944324972d0005018e018806300fe0cac140800305e2274cb459131061d018e03183210519018e001802f017900de031803702f2281402f800280c716541d583c8806f00dc146800305e2044c01880fb050100de00182f1022600c414083d90aca0bcc101803f00f21efc8ef898727d100c6018837900060bc40fe8063040200dcba68178806f018c03f8031252e0e9401b406380fe0f6400181fd00620de40f382fd07ea00bc28c8c050eb20e94128830f0c8615f45bf82f300c605e423d80ab0b322aaa055c04907b20fd412d815d02aa17bc5e493930a5a14c40d18bf30462127a050ca8518ea096c296858a80c700c41bc800305e201fc3ac825116fe0bcc321851903fa175428792a300c62faa03fc003005e02aa031c207060500de17882010a260c3c1bc83f5005e0eac12886bd006e05e428a80991516018a01bc2510a26000c017811301e20bcc32183d903fa1d4c37980af0d7a0ae401b80010a6a18da018c00300fe000c06a875305e202842898107065603b414681fd01fa0eac12886490d7a0454379803124e503f600182f1301a05e4afe91e124e503b60928002814317b42f583d5000603543a9802f01da02ac0bc86f303ce0bf43a983f5005e069c0239483272e09441c686490d7a028404440ed800600bcbc780aa81ab0fd40178003040207f40768c05017a0a343ac83a501aa011c06140d5805e000c1fa8c05017a0a343ac83a50432146439f81e705fa089c11687990f2e1a54367827101fa0f541e884f912d603fc06a817881ff0bc428c8003005e123c089850f070a04645a540fd87ea041cbc881430cee4c82076c003024a) (ReplayFast.packedGroup 6 0x94c0683a9024a51141304025824a07ba00cc013003207bc00ec0570005006628a800300da00e41ed83f508120ea402b834904c24704130851500061ebc3d6933d1086589421b887d05421c948d381510bd22032009c3c50005003602a80030012003400e8025002624e40928018804b00040018039003a077caa087bd10b61abc3558055001204940b1833d006a0c1a00ec00d001200040018055003a004c092802503da09fc1428113007216541a5828b28024d944224025803a004c00080030012049402a86430072248c0128217037a0a7c17583f507b217142ab809d08ea499c12e83a5180a0bbc0fe80ae804b0154000801d0026000c01c95410f7e477c3de87b10226002409289230b2a17c401982f9035e0a8406f849126064c9419481bf039200944fd97cf066100ce02a8001003a004c00180392a821ee442194010f7a216c00489230b2a00cc0138437006b000428780dd2fa21192019c001007255043df91df0f7a1ec40898213060a06b415980df09224c0c99285c50652072401297cf064d004e0018013042e090c2b2806c802700040018009001a00cc01a8013049e1464092824b018e0e9460f825e8027000c004800d006600d401d8125002500ee00080030012159409282950a32031c1d48c1f04c100d60f682830aca049413f40338012000c0fe80550012191437985d500022ff4001401d80aa002400189390006002402a8b7f001203b400680090002000c01c8055006655043e088a3006a00740978539006a00cc01c95410f7e477c3de87b10226143c06f9303264a12440799121065207040e2804f08e6150201ac397032606ac3ac81ae803b0004001800d0066002402a801d092100ae14e8408803b000c2ea8203007200ccaa087c1114600ac3f8801d04ce098c0e0816906ae24040c2401d800600cc089801d0652037a015c6f90a8e181200ec0392a821efc96387bd0f621f043f88113040600740158065038a0d5c417882d0fa2143c0af80c1006a1bc42398c0e806b55043dc92410226080c01a86ad16e100d610183b308e21e740b6817b11021be4b984033850a0bbc121875905d500ae0058025038a0a240c2402585da0d5a00ec29101b2487200cc35b03aa0cf43ac81ea802707b410a8c1b0eb20be2006c0550012000c000800d01f2006423785d51206004c321801d0056175423789030c86007401c850101e60fb4012846f00721404079820307e60eac7f29113012a069c20d829f23760274335401d9836097c10180328027175423789030032004c00e802b8426080c12e88cd0836012200ec46f0072140407983ed0baa0074012c2f5042e0d7c0b08324803b175400ac2032aba1f0445186010a6a24da009c5d508de240c00983a5099200544e688e9010500563dc9543002a080c10b40158f724aca009c21304be080c29f81c7002a004cb68889a803311bc26485d50aca0d2c280890304be190c01296d10f72550c12e400d902a175400c87b90f7e27348ef800d102a11bc01c850101e60a8400e83c50c8600965438407149d0076264859500da044c06f93e92afa1faa006c5d500321ee44e6836b001a0db43df91df0f7a1ec43e088a3035e0cf42f8803905f2080c00e859500da044c06e80df27d201840328131025a108c37881c127410066aa182ea8013006401d80250416015400483ed08de132400080030072177c28080e705d6044c06f80e91b0a1faa00cc00100aa000c01d800908de006401a91d30056012e1d280ce805700ec012820b00020154001800900320f7423784c90072123c0259541022614143a487b90f7a303ca5b87b10dde00343cf86172a9a17a428e94a306c200ac48380da8097365c01a846f23a6177c1ee83ed0992123c073804b0e360d843b689070bd209740a582ea80970974175851d016500d601a919d04bd00d61e29795183607d4019c0950485009600c80090002000c01c8055004a0a94019824b06ce58ba019c003003200941528117001200ec02a800100665e5460d849921f607fc3e087bf100e4b1c8ef824315f24c049dc842300c20b4c24840338006006401282a500aa0024000803904be0da4b174025801211bc01d8003000200e402a91d3004a045cb1781f906ce003403c87bd0f6200ac06780030076002402a800100720094b178367001a045c0fc80790f7a1ec4015800308de02cc27f97d116dd00ae0008039264a0baa012c46f23a6177c1f682b3004a039c1504025891e5e541d280b3000a0bd427f81c7251e0ee429a803316dd008e0e3954926060baa00dc48f03e2082c1dc8c02803300ec6b7800100aa000c01d800907ba0fb423780390a020064a8c80e7204621042e986ef0f8638da00cc00900020154001803b233a09847ce83a90a02165423784c90072123c2a9851d00da0be43a995410226037c24887c10f7a19ac6078129100e1ec421182d303ea018a00bc05704fd002601d80170012000c000859500ae307c6b782ea802f0024001801b002e097408992fb1ade098200bc05507f2000c0008039091e0ea42a9802b0772001403987c10f7a201c3d88f5b00c6008c00b8019073e012c01a4019855a0ea47ad803d0aa6000c1fc8fe5000a0ee47ce843f004a01fc92d401787523d6c01e83f91fca3e741ee8017003202aa011c3a91eb600f41fc8fe51f3a))) (q (ReplayFast.packedGroup 6 0x83c084831280a3002c1ba804f05761754001802d04ee0784007925d01d621141b2933d01465574102820f0b8a0c4a027c00b05360fdc005802d04ee000c1ba81b703c2003c1ec97850a12037418583a5222610ac219958725ce161c09d8365009b041409481fd050d00b600583750006003c14d8001007200b41d29445061500b600180010072002c14d8015036e0784007804707b24d0c215843304d20d9408280730f7a1ec48e080c50615003e00180bd005a003c1a480030172092c00083db05d6013400b8515002a5ca482287bd2a7e0982026c2eb09925e1413083f30752024c5ea8330805f0c6c9d88326805b002c0f780ed06e9003e03f82eb00fe165400581ef06920f6c007802d0542047c1848a2708621c7436482950a2600ba016c003035e0cf4102811100020054b9c861d0f821ef440387b1009d003e001834904fe142401682a10222003c3f58001017203740f2400f8692002c0f783db0b2a01c4240800f256e023c08d8d7f29b60a4ca9c8e4101a203c417c835d05ba03340c583f30a5e58740528b3c805b09fc28480030692002c0f7811f005a0cc43f58145020a01a2016c00f121e0a4c5bf82f88017002c001402b891e003416d80a68017123c00580f900560d1c000800d0072307c1a89113018a106c1f182748057002c07c804707b2123c000800d00a200acaa18c1f0f821fc4403802d0b9a0e9488980c5100500b607c848f060a084c016968100de097a015c051001a000401c800b042e080c015804d04b900ae1fb80f906ee17341d29113048e00aa026c5db00a2085c10181bd001a000400580f907b2123cbd88285009a146404c894704860eac0d38059079a089c4d1404d809a26641214051801a0fdc0008039001603e402383d9091e15941668051048602240fe85db05de025412e97b100a60a1439f8519018608b403a87970f821ef43778084812b0fdc1bb83a5222608fc015c02b083605242ab40518002550c3de87b10f82201c60f850f00161594006861d03fa176c11e809500a2097a04ac00d000200e407c848f2226031404a823f08361a4418d400b891e02ec05e82eb06760cf40d78001001a550c60f861d0f821ef413085db100e1ec4053800b049502a6236846f08ea096c038831a810b228c3d8808481474acc0004099868e1bcc177408d87ee00aa041c003051614240998643007a0d42012c025000501fe05e800280a30c1c005404f8bb6002e0fe8039264a4c0c0058051009e0724ac281e9065a086a02dc1b303be0974175805b050901e61ed851b01521022035c09d291e0972032c10502220cca031c10506c9018600180a3057d00c600082610672000c1ed8057002a09742ca81010516037405180310c8e1004365403d9ade00940008039002a015401d803d060a0974213804880630a2c0188256807b477400c81bd084e085a01dc25f05065e141214025a2620fcc1ee801500aa009401d8595075200f47f28553002a005c02a805705f21d9c0cd82a10fb20cc201dc00100aa005401283c50076073406e8061000e099435e86470ece04cc39880c9054647c41aa8c3a807701841e2803d007501861e2803902020cfc17c81f5038e4c0c3d7933d0fda21f4a948d21054100ee06e850907e60f74018829503725e2c0cd839280631cd4323803123e22442012c28505d601b4080859505de1cd428386bd0c8e1b2c2038bd30c3d00560018015001a01540008039004a0a6c01d8019061500ee006802505360fd400a859500aa00ec1ba80bd0baa190c0bb81ef07b20e946029339059e47b4018403b801a00940db801501a607bc012800d00020054a3e820f04120a6c0f081b7008a00d408283b906ca01c40b992930282023c09f966325ee25fc4cf4035aafe51943de82410f6229c2019c039003100960198025002a0154000803b0a2a11ec1fa92af006a00e400c83508077000402a80150a2a11ec1fa92af004a00cc01a80390076109c00c80498426071c0fa93030f5e4cf43f6887d16123484159403bb01a00540198248806b0f6c1a3825d2802477442282172e1e109c1754033804a14541ed80150b2a01540008033068e60341d282eb0b1251f404c82ef042e023432386bd04121c945fa81f9053d00ce00a8025301a015400083a507b616541fa851508f64abc01c80bb007a00cc2c48719171a289c081803524321a64367836309a608dc0f8820900f20be44a287bc806b1c6401e879b04660652019c3a507b616541fa851508f64abc04c8031052a5c3c046947d0f5e1c34504821526060e6421f81bf2956127a018c6470061009601280f9002a01545bf86430baa0fd428a847b255e000401c91310066500400c884500d6085a019c25d01c64d8c1598535040a044422c4025802a01545bf83f5000200e42ca812505d60be4b9487c10f7a201c3d89303264a06fc00585f113e20a840ee81fd2cc20cc200cd40127aa470200ac01907ea003400080f9002a00cc28a847b004a4abc121800301ea00e4059842704be306c8e081f50f5e4cf443e8079054a040c07b85e280670dd46b782d4802b006400680550baa000c01982d50eb21594167820f0c8a0052019c0010a2a009494b80030486145401c83a504be47043d7933d01c623cc6da8072804b0ddc1d580c68033003402a800100260064001803900da) (q (ReplayFast.packedGroup 6 0x14007800b000601e41ee83f70bca3724366807b0cae0034a32853526320b8c308400f80260012006c00300ca352414f4005801a00140078007071e0bac0b3800d000a003c003800304fe5e14000400f801600f40014005801a001c1c7800b00060f741fb85e52b52003c44b9363085e502c2aa8019269a096c00d82f70a2a529c002817f0c1e00444d6401b87ee002c2f283dd112e4d8c2aa95a900324d3412d8029000e0e3c2fc9417085e011c03d80b50a3618846e483c3023e006c05f8a2e8037001c132839305de03bc1264019885e011c13c826b1969004600585e5000e0e3ca0b83f707ba01ec00182f7055e529c0da8197000a183c6e489bb136e25bc4ce85a90e71003e0058007071e003c27f83ad0d99003e00383f700160f7400685e500f60cc41c7800f02ce09fa007c007000610eca5a82ea801b003c0068011003e07ba008c00700060004008801904ee5e1414d4019836e002c001800100720fdc2f295a9000e0f74163829b06ca470408287af267a5ce40f88cf507bd00461fb800b0bca56a407c8019058e09ec6e4802700360c041058763002236e200dc00b04f60b1c1fb85e52b52048400d87e7070601f200dc00b0bca0fdc003838f07ba497c308808127ad006600c800b0006000401c85e507ee0f74054801d0416006c92f861108361bbc1dc84a68037002c00e820b07ee179407c80072b520e3c0019417016e0f2c00d873b00ee00a4090892d070625d200dc00b0aaa03e400d94d2803b03e41fb800b0bca56a4003838f0ec636e404094170bf2155405b94d316b6006e9cb80910135006607c800b28d6001c1fb85e52b520e3c00181f10ec636e404094170bf202dc0088b5b000900460058555272e001c0008053000600e43f38ab901ae4a2432e400d801e0044003800b07ba00340f081b7057605e48ee8977041d004600681ee801f000c16a800700be0002003c00b00060f74003800f07ee004400c819d0036092c0239131074a02ccbca911307160b5427f8c1b083602dc01f832326224784987401b8032001c009c37700250066008800b001e1794033961f00421aa2008c00b000e097c6b7801d04c1003e00585f1001e0044004830a8023003c00380030022015c0058d6f03de0cec0154011801617c400482d4801f003c012800a800f004400d800700320a4c898833880330fdc00583dd0036179403d80070b2a000c4d2801900460bac14a82a107a6144c1aa800101ba05943f1933d10f9008e005801b0006502c898825d0092000200cc3f700161794ad4851b06b21c64b898233044e1e6c31e86970a4e47bc98e951b085e060a003c00100320fdc00583dd0036179403d83770b2a000c017802304ba059c19380dd000e5e2c145402f801604040014023801626941fb83dd0bca01ec0018041004600bc032807328ca1f0429a88270d8e18441928005042a0bd437783728047002c2ca8dc9013e26941fb85e52b520f7403d80030aae0a7c177810b044a1af410b96c1109e1dbc1de8a0f1051006e0088055003600c401a801f80020cec005800307ee1794ad482eb0a1e550c3de87bf0f6220ec8ef802305f21b1c42782090dde007cb288330806b00d40188003006e0004a3e8216806f002c0018421265220f48ef8036806b00c4005800308424ca441e91df006a0bc401bc50f022600dc25481f1011500d6005800308424ca442087c307ee1794ad495431b2e1b1c42782090a6a1bbc00f8557013a24c2018c01b03de000414d8031005b06dc1fb800b0bca56a400186c7109e082429a801f00c6519200dc01900360c2c0059795041e225c1ee81b707ee1794ad4814b02e202cc1d280030602192c18983b902422bcc0ff86e08037002c00c85e507ba0fdc01a80a90006000401c95a9008e0ddc0169343011a106c27f851d003603e43b1870701b500d6000859500160f7413d94830096009e1bb808d09fe009a016c04b0015009e0058003058e0274000803907ee1794ad4804707ba0e2c9a1841b0cba1efc07c91df01b61f9c254930f0e8a22ec1c9401980aa00462ca800b0be2187400880190012187400581e1036e0c2c0a583f3004e0e943398671002a08a200cc0110c3a000c00c81e1036e05e40f7829b01ba005413b85092f160d940168031841e00be35b9548805b002c00a8003008a0824043803512160ee200cc61d0019004630e800b004a1874007c00b000600f4018400b801e000c0059131140a4a5c00080390022005402a802d009a00ec06e80190c86020c14580c92a72142495b80e5025200ba026c02d001e002c0088055002a000494b8a0522620f6412e8243050a0134321810d02c615f423682ef0996146c1ff80a0809b003c005801100aa00b42ea8015000228144819267050500b6007800b0006004402a80010072281489880f506a200641a340118006003c0058001226200441a883472f0a025c13a40118016003c1908011005a013414280010aae176c075404d801e025c005402d8006003c0058001007210bcbc291c10f5e4cf40398103020a178c18d40118006003c0058321000244c4193809704ba0a2c28480dd0099002e000800b06ea000c0fe800b005a013c028830b00060dd415d800f008e0f641d2838b0a6a0a6c2ea803904ee06dc95987c10f72228c00889b10c0a0d9416a856506be) (ReplayFast.packedGroup 3 0x1600146b78595000e000c0008009002a003400b4009800a165400380010016000c6b78009001b5e140364009800a165400380010016000c02b8d6f07ba010c17c803904fe0bac16391c106621ebc0fa810528110016002800f001a000c004829b002200b4009913b041d004e006829b000a0ddc003838f0016000c1dc810504160d94163805c8013001c0028377071e002c00185f12ae2016c03582c700110046007800d000e000c15d803302f10036002800d000e0e3c1bb83ac801b0014003838f0016000c03c800f001a0154030857d0c8e31648f9858b2baa19943648bae801b)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok43652 : (runProg 6 (evenMask 217) (s43652,get4 s43652 0) p43652).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012556.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H3_R1_H4_R1_H4_R1_H2_R1.H1 := by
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
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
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
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z324 := (m.lowC 6 0 [7, 4, 14, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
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
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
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
  have Z565 := (m.sepC 11 (by decide))
  have Z570 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z583 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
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
  have Z674 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z675 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z685 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z686 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z687 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z725 := (m.upC 14 0 [15, 12, 10] (by decide))
  have Z726 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z728 := (m.upC 14 0 [15, 12, 46] (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z731 := (m.upC 14 0 [15, 10, 46] (by decide))
  have Z733 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z734 := (m.upC 14 0 [15, 30, 46] (by decide))
  have Z737 := (m.upC 14 0 [12, 10, 46] (by decide))
  have Z738 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z740 := (m.upC 14 0 [12, 30, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z763 := (m.upC 14 1 [12, 10, 46] (by decide))
  have Z766 := (m.upC 14 1 [12, 30, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z798 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z799 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z801 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z802 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z803 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z830 := (m.sepC 16 (by decide))
  have Z833 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z842 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z859 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z878 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z887 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z911 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z913 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z918 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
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
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1003 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1009 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1033 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1046 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1051 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1053 := (m.upC 20 0 [22, 16, 28] (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1066 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1100 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1103 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1104 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1112 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1113 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1115 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1132 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1136 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1162 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1183 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1228 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1230 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1233 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1235 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1239 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1241 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1244 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1249 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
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
  have Z1318 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1331 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1352 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1360 := (m.pinC 26 0 (by decide))
  have Z1361 := (m.pinC 26 1 (by decide))
  have Z1364 := (m.upC 26 0 [27, 18] (by decide))
  have Z1368 := (m.upC 26 0 [24, 18] (by decide))
  have Z1371 := (m.upC 26 0 [30, 18] (by decide))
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
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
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
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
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
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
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
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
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
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1622 := (m.upC 31 0 [29, 15, 63] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
  have Z1882 := (m.upC 36 0 [32, 44] (by decide))
  have Z1883 := (m.upC 36 0 [32, 52] (by decide))
  have Z1885 := (m.upC 36 0 [44, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1890 := (m.upC 36 1 [37, 32] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
  have Z1893 := (m.upC 36 1 [37, 4] (by decide))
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
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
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
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2050 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2118 := (m.upC 41 0 [40, 43, 45] (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2129 := (m.upC 41 0 [43, 45, 57] (by decide))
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
  have Z2172 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2175 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2209 := (m.upC 42 1 [40, 46, 10] (by decide))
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
  have Z2244 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2245 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2247 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2248 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2249 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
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
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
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
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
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
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2403 := (m.lowC 46 0 [47, 44, 42, 38, 62] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2407 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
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
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2503 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2555 := (m.upC 49 0 [51, 57, 33] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2558 := (m.upC 49 0 [53, 57, 33] (by decide))
  have Z2559 := (m.upC 49 0 [53, 57, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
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
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2648 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2708 := (m.upC 52 0 [53, 60, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2714 := (m.upC 52 0 [54, 60, 36] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2720 := (m.upC 52 0 [60, 36, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2734 := (m.upC 52 1 [53, 60, 36] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2740 := (m.upC 52 1 [54, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2827 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2854 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2861 := (m.upC 55 0 [54, 53, 63] (by decide))
  have Z2864 := (m.upC 55 0 [54, 51, 63] (by decide))
  have Z2870 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58] (by decide))
  have Z2915 := (m.upC 56 0 [57, 60] (by decide))
  have Z2916 := (m.upC 56 0 [57, 48] (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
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
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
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
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3187 := (m.upC 61 1 [60, 63, 45] (by decide))
  have Z3188 := (m.upC 61 1 [60, 63, 29] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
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
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3275 := (m.upC 63 0 [61, 59, 55] (by decide))
  have Z3276 := (m.upC 63 0 [61, 59, 47] (by decide))
  have Z3277 := (m.upC 63 0 [61, 59, 31] (by decide))
  have Z3278 := (m.upC 63 0 [61, 55, 47] (by decide))
  have Z3279 := (m.upC 63 0 [61, 55, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3281 := (m.upC 63 0 [59, 55, 47] (by decide))
  have Z3282 := (m.upC 63 0 [59, 55, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
  have Z3284 := (m.upC 63 0 [55, 47, 31] (by decide))
  have Z3290 := (m.lowC 63 0 [61, 59, 55, 47, 31] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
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
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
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
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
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
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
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
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3891 := (m.bitC 63 4 (by decide))
  have Z3935 := (m.poolC true [35] [4, 32] 1 0 (by decide))
  have Z3951 := (m.poolC true [49] [4, 32] 1 0 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4054 := (m.poolC true [11, 14] [4] 1 0 (by decide))
  have Z4064 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4066 := (m.poolC true [11, 22] [4] 1 0 (by decide))
  have Z4074 := (m.poolC true [11, 28] [4] 1 0 (by decide))
  have Z4078 := (m.poolC true [11, 31] [4] 1 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4082 := (m.poolC true [11, 35] [4] 1 0 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4088 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4090 := (m.poolC true [11, 42] [4] 1 0 (by decide))
  have Z4092 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4094 := (m.poolC true [11, 47] [4] 1 0 (by decide))
  have Z4096 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 49] [4] 1 0 (by decide))
  have Z4100 := (m.poolC true [11, 49] [32] 0 1 (by decide))
  have Z4102 := (m.poolC true [11, 50] [4] 1 0 (by decide))
  have Z4104 := (m.poolC true [11, 50] [32] 0 1 (by decide))
  have Z4106 := (m.poolC true [11, 55] [4] 1 0 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4110 := (m.poolC true [11, 59] [4] 1 0 (by decide))
  have Z4112 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4122 := (m.poolC true [13, 14] [4] 1 0 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4128 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 21] [4] 1 0 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4140 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 28] [4] 1 0 (by decide))
  have Z4144 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4150 := (m.poolC true [13, 35] [4] 1 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4156 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4160 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4164 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4166 := (m.poolC true [13, 49] [4] 1 0 (by decide))
  have Z4168 := (m.poolC true [13, 49] [32] 0 1 (by decide))
  have Z4172 := (m.poolC true [13, 50] [32] 0 1 (by decide))
  have Z4174 := (m.poolC true [13, 55] [4] 1 0 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4180 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4182 := (m.poolC true [13, 61] [4] 1 0 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4192 := (m.poolC true [14, 19] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [14, 21] [4] 1 0 (by decide))
  have Z4202 := (m.poolC true [14, 25] [4] 1 0 (by decide))
  have Z4206 := (m.poolC true [14, 28] [4] 1 0 (by decide))
  have Z4210 := (m.poolC true [14, 31] [4] 1 0 (by decide))
  have Z4214 := (m.poolC true [14, 35] [4] 1 0 (by decide))
  have Z4218 := (m.poolC true [14, 41] [4] 1 0 (by decide))
  have Z4224 := (m.poolC true [14, 42] [32] 0 1 (by decide))
  have Z4226 := (m.poolC true [14, 47] [4] 1 0 (by decide))
  have Z4228 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4230 := (m.poolC true [14, 49] [4] 1 0 (by decide))
  have Z4234 := (m.poolC true [14, 50] [4] 1 0 (by decide))
  have Z4238 := (m.poolC true [14, 55] [4] 1 0 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4242 := (m.poolC true [14, 59] [4] 1 0 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4250 := (m.poolC true [14, 62] [4] 1 0 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [19, 21] [4] 1 0 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4260 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4264 := (m.poolC true [19, 25] [32] 0 1 (by decide))
  have Z4268 := (m.poolC true [19, 28] [32] 0 1 (by decide))
  have Z4272 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4278 := (m.poolC true [19, 41] [4] 1 0 (by decide))
  have Z4280 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4284 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4286 := (m.poolC true [19, 47] [4] 1 0 (by decide))
  have Z4288 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4290 := (m.poolC true [19, 49] [4] 1 0 (by decide))
  have Z4292 := (m.poolC true [19, 49] [32] 0 1 (by decide))
  have Z4296 := (m.poolC true [19, 50] [32] 0 1 (by decide))
  have Z4300 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4302 := (m.poolC true [19, 59] [4] 1 0 (by decide))
  have Z4304 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [21, 25] [4] 1 0 (by decide))
  have Z4320 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4322 := (m.poolC true [21, 28] [4] 1 0 (by decide))
  have Z4324 := (m.poolC true [21, 28] [32] 0 1 (by decide))
  have Z4328 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4330 := (m.poolC true [21, 35] [4] 1 0 (by decide))
  have Z4331 := (m.poolC true [21, 35] [32] 0 0 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4334 := (m.poolC true [21, 41] [4] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4342 := (m.poolC true [21, 47] [4] 1 0 (by decide))
  have Z4344 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4346 := (m.poolC true [21, 49] [4] 1 0 (by decide))
  have Z4348 := (m.poolC true [21, 49] [32] 0 1 (by decide))
  have Z4352 := (m.poolC true [21, 50] [32] 0 1 (by decide))
  have Z4354 := (m.poolC true [21, 55] [4] 1 0 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4358 := (m.poolC true [21, 59] [4] 1 0 (by decide))
  have Z4360 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [21, 61] [4] 1 0 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4372 := (m.poolC true [22, 25] [32] 0 1 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4390 := (m.poolC true [22, 42] [4] 1 0 (by decide))
  have Z4394 := (m.poolC true [22, 47] [4] 1 0 (by decide))
  have Z4398 := (m.poolC true [22, 49] [4] 1 0 (by decide))
  have Z4400 := (m.poolC true [22, 49] [32] 0 1 (by decide))
  have Z4404 := (m.poolC true [22, 50] [32] 0 1 (by decide))
  have Z4408 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4410 := (m.poolC true [22, 59] [4] 1 0 (by decide))
  have Z4412 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4420 := (m.poolC true [22, 62] [32] 0 1 (by decide))
  have Z4424 := (m.poolC true [25, 28] [32] 0 1 (by decide))
  have Z4428 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4430 := (m.poolC true [25, 35] [4] 1 0 (by decide))
  have Z4432 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4440 := (m.poolC true [25, 42] [32] 0 1 (by decide))
  have Z4444 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4446 := (m.poolC true [25, 49] [4] 1 0 (by decide))
  have Z4448 := (m.poolC true [25, 49] [32] 0 1 (by decide))
  have Z4452 := (m.poolC true [25, 50] [32] 0 1 (by decide))
  have Z4456 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4460 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [28, 31] [4] 1 0 (by decide))
  have Z4472 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4476 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4480 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4484 := (m.poolC true [28, 42] [32] 0 1 (by decide))
  have Z4486 := (m.poolC true [28, 47] [4] 1 0 (by decide))
  have Z4488 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4490 := (m.poolC true [28, 49] [4] 1 0 (by decide))
  have Z4492 := (m.poolC true [28, 49] [32] 0 1 (by decide))
  have Z4496 := (m.poolC true [28, 50] [32] 0 1 (by decide))
  have Z4498 := (m.poolC true [28, 55] [4] 1 0 (by decide))
  have Z4500 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4502 := (m.poolC true [28, 59] [4] 1 0 (by decide))
  have Z4504 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4506 := (m.poolC true [28, 61] [4] 1 0 (by decide))
  have Z4508 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [28, 62] [32] 0 1 (by decide))
  have Z4514 := (m.poolC true [31, 35] [4] 1 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4520 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4524 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4526 := (m.poolC true [31, 47] [4] 1 0 (by decide))
  have Z4528 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4530 := (m.poolC true [31, 49] [4] 1 0 (by decide))
  have Z4532 := (m.poolC true [31, 49] [32] 0 1 (by decide))
  have Z4536 := (m.poolC true [31, 50] [32] 0 1 (by decide))
  have Z4538 := (m.poolC true [31, 55] [4] 1 0 (by decide))
  have Z4540 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4542 := (m.poolC true [31, 59] [4] 1 0 (by decide))
  have Z4544 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4546 := (m.poolC true [31, 61] [4] 1 0 (by decide))
  have Z4548 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [31, 62] [4] 1 0 (by decide))
  have Z4552 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4554 := (m.poolC true [35, 41] [4] 1 0 (by decide))
  have Z4556 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4558 := (m.poolC true [35, 42] [4] 1 0 (by decide))
  have Z4560 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4564 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4566 := (m.poolC true [35, 49] [4] 1 0 (by decide))
  have Z4568 := (m.poolC true [35, 49] [32] 0 1 (by decide))
  have Z4570 := (m.poolC true [35, 50] [4] 1 0 (by decide))
  have Z4572 := (m.poolC true [35, 50] [32] 0 1 (by decide))
  have Z4574 := (m.poolC true [35, 55] [4] 1 0 (by decide))
  have Z4575 := (m.poolC true [35, 55] [32] 0 0 (by decide))
  have Z4576 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4578 := (m.poolC true [35, 59] [4] 1 0 (by decide))
  have Z4580 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4586 := (m.poolC true [35, 62] [4] 1 0 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4594 := (m.poolC true [41, 47] [4] 1 0 (by decide))
  have Z4596 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4598 := (m.poolC true [41, 49] [4] 1 0 (by decide))
  have Z4600 := (m.poolC true [41, 49] [32] 0 1 (by decide))
  have Z4608 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4612 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4626 := (m.poolC true [42, 49] [4] 1 0 (by decide))
  have Z4628 := (m.poolC true [42, 49] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [42, 50] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [42, 62] [32] 0 1 (by decide))
  have Z4650 := (m.poolC true [47, 49] [4] 1 0 (by decide))
  have Z4652 := (m.poolC true [47, 49] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [47, 50] [32] 0 1 (by decide))
  have Z4658 := (m.poolC true [47, 55] [4] 1 0 (by decide))
  have Z4659 := (m.poolC true [47, 55] [32] 0 0 (by decide))
  have Z4660 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4662 := (m.poolC true [47, 59] [4] 1 0 (by decide))
  have Z4664 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4666 := (m.poolC true [47, 61] [4] 1 0 (by decide))
  have Z4668 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4670 := (m.poolC true [47, 62] [4] 1 0 (by decide))
  have Z4672 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4674 := (m.poolC true [49, 50] [4] 1 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [32] 0 1 (by decide))
  have Z4678 := (m.poolC true [49, 55] [4] 1 0 (by decide))
  have Z4680 := (m.poolC true [49, 55] [32] 0 1 (by decide))
  have Z4682 := (m.poolC true [49, 59] [4] 1 0 (by decide))
  have Z4684 := (m.poolC true [49, 59] [32] 0 1 (by decide))
  have Z4686 := (m.poolC true [49, 61] [4] 1 0 (by decide))
  have Z4688 := (m.poolC true [49, 61] [32] 0 1 (by decide))
  have Z4690 := (m.poolC true [49, 62] [4] 1 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [32] 0 1 (by decide))
  have Z4694 := (m.poolC true [50, 55] [4] 1 0 (by decide))
  have Z4696 := (m.poolC true [50, 55] [32] 0 1 (by decide))
  have Z4700 := (m.poolC true [50, 59] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [50, 61] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [50, 62] [32] 0 1 (by decide))
  have Z4710 := (m.poolC true [55, 59] [4] 1 0 (by decide))
  have Z4712 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4714 := (m.poolC true [55, 61] [4] 1 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4718 := (m.poolC true [55, 62] [4] 1 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4722 := (m.poolC true [59, 61] [4] 1 0 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4726 := (m.poolC true [59, 62] [4] 1 0 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 42] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 14, 59] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 49] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 49] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 28, 35] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 47, 49] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 49, 55] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 50] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [22, 50, 59] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 50, 62] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 55, 61] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5882 := (m.poolC false [6] [24, 58] 0 1 (by decide))
  have Z5939 := (m.poolC false [51] [24, 58] 1 0 (by decide))
  have Z5953 := (m.poolC false [3, 5] [24] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [24] 1 0 (by decide))
  have Z5955 := (m.poolC false [3, 5] [58] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [58] 0 1 (by decide))
  have Z5957 := (m.poolC false [3, 6] [24] 0 0 (by decide))
  have Z5958 := (m.poolC false [3, 6] [24] 1 0 (by decide))
  have Z5959 := (m.poolC false [3, 6] [58] 0 0 (by decide))
  have Z5960 := (m.poolC false [3, 6] [58] 0 1 (by decide))
  have Z5965 := (m.poolC false [3, 12] [24] 0 0 (by decide))
  have Z5966 := (m.poolC false [3, 12] [24] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 12] [58] 0 1 (by decide))
  have Z5969 := (m.poolC false [3, 15] [24] 0 0 (by decide))
  have Z5970 := (m.poolC false [3, 15] [24] 1 0 (by decide))
  have Z5971 := (m.poolC false [3, 15] [58] 0 0 (by decide))
  have Z5972 := (m.poolC false [3, 15] [58] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [24] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [58] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 29] [58] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [24] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [58] 0 1 (by decide))
  have Z5993 := (m.poolC false [3, 34] [24] 0 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [58] 0 1 (by decide))
  have Z6005 := (m.poolC false [3, 45] [24] 0 0 (by decide))
  have Z6006 := (m.poolC false [3, 45] [24] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 45] [58] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 46] [24] 1 0 (by decide))
  have Z6014 := (m.poolC false [3, 51] [24] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 51] [58] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 53] [24] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 53] [58] 0 1 (by decide))
  have Z6021 := (m.poolC false [3, 54] [24] 0 0 (by decide))
  have Z6022 := (m.poolC false [3, 54] [24] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 54] [58] 0 1 (by decide))
  have Z6025 := (m.poolC false [3, 63] [24] 0 0 (by decide))
  have Z6026 := (m.poolC false [3, 63] [24] 1 0 (by decide))
  have Z6027 := (m.poolC false [3, 63] [58] 0 0 (by decide))
  have Z6028 := (m.poolC false [3, 63] [58] 0 1 (by decide))
  have Z6029 := (m.poolC false [5, 6] [24] 0 0 (by decide))
  have Z6030 := (m.poolC false [5, 6] [24] 1 0 (by decide))
  have Z6031 := (m.poolC false [5, 6] [58] 0 0 (by decide))
  have Z6032 := (m.poolC false [5, 6] [58] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 12] [24] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 12] [58] 0 1 (by decide))
  have Z6041 := (m.poolC false [5, 15] [24] 0 0 (by decide))
  have Z6042 := (m.poolC false [5, 15] [24] 1 0 (by decide))
  have Z6043 := (m.poolC false [5, 15] [58] 0 0 (by decide))
  have Z6044 := (m.poolC false [5, 15] [58] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [24] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [58] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 29] [24] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [24] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [58] 0 1 (by decide))
  have Z6065 := (m.poolC false [5, 34] [24] 0 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [24] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [58] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 45] [24] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 45] [58] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 46] [24] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 46] [58] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 51] [24] 1 0 (by decide))
  have Z6088 := (m.poolC false [5, 51] [58] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 53] [24] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 53] [58] 0 1 (by decide))
  have Z6093 := (m.poolC false [5, 54] [24] 0 0 (by decide))
  have Z6094 := (m.poolC false [5, 54] [24] 1 0 (by decide))
  have Z6096 := (m.poolC false [5, 54] [58] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 63] [24] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 63] [58] 0 1 (by decide))
  have Z6105 := (m.poolC false [6, 12] [24] 0 0 (by decide))
  have Z6106 := (m.poolC false [6, 12] [24] 1 0 (by decide))
  have Z6109 := (m.poolC false [6, 15] [24] 0 0 (by decide))
  have Z6110 := (m.poolC false [6, 15] [24] 1 0 (by decide))
  have Z6111 := (m.poolC false [6, 15] [58] 0 0 (by decide))
  have Z6112 := (m.poolC false [6, 15] [58] 0 1 (by decide))
  have Z6113 := (m.poolC false [6, 17] [24] 0 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [24] 1 0 (by decide))
  have Z6116 := (m.poolC false [6, 17] [58] 0 1 (by decide))
  have Z6125 := (m.poolC false [6, 29] [24] 0 0 (by decide))
  have Z6126 := (m.poolC false [6, 29] [24] 1 0 (by decide))
  have Z6128 := (m.poolC false [6, 29] [58] 0 1 (by decide))
  have Z6129 := (m.poolC false [6, 33] [24] 0 0 (by decide))
  have Z6130 := (m.poolC false [6, 33] [24] 1 0 (by decide))
  have Z6131 := (m.poolC false [6, 33] [58] 0 0 (by decide))
  have Z6132 := (m.poolC false [6, 33] [58] 0 1 (by decide))
  have Z6133 := (m.poolC false [6, 34] [24] 0 0 (by decide))
  have Z6135 := (m.poolC false [6, 34] [58] 0 0 (by decide))
  have Z6136 := (m.poolC false [6, 34] [58] 0 1 (by decide))
  have Z6145 := (m.poolC false [6, 45] [24] 0 0 (by decide))
  have Z6146 := (m.poolC false [6, 45] [24] 1 0 (by decide))
  have Z6147 := (m.poolC false [6, 45] [58] 0 0 (by decide))
  have Z6148 := (m.poolC false [6, 45] [58] 0 1 (by decide))
  have Z6149 := (m.poolC false [6, 46] [24] 0 0 (by decide))
  have Z6151 := (m.poolC false [6, 46] [58] 0 0 (by decide))
  have Z6152 := (m.poolC false [6, 46] [58] 0 1 (by decide))
  have Z6153 := (m.poolC false [6, 51] [24] 0 0 (by decide))
  have Z6154 := (m.poolC false [6, 51] [24] 1 0 (by decide))
  have Z6155 := (m.poolC false [6, 51] [58] 0 0 (by decide))
  have Z6157 := (m.poolC false [6, 53] [24] 0 0 (by decide))
  have Z6158 := (m.poolC false [6, 53] [24] 1 0 (by decide))
  have Z6159 := (m.poolC false [6, 53] [58] 0 0 (by decide))
  have Z6160 := (m.poolC false [6, 53] [58] 0 1 (by decide))
  have Z6161 := (m.poolC false [6, 54] [24] 0 0 (by decide))
  have Z6162 := (m.poolC false [6, 54] [24] 1 0 (by decide))
  have Z6164 := (m.poolC false [6, 54] [58] 0 1 (by decide))
  have Z6165 := (m.poolC false [6, 63] [24] 0 0 (by decide))
  have Z6166 := (m.poolC false [6, 63] [24] 1 0 (by decide))
  have Z6167 := (m.poolC false [6, 63] [58] 0 0 (by decide))
  have Z6168 := (m.poolC false [6, 63] [58] 0 1 (by decide))
  have Z6233 := (m.poolC false [12, 15] [24] 0 0 (by decide))
  have Z6234 := (m.poolC false [12, 15] [24] 1 0 (by decide))
  have Z6235 := (m.poolC false [12, 15] [58] 0 0 (by decide))
  have Z6236 := (m.poolC false [12, 15] [58] 0 1 (by decide))
  have Z6249 := (m.poolC false [12, 29] [24] 0 0 (by decide))
  have Z6250 := (m.poolC false [12, 29] [24] 1 0 (by decide))
  have Z6254 := (m.poolC false [12, 33] [24] 1 0 (by decide))
  have Z6270 := (m.poolC false [12, 45] [24] 1 0 (by decide))
  have Z6274 := (m.poolC false [12, 46] [24] 1 0 (by decide))
  have Z6278 := (m.poolC false [12, 51] [24] 1 0 (by decide))
  have Z6282 := (m.poolC false [12, 53] [24] 1 0 (by decide))
  have Z6285 := (m.poolC false [12, 54] [24] 0 0 (by decide))
  have Z6290 := (m.poolC false [12, 63] [24] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [24] 1 0 (by decide))
  have Z6295 := (m.poolC false [15, 17] [58] 0 0 (by decide))
  have Z6296 := (m.poolC false [15, 17] [58] 0 1 (by decide))
  have Z6305 := (m.poolC false [15, 29] [24] 0 0 (by decide))
  have Z6307 := (m.poolC false [15, 29] [58] 0 0 (by decide))
  have Z6308 := (m.poolC false [15, 29] [58] 0 1 (by decide))
  have Z6309 := (m.poolC false [15, 33] [24] 0 0 (by decide))
  have Z6310 := (m.poolC false [15, 33] [24] 1 0 (by decide))
  have Z6311 := (m.poolC false [15, 33] [58] 0 0 (by decide))
  have Z6312 := (m.poolC false [15, 33] [58] 0 1 (by decide))
  have Z6314 := (m.poolC false [15, 34] [24] 1 0 (by decide))
  have Z6316 := (m.poolC false [15, 34] [58] 0 1 (by decide))
  have Z6326 := (m.poolC false [15, 45] [24] 1 0 (by decide))
  have Z6328 := (m.poolC false [15, 45] [58] 0 1 (by decide))
  have Z6330 := (m.poolC false [15, 46] [24] 1 0 (by decide))
  have Z6332 := (m.poolC false [15, 46] [58] 0 1 (by decide))
  have Z6333 := (m.poolC false [15, 51] [24] 0 0 (by decide))
  have Z6334 := (m.poolC false [15, 51] [24] 1 0 (by decide))
  have Z6335 := (m.poolC false [15, 51] [58] 0 0 (by decide))
  have Z6336 := (m.poolC false [15, 51] [58] 0 1 (by decide))
  have Z6337 := (m.poolC false [15, 53] [24] 0 0 (by decide))
  have Z6338 := (m.poolC false [15, 53] [24] 1 0 (by decide))
  have Z6339 := (m.poolC false [15, 53] [58] 0 0 (by decide))
  have Z6340 := (m.poolC false [15, 53] [58] 0 1 (by decide))
  have Z6341 := (m.poolC false [15, 54] [24] 0 0 (by decide))
  have Z6342 := (m.poolC false [15, 54] [24] 1 0 (by decide))
  have Z6343 := (m.poolC false [15, 54] [58] 0 0 (by decide))
  have Z6344 := (m.poolC false [15, 54] [58] 0 1 (by decide))
  have Z6345 := (m.poolC false [15, 63] [24] 0 0 (by decide))
  have Z6346 := (m.poolC false [15, 63] [24] 1 0 (by decide))
  have Z6347 := (m.poolC false [15, 63] [58] 0 0 (by decide))
  have Z6348 := (m.poolC false [15, 63] [58] 0 1 (by decide))
  have Z6357 := (m.poolC false [17, 29] [24] 0 0 (by decide))
  have Z6358 := (m.poolC false [17, 29] [24] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 33] [24] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 33] [58] 0 1 (by decide))
  have Z6378 := (m.poolC false [17, 45] [24] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 45] [58] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 46] [24] 1 0 (by decide))
  have Z6385 := (m.poolC false [17, 51] [24] 0 0 (by decide))
  have Z6386 := (m.poolC false [17, 51] [24] 1 0 (by decide))
  have Z6387 := (m.poolC false [17, 51] [58] 0 0 (by decide))
  have Z6389 := (m.poolC false [17, 53] [24] 0 0 (by decide))
  have Z6390 := (m.poolC false [17, 53] [24] 1 0 (by decide))
  have Z6391 := (m.poolC false [17, 53] [58] 0 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [24] 1 0 (by decide))
  have Z6494 := (m.poolC false [29, 33] [24] 1 0 (by decide))
  have Z6496 := (m.poolC false [29, 33] [58] 0 1 (by decide))
  have Z6497 := (m.poolC false [29, 34] [24] 0 0 (by decide))
  have Z6509 := (m.poolC false [29, 45] [24] 0 0 (by decide))
  have Z6510 := (m.poolC false [29, 45] [24] 1 0 (by decide))
  have Z6519 := (m.poolC false [29, 51] [58] 0 0 (by decide))
  have Z6525 := (m.poolC false [29, 54] [24] 0 0 (by decide))
  have Z6530 := (m.poolC false [29, 63] [24] 1 0 (by decide))
  have Z6532 := (m.poolC false [29, 63] [58] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [24] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [58] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 45] [24] 1 0 (by decide))
  have Z6550 := (m.poolC false [33, 46] [24] 1 0 (by decide))
  have Z6552 := (m.poolC false [33, 46] [58] 0 1 (by decide))
  have Z6554 := (m.poolC false [33, 51] [24] 1 0 (by decide))
  have Z6556 := (m.poolC false [33, 51] [58] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 53] [24] 1 0 (by decide))
  have Z6560 := (m.poolC false [33, 53] [58] 0 1 (by decide))
  have Z6561 := (m.poolC false [33, 54] [24] 0 0 (by decide))
  have Z6562 := (m.poolC false [33, 54] [24] 1 0 (by decide))
  have Z6564 := (m.poolC false [33, 54] [58] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 63] [24] 1 0 (by decide))
  have Z6568 := (m.poolC false [33, 63] [58] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 45] [58] 0 1 (by decide))
  have Z6586 := (m.poolC false [34, 51] [24] 1 0 (by decide))
  have Z6593 := (m.poolC false [34, 54] [24] 0 0 (by decide))
  have Z6598 := (m.poolC false [34, 63] [24] 1 0 (by decide))
  have Z6600 := (m.poolC false [34, 63] [58] 0 1 (by decide))
  have Z6654 := (m.poolC false [45, 46] [24] 1 0 (by decide))
  have Z6658 := (m.poolC false [45, 51] [24] 1 0 (by decide))
  have Z6661 := (m.poolC false [45, 53] [24] 0 0 (by decide))
  have Z6662 := (m.poolC false [45, 53] [24] 1 0 (by decide))
  have Z6665 := (m.poolC false [45, 54] [24] 0 0 (by decide))
  have Z6666 := (m.poolC false [45, 54] [24] 1 0 (by decide))
  have Z6668 := (m.poolC false [45, 54] [58] 0 1 (by decide))
  have Z6670 := (m.poolC false [45, 63] [24] 1 0 (by decide))
  have Z6674 := (m.poolC false [46, 51] [24] 1 0 (by decide))
  have Z6677 := (m.poolC false [46, 53] [24] 0 0 (by decide))
  have Z6678 := (m.poolC false [46, 53] [24] 1 0 (by decide))
  have Z6681 := (m.poolC false [46, 54] [24] 0 0 (by decide))
  have Z6684 := (m.poolC false [46, 54] [58] 0 1 (by decide))
  have Z6686 := (m.poolC false [46, 63] [24] 1 0 (by decide))
  have Z6689 := (m.poolC false [51, 53] [24] 0 0 (by decide))
  have Z6690 := (m.poolC false [51, 53] [24] 1 0 (by decide))
  have Z6691 := (m.poolC false [51, 53] [58] 0 0 (by decide))
  have Z6692 := (m.poolC false [51, 53] [58] 0 1 (by decide))
  have Z6694 := (m.poolC false [51, 54] [24] 1 0 (by decide))
  have Z6696 := (m.poolC false [51, 54] [58] 0 1 (by decide))
  have Z6698 := (m.poolC false [51, 63] [24] 1 0 (by decide))
  have Z6701 := (m.poolC false [53, 54] [24] 0 0 (by decide))
  have Z6705 := (m.poolC false [53, 63] [24] 0 0 (by decide))
  have Z6707 := (m.poolC false [53, 63] [58] 0 0 (by decide))
  have Z6712 := (m.poolC false [54, 63] [58] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 46] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 29] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 45] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 46] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 12, 29] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 45] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 46] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 12, 53] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 54] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 12, 63] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 29] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 45] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 29, 46] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 54] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 29, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 45] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 45, 46] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 45, 53] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 45, 54] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 45, 63] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 46, 53] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 46, 54] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 46, 63] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 12] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 33] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 45] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 46] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 29] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 12, 53] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 63] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 46] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 29, 34] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 29, 46] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 54] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 46] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 54] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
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
  have Z7053 := (m.poolC false [6, 12, 15] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 12, 17] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 12, 29] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 12, 34] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 12, 45] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [6, 12, 46] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 12, 51] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 12, 53] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 12, 63] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 15, 34] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [6, 15, 46] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 15, 53] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 45] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 17, 46] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 29, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 29, 34] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 29, 45] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [6, 29, 46] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [6, 29, 51] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [6, 29, 53] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 29, 54] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 45] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [6, 33, 46] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 33, 53] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 45] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 34, 46] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 34, 53] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 54] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 45, 46] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 45, 51] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 45, 53] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 45, 54] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 45, 63] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [6, 46, 51] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [6, 46, 53] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 46, 54] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 46, 63] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [6, 51, 54] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [6, 53, 54] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [6, 53, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 54, 63] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 53] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 54] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [12, 15, 63] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [12, 17, 33] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 45] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [12, 17, 46] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [12, 17, 51] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [12, 17, 53] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [12, 17, 54] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [12, 17, 63] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 29, 33] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 29, 45] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [12, 29, 46] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 29, 51] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [12, 29, 53] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [12, 29, 54] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [12, 29, 63] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 33, 45] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 33, 46] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 33, 53] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 33, 54] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 33, 63] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [12, 34, 46] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 34, 53] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [12, 34, 54] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [12, 34, 63] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 45, 46] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 45, 51] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 45, 53] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [12, 45, 54] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 45, 63] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [12, 46, 53] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 46, 54] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [12, 46, 63] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 51, 53] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 51, 54] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [12, 51, 63] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [12, 53, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [12, 54, 63] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 45] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 46] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 54] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 29, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 29, 34] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 29, 46] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 29, 53] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 29, 54] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 33, 45] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 33, 54] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 34, 45] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 34, 53] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 34, 54] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 45, 51] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 45, 53] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 45, 54] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 45, 63] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 46, 53] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 46, 54] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 53, 54] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 53, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 54, 63] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 29, 34] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 29, 54] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 33, 46] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 45] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 63] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 45, 46] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 45, 54] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 46, 51] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 46, 53] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 46, 54] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 53, 54] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [29, 33, 46] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 54] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [29, 34, 46] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 53] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [29, 34, 54] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [29, 34, 63] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [29, 45, 46] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [29, 45, 53] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [29, 45, 54] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [29, 45, 63] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [29, 46, 51] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [29, 46, 53] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [29, 46, 54] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [29, 46, 63] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [29, 51, 54] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [29, 53, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [29, 54, 63] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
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
  have Z7782 := (m.poolC false [34, 45, 46] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 45, 53] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 45, 54] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 46, 53] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 53, 54] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 53, 63] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [45, 46, 53] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [45, 46, 54] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [45, 46, 63] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [45, 51, 53] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [45, 53, 54] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [46, 51, 53] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [46, 53, 54] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [46, 54, 63] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  intro h8 h21 h24 h36 h38 h44 h72 h74 h85 h88 h104 h108 h120
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u21 := posOk (f:=f) (i:=21) ((cell (p:=z) (x:=20) (s:=0) (by decide) (by decide)).mpr h21)
  have u24 := negOk (f:=f) (i:=24) (fun eq => h24 ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := negOk (f:=f) (i:=36) (fun eq => h36 ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u72 := posOk (f:=f) (i:=72) ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mpr h72)
  have u74 := posOk (f:=f) (i:=74) ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mpr h74)
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u71 := (R u104 (R u88 (R u72 Z389 72) 88) 104)
  have u70 := (R u104 (R u88 (R u72 Z395 72) 88) 104)
  have u68 := (R u104 (R u88 (R u72 Z398 72) 88) 104)
  have u80 := (R u104 (R u88 (R u72 Z399 72) 88) 104)
  have u10 := (R u74 Z459 74)
  have u27 := Z1360
  have u91 := Z1361
  have u37 := Z1871
  have u101 := Z1872
  have u40 := (R u104 Z2011 104)
  have u57 := Z2912
  have u121 := Z2913
  have u5 := (R u37 (R u21 (R u1 Z213 1) 21) 37)
  have good : Claims4 f s43652 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3519,(R Z7158 u71 71),(R u1 Z3 1)⟩,⟨Z1113,Z4486,Z1113,Z1113⟩,⟨(R u104 (R u72 Z2046 72) 104),(R Z5582 u120 120),(R u104 (R u72 Z2046 72) 104),(R u104 (R u72 Z2046 72) 104)⟩,⟨(R Z2776 u38 38),Z6554,(R Z2776 u38 38),(R Z2776 u38 38)⟩⟩,⟨⟨(R (R Z323 u5 5) u8 8),Z3765,(R Z7402 u80 80),(R (R Z323 u5 5) u8 8)⟩,⟨(R u91 Z1390 91),Z4652,(R u91 Z1390 91),(R u91 Z1390 91)⟩,⟨(R u101 Z2311 101),(R Z5853 u120 120),(R u101 Z2311 101),(R u101 Z2311 101)⟩,⟨(R u57 Z2947 57),(R (R Z6764 u68 68) u80 80),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨Z670,Z4090,Z7557,Z670⟩,⟨Z1531,(R Z5015 u36 36),Z1531,Z1531⟩,⟨(R u44 Z2436 44),(R Z6066 u70 70),(R u44 Z2436 44),(R u44 Z2436 44)⟩,⟨Z3180,(R (R Z6885 u70 70) u71 71),Z3180,Z3180⟩⟩,⟨⟨Z898,Z4284,Z7846,Z898⟩,⟨(R Z1737 u38 38),Z5184,(R Z1737 u38 38),(R Z1737 u38 38)⟩,⟨Z2621,Z6278,Z2621,Z2621⟩,⟨Z3293,(R Z7023 u70 70),Z3293,Z3293⟩⟩⟩,⟨⟨⟨(R u65 Z24 65),Z3595,(R Z7296 u80 80),(R u65 Z24 65)⟩,⟨(R (R Z1200 u71 71) u85 85),Z4526,(R (R Z1200 u71 71) u85 85),(R (R Z1200 u71 71) u85 85)⟩,⟨(R u44 Z2128 44),(R Z5659 u120 120),(R u44 Z2128 44),(R u44 Z2128 44)⟩,⟨Z2813,Z6661,Z2813,Z2813⟩⟩,⟨⟨(R u74 Z497 74),Z3814,(R Z7447 u80 80),(R u74 Z497 74)⟩,⟨(R u91 Z1424 91),Z4684,(R u91 Z1424 91),(R u91 Z1424 91)⟩,⟨(R Z2350 u38 38),(R (R Z5958 u68 68) u71 71),(R Z2350 u38 38),(R Z2350 u38 38)⟩,⟨(R u121 Z2979 121),(R (R Z6788 u68 68) u80 80),(R u121 Z2979 121),(R u121 Z2979 121)⟩⟩,⟨⟨(R (R Z721 u70 70) u80 80),Z4130,Z7703,(R (R Z721 u70 70) u80 80)⟩,⟨Z1551,Z5044,Z1551,Z1551⟩,⟨(R u57 Z2499 57),(R Z6106 u71 71),(R u57 Z2499 57),(R u57 Z2499 57)⟩,⟨Z3202,(R Z6923 u70 70),Z3202,Z3202⟩⟩,⟨⟨Z932,Z4328,Z932,Z932⟩,⟨Z1814,Z5295,Z1814,Z1814⟩,⟨Z2656,(R Z6326 u80 80),Z2656,Z2656⟩,⟨Z3322,(R Z7057 u71 71),Z3322,Z3322⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3641,Z7343,(R u1 Z42 1)⟩,⟨(R u57 (R u27 Z1270 27) 57),(R Z4560 u36 36),(R u57 (R u27 Z1270 27) 57),(R u57 (R u27 Z1270 27) 57)⟩,⟨Z2209,Z5750,Z2209,Z2209⟩,⟨(R Z2857 u120 120),Z6694,(R Z2857 u120 120),(R Z2857 u120 120)⟩⟩,⟨⟨(R u27 Z524 27),Z3854,(R Z7478 u80 80),(R u27 Z524 27)⟩,⟨(R Z1494 u85 85),Z4722,(R Z1494 u85 85),(R Z1494 u85 85)⟩,⟨Z2378,(R Z5996 u68 68),Z2378,Z2378⟩,⟨Z3074,(R Z6834 u68 68),Z3074,Z3074⟩⟩,⟨⟨Z766,Z4180,Z7735,Z766⟩,⟨(R u91 Z1590 91),Z5085,(R u91 Z1590 91),(R u91 Z1590 91)⟩,⟨Z2555,(R Z6135 u71 71),Z2555,Z2555⟩,⟨Z3246,(R (R Z6945 u70 70) u80 80),Z3246,Z3246⟩⟩,⟨⟨Z992,Z4364,Z992,Z992⟩,⟨(R u101 Z1892 101),(R Z5408 u120 120),(R u101 Z1892 101),(R u101 Z1892 101)⟩,⟨Z2687,(R Z6345 u80 80),Z2687,Z2687⟩,⟨Z3378,(R (R Z7080 u71 71) u80 80),Z3378,Z3378⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3727,Z7369,(R u65 Z130 65)⟩,⟨Z1355,Z4596,Z1355,Z1355⟩,⟨(R u44 Z2242 44),(R (R Z5785 u36 36) u120 120),(R u44 Z2242 44),(R u44 Z2242 44)⟩,⟨(R u121 Z2930 121),(R (R Z6727 u68 68) u70 70),(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨(R (R (R Z616 u68 68) u80 80) u108 108),Z3883,Z7521,(R (R (R Z616 u68 68) u80 80) u108 108)⟩,⟨Z1511,Z4951,Z1511,Z1511⟩,⟨Z2411,(R (R Z6029 u70 70) u71 71),Z2411,Z2411⟩,⟨(R u121 Z3138 121),(R Z6854 u68 68),(R u121 Z3138 121),(R u121 Z3138 121)⟩⟩,⟨⟨(R Z801 u8 8),(R Z4238 u120 120),Z7766,(R Z801 u8 8)⟩,⟨(R u88 Z1647 88),(R Z5138 u36 36),(R u88 Z1647 88),(R u88 Z1647 88)⟩,⟨Z2581,(R Z6161 u71 71),Z2581,Z2581⟩,⟨Z3271,(R Z6990 u70 70),Z3271,Z3271⟩⟩,⟨⟨(R u21 Z1046 21),(R Z4430 u36 36),(R u21 Z1046 21),(R u21 Z1046 21)⟩,⟨(R u101 Z1937 101),(R Z5471 u36 36),(R u101 Z1937 101),(R u101 Z1937 101)⟩,⟨(R u37 (R u21 Z2719 21) 37),Z6391,(R u37 (R u21 Z2719 21) 37),(R u37 (R u21 Z2719 21) 37)⟩,⟨Z3469,(R Z7125 u71 71),Z3469,Z3469⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3525,(R Z7162 u71 71),(R u1 Z9 1)⟩,⟨(R u88 Z1134 88),Z4496,(R u88 Z1134 88),(R u88 Z1134 88)⟩,⟨(R (R u104 Z2058 104) u120 120),(R Z5598 u36 36),(R (R u104 Z2058 104) u120 120),(R (R u104 Z2058 104) u120 120)⟩,⟨Z2786,Z6561,Z2786,Z2786⟩⟩,⟨⟨(R u1 Z417 1),Z3778,(R Z7408 u80 80),(R u1 Z417 1)⟩,⟨(R u27 Z1395 27),(R Z4660 u120 120),(R u27 Z1395 27),(R u27 Z1395 27)⟩,⟨(R u101 Z2320 101),(R Z5863 u120 120),(R u101 Z2320 101),(R u101 Z2320 101)⟩,⟨(R u57 Z2951 57),(R Z6770 u68 68),(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨Z675,Z4098,Z7562,Z675⟩,⟨Z1538,(R Z5020 u36 36),Z1538,Z1538⟩,⟨(R u44 Z2442 44),(R Z6082 u70 70),(R u44 Z2442 44),(R u44 Z2442 44)⟩,⟨Z3187,(R (R Z6891 u70 70) u71 71),Z3187,Z3187⟩⟩,⟨⟨Z908,Z4292,Z908,Z908⟩,⟨Z1760,Z5215,Z1760,Z1760⟩,⟨Z2639,(R Z6294 u80 80),Z2639,Z2639⟩,⟨Z3300,(R Z7027 u70 70),Z3300,Z3300⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3613,(R Z7302 u80 80),(R u65 Z28 65)⟩,⟨(R u88 Z1232 88),Z4536,(R u88 Z1232 88),(R u88 Z1232 88)⟩,⟨(R u74 Z2150 74),(R Z5708 u36 36),(R u74 Z2150 74),(R u74 Z2150 74)⟩,⟨Z2824,Z6668,Z2824,Z2824⟩⟩,⟨⟨(R u74 Z503 74),Z3823,(R Z7451 u80 80),(R u74 Z503 74)⟩,⟨(R u91 Z1429 91),Z4692,(R u91 Z1429 91),(R u91 Z1429 91)⟩,⟨(R Z2355 u38 38),(R Z5966 u68 68),(R Z2355 u38 38),(R Z2355 u38 38)⟩,⟨(R u57 (R u27 Z3003 27) 57),(R (R Z6792 u68 68) u80 80),(R u57 (R u27 Z3003 27) 57),(R u57 (R u27 Z3003 27) 57)⟩⟩,⟨⟨Z728,Z4144,Z7720,Z728⟩,⟨(R u27 Z1559 27),Z5058,(R u27 Z1559 27),(R u27 Z1559 27)⟩,⟨(R u121 Z2519 121),(R (R Z6112 u71 71) u80 80),(R u121 Z2519 121),(R u121 Z2519 121)⟩,⟨Z3206,(R Z6929 u70 70),Z3206,Z3206⟩⟩,⟨⟨(R u27 Z941 27),Z4334,(R u27 Z941 27),(R u27 Z941 27)⟩,⟨(R u104 Z1850 104),Z5356,(R u104 Z1850 104),(R u104 Z1850 104)⟩,⟨Z2665,(R Z6333 u80 80),Z2665,Z2665⟩,⟨Z3339,(R Z7063 u71 71),Z3339,Z3339⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3647,Z7350,(R u65 Z71 65)⟩,⟨(R u121 (R u91 Z1296 91) 121),(R Z4570 u36 36),(R u121 (R u91 Z1296 91) 121),(R u121 (R u91 Z1296 91) 121)⟩,⟨(R Z2220 u108 108),(R Z5759 u36 36),(R Z2220 u108 108),(R Z2220 u108 108)⟩,⟨Z2870,Z6705,Z2870,Z2870⟩⟩,⟨⟨(R u91 Z546 91),Z3861,(R Z7483 u80 80),(R u91 Z546 91)⟩,⟨(R Z1499 u85 85),Z4732,(R Z1499 u85 85),(R Z1499 u85 85)⟩,⟨Z2382,(R Z6010 u68 68),Z2382,Z2382⟩,⟨(R Z3099 u108 108),(R Z6838 u68 68),(R Z3099 u108 108),(R Z3099 u108 108)⟩⟩,⟨⟨(R (R Z774 u71 71) u80 80),Z4192,Z7740,(R (R Z774 u71 71) u80 80)⟩,⟨(R u91 Z1597 91),(R Z5092 u36 36),(R u91 Z1597 91),(R u91 Z1597 91)⟩,⟨Z2560,(R Z6147 u71 71),Z2560,Z2560⟩,⟨Z3258,(R Z6953 u70 70),Z3258,Z3258⟩⟩,⟨⟨Z1009,Z4390,Z1009,Z1009⟩,⟨(R u101 Z1896 101),Z5431,(R u101 Z1896 101),(R u101 Z1896 101)⟩,⟨(R Z2694 u120 120),Z6357,(R Z2694 u120 120),(R Z2694 u120 120)⟩,⟨Z3385,(R Z7086 u71 71),Z3385,Z3385⟩⟩⟩,⟨⟨⟨(R (R Z164 u8 8) u36 36),Z3743,Z7386,(R (R Z164 u8 8) u36 36)⟩,⟨(R u27 Z1377 27),Z4612,(R u27 Z1377 27),(R u27 Z1377 27)⟩,⟨(R u44 (R Z2248 u36 36) 44),Z5793,(R u44 (R Z2248 u36 36) 44),(R u44 (R Z2248 u36 36) 44)⟩,⟨(R u121 Z2934 121),(R (R Z6732 u68 68) u71 71),(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨Z630,(R Z3935 u36 36),Z7527,Z630⟩,⟨Z1515,Z4964,Z1515,Z1515⟩,⟨Z2416,(R Z6038 u70 70),Z2416,Z2416⟩,⟨(R u121 Z3149 121),(R Z6872 u68 68),(R u121 Z3149 121),(R u121 Z3149 121)⟩⟩,⟨⟨(R u1 Z833 1),Z4248,Z7784,(R u1 Z833 1)⟩,⟨(R u37 (R u1 Z1672 1) 37),Z5146,(R u37 (R u1 Z1672 1) 37),(R u37 (R u1 Z1672 1) 37)⟩,⟨Z2585,(R Z6166 u71 71),Z2585,Z2585⟩,⟨Z3275,(R Z6996 u70 70),Z3275,Z3275⟩⟩,⟨⟨(R u21 (R Z1065 u5 5) 21),Z4446,(R u21 (R Z1065 u5 5) 21),(R u21 (R Z1065 u5 5) 21)⟩,⟨(R u37 Z1970 37),Z5487,(R u37 Z1970 37),(R u37 Z1970 37)⟩,⟨(R u101 Z2734 101),Z6497,(R u101 Z2734 101),(R u101 Z2734 101)⟩,⟨Z3475,(R Z7131 u71 71),Z3475,Z3475⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3566,(R Z7166 u71 71),(R u1 Z16 1)⟩,⟨Z1148,Z4504,Z1148,Z1148⟩,⟨(R u121 Z2093 121),(R (R Z5613 u36 36) u120 120),(R u121 Z2093 121),(R u121 Z2093 121)⟩,⟨(R Z2800 u120 120),Z6568,(R Z2800 u120 120),(R Z2800 u120 120)⟩⟩,⟨⟨(R u74 (R u65 Z441 65) 74),Z3787,(R Z7435 u80 80),(R u74 (R u65 Z441 65) 74)⟩,⟨(R u27 Z1400 27),Z4668,(R u27 Z1400 27),(R u27 Z1400 27)⟩,⟨Z2332,Z5872,Z2332,Z2332⟩,⟨(R u57 Z2955 57),(R Z6776 u68 68),(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩,⟨⟨Z685,(R Z4106 u120 120),Z7691,Z685⟩,⟨Z1542,Z5026,Z1542,Z1542⟩,⟨Z2451,(R Z6090 u70 70),Z2451,Z2451⟩,⟨Z3194,(R (R Z6897 u70 70) u71 71),Z3194,Z3194⟩⟩,⟨⟨Z920,Z4304,Z920,Z920⟩,⟨(R Z1786 u36 36),Z5251,(R Z1786 u36 36),(R Z1786 u36 36)⟩,⟨Z2645,(R Z6307 u80 80),Z2645,Z2645⟩,⟨Z3309,(R Z7031 u70 70),Z3309,Z3309⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3617,(R Z7306 u80 80),(R u65 Z32 65)⟩,⟨(R u88 (R u72 Z1239 72) 88),Z4544,(R u88 (R u72 Z1239 72) 88),(R u88 (R u72 Z1239 72) 88)⟩,⟨(R u74 Z2162 74),Z5718,(R u74 Z2162 74),(R u74 Z2162 74)⟩,⟨Z2843,Z6678,Z2843,Z2843⟩⟩,⟨⟨(R u74 Z508 74),Z3829,(R Z7457 u80 80),(R u74 Z508 74)⟩,⟨(R u21 Z1455 21),Z4704,(R u21 Z1455 21),(R u21 Z1455 21)⟩,⟨Z2365,(R (R Z5971 u68 68) u80 80),Z2365,Z2365⟩,⟨(R u121 (R u91 Z3029 91) 121),(R Z6800 u68 68),(R u121 (R u91 Z3029 91) 121),(R u121 (R u91 Z3029 91) 121)⟩⟩,⟨⟨Z734,Z4156,Z7724,Z734⟩,⟨(R u27 Z1566 27),Z5065,(R u27 Z1566 27),(R u27 Z1566 27)⟩,⟨(R u121 Z2532 121),(R Z6125 u71 71),(R u121 Z2532 121),(R u121 Z2532 121)⟩,⟨Z3210,(R (R Z6935 u70 70) u80 80),Z3210,Z3210⟩⟩,⟨⟨(R u91 Z971 91),Z4346,(R u91 Z971 91),(R u91 Z971 91)⟩,⟨(R u37 Z1880 37),(R Z5377 u36 36),(R u37 Z1880 37),(R u37 Z1880 37)⟩,⟨(R Z2672 u36 36),(R Z6337 u80 80),(R Z2672 u36 36),(R Z2672 u36 36)⟩,⟨Z3353,(R (R Z7068 u71 71) u80 80),Z3353,Z3353⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3663,Z7357,(R u1 Z91 1)⟩,⟨(R Z1330 u10 10),(R (R Z4576 u36 36) u120 120),(R Z1330 u10 10),(R Z1330 u10 10)⟩,⟨(R u44 Z2226 44),(R Z5771 u36 36),(R u44 Z2226 44),(R u44 Z2226 44)⟩,⟨(R (R Z2884 u24 24) u40 40),(R (R Z6715 u68 68) u70 70),(R (R Z2884 u24 24) u40 40),(R (R Z2884 u24 24) u40 40)⟩⟩,⟨⟨(R u91 Z555 91),Z3868,(R Z7487 u80 80),(R u91 Z555 91)⟩,⟨Z1503,Z4928,Z1503,Z1503⟩,⟨Z2392,(R Z6020 u68 68),Z2392,Z2392⟩,⟨(R Z3103 u108 108),(R Z6844 u68 68),(R Z3103 u108 108),(R Z3103 u108 108)⟩⟩,⟨⟨Z781,Z4210,Z7757,Z781⟩,⟨Z1609,(R Z5105 u36 36),Z1609,Z1609⟩,⟨Z2570,(R Z6152 u71 71),Z2570,Z2570⟩,⟨Z3263,(R Z6957 u70 70),Z3263,Z3263⟩⟩,⟨⟨(R u88 Z1016 88),Z4404,(R u88 Z1016 88),(R u88 Z1016 88)⟩,⟨(R u101 Z1901 101),Z5443,(R u101 Z1901 101),(R u101 Z1901 101)⟩,⟨(R Z2699 u120 120),Z6378,(R Z2699 u120 120),(R Z2699 u120 120)⟩,⟨Z3403,(R Z7092 u71 71),Z3403,Z3403⟩⟩⟩,⟨⟨⟨(R u101 (R u65 Z238 65) 101),Z3749,Z7391,(R u101 (R u65 Z238 65) 101)⟩,⟨(R u91 Z1381 91),Z4626,(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨(R u37 Z2281 37),Z5820,(R u37 Z2281 37),(R u37 Z2281 37)⟩,⟨(R u121 Z2939 121),(R (R Z6738 u68 68) u71 71),(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨(R Z642 u5 5),Z4064,Z7533,(R Z642 u5 5)⟩,⟨Z1520,Z4984,Z1520,Z1520⟩,⟨Z2427,(R (R Z6043 u70 70) u80 80),Z2427,Z2427⟩,⟨Z3166,(R Z6876 u68 68),Z3166,Z3166⟩⟩,⟨⟨(R u21 (R u1 Z849 1) 21),Z4256,Z7794,(R u21 (R u1 Z849 1) 21)⟩,⟨(R u101 (R u65 Z1698 65) 101),Z5165,(R u101 (R u65 Z1698 65) 101),(R u101 (R u65 Z1698 65) 101)⟩,⟨Z2589,(R Z6234 u80 80),Z2589,Z2589⟩,⟨Z3279,(R Z7000 u70 70),Z3279,Z3279⟩⟩,⟨⟨Z1095,Z4460,Z1095,Z1095⟩,⟨(R u37 Z1974 37),Z5493,(R u37 Z1974 37),(R u37 Z1974 37)⟩,⟨Z2753,Z6525,Z2753,Z2753⟩,⟨Z3495,(R Z7135 u71 71),Z3495,Z3495⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3575,(R Z7170 u71 71),(R u65 Z20 65)⟩,⟨Z1167,(R Z4514 u36 36),Z1167,Z1167⟩,⟨Z2112,Z5636,Z2112,Z2112⟩,⟨Z2804,Z6598,Z2804,Z2804⟩⟩,⟨⟨(R u74 Z486 74),Z3799,(R Z7441 u80 80),(R u74 Z486 74)⟩,⟨(R u27 Z1404 27),Z4676,(R u27 Z1404 27),(R u27 Z1404 27)⟩,⟨Z2341,(R (R Z5954 u68 68) u70 70),Z2341,Z2341⟩,⟨(R u121 Z2975 121),(R (R Z6782 u68 68) u80 80),(R u121 Z2975 121),(R u121 Z2975 121)⟩⟩,⟨⟨(R u74 Z703 74),Z4116,Z7695,(R u74 Z703 74)⟩,⟨Z1546,Z5036,Z1546,Z1546⟩,⟨(R u104 Z2469 104),(R Z6096 u70 70),(R u104 Z2469 104),(R u104 Z2469 104)⟩,⟨Z3198,(R (R Z6917 u70 70) u80 80),Z3198,Z3198⟩⟩,⟨⟨Z927,Z4318,Z927,Z927⟩,⟨Z1799,(R (R Z5273 u36 36) u120 120),Z1799,Z1799⟩,⟨Z2649,(R Z6311 u80 80),Z2649,Z2649⟩,⟨(R Z3315 u120 120),(R Z7035 u70 70),(R Z3315 u120 120),(R Z3315 u120 120)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3633,Z7316,(R u1 Z36 1)⟩,⟨Z1254,Z4552,Z1254,Z1254⟩,⟨(R u44 Z2172 44),Z5737,(R u44 Z2172 44),(R u44 Z2172 44)⟩,⟨(R Z2853 u120 120),Z6689,(R Z2853 u120 120),(R Z2853 u120 120)⟩⟩,⟨⟨Z512,Z3835,(R Z7474 u80 80),Z512⟩,⟨Z1470,(R Z4714 u120 120),Z1470,Z1470⟩,⟨Z2371,(R Z5988 u68 68),Z2371,Z2371⟩,⟨Z3052,(R Z6804 u68 68),Z3052,Z3052⟩⟩,⟨⟨Z740,Z4168,Z7728,Z740⟩,⟨(R u91 Z1580 91),Z5070,(R u91 Z1580 91),(R u91 Z1580 91)⟩,⟨Z2548,(R Z6130 u71 71),Z2548,Z2548⟩,⟨Z3234,(R (R Z6941 u70 70) u80 80),Z3234,Z3234⟩⟩,⟨⟨(R u91 Z980 91),(R Z4356 u120 120),(R u91 Z980 91),(R u91 Z980 91)⟩,⟨(R (R u37 (R Z1888 u5 5) 37) u38 38),Z5400,(R (R u37 (R Z1888 u5 5) 37) u38 38),(R (R u37 (R Z1888 u5 5) 37) u38 38)⟩,⟨Z2677,(R Z6341 u80 80),Z2677,Z2677⟩,⟨Z3372,(R (R Z7076 u71 71) u80 80),Z3372,Z3372⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3670,Z7361,(R u1 Z101 1)⟩,⟨(R u74 Z1350 74),(R Z4586 u36 36),(R u74 Z1350 74),(R u74 Z1350 74)⟩,⟨(R u44 Z2233 44),(R (R Z5779 u36 36) u120 120),(R u44 Z2233 44),(R u44 Z2233 44)⟩,⟨(R u57 Z2916 57),(R (R Z6721 u68 68) u70 70),(R u57 Z2916 57),(R u57 Z2916 57)⟩⟩,⟨⟨Z570,Z3876,Z7516,Z570⟩,⟨Z1507,(R Z4942 u36 36),Z1507,Z1507⟩,⟨Z2404,(R Z6025 u68 68),Z2404,Z2404⟩,⟨(R u57 Z3118 57),(R Z6850 u68 68),(R u57 Z3118 57),(R u57 Z3118 57)⟩⟩,⟨⟨Z789,Z4226,Z7762,Z789⟩,⟨(R Z1631 u24 24),Z5125,(R Z1631 u24 24),(R Z1631 u24 24)⟩,⟨Z2577,(R Z6157 u71 71),Z2577,Z2577⟩,⟨Z3267,(R Z6986 u70 70),Z3267,Z3267⟩⟩,⟨⟨Z1030,Z4416,Z1030,Z1030⟩,⟨(R u104 (R u101 Z1932 101) 104),Z5457,(R u104 (R u101 Z1932 101) 104),(R u104 (R u101 Z1932 101) 104)⟩,⟨(R u37 Z2708 37),Z6386,(R u37 Z2708 37),(R u37 Z2708 37)⟩,⟨Z3447,(R Z7119 u71 71),Z3447,Z3447⟩⟩⟩,⟨⟨⟨(R (R Z272 u5 5) u38 38),Z3754,Z7396,(R (R Z272 u5 5) u38 38)⟩,⟨(R u91 Z1385 91),Z4640,(R u91 Z1385 91),(R u91 Z1385 91)⟩,⟨(R u37 Z2296 37),(R Z5848 u120 120),(R u37 Z2296 37),(R u37 Z2296 37)⟩,⟨(R u121 Z2943 121),(R (R Z6744 u68 68) u71 71),(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨Z665,Z4080,Z7552,Z665⟩,⟨Z1526,Z5003,Z1526,Z1526⟩,⟨Z2432,(R Z6058 u70 70),Z2432,Z2432⟩,⟨Z3175,(R Z6880 u68 68),Z3175,Z3175⟩⟩,⟨⟨Z883,Z4272,Z7836,Z883⟩,⟨Z1732,Z5178,Z1732,Z1732⟩,⟨Z2593,Z6250,Z2593,Z2593⟩,⟨Z3283,(R Z7006 u70 70),Z3283,Z3283⟩⟩,⟨⟨(R u21 Z1103 21),Z4472,(R u21 Z1103 21),(R u21 Z1103 21)⟩,⟨(R u101 Z1995 101),Z5537,(R u101 Z1995 101),(R u101 Z1995 101)⟩,⟨Z2766,Z6536,Z2766,Z2766⟩,⟨Z3510,(R Z7141 u71 71),Z3510,Z3510⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3521,(R Z7159 u71 71),(R u1 Z5 1)⟩,⟨Z1114,Z4488,Z1114,Z1114⟩,⟨(R u104 (R u72 Z2050 72) 104),Z5587,(R u104 (R u72 Z2050 72) 104),(R u104 (R u72 Z2050 72) 104)⟩,⟨(R Z2777 u38 38),Z6556,(R Z2777 u38 38),(R Z2777 u38 38)⟩⟩,⟨⟨(R (R Z324 u5 5) u8 8),Z3773,(R Z7405 u80 80),(R (R Z324 u5 5) u8 8)⟩,⟨(R u91 Z1391 91),Z4656,(R u91 Z1391 91),(R u91 Z1391 91)⟩,⟨(R u101 Z2313 101),Z5854,(R u101 Z2313 101),(R u101 Z2313 101)⟩,⟨(R u57 Z2948 57),(R Z6765 u68 68),(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨Z671,Z4092,Z7558,Z671⟩,⟨Z1533,(R (R Z5017 u36 36) u120 120),Z1533,Z1533⟩,⟨Z2438,(R Z6068 u70 70),Z2438,Z2438⟩,⟨Z3181,(R (R (R Z6886 u70 70) u71 71) u80 80),Z3181,Z3181⟩⟩,⟨⟨Z901,Z4286,Z7848,Z901⟩,⟨Z1752,(R Z5187 u120 120),Z1752,Z1752⟩,⟨Z2623,Z6282,Z2623,Z2623⟩,⟨Z3294,(R Z7024 u70 70),Z3294,Z3294⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3599,(R Z7297 u80 80),(R u65 Z25 65)⟩,⟨(R u88 Z1228 88),Z4528,(R u88 Z1228 88),(R u88 Z1228 88)⟩,⟨(R u44 Z2129 44),Z5660,(R u44 Z2129 44),(R u44 Z2129 44)⟩,⟨Z2815,Z6662,Z2815,Z2815⟩⟩,⟨⟨(R u74 Z498 74),Z3816,(R Z7448 u80 80),(R u74 Z498 74)⟩,⟨(R u91 Z1426 91),Z4686,(R u91 Z1426 91),(R u91 Z1426 91)⟩,⟨(R Z2351 u38 38),(R (R Z5959 u68 68) u71 71),(R Z2351 u38 38),(R Z2351 u38 38)⟩,⟨(R u121 Z2980 121),(R (R Z6789 u68 68) u80 80),(R u121 Z2980 121),(R u121 Z2980 121)⟩⟩,⟨⟨Z724,Z4132,Z7704,Z724⟩,⟨Z1552,(R Z5051 u120 120),Z1552,Z1552⟩,⟨(R u57 Z2503 57),(R (R Z6109 u71 71) u80 80),(R u57 Z2503 57),(R u57 Z2503 57)⟩,⟨Z3203,(R Z6926 u70 70),Z3203,Z3203⟩⟩,⟨⟨Z933,(R Z4330 u36 36),Z933,Z933⟩,⟨Z1817,(R Z5299 u120 120),Z1817,Z1817⟩,⟨Z2658,(R Z6328 u80 80),Z2658,Z2658⟩,⟨Z3325,(R Z7058 u71 71),Z3325,Z3325⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3642,Z7347,(R u1 Z45 1)⟩,⟨(R u121 (R u91 Z1284 91) 121),(R Z4564 u36 36),(R u121 (R u91 Z1284 91) 121),(R u121 (R u91 Z1284 91) 121)⟩,⟨Z2214,Z5751,Z2214,Z2214⟩,⟨Z2860,Z6696,Z2860,Z2860⟩⟩,⟨⟨(R u27 Z531 27),Z3858,(R Z7479 u80 80),(R u27 Z531 27)⟩,⟨(R Z1495 u85 85),Z4724,(R Z1495 u85 85),(R Z1495 u85 85)⟩,⟨Z2379,(R Z6005 u68 68),Z2379,Z2379⟩,⟨Z3089,(R Z6835 u68 68),Z3089,Z3089⟩⟩,⟨⟨(R (R Z771 u71 71) u80 80),Z4182,Z7737,(R (R Z771 u71 71) u80 80)⟩,⟨(R u91 Z1591 91),Z5089,(R u91 Z1591 91),(R u91 Z1591 91)⟩,⟨Z2557,(R Z6136 u71 71),Z2557,Z2557⟩,⟨Z3247,(R Z6948 u70 70),Z3247,Z3247⟩⟩,⟨⟨Z999,Z4368,Z999,Z999⟩,⟨(R u101 Z1893 101),Z5409,(R u101 Z1893 101),(R u101 Z1893 101)⟩,⟨Z2688,(R Z6346 u80 80),Z2688,Z2688⟩,⟨Z3380,(R (R Z7081 u71 71) u80 80),Z3380,Z3380⟩⟩⟩,⟨⟨⟨(R (R Z139 u68 68) u71 71),Z3729,Z7383,(R (R Z139 u68 68) u71 71)⟩,⟨(R u27 Z1364 27),Z4598,(R u27 Z1364 27),(R u27 Z1364 27)⟩,⟨(R u44 (R Z2244 u36 36) 44),(R Z5786 u36 36),(R u44 (R Z2244 u36 36) 44),(R u44 (R Z2244 u36 36) 44)⟩,⟨(R u121 Z2931 121),(R (R Z6728 u68 68) u70 70),(R u121 Z2931 121),(R u121 Z2931 121)⟩⟩,⟨⟨Z618,Z3884,Z7522,Z618⟩,⟨Z1512,Z4954,Z1512,Z1512⟩,⟨Z2412,(R (R Z6030 u70 70) u71 71),Z2412,Z2412⟩,⟨(R u121 Z3142 121),(R Z6869 u68 68),(R u121 Z3142 121),(R u121 Z3142 121)⟩⟩,⟨⟨(R Z802 u8 8),(R Z4240 u120 120),Z7767,(R Z802 u8 8)⟩,⟨(R u88 Z1650 88),Z5141,(R u88 Z1650 88),(R u88 Z1650 88)⟩,⟨Z2582,(R Z6162 u71 71),Z2582,Z2582⟩,⟨Z3272,(R Z6991 u70 70),Z3272,Z3272⟩⟩,⟨⟨(R u21 Z1051 21),(R Z4432 u36 36),(R u21 Z1051 21),(R u21 Z1051 21)⟩,⟨(R u101 Z1939 101),(R Z5472 u36 36),(R u101 Z1939 101),(R u101 Z1939 101)⟩,⟨(R u37 (R u21 Z2720 21) 37),Z6398,(R u37 (R u21 Z2720 21) 37),(R u37 (R u21 Z2720 21) 37)⟩,⟨Z3470,(R Z7126 u71 71),Z3470,Z3470⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z3539,(R Z7163 u71 71),(R u1 Z10 1)⟩,⟨(R u88 Z1136 88),(R Z4498 u120 120),(R u88 Z1136 88),(R u88 Z1136 88)⟩,⟨Z2064,Z5601,Z2064,Z2064⟩,⟨Z2788,Z6562,Z2788,Z2788⟩⟩,⟨⟨(R Z429 u10 10),Z3780,(R Z7409 u80 80),(R Z429 u10 10)⟩,⟨(R u27 Z1396 27),Z4662,(R u27 Z1396 27),(R u27 Z1396 27)⟩,⟨(R u101 Z2322 101),(R Z5869 u120 120),(R u101 Z2322 101),(R u101 Z2322 101)⟩,⟨(R u57 Z2952 57),(R Z6773 u68 68),(R u57 Z2952 57),(R u57 Z2952 57)⟩⟩,⟨⟨Z679,Z4100,Z7564,Z679⟩,⟨Z1539,Z5021,Z1539,Z1539⟩,⟨Z2445,(R Z6084 u70 70),Z2445,Z2445⟩,⟨Z3188,(R (R Z6892 u70 70) u71 71),Z3188,Z3188⟩⟩,⟨⟨Z911,Z4296,Z911,Z911⟩,⟨Z1761,Z5221,Z1761,Z1761⟩,⟨Z2641,(R Z6295 u80 80),Z2641,Z2641⟩,⟨Z3302,(R Z7028 u70 70),Z3302,Z3302⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3614,(R Z7303 u80 80),(R u65 Z29 65)⟩,⟨(R u88 (R u72 Z1233 72) 88),(R Z4538 u120 120),(R u88 (R u72 Z1233 72) 88),(R u88 (R u72 Z1233 72) 88)⟩,⟨(R u74 Z2152 74),(R Z5709 u36 36),(R u74 Z2152 74),(R u74 Z2152 74)⟩,⟨Z2827,Z6670,Z2827,Z2827⟩⟩,⟨⟨(R u74 Z504 74),Z3824,(R Z7452 u80 80),(R u74 Z504 74)⟩,⟨(R u91 Z1430 91),(R Z4694 u120 120),(R u91 Z1430 91),(R u91 Z1430 91)⟩,⟨Z2356,(R Z5968 u68 68),Z2356,Z2356⟩,⟨(R u57 (R u27 Z3012 27) 57),(R Z6795 u68 68),(R u57 (R u27 Z3012 27) 57),(R u57 (R u27 Z3012 27) 57)⟩⟩,⟨⟨Z729,Z4148,Z7721,Z729⟩,⟨(R u27 Z1560 27),Z5061,(R u27 Z1560 27),(R u27 Z1560 27)⟩,⟨(R u121 Z2523 121),(R Z6113 u71 71),(R u121 Z2523 121),(R u121 Z2523 121)⟩,⟨Z3207,(R Z6930 u70 70),Z3207,Z3207⟩⟩,⟨⟨(R u27 Z945 27),Z4336,(R u27 Z945 27),(R u27 Z945 27)⟩,⟨(R u104 Z1856 104),(R Z5363 u36 36),(R u104 Z1856 104),(R u104 Z1856 104)⟩,⟨(R Z2668 u36 36),(R Z6334 u80 80),(R Z2668 u36 36),(R Z2668 u36 36)⟩,⟨Z3341,(R Z7064 u71 71),Z3341,Z3341⟩⟩⟩,⟨⟨⟨Z88,Z3649,Z7351,Z88⟩,⟨Z1307,(R Z4572 u36 36),Z1307,Z1307⟩,⟨(R Z2221 u108 108),(R Z5768 u36 36),(R Z2221 u108 108),(R Z2221 u108 108)⟩,⟨(R Z2881 u24 24),Z6707,(R Z2881 u24 24),(R Z2881 u24 24)⟩⟩,⟨⟨(R u91 Z548 91),Z3862,(R Z7484 u80 80),(R u91 Z548 91)⟩,⟨Z1500,(R Z4911 u36 36),Z1500,Z1500⟩,⟨Z2385,(R Z6014 u68 68),Z2385,Z2385⟩,⟨Z3100,(R Z6839 u68 68),Z3100,Z3100⟩⟩,⟨⟨(R (R Z775 u71 71) u80 80),Z4194,Z7754,(R (R Z775 u71 71) u80 80)⟩,⟨(R u91 Z1598 91),Z5095,(R u91 Z1598 91),(R u91 Z1598 91)⟩,⟨Z2562,(R Z6148 u71 71),Z2562,Z2562⟩,⟨Z3259,(R Z6954 u70 70),Z3259,Z3259⟩⟩,⟨⟨(R Z1010 u24 24),Z4394,(R Z1010 u24 24),(R Z1010 u24 24)⟩,⟨(R u101 Z1897 101),Z5432,(R u101 Z1897 101),(R u101 Z1897 101)⟩,⟨(R Z2695 u120 120),Z6358,(R Z2695 u120 120),(R Z2695 u120 120)⟩,⟨Z3386,(R Z7089 u71 71),Z3386,Z3386⟩⟩⟩,⟨⟨⟨(R Z165 u36 36),Z3745,Z7387,(R Z165 u36 36)⟩,⟨(R u91 Z1378 91),Z4616,(R u91 Z1378 91),(R u91 Z1378 91)⟩,⟨(R u44 (R Z2249 u36 36) 44),(R Z5798 u120 120),(R u44 (R Z2249 u36 36) 44),(R u44 (R Z2249 u36 36) 44)⟩,⟨(R u121 Z2935 121),(R (R (R Z6733 u68 68) u71 71) u80 80),(R u121 Z2935 121),(R u121 Z2935 121)⟩⟩,⟨⟨Z631,Z3951,Z7528,Z631⟩,⟨Z1516,Z4965,Z1516,Z1516⟩,⟨Z2418,(R Z6040 u70 70),Z2418,Z2418⟩,⟨(R u121 Z3150 121),(R Z6873 u68 68),(R u121 Z3150 121),(R u121 Z3150 121)⟩⟩,⟨⟨(R u21 (R u1 Z836 1) 21),Z4250,Z7785,(R u21 (R u1 Z836 1) 21)⟩,⟨(R u37 (R u1 Z1677 1) 37),Z5147,(R u37 (R u1 Z1677 1) 37),(R u37 (R u1 Z1677 1) 37)⟩,⟨Z2586,(R Z6167 u71 71),Z2586,Z2586⟩,⟨Z3276,(R Z6997 u70 70),Z3276,Z3276⟩⟩,⟨⟨(R u21 (R Z1066 u5 5) 21),Z4448,(R u21 (R Z1066 u5 5) 21),(R u21 (R Z1066 u5 5) 21)⟩,⟨(R u37 Z1971 37),(R Z5490 u120 120),(R u37 Z1971 37),(R u37 Z1971 37)⟩,⟨(R u101 Z2738 101),Z6509,(R u101 Z2738 101),(R u101 Z2738 101)⟩,⟨Z3488,(R Z7132 u71 71),Z3488,Z3488⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3568,(R Z7167 u71 71),(R u1 Z17 1)⟩,⟨(R u21 Z1160 21),Z4506,(R u21 Z1160 21),(R u21 Z1160 21)⟩,⟨(R u121 Z2096 121),(R Z5615 u36 36),(R u121 Z2096 121),(R u121 Z2096 121)⟩,⟨(R Z2801 u120 120),Z6580,(R Z2801 u120 120),(R Z2801 u120 120)⟩⟩,⟨⟨(R u65 Z443 65),Z3789,(R Z7438 u80 80),(R u65 Z443 65)⟩,⟨(R u27 Z1401 27),Z4670,(R u27 Z1401 27),(R u27 Z1401 27)⟩,⟨Z2335,(R Z5882 u71 71),Z2335,Z2335⟩,⟨(R u57 Z2956 57),(R Z6777 u68 68),(R u57 Z2956 57),(R u57 Z2956 57)⟩⟩,⟨⟨Z686,(R Z4108 u120 120),Z7692,Z686⟩,⟨Z1543,Z5027,Z1543,Z1543⟩,⟨(R u44 Z2454 44),(R Z6092 u70 70),(R u44 Z2454 44),(R u44 Z2454 44)⟩,⟨Z3195,(R (R Z6898 u70 70) u71 71),Z3195,Z3195⟩⟩,⟨⟨Z922,Z4308,Z922,Z922⟩,⟨(R Z1787 u36 36),Z5261,(R Z1787 u36 36),(R Z1787 u36 36)⟩,⟨Z2646,(R Z6308 u80 80),Z2646,Z2646⟩,⟨(R Z3311 u120 120),(R Z7032 u70 70),(R Z3311 u120 120),(R Z3311 u120 120)⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3619,Z7310,(R u65 Z33 65)⟩,⟨(R u88 (R u72 Z1241 72) 88),Z4546,(R u88 (R u72 Z1241 72) 88),(R u88 (R u72 Z1241 72) 88)⟩,⟨(R u74 Z2163 74),(R Z5734 u120 120),(R u74 Z2163 74),(R u74 Z2163 74)⟩,⟨Z2847,Z6681,Z2847,Z2847⟩⟩,⟨⟨(R u74 Z509 74),Z3830,(R Z7458 u80 80),(R u74 Z509 74)⟩,⟨(R u21 Z1456 21),Z4708,(R u21 Z1456 21),(R u21 Z1456 21)⟩,⟨Z2367,(R (R Z5972 u68 68) u80 80),Z2367,Z2367⟩,⟨(R u121 (R u91 Z3038 91) 121),(R Z6801 u68 68),(R u121 (R u91 Z3038 91) 121),(R u121 (R u91 Z3038 91) 121)⟩⟩,⟨⟨Z737,Z4160,Z7725,Z737⟩,⟨(R u27 Z1570 27),Z5066,(R u27 Z1570 27),(R u27 Z1570 27)⟩,⟨Z2537,(R Z6126 u71 71),Z2537,Z2537⟩,⟨Z3211,(R (R Z6936 u70 70) u80 80),Z3211,Z3211⟩⟩,⟨⟨(R u91 Z973 91),Z4348,(R u91 Z973 91),(R u91 Z973 91)⟩,⟨(R u37 Z1882 37),(R (R Z5378 u36 36) u120 120),(R u37 Z1882 37),(R u37 Z1882 37)⟩,⟨(R Z2673 u36 36),(R Z6338 u80 80),(R Z2673 u36 36),(R Z2673 u36 36)⟩,⟨Z3355,(R (R Z7071 u71 71) u80 80),Z3355,Z3355⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3665,Z7358,(R u1 Z92 1)⟩,⟨(R Z1331 u10 10),(R Z4578 u36 36),(R Z1331 u10 10),(R Z1331 u10 10)⟩,⟨(R u44 Z2227 44),(R Z5774 u36 36),(R u44 Z2227 44),(R u44 Z2227 44)⟩,⟨(R (R Z2885 u24 24) u40 40),(R (R (R Z6716 u68 68) u70 70) u80 80),(R (R Z2885 u24 24) u40 40),(R (R Z2885 u24 24) u40 40)⟩⟩,⟨⟨(R u91 Z557 91),Z3873,(R Z7488 u80 80),(R u91 Z557 91)⟩,⟨Z1504,Z4929,Z1504,Z1504⟩,⟨Z2395,(R Z6021 u68 68),Z2395,Z2395⟩,⟨Z3105,(R Z6845 u68 68),Z3105,Z3105⟩⟩,⟨⟨Z783,(R Z4214 u36 36),Z7758,Z783⟩,⟨Z1618,Z5115,Z1618,Z1618⟩,⟨Z2571,(R Z6153 u71 71),Z2571,Z2571⟩,⟨Z3264,(R Z6958 u70 70),Z3264,Z3264⟩⟩,⟨⟨(R u88 Z1022 88),(R Z4408 u120 120),(R u88 Z1022 88),(R u88 Z1022 88)⟩,⟨(R u101 Z1902 101),(R Z5444 u36 36),(R u101 Z1902 101),(R u101 Z1902 101)⟩,⟨Z2700,Z6380,Z2700,Z2700⟩,⟨Z3441,(R Z7093 u71 71),Z3441,Z3441⟩⟩⟩,⟨⟨⟨(R (R (R Z269 u5 5) u8 8) u38 38),Z3750,Z7392,(R (R (R Z269 u5 5) u8 8) u38 38)⟩,⟨(R u91 Z1382 91),Z4628,(R u91 Z1382 91),(R u91 Z1382 91)⟩,⟨(R u37 Z2284 37),(R Z5839 u120 120),(R u37 Z2284 37),(R u37 Z2284 37)⟩,⟨(R u121 Z2940 121),(R (R Z6739 u68 68) u71 71),(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨(R Z643 u5 5),Z4066,Z7535,(R Z643 u5 5)⟩,⟨Z1521,Z4988,Z1521,Z1521⟩,⟨Z2429,(R (R Z6044 u70 70) u80 80),Z2429,Z2429⟩,⟨Z3172,(R Z6877 u68 68),Z3172,Z3172⟩⟩,⟨⟨(R u65 Z859 65),Z4260,Z7795,(R u65 Z859 65)⟩,⟨(R u101 (R u65 Z1703 65) 101),Z5172,(R u101 (R u65 Z1703 65) 101),(R u101 (R u65 Z1703 65) 101)⟩,⟨Z2590,(R Z6235 u80 80),Z2590,Z2590⟩,⟨Z3280,(R Z7003 u70 70),Z3280,Z3280⟩⟩,⟨⟨(R u21 Z1100 21),Z4464,(R u21 Z1100 21),(R u21 Z1100 21)⟩,⟨(R u104 (R u101 Z1985 101) 104),(R Z5499 u120 120),(R u104 (R u101 Z1985 101) 104),(R u104 (R u101 Z1985 101) 104)⟩,⟨Z2754,Z6530,Z2754,Z2754⟩,⟨Z3496,(R Z7136 u71 71),Z3496,Z3496⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3578,(R Z7171 u71 71),(R u65 Z21 65)⟩,⟨(R Z1173 u24 24),(R Z4516 u36 36),(R Z1173 u24 24),(R Z1173 u24 24)⟩,⟨Z2117,(R Z5647 u120 120),Z2117,Z2117⟩,⟨(R Z2805 u120 120),Z6600,(R Z2805 u120 120),(R Z2805 u120 120)⟩⟩,⟨⟨(R u74 Z488 74),Z3810,(R Z7442 u80 80),(R u74 Z488 74)⟩,⟨(R u91 Z1421 91),(R Z4678 u120 120),(R u91 Z1421 91),(R u91 Z1421 91)⟩,⟨Z2342,(R (R Z5955 u68 68) u70 70),Z2342,Z2342⟩,⟨(R u121 Z2976 121),(R (R Z6783 u68 68) u80 80),(R u121 Z2976 121),(R u121 Z2976 121)⟩⟩,⟨⟨(R u74 Z704 74),Z4122,Z7696,(R u74 Z704 74)⟩,⟨Z1547,(R Z5038 u120 120),Z1547,Z1547⟩,⟨(R u104 Z2475 104),(R Z6098 u70 70),(R u104 Z2475 104),(R u104 Z2475 104)⟩,⟨Z3199,(R Z6918 u70 70),Z3199,Z3199⟩⟩,⟨⟨Z929,Z4320,Z929,Z929⟩,⟨Z1801,(R Z5276 u36 36),Z1801,Z1801⟩,⟨Z2651,(R Z6312 u80 80),Z2651,Z2651⟩,⟨(R Z3316 u120 120),(R Z7036 u70 70),(R Z3316 u120 120),(R Z3316 u120 120)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3635,Z7317,(R u1 Z38 1)⟩,⟨(R u57 (R u27 Z1258 27) 57),(R Z4554 u36 36),(R u57 (R u27 Z1258 27) 57),(R u57 (R u27 Z1258 27) 57)⟩,⟨(R u44 Z2175 44),(R Z5747 u120 120),(R u44 Z2175 44),(R u44 Z2175 44)⟩,⟨(R Z2854 u120 120),Z6690,(R Z2854 u120 120),(R Z2854 u120 120)⟩⟩,⟨⟨(R u27 Z515 27),Z3837,(R Z7475 u80 80),(R u27 Z515 27)⟩,⟨Z1476,(R Z4716 u120 120),Z1476,Z1476⟩,⟨Z2374,(R Z5990 u68 68),Z2374,Z2374⟩,⟨(R u44 Z3066 44),(R Z6829 u68 68),(R u44 Z3066 44),(R u44 Z3066 44)⟩⟩,⟨⟨Z747,Z4172,Z7729,Z747⟩,⟨(R u91 Z1584 91),Z5082,(R u91 Z1584 91),(R u91 Z1584 91)⟩,⟨Z2551,(R Z6131 u71 71),Z2551,Z2551⟩,⟨Z3239,(R (R Z6942 u70 70) u80 80),Z3239,Z3239⟩⟩,⟨⟨(R u91 Z982 91),Z4358,(R u91 Z982 91),(R u91 Z982 91)⟩,⟨(R u101 Z1889 101),Z5403,(R u101 Z1889 101),(R u101 Z1889 101)⟩,⟨Z2681,(R Z6342 u80 80),Z2681,Z2681⟩,⟨Z3373,(R (R Z7077 u71 71) u80 80),Z3373,Z3373⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3697,Z7365,(R u1 Z103 1)⟩,⟨Z1351,(R Z4588 u36 36),Z1351,Z1351⟩,⟨(R u44 Z2235 44),(R Z5780 u36 36),(R u44 Z2235 44),(R u44 Z2235 44)⟩,⟨(R u57 Z2923 57),(R (R Z6722 u68 68) u70 70),(R u57 Z2923 57),(R u57 Z2923 57)⟩⟩,⟨⟨(R u44 Z574 44),Z3879,Z7518,(R u44 Z574 44)⟩,⟨Z1508,Z4945,Z1508,Z1508⟩,⟨Z2406,(R Z6026 u68 68),Z2406,Z2406⟩,⟨(R u121 Z3132 121),(R Z6851 u68 68),(R u121 Z3132 121),(R u121 Z3132 121)⟩⟩,⟨⟨Z796,Z4228,Z7763,Z796⟩,⟨(R u88 Z1634 88),Z5126,(R u88 Z1634 88),(R u88 Z1634 88)⟩,⟨Z2578,(R Z6158 u71 71),Z2578,Z2578⟩,⟨Z3268,(R Z6987 u70 70),Z3268,Z3268⟩⟩,⟨⟨(R u88 Z1033 88),Z4420,(R u88 Z1033 88),(R u88 Z1033 88)⟩,⟨(R u104 (R u101 Z1933 101) 104),(R Z5468 u36 36),(R u104 (R u101 Z1933 101) 104),(R u104 (R u101 Z1933 101) 104)⟩,⟨(R u37 (R u21 Z2710 21) 37),Z6387,(R u37 (R u21 Z2710 21) 37),(R u37 (R u21 Z2710 21) 37)⟩,⟨Z3449,(R Z7122 u71 71),Z3449,Z3449⟩⟩⟩,⟨⟨⟨Z317,Z3756,Z7397,Z317⟩,⟨(R u91 Z1387 91),Z4644,(R u91 Z1387 91),(R u91 Z1387 91)⟩,⟨(R u101 Z2304 101),(R Z5849 u120 120),(R u101 Z2304 101),(R u101 Z2304 101)⟩,⟨(R u121 Z2944 121),(R (R Z6745 u68 68) u71 71),(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨Z666,(R Z4082 u36 36),Z7553,Z666⟩,⟨Z1527,Z5005,Z1527,Z1527⟩,⟨Z2433,(R Z6062 u70 70),Z2433,Z2433⟩,⟨Z3176,(R Z6881 u68 68),Z3176,Z3176⟩⟩,⟨⟨Z887,(R Z4276 u36 36),Z7837,Z887⟩,⟨(R (R Z1733 u36 36) u38 38),(R Z5179 u120 120),(R (R Z1733 u36 36) u38 38),(R (R Z1733 u36 36) u38 38)⟩,⟨Z2594,Z6254,Z2594,Z2594⟩,⟨Z3284,(R Z7007 u70 70),Z3284,Z3284⟩⟩,⟨⟨(R u21 Z1104 21),(R Z4476 u36 36),(R u21 Z1104 21),(R u21 Z1104 21)⟩,⟨(R u101 Z1996 101),(R Z5544 u36 36),(R u101 Z1996 101),(R u101 Z1996 101)⟩,⟨Z2768,Z6546,Z2768,Z2768⟩,⟨Z3512,(R Z7142 u71 71),Z3512,Z3512⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3522,(R Z7160 u71 71),(R u1 Z6 1)⟩,⟨Z1115,Z4490,Z1115,Z1115⟩,⟨(R u104 (R u72 Z2052 72) 104),Z5591,(R u104 (R u72 Z2052 72) 104),(R u104 (R u72 Z2052 72) 104)⟩,⟨(R Z2778 u38 38),Z6558,(R Z2778 u38 38),(R Z2778 u38 38)⟩⟩,⟨⟨(R Z326 u5 5),Z3775,(R Z7406 u80 80),(R Z326 u5 5)⟩,⟨(R u91 Z1392 91),(R Z4658 u120 120),(R u91 Z1392 91),(R u91 Z1392 91)⟩,⟨(R u101 Z2316 101),(R Z5857 u120 120),(R u101 Z2316 101),(R u101 Z2316 101)⟩,⟨(R u57 Z2949 57),(R Z6768 u68 68),(R u57 Z2949 57),(R u57 Z2949 57)⟩⟩,⟨⟨Z673,Z4094,Z7559,Z673⟩,⟨Z1534,(R Z5018 u36 36),Z1534,Z1534⟩,⟨Z2439,(R Z6078 u70 70),Z2439,Z2439⟩,⟨Z3182,(R (R Z6887 u70 70) u71 71),Z3182,Z3182⟩⟩,⟨⟨Z904,Z4288,Z7849,Z904⟩,⟨Z1754,(R Z5212 u36 36),Z1754,Z1754⟩,⟨Z2626,Z6285,Z2626,Z2626⟩,⟨Z3296,(R Z7025 u70 70),Z3296,Z3296⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3602,(R Z7298 u80 80),(R u65 Z26 65)⟩,⟨(R u88 Z1229 88),Z4530,(R u88 Z1229 88),(R u88 Z1229 88)⟩,⟨(R u44 Z2131 44),Z5690,(R u44 Z2131 44),(R u44 Z2131 44)⟩,⟨Z2819,Z6665,Z2819,Z2819⟩⟩,⟨⟨(R u74 Z499 74),Z3817,(R Z7449 u80 80),(R u74 Z499 74)⟩,⟨(R u91 Z1427 91),Z4688,(R u91 Z1427 91),(R u91 Z1427 91)⟩,⟨(R Z2353 u38 38),(R (R Z5960 u68 68) u71 71),(R Z2353 u38 38),(R Z2353 u38 38)⟩,⟨(R u121 Z2981 121),(R (R Z6790 u68 68) u80 80),(R u121 Z2981 121),(R u121 Z2981 121)⟩⟩,⟨⟨Z725,Z4140,Z7718,Z725⟩,⟨(R u27 Z1554 27),(R Z5053 u120 120),(R u27 Z1554 27),(R u27 Z1554 27)⟩,⟨Z2511,(R (R Z6110 u71 71) u80 80),Z2511,Z2511⟩,⟨Z3204,(R Z6927 u70 70),Z3204,Z3204⟩⟩,⟨⟨Z934,(R Z4331 u36 36),Z934,Z934⟩,⟨(R u104 Z1845 104),(R Z5307 u120 120),(R u104 Z1845 104),(R u104 Z1845 104)⟩,⟨Z2660,(R Z6330 u80 80),Z2660,Z2660⟩,⟨Z3326,(R Z7059 u71 71),Z3326,Z3326⟩⟩⟩,⟨⟨⟨(R u74 (R u65 Z69 65) 74),Z3644,Z7348,(R u74 (R u65 Z69 65) 74)⟩,⟨(R u121 (R u91 Z1293 91) 121),(R Z4566 u36 36),(R u121 (R u91 Z1293 91) 121),(R u121 (R u91 Z1293 91) 121)⟩,⟨(R Z2217 u108 108),Z5752,(R Z2217 u108 108),(R Z2217 u108 108)⟩,⟨Z2861,Z6698,Z2861,Z2861⟩⟩,⟨⟨(R u91 Z541 91),Z3859,(R Z7480 u80 80),(R u91 Z541 91)⟩,⟨Z1496,Z4726,Z1496,Z1496⟩,⟨Z2380,(R Z6006 u68 68),Z2380,Z2380⟩,⟨Z3093,(R Z6836 u68 68),Z3093,Z3093⟩⟩,⟨⟨(R (R Z772 u71 71) u80 80),Z4184,Z7738,(R (R Z772 u71 71) u80 80)⟩,⟨(R u91 Z1592 91),Z5090,(R u91 Z1592 91),(R u91 Z1592 91)⟩,⟨Z2558,(R Z6145 u71 71),Z2558,Z2558⟩,⟨Z3251,(R Z6949 u70 70),Z3251,Z3251⟩⟩,⟨⟨Z1003,Z4372,Z1003,Z1003⟩,⟨(R u101 Z1894 101),(R Z5412 u120 120),(R u101 Z1894 101),(R u101 Z1894 101)⟩,⟨Z2689,(R Z6347 u80 80),Z2689,Z2689⟩,⟨Z3382,(R Z7084 u71 71),Z3382,Z3382⟩⟩⟩,⟨⟨⟨(R Z162 u8 8),Z3732,Z7384,(R Z162 u8 8)⟩,⟨(R u27 Z1368 27),Z4600,(R u27 Z1368 27),(R u27 Z1368 27)⟩,⟨(R u44 (R Z2245 u36 36) 44),(R Z5788 u36 36),(R u44 (R Z2245 u36 36) 44),(R u44 (R Z2245 u36 36) 44)⟩,⟨(R u121 Z2932 121),(R (R Z6729 u68 68) u70 70),(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨Z621,Z3886,Z7525,Z621⟩,⟨Z1513,(R Z4956 u36 36),Z1513,Z1513⟩,⟨Z2414,(R (R Z6031 u70 70) u71 71),Z2414,Z2414⟩,⟨(R u121 Z3143 121),(R Z6870 u68 68),(R u121 Z3143 121),(R u121 Z3143 121)⟩⟩,⟨⟨(R Z803 u8 8),Z4242,Z7768,(R Z803 u8 8)⟩,⟨(R Z1655 u80 80),(R Z5144 u120 120),(R Z1655 u80 80),(R Z1655 u80 80)⟩,⟨Z2583,(R Z6164 u71 71),Z2583,Z2583⟩,⟨Z3273,(R Z6992 u70 70),Z3273,Z3273⟩⟩,⟨⟨(R u21 Z1053 21),Z4440,(R u21 Z1053 21),(R u21 Z1053 21)⟩,⟨Z1958,Z5474,Z1958,Z1958⟩,⟨(R u101 Z2729 101),Z6494,(R u101 Z2729 101),(R u101 Z2729 101)⟩,⟨Z3471,(R Z7127 u71 71),Z3471,Z3471⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3563,(R Z7164 u71 71),(R u1 Z11 1)⟩,⟨Z1139,(R Z4500 u120 120),Z1139,Z1139⟩,⟨(R u57 Z2067 57),Z5605,(R u57 Z2067 57),(R u57 Z2067 57)⟩,⟨Z2796,Z6564,Z2796,Z2796⟩⟩,⟨⟨(R u74 (R u65 Z434 65) 74),Z3784,(R Z7410 u80 80),(R u74 (R u65 Z434 65) 74)⟩,⟨(R u27 Z1398 27),Z4664,(R u27 Z1398 27),(R u27 Z1398 27)⟩,⟨Z2325,(R Z5870 u120 120),Z2325,Z2325⟩,⟨(R u57 Z2953 57),(R Z6774 u68 68),(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨Z680,Z4102,Z7565,Z680⟩,⟨Z1540,Z5022,Z1540,Z1540⟩,⟨(R u44 Z2447 44),(R Z6086 u70 70),(R u44 Z2447 44),(R u44 Z2447 44)⟩,⟨Z3192,(R (R Z6895 u70 70) u71 71),Z3192,Z3192⟩⟩,⟨⟨Z913,(R Z4300 u120 120),Z913,Z913⟩,⟨Z1763,Z5236,Z1763,Z1763⟩,⟨Z2642,(R Z6296 u80 80),Z2642,Z2642⟩,⟨Z3303,(R Z7029 u70 70),Z3303,Z3303⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3615,(R Z7304 u80 80),(R u65 Z30 65)⟩,⟨(R u88 (R u72 Z1235 72) 88),(R Z4540 u120 120),(R u88 (R u72 Z1235 72) 88),(R u88 (R u72 Z1235 72) 88)⟩,⟨Z2160,(R Z5714 u36 36),Z2160,Z2160⟩,⟨Z2829,Z6674,Z2829,Z2829⟩⟩,⟨⟨(R u74 Z506 74),Z3827,(R Z7455 u80 80),(R u74 Z506 74)⟩,⟨Z1447,(R Z4696 u120 120),Z1447,Z1447⟩,⟨Z2358,(R (R Z5969 u68 68) u80 80),Z2358,Z2358⟩,⟨(R u57 (R u27 Z3014 27) 57),(R Z6796 u68 68),(R u57 (R u27 Z3014 27) 57),(R u57 (R u27 Z3014 27) 57)⟩⟩,⟨⟨Z731,(R Z4150 u36 36),Z7722,Z731⟩,⟨(R u27 Z1564 27),Z5062,(R u27 Z1564 27),(R u27 Z1564 27)⟩,⟨(R u121 Z2525 121),(R Z6114 u71 71),(R u121 Z2525 121),(R u121 Z2525 121)⟩,⟨Z3208,(R Z6931 u70 70),Z3208,Z3208⟩⟩,⟨⟨(R u27 Z954 27),Z4342,(R u27 Z954 27),(R u27 Z954 27)⟩,⟨(R (R Z1868 u68 68) u108 108),(R Z5375 u36 36),(R (R Z1868 u68 68) u108 108),(R (R Z1868 u68 68) u108 108)⟩,⟨(R Z2670 u36 36),(R Z6335 u80 80),(R Z2670 u36 36),(R Z2670 u36 36)⟩,⟨Z3351,(R Z7065 u71 71),Z3351,Z3351⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3651,Z7352,(R u1 Z89 1)⟩,⟨Z1318,(R (R Z4574 u36 36) u120 120),Z1318,Z1318⟩,⟨Z2222,(R Z5769 u36 36),Z2222,Z2222⟩,⟨(R (R Z2882 u24 24) u40 40),Z6712,(R (R Z2882 u24 24) u40 40),(R (R Z2882 u24 24) u40 40)⟩⟩,⟨⟨(R u91 Z550 91),Z3864,(R Z7485 u80 80),(R u91 Z550 91)⟩,⟨Z1501,Z4925,Z1501,Z1501⟩,⟨Z2388,(R Z6016 u68 68),Z2388,Z2388⟩,⟨(R Z3101 u108 108),(R Z6842 u68 68),(R Z3101 u108 108),(R Z3101 u108 108)⟩⟩,⟨⟨(R Z776 u71 71),Z4202,Z7755,(R Z776 u71 71)⟩,⟨Z1603,Z5099,Z1603,Z1603⟩,⟨Z2563,(R Z6149 u71 71),Z2563,Z2563⟩,⟨Z3260,(R Z6955 u70 70),Z3260,Z3260⟩⟩,⟨⟨(R Z1011 u24 24),Z4398,(R Z1011 u24 24),(R Z1011 u24 24)⟩,⟨(R u101 Z1898 101),Z5436,(R u101 Z1898 101),(R u101 Z1898 101)⟩,⟨(R Z2696 u120 120),Z6362,(R Z2696 u120 120),(R Z2696 u120 120)⟩,⟨Z3388,(R Z7090 u71 71),Z3388,Z3388⟩⟩⟩,⟨⟨⟨(R (R Z166 u8 8) u36 36),Z3746,Z7389,(R (R Z166 u8 8) u36 36)⟩,⟨(R u91 Z1379 91),Z4620,(R u91 Z1379 91),(R u91 Z1379 91)⟩,⟨Z2276,Z5799,Z2276,Z2276⟩,⟨(R u121 Z2936 121),(R (R Z6734 u68 68) u71 71),(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩,⟨⟨(R Z639 u5 5),Z4052,Z7529,(R Z639 u5 5)⟩,⟨Z1517,(R Z4969 u36 36),Z1517,Z1517⟩,⟨Z2420,(R (R Z6041 u70 70) u80 80),Z2420,Z2420⟩,⟨Z3155,(R Z6874 u68 68),Z3155,Z3155⟩⟩,⟨⟨(R u1 Z840 1),Z4252,Z7788,(R u1 Z840 1)⟩,⟨(R u37 (R u1 Z1678 1) 37),(R Z5155 u36 36),(R u37 (R u1 Z1678 1) 37),(R u37 (R u1 Z1678 1) 37)⟩,⟨Z2587,(R Z6168 u71 71),Z2587,Z2587⟩,⟨Z3277,(R Z6998 u70 70),Z3277,Z3277⟩⟩,⟨⟨(R u21 (R Z1067 u5 5) 21),Z4452,(R u21 (R Z1067 u5 5) 21),(R u21 (R Z1067 u5 5) 21)⟩,⟨(R u37 Z1972 37),Z5491,(R u37 Z1972 37),(R u37 Z1972 37)⟩,⟨(R u101 Z2740 101),Z6510,(R u101 Z2740 101),(R u101 Z2740 101)⟩,⟨Z3489,(R Z7133 u71 71),Z3489,Z3489⟩⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3572,(R Z7168 u71 71),(R (R u1 Z18 1) u5 5)⟩,⟨(R u21 Z1162 21),Z4508,(R u21 Z1162 21),(R u21 Z1162 21)⟩,⟨(R u121 Z2102 121),(R Z5634 u120 120),(R u121 Z2102 121),(R u121 Z2102 121)⟩,⟨(R Z2802 u120 120),Z6586,(R Z2802 u120 120),(R Z2802 u120 120)⟩⟩,⟨⟨(R u65 Z447 65),Z3792,(R Z7439 u80 80),(R u65 Z447 65)⟩,⟨(R u27 Z1402 27),Z4672,(R u27 Z1402 27),(R u27 Z1402 27)⟩,⟨Z2336,Z5939,Z2336,Z2336⟩,⟨(R u121 Z2973 121),(R Z6778 u68 68),(R u121 Z2973 121),(R u121 Z2973 121)⟩⟩,⟨⟨Z687,Z4110,Z7693,Z687⟩,⟨Z1544,Z5029,Z1544,Z1544⟩,⟨(R u104 Z2463 104),(R Z6093 u70 70),(R u104 Z2463 104),(R u104 Z2463 104)⟩,⟨Z3196,(R (R Z6899 u70 70) u71 71),Z3196,Z3196⟩⟩,⟨⟨Z924,Z4312,Z924,Z924⟩,⟨(R Z1788 u36 36),Z5265,(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨Z2647,(R Z6309 u80 80),Z2647,Z2647⟩,⟨(R Z3312 u120 120),(R Z7033 u70 70),(R Z3312 u120 120),(R Z3312 u120 120)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3620,Z7314,(R u65 Z34 65)⟩,⟨(R u88 (R u72 Z1244 72) 88),Z4548,(R u88 (R u72 Z1244 72) 88),(R u88 (R u72 Z1244 72) 88)⟩,⟨(R Z2164 u108 108),Z5735,(R Z2164 u108 108),(R Z2164 u108 108)⟩,⟨Z2850,Z6684,Z2850,Z2850⟩⟩,⟨⟨(R u74 Z510 74),Z3832,(R Z7459 u80 80),(R u74 Z510 74)⟩,⟨(R u21 Z1461 21),(R Z4710 u120 120),(R u21 Z1461 21),(R u21 Z1461 21)⟩,⟨Z2368,(R Z5974 u68 68),Z2368,Z2368⟩,⟨(R u121 (R u91 Z3040 91) 121),(R Z6802 u68 68),(R u121 (R u91 Z3040 91) 121),(R u121 (R u91 Z3040 91) 121)⟩⟩,⟨⟨Z738,Z4164,Z7726,Z738⟩,⟨(R u27 Z1571 27),Z5067,(R u27 Z1571 27),(R u27 Z1571 27)⟩,⟨Z2541,(R Z6128 u71 71),Z2541,Z2541⟩,⟨Z3219,(R (R Z6937 u70 70) u80 80),Z3219,Z3219⟩⟩,⟨⟨(R u91 Z977 91),Z4352,(R u91 Z977 91),(R u91 Z977 91)⟩,⟨(R u37 Z1883 37),(R Z5379 u36 36),(R u37 Z1883 37),(R u37 Z1883 37)⟩,⟨Z2675,(R Z6339 u80 80),Z2675,Z2675⟩,⟨Z3357,(R (R Z7072 u71 71) u80 80),Z3357,Z3357⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3666,Z7359,(R u1 Z99 1)⟩,⟨(R u74 Z1345 74),(R Z4580 u36 36),(R u74 Z1345 74),(R u74 Z1345 74)⟩,⟨(R u44 Z2229 44),(R (R Z5775 u36 36) u120 120),(R u44 Z2229 44),(R u44 Z2229 44)⟩,⟨(R u57 Z2914 57),(R (R Z6717 u68 68) u70 70),(R u57 Z2914 57),(R u57 Z2914 57)⟩⟩,⟨⟨(R u91 Z558 91),Z3874,Z7512,(R u91 Z558 91)⟩,⟨Z1505,Z4930,Z1505,Z1505⟩,⟨Z2401,(R Z6022 u68 68),Z2401,Z2401⟩,⟨(R u57 Z3106 57),(R Z6846 u68 68),(R u57 Z3106 57),(R u57 Z3106 57)⟩⟩,⟨⟨Z784,Z4218,Z7760,Z784⟩,⟨Z1622,Z5116,Z1622,Z1622⟩,⟨Z2573,(R Z6154 u71 71),Z2573,Z2573⟩,⟨Z3265,(R Z6982 u70 70),Z3265,Z3265⟩⟩,⟨⟨(R u88 Z1026 88),Z4410,(R u88 Z1026 88),(R u88 Z1026 88)⟩,⟨(R u101 Z1903 101),Z5447,(R u101 Z1903 101),(R u101 Z1903 101)⟩,⟨(R u37 Z2703 37),Z6382,(R u37 Z2703 37),(R u37 Z2703 37)⟩,⟨Z3443,(R Z7094 u71 71),Z3443,Z3443⟩⟩⟩,⟨⟨⟨(R (R (R Z270 u5 5) u8 8) u38 38),Z3752,Z7393,(R (R (R Z270 u5 5) u8 8) u38 38)⟩,⟨(R u91 Z1383 91),Z4632,(R u91 Z1383 91),(R u91 Z1383 91)⟩,⟨(R u37 Z2285 37),(R Z5843 u120 120),(R u37 Z2285 37),(R u37 Z2285 37)⟩,⟨(R u121 Z2941 121),(R (R Z6742 u68 68) u71 71),(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩,⟨⟨(R Z644 u5 5),Z4074,Z7536,(R Z644 u5 5)⟩,⟨Z1524,Z4990,Z1524,Z1524⟩,⟨Z2430,(R Z6046 u70 70),Z2430,Z2430⟩,⟨Z3173,(R Z6878 u68 68),Z3173,Z3173⟩⟩,⟨⟨(R u65 Z866 65),Z4264,Z7834,(R u65 Z866 65)⟩,⟨(R u101 (R u65 Z1704 65) 101),(R Z5174 u120 120),(R u101 (R u65 Z1704 65) 101),(R u101 (R u65 Z1704 65) 101)⟩,⟨Z2591,(R Z6236 u80 80),Z2591,Z2591⟩,⟨Z3281,(R Z7004 u70 70),Z3281,Z3281⟩⟩,⟨⟨(R u21 Z1101 21),Z4468,(R u21 Z1101 21),(R u21 Z1101 21)⟩,⟨(R u104 (R u101 Z1986 101) 104),(R Z5503 u120 120),(R u104 (R u101 Z1986 101) 104),(R u104 (R u101 Z1986 101) 104)⟩,⟨Z2755,Z6532,Z2755,Z2755⟩,⟨Z3508,(R Z7139 u71 71),Z3508,Z3508⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3579,(R Z7172 u71 71),(R u65 Z22 65)⟩,⟨(R u88 Z1181 88),Z4520,(R u88 Z1181 88),(R u88 Z1181 88)⟩,⟨(R u44 Z2118 44),(R Z5649 u120 120),(R u44 Z2118 44),(R u44 Z2118 44)⟩,⟨Z2806,Z6654,Z2806,Z2806⟩⟩,⟨⟨(R u74 Z491 74),Z3811,(R Z7443 u80 80),(R u74 Z491 74)⟩,⟨(R u91 Z1422 91),(R Z4680 u120 120),(R u91 Z1422 91),(R u91 Z1422 91)⟩,⟨Z2345,(R (R Z5956 u68 68) u70 70),Z2345,Z2345⟩,⟨(R u121 Z2977 121),(R (R Z6784 u68 68) u80 80),(R u121 Z2977 121),(R u121 Z2977 121)⟩⟩,⟨⟨Z707,Z4124,Z7700,Z707⟩,⟨Z1548,Z5039,Z1548,Z1548⟩,⟨(R (R Z2484 u80 80) u108 108),(R Z6100 u70 70),(R (R Z2484 u80 80) u108 108),(R (R Z2484 u80 80) u108 108)⟩,⟨Z3200,(R Z6921 u70 70),Z3200,Z3200⟩⟩,⟨⟨Z930,Z4322,Z930,Z930⟩,⟨Z1812,Z5292,Z1812,Z1812⟩,⟨Z2652,(R Z6314 u80 80),Z2652,Z2652⟩,⟨Z3317,(R (R Z7053 u71 71) u80 80),Z3317,Z3317⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3637,Z7318,(R u1 Z39 1)⟩,⟨(R u57 (R u27 Z1267 27) 57),(R Z4556 u36 36),(R u57 (R u27 Z1267 27) 57),(R u57 (R u27 Z1267 27) 57)⟩,⟨(R u44 Z2179 44),(R Z5748 u120 120),(R u44 Z2179 44),(R u44 Z2179 44)⟩,⟨(R Z2855 u120 120),Z6691,(R Z2855 u120 120),(R Z2855 u120 120)⟩⟩,⟨⟨(R u27 Z518 27),Z3839,(R Z7476 u80 80),(R u27 Z518 27)⟩,⟨Z1477,(R Z4718 u120 120),Z1477,Z1477⟩,⟨Z2376,(R Z5992 u68 68),Z2376,Z2376⟩,⟨(R u44 Z3069 44),(R Z6830 u68 68),(R u44 Z3069 44),(R u44 Z3069 44)⟩⟩,⟨⟨Z750,(R Z4174 u120 120),Z7731,Z750⟩,⟨(R u91 Z1585 91),Z5083,(R u91 Z1585 91),(R u91 Z1585 91)⟩,⟨Z2553,(R Z6132 u71 71),Z2553,Z2553⟩,⟨Z3240,(R (R Z6943 u70 70) u80 80),Z3240,Z3240⟩⟩,⟨⟨Z985,Z4360,Z985,Z985⟩,⟨(R u101 Z1890 101),(R Z5404 u120 120),(R u101 Z1890 101),(R u101 Z1890 101)⟩,⟨Z2682,(R Z6343 u80 80),Z2682,Z2682⟩,⟨Z3375,(R (R Z7078 u71 71) u80 80),Z3375,Z3375⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3725,Z7367,(R u1 Z104 1)⟩,⟨(R u74 Z1352 74),Z4592,(R u74 Z1352 74),(R u74 Z1352 74)⟩,⟨(R u44 Z2236 44),(R (R Z5783 u36 36) u120 120),(R u44 Z2236 44),(R u44 Z2236 44)⟩,⟨(R u57 Z2925 57),(R (R Z6725 u68 68) u70 70),(R u57 Z2925 57),(R u57 Z2925 57)⟩⟩,⟨⟨(R u44 Z583 44),Z3880,Z7519,(R u44 Z583 44)⟩,⟨Z1509,Z4946,Z1509,Z1509⟩,⟨Z2407,(R Z6027 u68 68),Z2407,Z2407⟩,⟨(R u121 Z3136 121),(R Z6852 u68 68),(R u121 Z3136 121),(R u121 Z3136 121)⟩⟩,⟨⟨(R Z798 u8 8),Z4230,Z7764,(R Z798 u8 8)⟩,⟨(R u88 Z1641 88),Z5127,(R u88 Z1641 88),(R u88 Z1641 88)⟩,⟨Z2579,(R Z6159 u71 71),Z2579,Z2579⟩,⟨Z3269,(R Z6988 u70 70),Z3269,Z3269⟩⟩,⟨⟨(R Z1039 u68 68),Z4424,(R Z1039 u68 68),(R Z1039 u68 68)⟩,⟨(R u104 (R u101 Z1934 101) 104),(R (R Z5469 u36 36) u120 120),(R u104 (R u101 Z1934 101) 104),(R u104 (R u101 Z1934 101) 104)⟩,⟨(R u37 Z2714 37),Z6389,(R u37 Z2714 37),(R u37 Z2714 37)⟩,⟨Z3463,(R Z7123 u71 71),Z3463,Z3463⟩⟩⟩,⟨⟨⟨(R (R Z321 u5 5) u8 8),Z3757,(R Z7400 u80 80),(R (R Z321 u5 5) u8 8)⟩,⟨(R u91 Z1388 91),Z4648,(R u91 Z1388 91),(R u91 Z1388 91)⟩,⟨(R u101 Z2307 101),Z5850,(R u101 Z2307 101),(R u101 Z2307 101)⟩,⟨(R u121 Z2945 121),(R (R Z6746 u68 68) u71 71),(R u121 Z2945 121),(R u121 Z2945 121)⟩⟩,⟨⟨Z668,(R Z4084 u36 36),Z7554,Z668⟩,⟨Z1529,(R Z5012 u36 36),Z1529,Z1529⟩,⟨Z2434,(R Z6064 u70 70),Z2434,Z2434⟩,⟨Z3178,(R Z6882 u68 68),Z3178,Z3178⟩⟩,⟨⟨Z894,Z4278,Z7840,Z894⟩,⟨(R (R Z1734 u36 36) u38 38),Z5180,(R (R Z1734 u36 36) u38 38),(R (R Z1734 u36 36) u38 38)⟩,⟨Z2600,Z6270,Z2600,Z2600⟩,⟨Z3290,(R Z7008 u70 70),Z3290,Z3290⟩⟩,⟨⟨(R u21 Z1105 21),Z4480,(R u21 Z1105 21),(R u21 Z1105 21)⟩,⟨(R u101 Z1998 101),Z5578,(R u101 Z1998 101),(R u101 Z1998 101)⟩,⟨Z2771,Z6550,Z2771,Z2771⟩,⟨Z3515,(R Z7143 u71 71),Z3515,Z3515⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3524,(R Z7161 u71 71),(R u1 Z7 1)⟩,⟨(R u88 Z1132 88),Z4492,(R u88 Z1132 88),(R u88 Z1132 88)⟩,⟨(R u104 (R u72 Z2055 72) 104),Z5595,(R u104 (R u72 Z2055 72) 104),(R u104 (R u72 Z2055 72) 104)⟩,⟨Z2784,Z6560,Z2784,Z2784⟩⟩,⟨⟨Z406,Z3776,(R Z7407 u80 80),Z406⟩,⟨(R u91 Z1393 91),(R Z4659 u120 120),(R u91 Z1393 91),(R u91 Z1393 91)⟩,⟨(R u101 Z2317 101),(R Z5858 u120 120),(R u101 Z2317 101),(R u101 Z2317 101)⟩,⟨(R u57 Z2950 57),(R Z6769 u68 68),(R u57 Z2950 57),(R u57 Z2950 57)⟩⟩,⟨⟨Z674,Z4096,Z7561,Z674⟩,⟨Z1535,(R Z5019 u36 36),Z1535,Z1535⟩,⟨(R u44 Z2441 44),(R Z6080 u70 70),(R u44 Z2441 44),(R u44 Z2441 44)⟩,⟨Z3186,(R (R Z6890 u70 70) u71 71),Z3186,Z3186⟩⟩,⟨⟨Z906,Z4290,Z7852,Z906⟩,⟨Z1759,Z5214,Z1759,Z1759⟩,⟨Z2632,Z6290,Z2632,Z2632⟩,⟨Z3297,(R Z7026 u70 70),Z3297,Z3297⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3603,(R Z7301 u80 80),(R u65 Z27 65)⟩,⟨(R u88 (R u72 Z1230 72) 88),Z4532,(R u88 (R u72 Z1230 72) 88),(R u88 (R u72 Z1230 72) 88)⟩,⟨Z2148,(R Z5704 u120 120),Z2148,Z2148⟩,⟨Z2821,Z6666,Z2821,Z2821⟩⟩,⟨⟨(R u74 Z501 74),Z3820,(R Z7450 u80 80),(R u74 Z501 74)⟩,⟨(R u91 Z1428 91),Z4690,(R u91 Z1428 91),(R u91 Z1428 91)⟩,⟨(R Z2354 u38 38),(R Z5965 u68 68),(R Z2354 u38 38),(R Z2354 u38 38)⟩,⟨(R u121 Z2982 121),(R (R Z6791 u68 68) u80 80),(R u121 Z2982 121),(R u121 Z2982 121)⟩⟩,⟨⟨Z726,Z4142,Z7719,Z726⟩,⟨(R u27 Z1558 27),Z5055,(R u27 Z1558 27),(R u27 Z1558 27)⟩,⟨(R u121 Z2516 121),(R (R Z6111 u71 71) u80 80),(R u121 Z2516 121),(R u121 Z2516 121)⟩,⟨Z3205,(R Z6928 u70 70),Z3205,Z3205⟩⟩,⟨⟨Z935,(R Z4332 u36 36),Z935,Z935⟩,⟨Z1847,(R Z5317 u36 36),Z1847,Z1847⟩,⟨Z2662,(R Z6332 u80 80),Z2662,Z2662⟩,⟨Z3327,(R Z7062 u71 71),Z3327,Z3327⟩⟩⟩,⟨⟨⟨(R u74 (R u65 Z70 65) 74),Z3645,Z7349,(R u74 (R u65 Z70 65) 74)⟩,⟨(R u121 (R u91 Z1295 91) 121),(R Z4568 u36 36),(R u121 (R u91 Z1295 91) 121),(R u121 (R u91 Z1295 91) 121)⟩,⟨(R Z2219 u108 108),(R Z5758 u36 36),(R Z2219 u108 108),(R Z2219 u108 108)⟩,⟨Z2864,Z6701,Z2864,Z2864⟩⟩,⟨⟨(R u91 Z544 91),Z3860,(R Z7481 u80 80),(R u91 Z544 91)⟩,⟨(R Z1498 u85 85),Z4728,(R Z1498 u85 85),(R Z1498 u85 85)⟩,⟨Z2381,(R Z6008 u68 68),Z2381,Z2381⟩,⟨Z3096,(R Z6837 u68 68),Z3096,Z3096⟩⟩,⟨⟨(R Z773 u80 80),Z4188,Z7739,(R Z773 u80 80)⟩,⟨(R u91 Z1596 91),Z5091,(R u91 Z1596 91),(R u91 Z1596 91)⟩,⟨Z2559,(R Z6146 u71 71),Z2559,Z2559⟩,⟨Z3257,(R Z6950 u70 70),Z3257,Z3257⟩⟩,⟨⟨Z1005,(R Z4384 u36 36),Z1005,Z1005⟩,⟨(R u101 Z1895 101),(R Z5421 u36 36),(R u101 Z1895 101),(R u101 Z1895 101)⟩,⟨Z2693,(R Z6348 u80 80),Z2693,Z2693⟩,⟨Z3384,(R Z7085 u71 71),Z3384,Z3384⟩⟩⟩,⟨⟨⟨(R (R Z163 u8 8) u36 36),Z3742,Z7385,(R (R Z163 u8 8) u36 36)⟩,⟨(R u27 Z1371 27),(R Z4608 u120 120),(R u27 Z1371 27),(R u27 Z1371 27)⟩,⟨(R u44 (R Z2247 u36 36) 44),Z5789,(R u44 (R Z2247 u36 36) 44),(R u44 (R Z2247 u36 36) 44)⟩,⟨(R u121 Z2933 121),(R (R Z6730 u68 68) u70 70),(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨Z628,Z3891,Z7526,Z628⟩,⟨Z1514,Z4959,Z1514,Z1514⟩,⟨Z2415,(R (R Z6032 u70 70) u71 71),Z2415,Z2415⟩,⟨(R u121 Z3144 121),(R Z6871 u68 68),(R u121 Z3144 121),(R u121 Z3144 121)⟩⟩,⟨⟨Z830,Z4244,Z7782,Z830⟩,⟨(R u37 (R u1 Z1666 1) 37),Z5145,(R u37 (R u1 Z1666 1) 37),(R u37 (R u1 Z1666 1) 37)⟩,⟨Z2584,(R Z6165 u71 71),Z2584,Z2584⟩,⟨Z3274,(R Z6995 u70 70),Z3274,Z3274⟩⟩,⟨⟨(R u21 (R Z1063 u5 5) 21),Z4444,(R u21 (R Z1063 u5 5) 21),(R u21 (R Z1063 u5 5) 21)⟩,⟨(R u37 Z1969 37),Z5481,(R u37 Z1969 37),(R u37 Z1969 37)⟩,⟨(R u101 Z2732 101),Z6496,(R u101 Z2732 101),(R u101 Z2732 101)⟩,⟨Z3472,(R Z7128 u71 71),Z3472,Z3472⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3564,(R Z7165 u71 71),(R u1 Z15 1)⟩,⟨(R (R Z1146 u70 70) u85 85),Z4502,(R (R Z1146 u70 70) u85 85),(R (R Z1146 u70 70) u85 85)⟩,⟨Z2086,Z5607,Z2086,Z2086⟩,⟨Z2797,Z6566,Z2797,Z2797⟩⟩,⟨⟨(R u74 (R u65 Z437 65) 74),Z3786,(R Z7434 u80 80),(R u74 (R u65 Z437 65) 74)⟩,⟨(R u27 Z1399 27),Z4666,(R u27 Z1399 27),(R u27 Z1399 27)⟩,⟨Z2329,(R Z5871 u120 120),Z2329,Z2329⟩,⟨(R u57 Z2954 57),(R Z6775 u68 68),(R u57 Z2954 57),(R u57 Z2954 57)⟩⟩,⟨⟨Z681,Z4104,Z7688,Z681⟩,⟨Z1541,(R Z5025 u120 120),Z1541,Z1541⟩,⟨(R u44 Z2448 44),(R Z6088 u70 70),(R u44 Z2448 44),(R u44 Z2448 44)⟩,⟨Z3193,(R (R Z6896 u70 70) u71 71),Z3193,Z3193⟩⟩,⟨⟨Z918,Z4302,Z918,Z918⟩,⟨Z1765,(R Z5248 u36 36),Z1765,Z1765⟩,⟨Z2644,(R Z6305 u80 80),Z2644,Z2644⟩,⟨Z3306,(R Z7030 u70 70),Z3306,Z3306⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3616,(R Z7305 u80 80),(R u65 Z31 65)⟩,⟨(R u88 Z1238 88),Z4542,(R u88 Z1238 88),(R u88 Z1238 88)⟩,⟨(R u74 Z2161 74),(R Z5716 u36 36),(R u74 Z2161 74),(R u74 Z2161 74)⟩,⟨Z2830,Z6677,Z2830,Z2830⟩⟩,⟨⟨(R u74 Z507 74),Z3828,(R Z7456 u80 80),(R u74 Z507 74)⟩,⟨(R u21 Z1449 21),Z4700,(R u21 Z1449 21),(R u21 Z1449 21)⟩,⟨Z2359,(R (R Z5970 u68 68) u80 80),Z2359,Z2359⟩,⟨(R u57 (R u27 Z3015 27) 57),(R Z6797 u68 68),(R u57 (R u27 Z3015 27) 57),(R u57 (R u27 Z3015 27) 57)⟩⟩,⟨⟨Z733,(R Z4152 u36 36),Z7723,Z733⟩,⟨(R u27 Z1565 27),(R Z5063 u36 36),(R u27 Z1565 27),(R u27 Z1565 27)⟩,⟨(R u121 Z2529 121),(R Z6116 u71 71),(R u121 Z2529 121),(R u121 Z2529 121)⟩,⟨Z3209,(R (R Z6932 u70 70) u80 80),Z3209,Z3209⟩⟩,⟨⟨(R u91 Z967 91),Z4344,(R u91 Z967 91),(R u91 Z967 91)⟩,⟨(R u37 Z1879 37),(R Z5376 u36 36),(R u37 Z1879 37),(R u37 Z1879 37)⟩,⟨(R Z2671 u36 36),(R Z6336 u80 80),(R Z2671 u36 36),(R Z2671 u36 36)⟩,⟨Z3352,(R Z7067 u71 71),Z3352,Z3352⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3661,Z7356,(R u1 Z90 1)⟩,⟨Z1329,(R (R Z4575 u36 36) u120 120),Z1329,Z1329⟩,⟨(R u44 Z2224 44),(R (R Z5770 u36 36) u120 120),(R u44 Z2224 44),(R u44 Z2224 44)⟩,⟨(R (R Z2883 u24 24) u40 40),(R (R (R Z6713 u68 68) u70 70) u71 71),(R (R Z2883 u24 24) u40 40),(R (R Z2883 u24 24) u40 40)⟩⟩,⟨⟨(R u91 Z554 91),Z3866,(R Z7486 u80 80),(R u91 Z554 91)⟩,⟨Z1502,(R Z4927 u36 36),Z1502,Z1502⟩,⟨Z2389,(R Z6018 u68 68),Z2389,Z2389⟩,⟨(R Z3102 u108 108),(R Z6843 u68 68),(R Z3102 u108 108),(R Z3102 u108 108)⟩⟩,⟨⟨Z778,Z4206,Z7756,Z778⟩,⟨Z1606,Z5102,Z1606,Z1606⟩,⟨Z2568,(R Z6151 u71 71),Z2568,Z2568⟩,⟨Z3262,(R Z6956 u70 70),Z3262,Z3262⟩⟩,⟨⟨(R Z1014 u24 24),Z4400,(R Z1014 u24 24),(R Z1014 u24 24)⟩,⟨(R u101 Z1899 101),Z5440,(R u101 Z1899 101),(R u101 Z1899 101)⟩,⟨(R Z2698 u120 120),Z6364,(R Z2698 u120 120),(R Z2698 u120 120)⟩,⟨Z3390,(R Z7091 u71 71),Z3390,Z3390⟩⟩⟩,⟨⟨⟨(R (R Z167 u8 8) u36 36),Z3747,Z7390,(R (R Z167 u8 8) u36 36)⟩,⟨(R u91 Z1380 91),Z4624,(R u91 Z1380 91),(R u91 Z1380 91)⟩,⟨(R u37 Z2278 37),(R Z5819 u120 120),(R u37 Z2278 37),(R u37 Z2278 37)⟩,⟨(R u121 Z2938 121),(R (R Z6737 u68 68) u71 71),(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩,⟨⟨(R Z640 u5 5),Z4054,Z7530,(R Z640 u5 5)⟩,⟨Z1518,Z4972,Z1518,Z1518⟩,⟨Z2424,(R (R Z6042 u70 70) u80 80),Z2424,Z2424⟩,⟨Z3158,(R Z6875 u68 68),Z3158,Z3158⟩⟩,⟨⟨(R u21 (R u1 Z842 1) 21),Z4254,Z7789,(R u21 (R u1 Z842 1) 21)⟩,⟨(R u101 (R u65 Z1692 65) 101),Z5158,(R u101 (R u65 Z1692 65) 101),(R u101 (R u65 Z1692 65) 101)⟩,⟨Z2588,(R Z6233 u80 80),Z2588,Z2588⟩,⟨Z3278,(R Z6999 u70 70),Z3278,Z3278⟩⟩,⟨⟨(R u21 (R Z1068 u5 5) 21),(R Z4456 u120 120),(R u21 (R Z1068 u5 5) 21),(R u21 (R Z1068 u5 5) 21)⟩,⟨(R u37 Z1973 37),Z5492,(R u37 Z1973 37),(R u37 Z1973 37)⟩,⟨(R Z2748 u85 85),Z6519,(R Z2748 u85 85),(R Z2748 u85 85)⟩,⟨Z3491,(R Z7134 u71 71),Z3491,Z3491⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3574,(R Z7169 u71 71),(R u65 Z19 65)⟩,⟨(R u21 Z1164 21),Z4512,(R u21 Z1164 21),(R u21 Z1164 21)⟩,⟨(R u121 Z2106 121),Z5635,(R u121 Z2106 121),(R u121 Z2106 121)⟩,⟨(R Z2803 u120 120),Z6593,(R Z2803 u120 120),(R Z2803 u120 120)⟩⟩,⟨⟨(R u65 Z450 65),Z3794,(R Z7440 u80 80),(R u65 Z450 65)⟩,⟨(R u27 Z1403 27),Z4674,(R u27 Z1403 27),(R u27 Z1403 27)⟩,⟨Z2339,(R (R Z5953 u68 68) u70 70),Z2339,Z2339⟩,⟨(R u121 Z2974 121),(R (R Z6779 u68 68) u80 80),(R u121 Z2974 121),(R u121 Z2974 121)⟩⟩,⟨⟨Z691,Z4112,Z7694,Z691⟩,⟨Z1545,Z5033,Z1545,Z1545⟩,⟨Z2464,(R Z6094 u70 70),Z2464,Z2464⟩,⟨Z3197,(R (R Z6900 u70 70) u71 71),Z3197,Z3197⟩⟩,⟨⟨Z925,Z4316,Z925,Z925⟩,⟨Z1791,(R Z5270 u36 36),Z1791,Z1791⟩,⟨Z2648,(R Z6310 u80 80),Z2648,Z2648⟩,⟨(R Z3314 u120 120),(R Z7034 u70 70),(R Z3314 u120 120),(R Z3314 u120 120)⟩⟩⟩,⟨⟨⟨Z35,Z3632,Z7315,Z35⟩,⟨(R (R u88 Z1249 88) u120 120),Z4550,(R (R u88 Z1249 88) u120 120),(R (R u88 Z1249 88) u120 120)⟩,⟨Z2170,Z5736,Z2170,Z2170⟩,⟨Z2852,Z6686,Z2852,Z2852⟩⟩,⟨⟨(R u74 Z511 74),Z3833,(R Z7460 u80 80),(R u74 Z511 74)⟩,⟨(R u21 Z1467 21),(R Z4712 u120 120),(R u21 Z1467 21),(R u21 Z1467 21)⟩,⟨Z2369,(R Z5976 u68 68),Z2369,Z2369⟩,⟨(R u121 (R u91 Z3041 91) 121),(R Z6803 u68 68),(R u121 (R u91 Z3041 91) 121),(R u121 (R u91 Z3041 91) 121)⟩⟩,⟨⟨Z739,Z4166,Z7727,Z739⟩,⟨(R u27 Z1572 27),(R Z5069 u120 120),(R u27 Z1572 27),(R u27 Z1572 27)⟩,⟨Z2547,(R Z6129 u71 71),Z2547,Z2547⟩,⟨Z3233,(R (R Z6940 u70 70) u80 80),Z3233,Z3233⟩⟩,⟨⟨(R u91 Z979 91),(R Z4354 u120 120),(R u91 Z979 91),(R u91 Z979 91)⟩,⟨(R u37 Z1885 37),(R Z5399 u120 120),(R u37 Z1885 37),(R u37 Z1885 37)⟩,⟨Z2676,(R Z6340 u80 80),Z2676,Z2676⟩,⟨Z3359,(R (R Z7073 u71 71) u80 80),Z3359,Z3359⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3668,Z7360,(R u1 Z100 1)⟩,⟨(R u74 Z1347 74),(R Z4584 u36 36),(R u74 Z1347 74),(R u74 Z1347 74)⟩,⟨(R u44 Z2230 44),(R Z5776 u36 36),(R u44 Z2230 44),(R u44 Z2230 44)⟩,⟨(R u57 Z2915 57),(R (R Z6720 u68 68) u70 70),(R u57 Z2915 57),(R u57 Z2915 57)⟩⟩,⟨⟨Z565,Z3875,Z7513,Z565⟩,⟨Z1506,Z4934,Z1506,Z1506⟩,⟨Z2403,(R Z6024 u68 68),Z2403,Z2403⟩,⟨(R u57 Z3112 57),(R Z6847 u68 68),(R u57 Z3112 57),(R u57 Z3112 57)⟩⟩,⟨⟨Z787,Z4224,Z7761,Z787⟩,⟨(R Z1628 u24 24),(R Z5123 u120 120),(R Z1628 u24 24),(R Z1628 u24 24)⟩,⟨Z2574,(R Z6155 u71 71),Z2574,Z2574⟩,⟨Z3266,(R Z6983 u70 70),Z3266,Z3266⟩⟩,⟨⟨(R u88 Z1028 88),Z4412,(R u88 Z1028 88),(R u88 Z1028 88)⟩,⟨(R u101 Z1904 101),Z5451,(R u101 Z1904 101),(R u101 Z1904 101)⟩,⟨(R u37 Z2706 37),Z6385,(R u37 Z2706 37),(R u37 Z2706 37)⟩,⟨Z3446,(R Z7118 u71 71),Z3446,Z3446⟩⟩⟩,⟨⟨⟨(R (R (R Z271 u5 5) u8 8) u38 38),Z3753,Z7394,(R (R (R Z271 u5 5) u8 8) u38 38)⟩,⟨(R u91 Z1384 91),(R Z4636 u120 120),(R u91 Z1384 91),(R u91 Z1384 91)⟩,⟨(R u37 Z2291 37),(R Z5847 u120 120),(R u37 Z2291 37),(R u37 Z2291 37)⟩,⟨(R u121 Z2942 121),(R (R Z6743 u68 68) u71 71),(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨Z647,Z4078,Z7538,Z647⟩,⟨Z1525,Z4995,Z1525,Z1525⟩,⟨Z2431,(R Z6048 u70 70),Z2431,Z2431⟩,⟨Z3174,(R Z6879 u68 68),Z3174,Z3174⟩⟩,⟨⟨(R Z878 u85 85),Z4268,Z7835,(R Z878 u85 85)⟩,⟨Z1712,Z5175,Z1712,Z1712⟩,⟨Z2592,Z6249,Z2592,Z2592⟩,⟨Z3282,(R Z7005 u70 70),Z3282,Z3282⟩⟩,⟨⟨(R u21 Z1102 21),Z4470,(R u21 Z1102 21),(R u21 Z1102 21)⟩,⟨(R u104 (R u101 Z1987 101) 104),(R Z5532 u36 36),(R u104 (R u101 Z1987 101) 104),(R u104 (R u101 Z1987 101) 104)⟩,⟨Z2764,Z6534,Z2764,Z2764⟩,⟨Z3509,(R Z7140 u71 71),Z3509,Z3509⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3589,(R Z7293 u80 80),(R u65 Z23 65)⟩,⟨(R u88 Z1183 88),Z4524,(R u88 Z1183 88),(R u88 Z1183 88)⟩,⟨(R u44 Z2119 44),Z5656,(R u44 Z2119 44),(R u44 Z2119 44)⟩,⟨Z2811,Z6658,Z2811,Z2811⟩⟩,⟨⟨(R u74 Z496 74),Z3813,(R Z7444 u80 80),(R u74 Z496 74)⟩,⟨(R u91 Z1423 91),Z4682,(R u91 Z1423 91),(R u91 Z1423 91)⟩,⟨Z2348,(R (R Z5957 u68 68) u71 71),Z2348,Z2348⟩,⟨(R u121 Z2978 121),(R (R Z6787 u68 68) u80 80),(R u121 Z2978 121),(R u121 Z2978 121)⟩⟩,⟨⟨(R u74 Z716 74),Z4128,Z7702,(R u74 Z716 74)⟩,⟨Z1549,Z5040,Z1549,Z1549⟩,⟨(R u57 Z2490 57),(R Z6105 u71 71),(R u57 Z2490 57),(R u57 Z2490 57)⟩,⟨Z3201,(R Z6922 u70 70),Z3201,Z3201⟩⟩,⟨⟨Z931,Z4324,Z931,Z931⟩,⟨Z1813,(R Z5294 u120 120),Z1813,Z1813⟩,⟨Z2654,(R Z6316 u80 80),Z2654,Z2654⟩,⟨Z3321,(R Z7054 u71 71),Z3321,Z3321⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3639,Z7319,(R u1 Z41 1)⟩,⟨(R u57 (R u27 Z1269 27) 57),(R Z4558 u36 36),(R u57 (R u27 Z1269 27) 57),(R u57 (R u27 Z1269 27) 57)⟩,⟨Z2207,(R Z5749 u120 120),Z2207,Z2207⟩,⟨(R Z2856 u120 120),Z6692,(R Z2856 u120 120),(R Z2856 u120 120)⟩⟩,⟨⟨(R u27 Z522 27),Z3841,(R Z7477 u80 80),(R u27 Z522 27)⟩,⟨Z1483,(R Z4720 u120 120),Z1483,Z1483⟩,⟨Z2377,(R Z5993 u68 68),Z2377,Z2377⟩,⟨(R u44 Z3072 44),(R Z6833 u68 68),(R u44 Z3072 44),(R u44 Z3072 44)⟩⟩,⟨⟨Z763,(R Z4176 u120 120),Z7732,Z763⟩,⟨(R u91 Z1586 91),(R Z5084 u120 120),(R u91 Z1586 91),(R u91 Z1586 91)⟩,⟨Z2554,(R Z6133 u71 71),Z2554,Z2554⟩,⟨Z3245,(R (R Z6944 u70 70) u80 80),Z3245,Z3245⟩⟩,⟨⟨Z989,Z4362,Z989,Z989⟩,⟨(R u101 Z1891 101),Z5405,(R u101 Z1891 101),(R u101 Z1891 101)⟩,⟨Z2683,(R Z6344 u80 80),Z2683,Z2683⟩,⟨Z3376,(R (R Z7079 u71 71) u80 80),Z3376,Z3376⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3726,Z7368,(R u65 Z129 65)⟩,⟨(R u74 Z1353 74),Z4594,(R u74 Z1353 74),(R u74 Z1353 74)⟩,⟨(R u44 Z2239 44),(R (R Z5784 u36 36) u120 120),(R u44 Z2239 44),(R u44 Z2239 44)⟩,⟨(R u57 Z2929 57),(R (R Z6726 u68 68) u70 70),(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨(R u44 Z585 44),Z3881,Z7520,(R u44 Z585 44)⟩,⟨Z1510,Z4949,Z1510,Z1510⟩,⟨Z2409,(R Z6028 u68 68),Z2409,Z2409⟩,⟨(R u121 Z3137 121),(R Z6853 u68 68),(R u121 Z3137 121),(R u121 Z3137 121)⟩⟩,⟨⟨(R Z799 u8 8),Z4234,Z7765,(R Z799 u8 8)⟩,⟨(R u88 Z1643 88),Z5136,(R u88 Z1643 88),(R u88 Z1643 88)⟩,⟨Z2580,(R Z6160 u71 71),Z2580,Z2580⟩,⟨Z3270,(R Z6989 u70 70),Z3270,Z3270⟩⟩,⟨⟨(R u21 Z1044 21),Z4428,(R u21 Z1044 21),(R u21 Z1044 21)⟩,⟨(R u101 Z1936 101),(R Z5470 u36 36),(R u101 Z1936 101),(R u101 Z1936 101)⟩,⟨(R u37 (R u21 Z2716 21) 37),Z6390,(R u37 (R u21 Z2716 21) 37),(R u37 (R u21 Z2716 21) 37)⟩,⟨Z3465,(R Z7124 u71 71),Z3465,Z3465⟩⟩⟩,⟨⟨⟨(R (R Z322 u5 5) u8 8),Z3763,(R Z7401 u80 80),(R (R Z322 u5 5) u8 8)⟩,⟨(R u91 Z1389 91),Z4650,(R u91 Z1389 91),(R u91 Z1389 91)⟩,⟨(R u101 Z2310 101),Z5851,(R u101 Z2310 101),(R u101 Z2310 101)⟩,⟨Z2946,(R (R Z6747 u68 68) u71 71),Z2946,Z2946⟩⟩,⟨⟨Z669,Z4088,Z7555,Z669⟩,⟨Z1530,(R Z5014 u36 36),Z1530,Z1530⟩,⟨Z2435,(R Z6065 u70 70),Z2435,Z2435⟩,⟨Z3179,(R Z6883 u68 68),Z3179,Z3179⟩⟩,⟨⟨Z896,Z4280,Z7843,Z896⟩,⟨(R (R Z1735 u36 36) u38 38),(R Z5183 u120 120),(R (R Z1735 u36 36) u38 38),(R (R Z1735 u36 36) u38 38)⟩,⟨Z2616,Z6274,Z2616,Z2616⟩,⟨Z3291,(R Z7022 u70 70),Z3291,Z3291⟩⟩,⟨⟨Z1112,Z4484,Z1112,Z1112⟩,⟨(R u104 (R u72 Z2044 72) 104),Z5580,(R u104 (R u72 Z2044 72) 104),(R u104 (R u72 Z2044 72) 104)⟩,⟨(R Z2774 u38 38),Z6552,(R Z2774 u38 38),(R Z2774 u38 38)⟩,⟨Z3517,(R Z7144 u71 71),Z3517,Z3517⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p43652 ok43652)
