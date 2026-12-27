import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H1_R1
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
private def s32140 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3375481) (lf 57349) (lf 57349)) (node (lf 828759099802173576) (lf 98966515908636) (lf 828759099802173576) (lf 828759099802173576)) (node (lf 5436416009) (lf 13288529990) (lf 5436416009) (lf 5436416009)) (node (lf 70926083956785) (lf 129756331606096) (lf 70926083956785) (lf 70926083956785))) (node (node (lf 900812294652502148) (lf 774704907143184412) (lf 900812294652502148) (lf 900812294652502148)) (node (lf 62125695672361) (lf 139654620758136) (lf 62125695672361) (lf 62125695672361)) (node (lf 1080978823360118984) (lf 108860778528776) (lf 1080978823360118984) (lf 1080978823360118984)) (lf 16980598971)) (node (node (lf 7895918115861830975622) (lf 1144021519279570988) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 8120705081) (lf 8486403086197690269736) (lf 8120705081) (lf 8120705081)) (node (lf 12839366271999406669852) (lf 9445669791436188024844) (lf 12839366271999406669852) (lf 12839366271999406669852)) (lf 116061638510497148659695680)) (node (node (lf 14832607389) (lf 1117002671837872200) (lf 14832607389) (lf 14832607389)) (node (lf 9298023808193998979228) (lf 806221308240166920) (lf 9298023808193998979228) (lf 9298023808193998979228)) (node (lf 6912811049) (lf 8707800032884510294036) (lf 6912811049) (lf 6912811049)) (lf 3309867))) (node (node (node (lf 1204363) (lf 13087522846) (lf 1204363) (lf 1204363)) (node (lf 3288702989) (lf 131952670539816) (lf 3288702989) (lf 3288702989)) (node (lf 1679499) (lf 1112503470458011718) (lf 1679499) (lf 1679499)) (node (lf 2007251) (lf 9445732873716808532038) (lf 2007251) (lf 2007251))) (node (node (lf 1171471) (lf 86870747512862) (lf 1171471) (lf 1171471)) (node (lf 132504104607913) (lf 9150341751067296202780) (lf 132504104607913) (lf 132504104607913)) (node (lf 121510330785941) (lf 9445723832432693313544) (lf 121510330785941) (lf 121510330785941)) (lf 141304224768221)) (node (node (lf 101715094446217) (lf 98965375418420) (lf 101715094446217) (lf 101715094446217)) (node (lf 94905178124558541550665754) (lf 8855473075661373751336) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 69825498701855) (lf 8117261024846317568014) (lf 69825498701855) (lf 69825498701855)) (lf 3162371)) (node (node (lf 10671546511) (lf 117657073090646) (lf 10671546511) (lf 10671546511)) (node (lf 12819325087) (lf 846775145632071692) (lf 12819325087) (lf 12819325087)) (node (lf 1941739) (lf 129752707727386) (lf 1941739) (lf 1941739)) (lf 3178813))) (node (node (node (lf 10000375941) (lf 15301959780) (lf 10000375941) (lf 10000375941)) (node (lf 7315234829) (lf 105565196386356) (lf 7315234829) (lf 7315234829)) (node (lf 15906480269) (lf 999920071542030428) (lf 15906480269) (lf 15906480269)) (lf 16980582645)) (node (node (lf 7748434236364146507923) (lf 92368305651752) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 103916265447573) (lf 9371810766343270563868) (lf 103916265447573) (lf 103916265447573)) (node (lf 16711868617) (lf 6936669403027247153164) (lf 16711868617) (lf 16711868617)) (lf 9445872513900345131196)) (node (node (lf 120409073901723) (lf 1035930178205564986) (lf 120409073901723) (lf 120409073901723)) (node (lf 33539064438813) (lf 9150449846254446313516) (lf 33539064438813) (lf 33539064438813)) (node (lf 1585337444088922204) (lf 8191246159524894654478) (lf 1585337444088922204) (lf 1585337444088922204)) (lf 3178765)) (node (node (lf 12886196380) (lf 139647305891936) (lf 12886196380) (lf 12886196380)) (node (lf 12953575601) (lf 936847138313863182) (lf 12953575601) (lf 12953575601)) (node (lf 139104127590573) (lf 108863462883376) (lf 139104127590573) (lf 139104127590573)) (lf 3195211))) (node (node (node (lf 13356032135) (lf 864774700667502616) (lf 13356032135) (lf 13356032135)) (node (lf 4228243471) (lf 125357748158536) (lf 4228243471) (lf 4228243471)) (node (lf 1827023) (lf 8117233999950018412552) (lf 1827023) (lf 1827023)) (lf 2089207)) (node (node (lf 6641530511650192507012) (lf 864785695783780396) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 2023609) (lf 7895981169550786134046) (lf 2023609) (lf 2023609)) (node (lf 14967087323) (lf 8707709956493916209164) (lf 14967087323) (lf 14967087323)) (lf 70927023841345)) (node (node (lf 51131384569869) (lf 1080969473014235200) (lf 51131384569869) (lf 51131384569869)) (node (lf 139100906021037) (lf 1080966172667281466) (lf 139100906021037) (lf 139100906021037)) (node (lf 16376496357) (lf 7674638249566820237332) (lf 16376496357) (lf 16376496357)) (lf 3162395)) (node (node (lf 6912598055) (lf 1135033563021803622) (lf 6912598055) (lf 6912598055)) (node (lf 1859779) (lf 1112497969947000858) (lf 1859779) (lf 1859779)) (node (lf 1144046262452797646) (lf 122058407919676) (lf 1144046262452797646) (lf 1144046262452797646)) (lf 3162463)))) (node (node (node (node (lf 548871) (lf 3539321) (lf 548871) (lf 548871)) (node (lf 828759099802173576) (lf 125354795368476) (lf 828759099802173576) (lf 828759099802173576)) (node (lf 14027399305) (lf 13959618640) (lf 14027399305) (lf 14027399305)) (node (lf 17248952529) (lf 140752253354076) (lf 17248952529) (lf 17248952529))) (node (node (lf 1155085) (lf 85768349966364) (lf 1155085) (lf 1155085)) (node (lf 91882494649641645491191848) (lf 8855211858086892765208) (lf 91882494649641645491191848) (lf 91882494649641645491191848)) (node (lf 5839167571) (lf 129751499767816) (lf 5839167571) (lf 5839167571)) (lf 16846250171)) (node (node (lf 1261021641035644936) (lf 963865987097739310) (lf 1261021641035644936) (lf 1261021641035644936)) (node (lf 12416622761) (lf 9371846801737359360040) (lf 12416622761) (lf 12416622761)) (node (lf 139103053766813) (lf 9445732841830971326476) (lf 139103053766813) (lf 139103053766813)) (lf 141304358969585)) (node (node (lf 121508719730829) (lf 1144024269602144328) (lf 121508719730829) (lf 121508719730829)) (node (lf 8523358271) (lf 806241099449761800) (lf 8523358271) (lf 8523358271)) (node (lf 8121000009) (lf 96767358402586) (lf 8121000009) (lf 8121000009)) (lf 3211569))) (node (node (node (lf 1597587) (lf 13087637548) (lf 1597587) (lf 1597587)) (node (lf 892973) (lf 95669054717996) (lf 892973) (lf 892973)) (node (lf 1695883) (lf 1062958375723958342) (lf 1695883) (lf 1695883)) (node (lf 2056419) (lf 9445723872015111913552) (lf 2056419) (lf 2056419))) (node (node (lf 1216014783430770703) (lf 1144001176099864606) (lf 1216014783430770703) (lf 1216014783430770703)) (node (lf 1080969475564880044) (lf 7084324429206577840156) (lf 1080969475564880044) (lf 1080969475564880044)) (node (lf 1098999269653364884) (lf 6493893502061884063756) (lf 1098999269653364884) (lf 1098999269653364884)) (lf 139105067049149)) (node (node (lf 1515673) (lf 1035926879670681652) (lf 1515673) (lf 1515673)) (node (lf 1126004373065261234) (lf 9298275998224501112872) (lf 1126004373065261234) (lf 1126004373065261234)) (node (lf 140202699579551) (lf 7305703364793423233038) (lf 140202699579551) (lf 140202699579551)) (lf 3318163)) (node (node (lf 14966841503) (lf 1080981567642140758) (lf 14966841503) (lf 14966841503)) (node (lf 17114325151) (lf 936847138179645452) (lf 17114325151) (lf 17114325151)) (node (lf 2056427) (lf 8191246166121964421146) (lf 2056427) (lf 2056427)) (lf 3326269))) (node (node (node (lf 1543577607) (lf 16107266160) (lf 1543577607) (lf 1543577607)) (node (lf 130304007577741) (lf 105565599039546) (lf 130304007577741) (lf 130304007577741)) (node (lf 6376005711) (lf 7305541231908302716936) (lf 6376005711) (lf 6376005711)) (lf 16980549861)) (node (node (lf 29139004497941) (lf 1035935127954047016) (lf 29139004497941) (lf 29139004497941)) (node (lf 9002857885867424759956) (lf 8855401011470265925660) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 14295834777) (lf 8117261023746805940236) (lf 14295834777) (lf 14295834777)) (lf 9445872510601273245884)) (node (node (lf 8043618171440365453450) (lf 1135009370007896122) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 35738221977629) (lf 9371909854331165917228) (lf 35738221977629) (lf 35738221977629)) (node (lf 15772442787) (lf 8191291195521168441358) (lf 15772442787) (lf 15772442787)) (lf 3293453)) (node (node (lf 124256760676515) (lf 1080989264223535204) (lf 124256760676515) (lf 124256760676515)) (node (lf 12953559217) (lf 9932529684) (lf 12953559217) (lf 12953559217)) (node (lf 9298240007368015970476) (lf 129754184122416) (lf 9298240007368015970476) (lf 9298240007368015970476)) (lf 3211601))) (node (node (node (lf 9740061028098481635332) (lf 963853892469833752) (lf 9740061028098481635332) (lf 9740061028098481635332)) (node (lf 105015240155279) (lf 15435874400) (lf 105015240155279) (lf 105015240155279)) (node (lf 53331750412361) (lf 7305604282303086018568) (lf 53331750412361) (lf 53331750412361)) (lf 13872528070710259515448)) (node (node (lf 7822230220957683957892) (lf 107213927219244) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 1564823) (lf 6862963506918730334248) (lf 1564823) (lf 1564823)) (node (lf 14967070931) (lf 120955675049996) (lf 14967070931) (lf 14967070931)) (lf 70927023743041)) (node (node (lf 14832345243) (lf 1135014321366990912) (lf 14832345243) (lf 14832345243)) (node (lf 106115557073053) (lf 8855464086054305038408) (lf 106115557073053) (lf 106115557073053)) (node (lf 15504007335) (lf 108861583835156) (lf 15504007335) (lf 15504007335)) (lf 3293467)) (node (node (lf 15503532199) (lf 1135039056821846128) (lf 15503532199) (lf 15503532199)) (node (lf 98531217785703672605851654) (lf 1112518860668239898) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 1144046262184165550) (lf 8117459208518689669180) (lf 1144046262184165550) (lf 1144046262184165550)) (lf 3539297)))) (node (node (node (node (lf 1138821) (lf 3416479) (lf 1138821) (lf 1138821)) (node (lf 7181131823) (lf 94569274638376) (lf 7181131823) (lf 7181131823)) (node (lf 745539) (lf 16577708126) (lf 745539) (lf 745539)) (node (lf 141303419347121) (lf 8117504250012521594950) (lf 141303419347121) (lf 141303419347121))) (node (node (lf 1206988891270258692) (lf 1116999920441557020) (lf 1206988891270258692) (lf 1206988891270258692)) (node (lf 97318524526761) (lf 6641584557038233780252) (lf 97318524526761) (lf 97318524526761)) (node (lf 14430134419) (lf 8191246156226359771144) (lf 14430134419) (lf 14430134419)) (lf 68727732019293)) (node (node (lf 1261038683667202056) (lf 1116999921649516590) (lf 1261038683667202056) (lf 1261038683667202056)) (node (lf 12953526425) (lf 1026913080728879144) (lf 12953526425) (lf 12953526425)) (node (lf 995415378645057692) (lf 7305577264003856629774) (lf 995415378645057692) (lf 995415378645057692)) (lf 141304224751809)) (node (node (lf 52228882915343) (lf 1026937276360065108) (lf 52228882915343) (lf 52228882915343)) (node (lf 4228243487) (lf 1112497968739041288) (lf 4228243487) (lf 4228243487)) (node (lf 8121098281) (lf 8707655920994969059354) (lf 8121098281) (lf 8121098281)) (lf 3375413))) (node (node (node (lf 872488965) (lf 13087752250) (lf 872488965) (lf 872488965)) (node (lf 4094042157) (lf 109962706092076) (lf 4094042157) (lf 4094042157)) (node (lf 1794187) (lf 1112510068198965328) (lf 1794187) (lf 1794187)) (lf 1859763)) (node (node (lf 927837191354310794) (lf 810740301231980584) (lf 927837191354310794) (lf 927837191354310794)) (node (lf 483379) (lf 9297933718055750565916) (lf 483379) (lf 483379)) (node (lf 14430134471) (lf 8117206980551277395980) (lf 14430134471) (lf 14430134471)) (lf 141304224653533)) (node (node (lf 50031738740763) (lf 1135006071473012788) (lf 50031738740763) (lf 50031738740763)) (node (lf 1548349) (lf 7084360466799689891884) (lf 1548349) (lf 1548349)) (node (lf 1144036915530023070) (lf 108861181181966) (lf 1144036915530023070) (lf 1144036915530023070)) (lf 3514795)) (node (node (lf 8191210140077751713934) (lf 125357412614240) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 70922862567473) (lf 1153019920293822476) (lf 70922862567473) (lf 70922862567473)) (node (lf 13429788193594314408036) (lf 8191291202118238208026) (lf 13429788193594314408036) (lf 13429788193594314408036)) (lf 3440961))) (node (node (node (lf 9597689991) (lf 16644595832) (lf 9597689991) (lf 9597689991)) (node (lf 129754184654988) (lf 138550948364346) (lf 129754184654988) (lf 129754184654988)) (node (lf 6375989263) (lf 78074452492296) (lf 6375989263) (lf 6375989263)) (lf 16443547829)) (node (node (lf 46732801122309) (lf 1134999474403246120) (lf 46732801122309) (lf 46732801122309)) (node (lf 466967) (lf 8855464061865049227292) (lf 466967) (lf 466967)) (node (lf 136353804877976) (lf 7305703363693911605260) (lf 136353804877976) (lf 136353804877976)) (lf 17249067231)) (node (node (lf 33537051025429) (lf 954870336271843392) (lf 33537051025429) (lf 33537051025429)) (node (lf 33538661785629) (lf 8855464070661142249516) (lf 33538661785629) (lf 33538661785629)) (node (lf 7315693667) (lf 6936669407425293664276) (lf 7315693667) (lf 7315693667)) (lf 3244303)) (node (node (lf 6778429485) (lf 1135032459752079460) (lf 6778429485) (lf 6778429485)) (node (lf 17248559281) (lf 936847138716516372) (lf 17248559281) (lf 17248559281)) (node (lf 17114734827) (lf 8191246178216592326704) (lf 17114734827) (lf 17114734827)) (lf 3342673))) (node (node (node (lf 9740205152083657170950) (lf 1035911486507892760) (lf 9740205152083657170950) (lf 9740205152083657170950)) (node (lf 12819226767) (lf 17046683744) (lf 12819226767) (lf 12819226767)) (node (lf 1513262256791076936) (lf 8707556831907562078216) (lf 1513262256791076936) (lf 1513262256791076936)) (lf 1153058410315284664)) (node (node (lf 2080563219) (lf 1035922481624170540) (lf 2080563219) (lf 2080563219)) (node (lf 9076653869361316282518) (lf 9297933724652820332584) (lf 9076653869361316282518) (lf 9076653869361316282518)) (node (lf 16846119067) (lf 7674737324360576057356) (lf 16846119067) (lf 16846119067)) (lf 70926889590849)) (node (node (lf 103914386186381) (lf 954873085252239432) (lf 103914386186381) (lf 103914386186381)) (node (lf 139100905971885) (lf 9150666034429723279432) (lf 139100905971885) (lf 139100905971885)) (node (lf 8121016421) (lf 129752305074196) (lf 8121016421) (lf 8121016421)) (lf 3195173)) (node (node (lf 1384489) (lf 1135043458626453624) (lf 1384489) (lf 1384489)) (node (lf 8486466157489772093634) (lf 891811144321777712) (lf 8486466157489772093634) (lf 8486466157489772093634)) (node (lf 7584194641) (lf 8707800054874742849596) (lf 7584194641) (lf 7584194641)) (lf 3195245)))) (node (node (node (node (lf 1138823) (lf 13087473688) (lf 1138823) (lf 1138823)) (node (lf 163834346553388) (lf 116559507521576) (lf 163834346553388) (lf 163834346553388)) (node (lf 1695949) (lf 16577822828) (lf 1695949) (lf 1695949)) (node (lf 111830139851395718072385586) (lf 8191345269503022563398) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 918820095354028164) (lf 774706006654812190) (lf 918820095354028164) (lf 918820095354028164)) (node (lf 132504104607919) (lf 756690505747988508) (lf 132504104607919) (lf 132504104607919)) (node (lf 12544308438262509879316) (lf 8191291192222633558024) (lf 12544308438262509879316) (lf 12544308438262509879316)) (lf 68727329366109)) (node (node (lf 1253527) (lf 878307492533633076) (lf 1253527) (lf 1253527)) (node (lf 16711622809) (lf 1144006672785342504) (lf 16711622809) (lf 16711622809)) (node (lf 1135028616360984732) (lf 9445399576558056931342) (lf 1135028616360984732) (lf 1135028616360984732)) (lf 1157564759124410560)) (node (node (lf 10671579287) (lf 1135023663659057236) (lf 10671579287) (lf 10671579287)) (node (lf 12953575599) (lf 806222408020246540) (lf 12953575599) (lf 12953575599)) (node (lf 13282196226605658472488) (lf 108861986488346) (lf 13282196226605658472488) (lf 13282196226605658472488)) (lf 3424567))) (node (node (node (lf 106501) (lf 14228676692) (lf 106501) (lf 106501)) (node (lf 59927477755949) (lf 136350985551916) (lf 59927477755949) (lf 59927477755949)) (node (lf 15906513101) (lf 1062963873282097232) (lf 15906513101) (lf 15906513101)) (lf 8121131093)) (node (node (lf 10134659219) (lf 878307491728326696) (lf 10134659219) (lf 10134659219)) (node (lf 1466515) (lf 7084387479601361141788) (lf 1466515) (lf 1466515)) (node (lf 9076798001593970114710) (lf 6936642381429482881036) (lf 9076798001593970114710) (lf 9076798001593970114710)) (lf 139104664527037)) (node (node (lf 10404369013426366930962) (lf 900822189384204346) (lf 10404369013426366930962) (lf 10404369013426366930962)) (node (lf 68723839311931) (lf 7084387488397454164012) (lf 68723839311931) (lf 68723839311931)) (node (lf 70925010329693) (lf 129751902421006) (lf 70925010329693) (lf 70925010329693)) (lf 3211529)) (node (node (lf 12953297049) (lf 131954482479200) (lf 12953297049) (lf 12953297049)) (node (lf 11806492703664705601584) (lf 9529876494) (lf 11806492703664705601584) (lf 11806492703664705601584)) (node (lf 13429788193594314358828) (lf 8707863086577828479002) (lf 13429788193594314358828) (lf 13429788193594314358828)) (lf 3211591))) (node (node (node (lf 10134610055) (lf 17047249022) (lf 10134610055) (lf 10134610055)) (node (lf 1433647) (lf 136352327729216) (lf 1433647) (lf 1433647)) (node (lf 14027448463) (lf 5682263782215928414216) (lf 14027448463) (lf 14027448463)) (lf 1040503)) (node (node (lf 99516339658901) (lf 810742500255236140) (lf 99516339658901) (lf 99516339658901)) (node (lf 1515699) (lf 9298239962830412316700) (lf 1515699) (lf 1515699)) (node (lf 6376104027) (lf 8707655913298387664908) (lf 6376104027) (lf 6376104027)) (lf 9445881521099733975230)) (node (node (lf 51131384569883) (lf 1026926277485690944) (lf 51131384569883) (lf 51131384569883)) (node (lf 106115557187765) (lf 9372080991117006307372) (lf 106115557187765) (lf 106115557187765)) (node (lf 134156258156770) (lf 8191048004439824875540) (lf 134156258156770) (lf 134156258156770)) (lf 3408153)) (node (node (lf 1315106070263595012) (lf 1080990363735162982) (lf 1315106070263595012) (lf 1315106070263595012)) (node (lf 680003) (lf 12013748250) (lf 680003) (lf 680003)) (node (lf 17114734799) (lf 8191345257408394657840) (lf 17114734799) (lf 17114734799)) (lf 3195229))) (node (node (node (lf 900803497552822404) (lf 1135014318682636312) (lf 900803497552822404) (lf 900803497552822404)) (node (lf 35737416622125) (lf 138553766936676) (lf 35737416622125) (lf 35737416622125)) (node (lf 132505178595529) (lf 8117360100739585015816) (lf 132505178595529) (lf 132505178595529)) (lf 8523833403)) (node (node (lf 14429642899) (lf 1116999921515298860) (lf 14429642899) (lf 14429642899)) (node (lf 3825639449) (lf 7379535391378320605224) (lf 3825639449) (lf 3825639449)) (node (lf 53332555767837) (lf 9445624755439914237964) (lf 53332555767837) (lf 53332555767837)) (lf 70926621089889)) (node (node (lf 12684861589) (lf 1026930679290298440) (lf 12684861589) (lf 12684861589)) (node (lf 9298023808194401697964) (lf 9150621013826612281444) (lf 9298023808194401697964) (lf 9298023808194401697964)) (node (lf 7584145481) (lf 8707754996888236507156) (lf 7584145481) (lf 7584145481)) (lf 3162411)) (node (node (lf 335881) (lf 131951596797976) (lf 335881) (lf 335881)) (node (lf 1646665) (lf 891816092325429308) (lf 1646665) (lf 1646665)) (node (lf 62129722499121) (lf 129755660517446) (lf 62129722499121) (lf 62129722499121)) (lf 3342701))))) (node (node (node (node (node (lf 155653) (lf 3424633) (lf 155653) (lf 155653)) (node (lf 101166882300070) (lf 102265050841116) (lf 101166882300070) (lf 101166882300070)) (node (lf 14027399367) (lf 16577511494) (lf 14027399367) (lf 14027399367)) (node (lf 17248952557) (lf 140751448047696) (lf 17248952557) (lf 17248952557))) (node (node (lf 1155211) (lf 837755297094647836) (lf 1155211) (lf 1155211)) (node (lf 62126769446957) (lf 139654889193596) (lf 62126769446957) (lf 62126769446957)) (node (lf 131955422773452) (lf 114358336749576) (lf 131955422773452) (lf 131955422773452)) (lf 17114816747)) (node (node (lf 1253401) (lf 810743599766863918) (lf 1253401) (lf 1253401)) (node (lf 3825541145) (lf 8855337967672552390696) (lf 3825541145) (lf 3825541145)) (node (lf 12839492374438441861148) (lf 8191345237617185357836) (lf 12839492374438441861148) (lf 12839492374438441861148)) (lf 141304359002361)) (node (node (lf 103914386137229) (lf 1135017066589290568) (lf 103914386137229) (lf 103914386137229)) (node (lf 4362592315) (lf 806222407751811080) (lf 4362592315) (lf 4362592315)) (node (lf 8121098341) (lf 9445669795834234535956) (lf 8121098341) (lf 8121098341)) (lf 3326251))) (node (node (node (lf 1335435) (lf 11275427880) (lf 1335435) (lf 1335435)) (node (lf 7315267629) (lf 136350717116456) (lf 7315267629) (lf 7315267629)) (node (lf 1695939) (lf 990900781685899334) (lf 1695939) (lf 1695939)) (node (lf 2007219) (lf 9445795924111591833670) (lf 2007219) (lf 2007219))) (node (node (lf 1215997190170861574) (lf 1035914785042776094) (lf 1215997190170861574) (lf 1215997190170861574)) (node (lf 864788446912544936) (lf 9297915703657241051164) (lf 864788446912544936) (lf 864788446912544936)) (node (lf 16443482325) (lf 9445732839631948070920) (lf 16443482325) (lf 16443482325)) (lf 141304224768189)) (node (node (lf 10268876937) (lf 107214464090164) (lf 10268876937) (lf 10268876937)) (node (lf 105016045559963) (lf 9150620980841263448104) (lf 105016045559963) (lf 105016045559963)) (node (lf 69825364418591) (lf 8707556835206096961550) (lf 69825364418591) (lf 69825364418591)) (lf 3195139)) (node (node (lf 14966579351) (lf 1026938372113596502) (lf 14966579351) (lf 14966579351)) (node (lf 17114325179) (lf 12013633548) (lf 17114325179) (lf 17114325179)) (node (lf 15906726115) (lf 140747824168986) (lf 15906726115) (lf 15906726115)) (lf 3195197))) (node (node (node (lf 81373256810629) (lf 15301640259) (lf 81373256810629) (lf 81373256810629)) (node (lf 59927477723149) (lf 109963242962996) (lf 59927477723149) (lf 59927477723149)) (node (lf 1062970472298815628) (lf 1153042462899437660) (lf 1062970472298815628) (lf 1062970472298815628)) (lf 16712114405)) (node (node (lf 1220629) (lf 107213658783784) (lf 1220629) (lf 1220629)) (node (lf 134702859460757) (lf 8486403079600620503068) (lf 134702859460757) (lf 134702859460757)) (node (lf 14430052505) (lf 84671790792716) (lf 14430052505) (lf 14430052505)) (lf 9445872513900345000124)) (node (node (lf 6862900449933387776138) (lf 1080966174479351866) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 68723570860077) (lf 9298023798844391161900) (lf 68723570860077) (lf 68723570860077)) (node (lf 1585337444088922192) (lf 8707754993589701623822) (lf 1585337444088922192) (lf 1585337444088922192)) (lf 3195149)) (node (node (lf 12886196376) (lf 139651063988320) (lf 12886196376) (lf 12886196376)) (node (lf 17248559295) (lf 990890333842407438) (lf 17248559295) (lf 17248559295)) (node (lf 9298240007368016167116) (lf 114361021104176) (lf 9298240007368016167116) (lf 9298240007368016167116)) (lf 3293515))) (node (node (node (lf 1122313) (lf 900803497686532120) (lf 1122313) (lf 1122313)) (node (lf 11142112670088899641358) (lf 131954818023496) (lf 11142112670088899641358) (lf 11142112670088899641358)) (node (lf 14966972559) (lf 8191020976244990836744) (lf 14966972559) (lf 14966972559)) (lf 2023655)) (node (node (lf 7822122132367603810436) (lf 878307491996762156) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 1564851) (lf 774706003769131038) (lf 1564851) (lf 1564851)) (node (lf 14832853203) (lf 9445579719443640451084) (lf 14832853203) (lf 14832853203)) (lf 70927023808625)) (node (node (lf 10537361557) (lf 1080971125838446656) (lf 10537361557) (lf 10537361557)) (node (lf 139100906021021) (lf 1144019866924875840) (lf 139100906021021) (lf 139100906021021)) (node (lf 1892455) (lf 103364025614356) (lf 1892455) (lf 1892455)) (lf 3195163)) (node (node (lf 11342766243) (lf 1144040758518464614) (lf 11342766243) (lf 11342766243)) (node (lf 1630279) (lf 936847139119169562) (lf 1630279) (lf 1630279)) (node (lf 1144046262452797614) (lf 129754989428796) (lf 1144046262452797614) (lf 1144046262452797614)) (lf 3318163)))) (node (node (node (node (lf 548883) (lf 3187075) (lf 548883) (lf 548883)) (node (lf 101166882300040) (lf 131951865233436) (lf 101166882300040) (lf 101166882300040)) (node (lf 114362699792520) (lf 16577593424) (lf 114362699792520) (lf 114362699792520)) (node (lf 17248952497) (lf 129757271130206) (lf 17248952497) (lf 17248952497))) (node (node (lf 147336437276676) (lf 107212853477404) (lf 147336437276676) (lf 147336437276676)) (node (lf 11216124826914795126824) (lf 9298239960631389061144) (lf 11216124826914795126824) (lf 11216124826914795126824)) (node (lf 14430150867) (lf 140746616209416) (lf 14430150867) (lf 14430150867)) (lf 16846119099)) (node (node (lf 1261038683667218452) (lf 95666840535086) (lf 1261038683667218452) (lf 1261038683667218452)) (node (lf 12416622745) (lf 954855486422417448) (lf 12416622745) (lf 12416622745)) (node (lf 139103053717661) (lf 5682263785514463297550) (lf 139103053717661) (lf 139103053717661)) (lf 141304358969537)) (node (node (lf 8117414155484147122316) (lf 963886877818667092) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 4228341807) (lf 12013600776) (lf 4228341807) (lf 4228341807)) (node (lf 8120999977) (lf 7305703371390492999706) (lf 8120999977) (lf 8120999977)) (lf 3244337))) (node (node (node (lf 1597603) (lf 13087653934) (lf 1597603) (lf 1597603)) (node (lf 4094009357) (lf 98967589650476) (lf 4094009357) (lf 4094009357)) (node (lf 1794243) (lf 1112518863621029958) (lf 1794243) (lf 1794243)) (node (lf 2056403) (lf 8707863116264642429008) (lf 2056403) (lf 2056403))) (node (node (lf 9961593105864873598982) (lf 774711504212951080) (lf 9961593105864873598982) (lf 9961593105864873598982)) (node (lf 1080969475564880040) (lf 7895981168451274506268) (lf 1080969475564880040) (lf 1080969475564880040)) (node (lf 1761367) (lf 78074720927756) (lf 1761367) (lf 1761367)) (lf 141304224719085)) (node (node (lf 1269787) (lf 1080962875944468532) (lf 1269787) (lf 1269787)) (node (lf 9224227824150620029082) (lf 9372062974519473537064) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 1144036915530088654) (lf 7674638246268285353998) (lf 1144036915530088654) (lf 1144036915530088654)) (lf 3326211)) (node (node (lf 122606218076303) (lf 1135024763170685014) (lf 122606218076303) (lf 122606218076303)) (node (lf 1581121) (lf 990890333708189708) (lf 1581121) (lf 1581121)) (node (lf 1941613) (lf 8707755000186771390490) (lf 1941613) (lf 1941613)) (lf 3350935))) (node (node (node (lf 2617319431) (lf 16107044931) (lf 2617319431) (lf 2617319431)) (node (lf 130304812884109) (lf 12483035194) (lf 130304812884109) (lf 130304812884109)) (node (lf 5436465167) (lf 7674476113383164837896) (lf 5436465167) (lf 5436465167)) (lf 16980549845)) (node (node (lf 46730922074117) (lf 1080956278874701864) (lf 46730922074117) (lf 46730922074117)) (node (lf 1098979476296319124) (lf 1080949679992864796) (lf 1098979476296319124) (lf 1098979476296319124)) (node (lf 16711852185) (lf 8191048000041778364428) (lf 16711852185) (lf 16711852185)) (lf 2089087)) (node (node (lf 8043618172539877081226) (lf 1144016569262653498) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 68723839311925) (lf 1080958476085887020) (lf 68723839311925) (lf 68723839311925)) (node (lf 8634112179769926238370) (lf 8707800029585975410702) (lf 8634112179769926238370) (lf 8634112179769926238370)) (lf 3326221)) (node (node (lf 3557138473) (lf 1080989262411497539) (lf 3557138473) (lf 3557138473)) (node (lf 17248559293) (lf 12013699092) (lf 17248559293) (lf 17248559293)) (node (lf 9298226494919463764140) (lf 140749300564016) (lf 9298226494919463764140) (lf 9298226494919463764140)) (lf 3244369))) (node (node (node (lf 9740205143286557491204) (lf 83572212629528) (lf 9740205143286557491204) (lf 9740205143286557491204)) (node (lf 12819243183) (lf 16107044960) (lf 12819243183) (lf 12819243183)) (node (lf 62128917192783) (lf 7674539163777948139528) (lf 62128917192783) (lf 62128917192783)) (lf 17249018101)) (node (node (lf 7822230220957885309060) (lf 1026915282369413164) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 2023615) (lf 7084324435803647606824) (lf 2023615) (lf 2023615)) (node (lf 16846151899) (lf 122055186694156) (lf 16846151899) (lf 16846151899)) (lf 70927023611969)) (node (node (lf 86322065875085) (lf 1144019867797536832) (lf 86322065875085) (lf 86322065875085)) (node (lf 139101174472877) (lf 9150611991234194735176) (lf 139101174472877) (lf 139101174472877)) (node (lf 15503777959) (lf 114359142055956) (lf 15503777959) (lf 15503777959)) (lf 3326235)) (node (node (lf 15503515811) (lf 1135039060579942512) (lf 15503515811) (lf 15503515811)) (node (lf 98531217821735768159698950) (lf 846775148047990832) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 1144042963649282222) (lf 8191246184813662093372) (lf 1144042963649282222) (lf 1144042963649282222)) (lf 3539303)))) (node (node (node (node (lf 1204357) (lf 3359103) (lf 1204357) (lf 1204357)) (node (lf 163831125229612) (lf 98967321215016) (lf 163831125229612) (lf 163831125229612)) (node (lf 876611) (lf 15838576691) (lf 876611) (lf 876611)) (node (lf 132507057660081) (lf 8191291226307494019142) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 95118293049477) (lf 1135014318951071772) (lf 95118293049477) (lf 95118293049477)) (node (lf 106114751783085) (lf 6862945485923151052828) (lf 106114751783085) (lf 106114751783085)) (node (lf 14698569875) (lf 8707754990291166740488) (lf 14698569875) (lf 14698569875)) (lf 70926889492573)) (node (node (lf 10268893333) (lf 1135002772938129454) (lf 10268893333) (lf 10268893333)) (node (lf 16711688377) (lf 1080956277062631464) (lf 16711688377) (lf 16711688377)) (node (lf 1135028616763703452) (lf 7674512145478718750734) (lf 1135028616763703452) (lf 1135028616763703452)) (lf 141304224686273)) (node (node (lf 52231030431771) (lf 1035944471856726100) (lf 52231030431771) (lf 52231030431771)) (node (lf 8523341871) (lf 936847137911209992) (lf 8523341871) (lf 8523341871)) (node (lf 7583899689) (lf 103364428267546) (lf 7583899689) (lf 7583899689)) (lf 3391797))) (node (node (node (lf 1409359877) (lf 13087801408) (lf 1409359877) (lf 1409359877)) (node (lf 3288702989) (lf 11543511084) (lf 3288702989) (lf 3288702989)) (node (lf 1925259) (lf 999913472794427443) (lf 1925259) (lf 1925259)) (lf 9224480056518695862450)) (node (node (lf 7600842271574514024582) (lf 878300894658461736) (lf 7600842271574514024582) (lf 7600842271574514024582)) (node (lf 1482931) (lf 6862999529118679597084) (lf 1482931) (lf 1482931)) (node (lf 14967038151) (lf 8190993956846249820172) (lf 14967038151) (lf 14967038151)) (lf 141304224653501)) (node (node (lf 50031738707987) (lf 1135014320561684532) (lf 50031738707987) (lf 50031738707987)) (node (lf 35738222026805) (lf 8412526040109193527340) (lf 35738222026805) (lf 35738222026805)) (node (lf 1144036915261587614) (lf 114358739402766) (lf 1144036915261587614) (lf 1144036915261587614)) (lf 3547567)) (node (node (lf 10671595673) (lf 126453166162016) (lf 10671595673) (lf 10671595673)) (node (lf 11806208975238779568176) (lf 806229005224329230) (lf 11806208975238779568176) (lf 11806208975238779568176)) (node (lf 13429734148749317144620) (lf 8707800036183045177370) (lf 13429734148749317144620) (lf 13429734148749317144620)) (lf 3522881))) (node (node (node (lf 10134560903) (lf 16912572540) (lf 10134560903) (lf 10134560903)) (node (lf 1062952877965025420) (lf 12885688384) (lf 1062952877965025420) (lf 1062952877965025420)) (node (lf 14027448519) (lf 7305550239107557474312) (lf 14027448519) (lf 14027448519)) (lf 16443416757)) (node (node (lf 83417800140907063963435012) (lf 1135014319756378152) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 417815) (lf 8855473069064303984668) (lf 417815) (lf 417815)) (node (lf 136353804779672) (lf 7674638245168773726220) (lf 136353804779672) (lf 136353804779672)) (lf 17249067199)) (node (node (lf 51129237069845) (lf 963875882702389312) (lf 51129237069845) (lf 51129237069845)) (node (lf 95507501207548606221221916) (lf 9298239971626505338924) (lf 95507501207548606221221916) (lf 95507501207548606221221916)) (node (lf 893029) (lf 84672327663636) (lf 893029) (lf 893029)) (lf 3326223)) (node (node (lf 1315079681447624708) (lf 1135032463510175844) (lf 1315079681447624708) (lf 1315079681447624708)) (node (lf 9445602264933595545776) (lf 1153019920830693396) (lf 9445602264933595545776) (lf 9445602264933595545776)) (node (lf 16175161519) (lf 8117504237917893689392) (lf 16175161519) (lf 16175161519)) (lf 3391829))) (node (node (node (lf 9740205152083657170948) (lf 1080947482781679640) (lf 9740205152083657170948) (lf 9740205152083657170948)) (node (lf 855780697969049742) (lf 126459138850916) (lf 855780697969049742) (lf 855780697969049742)) (node (lf 1513271052884099144) (lf 96766150443016) (lf 1513271052884099144) (lf 1513271052884099144)) (lf 2056315)) (node (node (lf 5838725143) (lf 1035935128222482476) (lf 5838725143) (lf 5838725143)) (node (lf 1515577) (lf 8412499016312405999656) (lf 1515577) (lf 1515577)) (node (lf 9224371956933029675162) (lf 8117459182130410602508) (lf 9224371956933029675162) (lf 9224371956933029675162)) (lf 70926889525345)) (node (node (lf 121506572230797) (lf 963880280748900424) (lf 121506572230797) (lf 121506572230797)) (node (lf 139100905971869) (lf 1080989262411497568) (lf 139100905971869) (lf 139100905971869)) (node (lf 6913040457) (lf 140747421515796) (lf 6913040457) (lf 6913040457)) (lf 3227941)) (node (node (lf 26940786663433) (lf 1144050657881211000) (lf 26940786663433) (lf 26940786663433)) (node (lf 7896134315035445444742) (lf 936847140595564592) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 7584194609) (lf 114362497499206) (lf 7584194609) (lf 7584194609)) (lf 3244397)))) (node (node (node (node (lf 1204359) (lf 10470121500) (lf 1204359) (lf 1204359)) (node (lf 1417261) (lf 11275075624) (lf 1417261) (lf 1417261)) (node (lf 1679555) (lf 17181335680) (lf 1679555) (lf 1679555)) (node (lf 2023669) (lf 8707854103567829532742) (lf 2023669) (lf 2023669))) (node (node (lf 918828891447050372) (lf 810734803673841694) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 106114751766697) (lf 8412471988117571960860) (lf 106114751766697) (lf 106114751766697)) (node (lf 1531287650685304852) (lf 8707800026287440527368) (lf 1531287650685304852) (lf 1531287650685304852)) (lf 68726792364093)) (node (node (lf 10268876937) (lf 900818890849321012) (lf 10268876937) (lf 10268876937)) (node (lf 9150449853405299277976) (lf 8486529186987256873000) (lf 9150449853405299277976) (lf 9150449853405299277976)) (node (lf 1826911) (lf 84671925010446) (lf 1826911) (lf 1826911)) (lf 1157564759124345024)) (node (node (lf 10671579279) (lf 1135023667417153620) (lf 10671579279) (lf 10671579279)) (node (lf 12953575583) (lf 806229005090111500) (lf 12953575583) (lf 12953575583)) (node (lf 13282196226605524254760) (lf 114359544709146) (lf 13282196226605524254760) (lf 13282196226605524254760)) (lf 3522871))) (node (node (node (lf 172037) (lf 14362894422) (lf 172037) (lf 172037)) (node (lf 59926672416781) (lf 138550008840236) (lf 59926672416781) (lf 59926672416781)) (node (lf 14027432077) (lf 1062963869255565392) (lf 14027432077) (lf 14027432077)) (lf 8121131061)) (node (node (lf 10403094675) (lf 900827139132686376) (lf 10403094675) (lf 10403094675)) (node (lf 1482805) (lf 864776896805077020) (lf 1482805) (lf 1482805)) (node (lf 14430150857) (lf 81373255860236) (lf 14430150857) (lf 14430150857)) (lf 139104664395965)) (node (node (lf 102815008792731) (lf 954865384912748602) (lf 102815008792731) (lf 102815008792731)) (node (lf 33539064504365) (lf 8855274919476792344620) (lf 33539064504365) (lf 33539064504365)) (node (lf 70925010329681) (lf 140747018862606) (lf 70925010329681) (lf 70925010329681)) (lf 3227913)) (node (node (lf 105563720745112) (lf 136352529055840) (lf 105563720745112) (lf 105563720745112)) (node (lf 11806492703664705568816) (lf 12013649934) (lf 11806492703664705568816) (lf 11806492703664705568816)) (node (lf 139104396091621) (lf 9445732849527552720922) (lf 139104396091621) (lf 139104396091621)) (lf 3227975))) (node (node (node (lf 11208351879) (lf 878294296514854936) (lf 11208351879) (lf 11208351879)) (node (lf 4228259887) (lf 138551351017536) (lf 4228259887) (lf 4228259887)) (node (lf 14966972615) (lf 81372987424776) (lf 14966972615) (lf 14966972615)) (lf 974951)) (node (node (lf 117108525703317) (lf 878300894926897196) (lf 117108525703317) (lf 117108525703317)) (node (lf 1564857) (lf 9372026939125384740892) (lf 1564857) (lf 1564857)) (node (lf 6241869907) (lf 103363488743436) (lf 6241869907) (lf 6241869907)) (lf 2105473)) (node (node (lf 33537050976269) (lf 1026927930309902400) (lf 33537050976269) (lf 33537050976269)) (node (lf 106115557187757) (lf 7084387492795500675124) (lf 106115557187757) (lf 106115557187757)) (node (lf 15839568098) (lf 8707556838504631844884) (lf 15839568098) (lf 15839568098)) (lf 3424537)) (node (node (lf 10773348927599370633220) (lf 1080990367493259366) (lf 10773348927599370633220) (lf 10773348927599370633220)) (node (lf 811075) (lf 10335739930) (lf 811075) (lf 811075)) (node (lf 17114734767) (lf 108864268189756) (lf 17114734767) (lf 17114734767)) (lf 3277149))) (node (node (node (lf 900812293645844612) (lf 1143997877564981272) (lf 900812293645844612) (lf 900812293645844612)) (node (lf 35737416622121) (lf 136355548954736) (lf 35737416622121) (lf 35737416622121)) (node (lf 132505178579145) (lf 8191147077034557440008) (lf 132505178579145) (lf 132505178579145)) (lf 17114833147)) (node (node (lf 10671546503) (lf 1135001673426501676) (lf 10671546503) (lf 10671546503)) (node (lf 8120639541) (lf 7379562412976084877352) (lf 8120639541) (lf 8120639541)) (node (lf 68725987057693) (lf 8117504218126684389388) (lf 68725987057693) (lf 68725987057693)) (lf 70926621089857)) (node (node (lf 14832345237) (lf 1035937874786959432) (lf 14832345237) (lf 14832345237)) (node (lf 9298023808194401697948) (lf 9150666049822886068324) (lf 9298023808194401697948) (lf 9298023808194401697948)) (node (lf 7584145449) (lf 9445624759837960749076) (lf 7584145449) (lf 7584145449)) (lf 3195179)) (node (node (lf 3288670217) (lf 92369446043676) (lf 3288670217) (lf 3288670217)) (node (lf 5436416071) (lf 1112497972228702268) (lf 5436416071) (lf 5436416071)) (node (lf 8657969233) (lf 140750776959046) (lf 8657969233) (lf 8657969233)) (lf 3285391))))) (node (node (node (node (node (lf 548869) (lf 3449251) (lf 548869) (lf 548869)) (node (lf 96768366002312) (lf 109961632350236) (lf 96768366002312) (lf 96768366002312)) (node (lf 114912455614601) (lf 13959299123) (lf 114912455614601) (lf 114912455614601)) (node (lf 16175177937) (lf 122060555403356) (lf 16175177937) (lf 16175177937))) (node (node (lf 1171595) (lf 864776894858919964) (lf 1171595) (lf 1171595)) (node (lf 62126769446953) (lf 6346382606463792283672) (lf 62126769446953) (lf 62126769446953)) (node (lf 131955422773448) (lf 120955406614536) (lf 131955422773448) (lf 131955422773448)) (lf 17114816731)) (node (node (lf 13745439023113) (lf 900815592314437678) (lf 13745439023113) (lf 13745439023113)) (node (lf 8120639513) (lf 9150485872852442087464) (lf 8120639513) (lf 8120639513)) (node (lf 12839492372788973043740) (lf 8707854071681992327180) (lf 12839492372788973043740) (lf 12839492372788973043740)) (lf 141304359002353)) (node (node (lf 121506572181645) (lf 1135017070347386952) (lf 121506572181645) (lf 121506572181645)) (node (lf 4362592303) (lf 666607519627640840) (lf 4362592303) (lf 4362592303)) (node (lf 7584129097) (lf 9445732846229017837588) (lf 7584129097) (lf 7584129097)) (lf 3440943))) (node (node (node (lf 1597579) (lf 13087604776) (lf 1597579) (lf 1597579)) (node (lf 499757) (lf 138549740404776) (lf 499757) (lf 499757)) (node (lf 1794255) (lf 1112510067527876678) (lf 1794255) (lf 1794255)) (node (lf 2056439) (lf 8191345275000580702288) (lf 2056439) (lf 2056439))) (node (node (lf 1216014782356905990) (lf 1080950781316562974) (lf 1216014782356905990) (lf 1216014782356905990)) (node (lf 8855301943827497320616) (lf 6641602571436743295004) (lf 8855301943827497320616) (lf 8855301943827497320616)) (node (lf 14832803989) (lf 5460875833932270125068) (lf 14832803989) (lf 14832803989)) (lf 139105067180253)) (node (node (lf 12416393353) (lf 1026919680415924276) (lf 12416393353) (lf 12416393353)) (node (lf 138001394393243) (lf 9150666016837537234984) (lf 138001394393243) (lf 138001394393243)) (node (lf 105785658228184424664186958) (lf 9445426598155821203470) (lf 105785658228184424664186958) (lf 105785658228184424664186958)) (lf 3227907)) (node (node (lf 12819095695) (lf 1026938375871692886) (lf 12819095695) (lf 12819095695)) (node (lf 12819226783) (lf 16577036300) (lf 12819226783) (lf 12819226783)) (node (lf 16846266603) (lf 7674737332057157451802) (lf 16846266603) (lf 16846266603)) (lf 3277117))) (node (node (node (lf 1105927) (lf 15302418532) (lf 1105927) (lf 1105927)) (node (lf 103915728511117) (lf 125356405981236) (lf 103915728511117) (lf 103915728511117)) (node (lf 1695823) (lf 6493884492663606050824) (lf 1695823) (lf 1695823)) (lf 16712114389)) (node (node (lf 29138736029715) (lf 1026913083346157608) (lf 29138736029715) (lf 29138736029715)) (node (lf 846777897163571348) (lf 9150485866255372320796) (lf 846777897163571348) (lf 846777897163571348)) (node (lf 16711868569) (lf 7305604284502109274124) (lf 16711868569) (lf 16711868569)) (lf 9445872513899808129212)) (node (node (lf 8043492070650799079562) (lf 1080971125435793466) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 68723570860061) (lf 9371810775139363586092) (lf 68723570860061) (lf 68723570860061)) (node (lf 15504023779) (lf 9445624756539425865742) (lf 15504023779) (lf 15504023779)) (lf 3244301)) (node (node (lf 12886179992) (lf 1035953267949748324) (lf 12886179992) (lf 12886179992)) (node (lf 12953559225) (lf 1062947927880466446) (lf 12953559225) (lf 12953559225)) (node (lf 9298240007368016167084) (lf 120958090969136) (lf 9298240007368016167084) (lf 9298240007368016167084)) (lf 3342667))) (node (node (node (lf 22541666164743) (lf 900827138058944536) (lf 22541666164743) (lf 22541666164743)) (node (lf 97318524477583) (lf 131955623329876) (lf 97318524477583) (lf 97318524477583)) (node (lf 1695887) (lf 6493947543058389352456) (lf 1695887) (lf 1695887)) (lf 2023639)) (node (node (lf 7822230220957885309074) (lf 954857688331354156) (lf 7822230220957885309074) (lf 7822230220957885309074)) (node (lf 1466535) (lf 9371720695450234617886) (lf 1466535) (lf 1466535)) (node (lf 16846135515) (lf 108861046964236) (lf 16846135515) (lf 16846135515)) (lf 70927023808609)) (node (node (lf 10537361549) (lf 1116999922857476160) (lf 10537361549) (lf 10537361549)) (node (lf 106115557138605) (lf 9298239982621621616704) (lf 106115557138605) (lf 106115557138605)) (node (lf 13208400238163494748198) (lf 7305757411287486660628) (lf 13208400238163494748198) (lf 13208400238163494748198)) (lf 3244315)) (node (node (lf 11745435815) (lf 1144040762276560998) (lf 11745435815) (lf 11745435815)) (node (lf 56630687899719) (lf 999897533902471194) (lf 56630687899719) (lf 56630687899719)) (node (lf 1080992568866095278) (lf 140750105870396) (lf 1080992568866095278) (lf 1080992568866095278)) (lf 3342687)))) (node (node (node (node (lf 1161964988953313284) (lf 3219847) (lf 1161964988953313284) (lf 1161964988953313284)) (node (lf 3959808045) (lf 139648446742556) (lf 3959808045) (lf 3959808045)) (node (lf 745551) (lf 14765416540) (lf 745551) (lf 745551)) (node (lf 16174948529) (lf 140752387571806) (lf 16174948529) (lf 16174948529))) (node (node (lf 147337511018500) (lf 1026927927893983260) (lf 147337511018500) (lf 147337511018500)) (node (lf 11216124835161333678124) (lf 6346391615862070296604) (lf 11216124835161333678124) (lf 11216124835161333678124)) (node (lf 14698586323) (lf 7674737322161552801800) (lf 14698586323) (lf 14698586323)) (lf 9372081034554964132026)) (node (node (lf 10330428896601853558792) (lf 1035923581135798318) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 16711622837) (lf 8855392010868080934952) (lf 16711622837) (lf 16711622837)) (node (lf 139103053652125) (lf 6936642382528994508814) (lf 139103053652125) (lf 139103053652125)) (lf 141304358904001)) (node (node (lf 1302559) (lf 116557561462868) (lf 1302559) (lf 1302559)) (node (lf 4228341791) (lf 16577003528) (lf 4228341791) (lf 4228341791)) (node (lf 6778593321) (lf 7674638252865355120666) (lf 6778593321) (lf 6778593321)) (lf 3309873))) (node (node (node (lf 7158066364012550996100) (lf 13087703092) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 7315365933) (lf 102266124582956) (lf 7315365933) (lf 7315365933)) (node (lf 1925315) (lf 1153030368271532102) (lf 1925315) (lf 1925315)) (node (lf 2056371) (lf 9445795929609149972560) (lf 2056371) (lf 2056371))) (node (node (lf 927828394254614662) (lf 878296496611885096) (lf 927828394254614662) (lf 927828394254614662)) (node (lf 1080969475564863656) (lf 774704904257503260) (lf 1080969475564863656) (lf 1080969475564863656)) (node (lf 12618104422856248672278) (lf 7305550241306580729868) (lf 12618104422856248672278) (lf 12618104422856248672278)) (lf 141304224719069)) (node (node (lf 32437673631771) (lf 1080971125033140276) (lf 32437673631771) (lf 32437673631771)) (node (lf 1126003273486450842) (lf 9372080988917983051816) (lf 1126003273486450842) (lf 1126003273486450842)) (node (lf 1004422578034032798) (lf 103363622961166) (lf 1004422578034032798) (lf 1004422578034032798)) (lf 3416479)) (node (node (lf 122606218043535) (lf 1144031962425442390) (lf 122606218043535) (lf 122606218043535)) (node (lf 35738356260913) (lf 999897532962947084) (lf 35738356260913) (lf 35738356260913)) (node (lf 62129722662957) (lf 9445624763136495632410) (lf 62129722662957) (lf 62129722662957)) (lf 3375425))) (node (node (node (lf 4764803079) (lf 16107724912) (lf 4764803079) (lf 4764803079)) (node (lf 103365905588364) (lf 125356808634426) (lf 103365905588364) (lf 103365905588364)) (node (lf 6375989319) (lf 8190984947447971807240) (lf 6375989319) (lf 6375989319)) (lf 16980549813)) (node (node (lf 46732801155093) (lf 1080971124227833896) (lf 46732801155093) (lf 46732801155093)) (node (lf 1098981675319574676) (lf 1116978477548699676) (lf 1098981675319574676) (lf 1098981675319574676)) (node (lf 16711753881) (lf 6936768482219049484300) (lf 16711753881) (lf 16711753881)) (lf 14093889002893577470014)) (node (node (lf 1286173) (lf 900825487919087680) (lf 1286173) (lf 1286173)) (node (lf 35738221912093) (lf 1135001672419639340) (lf 35738221912093) (lf 35738221912093)) (node (lf 1876069) (lf 9445669792535699652622) (lf 1876069) (lf 1876069)) (lf 3162383)) (node (node (lf 6778363945) (lf 1080989267981631588) (lf 6778363945) (lf 6778363945)) (node (lf 12953526449) (lf 9933086740) (lf 12953526449) (lf 12953526449)) (node (lf 9298240007367613317292) (lf 7674737344151785357360) (lf 9298240007367613317292) (lf 9298240007367613317292)) (lf 3260753))) (node (node (node (lf 9740205152082650513412) (lf 1026904287253135384) (lf 9740205152082650513412) (lf 9740205152082650513412)) (node (lf 11879702671) (lf 16643981408) (lf 11879702671) (lf 11879702671)) (node (lf 62128917192777) (lf 8117261021547782684680) (lf 62128917192777) (lf 62128917192777)) (lf 16712114361)) (node (node (lf 2080579607) (lf 1026915279751897132) (lf 2080579607) (lf 2080579607)) (node (lf 1368215) (lf 8412490009113151242280) (lf 1368215) (lf 1368215)) (node (lf 14967070875) (lf 129751768203276) (lf 14967070875) (lf 14967070875)) (lf 70926889590897)) (node (node (lf 103914386186389) (lf 1144021520621748288) (lf 103914386186389) (lf 103914386186389)) (node (lf 139101174472861) (lf 8855473093253559795784) (lf 139101174472861) (lf 139101174472861)) (node (lf 1108012517094375590) (lf 120956211920916) (lf 1108012517094375590) (lf 1108012517094375590)) (lf 3440927)) (node (node (lf 15503581351) (lf 1144046256076603504) (lf 15503581351) (lf 15503581351)) (node (lf 127008023060679) (lf 12013928496) (lf 127008023060679) (lf 127008023060679)) (node (lf 1974385) (lf 8707755018878469062716) (lf 1974385) (lf 1974385)) (lf 3309929)))) (node (node (node (node (lf 1335429) (lf 3383707) (lf 1335429) (lf 1335429)) (node (lf 163834346455084) (lf 102265856147496) (lf 163834346455084) (lf 163834346455084)) (node (lf 876635) (lf 15839158380) (lf 876635) (lf 876635)) (node (lf 141303419117745) (lf 8707800060372300988486) (lf 141303419117745) (lf 141303419117745))) (node (node (lf 112711552966797) (lf 1144000076588236828) (lf 112711552966797) (lf 112711552966797)) (node (lf 106114751783081) (lf 7379454319987958022172) (lf 106114751783081) (lf 106114751783081)) (node (lf 8043744303020015894674) (lf 9445624753240890982408) (lf 8043744303020015894674) (lf 8043744303020015894674)) (lf 70926889492541)) (node (node (lf 84122774184073) (lf 837768496066019380) (lf 84122774184073) (lf 84122774184073)) (node (lf 12416524441) (lf 1116985074618466344) (lf 12416524441) (lf 12416524441)) (node (lf 1135028616763637916) (lf 8117234003248553295886) (lf 1135028616763637916) (lf 1135028616763637916)) (lf 141303956250817)) (node (node (lf 52228882882575) (lf 1080980468130512980) (lf 52228882882575) (lf 52228882882575)) (node (lf 8523341855) (lf 999897532694511624) (lf 8523341855) (lf 8523341855)) (node (lf 8120770601) (lf 7305757414586021543962) (lf 8120770601) (lf 8120770601)) (lf 3506485))) (node (node (node (lf 73733) (lf 13422911560) (lf 73733) (lf 73733)) (node (lf 7315267629) (lf 125355869110316) (lf 7315267629) (lf 7315267629)) (node (lf 8634058124478226382986) (lf 999913474472263760) (lf 8634058124478226382986) (lf 8634058124478226382986)) (lf 2007157)) (node (node (lf 1204243) (lf 837761898996252712) (lf 1204243) (lf 1204243)) (node (lf 1532083) (lf 7084360458003596869660) (lf 1532083) (lf 1532083)) (node (lf 14967038103) (lf 9445372553860781031436) (lf 14967038103) (lf 14967038103)) (lf 141304224522429)) (node (node (lf 10404368998033204142098) (lf 1144013270727770164) (lf 10404368998033204142098) (lf 10404368998033204142098)) (node (lf 35738222026797) (lf 8855247897879028072492) (lf 35738222026797) (lf 35738222026797)) (node (lf 9371950412022486253726) (lf 120955809267726) (lf 9371950412022486253726) (lf 9371950412022486253726)) (lf 3383707)) (node (node (lf 12953313437) (lf 126456924258400) (lf 12953313437) (lf 12953313437)) (node (lf 96718788228421268288241712) (lf 1112485874513608718) (lf 96718788228421268288241712) (lf 96718788228421268288241712)) (node (lf 13429788193594314407980) (lf 9445669799132769419290) (lf 13429788193594314407980) (lf 13429788193594314407980)) (lf 3547567))) (node (node (node (lf 11208302727) (lf 16913031292) (lf 11208302727) (lf 11208302727)) (node (lf 129754989961356) (lf 125357211287616) (lf 129754989961356) (lf 129754989961356)) (node (lf 14966989007) (lf 7674485120582419595272) (lf 14966989007) (lf 14966989007)) (lf 2023543)) (node (node (lf 83418980732527781374738436) (lf 1144006673658003496) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 516119) (lf 9150620974244193681436) (lf 516119) (lf 516119)) (node (lf 136353670561944) (lf 8117360102938608271372) (lf 136353670561944) (lf 136353670561944)) (lf 17114816735)) (node (node (lf 33537051025421) (lf 105562445185088) (lf 33537051025421) (lf 33537051025421)) (node (lf 95509714830349899919622172) (lf 9298276000423524368428) (lf 95509714830349899919622172) (lf 95509714830349899919622172)) (node (lf 7852630117) (lf 7674539170375017906196) (lf 7852630117) (lf 7852630117)) (lf 3227925)) (node (node (lf 1315106070263595048) (lf 1144039659006836836) (lf 1315106070263595048) (lf 1315106070263595048)) (node (lf 1597507) (lf 1112485875318915098) (lf 1597507) (lf 1597507)) (node (lf 17114734823) (lf 8191291214212866113584) (lf 17114734823) (lf 17114734823)) (lf 3359063))) (node (node (node (lf 110512261243017) (lf 1080971123154092056) (lf 110512261243017) (lf 110512261243017)) (node (lf 1450033) (lf 131956697071716) (lf 1450033) (lf 1450033)) (node (lf 1513271053890756686) (lf 7305703361494888349704) (lf 1513271053890756686) (lf 1513271053890756686)) (lf 8523849851)) (node (node (lf 10671562903) (lf 1080958477897957420) (lf 10671562903) (lf 10671562903)) (node (lf 4362543157) (lf 9150368779262130241576) (lf 4362543157) (lf 4362543157)) (node (lf 1810525) (lf 8191246158425383026700) (lf 1810525) (lf 1810525)) (lf 70926889525313)) (node (node (lf 121508719730843) (lf 109960491696200) (lf 121508719730843) (lf 121508719730843)) (node (lf 139100905906333) (lf 1135039055815114848) (lf 139100905906333) (lf 139100905906333)) (node (lf 6913040425) (lf 7674737328758622568468) (lf 6913040425) (lf 6913040425)) (lf 3309861)) (node (node (lf 3288670217) (lf 1144052853146370172) (lf 3288670217) (lf 3288670217)) (node (lf 8486430125394151096454) (lf 1062947930162167856) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 70926084186193) (lf 120959567364166) (lf 70926084186193) (lf 70926084186193)) (lf 3260781)))) (node (node (node (node (lf 1335431) (lf 10469531676) (lf 1335431) (lf 1335431)) (node (lf 401453) (lf 125355600674856) (lf 401453) (lf 401453)) (node (lf 1794253) (lf 17181892736) (lf 1794253) (lf 1794253)) (node (lf 2056437) (lf 9445723866517553774662) (lf 2056437) (lf 2056437))) (node (node (lf 918828892453707914) (lf 900806796221415454) (lf 918828892453707914) (lf 918828892453707914)) (node (lf 132503030833321) (lf 8486258964412544385052) (lf 132503030833321) (lf 132503030833321)) (node (lf 14832804051) (lf 9445669789237164769288) (lf 14832804051) (lf 14832804051)) (lf 114852675792889672658419772)) (node (node (lf 12416393365) (lf 900827139937992756) (lf 12416393365) (lf 12416393365)) (node (lf 1531963) (lf 8855464068462118993960) (lf 1531963) (lf 1531963)) (node (lf 69825498701911) (lf 7305604285601620901902) (lf 69825498701911) (lf 69825498701911)) (lf 1157564758855909568)) (node (node (lf 12819095707) (lf 1144030862913814612) (lf 12819095707) (lf 12819095707)) (node (lf 17114341567) (lf 806241099718197260) (lf 17114341567) (lf 17114341567)) (node (lf 1925227) (lf 120956614574106) (lf 1925227) (lf 1925227)) (lf 3359035))) (node (node (node (lf 9463472261) (lf 1138784) (lf 9463472261) (lf 9463472261)) (node (lf 4094009357) (lf 139649520484396) (lf 4094009357) (lf 4094009357)) (node (lf 15906611405) (lf 1112518864292118608) (lf 15906611405) (lf 15906611405)) (lf 8389566517)) (node (node (lf 14161191059) (lf 954855489308098600) (lf 14161191059) (lf 14161191059)) (node (lf 4094074901) (lf 8855301932278463594524) (lf 4094074901) (lf 4094074901)) (node (lf 16711868629) (lf 7674512144379207122956) (lf 16711868629) (lf 16711868629)) (lf 139104127525053)) (node (node (lf 120407194837147) (lf 963872584167505978) (lf 120407194837147) (lf 120407194837147)) (node (lf 33539064504349) (lf 9297996777246626889772) (lf 33539064504349) (lf 33539064504349)) (node (lf 70925010313297) (lf 7674737325460087685134) (lf 70925010313297) (lf 70925010313297)) (lf 3293449)) (node (node (lf 10604478616) (lf 138547794247776) (lf 10604478616) (lf 10604478616)) (node (lf 11806492703664571351088) (lf 9530433550) (lf 11806492703664571351088) (lf 11806492703664571351088)) (node (lf 132507057823917) (lf 103365904662576) (lf 132507057823917) (lf 132507057823917)) (lf 3342663))) (node (node (node (lf 13355835527) (lf 774702708119928856) (lf 13355835527) (lf 13355835527)) (node (lf 3288719375) (lf 139650862661696) (lf 3288719375) (lf 3288719375)) (node (lf 1695943) (lf 7305577260705321746440) (lf 1695943) (lf 1695943)) (lf 974935)) (node (node (lf 117110136316053) (lf 837764098019508268) (lf 117110136316053) (lf 117110136316053)) (node (lf 1515687) (lf 9372062967922403770396) (lf 1515687) (lf 1515687)) (node (lf 6241869851) (lf 7305757406889440149516) (lf 6241869851) (lf 6241869851)) (lf 70927023841401)) (node (node (lf 51129237020685) (lf 1035933476740448320) (lf 51129237020685) (lf 51129237020685)) (node (lf 139101174472891) (lf 9298185932829023305780) (lf 139101174472891) (lf 139101174472891)) (node (lf 16376439010) (lf 6936768486617095995412) (lf 16376439010) (lf 16376439010)) (lf 3490073)) (node (node (lf 3154452519) (lf 1117019164512288870) (lf 3154452519) (lf 3154452519)) (node (lf 1630403) (lf 16577151002) (lf 1630403) (lf 1630403)) (node (lf 17114685615) (lf 114361826410556) (lf 17114685615) (lf 17114685615)) (lf 3293533))) (node (node (node (lf 7379454317793297612932) (lf 756690503801831452) (lf 7379454317793297612932) (lf 7379454317793297612932)) (node (lf 62126769446959) (lf 138554572243056) (lf 62126769446959) (lf 62126769446959)) (node (lf 1080978823360118984) (lf 103363220307976) (lf 1080978823360118984) (lf 1080978823360118984)) (lf 16980599019)) (node (node (lf 14429708439) (lf 1135014320024813612) (lf 14429708439) (lf 14429708439)) (node (lf 4362543145) (lf 8855301938875533361192) (lf 4362543145) (lf 4362543145)) (node (lf 68725718556701) (lf 8191291194421656813580) (lf 68725718556701) (lf 68725718556701)) (lf 70926620958785)) (node (node (lf 12684861581) (lf 1035937878545055816) (lf 12684861581) (lf 12684861581)) (node (lf 9298023808194401632412) (lf 9298240002412830916708) (lf 9298023808194401632412) (lf 9298023808194401632412)) (node (lf 8121016393) (lf 8117504222524730900500) (lf 8121016393) (lf 8121016393)) (lf 3244331)) (node (node (lf 97318121824393) (lf 94568469331996) (lf 97318121824393) (lf 97318121824393)) (node (lf 44535120453641) (lf 13288128563) (lf 44535120453641) (lf 44535120453641)) (node (lf 8657969201) (lf 120960238452816) (lf 8657969201) (lf 8657969201)) (lf 3539315))))) (node (node (node (node (node (lf 155655) (lf 3506553) (lf 155655) (lf 155655)) (node (lf 101166412513416) (lf 10469769244) (lf 101166412513416) (lf 101166412513416)) (node (lf 13490512009) (lf 13960110160) (lf 13490512009) (lf 13490512009)) (node (lf 16175177905) (lf 129757136912476) (lf 16175177905) (lf 16175177905))) (node (node (lf 1269899) (lf 85771235885084) (lf 1269899) (lf 1269899)) (node (lf 11215908654132681343016) (lf 8855139800492854706200) (lf 11215908654132681343016) (lf 11215908654132681343016)) (node (lf 131955422757064) (lf 122054918258696) (lf 131955422757064) (lf 131955422757064)) (lf 17114816699)) (node (node (lf 31337759285257) (lf 954858787842981934) (lf 31337759285257) (lf 31337759285257)) (node (lf 12953526453) (lf 9298059825442386935848) (lf 12953526453) (lf 12953526453)) (node (lf 121510733455517) (lf 8707863078881247084556) (lf 121510733455517) (lf 121510733455517)) (lf 141304359002305)) (node (node (lf 121508719730837) (lf 1144024265844047944) (lf 121508719730837) (lf 121508719730837)) (node (lf 4362592287) (lf 806229004821676040) (lf 4362592287) (lf 4362592287)) (node (lf 7584129065) (lf 6936768489915630878746) (lf 7584129065) (lf 7584129065)) (lf 3178801))) (node (node (node (lf 1335443) (lf 11543863340) (lf 1335443) (lf 1335443)) (node (lf 368653) (lf 139649252048936) (lf 368653) (lf 368653)) (node (lf 1925327) (lf 999907980940656710) (lf 1925327) (lf 1925327)) (node (lf 2023651) (lf 8707854109065387671632) (lf 2023651) (lf 2023651))) (node (node (lf 1216014783430647814) (lf 1134993976845107230) (lf 1216014783430647814) (lf 1216014783430647814)) (node (lf 1080961229026328744) (lf 6862963500321660567580) (lf 1080961229026328744) (lf 1080961229026328744)) (node (lf 16443416725) (lf 5682236762817187397644) (lf 16443416725) (lf 16443416725)) (lf 139105067180221)) (node (node (lf 1253513) (lf 1026927929504596020) (lf 1253513) (lf 1253513)) (node (lf 855787295844221082) (lf 9298239969427482083368) (lf 855787295844221082) (lf 855787295844221082)) (node (lf 105784551419033653416149022) (lf 96766553096206) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (lf 3293443)) (node (node (lf 14966579343) (lf 1035945571368353878) (lf 14966579343) (lf 14966579343)) (node (lf 17114325167) (lf 891811141905858572) (lf 17114325167) (lf 17114325167)) (node (lf 1925347) (lf 8117459189826991996954) (lf 1925347) (lf 1925347)) (lf 3309885))) (node (node (node (lf 1006706695) (lf 15436636262) (lf 1006706695) (lf 1006706695)) (node (lf 130304812916909) (lf 131953475846196) (lf 130304812916909) (lf 130304812916909)) (node (lf 5436465223) (lf 76974940848136) (lf 5436465223) (lf 5436465223)) (lf 16712114357)) (node (node (lf 46731190509587) (lf 1026927928699289640) (lf 46731190509587) (lf 46731190509587)) (node (lf 1098981675520925874) (lf 8855392004271011168284) (lf 1098981675520925874) (lf 1098981675520925874)) (node (lf 16711852233) (lf 7674539165976971395084) (lf 16711852233) (lf 16711852233)) (lf 9335178535360133824700)) (node (node (lf 8043618172539944263818) (lf 1116999922454822970) (lf 8043618172539944263818) (lf 8043618172539944263818)) (node (lf 35738221977645) (lf 963864884700430380) (lf 35738221977645) (lf 35738221977645)) (node (lf 15504007331) (lf 8117504219226196017166) (lf 15504007331) (lf 15504007331)) (lf 3260685)) (node (node (lf 15235080355) (lf 1035953271707844708) (lf 15235080355) (lf 15235080355)) (node (lf 141300197728441) (lf 1153019920428040206) (lf 141300197728441) (lf 141300197728441)) (node (lf 8855504637150434525356) (lf 122057602613296) (lf 8855504637150434525356) (lf 8855504637150434525356)) (lf 3178833))) (node (node (node (lf 40134926082057) (lf 954846693215076376) (lf 40134926082057) (lf 40134926082057)) (node (lf 11879702695) (lf 15301640288) (lf 11879702695) (lf 11879702695)) (node (lf 1712209) (lf 84671522357256) (lf 1712209) (lf 1712209)) (lf 2039929)) (node (node (lf 7822230218758660702340) (lf 94567328907308) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 1564839) (lf 6641602578033813061672) (lf 1564839) (lf 1564839)) (node (lf 14832853147) (lf 114358605185036) (lf 14832853147) (lf 14832853147)) (lf 70927023808577)) (node (node (lf 12684861595) (lf 1135012668542779456) (lf 12684861595) (lf 12684861595)) (node (lf 139101174472885) (lf 8486529204579442917448) (lf 139101174472885) (lf 139101174472885)) (node (lf 15504007367) (lf 8117414150532183326740) (lf 15504007367) (lf 15504007367)) (lf 3277083)) (node (node (lf 11342766215) (lf 1117024662070427760) (lf 11342766215) (lf 11342766215)) (node (lf 98530627489893313900199942) (lf 1112511164086730778) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 1144046262452601006) (lf 7674737350748855124028) (lf 1144046262452601006) (lf 1144046262452601006)) (lf 3375457)))) (node (node (node (node (lf 1106053) (lf 3375485) (lf 1106053) (lf 1106053)) (node (lf 7181131821) (lf 92369580261406) (lf 7181131821) (lf 7181131821)) (node (lf 876623) (lf 14899634270) (lf 876623) (lf 876623)) (node (lf 141303419347153) (lf 140753327095916) (lf 141303419347153) (lf 141303419347153))) (node (node (lf 147337511141389) (lf 1080949681804935196) (lf 147337511141389) (lf 147337511141389)) (node (lf 11216124835161333661736) (lf 6346436651858344083484) (lf 11216124835161333661736) (lf 11216124835161333661736)) (node (lf 14698602707) (lf 8117459179931387346952) (lf 14698602707) (lf 14698602707)) (lf 2072701)) (node (node (lf 1261038683667218440) (lf 1080959577409585198) (lf 1261038683667218440) (lf 1261038683667218440)) (node (lf 12953526441) (lf 9298113868637915480104) (lf 12953526441) (lf 12953526441)) (node (lf 1135028616763703500) (lf 81373390077966) (lf 1135028616763703500) (lf 1135028616763703500)) (lf 141304224751857)) (node (node (lf 52228882915351) (lf 1026937272601968724) (lf 52228882915351) (lf 52228882915351)) (node (lf 8523341883) (lf 891811141637423112) (lf 8523341883) (lf 8523341883)) (node (lf 8121098313) (lf 8117360110635189665818) (lf 8121098313) (lf 8121098313)) (lf 3326257))) (node (node (node (lf 1089541) (lf 12482797626) (lf 1089541) (lf 1089541)) (node (lf 7315234829) (lf 105564659515436) (lf 7315234829) (lf 7315234829)) (node (lf 1925339) (lf 990906279244038224) (lf 1925339) (lf 1925339)) (node (lf 1859795) (lf 9445732885811436437596) (lf 1859795) (lf 1859795))) (node (node (lf 927837190347636870) (lf 783718703467708456) (lf 927837190347636870) (lf 927837190347636870)) (node (lf 434227) (lf 8855211860285916020764) (lf 434227) (lf 434227)) (node (lf 14967038163) (lf 7674485122781442850828) (lf 14967038163) (lf 14967038163)) (lf 141304224719037)) (node (node (lf 50031738724379) (lf 1116999922052169780) (lf 50031738724379) (lf 50031738724379)) (node (lf 1126004372998078618) (lf 6862999537914772619308) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 1144036915530088606) (lf 7305757407988951777294) (lf 1144036915530088606) (lf 1144036915530088606)) (lf 3449251)) (node (node (lf 122608365592719) (lf 125353654517856) (lf 122608365592719) (lf 122608365592719)) (node (lf 35738222010417) (lf 1062947927746248716) (lf 35738222010417) (lf 35738222010417)) (node (lf 68726792429613) (lf 8117504225823265783834) (lf 68726792429613) (lf 68726792429613)) (lf 3408193))) (node (node (node (lf 4764852231) (lf 16644137080) (lf 4764852231) (lf 4764852231)) (node (lf 129754989985965) (lf 131953878499386) (lf 129754989985965) (lf 129754989985965)) (node (lf 5302181903) (lf 5460875831733246869512) (lf 5302181903) (lf 5302181903)) (lf 16443547861)) (node (node (lf 46732801187861) (lf 1116999921246863400) (lf 46732801187861) (lf 46732801187861)) (node (lf 516153) (lf 1144000075715575836) (lf 516153) (lf 516153)) (node (lf 117661972889752) (lf 96766418878476) (lf 117661972889752) (lf 117661972889752)) (lf 115457138711704186634616894)) (node (node (lf 15944730714125) (lf 954868683447631936) (lf 15944730714125) (lf 15944730714125)) (node (lf 68723839311901) (lf 1144008871808598060) (lf 68723839311901) (lf 68723839311901)) (node (lf 827491) (lf 9445723835731228196878) (lf 827491) (lf 827491)) (lf 3211535)) (node (node (lf 6778429481) (lf 1117018065000661092) (lf 6778429481) (lf 6778429481)) (node (lf 17248559289) (lf 16577101844) (lf 17248559289) (lf 17248559289)) (node (lf 16175161575) (lf 8117459201921619902512) (lf 16175161575) (lf 16175161575)) (lf 3293521))) (node (node (node (lf 79791760605869319544422404) (lf 1026927927625547800) (lf 79791760605869319544422404) (lf 79791760605869319544422404)) (node (lf 11745419407) (lf 16912449632) (lf 11745419407) (lf 11745419407)) (node (lf 12396716473473078771784) (lf 8191047997842755108872) (lf 12396716473473078771784) (lf 12396716473473078771784)) (lf 17249018041)) (node (node (lf 5838675991) (lf 1026927928967725100) (lf 5838675991) (lf 5838675991)) (node (lf 2023591) (lf 8855211866882985787432) (lf 2023591) (lf 2023591)) (node (lf 14698569883) (lf 140746884644876) (lf 14698569883) (lf 14698569883)) (lf 70926889590881)) (node (node (lf 121506572230805) (lf 954873081494143048) (lf 121506572230805) (lf 121506572230805)) (node (lf 103915996946589) (lf 9150620998433449492552) (lf 103915996946589) (lf 103915996946589)) (node (lf 7584145509) (lf 122055723565076) (lf 7584145509) (lf 7584145509)) (lf 3178789)) (node (node (lf 8486285992611741450374) (lf 1144046259834699888) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 127007083520135) (lf 16577331248) (lf 127007083520135) (lf 127007083520135)) (node (lf 8657969261) (lf 9445624781828193304636) (lf 8657969261) (lf 8657969261)) (lf 3178861)))) (node (node (node (node (lf 1597573) (lf 3211649) (lf 1597573) (lf 1597573)) (node (lf 1342130966965370924) (lf 109962437656616) (lf 1342130966965370924) (lf 1342130966965370924)) (node (lf 1486246157188972610) (lf 15838666860) (lf 1486246157188972610) (lf 1486246157188972610)) (node (lf 1153054011597390000) (lf 9445669823322025230406) (lf 1153054011597390000) (lf 1153054011597390000))) (node (node (lf 774704907278172292) (lf 756691608145297438) (lf 774704907278172292) (lf 774704907278172292)) (node (lf 132503030849705) (lf 7822176177757792567324) (lf 132503030849705) (lf 132503030849705)) (node (lf 1744981) (lf 8117504215927661133832) (lf 1744981) (lf 1744981)) (lf 70926889361469)) (node (node (lf 10268893321) (lf 864790093830291508) (lf 10268893321) (lf 10268893321)) (node (lf 16711622825) (lf 1134999473396383784) (lf 16711622825) (lf 16711622825)) (node (lf 9298154428528259072156) (lf 8707529813608332689422) (lf 9298154428528259072156) (lf 9298154428528259072156)) (lf 1157564759124410608)) (node (node (lf 10551960982613777367054) (lf 1080980471888609364) (lf 10551960982613777367054) (lf 10551960982613777367054)) (node (lf 12953575611) (lf 1062947927477813256) (lf 12953575611) (lf 12953575611)) (node (lf 13282196226605658701864) (lf 8117414153830718210074) (lf 13282196226605658701864) (lf 13282196226605658701864)) (lf 3359031))) (node (node (node (lf 1409392645) (lf 13423370312) (lf 1409392645) (lf 1409392645)) (node (lf 33538393350157) (lf 131952938975276) (lf 33538393350157) (lf 33538393350157)) (node (lf 14832771277) (lf 1062963868517138483) (lf 14832771277) (lf 14832771277)) (lf 8389599349)) (node (node (lf 1812111379) (lf 864783496760524840) (lf 1812111379) (lf 1812111379)) (node (lf 1466531) (lf 8855247889082935050268) (lf 1466531) (lf 1466531)) (node (lf 14430036119) (lf 5682263784414951669772) (lf 14430036119) (lf 14430036119)) (lf 139104664527069)) (node (node (lf 10404369013426501156891) (lf 1144021519816441908) (lf 10404369013426501156891) (lf 10404369013426501156891)) (node (lf 35738222026781) (lf 9297969755648862617644) (lf 35738222026781) (lf 35738222026781)) (node (lf 53332690051153) (lf 122055320911886) (lf 53332690051153) (lf 53332690051153)) (lf 3178761)) (node (node (lf 12953313433) (lf 131950724382816) (lf 12953313433) (lf 12953313433)) (node (lf 11806492703664705601592) (lf 846775145766289422) (lf 11806492703664705601592) (lf 11806492703664705601592)) (node (lf 13429788191944845590572) (lf 8191345245313766752282) (lf 13429788191944845590572) (lf 13429788191944845590572)) (lf 3162439))) (node (node (node (lf 13355786375) (lf 17046790270) (lf 13355786375) (lf 13355786375)) (node (lf 1062952877965025420) (lf 131954281152576) (lf 1062952877965025420) (lf 1062952877965025420)) (node (lf 1712335) (lf 8190993954647226564616) (lf 1712335) (lf 1712335)) (lf 991351)) (node (node (lf 83418980840616371454885892) (lf 1144021519011135528) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (node (lf 93696104730989123072213014) (lf 9150666010240467468316) (lf 93696104730989123072213014) (lf 93696104730989123072213014)) (node (lf 1794139) (lf 8191147079233580695564) (lf 1794139) (lf 1794139)) (lf 17114587327)) (node (node (lf 51129237069837) (lf 107215269396544) (lf 51129237069837) (lf 51129237069837)) (node (lf 95509714830349899516968988) (lf 9372062976718496792620) (lf 95509714830349899516968988) (lf 95509714830349899516968988)) (node (lf 134156258156770) (lf 8117261028144852451348) (lf 134156258156770) (lf 134156258156770)) (lf 3375385)) (node (node (lf 1315106069726691332) (lf 1144039662764933220) (lf 1315106069726691332) (lf 1315106069726691332)) (node (lf 581699) (lf 10335182874) (lf 581699) (lf 581699)) (node (lf 16175128751) (lf 8707800048277673082928) (lf 16175128751) (lf 16175128751)) (lf 3178845))) (node (node (node (lf 756688309476966532) (lf 1134990678310223896) (lf 756688309476966532) (lf 756688309476966532)) (node (lf 26941189365801) (lf 136354743648356) (lf 26941189365801) (lf 26941189365801)) (node (lf 1513271053890756680) (lf 7674638242969750470664) (lf 1513271053890756680) (lf 1513271053890756680)) (lf 8389615675)) (node (node (lf 14429659287) (lf 1080971124496269356) (lf 14429659287) (lf 14429659287)) (node (lf 3825639465) (lf 8855247895680004816936) (lf 3825639465) (lf 3825639465)) (node (lf 68725987057749) (lf 8707754992490189996044) (lf 68725987057749) (lf 68725987057749)) (lf 70926889394241)) (node (node (lf 10537312397) (lf 1026930675532202056) (lf 10537312397) (lf 10537312397)) (node (lf 7084401006900703232156) (lf 8855473108646722584676) (lf 7084401006900703232156) (lf 7084401006900703232156)) (node (lf 8121098343) (lf 8191246162823429537812) (lf 8121098343) (lf 8121098343)) (lf 3326245)) (node (node (lf 401449) (lf 1144052856904466556) (lf 401449) (lf 401449)) (node (lf 8486466157489704943750) (lf 12617932860) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 70926084186161) (lf 122059079008326) (lf 70926084186161) (lf 70926084186161)) (lf 3309933)))) (node (node (node (node (lf 1597575) (lf 13087506460) (lf 1597575) (lf 1597575)) (node (lf 4094042157) (lf 126455112319016) (lf 4094042157) (lf 4094042157)) (node (lf 1925325) (lf 936857586157355078) (lf 1925325) (lf 1925325)) (node (lf 2007267) (lf 8707863110767084290118) (lf 2007267) (lf 2007267))) (node (node (lf 7527046286980775231620) (lf 954849991749959710) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 132504104607917) (lf 8855193845887406506012) (lf 132504104607917) (lf 132504104607917)) (node (lf 14295916693) (lf 8191345235418162102280) (lf 14295916693) (lf 14295916693)) (lf 141304224768237)) (node (node (lf 1253525) (lf 963869285632622644) (lf 1253525) (lf 1253525)) (node (lf 4094124059) (lf 9150611973642008690728) (lf 4094124059) (lf 4094124059)) (node (lf 53332690001951) (lf 7674539167076483022862) (lf 53332690001951) (lf 53332690001951)) (lf 1157563659344281792)) (node (node (lf 14966579355) (lf 1144030866671910996) (lf 14966579355) (lf 14966579355)) (node (lf 12819325103) (lf 1112485874379390988) (lf 12819325103) (lf 12819325103)) (node (lf 893035) (lf 122056126218266) (lf 893035) (lf 893035)) (lf 3522875))) (node (node (node (lf 10000343173) (lf 1597536) (lf 10000343173) (lf 10000343173)) (node (lf 7315365933) (lf 102266661453876) (lf 7315365933) (lf 7315365933)) (node (lf 14832738445) (lf 999920069864292403) (lf 14832738445) (lf 14832738445)) (lf 7852433461)) (node (node (lf 10403111059) (lf 954870334661230632) (lf 10403111059) (lf 10403111059)) (node (lf 93091568025198314593337364) (lf 9150449837458353291292) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 14430150809) (lf 8117234002149041668108) (lf 14430150809) (lf 14430150809)) (lf 9445872513900345131228)) (node (node (lf 120409073885339) (lf 102263910301754) (lf 120409073885339) (lf 120409073885339)) (node (lf 68723570860085) (lf 8855301941074556616748) (lf 68723570860085) (lf 68723570860085)) (node (lf 1585320401457348688) (lf 8117459183229922230286) (lf 1585320401457348688) (lf 1585320401457348688)) (lf 3326217)) (node (node (lf 105563720745112) (lf 138551552344160) (lf 105563720745112) (lf 105563720745112)) (node (lf 12953575613) (lf 16577052686) (lf 12953575613) (lf 12953575613)) (node (lf 139104396091565) (lf 8707709976285125509168) (lf 139104396091565) (lf 139104396091565)) (lf 3162443))) (node (node (node (lf 13355901063) (lf 810731505138958360) (lf 13355901063) (lf 13355901063)) (node (lf 26941189316623) (lf 13422559304) (lf 26941189316623) (lf 26941189316623)) (node (lf 13893165199) (lf 7674512142180183867400) (lf 13893165199) (lf 13893165199)) (lf 2040055)) (node (node (lf 117110136348821) (lf 878304193461829676) (lf 117110136348821) (lf 117110136348821)) (node (lf 1515671) (lf 9371702681051725103134) (lf 1515671) (lf 1515671)) (node (lf 6376087579) (lf 8117414146134136815628) (lf 6376087579) (lf 6376087579)) (lf 70927023841377)) (node (node (lf 51131384569877) (lf 1035935129564659776) (lf 51131384569877) (lf 51131384569877)) (node (lf 139100906021045) (lf 9298239976024551850036) (lf 139100906021045) (lf 139100906021045)) (node (lf 134156258156770) (lf 96766955749396) (lf 134156258156770) (lf 134156258156770)) (lf 3522841)) (node (node (lf 6912548903) (lf 1135033559263707238) (lf 6912548903) (lf 6912548903)) (node (lf 1728707) (lf 891811142845382682) (lf 1728707) (lf 1728707)) (node (lf 17114652847) (lf 120958896275516) (lf 17114652847) (lf 17114652847)) (lf 3342685))) (node (node (node (lf 900812294652502150) (lf 878294296783290396) (lf 900812294652502150) (lf 900812294652502150)) (node (lf 35737416605737) (lf 139654083887216) (lf 35737416605737) (lf 35737416605737)) (node (lf 114912791199944) (lf 7305757404690416893960) (lf 114912791199944) (lf 114912791199944)) (lf 16980599003)) (node (node (lf 14429642887) (lf 1144008872681259052) (lf 14429642887) (lf 14429642887)) (node (lf 4362543129) (lf 8412616109902717845544) (lf 4362543129) (lf 4362543129)) (node (lf 12839492374438441861204) (lf 8707800028486463782924) (lf 12839492374438441861204) (lf 12839492374438441861204)) (lf 70926084087873)) (node (node (lf 14832345229) (lf 1080973871060746312) (lf 14832345229) (lf 14832345229)) (node (lf 9298010295745849426076) (lf 9150666050922397696102) (lf 9298010295745849426076) (lf 9298010295745849426076)) (node (lf 8121016361) (lf 8191291198819703324692) (lf 8121016361) (lf 8121016361)) (lf 3260715)) (node (node (lf 101716705222793) (lf 95667980976156) (lf 101716705222793) (lf 101716705222793)) (node (lf 4899528713) (lf 13289021510) (lf 4899528713) (lf 4899528713)) (node (lf 7583965233) (lf 122059750096976) (lf 7583965233) (lf 7583965233)) (lf 3252619))))))
set_option maxRecDepth 524288 in
private def p32140 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x158416a82d3061a0c6418982f310461d6c26384c11316247c4a98869134218fc066893d0dfe1bac19989a9135a0afc3c9872d0bb61ebc3c8475b8cbe1cbc338856106320c4c4118019002201f43ad84bd12a626844b986ff0dd626a44d685d50b02269a3adc65f0ce20c3418c80210022039c3ad8921131a21ac44f89748eb7197c3388319099e0c3418982df05b6021c042875b113a245c42f86eb01da24d4762889a913b0044010865f0ce20c3418c80e7062622744a78861129a227e0668eda913b0044010865f0ce20c3418c80e705be0b6c04380850dfe1bac45180ed113a227c762899c91470c644d5858110c5227607680cd113a3b6c4c3489d8cf61b64294889d114a16042ea88a28eb7008400880e708621084043808510ee143c076886710da03343ad8967114e1bac0d8852913e91d6e37b84f70eb62532436c9990dee253a433c9310dee245a397c8230c86191c397891f124a13042c6891a8e5f191c00886430c8a190441184310842008400c872f0982131403e850f01ce3b3c433898f0b1a25ba433c1cf10da27444bb80cd09ee1d6e0338c608e63008c00c86d90bb6175425a8eca8e5f208c32181cf1345158641182f306260c643988561098e12f44b9895310d224f44d0806707060ccc37f86eb135226b4087875b0e5e176c3d887918f2224222b0c8230e620c6418982f305b60b64043856110ce262c4a784c112de263403386ff0dee1bac4ca8999133a043c33d875b065e1cbc49d85db0f620e0c19989070f2309ec1d94731861a0c6418982f305b60b64043885f122e247c260891b1242019c37f86f70dd624ac4988935021e19ec3ab832f0e6a24542ed85d50f2e0ac41c189031252077432d82d68ac30084008830d0632039c1898823003218fc2b0865b1356033439884c100fa3ad45c24731855e0bcc4a98731127915861898823121e1e444a9893d0ac2077448485d70bbe26a437489ac8f23208c487866d062613043c8894d0b1a25643cac5450ab91e4600880190632130403e8823121e1e444d580cd0c7e008418680e705e60b7c16e82db0cbe10a40438085004a1e54314856d0fda06c44a586ff0dee250c33d85d513d1252e4ba8edd1141250e37b86eb0eba1a044fa490f8f220084008830d0632039c16f82db010e021476c81b11dbd1e5616d82d9010e0cbc41187911356033431f82f3121e1d744e0893f0dd215844db81dd0bae242a3aec2af0dd6252c398c10b06661d7415f87310f29243e16d82d9010e0cbc186866d0cbe208c36c85d50bbe12bc31985451d9e1bfc4a1890f03ba15824d5c31906262184438885d90d61bfc37588730baa21ea3c8c1df0f22158442e893d85b60b64043893d065e1a1c34089ad0dc226aa76fc019002221c44d388a3019a130403e897b1dbb019c6274ed980420044186831901ce006476c8871134e0334260807d12f63b6e0338c5a9db3077c3c8856110ba0b6c16c84310852021c49e832f0d0e14aa42ec2db05b2021c260858112ea24e4375832f0d0e261a3c8c31312a613042c0894c8ac318fc15783190cda0c4c179838306660b5c3cb87350f220afc06681cb039e217443688770b82158272ec10b05ae39743ab4ed78c8219c276ac39d0cf63b4436c4ed38042006425a81a302013b462188429036e14b262cc6510595313e0438085189e318c0c88c589d9f26bc0e789209d9b3b3437f86f312cd3b364aa86f513793b2e0f782f09d931bdc4db4ec78e621d72762c529036138e615a8e389d870ad433086870c6523ae47581cd03962492475c8eb039e2362760c959039a238275fc2b3058d0b2e15982ca90ef21ac43b86f710c13af66e486931b893aee091807c9d73020c75bc2270452336271cc6871c713ad603388349d6708bc2cf85b49d6320543ea4eaf823e3ab60bd81c49d57139c0a24ea9833a06640a482b50652189417842c585660b12364c6c90c3a1b12753c2b50d020cb2752c2b5064d3a8e32586c687770e141dd82d71d4339743d6455b8ab6187c2b04e9f8c9e155a74ecd39045e32aa74dc31504113a660bb8e978106010404c47ed89660fca394c7290fd93a5617383d28f0b10fc02081850131098e13182d70f0a1e66402879887eb0f741fa420b861e0c540e14205840a0b741054e93810a02ba478c8f10afe22aa748c0391d1f08cc746c08d1d170a2c744c743101a1e22743c085015a02bc03d807901fa0e9418a8e3a9d0b0ffc7324e4581063912741c80b0ef13a060fd828a9cff140c73ec7471cf71fec3ed4e798aa639de0fc81d69ceb00d40fc806c9ce71ca43c04e718b4210d2737c11b01c139b630984828eeb1f8c3ba4e6b8c0a16842e3477b901a1dea734c0a71c9339243bd4e6789da10d2721c0391c860232732c04d00d9398e18a82028f6f202c3db4e618ee2203439c4e5f8b3e16ca72ec8150f2d396e3bc880b0e81396602780a69caf115c2404e55814e394e20782149ca31d043a6c80b0e99393e08b82f09c9b202c3b04e4b8ec63926406874e9c8f1fdc3f187489c8b10ec04d4e4383ae39063a287738ffe1dca71fc459015d38f62a985b2890f107c213847e890b121420c8486895b12242564e3b8cc607a41784e3987460cba71bc465016538d61c383ba9c6738cc5bf8587164538ce2b78575164938c625c80f709a90ed617a83330769) (ReplayFast.packedGroup 6 0x2104434879106b20832434c85f13821b744de485f8dde1b944fa420d909e217c37789490bb60834489485f927e08342ed890a909f213c4db86ef13d1213e37686f913791e463c981cb0f212106033828110220d9c420884f10be1b94438485f839624d242ec8870dca2252427c1cb12421be449585d50afe24a2420c067050220441ae88c10df21b9442f4811843620f437c86ef0dca204442088d111aa1b2433d85bb0d86231432681d11161210610d883d0df21bbc37288111082214c36485bb0baa15fc2c589c4908327d436485bb039a2752408c433084227b44f486c90cf6171c15dc6490d850a062188421050214440bd82ba8eb71be437289ed053e23fa15dc0670cce0a0426884210862143c28882bb0f2a1d6c41e86f9104e21b4434475b8f2e1d6c4e082d303851d6e04186fd0eb6238435b82548f2b0db41ba88108577019c14082bb0dca20f215dc4210862143c15d883d0df21bf43ca861d0cf6235443d896a8f2b210435b884f12c216ec3ca42cd85660b32427c85d10f622c444e88ca90831b0432686491082226c45848418b1621023cac21b1d8222da140c067094a128c42787950d7a0a043d9c7970f661be437e88b712c225ac3d7c5d50f5d1ece0338797118225544e086fb136e17543d947978dca1b9c4aa428180ce0dac1ae83c90502239c37c86e511ea23fc2ea88f08503019c75c828110d61b943cb88c085030a0437c88c090d7217c2bf858b0ab627144ea85d51391217e45a88cb11aa176c10688ae909f217c435885d10e61be437786e5109e234445888cb11aa19ec360889d8b76226e0e888c4909f213c3994499810e0ad424c487b90ba213e10d81cb11d624ac427893490ef19ec3604873918221c60e5892090d7021c3ae850b1d4e21c44aa886b0df61b9c4db89c10cf6181c36048718df21b9437e896b116e258433d86c10b76162c4ac486b810e020c4608955110e24fc13f83351aba361c0a78ccc90bf20f421884210df21bbc372875b10ba217c0a6851510d6209c436c29f109121ae430867b0d8221a445588f50b7623aa434c0830499218604189ed10ce23fa42fc85f10c12176159830705911d6e42e875a90c3020c430850b111e2204433c5bf04a52186041824d11f5217e42f850b11f60a7c4f4485f911e0a7c440485d8df21b9437e896b11c2258433d85bf0d81213e33d85bb0d81204647086fd11cd1ece2bf89b28f5f15fc4ae47978b16156c4d747958e661e4e46086ef11a11e4649086ef12611d763ad89bd0de225523adc6ef0dfa259a399c57f0b161ccc37789af0f2a26ca399c9d10f2a277a29fc75f0a7e1ccc3f447598cc23b5239ac6490b76155c31486be85a70ea4169472d9aa2055c6b3463f8e661eca2b0c12700ed12661cb832685a7021c04280fd1d89019e42788230cbe019c0f782d3098e191448d867112420c4c2c0891712521bfc375892b0baa24d2169c1ef00ce0b4c32f88231242126432186710626245c43386ff0dd624ac49a85bb0cf61afc15d86c0893307bc49084ab004a008421884950cbe10cc0118925093219c416c8313122e219c37f86eb125624d433d86330baa152a24cc64112621bcc36f892b126a17542ba89288767197c321886305ba19c20f7c65f0c8e0c34338406790460b4c32f80670ce2190c32080230f220ecc311861d095600640e789d10de61b7c4e489d5073a1b642ea85db1da207bc76982f087671e441d986f7039e274215fc8110eb1019e41181f900cd042e3ab810a857710c4210849880cf0b4c2558025004210c403384c7092a0c64336831305b2208c17b865f0866108401182bb0eb60afc43b886b0dfe1bac439887b0cf618cc2a585bb0d7e1b0424cc1810a210afe16d82d905ee0abc32e808701de0afc4c6856110da1bac087899d0eae19ec39a832f0f2e24ec1c182d6857f03bc157865d010e122431f80cd021a1d5c3ac87350e5a1f543c987d3095a0afc24c8331066614e4752893e8eb719744a7895510c2122431f80cd01de04343ab87590e6a1cb43ea87d3095a14e424c42bb80ce131c18c866d06260b7416d82d910460b4c32f80870f2a0aec203856d0c520cbc1d982f710ba03bc3ad85d50f221bac4ce863f019a1d723c8c1cf135d1d6e3ad89b70b0e26ba3adc6ff039e272215dc4ab004a0084218849500220aec07382df05b60b641d9875b10ba1e442b385d50c6619ec7668ec913d11e462188429010e021429581b10f5e1bac4c6879111411ebe4ce88a90f230334627475b8ac60b7416d82d9010e15b4314832f10ba0bdc32e80ef039e263c4d7863f019a1bfc3ae879113910ece0e7895880cf0c6418982dd05b60b64169865d0956197c4118429004a00641f9875b01de0ecc2c0806712ba218c2c6895880cf019c2148019004a0fcc16e87af0f22217c43189b30dd6278a431c5450ad9217e2c689d50dd626ba3d7c59313b215b42a2858d13911e4616d82d905ee0abc04385d513661bdc08789df0eae19ec39a832f0f2e25042ed8383121a077416b43b385ee0abc043894d12ea1bdc37f86eb130625fc4c3867b065e24e42ea85db07060ccc4bd890503be09ec16b8ea107651d6e430886b10c61bfc375887310f617542c088708e5f1a1c36c456183be07744c989070bae177c4ca86e913390bce39a879705ad0b4e32f872f0ce2)) (q (ReplayFast.packedGroup 6 0x103c2da8c9319ee2436018808c920b11dc458c28f114a1f3a457c40f1181228620e841908d31994330852a87db106c20c84070fd90c9e04587410e86202c40687610e7204d4003806c812b22c4234809507da1124235844b081e103423384210832228448288af1a6e0174056890d087e303c60884210832066c0d280af04de226c1938129078a243e0c081c4921b108420c826d015d241620e8419121e0224486844300ae01746288d39006212cc296818d033e346c74e841d011a1d243a087e310161fdc3b085b50d1e1a5469689051a1e244e0a78860921f107420c84b30a5a069c69a843f195524360448443083a106c20c84b30a5a14ac1fb818d0346069c0cf81a90cc234e45dd8d1b0daa159c2b582f102522434319849d092a02f4687814f0482154c42f85b2921b128c33684d0914311a404a8449089634ec4508e0c9163025422484f5116222ba450c41d08322282234c095088e11a429e8dfa88d323941f68447089211a420e8421083237e46fb8df5087e33940d385310a5a1b5c25a80ad17fe300c022805100b632041788129121a37041e681c2921b00c411d808d12171d0c4068739121307d40364907806201b2472c447089634c204ac8e5012a111c225841d083223d469847678ff61d9a482c4a5030e144a481c08f0e8223fe405876111f70c7c09b420d834e067c69041978c16179a078c137027203c4106819691eb069c478c6d10a61239647280948d471a8c357863291d709cc2f548e783ee3a42472c41d083212cc451485f8fde1fdc40587e30ec21d2442f48c19182023246ec69b11b92386210841901592376121816111b316d4723808e91ab17643ee48d187860f3c17848cb85720adc01648c58116230672385b4917b049403c48b7806207ec74640958892111c6fb844b1a6e01742108419012a02ba453c1f1051d02562248095087e33ac2238df7089634dc2358469116e229c53148b780ba10642eb83f5114f229c2038c86916b1c7c2ed8718864f367c7058ceb1b8e08ec6078253064d025622484471bee112c69b805d181e30441f68e0b08ce108420c84431d2602b41d2826f04da066c44d8dc71b3e04a41e78223038a05f404a83279bc20c9c18f8a2c87db22d41f6846b08d2180c53148b5887a111c224844b083a106445788b11a6a22846fa48b1888e112c20e84190a7a34ec4508dfa915f383429e8e0487db1104223844908d6112c210841907da34dc6fb8ceb00ba101c64388a7015d22a633784d0914f00c412c826d1b8e07ec74748a58fc61e321f6c4470896107c20e8419114a180c36885310bc20fb40d38d30914b107420c88a38da214aa450c4b3113f069c296489d8042004c220809e913706840d282f08bb31f8c3fb452f8a66109429745d18bb2174421a472f8cc20e8c39746d98cc21b6206cc2b301b20c2c1644873856a21ca44cc6090905225e08f81c4912b0b7c16d81b0911f1d2c2cf87ab0f8b1f1420b4887811a2206238887b8e961eac3e8487387420c9a438c39d07a5204e3a2806d0e771ffc39d42d385a6204a436c80d0fe121ae26984cf0e1221a632284be86430ac41904815902a204a431c4df032204d2430c0b70269217e0458003026921763a0808a90af04d4429ce4d0e81213e25285109083029441ac7bb0ffe1d4240dc44f009e023c408ce510149201609180788f3b20543ce467185b619c2401c3a504e51f560ab8d5286bf0d7c75347b383d215b23d8c39903ca0a541394011803200443ccc12700f11e5e32f8ed6885310a42108795881211fa3c9c4b30a591db609381be8eb3127431942c785660c2432682c68e6b197c18b8ed68e670e9c2f24731861e0e7415083d28ce30b9c10144bf8cbe0c5c33844998cbe19c2218c11f01c10d7619e84f9019e359a06ec0dd0a2106de16987d480cf019c0db87b2841b0b5c3cc876c836f083408f873300ce1d6c0dc81b709320d7440d8793023e10c421084bf098614443ca8734893308340db81b902521ccc033843108421264443885d0df21d641ce867b111e12fc39885110d851266106873300ce12643c9c759107a1b9442b4499893208340db81b90e66047c3ad80670862108425f85110d921cd43c9883d0df2212239ac087118222f445888970e6a22d23c9c5bb0b7e23aa3aec15f19911cce10680670eba1e4c427886906220e740db87330e63198421884290c3a188c36c87310a591e562ca88348eb70acc1b383070c9a0b22362c66310c50b4e40a880085030c1c1e9420d907a083414080670df21bbc37286c50f2a0b4c3ad885f11fe0dac430479591a222ac465836b0f2316fc36442d380ce1bbc42986c500ce1be410682810cf60b4c47a836b0d921b0c2e0864d1392073c49542d38d8a19ec106828100ce199c2ea82d309a2192c361836b11e10b4e362867b0baa0834140806705a61e543c8864b0d860dac4134795873a198415983070e611e46010801101ce1e4436485bf11e11e46043879506ba0dac472888111ba226446c8735819e13e40968d568d8b019c37e86e50df2083414086670eba23844b0896b0b7e19ec36286bf06ea192c26882d3037d0836033820d0f2e1cd44b586fd13811cd6033820d0eba0a043c888c112aa1bec4db858b0e6a26ba3d7c7b1100a200a3c8c0670df21bf44b087af116d083614080671022) (ReplayFast.packedGroup 6 0x24560b284ed028d209e49587dd088a37cc48a8d3108a2209a4d1c6d70a61209e13a8253104e28ec36d86c9134310dc3ca498b9c3e237470c495d881e33e471188dd1c39209e13a8253104e20a451b8a3b0c123884364825d09c210dc51485d38ba610d248ac92b122a20343c489b70fba24ac6f989a108a2262c48a880d0e9e268c22283ab0762257430489a90906063420f80a304b226ba4dbc9b7051926f62078c491926237464749b784ba26824d1c001008e268a4d9c2531d4a2cea4d7c609135b1b442f349ab84a62aba4d4c6090da2250c38d85310e3a19fc4d3c6410d8d268e62488af192526866a18cad126a314a4cec681065126661f08632932b040c034499384ba0a324c6c76110c1259e0b289670131261e4a9893b0b691e8e3c4880d0f45260e18f895306aa1de440587a092eb14e4281496b881a1fbc3fb880b0fc61d843a48135000602424a9c40f12a5258646881c292773a0c3f7492b810a1f7413a892b12c2379c21d898712c224ac3ee8de708763a646b28ded081e25ac0c6819b1b2a218449d876b0b6a1eac3fc496b810a111420780ad001e391410d85b50fe220343c4896a92c324ac04287dd04ea11144b0814d130602144ba819b1b4a05640a88e110f0a35d24bac14d010a25640568e110036003c0ac80991b4a259e20e814492c31f744958231088a103c4b0818d0336259c21d8e9912ea16d46d58d7910c21d84405878712f62264711497592561f741188961031a066c4b3843b1d321fc4406878912ea25ee21d80850db60ec414682591c7e003c48f80990d9206d452d49758fde202c3b0844512ea21844bd848290c310344304975890618246bd4967881e103470a88ff1b4925863ee892b04620214222840f081a24a405680b1001e09644b0843b013205dc0b289670b6a36ac6bc80b712aa1e0418f87e30ed204e24b3c7f1101a1e2414581fb1901258622289290462103c2068e1512ce32342da83ab0fde1fcc40587ff0ec21d540e081c302ee05940818d751b4a24c605b803302720ccc069492b9bb61f7447d893112c224ac0cd8d9911f60214222840f02b2055467b8cf30b6a10dc3f787f10906202c40686090ef21e2467c8955076238fc147805112e925de67a81551b5124ae47d8931029a0214222892a92c31114678896102aa24f40cd8da4925724ac40687890162070412c83ab0519258670a8cf1126a3232498c8fb081e1034498818d033625842da8cf7120636aa4b0c7f712c21f8c6628749011d24c64c687dd11f625dc2228931127a0ec4241860912bb257464a498d8fba23ec4bb8275086e26324c7c253146d26361298a3714761824364498b9c3e33d449a8c90930f05344bf4983887625fe127809c92f718246d6496784620214222840f12ce38524bbc40f1c2a2364678493191f60214222840f125620343c4828d051e09640598051126223ec3fb87e30e92023c4bac1f5189124c62da893092d7021449480b112d631fa4b3c5b50162259c3f849738f123a024b7c7f506aa1fec3d248fb847208dc67b485f863e0d523a5c7ab0e951f76207844b12761f7442f8d431a5e16d43fb87e30e921fbc4058761089611246a0819f1a3a245c656808311f605640a88d3f0f0a344247dc44b089235040cf8d1d031a103447d491782aa023a42fc7dd031a112420681a7033637ac48b8da90fde202c3b0896f10be33d24b7c085081a0c7c09b815902a238643c28d7691ff23fc2da4967901a09643c4828c92c3103447fc8ff0fdd217e0aa885e8fb320343ec47dd88961f74698492183e201da3eec93b0fba1124222808512c237ac6f78bfb17f224844a1896692c3021449d87dd0892111449e896119222e3c5c88c95129a1b444b3c5310a5e13ac05680b100b6016413888d109892586042893b089211144b08967122e1fc44068789016225ae12c8e8092c3112449d87dd12c2119c13a86c90c2e29f24b3c44912761f744b08085088a02b4058805b00b21b4413885310a5e13ac27686651d4a1314468862317be1b1c18f8a50898b19940e184c502521c6417886230d8d2586222895912ba250c70f893519e92576711893519f12566042891f001e02b24aac40f04b2254e18f8216929f1384298494d992232544a1c4e111e124ee10f82231bd91f7649d87dd089611246a086db088a252c69f86c91285252e21f817f09c214c428885150daa252632586c09253020c49447dd9276020c20787dd0b6a1fc440687890db6111405680b1001e096448f828d0d920ec46f489438a7a29ba49dc40f0fba16d43fb87e30e92112c49d8cad1a5e22bc04788dd02aa00dc0a68d3f1a3a34444a0c087127d24ee20787dd0b6a1fdc3f18749088a021449d893d189231fc457808f11ba055401b814d191e31a462e893f81763aaa49ec085125124ee20787dd0b6a1fc44068789126a33741d8893983ea0a3a49ac031115d1f7622584451a8637b404283b1126202b4007891f1c3614f43ee4931810a1114495880d0f120a341478259016601440fa8c929257021422289151253014405647dd8896350c0428ded0892387c3ee814d02b2057c6d58d79124b02ec27681448fbb112c6a18085088a103428187dd0fc61e341468259016124863688dee922f103c70f89171bd5247e21f8085123705fc04c4917847216d248ac7430fe2))) (q (q (ReplayFast.packedGroup 6 0x36c44aa81591c49236606a8319089a111c13a840f081a0eb40c681a7033638ac6d88955043e38941d7c69b11fd0eb606a8085063211342238445081e256449e80ad0162006c007825912ce087c1d68781075e326c4c38c6a875b103c7158e25075a36c21d7c3af11b1240e04280ad00b2016c36884c50a5e1994468478d93062f8a3c0c085016209c4056805900b61e0461c8c3d1c4e0bc434b878d079e38b246cc319088e087c04280d5088a02b4007801b12ce02c412c8959081e0a343c4880d0fe223643c085b491b3087c59d878f863e36ca3c0c085015a016402d86950d3630c46178e2911a213121d7c08501aa1114056800f0036259c05882710632111c10f83ab075e1e32262c085016209c4056805900b61b4447a852f09d613121d7cea504b209d420783af0f0216d23c6c085016209c4056805900b630e461e82f10252070a3c0c7f1101a25ca1d7c339049e28b21d6c69b130d035618c844d088e03540c681a7033636c410f8cfd02aa07ce206890281ab0c64042844d088e111449e80d5029a0eb40f98c4b02aa056c635893f18bd0eb61d68e2502c233f21d6c14d075a33ec0ac815f198e249465e43ad829a05540ad816113d107ce0f9814d010a0eb467e815502b636c449f8d7e875b02143c0844512860ebc1d64781829a33fc0aa815b1b6624fc6c043af843e103c34a85b50ff20ebc3d5878e862307040de831107a50ebe10f8938875b0534680815502b627520f9c445127a0ec40f98c4b193232740b08943192d07ce1a783b1043e11141d681f3075e24d40b08e26875f33ec680815911ea13b466343ad99fa24d471541f3888a250c68089351c590356222893d0632111c10f844d081e03546258c99193607cc46e8c9683e7111449e840f12863274078c69511b1035606a8319088e087c22680f103e6389467e8e2b0d3624d20f9c31901aa111c10f83af06320354078821f081e07cc223821f088a103c34a869b19f638a404788f50e9213b43f189df0f020862078c447043e113407883ad19f903c6223821f088a250c07883af99fe0eb6047878d0e9103c610f840f01e207ce2da87f1101a1e2449c40f1888e1a5470140d5888a24f418c8447043e021420780d501e2312c64b88dd193503c618c8085088e087c222893d01aa113420789d906320214223821f088a24f406a83ad075e0ec4227844d081a2f7c6088c37187633fc716803111ea023c27687410e8636cc405880d063e1d8439c80f103e63a12608c319088e24d46734bdf888e304434d8bdf19fd30462238cfb17bf00c40478743101a1ce45c840d587621134223844501aa32644a18c9c81ab0eb41d783ab089a111c6088cfd1c5624d4018808f0d1e0ce43a087430e8a202c40687ff0ec21ce43aa8bdf1b6205a427385131d5606fc24b80b50176040c06a8d7e97bf111c2268c3518660134227840d01e204e40f980b700d22f7c6bf4c118762111c22289431c052fee245863297bf040c0bd81be972307ec7424b85863e274620689d09677103c12c828d0f121dec10b4a29808205ac05d80e893eb0c7c63549ed83e20a224f4cdaf124a35f24f1c31f1b69277e18f8dae93b3389467e88dd1c5527566c1893f1b6927461aa81371c9a1e824e4c6d10c12107420f88f1135e17840d181ed11a1262e3ec87c88fbb1fc440687c886330c646ed4073810e067c492407180e6000403843199bf21f7418c869b1be90c666fc87dd13160c624dec3a90db126a60fd8326931710dc34a8445090618246fd49778ffe1d52210c0b702710ca615a832886331f7413a8421063227244aac43f136d0c6621087dd088a112c224895512ee262c4e880830d1e069c05880ad00b601644d4869b185630a418c8e229353069c6118c251c3a0c6646882710da21c640e1831905e1262e70c869b1c3d1e363f1878d127125760288e9292ab10840418275087e26a24a6c4e10a2923ee2d485a70c6510863ee8445081e23ec210894d1392112c2248977010a27444ae898b034e23d449e84ed137a00c404687490e861f8c40687810e72275446e89551b55275604284451b4e25564aa80b3008a1004484498b881e262a4e8c6950d2e386a4e4ce150d3638424bbcd430d3634fa4a6ccf70d3633ca210c7dd084225344bb8df2931b254c18f877f0ece04da4bbc8fb0d1e112467a898d09ce25dc6d4808f0e82202c3b089c91aee05ec25285189393103405b89c5863e04e24c6c68f081a1454287814d02f605a424b808f1aee27146d4494d91f61a3c20684e10a2a143c0a6817b02d2125c4a68cf11aea27246d2494d89c223ec222844b129a350c6568d1d1a221a540478d450e8223c4405818d1319253647d840d129a1a5467b8d791b56272604789c5806e02dc3a0874510161ffc3b087550fa5253622281a7127a138428d840d138a253404780310e821d1440587ff0ec21d544a18d7b1b5a02dc3e9c139067e035a210c4211be611246fb44219be6107421088fb04ea111422587d31a86069c05885310bb6263a3e9c44b0fa634c24e2c8f119f11f4e22281a70fba1a544a18dfa857f0afc3e947dd8fba376a4e0c2230b691f7611887dc936f020c4d44827886e11fa3eec7dd104e10ec2228483104e1f744db86090d9228ec13a824e936f10ec0418275135305fc4bf47dd8fba37ca495c0290869) (ReplayFast.packedGroup 6 0x534658815502b608346908d15010e24921d6c43709c2209c4a685111132192c25d83af0d8107ce4ab896d0dca2592068c5090632113c69c80d50632113c28481f3088a10ec241847f11323a642078239075a06343aa85b50fde202c3b0877901a208344308d148ef3020c270817f0132144400b84bb0ba214aa3aac7f302fe1fda1d6c239088a10ec23f88991d32020c227840f075a1fcc2da87f50ff61e9469d83b106aa0c7406889150ea903462078239089e1fcc2da87f50ff61e943ed8d3b07620d5c3f8880d0e72103428283f90812343c62880cd01a201340fd806e8eab0c7c690470189c214420f9c5090632113c69c81f30632113c06a850904721c040c6819f0eaa1de465a8ca707621a545c247798472103c3e987790fef1a3c4a687f28eab067c0c6823904ea103c0da8755196a329c1d886950b6a1fbc405876110c232940bd86c904ae2d0a3aac239081e1f4c3bc82390fe613840bd87548fa7103c21b87f30ef316d44b58d1a8e0309d42228701037a0c4436b89a30a661074261847e8e03113c380844f19551c0611c8445081e1de43f985b5126a1fdc3f18749012200dc6288795081e08e43f985b50fea1fec3ed87f1101a205c222840d083a14c469a8d0f1a761b2c282811b07621c0424b8667081213520f9c319089e03542848445081e1b443048899090a107421b88a111e214ac4b9818d033e12ec0da89c9158e2b2c5e28bc317662e6427b823903e51de611c840f081a10dc270817b02d21d5465a8ca7194a1a5405b85b50fde202c3b089c48eab103c206808f0e921d043a287e310161ffc3fb87610eaa16d434786950a1e349468c8497016e00dc3e9450981aa0c642268275088a14240a6877912a625fc4c1819b130e341c0aa8db8930f066c04289871c7e0144675823902aa31bc6dd86951269261e11c819b029a0964137898702aa056c4c78be517ce356408d89e9113626ce18781c4930f103c6848ccb0d2a261a4c7c155116e31ba4c1c14d010a02c4138831092a705340428275088a25fc44c841d086e254c0cd897b828a006c056495392a6340c0ac8cca92a705540b08db6927f066c49f4779810a069c05881bd03820e641888779090611fc3868c348ef31074298852d0e1a130c242450981aa0c646198509089a382a284c44d0a1209d4222840f0472260c21d8e9912fe059444c8b3b0b6a1fbc3f8880b101a1d843bc878912a60144494803d12ba06340d98259131e01dc1d889ec92a7111421d889904ea25fc0b28e99010a254c058818d12f6263a342c6850db1263e6dd88611b09254e12c898f07620a240fd895318dd263e4a98dba930708e42268509010a09d4222898f00a224f4057818d034a066c12989830d9226cc2ed8c3b081e38bc6848dbb0d3607ca4d9c25313662abc5a981b506722cfa4c1c445010a0144057893d03360634207860913aa260c7028c378d3616d24c7c44d0a12263c643844d19d608e4207893511ba1a54717498f8c1208e413a898e8a13142470549a9806207ec04685d39d120a3a284c445086e120c304827512aa021420782390a12014449e80af031a066c12c8e0d07621a542da85d3130725ac6cf45098472111421b84830c12209c1fc827512aa103c284818d0336260c6268ca318de1a540f949838472260c1d88695126a2e146654983881a34246dd80311351174e4c18cca8a1308e4222827512aa021405885d304b209c42ed82530622142461d8c37194530ee11c827507621a545a18b59169a0f4c372831316a930de45b8d08864f00c41934c3381aa021413a8445034e02b40078c33165b093c7224b2996522c5c3728b2c986b130c2994c33888a035413a82531862087c51b4c31810a069c058827118560c445ef80ad001e006c46c85db083a13b4299847f031612ec08f81c30502039a615c8f5083a2262612c6c904a62d4a608c0e703152f7e04281a7086e138446c848296771a5434d8e2e93d301444efc03f00ed276636982710bcd174e04285d286570ad41d0832a93ab332c138831f136525fe21d808312fd25ce30486d10e361c7432086c709d6130429549038c5216a42b685ea91ff1a3c1aa48d98162176c29845d3815a02c400f85d290bf0ad419547f38d2a1a6c6a741f392d616d206ac31901aa111c6ee40f1834e240a06ac319089e113422380d51a92352c078819f1a3e07cc0a6815502a205646578d131a8e10fc270884e875f1b5429541f3888e113c2268d49033e347c0c68239081e10340f983af1a8d07ce223844f089a35240f98083033e347c0c68239081e10fc0bf894d0d1e16d43f7880b0ec221843c28d1283e7067c68f818d047207cc65740f18632113c22380d5089a352422280f1029a1fcc6578083075a351c0ac815f1a3e249468947f3829a05540ad81611a3e344c4a08d4681e30c64227844701aa352c11c844d1a92111420780f1195e0eb46a3869b0b6a1fbc3f987f510161ffc3fd87610eaa1e9446c8d1f11fe31544a583ab10bd252e09381c291ff111c2278445089a352446c8d1f11fe217a49cc1771263047c0de48ff889e111c20683ab0382070c0bb81031262344a46cc08302ca13b40a388f1063a35341d88354875b250c4a540f18472103c07888dd1a8d03c6222840f128603c46a640d586321134223827501aa23641d681a70336)) (q (ReplayFast.packedGroup 6 0x37c41064e19844224326f8c509121937be0c880a49bdb11944944dad9b5a0a3a6f5c0d50121379e4e280769b771aac3194db7887a36d635885c29b631c846d54dad8756070a6d5c7410121369e7298a509b2b1c0c3614d8784b20a2a6c2c1f5040a28426c1ce5b042935ee056805905e135e62d086070b8d35de01e809a9acf118c2984d65824a393a6aec74b01151e661fc87989ab3015c203807a9aa3192c3614d4f849e025a6a5c0b702a604d269fc74d014934960a487ab0a29348672482149a3b05fc21f809c9a33049c0de4d158c9e12a2688c01b00f1340e0238cc499ef11847334ce384b2029a665c05700591f8621787e0998b088c6624cc989660fc2662c25d198a1d3c0534cc58ef6268a3e2c59f0e571cac3e24cb58b3e105a658c30b1d7d085e12e8e69042d329e20c8098994b049c03f4c9d8e461fba64dc00f0159325e64b821499331f4c03b4c978f061f1264ac3d10385324e2c2858700d931be0b18c3298c317ac2978c5d8ac6315625583e898a7137409b4c4f87a2182c1554c4d82ba00dc0484c4b82c6276261ec4ed0fc1045e08b89c49877194c75f4c3589ba1082619c0bb028930c601c80908feb0f043fa4c2f8062022a4efc11b13bd30ae1368e9297cf167c3914be589be20325f1c04701492ece11d890c8227044c08e82f0970b11741f94b3f84da11940584b3b8daa0ca2528c047014d292e2cf821493db117c02e80b293c71d3434349d98176038a4eac039011927460468001014d1a1e12e80a8842f167c12e821687471a1c1d18328939306444318007014927160fe81ff05e126be22f805d0159269e02387410e9a029a4d1c59f04ba08524cec74d127f09744c64935808e240e12e80a691eb021c75448d988ca236244cc0511d0d1896312890290af1994718480d806e215a3c0c4470f011d5622387548bbb111c2ee480b847624d23ffc45711311ff62308c2a8fdb11944ec47e388c226ba3f0c46111e11f0e23288f48d9f11844d146cd843a3ada32ec45b0fd914ce22a85328acb196c2b244ad8cba12b2334c6570cd1196632c86ce87d7196436643e987ae0faa1f3c3d707d10ed61eb83e687070e0c1da47b582c624fa3d5c2b513391d0e231874287db015c1f6479f8f6a1e7a3afc7b50ebd1cae3d5872a8f531eac3d447838f561e0a3bbc7ab0eed1dae3d5876a8ea71eac3a94417901a105a006c80d00191dc640687708f4f1f8c3d347258ffe1c923ddc7ff0f751c8e40587228e43202c39047c190161f8230cc7fd0c31105e3e084168f7f1f0c20b47238f7e105a006c72300191cae395800c8e4f1c9c00647258e4a0032390c7210019263e0b28099083a05124c6c44f1cb11ece33187b28e631c343984987810e3aaa0a3c087028d050e04381428293021c0a4414b810e052a1fbc3dd07ed0fc61ee83f09307021471b40b3810a02ca197c2b5065d0cb615a832c828b021c0a2449587be125204ec0830139027e041809e812f020c04b40c185720302164c2b3059115b6331856c87e70f741f9454b87c2152a0e4c2b7039102c604280b0815b0214056497f810a38fa04dc0830135026604180988973199425c40af88ca02ba39ac70f0e69019e36d80668f0b020c3c24857829e02dc42b809092f7015c08d803f12e7101c03c496b88ba10d2078c4e501e1259e0ff81fd033a0664178495389c2250e22d8792927f021449f492588321094288491b84ca0bc248ac46309c2227a40bc4650ff709b42f247f7824e07123fac3cd0fa51fce39c874f00d60294081818d03791f4e02987d28fe308bc04647db837a071403b81a903460f343e9c05505e11e96041843f12351e6e11780908f1f1184270852c8f1b020c21f817f007a02623c0c0310f011cfe3d5873e8f0317743e480d501151d561fd84728bbb0ff4239408183f23a1203fc07f001e0202286c43709050c6634d850281a30134483407381a201cc18c8df080e701cc22385f91bd91316262827d13a11316206898c815f021402d826f015d0c4632486c6835f0c2407040f189c618ca068c0d100e603c40d780f10be638520d7c44d0be638aa078c447089217e470f40d180e611140d380f101a2111c0d786c90f0202140588271043e02b4007801b04ea28ec12989671d4a29444f185f70f1d06be22281a701e202140588271043e02b400f827509c2255429882530622177421a850d147601cc07880d1088e09d44aa8253043e0c643aa8a3281e3111404281a7016209640d7879b11e2131410f80f10f0213b41d58be3185e05643c6479b888a069c4a141af80e6111422385f9035e30a4078446b9ce61da216bc2d70f6a1e6a0d7c073088a111c2fc846b128606bc0d58ea51b561de618f8a4a8ec71c6c4d3871c8ec320343b147558de638b218cc5f300e503460688e150c02388a068c5f70bf2385a039c319089e01cc0688d2c8e87021427681ab12f50346039831901a211346f045098e720356406874281a3021406a8275088a03440d380ad001e2cb21d7c3df0869034603980d504ea11140688c2b18621b2412983af19be338467182230d262d4a1d7c221146d0eb66ef86931bc908360188b9081a303542228bde80e70c642848073089a113c69b407381aa09d4068814d12fe03440a6850901aa0c642278445075a08340b0815902be329c0398ca4841b) (q (ReplayFast.packedGroup 6 0xd045ad4aa9965e2cc4552833315512cc65978337067a2cc25b7cb6f160a15dc5804dbf808e3cec0364b39816e00dc7e18138965f2a9c5978349167133866df8fd119c136fe59e822f19992cf66df8cd8966f089419cc33916862cdc1998b3c86730ce459c833f16610ce619c834b165d3f7e22580a69fbb10045c54fdb8bae0fd27eccfb71f72320a7ebc1811fab1ad42894fd383ee2c727e8c23b1b7d3ece7d9844908e53f3e3e384749f9b34e47058da1139339343a684511391076e0fb82bd03b53f2e3018f5a9f4b1dcc3b24deb9d823e943a780031bd53f26023804f189103e607c802c9f8f159c1fb4fc58be617fc7004fc38ece1d1c0484ccd847e33326dfc233047a36fa670c235046233827e0c04701453efe28e84ac877709ec0ee83ba9f7b17fc54f4fbb809e113c0554fb987fe37ca7dbc3fb080232027dacdff032234ca7d9cd371f43112c2394b6b9f422daa7d8c42f083a180c2e14ad38afe2b4a407c79d101d2dbe2c8857b16dd163e2bc858f0b262c8a7d7c44708e53eb621784251f57198c33085e09f53011c0364fa78be622da7d2cec11f47392c4314fa19f423e8c2c98585163d3e8e7d08b250b1a2dea7d0c58f0b2a162458e4b6b9f422dac5b4858b16e12dae2c3859116d53e865818b050b062bfa7cfc5ff0ea90406009800f02013e7622b860908f93e6e2fc84749023011c40841978da2065a7ccc18d0a593e5e01e80789f2b05747408e7d0a01105e26c8449082d3e4e1e887f69f2312f41f94f8f88962f8a28cc04f07cd144e289841d0a313e3621d80989cc701e403d81e51cc53e2e01e8ef09f13116423f4f878312091404e4f85802602627c1c315040d3e061e482a89eff05a44c343b5809e0ed23edc18d0352068c05589c504b21f6c0da82a29efb13b40cf852c9ef713746a54f7988ca24f23d4c7a90fbd3dde08e8f75879a07127b9c11b007e0f041e483cd18761f4c05c8de69ee3066c0564f6f90f611d2090c1211edb0b040704f6b8b3e08627b4c04d0769329e007801b09ce05cc0a48987013e14541d083610f55257601e8ca712b93bc62208ef08b9b11944ae45c58b8a107c2e647e983ca080a3afc75f0fd119fe27681468cfb19f433f843487270e4c1f5427184e206940584f67887e05fc2884e478072154c7234f658cf20c827b1c05d08be3a4a1dbc387076d03661b980d89ec33d845828b010ae22bfa7b0cf610b1615fc5b34f6196de15d45b54f5f8de20c0433487af8f5e0eda7aec44b08e63cb40534f5b8b4217227acc67b0db13d5e21c847c92eb13644ba4f5589c2118421a4f5380721fc27a8c60708ca17924ecc11f13b13d3e12085531c853d36796898c9e9714dc2374f3d82ca3cf27a4c7230fde16d27a3c1a703853d1621785c69e8705a47a0c4e70a21169624e84a30b493cfe0bf8eca823304a408c82f09e7b067c0de48a388c2228a79dcd3f0e6d04be3bd80d50b3e08bc20b808f025e086279cc163033e30ca79bc19b03793a862e685c70cfa3a8274ec4ed1d3936c61138db09e6b118c0d380ac9e6709640584f31833e0702797c3d103893cb63a987d09e5702dc26e87c49e5308a42f8859f0aa63c9e2d981d71e4b1ddc3fc4f238be23b8e01a8ee28e7f1cfc3e84f218da214ba78fc54d03f2089c7214ee39dc61d5278dc7390e6e1dc43db81d70ade0f9a78cc7490e821dd43db83e70af615bc0eb4ea9888e00c478c8ea91e353c763dd87ca9cd31684303826d08ca02bc73485c69dc73b8c3e54f1b809a1ce43dc83e70af60342723c5b31c8e023278cc0310eaa3c5e43d808c9e2b1f244368e5e9e27137420b4f11834e2cfa6b3c1a71acd3c3e01b808c9e1b1d343c34f0b803601f210bc223089e085a784c5a10bcd3c1e3288ebe90bf1a0442f4e619cc2075a64bc12313d10e2e2cf8c9684c70e2c13141ad835a02b2782c5450c653c0e3bd82149e03167c1118c9d0b653bfe027844f01493bf625b83f29df707bc268418589c206144274ef989b23bde5f387d69deb167c11182149dab052476a81449133101c22f805707ea22641f94ef380ae0f74203865c9de3092404d4eef83e2074a48dc0ad1d260e9448d4eed84b23a4a775c0bb02913ba621a81490d120ca2773c4e10a1d3b9639c80d5185d3b8e39d80808f3f0c8430cc79f0c313b8626f81349cb7167c11782191cb6023a766c3dd1d993aee01f8eba9dbf01841784edd90c2029276dc0bb007e129409180e2892b12bc24a4ed9814a39440454ed78b4233de0438cf69dab0e843d54ed3808e01aa72ac25d1ca93b4601e80989d9f39cc39340c5843a074c06287249d9b16844b54ecb8882092404e4ec983222032762c1e5061e080a760c451032202a275cc1a708c624f275ac465015e226c49e4eab89be244a615c46518553aa606a808c8b4b1694750c5a30c6538fe12e8e3f131930ee0708c3b01c53a760cf81449d1f02dc0a788629d1b0f9c743c2590ac61792740c2271899166e394859a9cd31b142f24e6788a2294272cc4cb038937be2288dee933b081450b4835841a267439b40eb87ce20d44c640e581d6004c0724e53846607d4727c90d0a12241a71fc74f1c6f0354718c221011938be0ab83269c4b04a40e24e23833602ca277c4ef0c65388621e85c3075f1adc35280f1075e18ca70fc19b18dd38761cf87aa9c37) (ReplayFast.packedGroup 6 0x66c69c4c339ae205346f1815f02a2381c6d0843f0f4a139c0ce80131a4922262f6860d04ca33b44a0818d029a38040208097048a3a5c3c28de3203e381c3e381590e9a36840cd88891a723e3c6444941829a25046b88041186640bc6f14c338082053474c87a5083a381c61981591b4125060a689411bc6057c0a88e071b423fb43d24941829a0f240e042658c1a38042f682651a72112c23987c90f8e1f2c06a874d0e76352c6448031185e011c0a680a500d6063408189411bc60f240df4eab94a2077402380a5006201ac07683911fe925060a6815502b605846d08d711282381a6a5c60d1c02112c1a18c151832352c6b880371e1e022c10d814d02b6378c1e482a304b202a40c681c09a9700fc08d8077008a029c0528259031a1fd415181bb04360534047429984da3d8a132c60d1c0217b460a8c19053200c46a584770f921f2c06a873b185e3aac081806b009a37e47b189af04d209940cd81131b42053c6b84eab829a071479b83c91b4205546f14d4b8c1a380414c85ed201e412c70584490a7611cc70787c907a203540e2814d185d0a663068e0119123ae47058eab0a76352c7078e0707a23abc09381c51ae20a6447a814d006e1d9c6f1874716b53aae3068e0119123ae470584490bda11bc3e48761024e0a6675c8e0b00a20d0c4f48d71053206340cd8eab1b410a660e1829913053cee79d806aa09b07e4644504b834e3d1c23182990161403e018860d1c0217b4081900f1c163cd408880451bf201ac39f8faea01f183470083430bda305460c84490a76352c2398e0f1c0e1f241e88eaf025203548078d711e1e086c1515049808e00c423987c90f8e1f2c06a874d0e7630bc052806b029a40de0c68103037d3f36676822b1bc5248601a80808fb70d0c652478188a610141f6c05707e90d0e1a1860d1c010d0e1508297182a30643c08c89124234e41a18ced00720fb470387db07f637e40938ef3038a05340b4808b1f9a1d023edc039089617b43ed43ed9832305414b87811912248469c834319da00e422585ed07da1f6e23987c901aa40da1f6cc19182a0a5c3c08c89124234e41a18ced089617b41fc83fb1bf2015c0938ef300f2382c01f8d4b204635c21a1cc19182a0a5c14e87811912248469c844b03fe0a842f6803d0f1a025c8188e07029a05940bb8de3058a36846b8812707da0d0c1fc83fb00f2015c6fc43ed853a1e04644803d0f1a381c04b817702ca36840938d710136306460a8297124234e422583ed0a7a352c6fc8e0f1c16013c3ed434389ba11bc3e487d90ec2140c61a868f063a0d0c19c478185420a5c2f690491a723d8c6fc844707fa01343c084730f961cec0f881c5020600d40374781852e412469c8f631bf201341fe844705420a740f885ed029a1e046768d1d02fa05940bb8e071bc636846b8831f186a00cc3b287670e761f34037846f0206352c7a38e0aa09307c42f68047089641248208ceca0930a740f885ed2092025c0179046a09307c42f681771ae200cc823c401208b112c023847320871cfc0365041880240fe239873f120d40f61fe85dd0e7e034281dcef31c1540e601c9037844e0232801c05112fd3a2e01e8e449a9714dc29c8e010c2a383a490c05103fe07f444d8982921f3a2c0474095824e02541108cec91eb0f2448740958436305460c803d0f1a391404d8e07012e380404a853d0a6e05dc0be816507da383c7058d711bc636846fc8eb91a72013c3ed821f1b911f6e26e8c95031a1f6c7258d4a882300f47689003012e1074700821b111210440938d7104360cc460a8c191242368405f88f5138a0a6c81ac19d037523d603b801b00aa05147ba88f4924300ec15e80b709ba40b43b487650eea1c940e980451241222660a8c1902363dcc0e24411883a305460c83d71bf2015c0058da1017e0fb4444815f1ae2046c637819d1bcd0fb629b83ed1c15002e208800b082640b418f8769206739cc10c503182fa40be1228096a05b0c7c0ac8138a05710fc0b98ed0817f02fc0cc8144a0530c24162502782fa025a812c1570269408e7b78e80a04314dc2248474a03f11cc04a84769e8b10747a2501d88ca01742b383f4a03717fc23b492b810e13c4192892a876b113c1da50198b4210f47aa868508693a36027874d0f6e3a3405347bf8b3e08b418f87bf202f39cc7b550158882092c04e4d5d88a63572799ce4d1d0604dc109818d1e65404e3ee85b2876b1edc3a6804f076a02947ccc4ab1f31404621b847ca01f09a413281191136070a806c453080611fa1f3c04d07cd402e110900984ba22da803c23b0119401605681c300b2016c4684d5d8876101423f47df8a0635743ef465d8c5e187c25445c5883a11fa256c3dd0cb90b4635985c484c7098c10c4111834e26ba079c0f30959042608882d102110bee17d8668a00710ec7684edf80be3b7a800c6471fff0c3475f4f4182e63d027fec9c90e813fee229845509713fe615e823115493fde270845b0a553fd61818e5c9fe705544e44ff180960bca440c88101153fbe300847692d70f744b54fed8026261a7f5c05d08be0fca7f4c5fb08ed24ae49581489fcf115423f4fe59d06084a7f1c44f07693f8622584709fa306445f14fc3847a02325adc23d01212cbe0c380e488db18e433443518aa634e21a6ca3308da28c21a0c34d06a2))))) (q (q (q (ReplayFast.packedGroup 6 0x2012037c3c308ae0f0c0378c8904ca37242f6809504b20fa423f843b19da049c829807e87d30f0c0378409191102561e1806f1912025420e8794812b0f0c0378c8908120f0c304806f191227447058eb91a7209946e485ed08fe121c21d8ced024e01fc0f88a691bf227a404a83e90bd621ac294894b037a0eac0a6828f1d12023a1f4c04f089e158c2ea852b0a6212ac0c6884107d127a64f48a5e94d301bc7798c8893a30f0c0378c890812049c4138e0700de322403f83c304ca1824707853914be27444f4d03b14d207a44f4503b8afa15cc5368a671f67190c25f49e98d8a1ecc533861f0b1212fc53649d194be01fc02b83f503d2156c1018a67062e1624536468783d2080a1e1ce0120760f0c34384e108c227a469c806f191217b477990571bf11a1e700905519da27a481d83c3209a01bc64485ed1c161a1c3a087c7011e3c3c23a8fb3029a35c429d83f90236383c25284d50e1e144a343ce0b1c02415467689e91a7240ec1e1904d00de32241328dc90bda305460c874d13a203543e484751f6614ec1fc8e0f0eaa37e402b845d07ea0fcc2b584b711a21a1c0c681910eda41660b48da093a309744e8505787f61d541da87c6a0ab380481d83c300de1e3464449e99c0240ec1e1806f191227a43c68cec93d341340378c8900a211941328dc90bda305460c8eb91d6a24f47058e93024a06340cd82591b42137c4068d7113d2414e0f88e90a07701bc644844b088e34e44a08df887873804703806f191209946e485ed078633b482985372076382c6fc8eb91a723d3612e8f4ca0a709946e485ed13c711d4444c7c901aa412a1e1ce0704ca278c30b8da100de32248268e0104ca37242f68c15183222243e487cf0ec2229409383c3038607140c681771ef635c21e1c03d07560f3c1e1828f03e232624f1ce0700de32240b28d1900de32248298d391c0209946e485ed031a067c705902113c61f1a829c19b1bd941467798df8a09b01bc64482651b92086c1108ced043e409c6f148898bda41344448472a04f00f48134f4d9e9a1d52827cde3046e33b281dc537207541360378c890bda408481d504b807238c271bce370f914106225804703f6410281ec6bb0c653fc622889349c3301247f8406f80de33b470c82651b9200c42f682211c621d1439d903d0516096412e8d3920963d8c6fc504b80de33b41329043841a372281ec26503f63722817c05d005938663c480d504ca37240378e1919d93a5e25b856b05e111ee0b58e9680df11ec69c85ed00de3804225902f0e9a1f1c23984011c0140be23d8d3900de38042258265126a3722037c43b08ae01bc23f4fd188a23f42816c25d203f240c786828aa01f18cc47d83e11ea93fde21d8e989e67137418f8f329b5b10b42f5447b80de11ec21f8dad04ca37240fa806f1fee3e247004ff780c60ff44ce4dad9bf2117c02e8fdb1ec5349602683fd1fed11ee703806f006a09946e481f50bda11ec70584d91a4a380429b844920421f1c3e587c10e7636b46fc804d07fa01b26d6c45f00ba26bc1f9818d0956149a692c06f08b210ec23f447b9b9207d403181111e6a069c6fc805b08f60ff47008cc988763f9a23dca1704160802037c03504ca37240fa85ed07f234940378e0108f633b46d68d391992382c0888f351bf201147fbd0430bb93fb6231900e99930fe46d68d390a6e14ec7038e0f123e10fc0bf800f19921094492851509923e3e38981c4999309946e485ed19923a4a6d6c2651b9200d40fa85ed208911ee1328dc91c0200d40fa85ed1d2240f4718904504b237e406a8d3908be01743e480b308e611240d38e0a80df34941328063040a156c1fc806f19da09946e4803503ea17b47188e910e8a096439d806d008a011c4bf8d3888f3381c6b88f7b1b4101be23c847b07f200d41328dc903ea17b474c8f8f1ae201bc08184031bf201346d68d391fda3fdc0e2817f1c0d36b601a81f5089e02046df873d031a22946d64ff782063fb40e181a71c1614e43048e0e9fdb0eac7f6897f0162003c0da8f8c9fdb0f5c1328dc90bda096414487890f161dc4062406f84ca372423d8f8f08f20fe401a81f50bda3fb47fb8d39080637e4026806f0e7a22943048e0f205a381c29c8e0b034e02c480f81c2a05b247c0bf800f038a25fc80fc3ab04b20a227f6c2651b9211e47f6500f834e25627fbc2651b9217b4038873d114a3fd612e828a9fdb0fe401a81f5182a306426684031bf2013403787370f6e3fb469c844f0a3228742b88a229fdb02bc13881189a4b099403182051a493f0618582c49f1f086c6a5c231013a05f46f14d2584ca37240fa8a1a999309640fa87da9283017422f8f63080e3f6a3edc21d05161e24452877b0f9e0854207847284cb09943068e010fb6250222dc45b199130ce2598ff6931738044a0c40119111f6e13283f90fb522261fd8df88687137481642659282378c1328ced0c1a38042f6834302ca05fc0bb8da11c0e35c444487c908e640843aa844b1c1637e40888d389113137405b8761205910464c585028687099467689411bc622241a189fb209a1e342088e06928322241328ced068609140be89fd13f607342ad8a0891130994676860d1c020d0c2f68941111235c4619814d048a025c01e8c89031a0f2404e8d1d0546407c70382590f8e054c3a68da11f82) (ReplayFast.packedGroup 6 0x43528a3c22f12193a5e22e871f0e3619bc3698edf07e63a5c1fa40f5838a03d40e051458c2a12128a1c66f05e1360e6c1808c949702343a48e7314953ab608d8eac9a7f063469f4fe5863e05547f28daaa2830964051c18d014544fe211841b090526f61ee896b0bce3d5427289bc8eb3128c3ac407183ea01c48254d8783e2361a89ec31f1fc93f560c38fd4a15f05a4857513b879644e60b381bea26f12942894faf823e05ec28981bf1f2a039225ac15d0d262312080c4b502013c5e78b8faea26b15bc39b87b7212544ce0c08512a26317c453a4861831a2182841c169037d0f0e84183c2a25f1384367512d88c6069c05948d591aa16e2895c4ab031a149a894c4c90389420e0078013033605948415127815a006c07083070375449610e828aa22f112488b5123996a1ee2890c6650cc214ba88fc0af04e211941598307054d447611c869b0b71177e02e85dea23714f423b51198d36056428145df8966069c29783f70bbe02ca88bd07d1e95445683e84729e9711247a5511383363dfa888c1792149443e3ee85b8a21b0e641e9510b8cbe134a880cf5f01c9127e24f9100a01f1a84356900e9e67056479951098d120cb2883c50f220b12f438b51038ad60fda880c0bd092943fe15e81d29383167c4e050fd895e228a4b7c3b112dd1a3636a868c9dd705ac77547bf89be1efa87dc59f20e543e6184836f058943de01e843f1da2026c0c4824ea1eb1b4438e41158306025a05cc03f022a02e4071416d82da0522879c0f505e1432e86587c6a1e3167c1148214a1df13743df50ed92763bd286cc45f21b1431623181ab218a052a72fc2231cbd43ae12c8f62a1d3167c0eb90e79e4a16da4b7c2390bee1a544b785b4a1cb21b43c450af89ce051a35dc43f215d03c687185110d7603c2871c5150a26128c07841ad80b206b2870c4dd02ae140a29ac6610cca069c29a50df87ba102c41b50dd87920e0286dc41d085e172248dc05b12354366331866500ba0fda86bc19b028d328e29b853d194503ee1368f5104e2168423286070bce03ec154862d07a21b6286acf1708e5434e29484d0a1a3198c1fb50cf848e2012866c43d0b8610bc28750cb8892137c39150c985720ad40a447ab8f560522863c53b08e1261e0b4819b130e431600d80ac82eb05d4273851489df13c427750c380a20252860c889204142fe06a90b8a17b107421785caa1770fe425650b98f92408285bc4530a191f463c187d09ea3118c0d380b0884f106421385ca9af71874314855c854f226c6bd40fb84da11942d08f511856179c15382a9016203ec1d4830f1c7542d633280fd05e1044e0bc81130375081e15382a9061e081a846c43d0d7a06044a650638c9215721ddd0730f8d076e01d81da85fb0bf41dd4db1807236c246cc08511b1329e10e906290a7055c4294b31887e329a1a0c34116613b2626f8ec89673053c59c4e478482391a10bc04f042d410621d84829f7317fc82049178486245a5b7c4011f71163e2c78b6e824300fc0904ea987fe3aa27a8c26d1ea119e6220908c8a33113c28c438f871e19e27e3c45d1f8d3e1e21f8f86a16710ec04e4f65871e3d92138c46504e112562748494830b10fc0c24c3d833e30f261ac15318693e561b38f9481b3193406c4805887a2012156c3c9055942c6390873700d942be273896a9db705bc76d50ad88aa39b2855c4e702d214520ccc199037542a63f785b68a4f1364293506f880641ba853c163033a415c1cb81bea14b0f140e250358ca2155a202c4050129015601f80950236058c02a87f52069428e01f811b18951cce39985e0a14306741e081c0a13f114c2028826a13b044c7b6509b824e23d275dc4071d75426629e8474a113112c8445097807a025a84ac04102ee025a849c44707fa0f9a848c4371f11045e0b38323033a050a02ac05500f2045c03d405580aa014c6b289c500fd423e0cf84ed02ce0512846c24b0135422e21b900c98ab158c62a852ca11317c423950878f9242163bd825d1de9420e0a29081884a02b283fc7730ef941f665a87c89cdb10e47364e319ca23f42038c50900e11fce02387f29217242c718507b889214dc238499987be2662838c03520e141e64208736a0ef183472b5075806208342849006a0e70f5c26c844d0e4541c60fc8f289e7313b479c408180620202837c453090141b60fc8401006a41127a0c43f1e8141ae0fa821d008e00d4831806ca0d312cc267506788a20292832c041013d418e39b874d0e721dec72a506188aa120a82fc5f10ea941760288c2a8bd30d8470e45e38bd2109c2f1505b8882027a64dcf8d08b2326a82bc0bb0285415628f80f2a0a70c14236504d80c6081a0d8c0fd036140ee26580e0a04b1dd43934f95860e3d7e3268ebe931f06044c7463b8dfa0bee31d82fa9e5719dc1904ee58cea19621cfc39f0bcd39062ec8eb29bcf068c0d48de6902320446174da7819a3e521f5c81507d529a601d8f2a94bf39040ec49e98c6e3d7a4e8c3a71eb1214e26e902510a6023a4c7c6b50a2919e633c865891c300c40238ee500d921c61ff83b490d71d043a687491ce6369a420c44f1d1920f6306850c8e571f742da420f841e1caa402c6bd0b911c2e41f883d00590fa6189870b10e10f0e0cd8165131e026400d88e0851b100c2424265851a3a240484095807e)) (q (ReplayFast.packedGroup 6 0x13a4275842f08c21b443018fcb0b8e17843558f049caf092c685c6b31f95337e7ed8e56998318142414ab982ae30ba2a3c031012107ae0f585470ad92ad638a8498956708cc11e8dbc955305540ad8d0a86832aa41a08ab915660cd455a4ab9868e0cec55c4b638df21b8c5b14cb999be32e40a98cc08b47168c2a54f91898e3e428dcce93074a02b28dac43d0d623f2a8d4c1771da145f60ab808aa2f3055411b8090a14310ec83047ab82e6139c21f87a50a2a42843d5506788b2120a7f0c04720cd3f7620e84828f071e0c10c4db79d661fbc7418f6a825f03543f88005025d103e2f880390482391c20790d49837017422f83f4947f05ec08f917c826b1d8409a40d1807e0342100c2b50572066c0b1814281a30acc15c811b22f1010e1598c15008608045f680d117463f741138039011a1d243ba860707f646745ff8a47146e21248da824723722f2a100c3f904022e8c1108fdd147e014475c91a9012a303c5ec8fe1179528fe1008ba317760b4612e91c8808730540218ba3040311040688bed04022e2c76890151d3205945fb8bcb147e2f62068c0d1056a3b2c124817d02ca28b48e28bf68403018c17282d9056609d410081f505a2284a2efc1f523d90b468f58bcb202a46e2068c0d1043a2fb2068cecb02fa08945fb4043844e30542ef803700862eec8a480d10bfe2fb2068c5df006e010c5dd91490bda18c431185a10aba17ec1688c1b1b6e3032021c5df1e1e1d1439d87410f6e030c04491cf1716010c15b8bff01a2424c0fa8563236e2fb28e7c0511d7246a46078bd91fc32f940c68f789d1b0acc15c84308bbf2f2c31886230bbe2fb42ae8fe094a3112c52845df8072023406a87c90e8a1cec2d091cf181a41ec60784611d1a2e2c0fa8fa901a22eec2ef8bfe9d1b023406a87c9181a41ec60784610e823ae45dd844b22923bcc2f68e8d17fd473e15982b902f6473c737c03f1cdd473e1598b8b00e2040c8bec4a501c93f865e582d91fc230348e791009fc300e404680d50f9241ec60782d11e222eea168c039011a03543e4907b181e475c5ec91491fc217b429e85a108c2306c16886d117ee45f42f351cf848e473a8f8c1651d95475e27682b50572475a8f7c461135947b60238ca71f51477e0fc91dea3d7110474c502f83f2287280ac17d20290ade04282b705720f74817432582d20c928f4c5a1087a3d528e8d1d11d250dde15a82b3048a0dda8f3c1651da1479678c8f16a3c7089c72751e1808e329c8e951df83ee2e228eec2271d510dde1e48376a3b7011c053875123b31cec8e951d7833e052a8eac04723a7100473a4a5f94be074c2c685872291474612c91c8a39f0ad415986bd03020dfa51fc2b5056628fa8d4c2b5057246a28e6c59f1c8d472e1108baea39317fc4734f0d9e1a0a1a8e3c401142d471618f8bd8949317fc0fd8d2494830ad41598a4114920cfc52d51c38bfe3d32767cecf1ed5332e0418ccaa38308bc8dfc031080217c486a41d980760762665c03d199546f621e8ecca3771b4438d4a3f857a0c7c51f51b9857a2fda8dbc26d08ca168430385e4910300dc4404ccb856e0ae41ee8ccaa36b0f7415b82b9007e332a862c4ed21890c9627390c882db02ec192816ca3671d043f848ff875623fa08ac0410229105e20b87c91e9543361128a308b4b1844358843d219a16942e14175887a05d28d8c0b71b6146be01a8241235b02343a2873b124146ae1fd82292027167c2a985f1202611ba8d4c19b015a10940a551a78aa629d28d2c15516b700e45ad51a3844e2f928d0c18d17c91dae3b587e4a33f161c0e9519d8b0a164c0eb4ab795a22a7c0e78ab6a337236c0e788eea33318ac3604a5f82b60af452f8090822b091408a51978452075a0d6c4630359418e1f0841b085a172483185c6a32b089466e51399f8201fa6cbc14f1b2d42462049090a07b066c89c4c95824e32526abc66509a11cb6396815502c2355a0bac6bd02e91aa6354903c869b0d3451b4f6f9ede0232555c425083224944a48514951b2ab4546851f1555464e0a5818a8943128405e80e296e3163c5b88b6d0afe2c0a8c8c137082a08628c7c36f01cd463618e8212a2ef05e444b4fd5894a3f52069c17922ed01960e9800700ca034a8c5c22b1bc946261158ddc880b015c20251518812121203ec057080e01f472ec4bf09a932c60748cb101c5328e22a915086070c0c0238a51014a077472e4ca18176058c0a44c9f9946327c29d8ca0a30f103c10c518589c205ec288518382f20f240e251818d2e25d28bfd00109a945f612c8fe485a3091c168479388a61e4a72ec0ed072239728bdc0bb22f3058c07051778792225a8bac6bd087a172a8b9c25903e20a9275dc0571d7545c61ce85e6a2d7099c8b54481881212028b7c18d1dfd45b62048fe6a2d709ac1784daf82c205546d7516989e610d28b3c7ef1d0643c27a3c40307e909a67a88269034e448479a805b08c6046415383cd1e8d45963eb89749287067c4a1516388a21c8a8b0c29d14e9076615e81d8a2bf18ac35f515d886e145279dc0471e75456e33085e2a2b3136427f51578c1a455622b8482907b115c41e515388963e8479680a8a203047c0bd84a5220244da3d5c0130f55454627083b4918b1a540ad88c4a29f24342848ed2a29b0964151514b8cbe198438e51498896) (ReplayFast.packedGroup 6 0x2eb45cd83d7219617725c3cc27171e2e545c383d72196417a613c0311d521004613844921a9487e8819215187217b48e68ba8a42b16ac303804317e5440e881860524293c0e7818788a42b16ac0218c069ddb3bb414547dd9cbe1f7482f5185908a15c442851038c4618c42ab8c1504ea094490f4a1f9446287c2b88a1ca0fb09644734fe5a0ba2fb27efc00b21dd3d862eb8f629727010c5c98605172d3d5e31886230ab93ade12c8fde9d5700c486a4e3384ba2f025dbcbc7176e29061d88a409b5b14a41d480fd0db218ac25c4391872203b41794133808e112c0468eab1c9d00363bd8cb5001a04cc7b54a6d94da29bc36e8a709b2f088c1178cce944f1b745134d5d873a1b6258bccc319d2054c65d4b0f8aa6381a585c2231d6d2a8e2a98cec9533112c90a4a9795462a6427d84f7152d2a8e5878b1709f22a8a54ccb0b153132fe21c879492370bbc48d4c4583f2311265cc41b085a172a1cac521072a3b9265bc58714152dfe2118dac96432c845714b7b80a2260a562cddd18fa0ff46ed4a95952a2b125b4cde3043e33621c7cd5d081215b45b442d385a60e3a5b8c4410b852c9629b8f5696172c2c27e8b169643106420e853095af08ac7f24ad580c21174881475d823e1cb63ae8ad50e5a05746cb4ad58eba32e2569c15d1ac503ce29180f295872a841d68de295431a5c34a8e068b1f2c945b8858f0afa16545904a9d95422b0c54e8577153d2b0e2c88ad295432a8456b857b15a92a5654a857d0b2a2a7254aca950afe2b0a5bcc5bb0aad2d9e1ee856c964b2dc42c78b7f0b022c92562cac51542160456a4b1d8a9a2d9c58e4b77845a336a3aecb770eba32dc0ac8cbe8ebb05443ae4b7782b61cb25b6c6dd16312da658d8f609647056c6b64b1f8ad615842054b1b963615cc2c6858916452c6e58d857d0b022c7a58dcb1b0b2a2de25b3c58b0b06233258ec8cf13ce161c4e74b01a0fa38cc5bd918516f12bfe018914e8af315e457f8b01164215cc5814b018aea16345b64aff8af22c745b4858116ed15e658085790af6164c5b3457996022bfc2bc8b1a960315bc2c3858516012ac6121869b1561413e82782390476336a91bc4c307ea12e20f1c1e703c53aae3a2873b0e821d347554f1d87f61d5478e8fe2a43b12ac293497380ae049c4b95025a04a075a0d7c07f1a2206bc90e5235824e015c2038f96a4671a4c4ba40b5816a1c8266fc05d08a6337c7b1523188b21432917c44f1fc603ac255842f114548b603683e70af61772742c57b1d0942d622c8e6c9eaf112c8438f9a83c7078c0164e718c1e41ba3fac6051ead07f604284651ce104060938ca503fe07f408081a9034642d488589c482033294093912103861fd41e0807902022712915c03500d148a60fb81f918f1488e7248212a3b318bc31484f2a2d300d473b45498b3e1e0c2db41c98056072431786290a9245a28c2c57b163d41f683e9185163a15c459051858b1615fc5bb507d8b2215dc2c18b1a8d3b39ec3bf418383061a72774cea5065202ec2788ee89a0711446815065832236fa3c1c7830ff13f6e8cb8f251cbd3bee25291849dcf07e44704e8f833624f2250c17b1d1d02e651f84a502f602e425084b91df53a3e08f8a3f226e3abc0de8367060e392e1cd83d298a73ecc26a4b4f9d1e392c7e8494389da250a3b5d22323b21f2a293cf7b0ed6149a5a4c1f921612d1e83e905e95cb0ed4217884095c7115423e480f88722262251c4a31dcd1a76220824b20c911ae629846b042519de2ed852e864319dc34e880f06410ef60f28fda87730acc18482f0859f0ef416783b895c32b845a38ae30a462d3a570cb4915c214745724b498a3e14845a450b187ae01341fe90b0a44f01748964e65806a07d47324cc1887a475a3d5cf870f55226622b8cc0856f0adc44c4faf894a3eba35dc0870d752ad61898ab486ef05f41bb5077887641da72bc4411cad489622a850ca25f06a4897513782f644da29ac4630a6930e60218c3898c311846304ee9810e3ba2341c6830869400e14b90028a570a342ea852aa447100483d508180a2066c8408e1ea44313847b34c4b8082312a075c04f0da211842f385e104b2158c075521f8aa628d290ecd111875486e23280af04e20a9a712c3cf1c49065e2308196a433000472a52179e72364a45ec051117a3ad2484c0351211168e2b385a2a42b11cc39f8ed2a42703543e48401211139a6615805d1cd1398601a8e611f5148463998272a41f17843998684a41b3bb445b520b8812183c7ab48a78756229a904c459130d481e39a84d29a23004c688520585660c2444d5203823605e40dd4e7f82ba39fc6265201a402383c2fe8dc8a40317cc2f78dcaa3ff05845ad4fbb876a1d027ccc41d08323eec7cc8fe2a3fb36246e381911a4d47de120806ea3eb0e641d281c29fb70e9485a4295852a0c3c8864297824e102403f848523ee0b7c18b84d509a6122c7fd82971d7201447ed84b8852f1024093807f090a0a5c0f291f504e547ee0378235199d47e62a9806ea3ef049c204807f0fd212128fac399074a252a8f9c44f203d1fa614b87e8a3db11048f34f0d84ba3c34481416f89ce05bc288416d89e205b28ebc6b10a29473e757817b147e3e5489b510784da313a807c23b04ba292a257c4e111461b44257900f220d471608f90689e0b))) (q (q (ReplayFast.packedGroup 6 0x36842fc823b1e2e43546cc84490222367a151c14f006e05341e482a3043602343a2873b08022d0c68d88f5020601ac5acc04518552d0e04687410e9a112c023914f153340dc05242a38e962d6420085ed07920a8c68d844b008e2a647d081030f8e34fc0df42a38bda0f24050827504da30ac151804503e2393c81f844916852d665ac86b50e960f242008b951b42368c68d85f517312d663a58b5908020f245ca8d1b1b4217c45ccc0471eba45cc8224b9584da0aa25acc3c921ba1d2c2f6840116b209b46158b3f05463d8c02d81f1240a34945f04b599a3636845abc22f22912d563038f5a968708bc6dc8d231e2236425a0cb5516861b745a04b558dce1b845aa4b4596b22d143788b5681c7463c0714b938d4e17222d9c59f045216ca5c7c6a7049632e235cc69f0d562662353c6a70d7226625c4cf0305150b2632682c8929319f44a440f781ee48da4f4c38513d1263e270898e970f112c3f94b8389b2458a006c03b00192e0605b902496bb39ec3e6907a95eb13643ef4add846a36f2567ceff1e5a417a566c1fb208d2b067e8819109be02dc09ac1350e9d2afe22a84e908692aee5668abf15821b9455d4acd959e2b743758acc959f1b9c37e8ace955710e47354a5f80c215ac1fa4a4b8bfe112c8438472935b0af452f49259ea617c485f485f8b3e08b461b47af8be241b23a5c5a10c0e433a323c039235918e6026907900d9157e29e8fe8836f118430189ac81e718e407981b70cd111b637e846c89930c4c24c446d86021ebc236410f874a43ca077c0ef021d0b2e09d887281ff191c18682ca81f303fc07c410d81de04321b1c36310bd0dde1bb8c0715ea3054526907117150e2e1e891ba86ef2bd460a8bed0c6218b431182b307162e8c7fb83771796157c5fb82bd09923034363869b0aa62d72264cbed07162e8c1bb8af5071e18b40bf850d090a2aac49284c91e5d0e2e5f6883d08ae0e2c607838f20c2107c5268b8b00622bd40448c150c620b94146856d0bca1d2c12c8a4a871730341c78483083e136457a8089182a18c4172828d17fe15b41eb844d0bca1d2c12c838a95eb2fb42d58043180e115c7364af38aba170a53cc74d1fc1291615e8a4494ef00e41138d8294ab0af45af4a4d934e2752520c8410e8127561c786310c46301c02185ab0abe154c89849a7871e45424d0c19b167d232e7a98e511fc11d8e36887628c27011c1138df11ce904c6263871e801b02dc11487c5001a1c943a7877d014a04c47b54481887612021c7c38f044e232c309838f043a08945f548cb91964054309838f043a2e72465c613071e232c10e8bf4919708a41c74613871e08a4465861300dd232e1c788cb0b56010c113822517520ddc6ee48cb871e08a461c474b845e2e8a2efc9a71219162636f8b288ab3011c80f42b985660ae4737438f8c62188c17282d9071e15642d586070c0a180c0218b9304122fcc24c81f70b1215b460f89210e721dc48b4854d143d16267ab845d0ab218142d58043071e181c5f981f70c060b64311849905ca08245c9858900ba3a4c2eb8a1e8b1300d45f982e505c62f0471982730b1115661c7874b0c460b9416c89a118722e4c306860917ea082424c88cb1852188c3188559187210ec2ef840319bd177e01a8bf503f60b941718273178a09742c4c5df15e6162457a49a185b2188c4d0860b09321d2c318862d06ee1b042ac8553056a0acc5228a4d146a29e453b829f067e275452a49a1871e0b6417282090c62188c2ac91df134127563788de4919718c417283e30ada0b6431184990412232c0fb8a1e9197188c3188558871f0e3c465860d17d9232e1c7874b0bda48544658a4113a929ce29e901293ab0e3c90a8c390c620b943a58ccb0ada188c16c8bf30c1612642ac89d4948330e482f85531e2927562a98a73146a29dc14e857f143d232e90a8c39199600f4318862d0c462fc43058c2d0ab21e34818855318461afc5fc869714f10e3e3a58ccb0bda232c050838f13aa16ac0218c1f1c6607dc02791f293ab30e431886230aae07dc13a82d905ca080c4d0c55314390e3e3a5862305b21814304849904ea0b6417282030c4618c42ab863105ca0e3a465c74b1342232c8018bba919709d401e808305ca0b645e08051119607dc10188249343332c01e808300861e345dd85cd00a20f0c12c88cb17fe2f6460683d5088e13741c5474b970e2eec3a585ed0ff22e8a487c4011d551d2e3a5921517461d2c61c859f0e9630e42f68e468e9717b4306860517121d2c30486050c1a2e1c2f681f708ae2e045208b83134227545e38c4317a6057448749d588ae26845c7874913a92e3e2ec88a505162e3c12e8bc2971f1a4c7594b8393422ec416c86230c5a0b9435f8bab0d26080c5124a418c5a188c17182d905660ae401f811b01c205340bd81790d7e0f4c5db890f176229045d0490f84ba243a5c0cbaf178a1fe612e88e68e9718145c385ed171e1d2c5d78b9320122f123a5c553172a2e045c18e5f0fde1fe43a68e830e9648648034b95972a2e645d987490bb2397a5cac1fb04ba397c872828a971f183430285ed17112e1e2f69103170e18343028b8997ea47345ce4b87a2063f9488192151872487c5c3907117112e1e23285ed0c6218b417282e30c1609b47888b3f1ec61b640cd856d0bd616745c38b81174e) (ReplayFast.packedGroup 6 0x24da371c6e30dd21bec4f946e392da1b8c4b24bd597aa25a4376896497ab1bec37a89f097a71bec4dd4bc790a21bb442a4bc5885600a40a68bc51daa377c0ab8d92978b10ac014814d02c2055476a8d9c9787113c0f14bc18f66211a5dbc57f10a12ec621584230a612ebe2bb857b119d2eb62f6842d084617944ee8291119316444644a698c861572475c7b31171236e19a833311b522662c8885085d7198c17582ef0cc223aa444c41b002e026c1b480988f3321043e343d59132380c3cc90df1112372c44c8e030f320f54677840f175a383a1eac3dd1bf622246e5905d1a76013c44c8e03088e106c1ea80170f4a3a6477891e71c1235cc7078a691b452eb6211842d0c0e0f8400b801f07ba15843d98bac972710b420d824717252eb62f2829120c52eae0fa90b08f330f743cc8dfb07fa322a3ccc017003e1e625a2c3dd174d222644c83dd11122d145d3cfd921bd2d1600b801f0ac2106c6778ed12352026c0be8d7321f2379415e882c911322641ee8e031bf617fc4448754913306c46458b4519de106c211848307ba37ec30688991b9641d47074b458836108c24180170f4a39145cc8e091bca1e4444c8b451c1d2e660be8f8c9713106c8ab4b458d3621525a0c22921d12cde6638cbd02a633ea585c08709ce46f255ac62123311d7e3af810891ab059c33fc19f0cfd21a621c860f20cd213e0fd88e08fab112486347818bf6372a343cb990faa35b2338c3b90d8a178224ac759092919a6173856d0e65038e07380e32001196e2288cc48c6f16fc38786c8821f0c54087449b8cf6190438186c085ab147440a8eb11dca0b547df44898d021b1a1cdc6430aad0e1e1cd839901610afe076838705e50436244810d057e126a243c6370dde19a2214c71109910e862cf8b888623170418843638a163a8a09dc13b07420d8a213c371058d06be01f81ae85370c3c14d83d28723190c55a41e18cb607841c843b98bc207b42f343398da2182c45184c10e390cae3a48e731de90ba601c8fc283d707ac2b683e100590a5e21b884e83c708ec12e900f0b3e000410a8e49120506c60f18409090a01bc093840900fe06c4105848503860a8414b82e904060bb40de8439197e183c7f3886907a612e41b4836d0c4218bc2ae842683c7049c20488d500fe06c41058485071e0a5c17487d31f2e070c15085ab1616078a14bc409090a049c03f81b103860a8410586870f01078e09381b10812121403f81c30542082c1c788d505d21f4c7cb85ab0ab609448fc8a3483631024242812700fe06c4304886883631024243812700fe0a5c07e81e30c42187c7fd83b9024e102403f80fd090a0e3c0f18621166e19c47fd8cbf08fe10ec1288429104e18743c0897b036238ec8148ce10656378c304830f0d920ce259bc4090c4b183424244298812049c03f81e30c4203f47fd861f090e0a5c3388429077206c607e8409090a0e3c093807f20061e047798e3b03620c3c0b381c48853078c30e8127081203f43108ffb197e11fc21d807f090a0e3c19582511616209c214878112f6175471d90290c120c5c18786c9166e2d02214c0fd03c618847fd8409024e01fc14b84870c3e0ee625c87b30a5217aa195cba70651078e20484850c1203f42048485071e049c03f8d1111aa0a5c21484bf09aa122c7fd8cbf1756209c23f8dad097212a420d843b0202067c0d4803f012a078c3e983b9061e189407086bf02f20cac12b8b3719c22d066f28b4116892eae84f897b09510ba62e282e705c60bac17481c312c20e744348bab0c42122c72e4bab89723fec2984869899e21a42694ba7872e0e844a548d58cca442a2e2c4250b891cb626e8159047e2354281410f83ca043a24ec1a7037d0a8e2258f6e829f0fe420740f581ea053c633872d029e0a8c6cd43ed880e159c1f642a3893a053c5cc815b054523d65208d98893b23d424e814f006e056c0a68ba71b261fde1e587f69753175438c4ba79b4248046d1900701aa1f243aa8d991de6367c224853b1743401c43d8f9a92170f2c8dd449d829e056c6c9814f173210f401b86bd211a23d46cf8449093a17fc7e58da30a7638dc23a449d829e2e648468d9f087a00dc0a6821b011a03543e484490bfe1d548e484731b3209741fc849d203a346a47ac14f1b111e561fd82271e2d1cb607a814f02ba030c044814d0f2a1cb46368127081201fc0e2848503e20eac1e485ed1b1e08cc2e9904a8f2b03d40a7814d18ce10dc09384091a3242448b6879500fe07142428425073645740d892068547426c6c940f5829e056c0a68b9912160a8c6c98ba11a3610dc22c9231201a0e3c07a8271015e0a9c47a8be8854f0a9c08c90a491eb2f8483a8bd481eb48c41c78459079223d40e080f50252069448d8bdd054d2e8621b889885470a8c0a78d9a92170a8c0a7890b1b3512765ec8bdd01e3438c078849d0d51242e5cc814f1742053c01b890b173220f46c4490b808e242a5d0cba1174e20f41ff8d8a974f402c2f6850d88ae14325d0c3f908a6209a5cec25d1d210fc6332866307e12e6e12e8fa685470a8c5ccc14f02ba36725cac401081d0a8e0ad814f1b2610041514b438a76368a151c2a3029e00dc5a1908d1b12367c2248b87846617fc86a4b438546053c01b814d168636240a7823b1b412d0e5a1808d01aa2e1c68d4b439b12)) (q (ReplayFast.packedGroup 6 0xf743d9810c90df0f54059884d10ca2e240599201109921962f785fb1c01216e7e6822f16ed1fa646989850b1a274a343c687162d1be62b08ba68dc71b8c37c89c30dba26fa37cc6e50dde27da371c9f113e61b7c4dd45bb8c9612a22cacddd063e366a2bdd19b0396073449343b38b0227dc37589be85ef371412e8d3485231bbc4ab42778de21bdc4dd40b381660bdc1d982770b7e16ec14883e107ba27744e788f90f660734467429185ee09dc2df838f01660a442bd858b0b2a198435385d50836005c5f588f28b2b0e3c1ea85950dce1b942bf89b507c20f74331856d0d4e19a616e8e948b2b0f841ee89e50f66235a2bfc3e107ba23ac4af457b8b760e3c1ea83e107ba271c331856d0baa1a9c16e82e713ae0f4c373895a84ef0ecc17b80b307aa0f742bd81f10afe175430282770b2a19a44c445958b1a16544e7427785ee0f7414880b3076615ec2bf86050bae07c42de86f9122223e413b8dc11b860fec37189808df302cc17b83b30af615fc30285d503e20f542ca89890dc70f74334c40b002e007c2b0457f87aa27745d689e08af70ecc17b80b307aa211c1f083dd0f66175446788d30dba235a1d9c2f7071e0a441ea842d0856106c1f0801700520f7432f81ef0af61ecc2b685d50766181416e82e70f2e12642e586450afe18f41e99133171e0d6c1b4814901d21be433488b3117e1b8c43f46f9802e00a40748991124e2234371c687019e32ea334c01707c20f742b687b3003e163458f81cf123918f64b4896d0dbe255a2bfc1ef07aa15fc31e89d3039e24ca31ec3d50b031bdc37089c28aff234c37088d68af702cc42342f781660a441ea842d07c2108c1ee863d109a17f45f682f7128a0b74189866d0ada26642f0895f0cf61bd44f042f785220f5442685fd17da18f405983e107ba15ec5ea86e30d4e2fa42bf87b3163a0bdc4ad457f93ba160c4e3457b87aa21342fe857f0c7a02cc1f083dd0af60b74187856d119227722bfc42d07c2108c1ee86688af70a445f683d507a61a9c37c40b3816615fc2bd85810ac60a4421684230fd215dc4b28ec50bc91fa6059857f0af616042b1829112c60c3c2168423040607942f2463d885a108c7d54581975e276c4f3457b928a160418989630af622e22bfc0b307aa15fc32f87fb128a160433689470c7a1fa42bd86f5118e170446947e98c7a27342e089eb0dee26e231ec56f0aea23322bfc0b305ee15c42b789e685ef0eac1ea857f05ed160618b894485ef2f5417b89ce8aff0eac1ea86670df62f544e682f78b82418a14ac6610cf62662086c2950e622dfa071c8f90ae223ba059cbdd230a0a4417b820517ba10b420d87350b9606c418b87e9097e191431a81ef040a018c2f68563002e007c211802907ba2dfc2c0863d10b6249c09380e310de15fc0868dad0165216e2b9891d10b6049c432485b80c6005c014810301c61734086463d92e215cc4c84581897e191431a81ef040a018c00b801f084600a403a8e9301c620644168839021b0f7417c80cd1ad235ac687810d1e3915fe493899110de269417c8bf085ef2f741ee8bf30b7e216c2ba857f0b02274c4e7897903de131c493899105ee18f4302840b0982133403189a517e221ba42dc8c70ae615c445d88cf098e07bc45988bf11a610ac20d80170052133428788c301c6216c27b80cd1ad92fce5ee8bf317ea231c2b888cf03de07444594bf58aea15fc4e781ef0396249a5f9c8ef0aea22b25eecbdd14d22eda5f8c0cd02192fae04d8ab39566336c1188cce97bb3ecc2dd8bc787aa00ac00b801f0052215442886ef0e1526264c089850dba262247ec8fd11f21bbc4744bc597ba234a5dbcbb710492eb637789b494d30f845344b93899a01da5adc22519b5276e2bf88cc85230a44211842d0c0e3eac20d83e107ba1fec4a282dd0cda15b44cc85e10cf62bca4a3c41b07c20f7c2ae8ea0928b10b420d87970932190c2e147fb85b2188c24c4291884610b43038fab1726106c4ed85630bca1fec2f083a3128a15ec2bb856f139e233c4a382910f622d5447c8b5b12c92516211860713b6158c5c9842d0bc20e8c3fd85e51f56106c4f389450ae215fc4e688cd05221ec45aa88f712c62d6e5f4833517ed276e211842d0c0e3eac5c983d508360f841ee8b5b175a276c3d9856d163a0b941dc8bc713992eb65ad8b9304ea0ddc211842d0c0e3eac1ea841b07c20f745d687b30ada2c741dc8bc5139e2f1e5f48bd51af641846ae4bad884610b43038fab083617845d68b5517d235e25e2c3d50dda16444638be911a52d6e5c9827507aa0f841ee837717d617ec5ad8d3320ba46dc2058fd90f6626042c888ba96b70f741ea8b9304ea0ddc5f585fb1be6108c21686071f56113c0278bc716b62fa43384b5b8846106c13a837707c210b43038fab004a0ebc1ee8df31bba171c10d8249175a339c3d98039178a2dac5ad83f91e312f1e1ea8b9304ea0ddc5e38beb884610b43038fab07aa0f841ee89db0f6615b458e83b9139a1be45f4c42d08360f840128423075e19ec15d4b93885a108c5c986071f552e4e3038b9297c323e4479857f11592f7645c86f1119d2e4e13a837717252f565ea89eb13ce1bc44b146f98df226ec4df86ed13712f6621580290366464a37ccbd913d61be44f84bd98de61bbc4f340e7823e039a491c9230dd6) (q (ReplayFast.packedGroup 6 0x208441583bd01de20ea25fc09f097e13f203ac3dd00ea102a27ec859013e0f7438485db09fa102c03a80630056005c00f802910a220cc385882b10320c044f4848706620d2c403882d1d8e0c2416280c3021113f604f870907c20f743d984f9908e20dc265c57d10a112fe3868858839b18442ad91f9108901ee00b801f172601ea0e5c1cb039a20b47838844896b336c34d8ce888530ae47b941878486061a16ac6df05a90fb61ef8abe8717182c1c543b3a0ba31f21d6c4391ce10e5636f839486f711741f6436188a63d1a1acc4591ee10d3e22b87f4864710dc380429d8c8210a2148c45d14bd07ce22e89bc83c3452c74b40c58ee60312075c44f01d507762128fdc80cb0004032411d823a449a0edc41d1e09061e01b88c4829300dc25a40d1823e444202ac0d100a9043611881da81ff0f841ee87b281d30e5c183835907a5038617f83e107ba0afc0f081dd108e1ecc41240b387be194c254409f87aa0434070809f076618f204fc0e901c2027c32f80ff029a043405983d50856106c1f0801707be00a432081f3030e266435486810292026413b4187871e061c1b0427784ee03d466d8151198509de6b18d5302aa32ea0f9c09f0c8203a407f814d016610b420d801708461b2435f892b053903a60f9809f01fe053400b802901d1038604f81ef013e03fc0a6801700520384074d03b01d10386086829101c224644b4809f01fe053405983d507c20f7c1a78ac306f63b0c322895109fa09da148c09f0c821fec14a40e1813e03fc0a680b307aa10ac20d8017005207cc07084cb0a2e03a414886f5064601bc70384fd132d0a4607f814d002e07cc014809f01c2132c074841b0856145c499899b019e35b427c89be81c30a4407f814d03e6005c01480e1069e02cc1ea86f5064601bc6b8892d019221d21a7c42b08361452191c0ff069e0c8c1d6429181fe05340f9801700520384086841b10f224cc06483491ac60dec397908f129a15ea0f9c1ef013f214414881f3178e12fc04f82b30c9a0a52148c10d07aa2594148810d12ca07cc05983d506c20a54324895b0b1615c42bf44bf81fe053400b80290b0212fa0f9c3d5021a15cc0f94291852225a22c0c10d07aa160441945af8b3e32744e045818566193414a8572897f03a425284be8a1f198433d838f133112fe07f814d002e00a4074864b021a02cc1ea86bf0cf615cc437895686c30e3c60a89630bee0dda04fc3d507c20f7c37e86e70df6027c32584a90ae626e4330867b071e1d6204fc0ff0166143c364809f097e0c8e07f814d085600a42bd8149211e1cba04fc0ff029a106c00b829d016635c436480ff029a10ac20d8017005205241918361013e32ec847822f1eb224022bdc14d0836005c14e450f81fe0534215841b0a2112fe4cf80cf126d0a7604c868684ef033c6b641d187c240d20c3c5810dfe1ba44e140ff84ee207c0e8829d2002061c07f429d83a219a440f80b307aa2144378885507aa0dcc32688770ae5074613b881f021a02cc1ea887f097e07445ea806f0a1e27c449785af11f206040e7829d1789143e0e883d50cd21bc442a41d1897e19a41ea81d10a1e2f4c4dc450f8dfe1bf44f341d187aa19a425f881f04ee15cc330887f01660f841ef838f0d5215ec37e892f039e074428788f9053b0a740bf82568af726ec2bd858b118515ee1f083dd0f6615c44da45738ae6270c37389ba8ae71bf437589f28a1f230c37e88ce897f19a405983d50a1e19042b9857b093612fc46186eb11ad16064f786eb137115ee32f827707c20f7c3fd86a88ae7143c320881f04ee21fc2a6866901660f542b9862d0d820dd42bd45738cbe0f841ef86a90936073c491450f90fe15342c0850f0fd2143c4c283e107ba1ecc2b9450f84ee10ac20d84c70a1d160643f866904ee0f54215841b111622342c0850f0aea16342ea84c712f9223637a81cf1259222e33483d50dee09dc461842b083612fc322850e90ff2114059855a90df1b944b64669821a20ca13bc81f04ee0434334896901661b241ba887f11c519a608680b307aa156c4ad8b0f0d2601bc4b1856f0b0e15fa13bc66910de09dc1ea486f87aa1bdc37a89b901660e6c1ea86f700de1a4c58789b08cd3207c334885501661b241ba83d510de0fa447c86fd11d121be059817d0d9119a633488548ae715cc4f0439b87c20e6a334c81f01660f54364886f0dd20dcc1ba86410cd221fc47b87350af622b243fc17d07d121be40f80b30d920dcc1ba86410cd21afc33d8901126e07444eb466987c2155a1f4c22907d10e66216842306db0e648b8410d81660f542158029021a2224334886f00de0f2430b836d10fe0d941ad836b029210ac8ae80170052222c21886869117224c44886ef111521fe43780b3021a0f2403788891b2e20a21b6c3c906d20db46cb88fc8f2f23e4456858b11dd19a61898797021a19a41b484c90c8a106c2158517111200a41ad8149002e07bc0748687103d19a6264864306261e5c08680b307aa20a4334822900dd1b8e8fb91fa8cd3222489f886513d627342d783e9844e33b2086c86f021a106c00b829f013602cc42d8828821b02cc43783e90bb6443418986e3021a0f841ee86690ada094c42d8be08dc70f5400b87a50d921b8a1f4c3e107ba19a42b6886f021a10b421185eb07d22edc423410d87c2) (ReplayFast.packedGroup 6 0x196a00fc3cb0e3d005e01288330056005c00f80290e1601dc03a83950dfa027a03bc07700ea036c285883907c20f7c1ea86ad0d4202cc41682f501b20ccc41882b502763b0c319882110b2199432f883b01e6214206cc07500ee1a8435686b501b1036e03b80750856106c40f85110c960cd41ea86b50d4202cc416834901b32fdc18240b380ea01dc35086ad0d6a0f841ef82b30c660b8416480b3094a197c6ab40b38856106c06c80dc80f719ec3208d9480ef01d400b841b0166026c04c8375004a10ac01583df003e108c01483dd10661c2c06d80770b7e18dc1c988510db61c1432b80df105a01ec15782fb0d0204ec2f4880106c62084298882b1d6220e482a80e110762064261885681bf02cc06d807700ea106c00b809901360e4c3828859004a20cc1ba863710a21b6c2df802b0052007c385864d01b2037c3638819107219cc1cc905280ef00ac0148017003e1c2c01288330836026c04c8075227e213437f83d52296038c41680d9084e01dc5a240e3804a20cc42686ff07aa01d400b841b013602641ba80ef01c6190407340ef80ea005c20d809b01320dd407b833301de3772073c025106601d41f083df17da36f431983330d0220c206dc025106601d400b841b0166026c04c837504ea3bc407390010d92126c320882d0db6216424486c7071220c433980da8167009403a83e107be02cc13a883301ce197c320833507aa1c0c42c8377071218cc35186730d0220c406d8fff1059039e0158029002e007c3858025106609d403a88510dfa0f54071882d0566193414a81cd0e39038e012883310a20c0437e807505f6202431f8e3507062084418813b103e0d2416740db87060fac3d640b3804a20cc012836f07aa036c8a5913f016601d4071837501ce36f46ee884d01df17e46f180430d71039e03a80b301c600941b783d501b6452c07380ef0d7201d41ba8831109a1a0424483110c8221142c1885081ef01d4418884d0bd209f441540ef856a20c2073c02506de0f5406d914b00ea0ccc07386b9056620b2073c0db109a01d40718333105a109c0e888250b0e2112071c02506de0f5406d914b00ea0f841ef828317da1a8c35c80e30c9a122415040e381b60a0c1ef802506de0f548a5807507c22fb43518dbd0d72236c07186410736122407388de81c70a0c1ef802507aa452c03a83e117da1a8c6de86b90e3a0a5432480e301ce23dc2c188ee81cf0d1c07f892d0b5a249a071c92f068e23e206dc36f07aa02cc03a83e107ba1c3c38281eb01c61ecc073802500ea10ac1ef801f084601ec09d81c30a62036c07b885110b2208441c814b107501ee0158017003e00a4385885110b220c403d882d05a60bea073c07506e60b1a071c3bd06de01d405980e306e601d432683d50e1e0e3c75f83e505c21ae407740e386de0ef41ea80750e1e0e3c07380e30c921aac077414b860203ca077c6cd0f2d039e1ea83e107be1acc35186cd0cc62f82071c0b306de0ef407180e7002e0f5403a87050e1e007c1ee818b01de052c244860f0df1052e059818b085600a45ec814b05aa1342073c0170052039a071c3d500ea1c3c012864b01c6036c0bc831b03950f961f08b78839720a40e58824877b01d4059837510cd037e06f80e287330e24400881500f619621b7c025073220cc1b7883e873301d4320833487270dd43c84335872a20fa141c82905062132150cdbd10520cd441840b3804a02cc0e241eb804a20ca059c2a100ea10ac0158017003e00a440f870b07260e541ea86b301660e3c5f690c9109a44fc61c8e8d0bf22cdc07a8bd0816700ac0148017003e1c2c1c9839507aa0094419833100ea0f841ef86a3052a197c42c8851071211b441c811f016607aa1cac025106601d437f86eb109a143c42c4393804a20cc03a86af0c820f541b7c6fd10a10a8603a842b00523b541504305805600a400b801f0e1601d421583e107be108c14a863310b211a403d8de085431d7440f41eb802e0f7c01484310951036e06d864b01c70f7c28584a8813f19044284025813e009403a87130e222264426407b86de07aa012c82500ea00941c787130e6a0f5442880e300f60a52071c8590dca20fa012c825004a0e6403a842d07c2007c21183dd0e0e3d6479a87b1060901ee03a86490c361cd415083e107ba1ecc1c7873111120dac35386cd01c623ca03ac075002e007c2b0807b013e18245a2436f8a36147416a883a861f0dbc800871e80f72134187807b10a10c3e03a8591104907ae2908820804b10b400b8025003e108c01483dd077207ac2f0407b80ea44fc03d8b4481ff378c1188b3c80eb01d41f083dd01fe29a442688510aee2f0207fc0ff03ca01d4422830f109a15bc423430f87c22d9a182c7b30bc903fe03a8423085a03fc2f2407580ea215216ac3df07ba03f425c40ef8856108c0cf853080eb027c304809f0db600ac00b801f005212fc365807501de1c6426384c10e1620e441d851d09ee0b543f3854081df12fc1f083dd0f660e3c365842d002e007c2118847106e2d1403c80ef060a043c2f54305908e1b2c1ef801f08460f744108bb101ee20ec1f285231bed03be32f84ca80eb027c1f083dd0f661c5427c809f0e2a0c3c25f86750db60f741c7802b002e007c014840b00ea018c428870b10320c142438801100e205476383950726)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x357a239c78f18c510562ff827508ce0f8c10281f70aa90dbe00084670f1a0f8c20582750a410d7e643908d18f909ee027827a868712fc3b1427b8842037e3938415206500060008d9d060235b422383d701be09ec1a1905d1a6a013c006434380020c046b68d9d01be09ec22383d71b8a145c52584df098e34d213dc03d016e381c2578f8b0cf2026c7688dc51bbe086c0a682bd063e00ec1078d351d72381426f81390ed21dd473987a703a609ec109420f80760f5c0278487082a108206fc001190a3c8c18080011ada367470384af01be092480a8ddf057a089418f8a2b145a0d7c5aa40df860200046b680331b3a02dc5d58dc48003083c06f80011b42111c7918c67007a40c4285400181be083c13a834306de00f4818803d0afa0114000804f0ac211cc2bfc1f11e5115f626e844707ae2d1c6f1857b807610821b7c34302a6119c1f1840b140a05f423383e30816156c530836f0aa6378a2bbc55319110d0e180844707ae35c47918c5b007a40c48778d62841f037c1078f8b0602119c1f18d5318ce40546c982bd0816290c0fc9029142d083e06f84671f160f8c20582491de24054518802f0aee02dc26e844707ae15ec0268343041e30d22bdc22518f915de18082251ac515d623280af04e2046480245238be2417c1a5c5530f9221b42d940df869636241a580df09ba111c1eb8b471b910d0e02684470eca1d9c39d87bb0f9a48b206fc0df016e0d2c01d8523007a00ec05b84dd07ae19e46de834308420af41128769008a1dd477785608a472d24639434b81be148c2ba85ff069636822bacf9f0f921d8461a83d7088e3c4c3e788a50bfe07dc10e85748a47037c2918f9f0f921dc42bb81f7007600f433c857b1b2515de2918f9f0f921d841eb84471e2630d43e788a50bfe07dc01e85768af708c487f45778882026c10d857584220a2a28bc5f92229037e2ba83011abe037c1808d531f3e1f2418084dd0a2e111c1eb8cb51ae1145e7cf87c7060200f4220809b043619e428b40df8602357c1808f9f0f961cec06f8c5a8a2f358c28b8d0e8aeb0c048e18d5e8843054405b831f0e4a1d9421045738816285a1b8c04f06e115c61e883c91bc915be1a48dca8aab01bc2058b02885b14ec21643018f0a0c0227ccefb09973ebc44a91008857059474e430187f613e421584cb0602417469a430189f210ac265804108ce0f8c2058c851de204547038ddf0b3e17c4116830114c6182c70444cb8aaa045482e8f8b00c609d422384cb094515568f5846707c6102c2a8811506de0ecc7918de286df111c1b7844700de3224531804d23a607e401a82251e35154669c8f2318a1150602691d30e721dc48b444cb86de34b2215c4f923d6111c27b84cb17da11cc6938bef0be210aa265c5ff1f3e1f243e7886d114a15040208177192e257426580968a8334e41a88e5e89ef13dc291c46707c6102c290c20503ee285a28bc4651e650abe69382af18a1143e2ff8a2089f313e48f5850f0a2e2b3c0c6850f0ab617c40bb811b212e154c0dd829f14e9145e27c91eb183205dc288c11b08520712287c4fd159e06340bb811b0379142e1b78d9289fb470c6e444f9a3d6013c020844708ce0f8c0bb80970436102c2ad8a610aa6322401a91d303f23c6c83644f798e63c8c6e444db9a7630f469b43bb877641ea25fc461097d132e10d8d86898f3ae470244bf89d616a41d044af8882381a243c487127d128e2398c88893716846da4489966230aa216c42d12110ac635b84a284b708d43bd85f9088e0f5c7b582b104b619542158bbc890f087412e8d2082e309140b8909688e734e482e8dc888571734215825907f243c43e8847284b71dec43682350b3e397c4e090f1196a3dac78985510aaa1a4412d84db0f3d11b62308fad08d111ae0098f0a886b11041248e68886300f40288e630b9910b639f8fee86af08c415e869706ad10ae01e88bc8617312c514830b1ebd109e027803907f6111c11391e50119108e23087988837063412c8c60802f005c4a440f9802e03e20fec01703f9104e00b8ee887d7005c76b43e5802e47a21f0c01720310f7e00b867c87bb005c7aa43d5802e33da1dec0170ba10e8600b8434805b005c016439b8b3e43c449d8388873308d41d04395849a171a1c9d02922710e262f88e3c8707467c0ec43058b3e089418243719f4637ba1b1c25d06c50dbe2f883fb03990d8e18f92231d810d4e2098f268697154c3ee43498b42180c0754347863e11aa141c55303ee0a0a19ac0171bda11040fe813d1da10c66345832c8623136429b850284f709ec1a94305a1ce0762180c5f50d2a1cac2ee42fb8cc6456a17ac15115810b5628f8f6885a708940ec42cf8f8e1f2c3db873b1d0a424a15fc39d0e0e3d6215ac433083e12ba159c3b1051d098e114859f04c643c2157c03514910a860b08318852b17d488d42838b7207541a5828e84fb188427941eb8bfe157c1d888b083a31a7c6dd41cd88e61f240e5c86d10bd052e0b19056827707a4362410b832211440ab8ed881ef193c5fd40f38d361cb2077c371165d039e00b91e90e5d038e00b86850d061b62070c2ff057e042a06fc3fd1cc90376200901a81b72dac362858e81b315d42c6851881672ea438f409fa0ba370203bc0311026151a03ac0310c7100ae11f8adc8053136488b4025809e) (ReplayFast.packedGroup 6 0x248439b844705aa286a1ddc3bb00d624841fd84470e6e1edc1f385631e4604ec0008ced236e32aa1ddc06b1e4604ec0008ced084601ac49083fb088e1cdc3db8f69095604ec00084fd077617fc66a8ca9122a335a27ec06b00c60814490873b0f9607e409d83fb0002119c1f1840b199e17fc06e8b030a76180c677442380d60fec22389210e6e1edc7b484ab0e761f2c01a813b0002157c83d8a491b96335c65481a71e410eee771806b80d6000409d8c468693180c589400d82760fec00085ff0bf60032035c4fd0a4604ec1fd8001088e16841dd85610c0e01ac238842319d501ae291806b02760fec000853d19d60d2467743bb80d613f4291813b07f6000428d907b07761f1c3a687b71dfe263428c818d04b2158c2b08607192a178c677872f0bf608445274561827600048e18cce89fb13f409d8001083513f6035813b07f6000483d87cf1956229482e805108ca333c2ff8560883732ac75c8cea861f14ec50d406b82760004623813b000233a4000813b061e106c2fd85230b56010c1fd856f009e2e9467781272136473c2d28349236a0f4466d8cbb0a9a33ac10d806b09f915be2ff813b0002333a187c41b0a4615bc09d800119d2181c424813b00020f9467585a10c0e433c09d800119b6473c1128a6b197628dc29d82bd19de291c3588f9307a20c3a2b7c00102763d34667441b8276000420d905d1955106e29185ab008604ec000856f0bfe17ec66a8b9f1952372c75a8127079e106a2b7c13b00021d543e788a51956333c02884650ac307dc74982592249148e09d80010a4633b22aac19b1ef1066613582f11aca06622a8c21b047a1542091c123079605e40e2413ba3ba04ea2a8c5a1236a433c6f244278a6e09a611388868277109c2a8813b07f6103c0218039088e15542b08c8518a203ec134821b190e14dc4434561888e0fec290840f0945155622383fb0a4200e4207905d024e128c69a85550bf6168469d83d1038a053404580d50f9241ec69b838b187a065c3598d1b04b22b5c696455580721e522a8c13b084e089c22383fb0a4200e44438c731b8a349c29b8eb91b8d148601c8b868277089c2a8803907f6103c22383e3011a43543a485fb0eea109c13a8043094604ec82e85550a4104ee6288b8d191646dc2d2813b220d155682e8bbf1a76473c2d28d0f0a9a07622a8c427044e0fec20780430072111c86a85ff0bf637246e586b117de31cc693846500a23ad474983cf0cde22d2290cd2d2136314209ac1351dfd142e2308ae489fb3bfc6f7818d2106330a16ac74d0f6e0b5477f412182421f4a27bc18101e1136e1238f80890f31542f243038e9a0c0a23bc2550551106e8da81c50302093220ac0b706e10e562d0839487fb34e475c8e0a8713180484c430188c2013c3a687b7014e3bfc12c818d0bca31743c742c58bea0abe29d82a2852b1d047404263831a31ba12dc161230106de2d081b683bf1f848f74107809e1d343db80a708363bfa006c56f19ad0006083800d02e60fec0004107820e003421f8ed10602119c1f18f870f5600041fe8ac518ce0b1462d410787f6041c0a280010786349a0a2c00d0f1a00041e18001001a10fc0a283eb020e05cc27391d718a2013469d842d1a6d05162a88107820e0004006843f07d6470c0b9804f09ce111c6608dcb0bf6077c3e3874d0f6e02940538519031a09642b18145028e227439785e30b7e14520efc47702e314ec6e34107801a1e3427b400d87f60032082c153045227f2035c4870e9d0036035800d00020f0c69a406b84b600340008301078605940358ecb02e2156c1a88523141213f468b406b8002059476583c31a7200041e18c5100d60a5483d84da80d700d4026800107860c046878bb9177a09d43e487c70f961dec3db873b212601ac03681df020e0414131425b801a00041578301078605948f391ed083a156c1a890c91412349c6878d3902be3e7c696825b0f910abe00083c3055d096e198825a801b00041808165001a3b2c2918389082913f60af8de2882b05947658c891c0e01bc6b891e702e2425c01d8419083e378c10d8841057a057c3b781d9196e074a1c4c55b08ce0f8c031840b14c20dbe027906d226a474a167cc87187a322a006c523001a018c16784151b910b3e000830108820fac8f08d5f006641b46e28dc7059e41ea006c4fd000247b48e18c728003148c1b78389001a00041808f3f1ab600ec0fc89210e723e1c3b88de3057a08940e9436f801a0dbc6c44389801a0dbc1c48000890f1dc40ec43898f1a05fc6328ecb18e106462cf82290711003624380010322142c00683010a42013421f817f013a086c3d2802f001e3e1c05b83d7185634b418f8ece8a4305fc7c3878d18a20ecc162c151057a28047e082c5060e0712285c00d00020dbc1bb843f0106142c6e392211fda0f7425f8bb50a2f169c3ac450b832200043c6836f090e31cc019804d016e137c22383d70f8900360278191090e111c1eb800c88e7169c078419180021e3424383010a16417c2f88acf0f963c740c681910e7612ac49084728a1700041b783011abe1e940078c2b1a1d121e00083e302fe1e34233840b090e145c28584c68a2f0dbc28b8dbd202a372228bc48708ce00043c683e3081605fc285c1511409121e1b780010602121a263cf871e7e378a243cd711e7e)) (q (ReplayFast.packedGroup 6 0x32945c2853709b20af40f881ff095612dc8b585e70d9614940e987770fc90666225853b13923f3a0cbc0551be601540cb8ce51a620b446e0419780aa37cc0cb805519ca181c2d090cf00aa089c01c8d311bb602343a48775239e15ea0cbc055180601546f9827506ee181c02a8ce5032e091c26d82ad03fe0664303824709b609646988df51b32089c0ab8deb146e37dc2fd83031bf5065e02a8ce504ea0ddc2d0822700721774210808d0e8234c46fa8ddb1b32112c0b084dd227a272412c8df7032e04046fd83f906ad17761138039011a1d243ba8d311bb615ee4d68d6883330f240cc436f8f9e229410e8ff4855311242258d4084d709ac1e082a886af14f41ab41ed88c2168430191ef0da20dbc0f691f504e504ee3e487d9027513f66cd8dff17ca35aa24accd31b1a37548d18d608827333c6af8d892346371a0ecc163082607620edc5a108c2076c1d04421823600fc0b180bb03fe277c00d811b007e3dd461d42e79af60b9c36c86708707089415e803b070506660b38198882303d45548d0c8333099c0cc43578d2e104418043038c061acc48543018a7a17ec237427b81223ccc3a04263887a139c0fe40df80760c7c1128421016e037a05ac15f07621a5c4ba87a906ad015618180b51e7e015205ac3030c0e168405a90cf00a902d602a84fd087a098c27381fd0002377424a80b50e820ba205ac04f07ae1d3477f818d1efe00e405a42638002366c02a82630bba168421e826307ba02140008ddd0606181c18083d7197a32bc01d80b7063e089413d430187ba02140008ddd02aa462401c80910e821254227830084c70c0c1f183e104c600046cd4263887a13e40008ddd04c600046ee83d7009e15ec02780011bba0f5c0aa918906e246c46bf43e18c0e02141368465236e02bc1388f090d8a0b541f0437186e227240018daa84c732bc8c48caf1a92344c26f82628af733f465e84df0af5177621e8efa8ba305646634303860601522a0c40b15f10c0e181854100021e3467345a7849620122c6c1f70b0515062d3858d0002150469945bf8a9a0b522d3c58d0606015421e81fd08ca24f40c684d7130e00048e782211b3620346b545a5849a46d22b9cfd90ae5148e744858286070f8c7ec852284c70c7c59c420f83de102c26a41dd86061d020ecc19b029502ee05d8163187506860d486ce818b07d44818ca70ea2031403440d9888206840fe405580aa00046fe405583ba0f8c2d380d903b201547ec86070b42000464180311242000439c873701aa083c8be8d9a841f1d344208eff084a098a02ac1d901b2169c303820f06ee077405085a10002302c01c8227011a1d043a6898d1dfe096426d8ddd02c216fc1fc8055020216922dfc7410e9a3bfc027844f0142000478c8841141611840b185a59f6a366a0ecc0d9000247ac67340d98b4a169c30381dd000200e42df874f0f72263412c84db1bba462404687490eea35ac15e81d901b2074a2dfc00101aa3a046b545a58b4e0f8c2d2840b1fb200042df8ddd19ce092486645bf89fa16b60be8eca8b4b00047c58ce683bb16ac0ee80010b4a169c24a905d2312191c64145a78002083c6e145a5841e00042c68d33048e03ea2c6c0011b85083e2c6820f0a8213f2291c00107c6102c2914541807238fa107c27500020f8c2a0803d0882163400086791bba00048f391a91b36083c6b5458d8b56077400082211c36320c00085ab03ba163469982210b4211947d5808904ea155413885a50b4e093475285951459169e02884651d260f2c35988b5180e19bc75a45a580a21194749859184b2163e70185fd11cd16362d581dd0b1a00041108e1b190516362d581dd0bda0004699846500a241f474944a98c561874254449384ba087480f41c99af6162a016c4f30392124c016458ba3b213cc310855c817b02f405d84f28ac307dc0af858307621e8c1ab450ba42217920eec50b1a72158422085a10106142c24a845703ba0e822c3cb7104fb0f7c13e86c28b0306dc69b45619956142e28584650b021584306904119d91606285856119da400c2c045838bfa0aca2c0c43b0ffe08140378dc9240207dc510456180023802285c50b0ac115f60fb8dbc8a1747ac28545618ac210d485a84fc8ac3142c4078560867f0cfc512456f83f207dc63b433f94260cfc50a4561888207f400083e3034215062058fd90a4726740fc8c828343119404280510b9a24a401e8ed104de04f475c81a10183072401684930181142e28584fc8287006c0a1450b887207f40eec60503b913f60008ce6893707ec6224495800234ca238c21d199d0b9e17386c50e65043e0e0810f0389108e0b0815d02ae378490b8d6287771254319436f8b42180c2f042d5887a180c24d413b8a6e4562035c4dd223100362ff8a6a800304ec1fd8001088e01ac79189210e6e1d343db8f6909560eec77f818d05aa0dbc0068d070f1e3412006c2d5001a01ac49087370e9a0eec4c68259088e0fec3db83e70ac604ec00085a10c0e17942308cea86df0b54006806b12421cdc3a683bb131a09641fd873b0f9600d40fc813b0002157c82285ed0a1634241e882a900d60eec1b7821b0a810b5603589210e6e0eec22383fb0e761f2c16a8470801b108c1dd806b006a07e4791813b07f600048228a49001a3362211c06b00c608140fc83fb0776) (ReplayFast.packedGroup 6 0xb3c0db8303066b319c12c8ad718f909a6159826900223142159c2690332036420081f9066a09dc20082b30892148469343358802066401c83350892109a19ac60703f210040cc803901b2117400885a1066a112c023906d11c236fc7d48e4f0bf605340b0818d0e6e086c3a68a5104b217942b58571054b06fc7c182a4866b066413480d9056707e469b840108ba12cc7be8d1b15720abc06a818d0f923c842af8d3a83db00e40f642698332036400882b304d20a640ff8c7284d30acc29b844904d20662193c4b1096e0742159c19901b2004415982991ec609648e4811118f50ace06c819905320acc12c91c9056f04446e342b383f210044f69227031a066c6cf82af82ae13741934199833233a2123c66d0c6506660cc8401055e41ec3e788a501b2091c14c81f9199e17fc7b1825908e20a2a157c24701b2066420081f90532333c67585ff244e09643ed4247833232ac0928ceb008e10048368e750bf61cdc677874d1d6e06da0ccc011188d036606c80551be903ee200852081b30abc0cc801101b203ec123846500aa10040fc8dc1046647242908e4f04b210340228e23225a260c6d4818d1c5d0376825887b01b90abe0cc8011048e14dc22482698072100413440fb848e10040fc80fb04362d64727419980aa339206cc01100aa066406c4277808e478a123c0551901066602a8d3119023edc3094125808e1daa06cccad19e63124023844b23a641b43b58737033233d43a68ce3036d004602a801101b2049422083350f1a3b446bb821b049637742e682591bda06340a6803d056e36941a38e10824b004406c8125048e339c11984650aaa3ae449e818d12f613f2123d05d08ca155475c893d031a25ec24a412581b201546f940d980220494220878d1d320362092c2771de6049413b8011055a09dc123801120ba119449e818d12f6104a156d0eb2391049613b8247002216ac02182ad21b2021475a8ce9024a46f4272840706f601fc3ac831709a90ab60288465014224f420d818d1986112429b840712f62e1490e8cba84ef004402a805108ca3a4c12c905d19ca47246e0426b9b3237dc5f28d68848f155400841ff8bfe43020f9c407170907b62258268833b0a8c2c285931c8506662fd8cf881e3089c8ca4011802248d4220803d0136086c33c91a90f1a3e2c02a80f11bea37046ed8d690ac237ea078c011246a049c220803d0136086c33c91ed1f1601540f68d3101e2370205acd0f1a6e02d469641978c0616844b5845d0392170c34f802d805a13cc2478ad481e3376c6cc83631bed00462d0819703320dec0ce843d161600440f986bd01e2188c1c78af283e71694135401184ea0ddc008419d833a065c02b8407170a12c425b845d07e20dec0cc8d3319ce301c0e88e0303fe181c12381f3055906760cb8057080e2e1425884b706f606640ce8ddd19ce301c6e18ab303a207dc81c85231c05067602b8407170a12dc22e83f10b4209d43038ca506ee0dbc4e283c1033a252a135cddd19ce366c7018dc3156600e40aa85fd076207dc2e9809083ff370c0fb85fd173907ce13589c48333065c2d58043033210f40788277032e0664585843d0b56010c02b840706f613e45c284b70962074465584110072004411380910e92229411384db1a5a349c69d81f7056500462038057170a12c41bd84b703a211741f8843d0b42181c652801103fe27148b583c103e6252a13bc197033210f42d5804304ee03c60c0845d080e0dec1f880f084ef065c0cc8b0b087a0abc2d28ef309f20d5c01c8ab304ee02343a488a50e82136c15183891b8e37842c68e0c871327245a14357956633bc675827719b6330c66789c903ee1e1c2c142af833210f42d58043032e117402b85a10c0e3eac093840706f601fc5c28011075e438c25b84b1237a38840e8850718a506662d58043032e015c1ab8199055e1084779840706f62e1425b84b103a234d46938d371a7640e4224887b071110862108196855f0d5c0cc85ab0086065c02b84211de6101c1bd8b85096e12c40e880390a4a37147028e09046617fc157452589b600e429290390466035485c8dc68843117402b85a10c0e091c1568fab08410dbe22e8fab00ae15ea0ccc19706ae0dbc0cc8d1b1a6a34b48d2823d0e92035445287c90bba349c8e481f70bfe160c12c90210b0234ea2eecd2d1a3646943a38e7b1a6a3bcc4bd8d370316096c7c98d3a833316ac02180570bba2acc779840706f62e1425b84b103a217a46e28ddf1b3a381470485ff02aa06622f4c4db007214922eec5ab0086117402b85a10c0e3eac2bdc127080e25ec03f8b85031607fc25b89c522d60f042f383a903750dbe1ab85ab0086065c22e80571de6101c1bd897b170a0fc425b84b103a20dbc69a8d2d1a6e343c69d823d0a6e136434b8e7e86df00e41b78ab3011a1d24452857b1b8a377c2c68e088af7136c292c08d01aa1f2415190210a7a383226dc5ff0f010dbe09385ab008632944e283c1033a070a1abc5ab0086065c02b8357080e0dec5c284b7096207446558ccf19d233bc22581f70bfe0dbc1c441d188ba0fc4148860311a207440f04357832e11742d086071f5616ac021805719560d5c12382ad084309ac4e28407096e2e121abc44b19d211742d086071f5616ac021805719b62d6c779897312f6101c675802f1976))) (q (q (ReplayFast.packedGroup 6 0x12e2d08fab0b56010c27785450bca0964025844b23b5012e69a8d3708022d74188402387523d62010c02300aa37cc0118ce70022012c010874b004600e46418dc3046601c40468d3280e3008c0258b0b00421af403880f5226e35aa038c023009600843a58dc304660044641856f18621d24452877500e20174011874b1b86117407b85ed1dd9008601c804b1616008c0088ddd047a063c010856f040a03646cd8d331b8637fc0aa8ffd22f1008613a83770096181c0c780231bba08f458580111906366c699815518621d0443589c904b200846ff418f8046377411e803900962c2c0088c831b3607e414c8dc322f21d2445285830b4a380a025c0230096339a046c25d10d60232086c179213901c62a6916880bf0174711404b8022017c011856f1b8637f46418233121a1d243a08e730e9a012c0388d33008e3952038c0230022320c6e18233121a1d247398775114a00e491382590b1e0a1c0e9821306660c0c6ee404b804600446418dc3046624343a0874d1bfe012c7f88d3280cb1144481404b804600446418dc3046624343a488a5040a15bc032810d0662366c02e8dc30466320c6028c0908ba4834119890d0e921dd401c919d03a608cc48687450e761d2445282af120e01c40c68193031e012c17c89ed05e609643d688e7050e17f41db410d8046366c6e185a11bba160c70186030fda0c7c1268ea515d1019602e80230022320c6e18233121a1d243ba88a50ade1174032810d033217b445b82591c4506662d08023007200442b78c831b8608cc48687490eea075c2a6805d08ba170c71186b30b2104366e182330b4237742c18e030c061fb4711825911ce07641c18d6a80cb01746418dc3046624343a48e7308ba10740328ddd1c46059c12c918d21ad01966e18233121a1d144bb873b0e921dd401c81611c3e388c6b58259021a0af447380651925017e0118ce700460044641822700460a640cc81f9007209d41bb860708ba34cc6fe8047121a1d143a3873b1cf63ea491583f9020612cc02f8e031efa366c0ab84dd20d2125c26985050a02191424c8313062e1bcc37b8afc8333008c14c8039011a1d1439d87410e9a1d243ba81f9007209d41bb860708ba34cc6fe8dff008e3ea426c8def08a23f8491580a707f2366c0c682591e120664701872f0a72052c6b58da703a5017e256805f08b6159c25988a309d207420ccc5a10c0e11742f285671e120a447d586d307a20c9c08c81e10e06134a07dc3f904ba454a07bc43d0b4203ea024c1fb0a1d008e008802300aa012464040dd876214ec48240d987ca09344554049804600446238023002203740f6808508ba03641fc83f1009216ac021843d0b4240741d781fd09ca306c0cc80f71ec2170a07bc3f91fd60fc42d5804301ee44ca0ccc08508ba03641fc83f1009216ac021843d0b4240741d78c1b01ba09347b085c881bb0124585802300221d2c14c80dd044e00e40cc40dd8e96181c01c85ab0086004406e8c8681b3008c00880d9033a07b663982d118a1067606c80390092008c2d580430022181c3a580dd044e321c3a58b0b033302343a08c5118ce3fcc63e40dd96160cd401040d98092008c008808505320f94643844903d9008e011805501b23392011c40101ba008c02480d908922c2c01a81f91956419466140dd81b2037414c847081bb004402480d900460a6424d8205199e17fc06e819919de1f543e788a521d60a2a0ccc6bd0c062c0c89983cb026103760cc88a50f9e1f5406e419999b6333c2c180dd8b4a33ba011c40101ba036402480110046081424d882307ca335c8358cb280471d2c30385ab008632ac6758cdb03f2008c112854d1cc103c62ff8acc81bb0364024808507ca33aa06cc40101b2012402a80dd0892067422480350e9603c448688870e8a14ec39d83e103f2390c7d4854d05aa351206ec0d90092004402a8199040a03740fc882307ca35047dc8dd081bb015406e419981b200d402480550e9603c448687450e7603740fc8fa91a61037604283e51bed036602480d904d2100402480d90022037410281f910460f941138199089634da06ec04901b20374134c40108920676113819983f200d486a8e430b7e136a07dc5c30d7a10f41ca40dd8092036404283e500ba11748e88dc681b30a6406c84010c0e07e406e804720da393c2fd855081bb07e42248035044e435472185fb0a9a0b5469d40d98b56010c14c860701b23c7c011402187ca008422e85a11f5610f478485e50daa159c15883ba80470f94011802108ba16847d5843d0b861adc35285a3077503663a58de108020ba43a2873b006a07e47d48d36809300440ce8c85033210040fc82770332012422480fb033a37140ce826901b101260cc819d0072036422e80110b4201242258047080207e483691d311c236fc72785ed0bf61cdc0a6818d043608f43a68a5104b217942b58e05036e136c6f283c9054901260cc819d01b2015413480491a6a06640ce80d9244e09648e48dc4809307e42008039187e31046ec904b046617fc8e480dd00e2394c3a489a90092012c3ba872905fe0e1472181d31c320b5c2a788010fd618ec2b2859884d30a6469a41ed8a4231ca0cec2b30332004413482cf0a6e07b401c8227033907b629b81ec859f00e464383470072089c15185fb059d0d1e29e82cf9916) (ReplayFast.packedGroup 6 0x18463981f718fa01c4633406d8042405400880210b56010c00a8061040a01b420081f90042020c2d080150d7616ac021806107ca02f42ff821d01822884301906b1a6e037469d40c1a0d634b205ec40103f200d469391fd089636fa036c4010042020c2208ecd0b42005435d831900ba00442d5804300c2081422e81f900da08740248e931422285c2de85d7143e13041fb406d9b7a01c46c4406181061104766845d07ca1684303824916aa3eac8da83af0ace483a016c68b065100560109015002a00b402a8011190100b6010805500220054016844100c20fac04184bf0b56010c0468035017a34c401a832d01e201b205ecd2f01e236f2046c4410b42020c23083a1097e181c1248fab01790186016801500220154030808c816b04ec83d4093855235046e881f9008e17fc249408d9fb237048358d3080c3015400a802d00c2008412480111fb2102c86640619bd234bc0928de0805b008422081fd00c20fac18c8055002a10d4008802d18fe31a418f8c75040a07dc50a4071863e2852036cd8b063e08140fc8a1480c3015400a8021088207f4008804b063200b46478c9118fe31a429b8778805b015400a8021086a00441028dc103ea15ca00ac06109662b540088071002a01b4010844118fa020c76684e9097e11742d580430b420bac642802d18e6033c08c808d07f2116c83484d30ace1914319408d846207dc0f58c8a80db0444030c01100e200540368c7d00c208146428c730bfe024c64f808c81270d2429b8c86811b31cc1188c8b0762180414788a50f9e11d4810844b18ad01b60088071002a01840258021002201c4102801500da327c50d406d8106110476681c90632081402e8603032e3ec47a2804101261aac1668a15142627ec19e8c7c80c307dc63940158042020c2208071016a018430185a108ba0bac00a84bf0b56010c2598ad500da1b0c6a8864101b101b60108071016a005406080610bda180c04184411d9a07e404684b315aa168422e82eb09d200d42d580430b96153468a80cf023241a426883f90cce190c2ae8fc7008a01b42cd873c81b3134408c80cf83521b5c29740c180e202d401080610c0607e42f6804102ee023482d40bd83b60362030c0210106110476685a100e202d400a84bf09662b5401680d903f2136c046402d836e200c7904015816a0054038802101061104766845d005a17b4301827d039242f40fc808c805b018422e85a1016a0054038802101061104766801103922dc47a283df1d4e09f427986ab091a0b340168205012604f40fc8a151432284c1ae8a1a80c30054010808308823b3422e85a1008205dc03081c916e101861ef827d09e602f4355848d196100b604184411d9a11742d0820503922dc41ef802d00c2142c1f781f9238d00b622e802c816b044405a8603002201c4010808308823b3400a820508ba09f406081f904e228947528a15068a37841878de48183008422085a1002a020c766805d0392117405a860304fa172c07b801100e2081486c85ab008607e490d80af13f60b7c04980c0816b00440388021002a081407b811101061104766845d0b42072405a8b711e8a024c1ef8ea709e6188424682cd027a07e450a8a191426033c19e8d62827b280450481cf13f503de8f5802081b3171c15d90da816b017404184411d9a11742d081c9032e161a00ac0150c0617b4010808308823b342768071009607e406c80b5080234d46e28e051c12011c21640b5a0da34ec05a8d2681b301ec046c21b011a34d46e282f708961562046c40120da34ec69381eb1a5901ee020816b20b500560388011002a01ec102804b011a192432781f90802036469a906b1b8903660a68a96811b012c010808308823b3422e85a11f5616ac021807b00e200540a684ed006a004427785450e661784071808d0b821c1c82d800f00823f1c1fa82cd09860fe40df818d02820d046f0857d089236fc696408d8882020c76684ed08ba168439985e101c608142e4821b0a1607e456a8291098212ec38f8a97075634d46e2844b008e3c3203dc0210b56010c038801508ba16847d5808308823b340088b711e8a086c025808d09de1aac325864d061608140fc840109b62c3457b80cf1ac635b46af81eb1ae5012e1e18020802b11742d08fab0042020c2208ecd09e213b403885ab0086004400a85c721b6192434782bb040a13bc2a287330bca178403d87070096017480e826f1f8e12ec26184b706160bc4166831a802b11742d08fab0042020c2208ecd025601c42d580430022005406c82050b8203dc2b384ef0c6a190c328864f145207e4512818f027a04fc5118a21141e285419f86ed071a0c820c7c1f9153e2a442ff8dbd057a357a07bc45d0a162b5414884c102ca2a7206cc015004211742d08fab0106110476680710b56010c0088b71011a13bc355864d040a059407b408d88ba159c2a581c70a150056010808308823b3403885ab008600442d080d9011a170400a86ab0c9a081407bc4db156d005622e8fab09de159c2a5801501310236010808308823b3406c821b0b4201c40088b71040a02349148fbd1b890236200808c81b304f44d7408d89da153401a808d20f61f243b88e76811b371c0fc8fbc80e300842d580431d96020c22e85a10c0e3eac22082491d9a436c1ef85c70c921b0c0ed81650b15)) (q (ReplayFast.packedGroup 6 0x7f2152c009043e380c1528d330f1a339c11d801380261e34673818107963ab40e08d6b031a066c5f28d9a80271e3467380391bba004c0eb8d9a80271e34673808502d21ed40cd801322250a9610f845100121e340f18ce685073fcc3a089168027004c6b540e78d6a039a137c1691efe06fc453846a84672b2c564851d15b503be89b84a501dd085e1288e3906f9009e0b4876c8027004c1198ddd04ae056c7fc8a8d2052356401341b7842e35d2006c5f30505002610f80091c0e380429b800c801300240db826f000237d415785f9054a0e640fa8c84855f09647b182f6854b000491a8df484ef0fe47a5426f843e09bc0db42318d9229f20dbc1b7044d03e626a80f909a5089e102855b046106de004821f1bfa13642ad85f30aa6272c780844d08a237cc6998407036d07ae2f985531e0102a6842825d0e9e02a207cc48b01f100260f58009043e089c134c00119c9089e2fc8449000209a46fa41eb8012087c6fe8ce71be6089c8254009855e07ac2fc821f054a33a481087c704ee002465542778bf233a481087c70f821f2429b84490ef63bd412c840704ed0a9615781eb0bf2087c224823b054a00e486a83f90562117c861893d1d1e35b40c68be51b390ac60f18d34855f07ac10f82af19d209be2fc90210f921364224826e855f087c0f5823b0bf21124152890f190907ae0f58ce6846317cc11842a9914a096a126c057170a0dec258824c850708e414142a58bf2112429b84d920422e843e48287800a32d213ec205144109de7f5912b13d909be4258cb484d314dc4f1426383020f2c00f8e591fad096e1108ff4801313642cf865b0012458a126c6a303c1092612e8398803f1ad400f422b845633ea118c5531fa508ae0f18d46844f43ec3a0413f88a2078a013c027027d087e10f8dc6844b09640cc421f9c1637fc2fc82138ab6469a108c44b03c5075688e8f2503a907f61288a3683b707dc2a981da83db270412e90ec83d7154c0fb85f303b700e47ed41d984222d820ebc15504560c7c56b809104b21d243a08b7b1ce639340c6919083a700046e041718d2e05c20e8c2e91cfa096a076c4dd1cfd038607680e0839f2804501833b13f9051e0b38146839314f429d8e04838f0e747ac40dda21203720dbd05d08610676231889e827f004c09f419984520e6a0c1c2e5030502362d4808c832f111c1544193887e12ba099c0310265063e36d8ac2831308a42a4418385da246a0b9c161156105c60b087de82d70b841778208828305046de822119b9050610f822b19a104fe24880f981f212e209ec36d00a904ee1108cee8273117414880f187e203c2092cb290dbe1bbc59540f79bfa14e46ff40f19dbe3bf417840e782620782030c06101ce1bec3748a80802b00546ee40e794f61b9c53f40dd87460e7c75240d9837a392c0e240c5944a289c51140c196522db458a40bd8752038a049cdcb043e3792046c4eb0d1901ee25380e480e31994868406d82e2372a030ca5716c6296202ac3b904e6179a025c0111bb900861d483a50bcd005600a8cfb02be32f200ac16102b635f2008cdaf0ba233ea005c0550b4200440108083002a0184005804b0306092c72b85a703121d2c35e91751c2e024c102856f1fb2102c0738b0716121b8436e8afb07222c12025c01500aa0184010800b002232340258d3d16de3cfc8358dcc8017023400a805500c238440258d3d00da018400a80551b4a00446468d3d008e377470882250016037c07b8d7480db0054008805500c232340238ddd044a07e401a8021088216841ea8e1308a201b46e6906b1206124c3a78771233901b600a805500c200842208ddd044a09246bc8b5500f619246ba82cd02be0af40b28aa4809700546ee805500c2004464681f9004211040fe8435040a012c0388da480c30084036808308823b3427285a10d7601840c1824b03121af48ba8093065e024c16d839718b20e02049c37f06fa0c1c62c4061802a377400880bd004201b403085a10d7631ac2b7820501061104766831913ea05fc5498151012502f6010808308823b342d0806d0d760c6400a8ddd002201842b78205017a089457480c1066e0cf41a28aeb15ce3e5457840c182fe2a3a05ec0350042020c2208ecd0b4201b435d8015002201842b784d7043637746cd859523d635ac15e80b702a2074c7d2813880c309d41bb806080db004400a806d1905024e8f58c5e80db01b4046d015004101c618c807080db008404184411d9a023418c8015002201b42b782050b2a2852046c0150096008404184411d9a13b46ff806d1bba0594008856f040a023401a8dc31bfa34cc6b5804708a2057c43e80c4811b0084220847a80db00842d6802104ea0ddc0418441049235e4766808d039247c4010401580424054036801100aa32040088055004200540368f3f040a020c1f28035017a03040fc840101260aa46e88d8b20ca34a2060c05500da0084041801507ca02f401a80111e7e0814273817303f2100406080938bfe024c02a8ddb081608c406e8b030c0637ea060c4011ba234a47d4873b19821f2c3ea8dca817b004402a8021002a01b479f82050882098c0fe831903f2100406080bd1bb5030600a826300da01546cc40bd863e1502036c021202a008400a801100da16ac0218061040a020c2208ecd0b421aec18c85ab0086) (q (ReplayFast.packedGroup 6 0x3b6c75c8d1f02aa26aa03ec0151bba1b6c364869516ea03dc75c8d3280bf420469940039c02000c6738ef3027e37fa010c407024e005436d816901b226cc03f401182f2049c03d803f094a01f2001ce0119ce017c00180150bee0044065818103da1a3c4a69133083200840548d6a804308ec093819f00423df415784bb0e92229413740cb802a17dc05081ed0d2604f2064c69301710186093819f02d206f202fc0150bee377434a81ec800700542fb80110a36049c03180c300be000c27a80ef046a2a245a5853f0211000e673801100be028400a813d047605e479c85f70d26366c6f984dd02ae2abc56c836b0005017e79c80150bee1b6c6ee869500be3bec89b8a3f08321934360867b129e06a4140900100c1017e00a86db0096079a008c01100be33fc6c080371c7e385205cc0b906d61d6c5448aaf01922cd205cca8b16a62b64064836516bd02a62fb823b055e03d43a48acb114a1bdc4c9405f99ce2f0c6f940118022005436d8dfd00a700fc09380b88023005470085f70022049c00a8053029a032a029c0150d26004427a81270db627e453e805f01521b241b98053039e291c0668a64815313d436d8a7d00be059c3644011802a00442fb8e008023380406184f50886049c00a86db00c61a4c0b681f3029a012c008807b109227e453e81090d7e1d5c1ef867b0d021e742228a7f149e3d9409680a883e71a4c27a86db03cf282c53e81790d9105b634984f50db6428c2538a7d0d9205b435f41cf9afe32f46aa8d7504760dc202fc05f1ad5032e70086931ad6017c0ae8ce680bf13d436d8a8715b2014c56380cb01ee37fc57a8ce680a716ec325915e802b014c0e78015246a07ca029c00b00be3ae400a81cf246a1e3402980fb024e3cf428d83fd1a62346c69683d7088e43bc69a4053839e005491a81d3002a017c0e792350002014c0008a4b1bf1014e093923507f23e5c03f81e700a62ffc236896111a206a48a190f484e73a046e241cf801609cc00a805f039e017c77980150002339400a800100be3bcc75c8d3108960a92139c05f002a0004131cef31b8108ae1e283bf05e107ae2258ed8839f000482841b79de609a200acdc3001600543c6805f1bfa049c79e92351d7238046998d9b1be6113c26e83d703d504d601e81771a9d005600580148007113c027811b02f206fc0c6813500063b620b9c19f00ab059c0e0402191aa3ce418e81b6802b017c7798eb908c211b400a8021149a1b4409e912f056a015209ece271ba638446a3844f0455041e0c6881a802b017c2368ef31d72098c01086d1002a0f2c87a866b149a04f46738e8102e61d046e68d2b089e041a0b9ce011be62f0c699413d885e037687e88fa802b017c75c8ef3004230f413180c309ea062c00a40219b9638b470b8d011786353200ac2531bba098c27a805f002a38b468086c902e5005675c84610da2008421790fd086630f406e82531bba030c27a801508da110c1a183cf180e23ec33587170592073a010c055027a00843b6426380be3bcc75c82631b0232f46b08d751786344a131c4f51b86017c24f846d08c2049c75c8e030da2098c1e581790eda0ae403d81a911f60152131c05f1c06110c79c803f024e146c031804b1bba094c1398263045a08dc5b4427388da049c75c828723ea09cc17282dd03ca3262143c1df23de06d4219834284c72ab4542875f0a8501ee161807a843f00046fa4217842e2c8c6ef421782c22b4a0f9c0011bf5017e00580098012017c6e4415f845a3f7a05ac05703e5017e0048dcb00be0ddc13180b51b8a25541e580e6816b087c0048dcb00be085c1318dc3016a31cc15083cb229605f426c844906ee41ec3e487c70f961d3439d8287015e057a143cd271fc206348fe913b02060a1c76942a1880231ca0afc9af1c4a226a05acdbd18e6100434d853709b241ec05a87c9092e1f6403585031b1205340af8d5f00822762131c1d31b85085e10f8009042e017a0d7c177023606ba10bcdc3246a1e3410b424d87f6370210bc001042e373a0fecc930b6d039e0738fd681f705f43fb405f843e03ec02f80091b96098c0fe8263042e33520fec00903fa087c07d8449042e470463c42178a6e17c453541fd8012372c02f80fb06ee074c1e58407229609320a2c88f1d0103ee0048dc2812b1d3c06a8f5280bf002410f805f1b86112466791c118e5017e6e18001199e37041178257080e0d32013c4491b8a136434d85370be20a8473f8e7b1abe1f3404a83f908dd007e1ff8f688013087c00481fd1c1e007c0138e0118721e347eb83cb131605140738df8804f087c00481fd1c1e007c27a8193136d007e02f86b51c0211240c083cb0e36085c00f8fd71c0233b425e86cd0bfe1ad41e590ab08323804013890f1911009e0008df900ae3a3c01383f31a72063407d405fa09e378c7008ced000237e402f8da109be05540478741139234e422f80dd04a60c7c59c8aa702f635c202fd04f1bc6380467680011bf211240b484e704a60b34644890d0e821d3449a8d3908be017c0cd90d70746387457091050a250b362ff8aaf02b63b6c6b842279b32376c0a88d6883fb07f411342bb9bb6056c6b442b39c622eca158c16909ce066c74790d716f6106470e90aa855f08ec78742a583c634c2141cd311bb60a0c6cc41fd801243dc15282350bf2) (ReplayFast.packedGroup 6 0x34e4037844b080203dc705807f10b60f2482485fb01ce383a03fc4010896305c6098031121a243c09985fb169e383c6d083d1017d01f60188467001601f469a822f0fe201fc8df87410d1e112472691371a6e343c4a1895301ea218468d40f788ce002c22580f710b60f2482485fb1c1e1ad41c540f788ce002c037844b121a243c3a085fb0e9a383c2258a5101ee2f8a084c181054d041618f882e817f05a43a2873b0e821d340238a991da5025e04b80bf18e5033684780cc817f02fc04b81d2817f025c0828109056e1004233800b1b9217c47a587c90fb214dc233800b1b9217c45f783770786486c6c480bf00d6357c0688dbc8213025c233800b1b922e546674105812e349c233800b0f5e372207dc163126102fe22480be81ef09640c681de81df0bf44ca40a98d3202a2076c553060903a60978c6681b30d2c810406d8d1201b2066c4ed218a0e8c6b340cb87ae037a064c449238102fe29b89af031a3dec293876709561f3413b8fea816736648398d9e814f346c0a98d0e812f025c2338377017e029c628800b089632240598c670192057c63e40c9848a05f408a810518b502ce2338097014e002c64480b318fa1a6c2bb83050312316c18e8e99083a3baa059c467001632241e49031048a00bc794819903e24532053c09706ee02fc8388467001634e4023844b00de00d40598737080207e4836876b0e9a36fc2fd8e0b014e0634707825903bd02fe05f829908ce002c6448c2b001e32041eb8447078640c463390ef076502fe788808308ce0a64838800b167e30ac13680af00de306444d800f003a0f3420582ab02520c5c07c4097812e311c05cc467001641c46764097812e119c0058c891ea61d242ec81911911025e04b846700160fa448687450e7641c4059d1d51a7102a63488f2b07b60f6430c4097800230ac14c8f11008a1dac6fb407f806234e411785f1115e46fa03ec22f089646fa036c68b0741009e0fb85530076085483f9196802b2f9c3a0879a80271d4c8b7400380160054001801300da37041eb8dc31d72371c2248dc91b7a009c3c683c31b8a43bc6c4406d8026000c6e18dc900a708947b14027802637041eb8013199e000c0098dc9045e36f46e18eb91b8e1124028802705621efc6c44021889602ac796846e8007004c001802b00da333c07d800b0026370c0368ccf00421e346e28d27000600ac2f6807d0fde176472687b70f9e3d2c6e3923500a630f46e08d5f1b123f8c7bd84ab031a3c8203ecdbd1b9217b442f4021802648d412640158026370c001802b000200546e0401380421e34001801300da339c03f8f6304b201f203fc78d19560974673807d8332002c037406d800617b400591cd00dd004e010806d00421e34009826919cd004e01080030bda01f400980011bb60ac401c81d71b31004e001802b0016004a03ec07d00020b44698407d8ff234ca009c0210f1a000c3718eb9002637fa036c00303021fdc015402180fa48d4010821f001601f4029800300de00ac01085ed000203ec6ed806d1ad101f6010807d00fe33a400082ad1be901fe03e800312820084134802100fa3ae400081ff1bed01f6010807d1a6a112c67480030016078c037407d804201f4655800b19da00046728ef3164a33aa03ec0210002000c2f6807d1a6201fc6878e8101aa3bcc3e490211a6d01fe000897b1a6101f60018021001608440374015871e0052010c00b1bfa008470080030bda00ac07d8ddd00a635ac036c239057a07dc2a981d480a7000c01580fb026900ae00586168043002c00185ed19ce076c700401580ae101c5c28665096e0a4446884b108ba0fd41bd81270d4602cc337820300fd000e00580211b920054010805300061e346e28ebd0bea48d46e083d7088e00ac813821b0b3e16d43f78e8320e61c8c7b58dc709ba0c7446a8d88805748d46e084470f1a371475e85f50db61b24015806d07f229ca036cdbd035e357c1c98a548043000c0108053246a00046fc405f8db6063c3648b7480a7014c02f8dc880c317d4349910f0601017e0298ccf0072090400180150bea1b6c02f8d271d7201b42ad855316e5017e151800104c601b2029c021000600543008ced000237e47798e0b089214ec4f140218006005430082128007000c6e140119c821d22001ce01002a17dc001878d024e37f434980111ad600840be9027043602e40e240218f1a37f434985f70db608c2008c0030f1a37f400a8693024e17dc01e8e99083a00840088a7c804305dc6fe86db1bba1b241d88ad916ca05646cd917b01d23baa008c03d02ee025c1b59176800738040018ce7002a1b6c11d802100be06040088d33024e3ae479b8d6b1b3637fc8d08d18802306040939137147e00441b38053093a34ca02fc00319ce008411d80150bee018401f897300bd018600a80611a663ae407b8dfd1ad6366c34980ec80c3049c00a81671a6637f46b580c92079017e00a805f1a663ae46fe8d9b1be637fc349815721f64592010c0151bba1a5411c85f700060184779807d0152008469989af1ad6366c8d08dfe81533aec89b82c7147d01f600a86db1849018600a8ddd0d2a08e41d885f700061b6c03e80a900c234cc6b58d9b006e075a030c12709ce05a405f8f3700c237746a48d1302b62b6455e8ab5038e12e411940a99bba005436d805302f6))))) (q (q (q (ReplayFast.packedGroup 6 0x3ea2140c6930bde16c213ec0310d3607f446e42778bde0522137c60d2141061e2f7818684d3021c27383a084c7002c22b81ed0b420b9a130c1fb00e909366238d0319d508fe5e18df4804f088c01342339f3a107c30486d10fc6450459040eb8aa608a48b4401381d648bc21787bd002614c2118c6092375089e0018168844b05f412290b2843f154c01a81f91681005e22a8016820b018c082421583a6342a0c1c2dd0305084e85a800a84232aac0054203869e002a0ffc1d307d507ce407800a83db181400541e1887207820f5c15f0399079e20e847c83c3183c8304005800a0d4a0efc6931ae5076e6428df51c0e3eec8a341d98e9e1ee47cc41d7820606340188f3a83ab090c04841d38872002a025c4570015005e191801712990006000804a839f000459b41cd800237720e4c00119fd071e0008cc6836f000471541af800236020ccc0011bad065e0008dc28327000467d41918002389a0c4c0011c5105b60008cfc82d30004641414f8002301209ec001181104d60008e00825f00046f9412d800237f208ac0011bfd03ce0008e0281b3000469940cb800235aa05dc001181502e60008d7c813f000465e40618002366a02fc0011aa901260008db280870004678403d8002308201cc00119cd00a630a9040800304540004021807a40c2000c04908ce0184014802119da012403184a3000237e42258ef312f6382c2ad8d710072381c29b815d204622042c28a66807300a40108ced0092018c25180011bf237244bd8d71080e32947798e0b2136378c814823d02b60af4764905914010086024846700c2012491a80291b9237e41fd804900c6128c02783d7007a40c46f180210bf6383c7c9817702ca35c406f8da0804300a402480630946013c1eb803d1b9240c43c68e07010601bc01c8e0b0a6e105c010805f1c1d008601480490f1a381c0418dc9007a40c401c8e0b0a6e018c251806f192a3e4c0c682cb03b2008201cc0291c0e01bc0218049020200e4707853d00bd00e609083d1083a0d0a014c0b9013e01242038029007215fc652409f81760004024809f1a6102ee014821108ce012400180bb0092032c2ad8407009232942f8855322c228d2065c02901120fa205dc0011b82012452680290ab602ec06580d8817702ec01440d9800237d44928df68197000405080491bee473c84d855305760a0c0b48a08817701240a781008173012423380608053119c024802900c309d40014029825a032c06c85f100c20124233800320ba48d40cb8127007a40c405c81651f2603cc0148f77017500a62a9812f0052376c6b48135060903ce0e485371c1102e60308049246a02e40248467000600f48188553009241740cb812f005203ca097d1ab1be903ce6ed80f31b3102e60248467000600f481881c90a6e38245878f9302ee02e2030c04908ce000c82e9235032e00f48188df70aa638146f083fb0d3608fc03085b91c1a1fbc7c98c951c9a05dc0b2818d1ade3dec6cf40d98f1a0122065cccf0be204b4675855b0196036467440cb8aa601240008ce5080e032c84d8cbb0726291466d412d88ce0124001812f025a04f40008049007a293482e903102023bcc2f883f911ca07346ed413d800201247798df4826b37ec5508dda8173377c05c8d6c826708d4666412f836e0122096c0491de601243c6826882430f4419c40bf8792480c0bc811b035202fc6f3402987ae0fec01440bf80360482054cf250b6501f682e800280a73d4c3a48e730bb21d04120859f14ee3dac5f385b704c202a2024c12d017e04b40298c5100fa01242fc85ab0aee04ba047c57703ee2c42029c05300910046008808e825f09748768e5e825b41c4024c049022a322208ec2750d9a09446c2404980fa09d4102811500de012208ac4670015041613a81fb04f903de056800f023903a63688c3281cf055463340dd8b3e2f9c85440d782c6225a065c17b094a047c51f84d51e5e07ba064c31f045a461a04bc43f02fe2534910864b09c2020c23083dd08d2037400b407f82ca3cc203ec07d18e601f4233800b1b9208142ad8553205d01f604b807d190a01fc0648f870f0a31f462d82991856122464080450196319a064c07d012e321403f846718a2002c644843f1f0e1e9474c8c7d1a3a00bc62d87ab0436319c15e831f016e05447b5877d0efe25dc3b380d710c6125c9108c8680ff01f403f80bf8002320203fc29900fa0ddc04b8c85188e3144233800b191217c405f8c5b006e039c1fc80c9190e167c11788c1058a1a3c03f8c8a81cf119c0058c890be22d5a064c0372176254c4a18045031a03d40f540bf88ce002c64480bf190e00e4120840f058a0fe4645811f094a28fc7ea917e817f112c233800b19123ce405f908901d21f2205fc3f9094a471205cc1911e4a0b4a03fc60b07a2078203ec09700fa01fc05f821f000235a40648d3118562cfc24480451f0e21cc6cc80b91bb503260238d691f0e05fc3d58ddb044e366440e80de817f01043d2821e8173041406f407f88ce002c03e8097053241c40c98d391c0e011c74c8d7101063e1c0bf84c70f5601fc6d0831f02a2220c06f407f863244244b5407d88ce002c05c800100fa0a646fc807f019237da03fcf1100fb02e404b83770002119c005807d1a6237e49098467001600048a38df880fb119c005807d1c0e) (ReplayFast.packedGroup 6 0x10bc076403b8d1e1a4c1c580f2803300840198009003200ec13790a105aa0e3c03f8cc907f242842f680a3089e0b4c6e040a399920fe485085ed01dd01fe230807e8077008401d8057832e07ec2f98249032d00ee0048021008e00ec03080b70066156c2a981f90452210c8124019801200842308039174a2e8c02b80a30156339420184b315aa41bc256845b019e046407880190b9e159c26984bf07da091a055c0ab199d028e010800900ae333c2f981fb008e107401c822304ba0aec145844f0f0e33943a680a30f25015e01c8461008e0b1c3068485051a107420f83f919ca015c39b8e74815707ec2f983ff05050026010804700122f345e48d6f015632ec01880df1abe2ecc11d81fb0be626a43a08745116e1d3439d825f1fc20516070806881bf00246b780ab1976008401880cb008e20f406f810b1ad902ae0048d6f08a2032c22b8021008e10ec24185ed0c1a0b246af4009804200240558ceb028a371c11d8b9a828b045422b883d0c1a3814146848509063a046fb83f9083e2902055c11508ae011c21d82d5090637dc2f6860d089e0b246e34009804200cc00480ab169e037c228816b0112011c0508d97121a177c3a487410e8a1d1c17b85d90e9a1cec73d815d1fc248cc0c6814503a20a1c0a3859f080641cc6e041d188a202246cb890d0e821d347f08145031a05ac05085df05ee1d1c73d815d24661d1439d87490bb2011c1fc81e3028f02246cb8dcb0b3e3e7413e841d1b7a396c18e814682d705ac07a8145102105ae21b8063064a00947a186630c4e197c0b58bef1d3e2c6c14341458142078c8fe40df8112115c2288021107a1834146848509060fe420f80df042e216c47081f108a224342ef87410e8e09644208e7b189e37d49198dfa81bf0f2406f814d02ce23d404540df83ae0702055c00908ae008401980ab01be051421d87ff08fe0fe4900845101df011c077817d02ca0b246c48dbd02be3712077c43b013a086c0774145815605140104195a0f22e4206fc0ab0012114401080df1a3a086c22b882707f205fc01980ef8fe61dc473c40df88a2011c66781fb0be60aea055c00908ae008441e860d090a0a3424183f9083e10ec67283d719d213647d5827506ee11440238cb50e9e1ee400f83e70ac61ccc2f285e104b2099c0558119031a147c0e183c905260afc42d84b5169900262288021001200e406f81e3032d037e5a78061027a053c2288033008e167c3f8822f012e1d243a087450bbe04b42ec874d17061cec0ae80b504fa3f8407981cd031a06541e88167227603bc44240978fe208bc3a487411ce61d347f0818d215e0c747b5400988a200840238097032e002416440978042025c09684d90042156c2a9822922d2167c06f876f22c6073412288ec833f07f4759418787f20a0a083c43b08ae041a0a2c063024f093466741178e82063453c40978f563e1c03082f50399021e20184b305ad01fe2708469012d00ee23084ed033e059403f81a10a6219fc1e48b3a804b10dc22b808721563d0c13483df0a2d008601d80211912316c6408025190e045c6428127188e0abc0938c4702ba00dc0b484570c1a0b1c24283f903b21e6a093c16904de31cc2cf825d004d045e0b48c89022e311c41e82ae822f2e2c5c68096804b00ec0108c8118b6322408b802518e5045e22783d71912045c64284d9024e05146234127991205a421d87ff0b3e2f9c64585770fde0a0208bc83d02d1041e1348f410b52145a080c457076a0fe40384097887e05fc04b847305a103b61fc8840804300ec0d88020816b167c1178276809f3bdc9194021800604bc22783d7019604d40108039009e04b40ae803713aa167c117879b04ee1d040798be717060f4426b811506720402027c13521360734121815b0b3e061c079810719290086097804f07ae032c09a80b5025a00840e680df8d3603b205acf872056073406f806080e3115c571841d083e015e027844f0e9a1edc77f898d031a0964243403b8076015c03880b51912316c6428241189a1d247398117134631ca08bc4030c4902d6845805680e306c402bc1690076000c7798115019604d41208ec900c202d425b8553080e275422e805700e2156c0938ca51a2227144b38235022e325409681cd03a203ca11ac089213607341c9823d057900ee17381b11912316c6238403007641dc11a8c7285cf05a491a8038857b095415e8b3285bb182424242db880612b400c8437216e30cc27083bc85af116c2e2852a85ab10ec80642358aee07dc11a42d383f60a0a168c083087e0f72167c25d227903b607680ca801317b42fb8008859b1a6c10f41898d2a1a6c0c442cb822a0184228815e8507088c14142c983f60aea163c60d20c10436007801b021a3b7a162c44f07ae1c8c2ce88408587090c18f8db68577088c81642b98b3e08bc34985ef11810ade80b8768856b365c48642b1806245f45d98d88855f31cc5e18c8083b31d043db80d5083e0764743851883b71834830841d090a0fe441e845703b50ab65e18dca847f08fc6e2413f827e31ca0ebc1d7038904fe09f8c868507097414142a5988e333c0fd8ced0aa6156c1028a1c854710dc1ee42a182f23db211ac235232e41fc4d140138c12004a143c031176607ec2848fa88027115c368801285070a2c3c487870f161dec3a6873b2432)) (q (ReplayFast.packedGroup 6 0xd4001860d0362028400481ed010e01bc049860d0c1207b40378c731b96371401882b88007006401a81ed00de0024097800302d2013c0968065006207b4037860b057203ca027c11f02f628fc2529137009e3e3c250404f8c16083a001c12f089e0f5c05d8019006a07b4037838f0bda002401f80030c16473c03380f3025a0184349804f017e0b0c0e6404f89ba055c027811480cb2f0c0cb403580e200d40058457003200240458c81006239b41018dc107f207ec7d4873901aa01940ff808d1b3245f46fa4065806239b46e081fb1f521cdc3a6804700ca37da045c0350016115c2d0801900e2080c1fc88410e82184c00584571cda412c6394071806a06c40054035803200d40458071190203bc6fc407180e2006404580ab106a3222055c01900e200d40458093a0ea0aba038c0a1001200d400c80890116024c04384571b9237146e08c7307fe02ac6e380710e820ad2055c01909b20b143a091468127102c7ec81971f8a298a043c4a5011a10dc0b780870995022e01a80578362000a01ac0190012047c01a8057107a12148c183f9011637d46408ddb02c23b9a045c03500ae115c241841f090a0fe4004811f230620f400c808b1912381c6f1803102c2210442e408b889e0f5c01a805708ae120c20f848507f2002408f9183107a0064020808b190a31f40498f390147057c633409398fa1a6c64384d90aee0372045ca411219015e0b4812f003246bc09a4035803200240d88135017604bc033844f00c2473c096815703d606c409a81790246156c2a9803515a10106044885a806b21940794019808200d4010804100ae080c1fc803503da00247fb81b11f92311c67280191ce9015e0498041036200247fb805704ae0814045855b01462a8c57640a3826603fa049c009008206c47fb811f23060a92046c17b094a0c8a01ac041036200247fb845700ae02340458ced188e16840f68439040600d483783f91f5241e4672408d80ae01040d880091fee049a045c1f71889021e0bc811f147e129414b8faf1faa07bc27184d109aa03f420184b880af01040048ff708ae39b46768009008206c408f9183107a3fdc25a821f188d0106020800b026a015c11340418012021c24f8f3908c2002c08f827506ee00e40208177030a425474c90311e5e24e47bb81c5083e228443986c9034606a48b58429053e023417885e70bca14a42b4856b0c66102c25384ce810f002c0438135022a089c6818196810f002c004811f026a00e408a804102ee425474c87a520623cbc10d841d025a073407981890b3e136416585391896328424b831d09fe1a7410c4075a0e6064a033c1630a2100862308086802703240af400981560084004800b0872115c0f685a115c641bc1fc808b215a037c004800b015642b4045843903da2b8c1fc906f03fe008407a80130196213c6e0401381160024005843903da02ac8378ae307f207fc85680a3011200842d0908d002637040a08ddb0a8e0b3c3a040138546115c651801300ea1d040f8854700ce024a045c009001602ac21c81ed15c60fe483790ad2142022a055c0210012002c21c845703da16848208e6d040641bc1fc808b0156033c06fcd5f04c235a2067c0210012002c21c84570b422d3c0518269019637d46e0815d109d032e01080090016115c0f685a100ea21040fd874104e502ae004800b03da115c8208e6d087241bc10183f9011600842d08dc704c237da051c0210012002c22b81ed0b4236641308d8881170084004800b08ae07b42d08cbb199e339401981948043002401081ff0a36002c21c845703da1684571906f07f210246408c5b18ce21043a090ad214231cc62380371d0245e41af8c848043002400580210362316a010c009001610e422b81ed0b42022c0d8820320de0fe4640802110820a54642402184d242dc0108c6701ea320420a8c8681170024005845703da06c48208c468043102480840098042002409a806f1ae2022c05580a319da01bc09a806307c601c43a087371d02076c82140a3826a33b460c806f182a382c5a78da1004a381c7408741014602ae1468df88147382c60c8135182a009470384d908ae01bc1ff82c48117002409a807f88ae01bc820401980e21cda004c021001200640658bcf179601fc65d8031014635b40558d69080612cc4a184ad0522033c3438d531dbe046404584dd20d2134c3a384970cde39ec0ef850481570064010807f19760024065846120ea0ffc6af82c70c1a07648a340a38042006403f8cbb0062002406584e105b6037c6b4860d020246ca03fc0090032032c010826f1abe17cc0fd8187199100660108019001201fc05180df01da00cc05587410e9a1d2445280470b3e08bc07784030466480407881fb04b503c66e282771b9503be1178b9b1b8103b601980ab0e8201c42f6860907c6167c117823f02920ab206fc08908c2138416d8d97121a1d2445280df1b8207ec2f9825a81bf02246cb890d10e21d02055ce81200e3712051c07f08c2018c163860d090a107414683f90242076c74081d9016a37ea03fc461008e018c03f87410e9a3934055812d02ba028c259894300c23b740c68f21016a03ca051c03300c604bc05183d7089e135c00a40ab9c9a1d3427080a31286254c03080f5031a3b72051c12f1fb20ed203fc0330fe101c6230810100e2) (ReplayFast.packedGroup 6 0x29600581e1002d023e00880928107185483040178022024c00884e1011e020c064804b1ece10fc0bf85151a3a01cc664801706d644a2047c073086e20f404780a38022049a04cc031010d023e00881f301b101ce008807080c31a4c0044039823222a2008c0a31e223cd402e812f032e023c75c8169083a003c00880e5007205f404c40118146002c7888035002204b40cb808f09da018479a805d039a01cc0af40a3811e13b420e80111e6a003c00d8f11034e419c7c48f5103e644841c78677098612ec90d81c3014a0f14596408f80223cd4007801b034e14d404780a311b201940668111243604a4052c1bd0386447c1e28c1081471f0c0088f1101e600d40cb812d01da1a4c7a8825922ce2702047c1a708c614b425e84bb0a6a3cd402d81a100b2023c4ea82f100ba069c10588d901b5023e0d388d90909004679a805d1e223ae40d38463021a256401a80110072065c83a812e8033073c07a80190171009e2cf8026808302940b48041010e10e4833408782d20294043804100c9021e0478c67191201ac0208011190e05a40528b8d1716311c11792312436034462d8be5031a021a047c06b014a2e345c5921b02ce066c1e28129037501ae63e8011190e05a4035841d087610e421b8c4719123214121808f190211340518169014a11640cd8e1f01622cfc62d825918e60cac626408f82d2029402e829918e617cc08a835918cd01ae052816920ce01060088c8702d21824645806b190a14e4020406b814a05a40578459171a2e2c1388109014a05a490486091916013c30681ed18fa255462380e7026501060b4860d18e607b4102855b011d00460b480a500221ff46454011814a3c440f98c8918e617dc05281ad015e010463e81f3191205a45c68b8b021a069c79a827104563214007817302261a4c5cc86870022311a020c1f3191205a405280410bda1834639823900d632140d388d909da0454633406b82d2043405240418272319c18f81f3191208b40b480a508b24894642869b1e66056408a87a10fae0d5403586ff09061214645841d0da2228c2608040827307cc644859f02d2029422c81ab0272322c0588743218a09b40a6831d12de31ca09cc45909da06ac47841338d2a17bc008c22f002104ae10a8263042104461c7812b08aa120c1bb80cf05ca0b644d382750412188c21c86310256155c20e81110ada0e3c580857909820672095c0cf05ca04ac0d8813308ae0e3c3189067083e074c146856d0bca096404481391852472c70d8b96827317cc11d88b7171504ce22b838f20822e8a095c63105ca2fb4067826d1ec615b45f680cf04da0e3c31682e3102e178c20f87ff0db1048e2018122824f06c48068123814203c405241218362029208bc60d0555045618f80ee821b11645ef40e3874e038a025c00b009607b4820408381060214064410b82fa0384102855b1535040616a809481ff3a2c03840fd8d1e16ba07dc14d246503c611d8e1b012900f686c803c814f029c01c40ef8b3e1e0c42f40ed8bee00d2072d0750069029e01a807d02d2029c48687490eea03aa053c22f0069000e00180a681c3000c1a840df80062efa06ec0031a8503660018d38819f000c5dd40cb8006346a064c0031955030e0018d0e817f000c69640ab800634ea052c00318a102860018d26812f000c69b4095800634c2049c0031a6901f603e8070811b002c2fe85ef0331022e511827f1471021e09481c3037a0f140c5407180060362032c4592081017e229840307e1014e0b28f850855011e201845a80831c7447f8716807710248a2401982ba055c02f400d8e8a1cec3a485d90b3e067a004c59f1e91000e001800d0042000c0068ef3003200d40b48009032e00b60fd8f4e80130064001800d1de605a401880091e720184016812d22fa1d1c73d84dd02ae00d408f803b0a0a125c83483f91dcd00b608f8a3f094a03a4619895303de434a006c00308ba006400480a10082100c101808700a6011c018800d009e382c703847d08a2042c20e8da118de019c0c68de302c22042006c01900a600c405080090082000c2018625010e00340168d9f1b8e38148be874903f617cc154402d801a00640298031008e028400480410006100c3128087018600b4158810b0e921d043a28d8917ae2f6c452874d0e7608ec7338fe104be07ec2f9806901c20a3a016cdc505663672006c0530012010400184030c4a006408f8067214e451c3a487410bb222943ba874d005a371c0068de0805b3f840c6814b005a31ba029c0090082000c20182030c4a0064202813f1911010600480030032045401a8065008e014c0308041032e2ecc08b80fa80a702546f74041822a0064004800300160194018803508a2275409e814f023e030c038812d09b2429c045813907f2014c0e6804102c2024457f81dd11c1014e095813d029e0cc42a980528117058c1e681bf031a232a038c009022a006400180650062025c01a4067823e429c22e840302c6019c1f881390c4a0a44202810d078a0b0407282051f220c6a033c38f03ce4322012c325004901964bd8168809f07b40374035801604d2001c0190012030c05080350bda07b403780030c1a18240d88087009e32046008bfd1b8237ec6fa8047006207ec5d9823b0d261d043a289a9116e202c3a6873b04be0514052404f8032))) (q (q (ReplayFast.packedGroup 6 0x24c09a8fc500a5001600b80048023004c00240098012004201ec03d00090006000895480af000402b40cd80021282065c1090009032600480f8811b000404640c78aea0012061c869000902fe1538004817b0e1c00240bb86b2001205cc0011b7902d60008dca8163482400240afa4360012056d1b9000902ae86b80048153326c00240a59ec60012051cf33000902861388004813f26bc0024099815e001202dc05b0009025e2328004812b00046e4402b800200aa049c001032d023e0008cce810f00045f740858002371a041c0011b8901d60008d5e80e700046c4407180020f4a036c00104a501ae000824e80cf00046e0405180a20012032c00104090176058800480b302b4002404992fe0012021c19b000900ee0d28004806b1164002402980ba0012010c00500b607944bf401b8012001405e80e3016100661288001800a000422c8e6d0041000605d80051856003c00d827104ea0ddc057846520ba01040148031011200ec90d8119006a086c000804902120a8400c80910e921dd40214049800a00d4109802901120952000c005006a086c13a837724360f3413880af02322cfc0c68c2b001e006c10984650006417402080290062022401d81b700922f940d78eaf054200040c8827b039900d601a8005015e417413682070bda014c020404f82aa0c7c15b81368087001482e8041005200c473c4029800a010c85a8005009e010c014806f00c901560328004809f00a46768005216a010a014c0430b560086002827506ee183413682fb1856486c00d800f079a00a418a915708760084150847680430014615805904ea0ddc136860d05f6486c1388299107a000c22c818320ce107c010804f0ada18bc314865d097200e436c404f800a09b42f34047845a0452021c0050016010c023891f2062073409a905d00820b340964047800a003c6154043800a00ec0e38047000605b4027809f016e417402080330086113426f804d07ae002c3e281c8809f010c00581c90b3e473c03a80050016072482e80410ede03aa023c299000900ee4d08004805f0f0c0024029800a09b408b4021800a09b430685e4801b42440024009810a001602781f3000a01c4050803b005e0014038800d001202ac06c80210362011c01484d90a7202643a381711cf602fc87080670195013e0f9800d01b202ac2f7805501c2013a02ac00500e23fdc064802f02c2034c05f404f800a01c47fb80c90c1a00bc006800901b213d42ad8b7d15a20904364837516a10036038800d01b20eb422b920b1cda010404a804b0192028470d8003043608dc09580be80773fdc064400d80e2013c01d8041000a00bc02a8403012a01342d58ff701920264035822f017e243434d800c80d7013c0698004809f01c402780c91fee0012027c0710362013a02ac2dd00e1013e0388609090a048c038402f8126473c0024029800a01c40d88ff700520102002c0030009002601780d8800b025c0278095089a0f5c00284d9018601c402a80c9009610ec06c87ff015614e43498009008200cc026806b09fe140c06387c480d7001404b804f012a0f5c22680550192012c77c80d88013012c06c869309b201c422b848101fe17b410d800880ab025422683d709b2030c01b815d03e6005406c404f80e20b54064805500e2182400280c302ba3a043a38e7b012e013c91980aa80ab0a34038402f8d2602aa002c00501250096044806302390016038883d00e200bc0618071000a032401280d900aa00dc0508041009e1684101806b0a8e1d1439d840317220252035c21b046e201405f405581ea056c0ba80be805f018c09040258006030c00280c900e2025c0d880a10be608ec03880df019e10dc0208bb31c3607ec4d48749012a0eac45280250806032c07a8f9d05222f94055818d0b0602fc0c084f7037e187c2b381291d36126454a400580e2028406f80cf086e012c68e87a50f1a036410d802f008207d43ff920101c200140808107009a2e0406540538aa602a407540218006025a00bc4590402066c0b180f72435004e0cd8054802301b41974003802201cc0098003012a100c10140038022004c02580c900e604840188003002e083439c81ff01aa45f406540138026000e00880030141004e008801300420324039894301b2011e0788120804301cc21d80528027004c00880ca802701ac008807300263fdc064802117661d2439480630006047c09185f303f641d404a84b3008e134c2b1866701c2165a035c011024201ca010c01101b1004e00880d90026008400b815300c6000c00881fb00d6032408585f3017e08e408a406b802e018c26e800300e6004483a823b101a063404a81230966011c3c98533083a175457140218022030a001c073000642b4009c087036201ca001c0730022000c13780c88007004403990ad0062005c001851b017e108c06c801301963ce461e80c3016a02aa009c073215a004406c81d50e9239cc009801680070044039800300420252001c017002201cc1e48173044a032406580d3018602dc00183d7009a36c2014cbb30191005e0398017011e004403580c9087e263c025845500522552035c08f002e00440358073086e020c050406b80e606c4051808f002e01cc21b898f00d5028e052808f002e088400880a31c3603a406e40a3811e01cc21b82750145) (ReplayFast.packedGroup 6 0x35cc0ae800304fe09e44fd810f13fd0016004800b0026001c60e8e09001e00446b98179000a379400c874123fd0066004800b1b4637948c58e09006a028a008c00b001e004c0038089007a000e004800b1c1231343a0874500a2393439d8003010237ea001c009001638240018e0d09b200a404f80bb031a244c6d1400780a20eac008889700120eac009800f0186004400c818d01ae00340a68c2f04421d1439d801b1b4201bc7038853090a001c1fc8017120d006e00480030026030c1d5801101ae003c00c818d029a05e40068221185e1d04726801b003a367400f8ee0803b000c00980c30756004406b800f003206340a68179001a088400d84d9003a0054026802e803f001c00ec013001e030c0a68c2f0e8a1cec006801102f208840448609090a01b41fc8a37050a241a00dc009001a38147058d9f004e378200cc11f03850046004800f0756006c02180110386085c00c401b8012004c061800f01120eac3438c2f0e82393400c81c3031a11e4004800d001e08ec04483ab0d0e00640e1818d185e1d244528003002e17cc323828b04b2029413540198026003c61787450e7600c401a8103003206cc02c8045002e01a200cc0550025003e00781f30001003e005801319de003c00ac40305b9003e0098ce50756003c028800b0012000c675844d07ae33a467780c300c613645d2800d022217cc00f84ab0c120b7404c80a1015e00e407e8130801f002c0048013000633ac672844d07ae33a467780c300c61364891400b806e00ac36d800b00320054007836b00a50056088801d078a0172007c0190db600ac007811f002a008c0bc807b0992008400d40238032002c36d802b006a02f4007801500e20a6c189801b802e031200cc00f0056002c36d91770031005602b8032801f002c01586db001e005400cc053003a012a00ac009001e00ac001800b006a1b6c01f80110d0e00640118375002a28343758a06802b00ac08881c5038200ec55d865f0232016c0248259099a12142f68129001a014400a8040803300ac007800b007e000c01a86db0096006c21c8018801f002401580510016003c027835b007e0094343805480bb1984057404f80161b6c0158035017a01c414d8053062600745368051002e049200ec003006a006c21c843b00d9003e004802b006a02f41d5800d00a2000c00586db029a0da40da81b900e20a6c029809f00b20174189800f003a011412c80c907f2017c7028df5089a005c2fe828900ee1e1c67487b70876007c00d804f0b12030202fc02b000600d40da86db017a002c1b4807106260174029829b001a014402f85391bc21a5c00b85fd1652176c593405f801200ac0018035036a06e436d80bd00160da40388313013e0b7c029829b001a014402f84d109523574536405f8db612e43158d5d03f60302029c0090f221b2421c915480472744011805c8097012c52e8a5b0dbe294a025c04b15061bdc538404b8dc21bac537403f84960002019c053007e00ca020c02b02222e94057400b801200ac08880350db6000c006800b147a1984397801b014202bc21c8f591476063c1e28379145e0c2418686f10115002e365800a804b010c0a180248057014436d808d0056012a012c0ab0086109402c401580620992005ca33147a1b9437586df147228bc14e8a3a8013025c028800b001a018400984370162455403780a100ca00540048019004a07ec020805f15d1018e03f8cec80c3002c00040558042005c4fd404f9632147c56f400b83da1434005404783ca4132010c021062a26ca010c02120990056286838f00a2018c5d291af002900be6cc804f1bb500060008012804f0c7c34d80ef098a057a000c07f087600d4032802f1d32044416a8055001a17b4033800f009202b412c802700020184023817d013202fa000c07f08763a640068067001e012412c80270222018c0004027804e2f3a030c0271ad9011e00180471bc213646ed83d7089a01843ff8de4808f167c42f804701661fba033c43b01362e64035406580ca04d4111800c80cb003411183e90436003421d8d4a80c700d405080990195017e66d831f198501060318064806700cc020405788120102029c11b0081014602b8040807f00fc020403985c200e2012c0250019013e117804e80970414006403d8276003201bc21d001900ce0288078800b0014009401783f6003200ac03d00be300a006c093002e020c21b87ff000602140498017010602c403984df006e019c22681f3012a0f5c01a808706ee0264050800d019a032c0208075017200cc0a88001002a023a01bc093002e422c04140178006024c00b8029014a0d842eb828c802f012c0478093036201040188087002e00140398157010a136402940178096023c04284d9002e3934049803500ea00dc03e8073016e244c0c6809f00b2019c02283d70e4101f6025808f006e057404284d9012602ec014805380ce0f5c22681f3002a0252025c0171c9a024c7fb802f00ea01cc61a8f7b031a02a40be831f0171005e3eb808706ee000c042801703e602bc0638095025202d407d81bc802f1d040498017011e10ec3ff80b500a6012c04a4053812610ec3eb87ef006a167c9198693029a027410d85b50bda410200bc01700820224018804300e607cc0ab83e90121005e0d880928027029c025807d0082)) (q (ReplayFast.packedGroup 3 0x6400b8011001a00142f9801d0b560fa4001859f19ca0f1c826804703d2002c2f187870da241cc675400396262bbc001836b06d22c9c27d8a9e803b00142d5885b0032336c006801b001a00142f9800903961e2200cc0190019004600680050b560004008802d000d006e00280170be6002a00cc02d0009002600285ab00020034002802d0011005600285ab000100160f98004802708c40094011802a004a007c6090025000e0018afc80130024674400b80060a3a003c00b19dd001600580131c1e001400a8df8800b001404483e90c8d00160008cec8007002400583ab00260444006800f000e382460e8005112e) (q (ReplayFast.packedGroup 1 0x142d5802d0002001a001c015001e003400285ab07d2167c001801b0022003400280190be6339400487890f0e21b483985b519d61a3c00940038012) (ReplayFast.packedGroup 0 0x288003001a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok32140 : (runProg 6 (evenMask 217) (s32140,get4 s32140 0) p32140).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012556.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H1_R1.H2 := by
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
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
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
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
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
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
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
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z699 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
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
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z737 := (m.upC 14 0 [12, 10, 46] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z740 := (m.upC 14 0 [12, 30, 46] (by decide))
  have Z742 := (m.upC 14 0 [10, 6, 46] (by decide))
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
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z770 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z878 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z909 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z964 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z977 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1032 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1051 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1057 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1066 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1097 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1098 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1099 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1100 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1103 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1104 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1106 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1109 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1110 := (m.upC 21 0 [23, 29, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1112 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1113 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1115 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1135 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1136 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1141 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1150 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1162 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1182 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1183 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1202 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1214 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1223 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1225 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1234 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1240 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1245 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1248 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1249 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1258 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1284 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1295 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1296 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1324 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1352 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.pinC 26 0 (by decide))
  have Z1361 := (m.pinC 26 1 (by decide))
  have Z1363 := (m.upC 26 0 [27, 30] (by decide))
  have Z1365 := (m.upC 26 0 [27, 10] (by decide))
  have Z1369 := (m.upC 26 0 [24, 10] (by decide))
  have Z1372 := (m.upC 26 0 [30, 10] (by decide))
  have Z1377 := (m.lowC 26 0 [27, 24, 30, 18, 10, 58] (by decide))
  have Z1378 := (m.upC 26 1 [27, 24] (by decide))
  have Z1379 := (m.upC 26 1 [27, 30] (by decide))
  have Z1380 := (m.upC 26 1 [27, 18] (by decide))
  have Z1381 := (m.upC 26 1 [27, 10] (by decide))
  have Z1382 := (m.upC 26 1 [27, 58] (by decide))
  have Z1383 := (m.upC 26 1 [24, 30] (by decide))
  have Z1384 := (m.upC 26 1 [24, 18] (by decide))
  have Z1387 := (m.upC 26 1 [30, 18] (by decide))
  have Z1388 := (m.upC 26 1 [30, 10] (by decide))
  have Z1389 := (m.upC 26 1 [30, 58] (by decide))
  have Z1390 := (m.upC 26 1 [18, 10] (by decide))
  have Z1391 := (m.upC 26 1 [18, 58] (by decide))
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
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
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
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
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
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1621 := (m.upC 31 0 [29, 23, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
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
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1957 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1960 := (m.upC 38 0 [39, 36, 46] (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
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
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2032 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2037 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2144 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2147 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2155 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2159 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2197 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2263 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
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
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2350 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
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
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2403 := (m.lowC 46 0 [47, 44, 42, 38, 62] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2431 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2438 := (m.upC 47 0 [46, 45, 63] (by decide))
  have Z2443 := (m.upC 47 0 [46, 39, 63] (by decide))
  have Z2449 := (m.upC 47 0 [45, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2545 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2559 := (m.upC 49 0 [53, 57, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2648 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2659 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2669 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2734 := (m.upC 52 1 [53, 60, 36] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2740 := (m.upC 52 1 [54, 60, 36] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2854 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2870 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2873 := (m.upC 55 0 [53, 63, 39] (by decide))
  have Z2874 := (m.upC 55 0 [53, 63, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2876 := (m.upC 55 0 [51, 63, 39] (by decide))
  have Z2877 := (m.upC 55 0 [51, 63, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2879 := (m.upC 55 0 [63, 39, 23] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2905 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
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
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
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
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3090 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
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
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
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
  have Z3286 := (m.lowC 63 0 [62, 61, 59, 55, 31] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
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
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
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
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3888 := (m.bitC 63 1 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3978 := (m.poolC true [7, 13] [4] 1 0 (by decide))
  have Z3979 := (m.poolC true [7, 13] [32] 0 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3986 := (m.poolC true [7, 19] [4] 1 0 (by decide))
  have Z3988 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3990 := (m.poolC true [7, 21] [4] 1 0 (by decide))
  have Z3992 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3996 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z4000 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z4003 := (m.poolC true [7, 28] [32] 0 0 (by decide))
  have Z4004 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4010 := (m.poolC true [7, 35] [4] 1 0 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4016 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4020 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4022 := (m.poolC true [7, 47] [4] 1 0 (by decide))
  have Z4024 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4026 := (m.poolC true [7, 49] [4] 1 0 (by decide))
  have Z4027 := (m.poolC true [7, 49] [32] 0 0 (by decide))
  have Z4028 := (m.poolC true [7, 49] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 50] [32] 0 1 (by decide))
  have Z4034 := (m.poolC true [7, 55] [4] 1 0 (by decide))
  have Z4035 := (m.poolC true [7, 55] [32] 0 0 (by decide))
  have Z4036 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4038 := (m.poolC true [7, 59] [4] 1 0 (by decide))
  have Z4040 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4042 := (m.poolC true [7, 61] [4] 1 0 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4046 := (m.poolC true [7, 62] [4] 1 0 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4060 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4062 := (m.poolC true [11, 21] [4] 1 0 (by decide))
  have Z4070 := (m.poolC true [11, 25] [4] 1 0 (by decide))
  have Z4078 := (m.poolC true [11, 31] [4] 1 0 (by decide))
  have Z4082 := (m.poolC true [11, 35] [4] 1 0 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4086 := (m.poolC true [11, 41] [4] 1 0 (by decide))
  have Z4090 := (m.poolC true [11, 42] [4] 1 0 (by decide))
  have Z4094 := (m.poolC true [11, 47] [4] 1 0 (by decide))
  have Z4098 := (m.poolC true [11, 49] [4] 1 0 (by decide))
  have Z4100 := (m.poolC true [11, 49] [32] 0 1 (by decide))
  have Z4102 := (m.poolC true [11, 50] [4] 1 0 (by decide))
  have Z4106 := (m.poolC true [11, 55] [4] 1 0 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4114 := (m.poolC true [11, 61] [4] 1 0 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4118 := (m.poolC true [11, 62] [4] 1 0 (by decide))
  have Z4127 := (m.poolC true [13, 19] [32] 0 0 (by decide))
  have Z4128 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 21] [4] 1 0 (by decide))
  have Z4143 := (m.poolC true [13, 28] [32] 0 0 (by decide))
  have Z4147 := (m.poolC true [13, 31] [32] 0 0 (by decide))
  have Z4162 := (m.poolC true [13, 47] [4] 1 0 (by decide))
  have Z4163 := (m.poolC true [13, 47] [32] 0 0 (by decide))
  have Z4164 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 49] [32] 0 1 (by decide))
  have Z4174 := (m.poolC true [13, 55] [4] 1 0 (by decide))
  have Z4180 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 62] [4] 1 0 (by decide))
  have Z4190 := (m.poolC true [14, 19] [4] 1 0 (by decide))
  have Z4194 := (m.poolC true [14, 21] [4] 1 0 (by decide))
  have Z4202 := (m.poolC true [14, 25] [4] 1 0 (by decide))
  have Z4214 := (m.poolC true [14, 35] [4] 1 0 (by decide))
  have Z4218 := (m.poolC true [14, 41] [4] 1 0 (by decide))
  have Z4226 := (m.poolC true [14, 47] [4] 1 0 (by decide))
  have Z4234 := (m.poolC true [14, 50] [4] 1 0 (by decide))
  have Z4238 := (m.poolC true [14, 55] [4] 1 0 (by decide))
  have Z4246 := (m.poolC true [14, 61] [4] 1 0 (by decide))
  have Z4250 := (m.poolC true [14, 62] [4] 1 0 (by decide))
  have Z4254 := (m.poolC true [19, 21] [4] 1 0 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4258 := (m.poolC true [19, 22] [4] 1 0 (by decide))
  have Z4262 := (m.poolC true [19, 25] [4] 1 0 (by decide))
  have Z4264 := (m.poolC true [19, 25] [32] 0 1 (by decide))
  have Z4266 := (m.poolC true [19, 28] [4] 1 0 (by decide))
  have Z4270 := (m.poolC true [19, 31] [4] 1 0 (by decide))
  have Z4272 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4278 := (m.poolC true [19, 41] [4] 1 0 (by decide))
  have Z4280 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4286 := (m.poolC true [19, 47] [4] 1 0 (by decide))
  have Z4288 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4290 := (m.poolC true [19, 49] [4] 1 0 (by decide))
  have Z4292 := (m.poolC true [19, 49] [32] 0 1 (by decide))
  have Z4296 := (m.poolC true [19, 50] [32] 0 1 (by decide))
  have Z4298 := (m.poolC true [19, 55] [4] 1 0 (by decide))
  have Z4300 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4304 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4306 := (m.poolC true [19, 61] [4] 1 0 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4310 := (m.poolC true [19, 62] [4] 1 0 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [21, 25] [4] 1 0 (by decide))
  have Z4320 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4322 := (m.poolC true [21, 28] [4] 1 0 (by decide))
  have Z4324 := (m.poolC true [21, 28] [32] 0 1 (by decide))
  have Z4326 := (m.poolC true [21, 31] [4] 1 0 (by decide))
  have Z4328 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4334 := (m.poolC true [21, 41] [4] 1 0 (by decide))
  have Z4342 := (m.poolC true [21, 47] [4] 1 0 (by decide))
  have Z4344 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4346 := (m.poolC true [21, 49] [4] 1 0 (by decide))
  have Z4347 := (m.poolC true [21, 49] [32] 0 0 (by decide))
  have Z4348 := (m.poolC true [21, 49] [32] 0 1 (by decide))
  have Z4350 := (m.poolC true [21, 50] [4] 1 0 (by decide))
  have Z4352 := (m.poolC true [21, 50] [32] 0 1 (by decide))
  have Z4354 := (m.poolC true [21, 55] [4] 1 0 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4360 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [21, 61] [4] 1 0 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [21, 62] [4] 1 0 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4370 := (m.poolC true [22, 25] [4] 1 0 (by decide))
  have Z4382 := (m.poolC true [22, 35] [4] 1 0 (by decide))
  have Z4386 := (m.poolC true [22, 41] [4] 1 0 (by decide))
  have Z4390 := (m.poolC true [22, 42] [4] 1 0 (by decide))
  have Z4394 := (m.poolC true [22, 47] [4] 1 0 (by decide))
  have Z4402 := (m.poolC true [22, 50] [4] 1 0 (by decide))
  have Z4406 := (m.poolC true [22, 55] [4] 1 0 (by decide))
  have Z4412 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4414 := (m.poolC true [22, 61] [4] 1 0 (by decide))
  have Z4422 := (m.poolC true [25, 28] [4] 1 0 (by decide))
  have Z4426 := (m.poolC true [25, 31] [4] 1 0 (by decide))
  have Z4428 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4430 := (m.poolC true [25, 35] [4] 1 0 (by decide))
  have Z4432 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4438 := (m.poolC true [25, 42] [4] 1 0 (by decide))
  have Z4442 := (m.poolC true [25, 47] [4] 1 0 (by decide))
  have Z4444 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4446 := (m.poolC true [25, 49] [4] 1 0 (by decide))
  have Z4448 := (m.poolC true [25, 49] [32] 0 1 (by decide))
  have Z4450 := (m.poolC true [25, 50] [4] 1 0 (by decide))
  have Z4454 := (m.poolC true [25, 55] [4] 1 0 (by decide))
  have Z4456 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4460 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4462 := (m.poolC true [25, 61] [4] 1 0 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4466 := (m.poolC true [25, 62] [4] 1 0 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4474 := (m.poolC true [28, 35] [4] 1 0 (by decide))
  have Z4478 := (m.poolC true [28, 41] [4] 1 0 (by decide))
  have Z4482 := (m.poolC true [28, 42] [4] 1 0 (by decide))
  have Z4486 := (m.poolC true [28, 47] [4] 1 0 (by decide))
  have Z4494 := (m.poolC true [28, 50] [4] 1 0 (by decide))
  have Z4498 := (m.poolC true [28, 55] [4] 1 0 (by decide))
  have Z4500 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4504 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4506 := (m.poolC true [28, 61] [4] 1 0 (by decide))
  have Z4510 := (m.poolC true [28, 62] [4] 1 0 (by decide))
  have Z4514 := (m.poolC true [31, 35] [4] 1 0 (by decide))
  have Z4518 := (m.poolC true [31, 41] [4] 1 0 (by decide))
  have Z4520 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4522 := (m.poolC true [31, 42] [4] 1 0 (by decide))
  have Z4526 := (m.poolC true [31, 47] [4] 1 0 (by decide))
  have Z4528 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4530 := (m.poolC true [31, 49] [4] 1 0 (by decide))
  have Z4532 := (m.poolC true [31, 49] [32] 0 1 (by decide))
  have Z4534 := (m.poolC true [31, 50] [4] 1 0 (by decide))
  have Z4536 := (m.poolC true [31, 50] [32] 0 1 (by decide))
  have Z4538 := (m.poolC true [31, 55] [4] 1 0 (by decide))
  have Z4540 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4544 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4546 := (m.poolC true [31, 61] [4] 1 0 (by decide))
  have Z4548 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [31, 62] [4] 1 0 (by decide))
  have Z4552 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4554 := (m.poolC true [35, 41] [4] 1 0 (by decide))
  have Z4556 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4558 := (m.poolC true [35, 42] [4] 1 0 (by decide))
  have Z4562 := (m.poolC true [35, 47] [4] 1 0 (by decide))
  have Z4566 := (m.poolC true [35, 49] [4] 1 0 (by decide))
  have Z4568 := (m.poolC true [35, 49] [32] 0 1 (by decide))
  have Z4570 := (m.poolC true [35, 50] [4] 1 0 (by decide))
  have Z4572 := (m.poolC true [35, 50] [32] 0 1 (by decide))
  have Z4574 := (m.poolC true [35, 55] [4] 1 0 (by decide))
  have Z4580 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4582 := (m.poolC true [35, 61] [4] 1 0 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4586 := (m.poolC true [35, 62] [4] 1 0 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4590 := (m.poolC true [41, 42] [4] 1 0 (by decide))
  have Z4594 := (m.poolC true [41, 47] [4] 1 0 (by decide))
  have Z4598 := (m.poolC true [41, 49] [4] 1 0 (by decide))
  have Z4600 := (m.poolC true [41, 49] [32] 0 1 (by decide))
  have Z4602 := (m.poolC true [41, 50] [4] 1 0 (by decide))
  have Z4606 := (m.poolC true [41, 55] [4] 1 0 (by decide))
  have Z4608 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4614 := (m.poolC true [41, 61] [4] 1 0 (by decide))
  have Z4616 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4618 := (m.poolC true [41, 62] [4] 1 0 (by decide))
  have Z4620 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4622 := (m.poolC true [42, 47] [4] 1 0 (by decide))
  have Z4626 := (m.poolC true [42, 49] [4] 1 0 (by decide))
  have Z4628 := (m.poolC true [42, 49] [32] 0 1 (by decide))
  have Z4630 := (m.poolC true [42, 50] [4] 1 0 (by decide))
  have Z4634 := (m.poolC true [42, 55] [4] 1 0 (by decide))
  have Z4642 := (m.poolC true [42, 61] [4] 1 0 (by decide))
  have Z4646 := (m.poolC true [42, 62] [4] 1 0 (by decide))
  have Z4650 := (m.poolC true [47, 49] [4] 1 0 (by decide))
  have Z4652 := (m.poolC true [47, 49] [32] 0 1 (by decide))
  have Z4654 := (m.poolC true [47, 50] [4] 1 0 (by decide))
  have Z4656 := (m.poolC true [47, 50] [32] 0 1 (by decide))
  have Z4658 := (m.poolC true [47, 55] [4] 1 0 (by decide))
  have Z4660 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4664 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4666 := (m.poolC true [47, 61] [4] 1 0 (by decide))
  have Z4668 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4670 := (m.poolC true [47, 62] [4] 1 0 (by decide))
  have Z4672 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4674 := (m.poolC true [49, 50] [4] 1 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [32] 0 1 (by decide))
  have Z4678 := (m.poolC true [49, 55] [4] 1 0 (by decide))
  have Z4679 := (m.poolC true [49, 55] [32] 0 0 (by decide))
  have Z4680 := (m.poolC true [49, 55] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [49, 59] [32] 0 1 (by decide))
  have Z4686 := (m.poolC true [49, 61] [4] 1 0 (by decide))
  have Z4688 := (m.poolC true [49, 61] [32] 0 1 (by decide))
  have Z4690 := (m.poolC true [49, 62] [4] 1 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [32] 0 1 (by decide))
  have Z4694 := (m.poolC true [50, 55] [4] 1 0 (by decide))
  have Z4696 := (m.poolC true [50, 55] [32] 0 1 (by decide))
  have Z4700 := (m.poolC true [50, 59] [32] 0 1 (by decide))
  have Z4702 := (m.poolC true [50, 61] [4] 1 0 (by decide))
  have Z4704 := (m.poolC true [50, 61] [32] 0 1 (by decide))
  have Z4706 := (m.poolC true [50, 62] [4] 1 0 (by decide))
  have Z4708 := (m.poolC true [50, 62] [32] 0 1 (by decide))
  have Z4712 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4714 := (m.poolC true [55, 61] [4] 1 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4718 := (m.poolC true [55, 62] [4] 1 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4730 := (m.poolC true [61, 62] [4] 1 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 49] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 50] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 49] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [7, 25, 49] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 28, 49] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 28, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 49] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 49] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 47, 50] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 49, 50] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 49, 55] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 49, 59] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 49, 61] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [19, 22, 49] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [25, 49, 61] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 55, 61] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [24] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 6] [24] 1 0 (by decide))
  have Z5963 := (m.poolC false [3, 9] [58] 0 0 (by decide))
  have Z5966 := (m.poolC false [3, 12] [24] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 23] [24] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [24] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [58] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [24] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [58] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 39] [24] 1 0 (by decide))
  have Z6010 := (m.poolC false [3, 46] [24] 1 0 (by decide))
  have Z6018 := (m.poolC false [3, 53] [24] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 6] [24] 1 0 (by decide))
  have Z6038 := (m.poolC false [5, 12] [24] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 23] [24] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 23] [58] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 29] [24] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [24] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [58] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [24] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 39] [24] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 45] [24] 1 0 (by decide))
  have Z6082 := (m.poolC false [5, 46] [24] 1 0 (by decide))
  have Z6090 := (m.poolC false [5, 53] [24] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 63] [24] 1 0 (by decide))
  have Z6106 := (m.poolC false [6, 12] [24] 1 0 (by decide))
  have Z6124 := (m.poolC false [6, 23] [58] 0 1 (by decide))
  have Z6126 := (m.poolC false [6, 29] [24] 1 0 (by decide))
  have Z6129 := (m.poolC false [6, 33] [24] 0 0 (by decide))
  have Z6130 := (m.poolC false [6, 33] [24] 1 0 (by decide))
  have Z6131 := (m.poolC false [6, 33] [58] 0 0 (by decide))
  have Z6132 := (m.poolC false [6, 33] [58] 0 1 (by decide))
  have Z6138 := (m.poolC false [6, 39] [24] 1 0 (by decide))
  have Z6146 := (m.poolC false [6, 45] [24] 1 0 (by decide))
  have Z6158 := (m.poolC false [6, 53] [24] 1 0 (by decide))
  have Z6166 := (m.poolC false [6, 63] [24] 1 0 (by decide))
  have Z6193 := (m.poolC false [9, 33] [24] 0 0 (by decide))
  have Z6194 := (m.poolC false [9, 33] [24] 1 0 (by decide))
  have Z6195 := (m.poolC false [9, 33] [58] 0 0 (by decide))
  have Z6196 := (m.poolC false [9, 33] [58] 0 1 (by decide))
  have Z6202 := (m.poolC false [9, 39] [24] 1 0 (by decide))
  have Z6230 := (m.poolC false [9, 63] [24] 1 0 (by decide))
  have Z6248 := (m.poolC false [12, 23] [58] 0 1 (by decide))
  have Z6253 := (m.poolC false [12, 33] [24] 0 0 (by decide))
  have Z6254 := (m.poolC false [12, 33] [24] 1 0 (by decide))
  have Z6255 := (m.poolC false [12, 33] [58] 0 0 (by decide))
  have Z6256 := (m.poolC false [12, 33] [58] 0 1 (by decide))
  have Z6258 := (m.poolC false [12, 34] [24] 1 0 (by decide))
  have Z6260 := (m.poolC false [12, 34] [58] 0 1 (by decide))
  have Z6262 := (m.poolC false [12, 39] [24] 1 0 (by decide))
  have Z6274 := (m.poolC false [12, 46] [24] 1 0 (by decide))
  have Z6276 := (m.poolC false [12, 46] [58] 0 1 (by decide))
  have Z6284 := (m.poolC false [12, 53] [58] 0 1 (by decide))
  have Z6450 := (m.poolC false [23, 29] [24] 1 0 (by decide))
  have Z6454 := (m.poolC false [23, 33] [24] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 33] [58] 0 1 (by decide))
  have Z6458 := (m.poolC false [23, 34] [24] 1 0 (by decide))
  have Z6462 := (m.poolC false [23, 39] [24] 1 0 (by decide))
  have Z6482 := (m.poolC false [23, 53] [24] 1 0 (by decide))
  have Z6494 := (m.poolC false [29, 33] [24] 1 0 (by decide))
  have Z6498 := (m.poolC false [29, 34] [24] 1 0 (by decide))
  have Z6500 := (m.poolC false [29, 34] [58] 0 1 (by decide))
  have Z6533 := (m.poolC false [33, 34] [24] 0 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [24] 1 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [58] 0 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [58] 0 1 (by decide))
  have Z6537 := (m.poolC false [33, 39] [24] 0 0 (by decide))
  have Z6538 := (m.poolC false [33, 39] [24] 1 0 (by decide))
  have Z6539 := (m.poolC false [33, 39] [58] 0 0 (by decide))
  have Z6540 := (m.poolC false [33, 39] [58] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 45] [24] 1 0 (by decide))
  have Z6550 := (m.poolC false [33, 46] [24] 1 0 (by decide))
  have Z6552 := (m.poolC false [33, 46] [58] 0 1 (by decide))
  have Z6557 := (m.poolC false [33, 53] [24] 0 0 (by decide))
  have Z6558 := (m.poolC false [33, 53] [24] 1 0 (by decide))
  have Z6559 := (m.poolC false [33, 53] [58] 0 0 (by decide))
  have Z6560 := (m.poolC false [33, 53] [58] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 63] [24] 1 0 (by decide))
  have Z6568 := (m.poolC false [33, 63] [58] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 39] [24] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 39] [58] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 45] [24] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 45] [58] 0 1 (by decide))
  have Z6582 := (m.poolC false [34, 46] [24] 1 0 (by decide))
  have Z6590 := (m.poolC false [34, 53] [24] 1 0 (by decide))
  have Z6592 := (m.poolC false [34, 53] [58] 0 1 (by decide))
  have Z6598 := (m.poolC false [34, 63] [24] 1 0 (by decide))
  have Z6606 := (m.poolC false [39, 45] [24] 1 0 (by decide))
  have Z6608 := (m.poolC false [39, 45] [58] 0 1 (by decide))
  have Z6609 := (m.poolC false [39, 46] [24] 0 0 (by decide))
  have Z6611 := (m.poolC false [39, 46] [58] 0 0 (by decide))
  have Z6617 := (m.poolC false [39, 53] [24] 0 0 (by decide))
  have Z6618 := (m.poolC false [39, 53] [24] 1 0 (by decide))
  have Z6619 := (m.poolC false [39, 53] [58] 0 0 (by decide))
  have Z6620 := (m.poolC false [39, 53] [58] 0 1 (by decide))
  have Z6653 := (m.poolC false [45, 46] [24] 0 0 (by decide))
  have Z6655 := (m.poolC false [45, 46] [58] 0 0 (by decide))
  have Z6670 := (m.poolC false [45, 63] [24] 1 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 46] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 6, 9] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 34] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 46] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 23] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 45] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 46] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 12, 53] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 45] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 46] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 45] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 45] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 45, 46] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 45, 63] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 46, 63] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 6, 9] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 12] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 33] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 45] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 46] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 29] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 29, 34] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 46] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 45] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 45, 46] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 46, 53] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 46, 63] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [6, 9, 12] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [6, 9, 29] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [6, 9, 33] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [6, 9, 34] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [6, 9, 39] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [6, 9, 45] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [6, 9, 53] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 12, 34] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 12, 39] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 12, 45] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 12, 53] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 12, 63] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 23, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 29, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 29, 34] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 45] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [6, 33, 46] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 33, 53] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 39] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 45] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 34, 46] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 34, 53] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 39, 45] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 39, 46] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 39, 53] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 45, 63] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 12, 29] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 12, 45] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [9, 12, 46] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [9, 12, 53] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 29, 34] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [9, 33, 46] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 34, 63] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [9, 46, 63] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 23, 29] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 23, 33] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 23, 34] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 23, 45] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 23, 53] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 29, 33] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [12, 29, 34] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 29, 45] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 33, 39] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 33, 45] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 33, 46] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 33, 53] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 33, 63] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 34, 45] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [12, 34, 46] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 34, 53] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [12, 34, 63] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [12, 39, 45] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [12, 39, 53] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [12, 39, 63] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 45, 46] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [12, 46, 53] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [12, 46, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 33, 46] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 45] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 45, 46] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [29, 33, 46] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [29, 34, 39] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [29, 34, 46] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 53] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [29, 34, 63] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 45, 46] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 45, 63] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 46, 53] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 46, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 45, 46] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 45, 53] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 45, 63] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 46, 53] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 46, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 53, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 45, 46] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [39, 45, 53] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 45, 63] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [39, 46, 53] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [45, 46, 63] [] 0 0 (by decide))
  intro h8 h18 h21 h34 h38 h52 h72 h80 h82 h85 h98 h108 h112 h119
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u18 := posOk (f:=f) (i:=18) ((cell (p:=z) (x:=17) (s:=0) (by decide) (by decide)).mpr h18)
  have u21 := posOk (f:=f) (i:=21) ((cell (p:=z) (x:=20) (s:=0) (by decide) (by decide)).mpr h21)
  have u34 := negOk (f:=f) (i:=34) (fun eq => h34 ((cell (p:=z) (x:=33) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := posOk (f:=f) (i:=52) ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mpr h52)
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u98 := negOk (f:=f) (i:=98) (fun eq => h98 ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u119 := posOk (f:=f) (i:=119) ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mpr h119)
  have u1 := Z1
  have u65 := Z2
  have u16 := (R u80 Z777 80)
  have u17 := (R u21 (R u18 (R u1 Z836 1) 18) 21)
  have u27 := Z1360
  have u91 := Z1361
  have u37 := Z1871
  have u101 := Z1872
  have u44 := (R u108 Z2223 108)
  have u116 := (R u52 Z2647 52)
  have u55 := (R u119 Z2806 119)
  have u57 := Z2912
  have u121 := Z2913
  have u5 := (R u37 (R u21 (R u1 Z213 1) 21) 37)
  have good : Claims4 f s32140 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3858,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R Z1036 u82 82),(R (R Z4755 u8 8) u72 72),(R Z1036 u82 82),(R Z1036 u82 82)⟩,⟨(R u52 Z1837 52),(R (R Z6535 u34 34) u98 98),(R u52 Z1837 52),(R u52 Z1837 52)⟩,⟨Z2879,(R (R Z7745 u34 34) u98 98),Z2879,Z2879⟩⟩,⟨⟨(R Z193 u72 72),Z4130,(R Z193 u72 72),(R Z193 u72 72)⟩,⟨Z1214,(R (R Z4902 u8 8) u72 72),Z1214,Z1214⟩,⟨(R Z2060 u72 72),(R (R Z6839 u34 34) u98 98),(R Z2060 u72 72),(R Z2060 u72 72)⟩,(R u121 Z3138 121)⟩,⟨⟨Z560,Z4368,Z560,Z560⟩,⟨(R u27 Z1401 27),Z5377,(R u27 Z1401 27),(R u27 Z1401 27)⟩,⟨(R Z2351 u38 38),Z7015,(R Z2351 u38 38),(R Z2351 u38 38)⟩,Z3286⟩,⟨⟨(R u80 Z713 80),Z4580,(R u80 Z713 80),(R u80 Z713 80)⟩,⟨Z1552,Z5954,Z1552,Z1552⟩,⟨(R u52 Z2657 52),Z7269,(R u52 Z2657 52),(R u52 Z2657 52)⟩,Z3524⟩⟩,⟨⟨⟨(R u65 Z28 65),(R (R Z3984 u8 8) u72 72),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u21 Z1098 21),(R (R Z4795 u8 8) u72 72),(R u21 Z1098 21),(R u21 Z1098 21)⟩,⟨(R u101 Z1893 101),Z6572,(R u101 Z1893 101),(R u101 Z1893 101)⟩,⟨(R u121 Z2933 121),Z7790,(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨Z300,(R Z4226 u112 112),Z300,Z300⟩,⟨Z1245,Z5085,Z1245,Z1245⟩,⟨Z2150,Z6873,Z2150,Z2150⟩,Z3187⟩,⟨⟨Z605,(R Z4442 u112 112),Z605,Z605⟩,⟨Z1470,Z5408,Z1470,Z1470⟩,⟨Z2392,Z7062,Z2392,Z2392⟩,Z3317⟩,⟨⟨(R u80 Z755 80),(R Z4622 u112 112),(R u80 Z755 80),(R u80 Z755 80)⟩,⟨(R u91 Z1591 91),Z6058,(R u91 Z1591 91),(R u91 Z1591 91)⟩,⟨(R u119 (R u101 Z2729 101) 119),(R (R Z7359 u34 34) u98 98),(R u119 (R u101 Z2729 101) 119),(R u119 (R u101 Z2729 101) 119)⟩,Z3598⟩⟩,⟨⟨⟨(R u65 Z66 65),(R (R Z4026 u8 8) u72 72),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u18 Z1114 18),(R (R Z4827 u8 8) u72 72),(R u18 Z1114 18),(R u18 Z1114 18)⟩,⟨(R u101 Z1941 101),Z6655,(R u101 Z1941 101),(R u101 Z1941 101)⟩,(R u121 Z2973 121)⟩,⟨⟨Z455,(R Z4286 u112 112),Z455,Z455⟩,⟨Z1345,Z5147,Z1345,Z1345⟩,⟨(R u108 Z2257 108),Z6921,(R u108 Z2257 108),(R u108 Z2257 108)⟩,Z3206⟩,⟨⟨Z660,Z4494,Z660,Z660⟩,⟨Z1508,Z5461,Z1508,Z1508⟩,⟨(R (R Z2458 u16 16) u44 44),Z7140,(R (R Z2458 u16 16) u44 44),(R (R Z2458 u16 16) u44 44)⟩,Z3372⟩,⟨⟨(R (R u80 (R Z827 u72 72) 80) u112 112),(R Z4670 u112 112),(R (R u80 (R Z827 u72 72) 80) u112 112),(R (R u80 (R Z827 u72 72) 80) u112 112)⟩,⟨(R u80 Z1640 80),Z6138,(R u80 Z1640 80),(R u80 Z1640 80)⟩,⟨Z2797,(R (R Z7643 u34 34) u98 98),Z2797,Z2797⟩,Z3663⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4078,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R u21 Z1162 21),(R (R Z4862 u8 8) u72 72),(R u21 Z1162 21),(R u21 Z1162 21)⟩,⟨(R u119 (R u101 Z1998 101) 119),Z6758,(R u119 (R u101 Z1998 101) 119),(R u119 (R u101 Z1998 101) 119)⟩,(R u121 (R u91 Z3038 91) 121)⟩,⟨⟨Z506,Z4326,Z506,Z506⟩,⟨(R u91 Z1382 91),Z5214,(R u91 Z1382 91),(R u91 Z1382 91)⟩,⟨(R u101 Z2304 101),Z6989,(R u101 Z2304 101),(R u101 Z2304 101)⟩,Z3268⟩,⟨⟨Z691,Z4538,Z691,Z691⟩,⟨Z1535,(R Z5689 u112 112),Z1535,Z1535⟩,⟨(R (R (R Z2593 u82 82) u98 98) u116 116),Z7230,(R (R (R Z2593 u82 82) u98 98) u116 116),(R (R (R Z2593 u82 82) u98 98) u116 116)⟩,Z3441⟩,⟨⟨(R u27 Z954 27),Z4704,(R u27 Z954 27),(R u27 Z954 27)⟩,⟨(R u101 (R u65 Z1704 65) 101),Z6260,(R u101 (R u65 Z1704 65) 101),(R u101 (R u65 Z1704 65) 101)⟩,⟨(R u119 Z2853 119),(R (R Z7692 u34 34) u98 98),(R u119 Z2853 119),(R u119 Z2853 119)⟩,Z3750⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3864,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨(R Z1040 u116 116),(R (R Z4762 u8 8) u72 72),(R Z1040 u116 116),(R Z1040 u116 116)⟩,⟨(R u108 Z1862 108),(R (R Z6539 u34 34) u98 98),(R u108 Z1862 108),(R u108 Z1862 108)⟩,⟨(R u119 Z2893 119),(R (R Z7758 u34 34) u98 98),(R u119 Z2893 119),(R u119 Z2893 119)⟩⟩,⟨⟨Z247,(R Z4163 u112 112),Z247,Z247⟩,⟨Z1223,Z4962,Z1223,Z1223⟩,⟨(R u57 Z2067 57),(R (R Z6845 u34 34) u98 98),(R u57 Z2067 57),(R u57 Z2067 57)⟩,(R u121 Z3149 121)⟩,⟨⟨(R (R Z587 u16 16) u44 44),Z4390,(R (R Z587 u16 16) u44 44),(R (R Z587 u16 16) u44 44)⟩,⟨(R u91 Z1422 91),Z5381,(R u91 Z1422 91),(R u91 Z1422 91)⟩,⟨Z2365,Z7030,Z2365,Z2365⟩,Z3295⟩,⟨⟨Z717,Z4588,Z717,Z717⟩,⟨(R u27 Z1560 27),Z5982,(R u27 Z1560 27),(R u27 Z1560 27)⟩,⟨(R u52 Z2661 52),(R (R Z7333 u34 34) u98 98),(R u52 Z2661 52),(R u52 Z2661 52)⟩,Z3546⟩⟩,⟨⟨⟨(R u65 Z32 65),(R (R Z3992 u8 8) u72 72),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u21 (R u18 Z1102 18) 21),(R (R Z4799 u8 8) u72 72),(R u21 (R u18 Z1102 18) 21),(R u21 (R u18 Z1102 18) 21)⟩,⟨(R u101 Z1897 101),Z6590,(R u101 Z1897 101),(R u101 Z1897 101)⟩,⟨(R u121 Z2939 121),Z7807,(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨(R (R Z324 u5 5) u8 8),Z4250,(R (R Z324 u5 5) u8 8),(R (R Z324 u5 5) u8 8)⟩,⟨(R Z1251 u72 72),Z5091,(R Z1251 u72 72),(R Z1251 u72 72)⟩,⟨(R Z2168 u98 98),Z6889,(R Z2168 u98 98),(R Z2168 u98 98)⟩,Z3194⟩,⟨⟨(R u108 (R u80 Z610 80) 108),Z4450,(R u108 (R u80 Z610 80) 108),(R u108 (R u80 Z610 80) 108)⟩,⟨(R Z1495 u85 85),Z5415,(R Z1495 u85 85),(R Z1495 u85 85)⟩,⟨Z2427,Z7109,Z2427,Z2427⟩,Z3326⟩,⟨⟨(R u80 Z760 80),Z4634,(R u80 Z760 80),(R u80 Z760 80)⟩,⟨(R u91 Z1598 91),Z6070,(R u91 Z1598 91),(R u91 Z1598 91)⟩,⟨(R u119 (R u101 Z2740 101) 119),Z7365,(R u119 (R u101 Z2740 101) 119),(R u119 (R u101 Z2740 101) 119)⟩,Z3604⟩⟩,⟨⟨⟨(R u1 Z90 1),(R (R Z4034 u8 8) u72 72),(R u1 Z90 1),(R u1 Z90 1)⟩,⟨Z1137,(R (R Z4838 u8 8) u72 72),Z1137,Z1137⟩,⟨(R u37 Z1960 37),Z6722,(R u37 Z1960 37),(R u37 Z1960 37)⟩,(R u121 Z2977 121)⟩,⟨⟨Z471,Z4296,Z471,Z471⟩,⟨Z1356,Z5168,Z1356,Z1356⟩,⟨(R u108 Z2264 108),Z6926,(R u108 Z2264 108),(R u108 Z2264 108)⟩,Z3210⟩,⟨⟨Z669,Z4506,Z669,Z669⟩,⟨Z1512,Z5487,Z1512,Z1512⟩,⟨(R u121 Z2532 121),Z7147,(R u121 Z2532 121),(R u121 Z2532 121)⟩,Z3378⟩,⟨⟨(R (R Z878 u82 82) u85 85),Z4678,(R (R Z878 u82 82) u85 85),(R (R Z878 u82 82) u85 85)⟩,⟨(R u80 Z1646 80),(R (R Z6193 u34 34) u98 98),(R u80 Z1646 80),(R u80 Z1646 80)⟩,⟨Z2803,(R (R Z7649 u34 34) u98 98),Z2803,Z2803⟩,Z3690⟩⟩,⟨⟨⟨(R Z162 u8 8),Z4090,(R Z162 u8 8),(R Z162 u8 8)⟩,⟨Z1182,(R (R (R Z4884 u8 8) u72 72) u112 112),Z1182,Z1182⟩,⟨Z2016,Z6770,Z2016,Z2016⟩,(R Z3075 u44 44)⟩,⟨⟨Z510,(R Z4344 u112 112),Z510,Z510⟩,⟨(R u91 Z1388 91),Z5315,(R u91 Z1388 91),(R u91 Z1388 91)⟩,⟨(R u101 Z2313 101),(R (R Z6995 u34 34) u98 98),(R u101 Z2313 101),(R u101 Z2313 101)⟩,Z3273⟩,⟨⟨(R u80 Z701 80),Z4548,(R u80 Z701 80),(R u80 Z701 80)⟩,⟨Z1540,Z5775,Z1540,Z1540⟩,⟨(R u119 Z2633 119),(R (R Z7248 u34 34) u98 98),(R u119 Z2633 119),(R u119 Z2633 119)⟩,Z3447⟩,⟨⟨(R u91 Z971 91),Z4714,(R u91 Z971 91),(R u91 Z971 91)⟩,⟨Z1788,Z6284,Z1788,Z1788⟩,⟨(R u119 Z2857 119),Z7699,(R u119 Z2857 119),(R u119 Z2857 119)⟩,Z3764⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3875,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u21 Z1057 21),(R (R Z4784 u8 8) u72 72),(R u21 Z1057 21),(R u21 Z1057 21)⟩,⟨(R u37 Z1882 37),(R (R Z6552 u34 34) u98 98),(R u37 Z1882 37),(R u37 Z1882 37)⟩,⟨Z2900,Z7770,Z2900,Z2900⟩⟩,⟨⟨(R (R Z272 u5 5) u38 38),Z4180,(R (R Z272 u5 5) u38 38),(R (R Z272 u5 5) u38 38)⟩,⟨Z1228,Z5075,Z1228,Z1228⟩,⟨(R u121 Z2106 121),Z6851,(R u121 Z2106 121),(R u121 Z2106 121)⟩,Z3166⟩,⟨⟨(R (R Z591 u16 16) u44 44),Z4412,(R (R Z591 u16 16) u44 44),(R (R Z591 u16 16) u44 44)⟩,⟨(R u91 Z1426 91),(R Z5397 u112 112),(R u91 Z1426 91),(R u91 Z1426 91)⟩,⟨(R Z2377 u112 112),Z7044,(R Z2377 u112 112),(R Z2377 u112 112)⟩,Z3303⟩,⟨⟨Z739,Z4600,Z739,Z739⟩,⟨(R u27 Z1570 27),Z5996,(R u27 Z1570 27),(R u27 Z1570 27)⟩,⟨(R u52 Z2665 52),Z7340,(R u52 Z2665 52),(R u52 Z2665 52)⟩,Z3563⟩⟩,⟨⟨⟨(R u1 Z36 1),(R (R Z4004 u8 8) u72 72),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u18 Z1106 18),(R (R Z4803 u8 8) u72 72),(R u18 Z1106 18),(R u18 Z1106 18)⟩,⟨(R u101 Z1902 101),Z6608,(R u101 Z1902 101),(R u101 Z1902 101)⟩,(R u121 Z2943 121)⟩,⟨⟨(R Z350 u72 72),Z4262,(R Z350 u72 72),(R Z350 u72 72)⟩,⟨(R u57 (R u27 Z1267 27) 57),Z5100,(R u57 (R u27 Z1267 27) 57),(R u57 (R u27 Z1267 27) 57)⟩,⟨(R u108 Z2198 108),Z6895,(R u108 Z2198 108),(R u108 Z2198 108)⟩,Z3198⟩,⟨⟨Z634,Z4462,Z634,Z634⟩,⟨Z1500,Z5432,Z1500,Z1500⟩,⟨(R Z2432 u112 112),(R (R Z7128 u34 34) u98 98),(R Z2432 u112 112),(R Z2432 u112 112)⟩,Z3337⟩,⟨⟨Z776,(R Z4652 u112 112),Z776,Z776⟩,⟨Z1621,Z6098,Z1621,Z1621⟩,⟨(R Z2774 u38 38),Z7372,(R Z2774 u38 38),(R Z2774 u38 38)⟩,Z3616⟩⟩,⟨⟨⟨(R u65 Z115 65),(R (R Z4040 u8 8) u72 72),(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R (R Z1144 u82 82) u85 85),(R (R Z4847 u8 8) u72 72),(R (R Z1144 u82 82) u85 85),(R (R Z1144 u82 82) u85 85)⟩,⟨(R u37 Z1973 37),(R (R Z6738 u34 34) u98 98),(R u37 Z1973 37),(R u37 Z1973 37)⟩,(R u121 Z2981 121)⟩,⟨⟨Z479,Z4306,Z479,Z479⟩,⟨(R u27 Z1365 27),Z5179,(R u27 Z1365 27),(R u27 Z1365 27)⟩,⟨(R (R u108 Z2272 108) u112 112),Z6973,(R (R u108 Z2272 108) u112 112),(R (R u108 Z2272 108) u112 112)⟩,(R u119 Z3245 119)⟩,⟨⟨Z677,Z4520,Z677,Z677⟩,⟨Z1517,Z5495,Z1517,Z1517⟩,⟨(R u18 Z2548 18),Z7177,(R u18 Z2548 18),(R u18 Z2548 18)⟩,Z3385⟩,⟨⟨(R u18 Z901 18),Z4686,(R u18 Z901 18),(R u18 Z901 18)⟩,⟨(R u80 Z1652 80),Z6202,(R u80 Z1652 80),(R u80 Z1652 80)⟩,⟨(R u119 Z2834 119),Z7655,(R u119 Z2834 119),(R u119 Z2834 119)⟩,Z3696⟩⟩,⟨⟨⟨(R Z166 u8 8),Z4102,(R Z166 u8 8),(R Z166 u8 8)⟩,⟨(R u119 Z1194 119),(R (R (R Z4888 u8 8) u72 72) u112 112),(R u119 Z1194 119),(R u119 Z1194 119)⟩,⟨(R (R Z2033 u8 8) u38 38),Z6776,(R (R Z2033 u8 8) u38 38),(R (R Z2033 u8 8) u38 38)⟩,(R Z3100 u116 116)⟩,⟨⟨(R u27 Z524 27),Z4350,(R u27 Z524 27),(R u27 Z524 27)⟩,⟨(R u91 Z1393 91),Z5325,(R u91 Z1393 91),(R u91 Z1393 91)⟩,⟨(R u101 Z2322 101),Z7001,(R u101 Z2322 101),(R u101 Z2322 101)⟩,Z3277⟩,⟨⟨Z705,Z4556,Z705,Z705⟩,⟨Z1544,Z5783,Z1544,Z1544⟩,⟨(R u52 Z2649 52),(R (R Z7254 u34 34) u98 98),(R u52 Z2649 52),(R u52 Z2649 52)⟩,Z3489⟩,⟨⟨Z989,Z4724,Z989,Z989⟩,⟨Z1812,Z6458,Z1812,Z1812⟩,⟨(R u52 Z2871 52),Z7709,(R u52 Z2871 52),(R u52 Z2871 52)⟩,Z3811⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R (R Z3976 u8 8) u72 72),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u21 (R (R Z1067 u5 5) u17 17) 21),(R (R Z4790 u8 8) u72 72),(R u21 (R (R Z1067 u5 5) u17 17) 21),(R u21 (R (R Z1067 u5 5) u17 17) 21)⟩,⟨(R u101 Z1889 101),(R (R Z6560 u34 34) u98 98),(R u101 Z1889 101),(R u101 Z1889 101)⟩,⟨(R u57 Z2929 57),Z7782,(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨(R Z295 u72 72),Z4194,(R Z295 u72 72),(R Z295 u72 72)⟩,⟨Z1236,(R Z5081 u112 112),Z1236,Z1236⟩,⟨(R Z2140 u44 44),Z6858,(R Z2140 u44 44),(R Z2140 u44 44)⟩,Z3175⟩,⟨⟨(R u108 (R u80 Z598 80) 108),Z4428,(R u108 (R u80 Z598 80) 108),(R u108 (R u80 Z598 80) 108)⟩,⟨(R u91 Z1430 91),(R Z5402 u112 112),(R u91 Z1430 91),(R u91 Z1430 91)⟩,⟨(R Z2381 u112 112),Z7052,(R Z2381 u112 112),(R Z2381 u112 112)⟩,(R Z3313 u112 112)⟩,⟨⟨(R u80 Z751 80),Z4614,(R u80 Z751 80),(R u80 Z751 80)⟩,⟨(R u91 Z1584 91),Z6030,(R u91 Z1584 91),(R u91 Z1584 91)⟩,⟨(R u52 Z2672 52),(R (R Z7353 u34 34) u98 98),(R u52 Z2672 52),(R u52 Z2672 52)⟩,Z3575⟩⟩,⟨⟨⟨(R u18 (R u1 Z41 1) 18),(R (R Z4016 u8 8) u72 72),(R u18 (R u1 Z41 1) 18),(R u18 (R u1 Z41 1) 18)⟩,⟨Z1110,(R (R Z4810 u8 8) u72 72),Z1110,Z1110⟩,⟨(R u101 Z1934 101),Z6618,(R u101 Z1934 101),(R u101 Z1934 101)⟩,(R u57 Z2949 57)⟩,⟨⟨(R u65 Z434 65),Z4272,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R u121 (R u91 Z1296 91) 121),Z5127,(R u121 (R u91 Z1296 91) 121),(R u121 (R u91 Z1296 91) 121)⟩,⟨Z2222,Z6906,Z2222,Z2222⟩,Z3202⟩,⟨⟨(R Z643 u5 5),Z4474,(R Z643 u5 5),(R Z643 u5 5)⟩,⟨Z1504,Z5443,Z1504,Z1504⟩,⟨Z2438,(R (R Z7134 u34 34) u98 98),Z2438,Z2438⟩,Z3352⟩,⟨⟨(R u80 Z815 80),(R Z4660 u112 112),(R u80 Z815 80),(R u80 Z815 80)⟩,⟨(R Z1630 u16 16),(R (R Z6129 u34 34) u98 98),(R Z1630 u16 16),(R Z1630 u16 16)⟩,⟨(R Z2779 u38 38),Z7389,(R Z2779 u38 38),(R Z2779 u38 38)⟩,Z3644⟩⟩,⟨⟨⟨(R u65 Z125 65),(R (R Z4048 u8 8) u72 72),(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z1148,(R (R Z4856 u8 8) u72 72),Z1148,Z1148⟩,⟨(R u101 Z1988 101),Z6748,(R u101 Z1988 101),(R u101 Z1988 101)⟩,(R u57 (R u27 Z3012 27) 57)⟩,⟨⟨Z497,Z4318,Z497,Z497⟩,⟨(R u91 Z1378 91),Z5188,(R u91 Z1378 91),(R u91 Z1378 91)⟩,⟨(R u37 Z2278 37),Z6979,(R u37 Z2278 37),(R u37 Z2278 37)⟩,Z3260⟩,⟨⟨Z681,Z4530,Z681,Z681⟩,⟨Z1527,Z5508,Z1527,Z1527⟩,⟨(R (R Z2589 u82 82) u116 116),Z7183,(R (R Z2589 u82 82) u116 116),(R (R Z2589 u82 82) u116 116)⟩,Z3433⟩,⟨⟨(R u18 (R Z908 u17 17) 18),Z4694,(R u18 (R Z908 u17 17) 18),(R u18 (R Z908 u17 17) 18)⟩,⟨(R u37 (R u1 Z1677 1) 37),(R (R Z6254 u34 34) u98 98),(R u37 (R u1 Z1677 1) 37),(R u37 (R u1 Z1677 1) 37)⟩,⟨(R u119 Z2840 119),Z7673,(R u119 Z2840 119),(R u119 Z2840 119)⟩,Z3743⟩⟩,⟨⟨⟨(R Z189 u72 72),Z4116,(R Z189 u72 72),(R Z189 u72 72)⟩,⟨Z1203,(R (R Z4892 u8 8) u72 72),Z1203,Z1203⟩,⟨Z2043,Z6823,Z2043,Z2043⟩,(R u57 Z3118 57)⟩,⟨⟨(R u91 Z554 91),Z4360,(R u91 Z554 91),(R u91 Z554 91)⟩,⟨(R u27 Z1397 27),Z5353,(R u27 Z1397 27),(R u27 Z1397 27)⟩,⟨Z2342,Z7008,Z2342,Z2342⟩,Z3281⟩,⟨⟨(R u80 Z709 80),Z4568,(R u80 Z709 80),(R u80 Z709 80)⟩,⟨Z1548,Z5854,Z1548,Z1548⟩,⟨(R u52 Z2653 52),Z7262,(R u52 Z2653 52),(R u52 Z2653 52)⟩,Z3517⟩,⟨⟨(R u52 (R u18 Z1005 18) 52),(R (R Z4747 u8 8) u72 72),(R u52 (R u18 Z1005 18) 52),(R u52 (R u18 Z1005 18) 52)⟩,⟨Z1818,Z6498,Z1818,Z1818⟩,⟨Z2875,(R (R Z7738 u34 34) u98 98),Z2875,Z2875⟩,Z3817⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3860,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R (R Z1037 u82 82) u116 116),(R (R Z4756 u8 8) u72 72),(R (R Z1037 u82 82) u116 116),(R (R Z1037 u82 82) u116 116)⟩,⟨(R u108 Z1849 108),(R (R Z6536 u34 34) u98 98),(R u108 Z1849 108),(R u108 Z1849 108)⟩,⟨(R u119 Z2887 119),(R (R Z7747 u34 34) u98 98),(R u119 Z2887 119),(R u119 Z2887 119)⟩⟩,⟨⟨(R u101 (R u65 Z227 65) 101),Z4143,(R u101 (R u65 Z227 65) 101),(R u101 (R u65 Z227 65) 101)⟩,⟨Z1216,(R (R Z4903 u8 8) u72 72),Z1216,Z1216⟩,⟨(R (R Z2061 u72 72) u112 112),(R (R Z6840 u34 34) u98 98),(R (R Z2061 u72 72) u112 112),(R (R Z2061 u72 72) u112 112)⟩,(R u121 Z3142 121)⟩,⟨⟨Z565,Z4370,Z565,Z565⟩,⟨(R u27 Z1402 27),Z5378,(R u27 Z1402 27),(R u27 Z1402 27)⟩,⟨(R Z2353 u38 38),Z7022,(R Z2353 u38 38),(R Z2353 u38 38)⟩,Z3291⟩,⟨⟨Z714,Z4582,Z714,Z714⟩,⟨(R u27 Z1554 27),Z5958,(R u27 Z1554 27),(R u27 Z1554 27)⟩,⟨(R u52 Z2658 52),Z7271,(R u52 Z2658 52),(R u52 Z2658 52)⟩,Z3525⟩⟩,⟨⟨⟨(R u65 Z29 65),(R (R Z3986 u8 8) u72 72),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u21 Z1099 21),(R (R Z4796 u8 8) u72 72),(R u21 Z1099 21),(R u21 Z1099 21)⟩,⟨(R u101 Z1894 101),Z6578,(R u101 Z1894 101),(R u101 Z1894 101)⟩,⟨(R u121 Z2934 121),Z7795,(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨(R (R Z321 u5 5) u8 8),Z4234,(R (R Z321 u5 5) u8 8),(R (R Z321 u5 5) u8 8)⟩,⟨(R Z1248 u72 72),Z5086,(R Z1248 u72 72),(R Z1248 u72 72)⟩,⟨(R u108 Z2155 108),Z6877,(R u108 Z2155 108),(R u108 Z2155 108)⟩,Z3188⟩,⟨⟨(R u108 Z606 108),(R Z4444 u112 112),(R u108 Z606 108),(R u108 Z606 108)⟩,⟨Z1476,Z5409,Z1476,Z1476⟩,⟨Z2401,Z7065,Z2401,Z2401⟩,Z3319⟩,⟨⟨(R u80 Z757 80),Z4626,(R u80 Z757 80),(R u80 Z757 80)⟩,⟨(R u91 Z1592 91),(R (R Z6062 u34 34) u98 98),(R u91 Z1592 91),(R u91 Z1592 91)⟩,⟨(R u101 Z2732 101),(R (R Z7361 u34 34) u98 98),(R u101 Z2732 101),(R u101 Z2732 101)⟩,Z3599⟩⟩,⟨⟨⟨(R (R Z87 u82 82) u98 98),(R (R Z4027 u8 8) u72 72),(R (R Z87 u82 82) u98 98),(R (R Z87 u82 82) u98 98)⟩,⟨Z1115,(R (R Z4828 u8 8) u72 72),Z1115,Z1115⟩,⟨(R Z1957 u98 98),Z6670,(R Z1957 u98 98),(R Z1957 u98 98)⟩,(R u121 Z2974 121)⟩,⟨⟨Z459,(R Z4288 u112 112),Z459,Z459⟩,⟨Z1352,Z5152,Z1352,Z1352⟩,⟨(R u108 Z2258 108),(R (R Z6922 u34 34) u98 98),(R u108 Z2258 108),(R u108 Z2258 108)⟩,Z3207⟩,⟨⟨Z665,Z4498,Z665,Z665⟩,⟨Z1509,Z5462,Z1509,Z1509⟩,⟨(R (R Z2460 u16 16) u44 44),Z7142,(R (R Z2460 u16 16) u44 44),(R (R Z2460 u16 16) u44 44)⟩,Z3373⟩,⟨⟨(R (R u80 (R Z828 u72 72) 80) u112 112),(R Z4672 u112 112),(R (R u80 (R Z828 u72 72) 80) u112 112),(R (R u80 (R Z828 u72 72) 80) u112 112)⟩,⟨(R u80 Z1642 80),Z6146,(R u80 Z1642 80),(R u80 Z1642 80)⟩,⟨Z2800,(R (R Z7644 u34 34) u98 98),Z2800,Z2800⟩,Z3668⟩⟩,⟨⟨⟨Z141,Z4082,Z141,Z141⟩,⟨(R Z1173 u55 55),(R (R Z4864 u8 8) u72 72),(R Z1173 u55 55),(R Z1173 u55 55)⟩,⟨(R u101 Z1999 101),Z6759,(R u101 Z1999 101),(R u101 Z1999 101)⟩,(R u121 (R u91 Z3040 91) 121)⟩,⟨⟨Z507,Z4328,Z507,Z507⟩,⟨(R u91 Z1383 91),(R Z5215 u112 112),(R u91 Z1383 91),(R u91 Z1383 91)⟩,⟨(R u101 Z2307 101),Z6991,(R u101 Z2307 101),(R u101 Z2307 101)⟩,Z3269⟩,⟨⟨(R u80 Z698 80),Z4540,(R u80 Z698 80),(R u80 Z698 80)⟩,⟨Z1536,(R Z5737 u112 112),Z1536,Z1536⟩,⟨Z2594,(R (R Z7238 u34 34) u98 98),Z2594,Z2594⟩,Z3443⟩,⟨⟨(R u91 Z964 91),Z4706,(R u91 Z964 91),(R u91 Z964 91)⟩,⟨Z1765,Z6262,Z1765,Z1765⟩,⟨(R u119 Z2854 119),(R (R Z7694 u34 34) u98 98),(R u119 Z2854 119),(R u119 Z2854 119)⟩,Z3756⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3866,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R (R Z1041 u82 82) u116 116),(R (R Z4764 u8 8) u72 72),(R (R Z1041 u82 82) u116 116),(R (R Z1041 u82 82) u116 116)⟩,⟨(R (R Z1867 u98 98) u116 116),(R (R Z6540 u34 34) u98 98),(R (R Z1867 u98 98) u116 116),(R (R Z1867 u98 98) u116 116)⟩,⟨(R u119 Z2894 119),(R (R Z7760 u34 34) u98 98),(R u119 Z2894 119),(R u119 Z2894 119)⟩⟩,⟨⟨(R (R (R Z269 u5 5) u8 8) u38 38),(R Z4164 u112 112),(R (R (R Z269 u5 5) u8 8) u38 38),(R (R (R Z269 u5 5) u8 8) u38 38)⟩,⟨(R Z1224 u8 8),Z5052,(R Z1224 u8 8),(R Z1224 u8 8)⟩,⟨(R u121 Z2093 121),(R (R Z6847 u34 34) u98 98),(R u121 Z2093 121),(R u121 Z2093 121)⟩,(R u121 Z3150 121)⟩,⟨⟨(R (R Z588 u16 16) u44 44),(R Z4394 u112 112),(R (R Z588 u16 16) u44 44),(R (R Z588 u16 16) u44 44)⟩,⟨(R u91 Z1423 91),(R Z5383 u112 112),(R u91 Z1423 91),(R u91 Z1423 91)⟩,⟨Z2374,Z7037,Z2374,Z2374⟩,Z3297⟩,⟨⟨Z722,Z4590,Z722,Z722⟩,⟨(R u27 Z1564 27),(R (R Z5990 u34 34) u98 98),(R u27 Z1564 27),(R u27 Z1564 27)⟩,⟨(R u52 Z2662 52),Z7334,(R u52 Z2662 52),(R u52 Z2662 52)⟩,Z3547⟩⟩,⟨⟨⟨(R u65 Z33 65),(R (R Z3996 u8 8) u72 72),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u21 Z1103 21),(R (R Z4800 u8 8) u72 72),(R u21 Z1103 21),(R u21 Z1103 21)⟩,⟨(R u101 Z1898 101),Z6592,(R u101 Z1898 101),(R u101 Z1898 101)⟩,⟨(R u121 Z2940 121),Z7809,(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨(R Z326 u5 5),Z4254,(R Z326 u5 5),(R Z326 u5 5)⟩,⟨(R Z1252 u72 72),Z5094,(R Z1252 u72 72),(R Z1252 u72 72)⟩,⟨Z2170,(R (R Z6891 u34 34) u98 98),Z2170,Z2170⟩,Z3195⟩,⟨⟨Z618,Z4454,Z618,Z618⟩,⟨Z1496,Z5416,Z1496,Z1496⟩,⟨(R Z2429 u112 112),Z7110,(R Z2429 u112 112),(R Z2429 u112 112)⟩,Z3327⟩,⟨⟨Z765,Z4642,Z765,Z765⟩,⟨Z1606,Z6078,Z1606,Z1606⟩,⟨Z2753,Z7367,Z2753,Z2753⟩,Z3613⟩⟩,⟨⟨⟨(R u1 Z91 1),(R (R Z4035 u8 8) u72 72),(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1141,(R (R (R Z4842 u8 8) u72 72) u112 112),Z1141,Z1141⟩,⟨(R u37 Z1962 37),Z6723,(R u37 Z1962 37),(R u37 Z1962 37)⟩,(R u121 Z2978 121)⟩,⟨⟨Z474,Z4298,Z474,Z474⟩,⟨(R Z1357 u82 82),(R Z5174 u112 112),(R Z1357 u82 82),(R Z1357 u82 82)⟩,⟨(R u108 Z2265 108),Z6927,(R u108 Z2265 108),(R u108 Z2265 108)⟩,Z3211⟩,⟨⟨Z670,Z4510,Z670,Z670⟩,⟨Z1513,(R Z5490 u112 112),Z1513,Z1513⟩,⟨Z2537,Z7149,Z2537,Z2537⟩,Z3380⟩,⟨⟨(R u18 Z894 18),Z4679,(R u18 Z894 18),(R u18 Z894 18)⟩,⟨(R u80 Z1648 80),(R (R Z6194 u34 34) u98 98),(R u80 Z1648 80),(R u80 Z1648 80)⟩,⟨Z2804,(R (R Z7651 u34 34) u98 98),Z2804,Z2804⟩,Z3691⟩⟩,⟨⟨⟨(R Z163 u8 8),(R Z4094 u112 112),(R Z163 u8 8),(R Z163 u8 8)⟩,⟨(R u119 Z1183 119),(R (R (R Z4885 u8 8) u72 72) u112 112),(R u119 Z1183 119),(R u119 Z1183 119)⟩,⟨Z2019,Z6771,Z2019,Z2019⟩,(R u108 Z3090 108)⟩,⟨⟨Z511,Z4346,Z511,Z511⟩,⟨(R u91 Z1389 91),Z5316,(R u91 Z1389 91),(R u91 Z1389 91)⟩,⟨(R u101 Z2316 101),(R (R Z6996 u34 34) u98 98),(R u101 Z2316 101),(R u101 Z2316 101)⟩,Z3274⟩,⟨⟨Z702,Z4550,Z702,Z702⟩,⟨Z1541,Z5776,Z1541,Z1541⟩,⟨(R u119 Z2639 119),(R (R Z7249 u34 34) u98 98),(R u119 Z2639 119),(R u119 Z2639 119)⟩,Z3449⟩,⟨⟨(R u91 Z977 91),Z4716,(R u91 Z977 91),(R u91 Z977 91)⟩,⟨Z1791,Z6450,Z1791,Z1791⟩,⟨(R u119 Z2858 119),Z7700,(R u119 Z2858 119),(R u119 Z2858 119)⟩,Z3792⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3880,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u21 (R (R Z1063 u5 5) u17 17) 21),(R (R Z4786 u8 8) u72 72),(R u21 (R (R Z1063 u5 5) u17 17) 21),(R u21 (R (R Z1063 u5 5) u17 17) 21)⟩,⟨(R u37 Z1883 37),(R (R Z6557 u34 34) u98 98),(R u37 Z1883 37),(R u37 Z1883 37)⟩,⟨Z2901,Z7771,Z2901,Z2901⟩⟩,⟨⟨Z290,Z4184,Z290,Z290⟩,⟨Z1229,Z5076,Z1229,Z1229⟩,⟨(R u121 Z2109 121),Z6853,(R u121 Z2109 121),(R u121 Z2109 121)⟩,Z3172⟩,⟨⟨(R u80 Z592 80),Z4414,(R u80 Z592 80),(R u80 Z592 80)⟩,⟨(R u91 Z1427 91),(R Z5399 u112 112),(R u91 Z1427 91),(R u91 Z1427 91)⟩,⟨(R Z2378 u112 112),Z7045,(R Z2378 u112 112),(R Z2378 u112 112)⟩,Z3305⟩,⟨⟨Z740,Z4602,Z740,Z740⟩,⟨(R u27 Z1571 27),Z5998,(R u27 Z1571 27),(R u27 Z1571 27)⟩,⟨(R u52 Z2666 52),(R (R Z7343 u34 34) u98 98),(R u52 Z2666 52),(R u52 Z2666 52)⟩,Z3564⟩⟩,⟨⟨⟨(R u1 Z37 1),(R (R Z4008 u8 8) u72 72),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u18 Z1107 18),(R (R (R Z4806 u8 8) u72 72) u112 112),(R u18 Z1107 18),(R u18 Z1107 18)⟩,⟨(R u101 Z1903 101),Z6609,(R u101 Z1903 101),(R u101 Z1903 101)⟩,(R u121 Z2945 121)⟩,⟨⟨Z352,Z4264,Z352,Z352⟩,⟨(R u121 (R u91 Z1284 91) 121),Z5115,(R u121 (R u91 Z1284 91) 121),(R u121 (R u91 Z1284 91) 121)⟩,⟨(R u108 Z2201 108),Z6896,(R u108 Z2201 108),(R u108 Z2201 108)⟩,Z3199⟩,⟨⟨Z637,Z4464,Z637,Z637⟩,⟨Z1501,Z5437,Z1501,Z1501⟩,⟨(R Z2433 u112 112),(R (R Z7129 u34 34) u98 98),(R Z2433 u112 112),(R Z2433 u112 112)⟩,Z3339⟩,⟨⟨(R u80 Z804 80),(R Z4654 u112 112),(R u80 Z804 80),(R u80 Z804 80)⟩,⟨(R Z1627 u16 16),Z6106,(R Z1627 u16 16),(R Z1627 u16 16)⟩,⟨(R Z2776 u38 38),Z7374,(R Z2776 u38 38),(R Z2776 u38 38)⟩,Z3619⟩⟩,⟨⟨⟨(R u65 Z116 65),(R (R Z4042 u8 8) u72 72),(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R Z1145 u85 85),(R (R (R Z4852 u8 8) u72 72) u112 112),(R Z1145 u85 85),(R Z1145 u85 85)⟩,⟨(R u101 Z1985 101),Z6739,(R u101 Z1985 101),(R u101 Z1985 101)⟩,(R u121 Z2982 121)⟩,⟨⟨Z480,Z4308,Z480,Z480⟩,⟨(R u27 Z1369 27),Z5183,(R u27 Z1369 27),(R u27 Z1369 27)⟩,⟨(R (R u108 Z2274 108) u112 112),Z6974,(R (R u108 Z2274 108) u112 112),(R (R u108 Z2274 108) u112 112)⟩,(R u119 Z3246 119)⟩,⟨⟨Z678,Z4522,Z678,Z678⟩,⟨Z1521,Z5504,Z1521,Z1521⟩,⟨(R u52 (R u18 Z2554 18) 52),(R (R Z7178 u34 34) u98 98),(R u52 (R u18 Z2554 18) 52),(R u52 (R u18 Z2554 18) 52)⟩,Z3390⟩,⟨⟨(R u18 (R Z904 u17 17) 18),Z4688,(R u18 (R Z904 u17 17) 18),(R u18 (R Z904 u17 17) 18)⟩,⟨Z1654,Z6230,Z1654,Z1654⟩,⟨(R u119 Z2836 119),Z7661,(R u119 Z2836 119),(R u119 Z2836 119)⟩,Z3708⟩⟩,⟨⟨⟨(R Z167 u8 8),Z4106,(R Z167 u8 8),(R Z167 u8 8)⟩,⟨(R Z1195 u85 85),(R (R Z4889 u8 8) u72 72),(R Z1195 u85 85),(R Z1195 u85 85)⟩,⟨(R (R Z2034 u8 8) u38 38),(R (R Z6819 u34 34) u98 98),(R (R Z2034 u8 8) u38 38),(R (R Z2034 u8 8) u38 38)⟩,Z3105⟩,⟨⟨(R u27 Z531 27),Z4352,(R u27 Z531 27),(R u27 Z531 27)⟩,⟨Z1394,Z5334,Z1394,Z1394⟩,⟨Z2325,Z7003,Z2325,Z2325⟩,Z3278⟩,⟨⟨Z706,Z4558,Z706,Z706⟩,⟨Z1545,(R Z5839 u112 112),Z1545,Z1545⟩,⟨(R u52 Z2650 52),(R (R Z7256 u34 34) u98 98),(R u52 Z2650 52),(R u52 Z2650 52)⟩,Z3491⟩,⟨⟨Z995,Z4728,Z995,Z995⟩,⟨Z1813,Z6462,Z1813,Z1813⟩,⟨(R u52 Z2872 52),(R (R Z7733 u34 34) u98 98),(R u52 Z2872 52),(R u52 Z2872 52)⟩,Z3813⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R Z3978 u8 8) u72 72),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1095,(R (R (R Z4792 u8 8) u72 72) u112 112),Z1095,Z1095⟩,⟨(R u101 Z1890 101),(R (R Z6566 u34 34) u98 98),(R u101 Z1890 101),(R u101 Z1890 101)⟩,⟨(R u121 Z2930 121),Z7784,(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨(R Z296 u72 72),Z4202,(R Z296 u72 72),(R Z296 u72 72)⟩,⟨Z1238,Z5082,Z1238,Z1238⟩,⟨(R (R Z2141 u34 34) u44 44),Z6860,(R (R Z2141 u34 34) u44 44),(R (R Z2141 u34 34) u44 44)⟩,Z3178⟩,⟨⟨(R u80 Z602 80),Z4430,(R u80 Z602 80),(R u80 Z602 80)⟩,⟨Z1446,Z5403,Z1446,Z1446⟩,⟨Z2382,(R (R Z7058 u34 34) u98 98),Z2382,Z2382⟩,(R Z3314 u112 112)⟩,⟨⟨(R u80 Z752 80),Z4616,(R u80 Z752 80),(R u80 Z752 80)⟩,⟨(R u91 Z1585 91),Z6038,(R u91 Z1585 91),(R u91 Z1585 91)⟩,⟨(R u52 Z2673 52),(R (R Z7354 u34 34) u98 98),(R u52 Z2673 52),(R u52 Z2673 52)⟩,Z3579⟩⟩,⟨⟨⟨(R u18 (R u1 Z43 1) 18),(R (R Z4020 u8 8) u72 72),(R u18 (R u1 Z43 1) 18),(R u18 (R u1 Z43 1) 18)⟩,⟨Z1111,(R (R Z4811 u8 8) u72 72),Z1111,Z1111⟩,⟨(R u101 Z1935 101),Z6619,(R u101 Z1935 101),(R u101 Z1935 101)⟩,(R u57 Z2950 57)⟩,⟨⟨(R u65 Z437 65),Z4276,(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z1307,(R Z5141 u112 112),Z1307,Z1307⟩,⟨(R u108 Z2251 108),(R (R Z6907 u34 34) u98 98),(R u108 Z2251 108),(R u108 Z2251 108)⟩,Z3203⟩,⟨⟨Z647,Z4478,Z647,Z647⟩,⟨Z1505,Z5450,Z1505,Z1505⟩,⟨Z2443,(R (R Z7136 u34 34) u98 98),Z2443,Z2443⟩,Z3353⟩,⟨⟨(R u80 (R Z824 u72 72) 80),(R Z4664 u112 112),(R u80 (R Z824 u72 72) 80),(R u80 (R Z824 u72 72) 80)⟩,⟨(R Z1631 u16 16),(R (R Z6130 u34 34) u98 98),(R Z1631 u16 16),(R Z1631 u16 16)⟩,⟨Z2790,Z7391,Z2790,Z2790⟩,Z3645⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4060,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R u21 Z1150 21),(R (R Z4857 u8 8) u72 72),(R u21 Z1150 21),(R u21 Z1150 21)⟩,⟨(R u101 Z1995 101),(R (R Z6754 u34 34) u98 98),(R u101 Z1995 101),(R u101 Z1995 101)⟩,(R u57 (R u27 Z3014 27) 57)⟩,⟨⟨Z498,Z4320,Z498,Z498⟩,⟨(R u91 Z1379 91),Z5189,(R u91 Z1379 91),(R u91 Z1379 91)⟩,⟨(R u37 Z2281 37),(R (R Z6982 u34 34) u98 98),(R u37 Z2281 37),(R u37 Z2281 37)⟩,Z3264⟩,⟨⟨Z688,Z4532,Z688,Z688⟩,⟨Z1528,Z5587,Z1528,Z1528⟩,⟨(R (R (R Z2590 u82 82) u98 98) u116 116),Z7185,(R (R (R Z2590 u82 82) u98 98) u116 116),(R (R (R Z2590 u82 82) u98 98) u116 116)⟩,Z3434⟩,⟨⟨(R u18 Z909 18),Z4696,(R u18 Z909 18),(R u18 Z909 18)⟩,⟨(R u37 (R u1 Z1678 1) 37),(R (R Z6255 u34 34) u98 98),(R u37 (R u1 Z1678 1) 37),(R u37 (R u1 Z1678 1) 37)⟩,⟨(R u119 Z2841 119),(R (R Z7688 u34 34) u98 98),(R u119 Z2841 119),(R u119 Z2841 119)⟩,Z3746⟩⟩,⟨⟨⟨(R Z190 u72 72),Z4118,(R Z190 u72 72),(R Z190 u72 72)⟩,⟨Z1206,(R (R Z4898 u8 8) u72 72),Z1206,Z1206⟩,⟨Z2049,Z6824,Z2049,Z2049⟩,(R u121 Z3132 121)⟩,⟨⟨(R u91 Z555 91),Z4362,(R u91 Z555 91),(R u91 Z555 91)⟩,⟨(R u27 Z1398 27),Z5363,(R u27 Z1398 27),(R u27 Z1398 27)⟩,⟨Z2345,Z7010,Z2345,Z2345⟩,Z3282⟩,⟨⟨(R u80 Z710 80),Z4570,(R u80 Z710 80),(R u80 Z710 80)⟩,⟨Z1549,Z5857,Z1549,Z1549⟩,⟨(R u52 Z2654 52),Z7264,(R u52 Z2654 52),(R u52 Z2654 52)⟩,Z3519⟩,⟨⟨(R u52 Z1008 52),(R (R Z4752 u8 8) u72 72),(R u52 Z1008 52),(R u52 Z1008 52)⟩,⟨(R u52 Z1824 52),Z6500,(R u52 Z1824 52),(R u52 Z1824 52)⟩,⟨(R u52 Z2876 52),(R (R Z7740 u34 34) u98 98),(R u52 Z2876 52),(R u52 Z2876 52)⟩,Z3823⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3861,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R (R Z1038 u82 82) u116 116),(R (R Z4758 u8 8) u72 72),(R (R Z1038 u82 82) u116 116),(R (R Z1038 u82 82) u116 116)⟩,⟨Z1851,(R (R Z6537 u34 34) u98 98),Z1851,Z1851⟩,⟨(R u119 Z2888 119),(R (R Z7754 u34 34) u98 98),(R u119 Z2888 119),(R u119 Z2888 119)⟩⟩,⟨⟨(R u101 (R u65 Z233 65) 101),Z4147,(R u101 (R u65 Z233 65) 101),(R u101 (R u65 Z233 65) 101)⟩,⟨Z1219,Z4906,Z1219,Z1219⟩,⟨(R (R Z2062 u72 72) u112 112),(R (R Z6842 u34 34) u98 98),(R (R Z2062 u72 72) u112 112),(R (R Z2062 u72 72) u112 112)⟩,(R u121 Z3143 121)⟩,⟨⟨Z567,Z4382,Z567,Z567⟩,⟨(R u27 Z1404 27),Z5379,(R u27 Z1404 27),(R u27 Z1404 27)⟩,⟨(R Z2354 u38 38),Z7024,(R Z2354 u38 38),(R Z2354 u38 38)⟩,Z3292⟩,⟨⟨Z715,Z4584,Z715,Z715⟩,⟨(R u27 Z1558 27),Z5963,(R u27 Z1558 27),(R u27 Z1558 27)⟩,⟨(R u52 Z2659 52),Z7286,(R u52 Z2659 52),(R u52 Z2659 52)⟩,Z3539⟩⟩,⟨⟨⟨(R u65 Z30 65),(R (R Z3988 u8 8) u72 72),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u21 (R u18 Z1100 18) 21),(R (R Z4797 u8 8) u72 72),(R u21 (R u18 Z1100 18) 21),(R u21 (R u18 Z1100 18) 21)⟩,⟨(R u101 Z1895 101),Z6580,(R u101 Z1895 101),(R u101 Z1895 101)⟩,⟨(R u121 Z2935 121),Z7803,(R u121 Z2935 121),(R u121 Z2935 121)⟩⟩,⟨⟨(R (R Z322 u5 5) u8 8),Z4238,(R (R Z322 u5 5) u8 8),(R (R Z322 u5 5) u8 8)⟩,⟨Z1249,Z5089,Z1249,Z1249⟩,⟨(R u108 Z2156 108),Z6884,(R u108 Z2156 108),(R u108 Z2156 108)⟩,Z3192⟩,⟨⟨(R u80 Z608 80),Z4446,(R u80 Z608 80),(R u80 Z608 80)⟩,⟨Z1483,Z5412,Z1483,Z1483⟩,⟨Z2403,Z7067,Z2403,Z2403⟩,Z3321⟩,⟨⟨(R u80 Z758 80),Z4628,(R u80 Z758 80),(R u80 Z758 80)⟩,⟨(R u91 Z1596 91),(R (R Z6064 u34 34) u98 98),(R u91 Z1596 91),(R u91 Z1596 91)⟩,⟨(R u101 Z2734 101),Z7362,(R u101 Z2734 101),(R u101 Z2734 101)⟩,Z3602⟩⟩,⟨⟨⟨Z88,(R (R Z4028 u8 8) u72 72),Z88,Z88⟩,⟨Z1135,(R (R Z4832 u8 8) u72 72),Z1135,Z1135⟩,⟨Z1958,Z6719,Z1958,Z1958⟩,(R u121 Z2975 121)⟩,⟨⟨Z462,Z4290,Z462,Z462⟩,⟨(R Z1354 u82 82),Z5154,(R Z1354 u82 82),(R Z1354 u82 82)⟩,⟨(R u108 Z2259 108),Z6923,(R u108 Z2259 108),(R u108 Z2259 108)⟩,Z3208⟩,⟨⟨Z666,Z4500,Z666,Z666⟩,⟨Z1510,Z5463,Z1510,Z1510⟩,⟨(R u121 Z2516 121),Z7144,(R u121 Z2516 121),(R u121 Z2516 121)⟩,Z3375⟩,⟨⟨(R (R u80 (R Z829 u72 72) 80) u112 112),Z4674,(R (R u80 (R Z829 u72 72) 80) u112 112),(R (R u80 (R Z829 u72 72) 80) u112 112)⟩,⟨(R u80 Z1644 80),Z6158,(R u80 Z1644 80),(R u80 Z1644 80)⟩,⟨Z2801,(R (R Z7646 u34 34) u98 98),Z2801,Z2801⟩,Z3670⟩⟩,⟨⟨⟨Z149,Z4084,Z149,Z149⟩,⟨Z1180,(R (R Z4872 u8 8) u72 72),Z1180,Z1180⟩,⟨(R u119 (R u101 Z2000 101) 119),Z6767,(R u119 (R u101 Z2000 101) 119),(R u119 (R u101 Z2000 101) 119)⟩,(R u121 (R u91 Z3041 91) 121)⟩,⟨⟨Z508,Z4334,Z508,Z508⟩,⟨(R u91 Z1384 91),Z5221,(R u91 Z1384 91),(R u91 Z1384 91)⟩,⟨(R u101 Z2310 101),(R (R Z6992 u34 34) u98 98),(R u101 Z2310 101),(R u101 Z2310 101)⟩,Z3270⟩,⟨⟨(R u80 Z699 80),Z4544,(R u80 Z699 80),(R u80 Z699 80)⟩,⟨Z1537,Z5748,Z1537,Z1537⟩,⟨(R Z2620 u55 55),Z7239,(R Z2620 u55 55),(R Z2620 u55 55)⟩,Z3445⟩,⟨⟨(R u91 Z967 91),Z4708,(R u91 Z967 91),(R u91 Z967 91)⟩,⟨Z1773,Z6274,Z1773,Z1773⟩,⟨(R u119 Z2855 119),(R (R Z7696 u34 34) u98 98),(R u119 Z2855 119),(R u119 Z2855 119)⟩,Z3757⟩⟩⟩,⟨⟨⟨⟨(R (R (R u1 Z18 1) u5 5) u17 17),Z3868,(R (R (R u1 Z18 1) u5 5) u17 17),(R (R (R u1 Z18 1) u5 5) u17 17)⟩,⟨(R u21 Z1044 21),(R (R Z4767 u8 8) u72 72),(R u21 Z1044 21),(R u21 Z1044 21)⟩,⟨(R u37 Z1879 37),(R (R Z6546 u34 34) u98 98),(R u37 Z1879 37),(R u37 Z1879 37)⟩,⟨(R u119 Z2895 119),(R (R Z7762 u34 34) u98 98),(R u119 Z2895 119),(R u119 Z2895 119)⟩⟩,⟨⟨(R (R (R Z270 u5 5) u8 8) u38 38),Z4168,(R (R (R Z270 u5 5) u8 8) u38 38),(R (R (R Z270 u5 5) u8 8) u38 38)⟩,⟨(R Z1225 u8 8),Z5058,(R Z1225 u8 8),(R Z1225 u8 8)⟩,⟨(R u121 Z2096 121),Z6848,(R u121 Z2096 121),(R u121 Z2096 121)⟩,Z3155⟩,⟨⟨(R Z589 u44 44),Z4402,(R Z589 u44 44),(R Z589 u44 44)⟩,⟨(R u91 Z1424 91),Z5386,(R u91 Z1424 91),(R u91 Z1424 91)⟩,⟨Z2375,Z7042,Z2375,Z2375⟩,Z3299⟩,⟨⟨Z724,(R Z4594 u112 112),Z724,Z724⟩,⟨(R u27 Z1565 27),(R (R Z5992 u34 34) u98 98),(R u27 Z1565 27),(R u27 Z1565 27)⟩,⟨(R u52 Z2663 52),Z7335,(R u52 Z2663 52),(R u52 Z2663 52)⟩,Z3550⟩⟩,⟨⟨⟨(R u65 Z34 65),(R (R Z4000 u8 8) u72 72),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u21 Z1104 21),(R (R Z4801 u8 8) u72 72),(R u21 Z1104 21),(R u21 Z1104 21)⟩,⟨(R u101 Z1899 101),Z6598,(R u101 Z1899 101),(R u101 Z1899 101)⟩,⟨(R u121 Z2941 121),Z7816,(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩,⟨⟨(R Z348 u72 72),Z4256,(R Z348 u72 72),(R Z348 u72 72)⟩,⟨(R Z1253 u72 72),(R Z5095 u112 112),(R Z1253 u72 72),(R Z1253 u72 72)⟩,⟨(R Z2193 u44 44),Z6892,(R Z2193 u44 44),(R Z2193 u44 44)⟩,Z3196⟩,⟨⟨Z621,Z4456,Z621,Z621⟩,⟨(R Z1498 u85 85),Z5417,(R Z1498 u85 85),(R Z1498 u85 85)⟩,⟨(R Z2430 u112 112),(R (R Z7118 u34 34) u98 98),(R Z2430 u112 112),(R Z2430 u112 112)⟩,Z3331⟩,⟨⟨Z768,Z4646,Z768,Z768⟩,⟨Z1608,Z6082,Z1608,Z1608⟩,⟨Z2766,Z7369,Z2766,Z2766⟩,Z3614⟩⟩,⟨⟨⟨(R u1 Z92 1),(R (R Z4036 u8 8) u72 72),(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R (R Z1142 u82 82) u85 85),(R (R Z4843 u8 8) u72 72),(R (R Z1142 u82 82) u85 85),(R (R Z1142 u82 82) u85 85)⟩,⟨(R u37 Z1969 37),Z6726,(R u37 Z1969 37),(R u37 Z1969 37)⟩,(R u121 Z2979 121)⟩,⟨⟨Z475,Z4300,Z475,Z475⟩,⟨(R Z1358 u82 82),(R Z5175 u112 112),(R Z1358 u82 82),(R Z1358 u82 82)⟩,⟨(R u108 Z2269 108),Z6971,(R u108 Z2269 108),(R u108 Z2269 108)⟩,(R Z3233 u55 55)⟩,⟨⟨Z671,Z4514,Z671,Z671⟩,⟨Z1514,(R Z5492 u112 112),Z1514,Z1514⟩,⟨Z2541,Z7151,Z2541,Z2541⟩,Z3382⟩,⟨⟨(R u18 Z896 18),Z4680,(R u18 Z896 18),(R u18 Z896 18)⟩,⟨(R u80 Z1649 80),(R (R Z6195 u34 34) u98 98),(R u80 Z1649 80),(R u80 Z1649 80)⟩,⟨Z2805,Z7652,Z2805,Z2805⟩,Z3692⟩⟩,⟨⟨⟨(R Z164 u8 8),Z4098,(R Z164 u8 8),(R Z164 u8 8)⟩,⟨(R u119 Z1184 119),(R (R (R Z4886 u8 8) u72 72) u112 112),(R u119 Z1184 119),(R u119 Z1184 119)⟩,⟨Z2028,Z6773,Z2028,Z2028⟩,(R u108 Z3094 108)⟩,⟨⟨(R u27 Z518 27),Z4347,(R u27 Z518 27),(R u27 Z518 27)⟩,⟨(R u91 Z1390 91),Z5321,(R u91 Z1390 91),(R u91 Z1390 91)⟩,⟨(R u101 Z2317 101),(R (R Z6998 u34 34) u98 98),(R u101 Z2317 101),(R u101 Z2317 101)⟩,Z3275⟩,⟨⟨Z703,Z4552,Z703,Z703⟩,⟨Z1542,Z5779,Z1542,Z1542⟩,⟨(R Z2644 u116 116),(R (R Z7251 u34 34) u98 98),(R Z2644 u116 116),(R Z2644 u116 116)⟩,Z3463⟩,⟨⟨(R u91 Z980 91),Z4718,(R u91 Z980 91),(R u91 Z980 91)⟩,⟨Z1799,(R (R Z6454 u34 34) u98 98),Z1799,Z1799⟩,⟨Z2859,Z7702,Z2859,Z2859⟩,Z3799⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3881,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u21 (R (R Z1065 u5 5) u17 17) 21),(R (R Z4787 u8 8) u72 72),(R u21 (R (R Z1065 u5 5) u17 17) 21),(R u21 (R (R Z1065 u5 5) u17 17) 21)⟩,⟨(R u37 Z1885 37),(R (R Z6558 u34 34) u98 98),(R u37 Z1885 37),(R u37 Z1885 37)⟩,⟨Z2905,Z7773,Z2905,Z2905⟩⟩,⟨⟨Z293,Z4186,Z293,Z293⟩,⟨Z1232,Z5078,Z1232,Z1232⟩,⟨Z2112,Z6855,Z2112,Z2112⟩,Z3173⟩,⟨⟨Z593,Z4422,Z593,Z593⟩,⟨(R u91 Z1428 91),(R Z5400 u112 112),(R u91 Z1428 91),(R u91 Z1428 91)⟩,⟨(R Z2379 u112 112),Z7047,(R Z2379 u112 112),(R Z2379 u112 112)⟩,Z3308⟩,⟨⟨Z742,Z4606,Z742,Z742⟩,⟨(R u27 Z1572 27),Z6010,(R u27 Z1572 27),(R u27 Z1572 27)⟩,⟨(R u52 Z2667 52),Z7344,(R u52 Z2667 52),(R u52 Z2667 52)⟩,Z3569⟩⟩,⟨⟨⟨(R u18 (R u1 Z38 1) 18),(R (R Z4010 u8 8) u72 72),(R u18 (R u1 Z38 1) 18),(R u18 (R u1 Z38 1) 18)⟩,⟨(R u18 Z1108 18),(R (R Z4807 u8 8) u72 72),(R u18 Z1108 18),(R u18 Z1108 18)⟩,⟨(R u101 Z1904 101),Z6611,(R u101 Z1904 101),(R u101 Z1904 101)⟩,Z2946⟩,⟨⟨Z406,Z4266,Z406,Z406⟩,⟨(R u121 (R u91 Z1293 91) 121),Z5116,(R u121 (R u91 Z1293 91) 121),(R u121 (R u91 Z1293 91) 121)⟩,⟨(R u108 Z2203 108),Z6900,(R u108 Z2203 108),(R u108 Z2203 108)⟩,Z3200⟩,⟨⟨(R Z640 u5 5),Z4466,(R Z640 u5 5),(R Z640 u5 5)⟩,⟨Z1502,Z5439,Z1502,Z1502⟩,⟨Z2434,(R (R Z7131 u34 34) u98 98),Z2434,Z2434⟩,Z3341⟩,⟨⟨(R u80 Z806 80),(R Z4656 u112 112),(R u80 Z806 80),(R u80 Z806 80)⟩,⟨Z1628,Z6124,Z1628,Z1628⟩,⟨(R Z2777 u38 38),Z7376,(R Z2777 u38 38),(R Z2777 u38 38)⟩,Z3620⟩⟩,⟨⟨⟨(R u65 Z117 65),(R (R Z4044 u8 8) u72 72),(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R (R Z1146 u82 82) u85 85),(R (R Z4853 u8 8) u72 72),(R (R Z1146 u82 82) u85 85),(R (R Z1146 u82 82) u85 85)⟩,⟨(R u101 Z1986 101),Z6740,(R u101 Z1986 101),(R u101 Z1986 101)⟩,Z2999⟩,⟨⟨Z481,Z4310,Z481,Z481⟩,⟨(R u27 Z1372 27),Z5184,(R u27 Z1372 27),(R u27 Z1372 27)⟩,⟨(R (R u108 Z2275 108) u112 112),Z6976,(R (R u108 Z2275 108) u112 112),(R (R u108 Z2275 108) u112 112)⟩,(R u119 Z3251 119)⟩,⟨⟨Z679,(R Z4526 u112 112),Z679,Z679⟩,⟨Z1524,Z5506,Z1524,Z1524⟩,⟨(R u18 Z2559 18),Z7180,(R u18 Z2559 18),(R u18 Z2559 18)⟩,Z3415⟩,⟨⟨(R u18 (R Z905 u17 17) 18),Z4690,(R u18 (R Z905 u17 17) 18),(R u18 (R Z905 u17 17) 18)⟩,⟨Z1659,Z6248,Z1659,Z1659⟩,⟨(R u119 Z2837 119),Z7662,(R u119 Z2837 119),(R u119 Z2837 119)⟩,Z3716⟩⟩,⟨⟨⟨Z187,Z4108,Z187,Z187⟩,⟨Z1201,(R (R Z4890 u8 8) u72 72),Z1201,Z1201⟩,⟨(R (R Z2035 u8 8) u38 38),Z6820,(R (R Z2035 u8 8) u38 38),(R (R Z2035 u8 8) u38 38)⟩,(R u57 Z3106 57)⟩,⟨⟨(R u91 Z544 91),Z4354,(R u91 Z544 91),(R u91 Z544 91)⟩,⟨(R u27 Z1395 27),Z5337,(R u27 Z1395 27),(R u27 Z1395 27)⟩,⟨Z2329,Z7004,Z2329,Z2329⟩,Z3279⟩,⟨⟨Z707,(R Z4562 u112 112),Z707,Z707⟩,⟨Z1546,(R Z5848 u112 112),Z1546,Z1546⟩,⟨(R u52 Z2651 52),Z7257,(R u52 Z2651 52),(R u52 Z2651 52)⟩,Z3495⟩,⟨⟨(R u18 Z1001 18),Z4730,(R u18 Z1001 18),(R u18 Z1001 18)⟩,⟨Z1814,Z6482,Z1814,Z1814⟩,⟨Z2873,(R (R Z7735 u34 34) u98 98),Z2873,Z2873⟩,Z3814⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R (R Z3979 u8 8) u72 72),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u21 (R u18 Z1096 18) 21),(R (R Z4793 u8 8) u72 72),(R u21 (R u18 Z1096 18) 21),(R u21 (R u18 Z1096 18) 21)⟩,⟨(R u101 Z1891 101),(R (R Z6568 u34 34) u98 98),(R u101 Z1891 101),(R u101 Z1891 101)⟩,⟨(R u121 Z2931 121),Z7786,(R u121 Z2931 121),(R u121 Z2931 121)⟩⟩,⟨⟨(R Z297 u72 72),Z4214,(R Z297 u72 72),(R Z297 u72 72)⟩,⟨Z1240,Z5083,Z1240,Z1240⟩,⟨(R u108 Z2144 108),Z6862,(R u108 Z2144 108),(R u108 Z2144 108)⟩,Z3180⟩,⟨⟨(R u80 Z603 80),Z4432,(R u80 Z603 80),(R u80 Z603 80)⟩,⟨Z1447,Z5404,Z1447,Z1447⟩,⟨Z2388,Z7059,Z2388,Z2388⟩,(R Z3315 u112 112)⟩,⟨⟨(R u80 Z753 80),Z4618,(R u80 Z753 80),(R u80 Z753 80)⟩,⟨(R u91 Z1586 91),Z6054,(R u91 Z1586 91),(R u91 Z1586 91)⟩,⟨Z2700,(R (R Z7356 u34 34) u98 98),Z2700,Z2700⟩,Z3589⟩⟩,⟨⟨⟨(R u65 Z62 65),(R (R (R Z4022 u8 8) u72 72) u112 112),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u18 Z1112 18),(R (R Z4812 u8 8) u72 72),(R u18 Z1112 18),(R u18 Z1112 18)⟩,⟨(R u101 Z1939 101),Z6620,(R u101 Z1939 101),(R u101 Z1939 101)⟩,(R u57 Z2953 57)⟩,⟨⟨(R u65 Z441 65),Z4278,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R u18 Z1324 18),Z5144,(R u18 Z1324 18),(R u18 Z1324 18)⟩,⟨(R u108 Z2252 108),Z6909,(R u108 Z2252 108),(R u108 Z2252 108)⟩,Z3204⟩,⟨⟨Z648,Z4482,Z648,Z648⟩,⟨Z1506,Z5452,Z1506,Z1506⟩,⟨Z2449,Z7137,Z2449,Z2449⟩,Z3357⟩,⟨⟨(R (R u80 (R Z825 u72 72) 80) u112 112),(R Z4666 u112 112),(R (R u80 (R Z825 u72 72) 80) u112 112),(R (R u80 (R Z825 u72 72) 80) u112 112)⟩,⟨(R Z1632 u16 16),(R (R Z6131 u34 34) u98 98),(R Z1632 u16 16),(R Z1632 u16 16)⟩,⟨Z2792,(R (R Z7633 u34 34) u98 98),Z2792,Z2792⟩,Z3651⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4062,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R u21 Z1151 21),(R (R Z4858 u8 8) u72 72),(R u21 Z1151 21),(R u21 Z1151 21)⟩,⟨(R u119 (R u101 Z1996 101) 119),Z6755,(R u119 (R u101 Z1996 101) 119),(R u119 (R u101 Z1996 101) 119)⟩,(R u57 (R u27 Z3015 27) 57)⟩,⟨⟨Z501,Z4322,Z501,Z501⟩,⟨(R u91 Z1380 91),Z5191,(R u91 Z1380 91),(R u91 Z1380 91)⟩,⟨(R u37 Z2285 37),Z6983,(R u37 Z2285 37),(R u37 Z2285 37)⟩,Z3265⟩,⟨⟨Z689,Z4534,Z689,Z689⟩,⟨Z1530,Z5641,Z1530,Z1530⟩,⟨(R (R (R Z2591 u82 82) u98 98) u116 116),Z7227,(R (R (R Z2591 u82 82) u98 98) u116 116),(R (R (R Z2591 u82 82) u98 98) u116 116)⟩,Z3437⟩,⟨⟨(R u27 Z941 27),Z4700,(R u27 Z941 27),(R u27 Z941 27)⟩,⟨(R u101 (R u65 Z1698 65) 101),(R (R Z6256 u34 34) u98 98),(R u101 (R u65 Z1698 65) 101),(R u101 (R u65 Z1698 65) 101)⟩,⟨(R u119 Z2847 119),(R (R Z7689 u34 34) u98 98),(R u119 Z2847 119),(R u119 Z2847 119)⟩,Z3747⟩⟩,⟨⟨⟨Z191,Z4127,Z191,Z191⟩,⟨Z1210,(R (R Z4899 u8 8) u72 72),Z1210,Z1210⟩,⟨(R Z2058 u112 112),(R (R Z6829 u34 34) u98 98),(R Z2058 u112 112),(R Z2058 u112 112)⟩,(R u121 Z3136 121)⟩,⟨⟨(R u91 Z557 91),Z4364,(R u91 Z557 91),(R u91 Z557 91)⟩,⟨(R u27 Z1399 27),Z5369,(R u27 Z1399 27),(R u27 Z1399 27)⟩,⟨Z2348,Z7011,Z2348,Z2348⟩,Z3283⟩,⟨⟨(R u80 Z711 80),Z4572,(R u80 Z711 80),(R u80 Z711 80)⟩,⟨Z1550,Z5858,Z1550,Z1550⟩,⟨(R u52 Z2655 52),Z7266,(R u52 Z2655 52),(R u52 Z2655 52)⟩,Z3521⟩,⟨⟨Z1021,(R (R Z4753 u8 8) u72 72),Z1021,Z1021⟩,⟨Z1825,(R (R Z6533 u34 34) u98 98),Z1825,Z1825⟩,⟨(R u52 Z2877 52),(R (R Z7742 u34 34) u98 98),(R u52 Z2877 52),(R u52 Z2877 52)⟩,Z3841⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3863,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R (R Z1039 u82 82) u116 116),(R (R (R Z4761 u8 8) u72 72) u112 112),(R (R Z1039 u82 82) u116 116),(R (R Z1039 u82 82) u116 116)⟩,⟨(R u108 Z1853 108),(R (R Z6538 u34 34) u98 98),(R u108 Z1853 108),(R u108 Z1853 108)⟩,⟨(R u119 Z2889 119),(R (R Z7756 u34 34) u98 98),(R u119 Z2889 119),(R u119 Z2889 119)⟩⟩,⟨⟨(R u101 (R u65 Z238 65) 101),(R Z4162 u112 112),(R u101 (R u65 Z238 65) 101),(R u101 (R u65 Z238 65) 101)⟩,⟨(R Z1222 u8 8),Z4917,(R Z1222 u8 8),(R Z1222 u8 8)⟩,⟨(R (R Z2063 u72 72) u112 112),(R (R Z6843 u34 34) u98 98),(R (R Z2063 u72 72) u112 112),(R (R Z2063 u72 72) u112 112)⟩,(R u121 Z3144 121)⟩,⟨⟨Z579,Z4386,Z579,Z579⟩,⟨(R u91 Z1421 91),Z5380,(R u91 Z1421 91),(R u91 Z1421 91)⟩,⟨Z2362,Z7028,Z2362,Z2362⟩,Z3294⟩,⟨⟨Z716,Z4586,Z716,Z716⟩,⟨(R u27 Z1559 27),Z5966,(R u27 Z1559 27),(R u27 Z1559 27)⟩,⟨(R u52 Z2660 52),Z7332,(R u52 Z2660 52),(R u52 Z2660 52)⟩,Z3545⟩⟩,⟨⟨⟨(R u65 Z31 65),(R (R Z3990 u8 8) u72 72),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u21 (R u18 Z1101 18) 21),(R (R Z4798 u8 8) u72 72),(R u21 (R u18 Z1101 18) 21),(R u21 (R u18 Z1101 18) 21)⟩,⟨(R u101 Z1896 101),Z6582,(R u101 Z1896 101),(R u101 Z1896 101)⟩,⟨(R u121 Z2936 121),Z7805,(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩,⟨⟨(R (R Z323 u5 5) u8 8),Z4246,(R (R Z323 u5 5) u8 8),(R (R Z323 u5 5) u8 8)⟩,⟨(R Z1250 u72 72),Z5090,(R Z1250 u72 72),(R Z1250 u72 72)⟩,⟨(R u108 Z2159 108),Z6885,(R u108 Z2159 108),(R u108 Z2159 108)⟩,Z3193⟩,⟨⟨(R u108 (R u80 Z609 80) 108),Z4448,(R u108 (R u80 Z609 80) 108),(R u108 (R u80 Z609 80) 108)⟩,⟨(R Z1494 u85 85),Z5413,(R Z1494 u85 85),(R Z1494 u85 85)⟩,⟨Z2404,(R (R Z7108 u34 34) u98 98),Z2404,Z2404⟩,Z3325⟩,⟨⟨(R u80 Z759 80),Z4630,(R u80 Z759 80),(R u80 Z759 80)⟩,⟨(R u91 Z1597 91),Z6066,(R u91 Z1597 91),(R u91 Z1597 91)⟩,⟨(R u119 (R u101 Z2738 101) 119),Z7364,(R u119 (R u101 Z2738 101) 119),(R u119 (R u101 Z2738 101) 119)⟩,Z3603⟩⟩,⟨⟨⟨(R u1 Z89 1),(R (R Z4032 u8 8) u72 72),(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z1136,(R (R Z4834 u8 8) u72 72),Z1136,Z1136⟩,⟨(R u37 Z1959 37),(R (R Z6721 u34 34) u98 98),(R u37 Z1959 37),(R u37 Z1959 37)⟩,(R u121 Z2976 121)⟩,⟨⟨Z466,Z4292,Z466,Z466⟩,⟨(R Z1355 u82 82),Z5161,(R Z1355 u82 82),(R Z1355 u82 82)⟩,⟨(R u108 Z2263 108),Z6924,(R u108 Z2263 108),(R u108 Z2263 108)⟩,Z3209⟩,⟨⟨Z668,Z4504,Z668,Z668⟩,⟨Z1511,(R Z5481 u112 112),Z1511,Z1511⟩,⟨(R u121 Z2529 121),Z7146,(R u121 Z2529 121),(R u121 Z2529 121)⟩,Z3376⟩,⟨⟨(R u65 Z872 65),Z4676,(R u65 Z872 65),(R u65 Z872 65)⟩,⟨Z1645,Z6166,Z1645,Z1645⟩,⟨Z2802,(R (R Z7647 u34 34) u98 98),Z2802,Z2802⟩,Z3689⟩⟩,⟨⟨⟨Z161,Z4086,Z161,Z161⟩,⟨(R u119 Z1181 119),(R (R (R Z4883 u8 8) u72 72) u112 112),(R u119 Z1181 119),(R u119 Z1181 119)⟩,⟨Z2011,(R (R Z6769 u34 34) u98 98),Z2011,Z2011⟩,Z3052⟩,⟨⟨Z509,(R Z4342 u112 112),Z509,Z509⟩,⟨(R u91 Z1387 91),Z5314,(R u91 Z1387 91),(R u91 Z1387 91)⟩,⟨(R u101 Z2311 101),(R (R Z6993 u34 34) u98 98),(R u101 Z2311 101),(R u101 Z2311 101)⟩,Z3271⟩,⟨⟨(R u80 Z700 80),Z4546,(R u80 Z700 80),(R u80 Z700 80)⟩,⟨Z1539,Z5774,Z1539,Z1539⟩,⟨(R u119 Z2632 119),Z7242,(R u119 Z2632 119),(R u119 Z2632 119)⟩,Z3446⟩,⟨⟨(R u91 Z970 91),Z4712,(R u91 Z970 91),(R u91 Z970 91)⟩,⟨Z1787,Z6276,Z1787,Z1787⟩,⟨(R u119 Z2856 119),Z7697,(R u119 Z2856 119),(R u119 Z2856 119)⟩,Z3758⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3873,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u21 Z1051 21),(R (R Z4768 u8 8) u72 72),(R u21 Z1051 21),(R u21 Z1051 21)⟩,⟨(R u37 Z1880 37),(R (R Z6550 u34 34) u98 98),(R u37 Z1880 37),(R u37 Z1880 37)⟩,⟨Z2899,(R (R Z7767 u34 34) u98 98),Z2899,Z2899⟩⟩,⟨⟨(R (R (R Z271 u5 5) u8 8) u38 38),Z4174,(R (R (R Z271 u5 5) u8 8) u38 38),(R (R (R Z271 u5 5) u8 8) u38 38)⟩,⟨(R Z1227 u8 8),Z5073,(R Z1227 u8 8),(R Z1227 u8 8)⟩,⟨(R u121 Z2102 121),Z6850,(R u121 Z2102 121),(R u121 Z2102 121)⟩,Z3158⟩,⟨⟨(R (R Z590 u16 16) u44 44),Z4406,(R (R Z590 u16 16) u44 44),(R (R Z590 u16 16) u44 44)⟩,⟨(R u91 Z1425 91),Z5388,(R u91 Z1425 91),(R u91 Z1425 91)⟩,⟨(R Z2376 u112 112),(R (R Z7043 u34 34) u98 98),(R Z2376 u112 112),(R Z2376 u112 112)⟩,Z3301⟩,⟨⟨Z737,Z4598,Z737,Z737⟩,⟨(R u27 Z1566 27),Z5994,(R u27 Z1566 27),(R u27 Z1566 27)⟩,⟨(R u52 Z2664 52),Z7337,(R u52 Z2664 52),(R u52 Z2664 52)⟩,Z3551⟩⟩,⟨⟨⟨Z35,(R (R Z4003 u8 8) u72 72),Z35,Z35⟩,⟨(R u21 Z1105 21),(R (R Z4802 u8 8) u72 72),(R u21 Z1105 21),(R u21 Z1105 21)⟩,⟨(R u101 Z1901 101),Z6606,(R u101 Z1901 101),(R u101 Z1901 101)⟩,⟨(R u121 Z2942 121),Z7836,(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨(R Z349 u72 72),Z4258,(R Z349 u72 72),(R Z349 u72 72)⟩,⟨(R u57 (R u27 Z1258 27) 57),Z5098,(R u57 (R u27 Z1258 27) 57),(R u57 (R u27 Z1258 27) 57)⟩,⟨(R u108 Z2197 108),Z6893,(R u108 Z2197 108),(R u108 Z2197 108)⟩,Z3197⟩,⟨⟨Z628,Z4460,Z628,Z628⟩,⟨(R Z1499 u85 85),Z5431,(R Z1499 u85 85),(R Z1499 u85 85)⟩,⟨(R Z2431 u112 112),Z7119,(R Z2431 u112 112),(R Z2431 u112 112)⟩,Z3333⟩,⟨⟨Z770,(R Z4650 u112 112),Z770,Z770⟩,⟨Z1617,Z6090,Z1617,Z1617⟩,⟨Z2771,Z7371,Z2771,Z2771⟩,Z3615⟩⟩,⟨⟨⟨(R u1 Z101 1),(R (R Z4038 u8 8) u72 72),(R u1 Z101 1),(R u1 Z101 1)⟩,⟨(R (R Z1143 u82 82) u85 85),(R (R Z4845 u8 8) u72 72),(R (R Z1143 u82 82) u85 85),(R (R Z1143 u82 82) u85 85)⟩,⟨(R u37 Z1971 37),Z6731,(R u37 Z1971 37),(R u37 Z1971 37)⟩,(R u121 Z2980 121)⟩,⟨⟨Z478,Z4304,Z478,Z478⟩,⟨(R u27 Z1363 27),(R Z5177 u112 112),(R u27 Z1363 27),(R u27 Z1363 27)⟩,⟨(R (R u108 Z2271 108) u112 112),(R (R Z6972 u34 34) u98 98),(R (R u108 Z2271 108) u112 112),(R (R u108 Z2271 108) u112 112)⟩,Z3234⟩,⟨⟨Z676,Z4518,Z676,Z676⟩,⟨Z1516,(R Z5493 u112 112),Z1516,Z1516⟩,⟨(R u52 (R u18 Z2545 18) 52),Z7162,(R u52 (R u18 Z2545 18) 52),(R u52 (R u18 Z2545 18) 52)⟩,Z3384⟩,⟨⟨(R u18 Z898 18),Z4684,(R u18 Z898 18),(R u18 Z898 18)⟩,⟨(R u80 Z1651 80),(R (R Z6196 u34 34) u98 98),(R u80 Z1651 80),(R u80 Z1651 80)⟩,⟨(R u119 Z2833 119),Z7654,(R u119 Z2833 119),(R u119 Z2833 119)⟩,Z3694⟩⟩,⟨⟨⟨Z165,Z4100,Z165,Z165⟩,⟨(R u119 Z1193 119),(R (R (R Z4887 u8 8) u72 72) u112 112),(R u119 Z1193 119),(R u119 Z1193 119)⟩,⟨(R Z2032 u38 38),Z6774,(R Z2032 u38 38),(R Z2032 u38 38)⟩,(R u108 Z3097 108)⟩,⟨⟨(R u27 Z522 27),Z4348,(R u27 Z522 27),(R u27 Z522 27)⟩,⟨(R u91 Z1391 91),Z5323,(R u91 Z1391 91),(R u91 Z1391 91)⟩,⟨(R u101 Z2320 101),(R (R Z7000 u34 34) u98 98),(R u101 Z2320 101),(R u101 Z2320 101)⟩,Z3276⟩,⟨⟨Z704,Z4554,Z704,Z704⟩,⟨Z1543,Z5780,Z1543,Z1543⟩,⟨(R u52 Z2648 52),(R (R Z7252 u34 34) u98 98),(R u52 Z2648 52),(R u52 Z2648 52)⟩,Z3488⟩,⟨⟨Z985,Z4720,Z985,Z985⟩,⟨Z1801,(R (R Z6456 u34 34) u98 98),Z1801,Z1801⟩,⟨(R u52 Z2870 52),Z7704,(R u52 Z2870 52),(R u52 Z2870 52)⟩,Z3810⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3888,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u21 (R Z1066 u5 5) 21),(R (R Z4789 u8 8) u72 72),(R u21 (R Z1066 u5 5) 21),(R u21 (R Z1066 u5 5) 21)⟩,⟨(R (R u37 (R Z1888 u5 5) 37) u38 38),(R (R Z6559 u34 34) u98 98),(R (R u37 (R Z1888 u5 5) 37) u38 38),(R (R u37 (R Z1888 u5 5) 37) u38 38)⟩,⟨(R Z2911 u116 116),Z7775,(R Z2911 u116 116),(R Z2911 u116 116)⟩⟩,⟨⟨(R Z294 u72 72),Z4190,(R Z294 u72 72),(R Z294 u72 72)⟩,⟨Z1234,Z5079,Z1234,Z1234⟩,⟨Z2117,Z6857,Z2117,Z2117⟩,Z3174⟩,⟨⟨(R u80 Z596 80),Z4426,(R u80 Z596 80),(R u80 Z596 80)⟩,⟨(R u91 Z1429 91),(R Z5401 u112 112),(R u91 Z1429 91),(R u91 Z1429 91)⟩,⟨Z2380,Z7050,Z2380,Z2380⟩,(R Z3311 u112 112)⟩,⟨⟨(R Z749 u16 16),Z4608,(R Z749 u16 16),(R Z749 u16 16)⟩,⟨(R u91 Z1580 91),Z6018,(R u91 Z1580 91),(R u91 Z1580 91)⟩,⟨(R u52 Z2669 52),Z7347,(R u52 Z2669 52),(R u52 Z2669 52)⟩,Z3572⟩⟩,⟨⟨⟨(R u1 Z40 1),(R (R Z4012 u8 8) u72 72),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1109,(R (R Z4809 u8 8) u72 72),Z1109,Z1109⟩,⟨(R u101 Z1933 101),Z6617,(R u101 Z1933 101),(R u101 Z1933 101)⟩,(R u57 Z2947 57)⟩,⟨⟨(R u1 Z411 1),Z4270,(R u1 Z411 1),(R u1 Z411 1)⟩,⟨(R u121 (R u91 Z1295 91) 121),Z5123,(R u121 (R u91 Z1295 91) 121),(R u121 (R u91 Z1295 91) 121)⟩,⟨(R u108 Z2205 108),Z6901,(R u108 Z2205 108),(R u108 Z2205 108)⟩,Z3201⟩,⟨⟨(R Z642 u5 5),Z4468,(R Z642 u5 5),(R Z642 u5 5)⟩,⟨Z1503,Z5441,Z1503,Z1503⟩,⟨Z2437,(R (R Z7132 u34 34) u98 98),Z2437,Z2437⟩,Z3351⟩,⟨⟨(R u80 Z809 80),(R Z4658 u112 112),(R u80 Z809 80),(R u80 Z809 80)⟩,⟨(R Z1629 u16 16),Z6126,(R Z1629 u16 16),(R Z1629 u16 16)⟩,⟨(R Z2778 u38 38),Z7383,(R Z2778 u38 38),(R Z2778 u38 38)⟩,Z3642⟩⟩,⟨⟨⟨(R u65 Z118 65),(R (R Z4046 u8 8) u72 72),(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R Z1147 u82 82),(R (R Z4855 u8 8) u72 72),(R Z1147 u82 82),(R Z1147 u82 82)⟩,⟨(R u119 (R u101 Z1987 101) 119),Z6743,(R u119 (R u101 Z1987 101) 119),(R u119 (R u101 Z1987 101) 119)⟩,(R u57 (R u27 Z3003 27) 57)⟩,⟨⟨Z484,Z4312,Z484,Z484⟩,⟨(R u27 Z1377 27),Z5187,(R u27 Z1377 27),(R u27 Z1377 27)⟩,⟨Z2276,Z6977,Z2276,Z2276⟩,(R u119 Z3257 119)⟩,⟨⟨Z680,(R Z4528 u112 112),Z680,Z680⟩,⟨Z1526,Z5507,Z1526,Z1526⟩,⟨(R (R Z2588 u98 98) u116 116),Z7182,(R (R Z2588 u98 98) u116 116),(R (R Z2588 u98 98) u116 116)⟩,Z3432⟩,⟨⟨(R u18 (R Z906 u17 17) 18),Z4692,(R u18 (R Z906 u17 17) 18),(R u18 (R Z906 u17 17) 18)⟩,⟨(R u37 (R u1 Z1672 1) 37),(R (R Z6253 u34 34) u98 98),(R u37 (R u1 Z1672 1) 37),(R u37 (R u1 Z1672 1) 37)⟩,⟨(R u119 Z2839 119),Z7664,(R u119 Z2839 119),(R u119 Z2839 119)⟩,Z3742⟩⟩,⟨⟨⟨(R Z188 u72 72),Z4114,(R Z188 u72 72),(R Z188 u72 72)⟩,⟨Z1202,(R (R Z4891 u8 8) u72 72),Z1202,Z1202⟩,⟨(R (R Z2037 u8 8) u38 38),Z6821,(R (R Z2037 u8 8) u38 38),(R (R Z2037 u8 8) u38 38)⟩,(R u57 Z3112 57)⟩,⟨⟨(R u91 Z548 91),Z4356,(R u91 Z548 91),(R u91 Z548 91)⟩,⟨(R u27 Z1396 27),Z5348,(R u27 Z1396 27),(R u27 Z1396 27)⟩,⟨Z2341,Z7006,Z2341,Z2341⟩,Z3280⟩,⟨⟨(R u80 Z708 80),Z4566,(R u80 Z708 80),(R u80 Z708 80)⟩,⟨Z1547,Z5853,Z1547,Z1547⟩,⟨(R u52 Z2652 52),Z7260,(R u52 Z2652 52),(R u52 Z2652 52)⟩,Z3496⟩,⟨⟨(R u52 (R u18 Z1002 18) 52),Z4732,(R u52 (R u18 Z1002 18) 52),(R u52 (R u18 Z1002 18) 52)⟩,⟨Z1817,(R (R Z6494 u34 34) u98 98),Z1817,Z1817⟩,⟨Z2874,(R (R Z7736 u34 34) u98 98),Z2874,Z2874⟩,Z3816⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R (R Z3980 u8 8) u72 72),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u21 Z1097 21),(R (R Z4794 u8 8) u72 72),(R u21 Z1097 21),(R u21 Z1097 21)⟩,⟨(R u101 Z1892 101),Z6570,(R u101 Z1892 101),(R u101 Z1892 101)⟩,⟨(R u121 Z2932 121),Z7788,(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨Z298,Z4218,Z298,Z298⟩,⟨Z1242,Z5084,Z1242,Z1242⟩,⟨(R u108 Z2147 108),Z6869,(R u108 Z2147 108),(R u108 Z2147 108)⟩,Z3186⟩,⟨⟨(R u108 (R u80 Z604 80) 108),Z4438,(R u108 (R u80 Z604 80) 108),(R u108 (R u80 Z604 80) 108)⟩,⟨(R u21 Z1455 21),Z5405,(R u21 Z1455 21),(R u21 Z1455 21)⟩,⟨Z2389,Z7060,Z2389,Z2389⟩,(R Z3316 u112 112)⟩,⟨⟨(R u80 Z754 80),Z4620,(R u80 Z754 80),(R u80 Z754 80)⟩,⟨(R u91 Z1590 91),Z6056,(R u91 Z1590 91),(R u91 Z1590 91)⟩,⟨(R u37 (R u21 Z2710 21) 37),(R (R Z7357 u34 34) u98 98),(R u37 (R u21 Z2710 21) 37),(R u37 (R u21 Z2710 21) 37)⟩,Z3596⟩⟩,⟨⟨⟨(R u65 Z63 65),(R (R (R Z4024 u8 8) u72 72) u112 112),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u18 Z1113 18),(R (R Z4826 u8 8) u72 72),(R u18 Z1113 18),(R u18 Z1113 18)⟩,⟨(R u101 Z1940 101),Z6653,(R u101 Z1940 101),(R u101 Z1940 101)⟩,(R u57 Z2956 57)⟩,⟨⟨(R u65 Z443 65),Z4280,(R u65 Z443 65),(R u65 Z443 65)⟩,⟨Z1330,Z5145,Z1330,Z1330⟩,⟨(R u108 Z2253 108),Z6911,(R u108 Z2253 108),(R u108 Z2253 108)⟩,Z3205⟩,⟨⟨Z654,(R Z4486 u112 112),Z654,Z654⟩,⟨Z1507,Z5460,Z1507,Z1507⟩,⟨(R (R Z2457 u16 16) u44 44),Z7139,(R (R Z2457 u16 16) u44 44),(R (R Z2457 u16 16) u44 44)⟩,Z3359⟩,⟨⟨(R (R u80 Z826 80) u112 112),(R Z4668 u112 112),(R (R u80 Z826 80) u112 112),(R (R u80 Z826 80) u112 112)⟩,⟨(R u80 Z1635 80),(R (R Z6132 u34 34) u98 98),(R u80 Z1635 80),(R u80 Z1635 80)⟩,⟨Z2794,Z7640,Z2794,Z2794⟩,Z3661⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4070,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z1154,(R (R (R Z4861 u8 8) u72 72) u112 112),Z1154,Z1154⟩,⟨(R u101 Z1997 101),Z6756,(R u101 Z1997 101),(R u101 Z1997 101)⟩,(R u121 (R u91 Z3029 91) 121)⟩,⟨⟨Z504,Z4324,Z504,Z504⟩,⟨(R u91 Z1381 91),Z5207,(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨(R u37 Z2291 37),Z6986,(R u37 Z2291 37),(R u37 Z2291 37)⟩,Z3267⟩,⟨⟨Z690,Z4536,Z690,Z690⟩,⟨Z1533,Z5648,Z1533,Z1533⟩,⟨(R (R Z2592 u82 82) u98 98),(R (R Z7228 u34 34) u98 98),(R (R Z2592 u82 82) u98 98),(R (R Z2592 u82 82) u98 98)⟩,Z3439⟩,⟨⟨(R u27 Z945 27),Z4702,(R u27 Z945 27),(R u27 Z945 27)⟩,⟨(R u101 (R u65 Z1703 65) 101),Z6258,(R u101 (R u65 Z1703 65) 101),(R u101 (R u65 Z1703 65) 101)⟩,⟨(R u119 Z2850 119),(R (R Z7691 u34 34) u98 98),(R u119 Z2850 119),(R u119 Z2850 119)⟩,Z3749⟩⟩,⟨⟨⟨(R Z192 u72 72),Z4128,(R Z192 u72 72),(R Z192 u72 72)⟩,⟨Z1212,(R (R Z4900 u8 8) u72 72),Z1212,Z1212⟩,⟨(R (R Z2059 u72 72) u112 112),Z6830,(R (R Z2059 u72 72) u112 112),(R (R Z2059 u72 72) u112 112)⟩,(R u121 Z3137 121)⟩,⟨⟨(R u91 Z558 91),Z4366,(R u91 Z558 91),(R u91 Z558 91)⟩,⟨(R u27 Z1400 27),Z5376,(R u27 Z1400 27),(R u27 Z1400 27)⟩,⟨(R Z2350 u38 38),Z7013,(R Z2350 u38 38),(R Z2350 u38 38)⟩,Z3284⟩,⟨⟨(R u80 Z712 80),Z4574,(R u80 Z712 80),(R u80 Z712 80)⟩,⟨Z1551,Z5863,Z1551,Z1551⟩,⟨(R u52 Z2656 52),Z7267,(R u52 Z2656 52),(R u52 Z2656 52)⟩,Z3522⟩,⟨⟨Z1032,(R (R Z4754 u8 8) u72 72),Z1032,Z1032⟩,⟨(R u52 Z1828 52),(R (R Z6534 u34 34) u98 98),(R u52 Z1828 52),(R u52 Z1828 52)⟩,⟨(R u52 Z2878 52),(R (R Z7743 u34 34) u98 98),(R u52 Z2878 52),(R u52 Z2878 52)⟩,Z3854⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p32140 ok32140)
