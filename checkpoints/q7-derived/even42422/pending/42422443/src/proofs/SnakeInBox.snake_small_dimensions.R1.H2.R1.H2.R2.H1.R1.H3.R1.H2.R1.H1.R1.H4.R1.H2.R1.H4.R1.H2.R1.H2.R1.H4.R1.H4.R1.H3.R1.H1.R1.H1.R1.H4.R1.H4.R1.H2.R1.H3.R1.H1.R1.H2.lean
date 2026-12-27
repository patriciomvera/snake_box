import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1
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
private def s36657 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3473717) (lf 57349) (lf 57349)) (node (lf 88521223381137) (lf 116561319755860) (lf 88521223381137) (lf 88521223381137)) (node (lf 139101174472861) (lf 9372081023002843512934) (lf 139101174472861) (lf 139101174472861)) (node (lf 16175112361) (lf 7305631307199385174030) (lf 16175112361) (lf 16175112361))) (node (node (lf 106507) (lf 3211631) (lf 106507) (lf 106507)) (node (lf 128655344124076) (lf 98965710766132) (lf 128655344124076) (lf 128655344124076)) (node (lf 1728707) (lf 882803942785318926) (lf 1728707) (lf 1728707)) (node (lf 9372026984762097385646) (lf 8781587015776552484896) (lf 9372026984762097385646) (lf 9372026984762097385646))) (node (node (lf 14161207443) (lf 878304192119652376) (lf 14161207443) (lf 14161207443)) (node (lf 35737416605737) (lf 9297942725255005323292) (lf 35737416605737) (lf 35737416605737)) (node (lf 7449731087) (lf 16577511494) (lf 7449731087) (lf 7449731087)) (lf 16443547861)) (node (node (lf 1286173) (lf 107213927022636) (lf 1286173) (lf 1286173)) (node (lf 4362543157) (lf 7084360464600666636328) (lf 4362543157) (lf 4362543157)) (node (lf 6510305311) (lf 96766150443016) (lf 6510305311) (lf 6510305311)) (lf 139654890127552))) (node (node (node (lf 73733) (lf 3408193) (lf 73733) (lf 73733)) (node (lf 11611218053) (lf 1135032463510175844) (lf 11611218053) (lf 11611218053)) (node (lf 4228341791) (lf 846751504722788360) (lf 4228341791) (lf 4228341791)) (node (lf 16040943843) (lf 8707754993589701623822) (lf 16040943843) (lf 16040943843))) (node (node (lf 918828892453707908) (lf 3424633) (lf 918828892453707908) (lf 918828892453707908)) (node (lf 1941677) (lf 1135023663994601556) (lf 1941677) (lf 1941677)) (node (lf 98531217821735768226848834) (lf 1071955127940530202) (lf 98531217821735768226848834) (lf 98531217821735768226848834)) (node (lf 16175194289) (lf 114361021104176) (lf 16175194289) (lf 16175194289))) (node (node (lf 1237015) (lf 878307490923020316) (lf 1237015) (lf 1237015)) (node (lf 106114751766697) (lf 8486511165991677591580) (lf 106114751766697) (lf 106114751766697)) (node (lf 1080987069898670284) (lf 16577822828) (lf 1080987069898670284) (lf 1080987069898670284)) (lf 8389615723)) (node (node (lf 87971467575436) (lf 1008913530592428078) (lf 87971467575436) (lf 87971467575436)) (node (lf 864792845361676440) (lf 9298113868637915480104) (lf 864792845361676440) (lf 864792845361676440)) (node (lf 1843409) (lf 114358336749576) (lf 1843409) (lf 1843409)) (lf 3293449))) (node (node (node (lf 1543626759) (lf 3539273) (lf 1543626759) (lf 1543626759)) (node (lf 6912598055) (lf 810733704497758236) (lf 6912598055) (lf 6912598055)) (node (lf 1581121) (lf 1062924286836965384) (lf 1581121) (lf 1581121)) (node (lf 13429788193594314358828) (lf 7305793443383040573466) (lf 13429788193594314358828) (lf 13429788193594314358828))) (node (node (lf 79724190736521) (lf 3441023) (lf 79724190736521) (lf 79724190736521)) (node (lf 61026184060967) (lf 6420178592157042720796) (lf 61026184060967) (lf 61026184060967)) (node (lf 1477224663142137864) (lf 1112496871911751728) (lf 1477224663142137864) (lf 1477224663142137864)) (node (lf 1007715) (lf 8781587035567761784900) (lf 1007715) (lf 1007715))) (node (node (lf 1677910025) (lf 107212987498526) (lf 1677910025) (lf 1677910025)) (node (lf 1482931) (lf 9372080982320913285148) (lf 1482931) (lf 1482931)) (node (lf 7852433477) (lf 8707493781512778776584) (lf 7852433477) (lf 7852433477)) (lf 1711436586065756220)) (node (node (lf 88521357582479) (lf 1144021519816441908) (lf 88521357582479) (lf 88521357582479)) (node (lf 68723839311931) (lf 9371900847131911159852) (lf 68723839311931) (lf 68723839311931)) (node (lf 1603345246266892356) (lf 7231844329804901122060) (lf 1603345246266892356) (lf 1603345246266892356)) (lf 3227925))) (node (node (node (lf 40134926082057) (lf 3490145) (lf 40134926082057) (lf 40134926082057)) (node (lf 97318121824393) (lf 1144001176435408926) (lf 97318121824393) (lf 97318121824393)) (node (lf 12953559225) (lf 882803942651101196) (lf 12953559225) (lf 12953559225)) (node (lf 69826438324271) (lf 8781442900588476366880) (lf 69826438324271) (lf 69826438324271))) (node (node (lf 97317584773257) (lf 117660831580246) (lf 97317584773257) (lf 97317584773257)) (node (lf 131403519221903) (lf 8855193845887406506012) (lf 131403519221903) (lf 131403519221903)) (node (lf 1053962173398220994) (lf 936856486645727300) (lf 1053962173398220994) (lf 1053962173398220994)) (lf 1728691)) (node (node (lf 32437673615379) (lf 878307491728326696) (lf 32437673615379) (lf 32437673615379)) (node (lf 93696104730989123072213014) (lf 9298239963929923944478) (lf 93696104730989123072213014) (lf 93696104730989123072213014)) (node (lf 15101255833) (lf 7674539163777948139528) (lf 15101255833) (lf 15101255833)) (lf 17114816751)) (node (node (lf 35736342732825) (lf 1080971125838446656) (lf 35736342732825) (lf 35736342732825)) (node (lf 95509714830349899919622172) (lf 954865383637680186) (lf 95509714830349899919622172) (lf 95509714830349899919622172)) (node (lf 61029808365639) (lf 7674728317161321299980) (lf 61029808365639) (lf 61029808365639)) (lf 3522851)))) (node (node (node (node (lf 548871) (lf 3424567) (lf 548871) (lf 548871)) (node (lf 123708011454621) (lf 1026938375871692886) (lf 123708011454621) (lf 123708011454621)) (node (lf 139100905906333) (lf 1144052852273938552) (lf 139100905906333) (lf 139100905906333)) (node (lf 15436906664) (lf 8781370833098833657870) (lf 15436906664) (lf 15436906664))) (node (node (lf 1206980094170578948) (lf 3375473) (lf 1206980094170578948) (lf 1206980094170578948)) (node (lf 33538393350157) (lf 1135006071808557108) (lf 33538393350157) (lf 33538393350157)) (node (lf 55530236715013) (lf 9529876494) (lf 55530236715013) (lf 55530236715013)) (node (lf 62129856946225) (lf 7305757426680649449520) (lf 62129856946225) (lf 62129856946225))) (node (node (lf 3556974611) (lf 1008913529116033048) (lf 3556974611) (lf 3556974611)) (node (lf 11215908654132681343016) (lf 837755300651417628) (lf 11215908654132681343016) (lf 11215908654132681343016)) (node (lf 16040714439) (lf 13959299123) (lf 16040714439) (lf 16040714439)) (lf 991351)) (node (node (lf 1946378253) (lf 1026927928967725100) (lf 1946378253) (lf 1946378253)) (node (lf 4362543145) (lf 7084387486198430908456) (lf 4362543145) (lf 4362543145)) (node (lf 8523620383) (lf 7305757404690416893960) (lf 8523620383) (lf 8523620383)) (lf 3162371))) (node (node (node (lf 565253) (lf 3547567) (lf 565253) (lf 565253)) (node (lf 15369412741) (lf 131954482544752) (lf 15369412741) (lf 15369412741)) (node (lf 8523341855) (lf 891787500996575240) (lf 8523341855) (lf 8523341855)) (node (lf 2056427) (lf 130851414065166) (lf 2056427) (lf 2056427))) (node (node (lf 9961593105863866925062) (lf 3539321) (lf 9961593105863866925062) (lf 9961593105863866925062)) (node (lf 12685025453) (lf 1144037460319125600) (lf 12685025453) (lf 12685025453)) (node (lf 1035945575865442498) (lf 1112497970349654048) (lf 1035945575865442498) (lf 1035945575865442498)) (node (lf 1974509) (lf 107764756545596) (lf 1974509) (lf 1974509))) (node (node (lf 5838725143) (lf 1008913529384468508) (lf 5838725143) (lf 5838725143)) (node (lf 132503030800529) (lf 9371954881531346681884) (lf 132503030800529) (lf 132503030800529)) (node (lf 1080987069898670224) (lf 16577839214) (lf 1080987069898670224) (lf 1080987069898670224)) (lf 8523833435)) (node (node (lf 103364831715468) (lf 107214061633582) (lf 103364831715468) (lf 103364831715468)) (node (lf 94905178124558541550665754) (lf 1144006672785539112) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 6913040483) (lf 130851011411976) (lf 6913040483) (lf 6913040483)) (lf 3244301))) (node (node (node (lf 9597689991) (lf 3293515) (lf 9597689991) (lf 9597689991)) (node (lf 15503581351) (lf 1008892088102420508) (lf 15503581351) (lf 15503581351)) (node (lf 11806208975238779568176) (lf 806222408020246540) (lf 11806208975238779568176) (lf 11806208975238779568176)) (node (lf 9298240007368016167084) (lf 8707755000186771390490) (lf 9298240007368016167084) (lf 9298240007368016167084))) (node (node (lf 88520417992841) (lf 107212585435160) (lf 88520417992841) (lf 88520417992841)) (node (lf 61026049777679) (lf 8264852999531353325596) (lf 61026049777679) (lf 61026049777679)) (node (lf 876635) (lf 16577331248) (lf 876635) (lf 876635)) (node (lf 111830139851395718072385586) (lf 114362497499206) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 31338296188937) (lf 1035935127282958366) (lf 31338296188937) (lf 31338296188937)) (node (lf 11363716799950966136882) (lf 9297915704756752678942) (lf 11363716799950966136882) (lf 11363716799950966136882)) (node (lf 134154714497220) (lf 6493893499862860808200) (lf 134154714497220) (lf 134154714497220)) (lf 16980598973)) (node (node (lf 7010483411371519295630) (lf 1008913531397734458) (lf 7010483411371519295630) (lf 7010483411371519295630)) (node (lf 33539064438813) (lf 9371954890327439704108) (lf 33539064438813) (lf 33539064438813)) (node (lf 15906676963) (lf 8707583855704349605900) (lf 15906676963) (lf 15906676963)) (lf 3162395))) (node (node (node (lf 9740205152083657170950) (lf 3457381) (lf 9740205152083657170950) (lf 9740205152083657170950)) (node (lf 11879653513) (lf 92368640999464) (lf 11879653513) (lf 11879653513)) (node (lf 106115288670369) (lf 891789700019830796) (lf 106115288670369) (lf 106115288670369)) (node (lf 110620845065368920025317422) (lf 8781496943784004911136) (lf 110620845065368920025317422) (lf 110620845065368920025317422))) (node (node (lf 6493974569610265067656) (lf 131951059927051) (lf 6493974569610265067656) (lf 6493974569610265067656)) (node (lf 16040583343) (lf 6420241642551826022428) (lf 16040583343) (lf 16040583343)) (node (lf 15906480325) (lf 13154312260) (lf 15906480325) (lf 15906480325)) (lf 8121131109)) (node (node (lf 85232590957988797898440714) (lf 1008913530189774888) (lf 85232590957988797898440714) (lf 85232590957988797898440714)) (node (lf 1515671) (lf 7822194198753371848744) (lf 1515671) (lf 1515671)) (node (lf 123159665344664) (lf 6493974564656153624584) (lf 123159665344664) (lf 123159665344664)) (lf 1148555360443678910)) (node (node (lf 10625612834976808796184) (lf 116561319460936) (lf 10625612834976808796184) (lf 10625612834976808796184)) (node (lf 106115557187741) (lf 9298194943326812946490) (lf 106115557187741) (lf 106115557187741)) (node (lf 13208400242012120989734) (lf 108861046964236) (lf 13208400242012120989734) (lf 13208400242012120989734)) (lf 3457321)))) (node (node (node (node (lf 1204357) (lf 3391803) (lf 1204357) (lf 1204357)) (node (lf 123708011454609) (lf 1035951072684589152) (lf 123708011454609) (lf 123708011454609)) (node (lf 9298023808194401632412) (lf 806229004821676040) (lf 9298023808194401632412) (lf 9298023808194401632412)) (node (lf 7449976939) (lf 8781442890692871716878) (lf 7449976939) (lf 7449976939))) (node (node (lf 95117487743109) (lf 3359091) (lf 95117487743109) (lf 95117487743109)) (node (lf 1351139265865973805) (lf 1080966174814896186) (lf 1351139265865973805) (lf 1351139265865973805)) (node (lf 97926681115941660810297348) (lf 1071955127135223822) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 1657386792662171696) (lf 7674728336952530599984) (lf 1657386792662171696) (lf 1657386792662171696))) (node (node (lf 5704491033) (lf 1135014318682636312) (lf 5704491033) (lf 5704491033)) (node (lf 11216124835161333678120) (lf 8265096193911231774748) (lf 11216124835161333678120) (lf 11216124835161333678120)) (node (lf 53331750412361) (lf 1062963868517138483) (lf 53331750412361) (lf 53331750412361)) (lf 2089207)) (node (node (lf 4093911069) (lf 1135014320024813612) (lf 4093911069) (lf 4093911069)) (node (lf 8120639529) (lf 9297996775047603634216) (lf 8120639529) (lf 8120639529)) (node (lf 8523538463) (lf 7305793433487435923464) (lf 8523538463) (lf 8523538463)) (lf 3326211))) (node (node (node (lf 1155205) (lf 3342661) (lf 1155205) (lf 1155205)) (node (lf 125356406538372) (lf 702645114417414168) (lf 125356406538372) (lf 125356406538372)) (node (lf 17114341567) (lf 936823497270362120) (lf 17114341567) (lf 17114341567)) (node (lf 68727060930661) (lf 87971265249306) (lf 68727060930661) (lf 68727060930661))) (node (node (lf 96217938927759) (lf 3391869) (lf 96217938927759) (lf 96217938927759)) (node (lf 130304812916909) (lf 131951059992688) (lf 130304812916909) (lf 130304812916909)) (node (lf 8486466157489704943750) (lf 1112503467907874848) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 132507057660081) (lf 114361826410556) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 14429659287) (lf 1135014318951071772) (lf 14429659287) (lf 14429659287)) (node (lf 8855234388183685070992) (lf 9371972895929856196636) (lf 8855234388183685070992) (lf 8855234388183685070992)) (node (lf 14430150867) (lf 5682227753418909384712) (lf 14430150867) (lf 14430150867)) (lf 16980598971)) (node (node (lf 2214846487) (lf 107214463893556) (lf 2214846487) (lf 2214846487)) (node (lf 16845873339) (lf 9297942734051098345516) (lf 16845873339) (lf 16845873339)) (node (lf 15504023779) (lf 78074720927756) (lf 15504023779) (lf 15504023779)) (lf 3162383))) (node (node (node (lf 10134610055) (lf 3244369) (lf 10134610055) (lf 10134610055)) (node (lf 31339370061833) (lf 1144000076923781148) (lf 31339370061833) (lf 31339370061833)) (node (lf 11806208974138999439392) (lf 720652914179440652) (lf 11806208974138999439392) (lf 11806208974138999439392)) (node (lf 9298240007367613317292) (lf 8781587012478017601562) (lf 9298240007367613317292) (lf 9298240007367613317292))) (node (node (lf 114909770817679) (lf 107213927612460) (lf 114909770817679) (lf 114909770817679)) (node (lf 11879702695) (lf 9371657643955939688476) (lf 11879702695) (lf 11879702695)) (node (lf 1794253) (lf 12616958003) (lf 1794253) (lf 1794253)) (node (lf 2007251) (lf 130855172161606) (lf 2007251) (lf 2007251))) (node (node (lf 10268893321) (lf 1135014319085289502) (lf 10268893321) (lf 10268893321)) (node (lf 1098981675520925874) (lf 8855211861385427648542) (lf 1098981675520925874) (lf 1098981675520925874)) (node (lf 12618104419007622332438) (lf 7674485120582419595272) (lf 12618104419007622332438) (lf 12618104419007622332438)) (lf 16980484285)) (node (node (lf 855771900802154638) (lf 1135014320964337722) (lf 855771900802154638) (lf 855771900802154638)) (node (lf 35738221977629) (lf 1144008871808794668) (lf 35738221977629) (lf 35738221977629)) (node (lf 1941733) (lf 7674638245168773726220) (lf 1941733) (lf 1941733)) (lf 3326235))) (node (node (node (lf 92918464454789) (lf 3457383) (lf 92918464454789) (lf 92918464454789)) (node (lf 1384585) (lf 864785696119324716) (lf 1384585) (lf 1384585)) (node (lf 7121298999747529801888) (lf 9396215820) (lf 7121298999747529801888) (lf 7121298999747529801888)) (node (lf 132507192058031) (lf 8707745996286051516448) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 7674638256168252850312) (lf 138551552508028) (lf 7674638256168252850312) (lf 7674638256168252850312)) (node (lf 8781505959783715618958) (lf 8412490002516081475612) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 663631) (lf 1112519962998456388) (lf 663631) (lf 663631)) (lf 8389566549)) (node (node (lf 102814874558611) (lf 92367030345768) (lf 102814874558611) (lf 102814874558611)) (node (lf 1466519) (lf 9297933724652820332584) (lf 1466519) (lf 1466519)) (node (lf 1794139) (lf 7674566185375712411656) (lf 1794139) (lf 1794139)) (lf 17114734817)) (node (node (lf 10625756967207516209176) (lf 126456924258376) (lf 10625756967207516209176) (lf 10625756967207516209176)) (node (lf 139100906021045) (lf 1135009369001230394) (lf 139100906021045) (lf 139100906021045)) (node (lf 16040911015) (lf 8707800028486463782924) (lf 16040911015) (lf 16040911015)) (lf 3359023)))) (node (node (node (node (lf 1597587) (lf 3277117) (lf 1597587) (lf 1597587)) (node (lf 8265006124671624741008) (lf 1144037463741677664) (lf 8265006124671624741008) (lf 8265006124671624741008)) (node (lf 4362592303) (lf 806241099449761800) (lf 4362592303) (lf 4362592303)) (node (lf 16040960235) (lf 107761669537806) (lf 16040960235) (lf 16040960235))) (node (node (lf 774704907479523460) (lf 3539315) (lf 774704907479523460) (lf 774704907479523460)) (node (lf 11879686285) (lf 105562780532800) (lf 11879686285) (lf 11879686285)) (node (lf 1026932878448541828) (lf 12013748250) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 16175194349) (lf 7674737344151785357360) (lf 16175194349) (lf 16175194349))) (node (node (lf 10182981046451145162756) (lf 878296495806578716) (lf 10182981046451145162756) (lf 10182981046451145162756)) (node (lf 97318524526737) (lf 9298113862040845713436) (lf 97318524526737) (lf 97318524526737)) (node (lf 1513271052884099144) (lf 1112519963803762768) (lf 1513271052884099144) (lf 1513271052884099144)) (lf 1693419988264583224)) (node (node (lf 103914654638235) (lf 878307492130979886) (lf 103914654638235) (lf 103914654638235)) (node (lf 12416622745) (lf 9371810772940340330536) (lf 12416622745) (lf 12416622745)) (node (lf 12913288354633530064926) (lf 7674737322161552801800) (lf 12913288354633530064926) (lf 12913288354633530064926)) (lf 3178761))) (node (node (node (lf 1006706695) (lf 3342663) (lf 1006706695) (lf 1006706695)) (node (lf 3154452519) (lf 83572548370456) (lf 3154452519) (lf 3154452519)) (node (lf 12819226783) (lf 9127780360) (lf 12819226783) (lf 12819226783)) (node (lf 13429788193594314408036) (lf 96767358402586) (lf 13429788193594314408036) (lf 13429788193594314408036))) (node (node (lf 927828394321764486) (lf 3539325) (lf 927828394321764486) (lf 927828394321764486)) (node (lf 15906218125) (lf 810731503863889944) (lf 15906218125) (lf 15906218125)) (node (lf 44535120437257) (lf 16577200160) (lf 44535120437257) (lf 44535120437257)) (node (lf 16174948529) (lf 108864805060676) (lf 16174948529) (lf 16174948529))) (node (node (lf 14429708439) (lf 878297595452440606) (lf 14429708439) (lf 14429708439)) (node (lf 434227) (lf 9298239962830412316700) (lf 434227) (lf 434227)) (node (lf 14698569875) (lf 7231754255613330292744) (lf 14698569875) (lf 14698569875)) (lf 2072701)) (node (node (lf 2080563215) (lf 1035935128759353396) (lf 2080563215) (lf 2080563215)) (node (lf 1548349) (lf 837764096744439852) (lf 1548349) (lf 1548349)) (node (lf 64328745918533) (lf 7305604284502109274124) (lf 64328745918533) (lf 64328745918533)) (lf 3293455))) (node (node (node (lf 13356032135) (lf 3424599) (lf 13356032135) (lf 13356032135)) (node (lf 10920724719606218145800) (lf 1008893187614048286) (lf 10920724719606218145800) (lf 10920724719606218145800)) (node (lf 12953575601) (lf 792710508217499660) (lf 12953575601) (lf 12953575601)) (node (lf 69826572574823) (lf 7305703374689027883040) (lf 69826572574823) (lf 69826572574823))) (node (node (lf 114908697043081) (lf 107214867136570) (lf 114908697043081) (lf 114908697043081)) (node (lf 97318524477583) (lf 7084306414808068325404) (lf 97318524477583) (lf 97318524477583)) (node (lf 1925327) (lf 891820483057057843) (lf 1925327) (lf 1925327)) (node (lf 2056419) (lf 8781713142954398154832) (lf 2056419) (lf 2056419))) (node (node (lf 12416393353) (lf 878300894658461736) (lf 12416393353) (lf 12416393353)) (node (lf 417831) (lf 954849990474891294) (lf 417831) (lf 417831)) (node (lf 118211661586583) (lf 5903651732698609958920) (lf 118211661586583) (lf 118211661586583)) (lf 8523833455)) (node (node (lf 53328528793629) (lf 963877535526600768) (lf 53328528793629) (lf 53328528793629)) (node (lf 68723839311901) (lf 9297996781644673400884) (lf 68723839311901) (lf 68723839311901)) (node (lf 16443613413) (lf 7305757406889440149516) (lf 16443613413) (lf 16443613413)) (lf 3326241))) (node (node (node (lf 756683911430455428) (lf 3244397) (lf 756683911430455428) (lf 756683911430455428)) (node (lf 12416524425) (lf 1080959577745129518) (lf 12416524425) (lf 12416524425)) (node (lf 680003) (lf 1071955127001006092) (lf 680003) (lf 680003)) (node (lf 9372026984762366017742) (lf 8707755003485306273824) (lf 9372026984762366017742) (lf 9372026984762366017742))) (node (node (lf 679955) (lf 878288798956634136) (lf 679955) (lf 679955)) (node (lf 62125695688749) (lf 9371720694350722990108) (lf 62125695688749) (lf 62125695688749)) (node (lf 7449731143) (lf 1112503470458011718) (lf 7449731143) (lf 7449731143)) (lf 7852433461)) (node (node (lf 981871590655615122) (lf 878297596391964716) (lf 981871590655615122) (lf 981871590655615122)) (node (lf 1368215) (lf 7084333443002902364200) (lf 1368215) (lf 1368215)) (node (lf 14698569883) (lf 6936768480020026228744) (lf 14698569883) (lf 14698569883)) (lf 16980517057)) (node (node (lf 106113677910169) (lf 139651063988296) (lf 106113677910169) (lf 106113677910169)) (node (lf 106115557138589) (lf 1080980466855444564) (lf 106115557138589) (lf 106115557138589)) (node (lf 9076870067985174806694) (lf 84671925010446) (lf 9076870067985174806694) (lf 9076870067985174806694)) (lf 3326257))))) (node (node (node (node (node (lf 155653) (lf 3522869) (lf 155653) (lf 155653)) (node (lf 106113677893785) (lf 1135023667417153620) (lf 106113677893785) (lf 106113677893785)) (node (lf 103915996946589) (lf 1135039055815180400) (lf 103915996946589) (lf 103915996946589)) (node (lf 16108011748) (lf 7674566188674247294990) (lf 16108011748) (lf 16108011748))) (node (node (lf 122891) (lf 3285391) (lf 122891) (lf 122891)) (node (lf 15704998060) (lf 1026919680751468596) (lf 15704998060) (lf 15704998060)) (node (lf 1859779) (lf 1112496869630050318) (lf 1859779) (lf 1859779)) (node (lf 9372022478413690945710) (lf 129753110380576) (lf 9372022478413690945710) (lf 9372022478413690945710))) (node (node (lf 14161240211) (lf 878307490654584856) (lf 14161240211) (lf 14161240211)) (node (lf 62125695672361) (lf 9371729701549977747484) (lf 62125695672361) (lf 62125695672361)) (node (lf 14027448519) (lf 1062958375723958342) (lf 14027448519) (lf 14027448519)) (lf 16443547829)) (node (node (lf 2214830107) (lf 954870334929666092) (lf 2214830107) (lf 2214830107)) (node (lf 3825639465) (lf 810740299956912168) (lf 3825639465) (lf 3825639465)) (node (lf 8523620439) (lf 8707655911099364409352) (lf 8523620439) (lf 8523620439)) (lf 139654889996480))) (node (node (node (lf 4630585349) (lf 3440961) (lf 4630585349) (lf 4630585349)) (node (lf 15369347241) (lf 1144039662764933220) (lf 15369347241) (lf 15369347241)) (node (lf 8523341883) (lf 882803942382665736) (lf 8523341883) (lf 8523341883)) (node (lf 16846282987) (lf 8781541969884674048014) (lf 16846282987) (lf 16846282987))) (node (node (lf 1171471) (lf 3449251) (lf 1171471) (lf 1171471)) (node (lf 12684992653) (lf 1008923973939626070) (lf 12684992653) (lf 12684992653)) (node (lf 98530627489893313900199942) (lf 882803943993278496) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 16175194321) (lf 129754184122416) (lf 16175194321) (lf 16175194321))) (node (node (lf 2080579607) (lf 107212853280796) (lf 2080579607) (lf 2080579607)) (node (lf 97318390276241) (lf 8855446047466539712540) (lf 97318390276241) (lf 97318390276241)) (node (lf 1008921229322190992) (lf 15972810803) (lf 1008921229322190992) (lf 1008921229322190992)) (lf 8389615707)) (node (node (lf 103364831715482) (lf 1026927929101942830) (lf 103364831715482) (lf 103364831715482)) (node (lf 1531963) (lf 9371900844932887904296) (lf 1531963) (lf 1531963)) (node (lf 15101206689) (lf 8707800026287440527368) (lf 15101206689) (lf 15101206689)) (lf 3326217))) (node (node (node (lf 2617368583) (lf 3162443) (lf 2617368583) (lf 2617368583)) (node (lf 11745435815) (lf 864776900026302492) (lf 11745435815) (lf 11745435815)) (node (lf 35738356162593) (lf 1112518859460280328) (lf 35738356162593) (lf 35738356162593)) (node (lf 139104396091565) (lf 107762474844186) (lf 139104396091565) (lf 139104396091565))) (node (node (lf 88520417992845) (lf 3473791) (lf 88520417992845) (lf 88520417992845)) (node (lf 34637904994319) (lf 711654507863588892) (lf 34637904994319) (lf 34637904994319)) (node (lf 745551) (lf 11811577904) (lf 745551) (lf 745551)) (node (lf 1007699) (lf 129755526299716) (lf 1007699) (lf 1007699))) (node (node (lf 2214797321) (lf 954870333990141982) (lf 2214797321) (lf 2214797321)) (node (lf 1532083) (lf 7822176178857304195102) (lf 1532083) (lf 1532083)) (node (lf 1531287650685304900) (lf 8781280757807751200776) (lf 1531287650685304900) (lf 1531287650685304900)) (lf 1711436586065690684)) (node (node (lf 105014166282383) (lf 878307492936286266) (lf 105014166282383) (lf 105014166282383)) (node (lf 33539064504365) (lf 8265105209906579554348) (lf 33539064504365) (lf 33539064504365)) (node (lf 15906676963) (lf 7305631306099873546252) (lf 15906676963) (lf 15906676963)) (lf 3408153))) (node (node (node (lf 9740061028098481635332) (lf 3514795) (lf 9740061028098481635332) (lf 9740061028098481635332)) (node (lf 11879653543) (lf 783718703803252776) (lf 11879653543) (lf 11879653543)) (node (lf 106115557105825) (lf 1112496869495832588) (lf 106115557105825) (lf 106115557105825)) (node (lf 69826438291503) (lf 7231970441589584003104) (lf 69826438291503) (lf 69826438291503))) (node (node (lf 114909770817673) (lf 123158389719136) (lf 114909770817673) (lf 114909770817673)) (node (lf 11745419407) (lf 756690507358601244) (lf 11745419407) (lf 11745419407)) (node (lf 14027432133) (lf 1112503470323793988) (lf 14027432133) (lf 14027432133)) (lf 9224480056518695862450)) (node (node (lf 85231410240267290920763402) (lf 107213658587176) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 1515699) (lf 9372080983420424912926) (lf 1515699) (lf 1515699)) (node (lf 15101239449) (lf 84671522357256) (lf 15101239449) (lf 15101239449)) (lf 17114816703)) (node (node (lf 53328528777241) (lf 107215269593152) (lf 53328528777241) (lf 53328528777241)) (node (lf 95509714816837451367415836) (lf 9298113878533520130106) (lf 95509714816837451367415836) (lf 95509714816837451367415836)) (node (lf 61029808136231) (lf 107761535320076) (lf 61029808136231) (lf 61029808136231)) (lf 3375401)))) (node (node (node (node (lf 548883) (lf 3473719) (lf 548883) (lf 548883)) (node (lf 106113677861009) (lf 117660831383638) (lf 106113677861009) (lf 106113677861009)) (node (lf 7084401006900703232156) (lf 806221308240166920) (lf 7084401006900703232156) (lf 7084401006900703232156)) (node (lf 16108011688) (lf 7231916388498450808846) (lf 16108011688) (lf 16108011688))) (node (node (lf 1206988890263601156) (lf 3441009) (lf 1206988890263601156) (lf 1206988890263601156)) (node (lf 59927477755949) (lf 954865385248292922) (lf 59927477755949) (lf 59927477755949)) (node (lf 11953940565910847266882) (lf 12013649934) (lf 11953940565910847266882) (lf 11953940565910847266882)) (node (lf 62129856716849) (lf 103365904662576) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 5704458259) (lf 1026927927625547800) (lf 5704458259) (lf 5704458259)) (node (lf 91882494649641645491191848) (lf 9297996768450533867548) (lf 91882494649641645491191848) (lf 91882494649641645491191848)) (node (lf 13893165199) (lf 13960110160) (lf 13893165199) (lf 13893165199)) (lf 1040503)) (node (node (lf 4093878299) (lf 1080958476085649452) (lf 4093878299) (lf 4093878299)) (node (lf 4362543129) (lf 7822257249148155150376) (lf 4362543129) (lf 4362543129)) (node (lf 8523571287) (lf 103363220307976) (lf 8523571287) (lf 8523571287)) (lf 3195139))) (node (node (node (lf 9463472261) (lf 3178821) (lf 9463472261) (lf 9463472261)) (node (lf 98967590600836) (lf 1135039060579942512) (lf 98967590600836) (lf 98967590600836)) (node (lf 12953575611) (lf 1112497968739041288) (lf 12953575611) (lf 12953575611)) (node (lf 1941613) (lf 7231844337501482516506) (lf 1941613) (lf 1941613))) (node (node (lf 9961593105864873598986) (lf 3187075) (lf 9961593105864873598986) (lf 9961593105864873598986)) (node (lf 11879686285) (lf 1080989264559079524) (lf 11879686285) (lf 11879686285)) (node (lf 963883583311200390) (lf 936836688792412192) (lf 963883583311200390) (lf 963883583311200390)) (node (lf 16175177937) (lf 108864268189756) (lf 16175177937) (lf 16175177937))) (node (node (lf 10268893331) (lf 1026927927893983260) (lf 10268893331) (lf 10268893331)) (node (lf 132504104607889) (lf 8855464061865049227292) (lf 132504104607889) (lf 132504104607889)) (node (lf 1080987069898653840) (lf 1071986465699643500) (lf 1080987069898653840) (lf 1080987069898653840)) (lf 8523833403)) (node (node (lf 1302559) (lf 1135014320159031342) (lf 1302559) (lf 1302559)) (node (lf 11585104751532957909018) (lf 9372080988917983051816) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 7181475939) (lf 8781713103371979554824) (lf 7181475939) (lf 7181475939)) (lf 3260685))) (node (node (node (lf 10134560903) (lf 3342667) (lf 10134560903) (lf 10134560903)) (node (lf 1035923583082487942) (lf 1080949682140479516) (lf 1035923583082487942) (lf 1035923583082487942)) (node (lf 11806208975238779568160) (lf 1112467182681440268) (lf 11806208975238779568160) (lf 11806208975238779568160)) (node (lf 8855504637150434525356) (lf 8781541976481743814682) (lf 8855504637150434525356) (lf 8855504637150434525356))) (node (node (lf 97316511015049) (lf 107212853870620) (lf 97316511015049) (lf 97316511015049)) (node (lf 11142112670088899641358) (lf 8412426952121298173980) (lf 11142112670088899641358) (lf 11142112670088899641358)) (node (lf 12175328519692063621130) (lf 1071953475719815216) (lf 12175328519692063621130) (lf 12175328519692063621130)) (node (lf 2023669) (lf 8707800060372300988486) (lf 2023669) (lf 2023669))) (node (node (lf 10330428900450345598984) (lf 1080950779504255006) (lf 10330428900450345598984) (lf 10330428900450345598984)) (node (lf 12685090997) (lf 6420241643651337650206) (lf 12685090997) (lf 12685090997)) (node (lf 1761367) (lf 6936615357632695353352) (lf 1761367) (lf 1761367)) (lf 139105067180221)) (node (node (lf 720663361889681550) (lf 1026927929907249210) (lf 720663361889681550) (lf 720663361889681550)) (node (lf 68723570860077) (lf 1080958476622889004) (lf 68723570860077) (lf 68723570860077)) (node (lf 15369789637) (lf 8781370831999322030092) (lf 15369789637) (lf 15369789637)) (lf 3195163))) (node (node (node (lf 9740205152083657170948) (lf 3359079) (lf 9740205152083657170948) (lf 9740205152083657170948)) (node (lf 1450153) (lf 92368641392680) (lf 1450153) (lf 1450153)) (node (lf 12953526449) (lf 1112497969007476748) (lf 12953526449) (lf 12953526449)) (node (lf 110621361578709332567638062) (lf 7305793446681575456800) (lf 110621361578709332567638062) (lf 110621361578709332567638062))) (node (node (lf 7674566190327676371080) (lf 131951059927107) (lf 7674566190327676371080) (lf 7674566190327676371080)) (node (lf 16040452239) (lf 6862963500321660567580) (lf 16040452239) (lf 16040452239)) (node (lf 13758931085) (lf 16577495108) (lf 13758931085) (lf 13758931085)) (lf 8121131093)) (node (node (lf 85232590957989897410068490) (lf 1026927928699289640) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 2023609) (lf 7895981175048344272936) (lf 2023609) (lf 2023609)) (node (lf 14363033752) (lf 6936696422425988169736) (lf 14363033752) (lf 14363033752)) (lf 17114833137)) (node (node (lf 10625756950164884652056) (lf 117660831105096) (lf 10625756950164884652056) (lf 10625756950164884652056)) (node (lf 139101174472891) (lf 1080966173204283450) (lf 139101174472891) (lf 139101174472891)) (node (lf 16040911075) (lf 8707754992490189996044) (lf 16040911075) (lf 16040911075)) (lf 3522857)))) (node (node (node (node (lf 1597573) (lf 3440955) (lf 1597573) (lf 1597573)) (node (lf 8264866511433774596240) (lf 1080987068958376032) (lf 8264866511433774596240) (lf 8264866511433774596240)) (node (lf 9298023808193998979228) (lf 720650710592782344) (lf 9298023808193998979228) (lf 9298023808193998979228)) (node (lf 8255283307) (lf 7305757407988951777294) (lf 8255283307) (lf 8255283307))) (node (node (lf 95118293082253) (lf 3391859) (lf 95118293082253) (lf 95118293082253)) (node (lf 11068532865974057410572) (lf 102264246042682) (lf 11068532865974057410572) (lf 11068532865974057410572)) (node (lf 11953940565910645915652) (lf 882803943590625306) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 1657386792661942320) (lf 107763951239216) (lf 1657386792661942320) (lf 1657386792661942320))) (node (node (lf 5704687641) (lf 1144021517937393688) (lf 5704687641) (lf 5704687641)) (node (lf 11216124835161333661736) (lf 8412670146501176623132) (lf 11216124835161333661736) (lf 11216124835161333661736)) (node (lf 62128917192777) (lf 1062963873282097232) (lf 62128917192777) (lf 62128917192777)) (lf 2023655)) (node (node (lf 33537319477261) (lf 1144021519279570988) (lf 33537319477261) (lf 33537319477261)) (node (lf 8120639513) (lf 9371783751342576058408) (lf 8120639513) (lf 8120639513)) (node (lf 12913153246644708950046) (lf 7674728314962298044424) (lf 12913153246644708950046) (lf 12913153246644708950046)) (lf 3514795))) (node (node (node (lf 13221601413) (lf 3162439) (lf 13221601413) (lf 13221601413)) (node (lf 125356406571140) (lf 711652313672171544) (lf 125356406571140) (lf 125356406571140)) (node (lf 12819325103) (lf 1112503466297262088) (lf 12819325103) (lf 12819325103)) (node (lf 62129722662957) (lf 8781370839695903424538) (lf 62129722662957) (lf 62129722662957))) (node (node (lf 113811198713999) (lf 3416479) (lf 113811198713999) (lf 113811198713999)) (node (lf 130304007577741) (lf 138548129792120) (lf 130304007577741) (lf 130304007577741)) (node (lf 44535120453701) (lf 10737836064) (lf 44535120453701) (lf 44535120453701)) (node (lf 1974481) (lf 129754989428796) (lf 1974481) (lf 1974481))) (node (node (lf 10671546515) (lf 1144021518205829148) (lf 10671546515) (lf 10671546515)) (node (lf 8855301943827497320592) (lf 1035913684256079900) (lf 8855301943827497320592) (lf 8855301943827497320592)) (node (lf 14295916691) (lf 5903588682303826657288) (lf 14295916691) (lf 14295916691)) (lf 17114816699)) (node (node (lf 2214846479) (lf 954870335466537012) (lf 2214846479) (lf 2214846479)) (node (lf 12819325083) (lf 9371729710346070769708) (lf 12819325083) (lf 12819325083)) (node (lf 1053968771944571074) (lf 8707502790911056789516) (lf 1053968771944571074) (lf 1053968771944571074)) (lf 3211535))) (node (node (node (lf 11208351879) (lf 3293521) (lf 11208351879) (lf 11208351879)) (node (lf 1333096279248805926) (lf 756691608480841758) (lf 1333096279248805926) (lf 1333096279248805926)) (node (lf 106115691421873) (lf 1112477078286237708) (lf 106115691421873) (lf 106115691421873)) (node (lf 1957999) (lf 129752707727386) (lf 1957999) (lf 1957999))) (node (node (lf 114910844559503) (lf 95667175841838) (lf 114910844559503) (lf 114910844559503)) (node (lf 12819243183) (lf 6346436651858344083484) (lf 12819243183) (lf 12819243183)) (node (lf 1925325) (lf 12617932860) (lf 1925325) (lf 1925325)) (node (lf 2007219) (lf 8781713137456840015942) (lf 2007219) (lf 2007219))) (node (node (lf 101715631349897) (lf 1144021518340046878) (lf 101715631349897) (lf 101715631349897)) (node (lf 466995) (lf 9371720695450234617886) (lf 466995) (lf 466995)) (node (lf 14430134471) (lf 78074452492296) (lf 14430134471) (lf 14430134471)) (lf 139104664527037)) (node (node (lf 1318945) (lf 1144021520219095098) (lf 1318945) (lf 1318945)) (node (lf 68723839311925) (lf 8855274920576303972398) (lf 68723839311925) (lf 68723839311925)) (node (lf 16443547845) (lf 96766418878476) (lf 16443547845) (lf 16443547845)) (lf 3178785))) (node (node (node (lf 92919001391241) (lf 3539303) (lf 92919001391241) (lf 92919001391241)) (node (lf 101716705222793) (lf 1080958478233501740) (lf 101716705222793) (lf 101716705222793)) (node (lf 1597507) (lf 16577036300) (lf 1597507) (lf 1597507)) (node (lf 140203907735727) (lf 8781532972581023940640) (lf 140203907735727) (lf 140203907735727))) (node (node (lf 7674638256168252833928) (lf 139647641436171) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 1450033) (lf 8855211860285916020764) (lf 1450033) (lf 1450033)) (node (lf 7449747535) (lf 936857579513495603) (lf 7449747535) (lf 7449747535)) (lf 8389566517)) (node (node (lf 102815008776339) (lf 107213658980392) (lf 102815008776339) (lf 102815008776339)) (node (lf 1564839) (lf 9371720700947792756776) (lf 1564839) (lf 1564839)) (node (lf 745555) (lf 87970057289736) (lf 745555) (lf 745555)) (lf 17114734785)) (node (node (lf 88521357631633) (lf 131954482479176) (lf 88521357631633) (lf 88521357631633)) (node (lf 103916399599773) (lf 1144016568390189114) (lf 103916399599773) (lf 103916399599773)) (node (lf 15503777959) (lf 8781587004781436207116) (lf 15503777959) (lf 15503777959)) (lf 3178801)))) (node (node (node (node (lf 106662426886276) (lf 3309885) (lf 106662426886276) (lf 106662426886276)) (node (lf 8265006124671490523280) (lf 1035953271707844708) (lf 8265006124671490523280) (lf 8265006124671490523280)) (node (lf 4362592287) (lf 792708309194244104) (lf 4362592287) (lf 4362592287)) (node (lf 15906726115) (lf 8781532962685419290638) (lf 15906726115) (lf 15906726115))) (node (node (lf 918820095555379332) (lf 3252619) (lf 918820095555379332) (lf 918820095555379332)) (node (lf 15906250925) (lf 1080969473349779520) (lf 15906250925) (lf 15906250925)) (node (lf 1026937276495052932) (lf 10335739930) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 132507192107217) (lf 108863462883376) (lf 132507192107217) (lf 132507192107217))) (node (node (lf 10182981059645553180690) (lf 878297595318222876) (lf 10182981059645553180690) (lf 10182981059645553180690)) (node (lf 97318524493969) (lf 8265105201110486532124) (lf 97318524493969) (lf 97318524493969)) (node (lf 1513271053890756686) (lf 15838576691) (lf 1513271053890756686) (lf 1513271053890756686)) (lf 206716307161144)) (node (node (lf 103914386186381) (lf 107214061240366) (lf 103914386186381) (lf 103914386186381)) (node (lf 12953526441) (lf 8486457129393218813992) (lf 12953526441) (lf 12953526441)) (node (lf 1843297) (lf 108860778528776) (lf 1843297) (lf 1843297)) (lf 3211529))) (node (node (node (lf 1543577607) (lf 3408201) (lf 1543577607) (lf 1543577607)) (node (lf 6912548903) (lf 1134990678645768216) (lf 6912548903) (lf 6912548903)) (node (lf 17114325167) (lf 16577003528) (lf 17114325167) (lf 17114325167)) (node (lf 13429734148749317144620) (lf 8707655920994969059354) (lf 13429734148749317144620) (lf 13429734148749317144620))) (node (node (lf 927837190414786694) (lf 3359103) (lf 927837190414786694) (lf 927837190414786694)) (node (lf 130304812884109) (lf 864774699392434200) (lf 130304812884109) (lf 130304812884109)) (node (lf 1477224663142154308) (lf 1062947929088426016) (lf 1477224663142154308) (lf 1477224663142154308)) (node (lf 1007733) (lf 8781541999571487998020) (lf 1007733) (lf 1007733))) (node (node (lf 14429642887) (lf 878300893987373086) (lf 14429642887) (lf 14429642887)) (node (lf 483379) (lf 9372026939125384740892) (lf 483379) (lf 483379)) (node (lf 8043744303020015894674) (lf 7305541231908302716936) (lf 8043744303020015894674) (lf 8043744303020015894674)) (lf 68727732019261)) (node (node (lf 88521357615255) (lf 1080971125033140276) (lf 88521357615255) (lf 88521357615255)) (node (lf 35738222026805) (lf 9371783753541599313964) (lf 35738222026805) (lf 35738222026805)) (node (lf 1603345246266892386) (lf 84671790792716) (lf 1603345246266892386) (lf 1603345246266892386)) (lf 3326223))) (node (node (node (lf 7305658333200028598407) (lf 3162463) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 1333096279248805896) (lf 1080950781652107294) (lf 1333096279248805896) (lf 1333096279248805896)) (node (lf 12953575585) (lf 1112485874379390988) (lf 12953575585) (lf 12953575585)) (node (lf 62129856897071) (lf 7674638256163890004000) (lf 62129856897071) (lf 62129856897071))) (node (node (lf 97317584773261) (lf 107215269789760) (lf 97317584773261) (lf 97317584773261)) (node (lf 131403519221927) (lf 7822176177757792567324) (lf 131403519221927) (lf 131403519221927)) (node (lf 1794243) (lf 891820490371940420) (lf 1794243) (lf 1794243)) (node (lf 2056403) (lf 130857722298476) (lf 2056403) (lf 2056403))) (node (node (lf 828750302635278472) (lf 878304193193394216) (lf 828750302635278472) (lf 828750302635278472)) (node (lf 417815) (lf 9298113863140357341214) (lf 417815) (lf 417815)) (node (lf 1108003719927611542) (lf 6493947543058389352456) (lf 1108003719927611542) (lf 1108003719927611542)) (lf 69827243663423)) (node (node (lf 35736342749209) (lf 1008913531800387648) (lf 35736342749209) (lf 35736342749209)) (node (lf 68723570810925) (lf 8412580087702768582708) (lf 68723570810925) (lf 68723570810925)) (node (lf 15906676933) (lf 103363488743436) (lf 15906676933) (lf 15906676933)) (lf 3359011))) (node (node (node (lf 756688309476966532) (lf 3309933) (lf 756688309476966532) (lf 756688309476966532)) (node (lf 12550791341) (lf 95667176276014) (lf 12550791341) (lf 12550791341)) (node (lf 811075) (lf 806229005224329230) (lf 811075) (lf 811075)) (node (lf 9372026984762366017710) (lf 8781541979780278698016) (lf 9372026984762366017710) (lf 9372026984762366017710))) (node (node (lf 1812127763) (lf 878296495538143256) (lf 1812127763) (lf 1812127763)) (node (lf 35737416622121) (lf 7895990175650529263644) (lf 35737416622121) (lf 35737416622121)) (node (lf 5302181903) (lf 13288128563) (lf 5302181903) (lf 5302181903)) (lf 16980549861)) (node (node (lf 981886983952629915) (lf 878300894926897196) (lf 981886983952629915) (lf 981886983952629915)) (node (lf 2023575) (lf 7822203205952626606120) (lf 2023575) (lf 2023575)) (node (lf 16846119067) (lf 7231916385199915925512) (lf 16846119067) (lf 16846119067)) (lf 16980385985)) (node (node (lf 106113677910161) (lf 1008922877850550356) (lf 106113677910161) (lf 106113677910161)) (node (lf 139101174472885) (lf 1135023662652391508) (lf 139101174472885) (lf 139101174472885)) (node (lf 16175128805) (lf 6493974567954688507918) (lf 16175128805) (lf 16175128805)) (lf 3375413))))) (node (node (node (node (node (lf 90119) (lf 3359031) (lf 90119) (lf 90119)) (node (lf 106113677893777) (lf 1144030866671910996) (lf 106113677893777) (lf 106113677893777)) (node (lf 139100905971885) (lf 1144046255204139120) (lf 139100905971885) (lf 139100905971885)) (node (lf 131956832239784) (lf 87970459942926) (lf 131956832239784) (lf 131956832239784))) (node (node (lf 221195) (lf 3309935) (lf 221195) (lf 221195)) (node (lf 15704998062) (lf 1080962876280012852) (lf 15704998062) (lf 15704998062)) (node (lf 1613893) (lf 891811142040076302) (lf 1613893) (lf 1613893)) (node (lf 1974385) (lf 130852622024736) (lf 1974385) (lf 1974385))) (node (node (lf 945853788618670227) (lf 107212584845336) (lf 945853788618670227) (lf 945853788618670227)) (node (lf 62126769446957) (lf 8264979100320919928860) (lf 62126769446957) (lf 62126769446957)) (node (lf 16040730831) (lf 1112518863621029958) (lf 16040730831) (lf 16040730831)) (lf 16443416757)) (node (node (lf 18143888236557) (lf 963877534184423468) (lf 18143888236557) (lf 18143888236557)) (node (lf 3825639449) (lf 9297969753449839362088) (lf 3825639449) (lf 3825639449)) (node (lf 6510272543) (lf 8781442887394336833544) (lf 6510272543) (lf 6510272543)) (lf 139654084690112))) (node (node (node (lf 106501) (lf 3506497) (lf 106501) (lf 106501)) (node (lf 15369412777) (lf 126456924405862) (lf 15369412777) (lf 15369412777)) (node (lf 4228243487) (lf 891787497708085256) (lf 4228243487) (lf 4228243487)) (node (lf 1958123) (lf 114358739402766) (lf 1958123) (lf 1958123))) (node (node (lf 25840603750407) (lf 3473785) (lf 25840603750407) (lf 25840603750407)) (node (lf 15906349229) (lf 1144031962760986710) (lf 15906349229) (lf 15906349229)) (node (lf 98531217785703672605851654) (lf 1112496870838009888) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 16175194289) (lf 130853695766576) (lf 16175194289) (lf 16175194289))) (node (node (lf 5838675991) (lf 954870333855924252) (lf 5838675991) (lf 5838675991)) (node (lf 106114751766673) (lf 1008892086491807772) (lf 106114751766673) (lf 106114751766673)) (node (lf 1080978823360118928) (lf 15973376110) (lf 1080978823360118928) (lf 1080978823360118928)) (lf 8389615675)) (node (node (lf 846764701413228684) (lf 1035935128356700206) (lf 846764701413228684) (lf 846764701413228684)) (node (lf 11584834534455804051482) (lf 9298167911833444024360) (lf 11584834534455804051482) (lf 11584834534455804051482)) (node (lf 1843361) (lf 8781587002582412951560) (lf 1843361) (lf 1843361)) (lf 3178765))) (node (node (node (lf 4764852231) (lf 3195211) (lf 4764852231) (lf 4764852231)) (node (lf 15503532199) (lf 85771571232796) (lf 15503532199) (lf 15503532199)) (node (lf 35738221944865) (lf 1071955126732570632) (lf 35738221944865) (lf 35738221944865)) (node (lf 139104127590573) (lf 7674737332057157451802) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 97316511015053) (lf 3539327) (lf 97316511015053) (lf 97316511015053)) (node (lf 61027123601455) (lf 7822131141761518780444) (lf 61027123601455) (lf 61027123601455)) (node (lf 876623) (lf 12013928496) (lf 876623) (lf 876623)) (node (lf 1007667) (lf 130855037943876) (lf 1007667) (lf 1007667))) (node (node (lf 3825475609) (lf 1008913529518686238) (lf 3825475609) (lf 3825475609)) (node (lf 1466515) (lf 8855193846986918133790) (lf 1466515) (lf 1466515)) (node (lf 14295916741) (lf 5682236760618164142088) (lf 14295916741) (lf 14295916741)) (lf 1711436585663037500)) (node (node (lf 87421577519247) (lf 107214866546746) (lf 87421577519247) (lf 87421577519247)) (node (lf 33539064504349) (lf 8855401020266358947884) (lf 33539064504349) (lf 33539064504349)) (node (lf 15369789637) (lf 7674566187574735667212) (lf 15369789637) (lf 15369789637)) (lf 3424537))) (node (node (node (lf 9740205143286557491204) (lf 3375461) (lf 9740205143286557491204) (lf 9740205143286557491204)) (node (lf 11342766217) (lf 810740301567524904) (lf 11342766217) (lf 11342766217)) (node (lf 12953559217) (lf 891789696731340812) (lf 12953559217) (lf 12953559217)) (node (lf 110621361578709332567834702) (lf 103364830920736) (lf 110621361578709332567834702) (lf 110621361578709332567834702))) (node (node (lf 114910844559497) (lf 125357412974692) (lf 114910844559497) (lf 114910844559497)) (node (lf 16040452263) (lf 9297915703657241051164) (lf 16040452263) (lf 16040452263)) (node (lf 15906513101) (lf 13153894451) (lf 15906513101) (lf 15906513101)) (lf 2007157)) (node (node (lf 85232590831888008332066826) (lf 954870334661230632) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 1564857) (lf 6420241649148895789096) (lf 1564857) (lf 1564857)) (node (lf 15034138836) (lf 8707556831907562078216) (lf 15034138836) (lf 15034138836)) (lf 17114718399)) (node (node (lf 53330676293661) (lf 1135014321366990912) (lf 53330676293661) (lf 53330676293661)) (node (lf 106115557187765) (lf 9371900854828492554298) (lf 106115557187765) (lf 106115557187765)) (node (lf 13208400242012121219110) (lf 8707745985290935238668) (lf 13208400242012121219110) (lf 13208400242012121219110)) (lf 3408169)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3522871) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 123705863905425) (lf 1135024766928781398) (lf 123705863905425) (lf 123705863905425)) (node (lf 9298023808194401697964) (lf 1112466082901360648) (lf 9298023808194401697964) (lf 9298023808194401697964)) (node (lf 16107995304) (lf 7674638246268285353998) (lf 16107995304) (lf 16107995304))) (node (node (lf 1206988891270258698) (lf 3457393) (lf 1206988891270258698) (lf 1206988891270258698)) (node (lf 59926672416781) (lf 1008908580776837178) (lf 59926672416781) (lf 59926672416781)) (node (lf 11953868501719538221060) (lf 16577052686) (lf 11953868501719538221060) (lf 11953868501719538221060)) (node (lf 62129722499121) (lf 8781496952580097933360) (lf 62129722499121) (lf 62129722499121))) (node (node (lf 5704491027) (lf 1080971123154092056) (lf 5704491027) (lf 5704491027)) (node (lf 11216124826914795126824) (lf 9371783744745506291740) (lf 11216124826914795126824) (lf 11216124826914795126824)) (node (lf 16040714383) (lf 13959618640) (lf 16040714383) (lf 16040714383)) (lf 974951)) (node (node (lf 33537051025421) (lf 1080971124496269356) (lf 33537051025421) (lf 33537051025421)) (node (lf 8120705081) (lf 8855274917277769089064) (lf 8120705081) (lf 8120705081)) (node (lf 6107619359) (lf 8707709954294892953608) (lf 6107619359) (lf 6107619359)) (lf 3227907))) (node (node (node (lf 1122437) (lf 3195205) (lf 1122437) (lf 1122437)) (node (lf 125356406571176) (lf 138551552344184) (lf 125356406571176) (lf 125356406571176)) (node (lf 12953575599) (lf 936823494652878856) (lf 12953575599) (lf 12953575599)) (node (lf 62129722712165) (lf 7305631313796454940698) (lf 62129722712165) (lf 62129722712165))) (node (node (lf 81605370723245044522893318) (lf 3219847) (lf 81605370723245044522893318) (lf 81605370723245044522893318)) (node (lf 15906250925) (lf 125353990226020) (lf 15906250925) (lf 15906250925)) (node (lf 1035941177349128326) (lf 936847139521822752) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 16175177905) (lf 8707755018878469062716) (lf 16175177905) (lf 16175177905))) (node (node (lf 10671562903) (lf 1080971123422527516) (lf 10671562903) (lf 10671562903)) (node (lf 7084346957107568115856) (lf 1026906485001322524) (lf 7084346957107568115856) (lf 7084346957107568115856)) (node (lf 5839167571) (lf 1112519965682810988) (lf 5839167571) (lf 5839167571)) (lf 8255266875)) (node (node (lf 18144022454287) (lf 878304193998700596) (lf 18144022454287) (lf 18144022454287)) (node (lf 12819341499) (lf 7822203208151649861676) (lf 12819341499) (lf 12819341499)) (node (lf 6778806307) (lf 5903597691702104670220) (lf 6778806307) (lf 6778806307)) (lf 3293453))) (node (node (node (lf 11208302727) (lf 3178833) (lf 11208302727) (lf 11208302727)) (node (lf 1384489) (lf 85771571626012) (lf 1384489) (lf 1384489)) (node (lf 11806208975238779502624) (lf 720652909616037900) (lf 11806208975238779502624) (lf 11806208975238779502624)) (node (lf 9298240007368015970476) (lf 114359544709146) (lf 9298240007368015970476) (lf 9298240007368015970476))) (node (node (lf 114908697059465) (lf 107212988088350) (lf 114908697059465) (lf 114908697059465)) (node (lf 11142328850567662002214) (lf 8855148809891132719132) (lf 11142328850567662002214) (lf 11142328850567662002214)) (node (lf 1695949) (lf 1112519961656279088) (lf 1695949) (lf 1695949)) (node (lf 2056437) (lf 8781587036667273412678) (lf 2056437) (lf 2056437))) (node (node (lf 88520954929289) (lf 1080971123556745246) (lf 88520954929289) (lf 88520954929289)) (node (lf 16443187381) (lf 7895981169550786134046) (lf 16443187381) (lf 16443187381)) (node (lf 5839151175) (lf 7231763262812585050120) (lf 5839151175) (lf 5839151175)) (lf 16980549869)) (node (node (lf 855771900802187414) (lf 1080971125435793466) (lf 855771900802187414) (lf 855771900802187414)) (node (lf 68723570860061) (lf 9298239971626505338924) (lf 68723570860061) (lf 68723570860061)) (node (lf 16443613413) (lf 7231916387398939181068) (lf 16443613413) (lf 16443613413)) (lf 3244315))) (node (node (node (lf 84122371432583) (lf 3408231) (lf 84122371432583) (lf 84122371432583)) (node (lf 12416524425) (lf 1134999474738790440) (lf 12416524425) (lf 12416524425)) (node (lf 12953526433) (lf 9395658764) (lf 12953526433) (lf 12953526433)) (node (lf 110621361578709332299202606) (lf 7674728328156437577760) (lf 110621361578709332299202606) (lf 110621361578709332299202606))) (node (node (lf 7674638247921714299016) (lf 131954482741360) (lf 7674638247921714299016) (lf 7674638247921714299016)) (node (lf 131403384938639) (lf 774704902646890524) (lf 131403384938639) (lf 131403384938639)) (node (lf 15906480269) (lf 1062957276212330564) (lf 15906480269) (lf 15906480269)) (lf 8121131061)) (node (node (lf 87421711769747) (lf 1080971124227833896) (lf 87421711769747) (lf 87421711769747)) (node (lf 1564851) (lf 8855211866882985787432) (lf 1564851) (lf 1564851)) (node (lf 15034138776) (lf 7231844327605877866504) (lf 15034138776) (lf 15034138776)) (lf 17114833121)) (node (node (lf 10625756967207516225564) (lf 123158389325896) (lf 10625756967207516225564) (lf 10625756967207516225564)) (node (lf 103916399665325) (lf 9298239979323086733370) (lf 103916399665325) (lf 103916399665325)) (node (lf 15504007367) (lf 8781541968785162420236) (lf 15504007367) (lf 15504007367)) (lf 3391789)))) (node (node (node (node (lf 1204359) (lf 3522875) (lf 1204359) (lf 1204359)) (node (lf 8265006124671624773784) (lf 123158389522528) (lf 8265006124671624773784) (lf 8265006124671624773784)) (node (lf 1564735) (lf 720650715156185096) (lf 1564735) (lf 1564735)) (node (lf 7449960547) (lf 103363622961166) (lf 7449960547) (lf 7449960547))) (node (node (lf 112710479126669) (lf 3424627) (lf 112710479126669) (lf 112710479126669)) (node (lf 1450157) (lf 1135009370343440442) (lf 1450157) (lf 1450157)) (node (lf 1026937276964839618) (lf 891811142845382682) (lf 1026937276964839618) (lf 1026937276964839618)) (node (lf 1657386792527724592) (lf 8707746005082144538672) (lf 1657386792527724592) (lf 1657386792527724592))) (node (node (lf 5704687645) (lf 878288799225069596) (lf 5704687645) (lf 5704687645)) (node (lf 97318524526761) (lf 8855392004271011168284) (lf 97318524526761) (lf 97318524526761)) (node (lf 12396716473473078771784) (lf 1062963869255565392) (lf 12396716473473078771784) (lf 12396716473473078771784)) (lf 2023639)) (node (node (lf 4093878285) (lf 878300895061114926) (lf 4093878285) (lf 4093878285)) (node (lf 12953526453) (lf 864783495485456424) (lf 12953526453) (lf 12953526453)) (node (lf 12913288357932333383710) (lf 107761266884616) (lf 12913288357932333383710) (lf 12913288357932333383710)) (lf 3547567))) (node (node (node (lf 1613957) (lf 3211591) (lf 1613957) (lf 1613957)) (node (lf 1368103) (lf 837753103238774808) (lf 1368103) (lf 1368103)) (node (lf 12819325087) (lf 9127223304) (lf 12819325087) (lf 12819325087)) (node (lf 68727060930605) (lf 7305703371390492999706) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 96217938911367) (lf 3441021) (lf 96217938911367) (lf 96217938911367)) (node (lf 12684992653) (lf 702645112806801432) (lf 12684992653) (lf 12684992653)) (node (lf 40136939708425) (lf 12013797408) (lf 40136939708425) (lf 40136939708425)) (node (lf 1974449) (lf 130854501072956) (lf 1974449) (lf 1974449))) (node (node (lf 14429642899) (lf 878294296917508126) (lf 14429642899) (lf 14429642899)) (node (lf 8855301943827497287824) (lf 9298194926834138529820) (lf 8855301943827497287824) (lf 8855301943827497287824)) (node (lf 14698602707) (lf 6493884492663606050824) (lf 14698602707) (lf 14698602707)) (lf 16846119099)) (node (node (lf 2080595991) (lf 1008913530995081268) (lf 2080595991) (lf 2080595991)) (node (lf 16845856923) (lf 7822257251347178405932) (lf 16845856923) (lf 16845856923)) (node (lf 1876069) (lf 8781289767206029213708) (lf 1876069) (lf 1876069)) (lf 3244303))) (node (node (node (lf 13355835527) (lf 3342673) (lf 13355835527) (lf 13355835527)) (node (lf 1333091880732508168) (lf 837756401773658142) (lf 1333091880732508168) (lf 1333091880732508168)) (node (lf 12953575613) (lf 792710503654096908) (lf 12953575613) (lf 12953575613)) (node (lf 69826572574827) (lf 130852219371546) (lf 69826572574827) (lf 69826572574827))) (node (node (lf 88520417976457) (lf 107214061830190) (lf 88520417976457) (lf 88520417976457)) (node (lf 11879702671) (lf 6641584557038233780252) (lf 11879702671) (lf 11879702671)) (node (lf 1695939) (lf 16577429564) (lf 1695939) (lf 1695939)) (node (lf 2056439) (lf 129756331606096) (lf 2056439) (lf 2056439))) (node (node (lf 10805780617) (lf 878296496611885096) (lf 10805780617) (lf 10805780617)) (node (lf 516153) (lf 9297942726354516951070) (lf 516153) (lf 516153)) (node (lf 14430134423) (lf 8707502788712033533960) (lf 14430134423) (lf 14430134423)) (lf 1139548161054703804)) (node (node (lf 18144022470681) (lf 107215269199936) (lf 18144022470681) (lf 18144022470681)) (node (lf 35738221912093) (lf 9297996778346138517550) (lf 35738221912093) (lf 35738221912093)) (node (lf 2007269) (lf 8707655913298387664908) (lf 2007269) (lf 2007269)) (lf 3211553))) (node (node (node (lf 6198790635083801870468) (lf 3178861) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 12416589993) (lf 94567664648236) (lf 12416589993) (lf 12416589993)) (node (lf 565315) (lf 1062947927746248716) (lf 565315) (lf 565315)) (node (lf 132507191861423) (lf 7674737335355692335136) (lf 132507191861423) (lf 132507191861423))) (node (node (lf 1204243) (lf 139651064135806) (lf 1204243) (lf 1204243)) (node (lf 26941189365801) (lf 774704905868115996) (lf 26941189365801) (lf 26941189365801)) (node (lf 5436465167) (lf 936857586157355078) (lf 5436465167) (lf 5436465167)) (lf 7852564565)) (node (node (lf 120409073901723) (lf 1135014319756378152) (lf 120409073901723) (lf 120409073901723)) (node (lf 1564823) (lf 6641611585233067819048) (lf 1564823) (lf 1564823)) (node (lf 1007707) (lf 8707583853505326350344) (lf 1007707) (lf 1007707)) (lf 17114603713)) (node (node (lf 106113677910173) (lf 13087211592) (lf 106113677910173) (lf 106113677910173)) (node (lf 139100906021021) (lf 9372080998813587701818) (lf 139100906021021) (lf 139100906021021)) (node (lf 131407143526599) (lf 129751768203276) (lf 131407143526599) (lf 131407143526599)) (lf 3211569)))) (node (node (node (node (lf 1089541) (lf 3350935) (lf 1089541) (lf 1089541)) (node (lf 1306097771362959395) (lf 1080989267981631588) (lf 1306097771362959395) (lf 1306097771362959395)) (node (lf 8523358271) (lf 1112485874110955528) (lf 8523358271) (lf 8523358271)) (node (lf 16846266603) (lf 7674737325460087685134) (lf 16846266603) (lf 16846266603))) (node (node (lf 918828891648401540) (lf 3375481) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 1548461) (lf 131951059927112) (lf 1548461) (lf 1548461)) (node (lf 1630279) (lf 16577151002) (lf 1630279) (lf 1630279)) (node (lf 1974511) (lf 8707755012281399296048) (lf 1974511) (lf 1974511))) (node (node (lf 10182981059645553131524) (lf 878300893853155356) (lf 10182981059645553131524) (lf 10182981059645553131524)) (node (lf 132503030849705) (lf 9371909845535072895004) (lf 132503030849705) (lf 132503030849705)) (node (lf 1513271053890756680) (lf 15839158380) (lf 1513271053890756680) (lf 1513271053890756680)) (lf 2056315)) (node (node (lf 103914654638221) (lf 954870335063883822) (lf 103914654638221) (lf 103914654638221)) (node (lf 12953526425) (lf 8855392010868080934952) (lf 12953526425) (lf 12953526425)) (node (lf 6510223393) (lf 8707754990291166740488) (lf 6510223393) (lf 6510223393)) (lf 3227913))) (node (node (node (lf 2617319431) (lf 3457353) (lf 2617319431) (lf 2617319431)) (node (lf 3154436131) (lf 711654512695427100) (lf 3154436131) (lf 3154436131)) (node (lf 17114325151) (lf 1062924286098300936) (lf 17114325151) (lf 17114325151)) (node (lf 13429788193594314407980) (lf 8781442897289941483546) (lf 13429788193594314407980) (lf 13429788193594314407980))) (node (node (lf 927837191354318991) (lf 3383707) (lf 927837191354318991) (lf 927837191354318991)) (node (lf 1433647) (lf 6198817663272125448220) (lf 1433647) (lf 1433647)) (node (lf 1477220814650114056) (lf 1071944680231256096) (lf 1477220814650114056) (lf 1477220814650114056)) (node (lf 958563) (lf 114362363281476) (lf 958563) (lf 958563))) (node (node (lf 7895918115861830975622) (lf 878304192522305566) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 417827) (lf 1134992876326813724) (lf 417827) (lf 417827)) (node (lf 1744981) (lf 7674476113383164837896) (lf 1744981) (lf 1744981)) (lf 1711436586065756268)) (node (node (lf 88521357615247) (lf 107214464286772) (lf 88521357615247) (lf 88521357615247)) (node (lf 35738222026797) (lf 8855392013067104190508) (lf 35738222026797) (lf 35738222026797)) (node (lf 1603340847750594628) (lf 6493974566855176880140) (lf 1603340847750594628) (lf 1603340847750594628)) (lf 3178773))) (node (node (node (lf 1122313) (lf 3211615) (lf 1122313) (lf 1122313)) (node (lf 11879653543) (lf 86871083253790) (lf 11879653543) (lf 11879653543)) (node (lf 106115557171377) (lf 846753699786547212) (lf 106115557171377) (lf 106115557171377)) (node (lf 69826572574767) (lf 96767761055776) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 114909770817677) (lf 13087408200) (lf 114909770817677) (lf 114909770817677)) (node (lf 105015240155279) (lf 8264898035527627112476) (lf 105015240155279) (lf 105015240155279)) (node (lf 1925315) (lf 891820486345408580) (lf 1925315) (lf 1925315)) (lf 2056371)) (node (node (lf 1269787) (lf 864783491727163403) (lf 1269787) (lf 1269787)) (node (lf 516135) (lf 9298194927933650157598) (lf 516135) (lf 516135)) (node (lf 15101255893) (lf 7231817306008113594376) (lf 15101255893) (lf 15101255893)) (lf 8523735103)) (node (node (lf 53328528793625) (lf 1026927930309902400) (lf 53328528793625) (lf 53328528793625)) (node (lf 68723570810909) (lf 1135006070466347060) (lf 68723570810909) (lf 68723570810909)) (node (lf 16443547845) (lf 8781496932788888633356) (lf 16443547845) (lf 16443547845)) (lf 3391779))) (node (node (node (lf 756688309946753158) (lf 3342701) (lf 756688309946753158) (lf 756688309946753158)) (node (lf 12483674284) (lf 1135002773273673774) (lf 12483674284) (lf 12483674284)) (node (lf 1614019) (lf 806232303759261710) (lf 1614019) (lf 1614019)) (node (lf 8855513644349823500462) (lf 114359947362336) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 5570256915) (lf 878297595049787416) (lf 5570256915) (lf 5570256915)) (node (lf 62125695688745) (lf 8264925057125391384604) (lf 62125695688745) (lf 62125695688745)) (node (lf 909391) (lf 13289021510) (lf 909391) (lf 909391)) (lf 16980549845)) (node (node (lf 981886983818403986) (lf 878304193461829676) (lf 981886983818403986) (lf 981886983818403986)) (node (lf 9076653869361316282518) (lf 9297942731852075089960) (lf 9076653869361316282518) (lf 9076653869361316282518)) (node (lf 6510305367) (lf 7305703361494888349704) (lf 6510305367) (lf 6510305367)) (lf 16175079617)) (node (node (lf 123705863954577) (lf 1026937276360065108) (lf 123705863954577) (lf 123705863954577)) (node (lf 106115557073053) (lf 1144030862041350228) (lf 106115557073053) (lf 106115557073053)) (node (lf 15504023721) (lf 6936696425724523053070) (lf 15504023721) (lf 15504023721)) (lf 3391797))))) (node (node (node (node (node (lf 155655) (lf 3408183) (lf 155655) (lf 155655)) (node (lf 123705863938193) (lf 1008923977362178134) (lf 123705863938193) (lf 123705863938193)) (node (lf 139100905971869) (lf 9372081028500401651824) (lf 139100905971869) (lf 139100905971869)) (node (lf 131956832239784) (lf 8707583856803861233678) (lf 131956832239784) (lf 131956832239784))) (node (node (lf 1155085) (lf 3342703) (lf 1155085) (lf 1155085)) (node (lf 1417261) (lf 98965711159348) (lf 1417261) (lf 1417261)) (node (lf 55531042054213) (lf 936847138313863182) (lf 55531042054213) (lf 55531042054213)) (node (lf 62129856946257) (lf 8781713116566119088160) (lf 62129856946257) (lf 62129856946257))) (node (node (lf 1946361875) (lf 954870333587488792) (lf 1946361875) (lf 1946361875)) (node (lf 62126769446953) (lf 8855274910680699322396) (lf 62126769446953) (lf 62126769446953)) (node (lf 14027448463) (lf 1071965574978715718) (lf 14027448463) (lf 14027448463)) (lf 1135041811574325428)) (node (node (lf 33537319477275) (lf 1008913530458210348) (lf 33537319477275) (lf 33537319477275)) (node (lf 8120639541) (lf 9371756729744811786280) (lf 8120639541) (lf 8120639541)) (node (lf 6510207007) (lf 7231970428395444469768) (lf 6510207007) (lf 6510207007)) (lf 138554573062336))) (node (node (node (lf 4630618117) (lf 3522881) (lf 4630618117) (lf 4630618117)) (node (lf 15369412781) (lf 1135033563021803622) (lf 15369412781) (lf 15369412781)) (node (lf 8523341871) (lf 891811141637423112) (lf 8523341871) (lf 8523341871)) (node (lf 1925347) (lf 129751902421006) (lf 1925347) (lf 1925347))) (node (node (lf 9961593097067773902854) (lf 3506553) (lf 9961593097067773902854) (lf 9961593097067773902854)) (node (lf 15906218125) (lf 1080987065535823968) (lf 15906218125) (lf 15906218125)) (node (lf 98531217821735768159698950) (lf 891811143248035872) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 132507191877809) (lf 7305793462074738245692) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 2080563219) (lf 963877533110681628) (lf 2080563219) (lf 2080563219)) (node (lf 106114751733905) (lf 9298167905236374257692) (lf 106114751733905) (lf 106114751733905)) (node (lf 8855446076609906966672) (lf 15972884590) (lf 8855446076609906966672) (lf 8855446076609906966672)) (lf 8523833451)) (node (node (lf 103364630364300) (lf 1080971124630487086) (lf 103364630364300) (lf 103364630364300)) (node (lf 11585104751533025091634) (lf 1134999473396580392) (lf 11585104751533025091634) (lf 11585104751533025091634)) (node (lf 15101206689) (lf 129751499767816) (lf 15101206689) (lf 15101206689)) (lf 3195149))) (node (node (node (lf 4765048839) (lf 3260747) (lf 4765048839) (lf 4765048839)) (node (lf 11745419399) (lf 954848892573876252) (lf 11745419399) (lf 11745419399)) (node (lf 35737953509409) (lf 1112519958971924488) (lf 35737953509409) (lf 35737953509409)) (node (lf 9298240007368016167116) (lf 108861986488346) (lf 9298240007368016167116) (lf 9298240007368016167116))) (node (node (lf 114908697059469) (lf 107214463729675) (lf 114908697059469) (lf 114908697059469)) (node (lf 61026184060943) (lf 7895918118056491204636) (lf 61026184060943) (lf 61026184060943)) (node (lf 647179) (lf 11812134960) (lf 647179) (lf 647179)) (node (lf 811091) (lf 8781713136357328388164) (lf 811091) (lf 811091))) (node (node (lf 3825410057) (lf 1026927928028200990) (lf 3825410057) (lf 3825410057)) (node (lf 1482805) (lf 756691606870229022) (lf 1482805) (lf 1482805)) (node (lf 16443416773) (lf 5903597689503081414664) (lf 16443416773) (lf 16443416773)) (lf 16980599021)) (node (node (lf 105014032031887) (lf 954870335869190202) (lf 105014032031887) (lf 105014032031887)) (node (lf 68723570860085) (lf 9371909854331165917228) (lf 68723570860085) (lf 68723570860085)) (node (lf 1876195) (lf 87970325725196) (lf 1876195) (lf 1876195)) (lf 3490073))) (node (node (node (lf 9740205152082650513412) (lf 3391845) (lf 9740205152082650513412) (lf 9740205152082650513412)) (node (lf 12416589993) (lf 837761899331797032) (lf 12416589993) (lf 12416589993)) (node (lf 12953559201) (lf 891811141905858572) (lf 12953559201) (lf 12953559201)) (node (lf 110621361578709332567834670) (lf 8707709967489032486944) (lf 110621361578709332567834670) (lf 110621361578709332567834670))) (node (node (lf 114910844690577) (lf 126456924602470) (lf 114910844690577) (lf 114910844690577)) (node (lf 12819226767) (lf 9371702679952213475356) (lf 12819226767) (lf 12819226767)) (node (lf 14027432077) (lf 13154803780) (lf 14027432077) (lf 14027432077)) (lf 8389599349)) (node (node (lf 85232590957989897477251082) (lf 963877533915988008) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 1515687) (lf 6862963506918730334248) (lf 1515687) (lf 1515687)) (node (lf 123159665344664) (lf 8781343808202534502408) (lf 123159665344664) (lf 123159665344664)) (lf 140204578824383)) (node (node (lf 53330676293657) (lf 1144021520621748288) (lf 53330676293657) (lf 53330676293657)) (node (lf 106115557187757) (lf 1035930176930496570) (lf 106115557187757) (lf 106115557187757)) (node (lf 13208400238163494748198) (lf 8781532961585907662860) (lf 13208400238163494748198) (lf 13208400238163494748198)) (lf 3424553)))) (node (node (node (node (lf 1106053) (lf 3359035) (lf 1106053) (lf 1106053)) (node (lf 123708011454617) (lf 1026943873429831776) (lf 123708011454617) (lf 123708011454617)) (node (lf 9298023808194401697948) (lf 806222407751811080) (lf 9298023808194401697948) (lf 9298023808194401697948)) (node (lf 1925227) (lf 96766553096206) (lf 1925227) (lf 1925227))) (node (node (lf 9887652997285959254020) (lf 3482023) (lf 9887652997285959254020) (lf 9887652997285959254020)) (node (lf 59927477723149) (lf 1035930178541109306) (lf 59927477723149) (lf 59927477723149)) (node (lf 11953940559313576148996) (lf 1062947927880466446) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 1657386792662171728) (lf 7305793455477668479024) (lf 1657386792662171728) (lf 1657386792662171728))) (node (node (lf 3557007385) (lf 107212585238552) (lf 3557007385) (lf 3557007385)) (node (lf 11216124835161333678124) (lf 1080949679992668188) (lf 11216124835161333678124) (lf 11216124835161333678124)) (node (lf 1712209) (lf 16577593424) (lf 1712209) (lf 1712209)) (lf 974935)) (node (node (lf 2214830093) (lf 107213927415852) (lf 2214830093) (lf 2214830093)) (node (lf 3825541145) (lf 837761897721184296) (lf 3825541145) (lf 3825541145)) (node (lf 8523571231) (lf 8781496930589865377800) (lf 8523571231) (lf 8523571231)) (lf 3252619))) (node (node (node (lf 13221568645) (lf 3227973) (lf 13221568645) (lf 13221568645)) (node (lf 125355869667460) (lf 139651063988344) (lf 125355869667460) (lf 125355869667460)) (node (lf 12953575583) (lf 936847137911209992) (lf 12953575583) (lf 12953575583)) (node (lf 59930565189677) (lf 7674566195271317061658) (lf 59930565189677) (lf 59930565189677))) (node (node (lf 96216999387271) (lf 3375485) (lf 96216999387271) (lf 96216999387271)) (node (lf 103915728511117) (lf 1135032460087623780) (lf 103915728511117) (lf 103915728511117)) (node (lf 1035945575395639430) (lf 936836691409895456) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 16175177905) (lf 8781541995173441486908) (lf 16175177905) (lf 16175177905))) (node (node (lf 10268893319) (lf 107212853674012) (lf 10268893319) (lf 10268893319)) (node (lf 8855301943827497320616) (lf 9298185919634883772444) (lf 8855301943827497320616) (lf 8855301943827497320616)) (node (lf 6107603027) (lf 5239505895649074839560) (lf 6107603027) (lf 6107603027)) (lf 17114833147)) (node (node (lf 2214846491) (lf 878307492533633076) (lf 2214846491) (lf 2214846491)) (node (lf 12685107355) (lf 7895990184446622285868) (lf 12685107355) (lf 12685107355)) (node (lf 6913024035) (lf 7305550241306580729868) (lf 6913024035) (lf 6913024035)) (lf 3326221))) (node (node (node (lf 13355786375) (lf 3211601) (lf 13355786375) (lf 13355786375)) (node (lf 26940786663433) (lf 1134992877669023772) (lf 26940786663433) (lf 26940786663433)) (node (lf 11806208975238511067168) (lf 806232303625043980) (lf 11806208975238511067168) (lf 11806208975238511067168)) (node (lf 9298226494919463764140) (lf 8707800036183045177370) (lf 9298226494919463764140) (lf 9298226494919463764140))) (node (node (lf 97317584773263) (lf 107213659177000) (lf 97317584773263) (lf 97317584773263)) (node (lf 11142328850567662002190) (lf 711654511084814364) (lf 11142328850567662002190) (lf 11142328850567662002190)) (node (lf 1679555) (lf 882808893070671932) (lf 1679555) (lf 1679555)) (node (lf 2007267) (lf 129755660517446) (lf 2007267) (lf 2007267))) (node (node (lf 10805780631) (lf 107212987891742) (lf 10805780631) (lf 10805780631)) (node (lf 16443220149) (lf 8264916051025648255006) (lf 16443220149) (lf 16443220149)) (node (lf 5839052823) (lf 7305550239107557474312) (lf 5839052823) (lf 5839052823)) (lf 16980549821)) (node (node (lf 855771900802187406) (lf 107214866939962) (lf 855771900802187406) (lf 855771900802187406)) (node (lf 35738221977645) (lf 9372026947921477763116) (lf 35738221977645) (lf 35738221977645)) (node (lf 15906676933) (lf 7305703363693911605260) (lf 15906676933) (lf 15906676933)) (lf 3277083))) (node (node (node (lf 84122371432581) (lf 3424615) (lf 84122371432581) (lf 84122371432581)) (node (lf 1515689) (lf 810742500590780460) (lf 1515689) (lf 1515689)) (node (lf 12953460897) (lf 12013633548) (lf 12953460897) (lf 12953460897)) (node (lf 140203907735783) (lf 107762877497376) (lf 140203907735783) (lf 140203907735783))) (node (node (lf 7674638256168252850316) (lf 13087408248) (lf 7674638256168252850316) (lf 7674638256168252850316)) (node (lf 131404458745999) (lf 7822194192156302082076) (lf 131404458745999) (lf 131404458745999)) (node (lf 5436465223) (lf 1071964475467087940) (lf 5436465223) (lf 5436465223)) (lf 8389566565)) (node (node (lf 102815008792731) (lf 92367030124555) (lf 102815008792731) (lf 102815008792731)) (node (lf 1466535) (lf 774711502937882664) (lf 1466535) (lf 1466535)) (node (lf 15034122392) (lf 7305631303900850290696) (lf 15034122392) (lf 15034122392)) (lf 17114833089)) (node (node (lf 10625756967207516225560) (lf 125357412614216) (lf 10625756967207516225560) (lf 10625756967207516225560)) (node (lf 103916399665309) (lf 9372026955618059157562) (lf 103916399665309) (lf 103916399665309)) (node (lf 16040911047) (lf 114358605185036) (lf 16040911047) (lf 16040911047)) (lf 3457325)))) (node (node (node (node (lf 1597575) (lf 3195197) (lf 1597575) (lf 1597575)) (node (lf 8265006124671624773776) (lf 1135030264486920288) (lf 8265006124671624773776) (lf 8265006124671624773776)) (node (lf 4362592315) (lf 792708304630841352) (lf 4362592315) (lf 4362592315)) (node (lf 8255299691) (lf 7305793436785970806798) (lf 8255299691) (lf 8255299691))) (node (node (lf 112711552966797) (lf 3473779) (lf 112711552966797) (lf 112711552966797)) (node (lf 12685025453) (lf 1144016569598197818) (lf 12685025453) (lf 12685025453)) (node (lf 954875284410613892) (lf 10335182874) (lf 954875284410613892) (lf 954875284410613892)) (node (lf 16175194349) (lf 8781532981377116962864) (lf 16175194349) (lf 16175194349))) (node (node (lf 10182836931263069306884) (lf 878294296783290396) (lf 10182836931263069306884) (lf 10182836931263069306884)) (node (lf 106114751783085) (lf 954848890963263516) (lf 106114751783085) (lf 106114751783085)) (node (lf 1513262256791076936) (lf 1071971072536854608) (lf 1513262256791076936) (lf 1513262256791076936)) (lf 206716307161204)) (node (node (lf 88521223397517) (lf 878304193596047406) (lf 88521223397517) (lf 88521223397517)) (node (lf 12416622761) (lf 9298023796645367906344) (lf 12416622761) (lf 12416622761)) (node (lf 12913288357932064948254) (lf 8781532959386884407304) (lf 12913288357932064948254) (lf 12913288357932064948254)) (lf 3383707))) (node (node (node (lf 1105927) (lf 3227975) (lf 1105927) (lf 1105927)) (node (lf 2751782947) (lf 83572547977240) (lf 2751782947) (lf 2751782947)) (node (lf 17114325179) (lf 12013600776) (lf 17114325179) (lf 17114325179)) (node (lf 68726792429613) (lf 7674638252865355120666) (lf 68726792429613) (lf 68726792429613))) (node (node (lf 783713206245908614) (lf 3473789) (lf 783713206245908614) (lf 783713206245908614)) (node (lf 15906349229) (lf 8855211858086892765208) (lf 15906349229) (lf 15906349229)) (node (lf 44535120453641) (lf 10738393120) (lf 44535120453641) (lf 44535120453641)) (node (lf 16174948529) (lf 7674737355146901635140) (lf 16174948529) (lf 16174948529))) (node (node (lf 10671546503) (lf 878296495940796446) (lf 10671546503) (lf 10671546503)) (node (lf 8855301943827363070096) (lf 1080949680529866780) (lf 8855301943827363070096) (lf 8855301943827363070096)) (node (lf 14430134419) (lf 6936606350433440595976) (lf 14430134419) (lf 14430134419)) (lf 9372081034554964132026)) (node (node (lf 2080595983) (lf 1026927929504596020) (lf 2080595983) (lf 2080595983)) (node (lf 9224227824150620029082) (lf 8855274919476792344620) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 59930162520133) (lf 6493947545257412608012) (lf 59930162520133) (lf 59930162520133)) (lf 3260687))) (node (node (node (lf 13355901063) (lf 3391829) (lf 13355901063) (lf 13355901063)) (node (lf 1333096278779019272) (lf 963857191340261406) (lf 1333096278779019272) (lf 1333096278779019272)) (node (lf 106115691323553) (lf 806241099718197260) (lf 106115691323553) (lf 106115691323553)) (node (lf 62129856929839) (lf 7231916398394055458848) (lf 62129856929839) (lf 62129856929839))) (node (node (lf 97316510998665) (lf 107214464483380) (lf 97316510998665) (lf 97316510998665)) (node (lf 16040468655) (lf 6862945485923151052828) (lf 16040468655) (lf 16040468655)) (node (lf 1794255) (lf 1071960077420576828) (lf 1794255) (lf 1794255)) (node (lf 2023635) (lf 130855843250256) (lf 2023635) (lf 2023635))) (node (node (lf 12416458905) (lf 878297596123529256) (lf 12416458905) (lf 12416458905)) (node (lf 466983) (lf 8855301933377975222302) (lf 466983) (lf 466983)) (node (lf 14430036119) (lf 8781289765007005958152) (lf 14430036119) (lf 14430036119)) (lf 2089087)) (node (node (lf 35736342749213) (lf 954870336271843392) (lf 35736342749213) (lf 35736342749213)) (node (lf 68723839311917) (lf 9372080992216517935150) (lf 68723839311917) (lf 68723839311917)) (node (lf 1876165) (lf 8781442889593360089100) (lf 1876165) (lf 1876165)) (lf 3277089))) (node (node (node (lf 684626317392527492) (lf 3195245) (lf 684626317392527492) (lf 684626317392527492)) (node (lf 11879653513) (lf 837765197866680366) (lf 11879653513) (lf 11879653513)) (node (lf 581699) (lf 1112518859728715788) (lf 581699) (lf 581699)) (node (lf 140203773452463) (lf 108862389141536) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 221203) (lf 878287699444989976) (lf 221203) (lf 221203)) (node (lf 35737416622125) (lf 9297933718055750565916) (lf 35737416622125) (lf 35737416622125)) (node (lf 647239) (lf 936857582130823238) (lf 647239) (lf 647239)) (lf 7852564533)) (node (node (lf 837756402579759250) (lf 1144021519011135528) (lf 837756402579759250) (lf 837756402579759250)) (node (lf 2023615) (lf 6862972514117985091624) (lf 2023615) (lf 2023615)) (node (lf 745499) (lf 8781370829800298774536) (lf 745499) (lf 745499)) (lf 16980517089)) (node (node (lf 88521357598865) (lf 138551552344136) (lf 88521357598865) (lf 88521357598865)) (node (lf 106115557138605) (lf 1135039055815114824) (lf 106115557138605) (lf 106115557138605)) (node (lf 131407143297191) (lf 130851279847436) (lf 131407143297191) (lf 131407143297191)) (lf 3309873)))) (node (node (node (node (lf 872488965) (lf 3375425) (lf 872488965) (lf 872488965)) (node (lf 12148121769) (lf 125357412778084) (lf 12148121769) (lf 12148121769)) (node (lf 4228341807) (lf 846751500763291656) (lf 4228341807) (lf 4228341807)) (node (lf 1941739) (lf 108861181181966) (lf 1941739) (lf 1941739))) (node (node (lf 918828892453732493) (lf 3408249) (lf 918828892453732493) (lf 918828892453732493)) (node (lf 1417357) (lf 138548129792072) (lf 1417357) (lf 1417357)) (node (lf 56630687899719) (lf 1062947928685772826) (lf 56630687899719) (lf 56630687899719)) (node (lf 16175194321) (lf 8781541988576371720240) (lf 16175194321) (lf 16175194321))) (node (node (lf 10182981059645553180676) (lf 878304192388087836) (lf 10182981059645553180676) (lf 10182981059645553180676)) (node (lf 106114751783057) (lf 8412724189696705167388) (lf 106114751783057) (lf 106114751783057)) (node (lf 123709085556881) (lf 15838666860) (lf 123709085556881) (lf 123709085556881)) (lf 8523849851)) (node (node (lf 846764701413228684) (lf 963877534318641198) (lf 846764701413228684) (lf 846764701413228684)) (node (lf 12416524441) (lf 954855488033030184) (lf 12416524441) (lf 12416524441)) (node (lf 193520556703776) (lf 8781541966586139164680) (lf 193520556703776) (lf 193520556703776)) (lf 3260681))) (node (node (node (lf 4764803079) (lf 3490121) (lf 4764803079) (lf 4764803079)) (node (lf 6912532515) (lf 774704907478728732) (lf 6912532515) (lf 6912532515)) (node (lf 9371810785588751483038) (lf 1062947927477813256) (lf 9371810785588751483038) (lf 9371810785588751483038)) (node (lf 13429788191944845590572) (lf 103364428267546) (lf 13429788191944845590572) (lf 13429788191944845590572))) (node (node (lf 927837191354310790) (lf 3408255) (lf 927837191354310790) (lf 927837191354310790)) (node (lf 26941189316623) (lf 6346391615862070296604) (lf 26941189316623) (lf 26941189316623)) (node (lf 1477224663142154248) (lf 882803945067020336) (lf 1477224663142154248) (lf 1477224663142154248)) (node (lf 958515) (lf 8707800059272789360708) (lf 958515) (lf 958515))) (node (node (lf 1253401) (lf 878307491057238046) (lf 1253401) (lf 1253401)) (node (lf 417811) (lf 1144000075715772444) (lf 417811) (lf 417811)) (node (lf 5704933445) (lf 76974940848136) (lf 5704933445) (lf 5704933445)) (lf 14020088513050675347516)) (node (node (lf 105014166282395) (lf 1135014320561684532) (lf 105014166282395) (lf 105014166282395)) (node (lf 35738222026781) (lf 954857687056285740) (lf 35738222026781) (lf 35738222026781)) (node (lf 1603345245797105732) (lf 6936696424625011425292) (lf 1603345245797105732) (lf 1603345245797105732)) (lf 3195157))) (node (node (node (lf 40134925950983) (lf 3318163) (lf 40134925950983) (lf 40134925950983)) (node (lf 1384615) (lf 1134993977180651550) (lf 1384615) (lf 1384615)) (node (lf 106115557171361) (lf 846775145632071692) (lf 106115557171361) (lf 106115557171361)) (node (lf 61030076833839) (lf 8707655924293503942688) (lf 61030076833839) (lf 61030076833839))) (node (node (lf 114910844559501) (lf 116561319952468) (lf 114910844559501) (lf 114910844559501)) (node (lf 131404458762415) (lf 8486258964412544385052) (lf 131404458762415) (lf 131404458762415)) (node (lf 1925339) (lf 1112497972765573188) (lf 1925339) (lf 1925339)) (lf 1859795)) (node (node (lf 32437673631771) (lf 864783491928686632) (lf 32437673631771) (lf 32437673631771)) (node (lf 516119) (lf 1080950780041494558) (lf 516119) (lf 516119)) (node (lf 14430150809) (lf 7305604282303086018568) (lf 14430150809) (lf 14430150809)) (lf 14093884496544902529086)) (node (node (lf 53330676293663) (lf 1035935129564659776) (lf 53330676293663) (lf 53330676293663)) (node (lf 95507501207548606221221916) (lf 1135009369000837178) (lf 95507501207548606221221916) (lf 95507501207548606221221916)) (node (lf 1892455) (lf 7305793435686459179020) (lf 1892455) (lf 1892455)) (lf 3457315))) (node (node (node (lf 756688309946753156) (lf 3162479) (lf 756688309946753156) (lf 756688309946753156)) (node (lf 15704899756) (lf 837768496401563700) (lf 15704899756) (lf 15704899756)) (node (lf 1630403) (lf 846775145766289422) (lf 1630403) (lf 1630403)) (node (lf 9372026984762365821102) (lf 8707800039481580060704) (lf 9372026984762365821102) (lf 9372026984762365821102))) (node (node (lf 10403111059) (lf 878300893584719896) (lf 10403111059) (lf 10403111059)) (node (lf 62126769446959) (lf 8855220867485170778140) (lf 62126769446959) (lf 62126769446959)) (node (lf 647183) (lf 13288529990) (lf 647183) (lf 647183)) (lf 16980549813)) (node (node (lf 981886983952621714) (lf 878307491996762156) (lf 981886983952621714) (lf 981886983952621714)) (node (lf 1515577) (lf 6862999535715749363752) (lf 1515577) (lf 1515577)) (node (lf 8523620443) (lf 7674638242969750470664) (lf 8523620443) (lf 8523620443)) (lf 139654890127584)) (node (node (lf 123708011454623) (lf 1080980471888609364) (lf 123708011454623) (lf 123708011454623)) (node (lf 139101174472877) (lf 9372081013107238862932) (lf 139101174472877) (lf 139101174472877)) (node (lf 16175128745) (lf 7231844330904412749838) (lf 16175128745) (lf 16175128745)) (lf 3424565))))))
set_option maxRecDepth 524288 in
private def p36657 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x21e431d50778056026a838c4b3004e41c428c5075803e41d23d1c81d0f4541d6838906ea0e7152c09f8566a0e3213c3d38088a0df12dc28c506d82aa01fe13b807d80fa003c03f506b8c4a0b5c13f5069807e3f3a78bc3610d923c5c403506784de0df2832c05305da02ea805c4f72015418e37d8754a0c307141be500189ee400282fc27906f920361b088291019417609f856e8f9722b43e5505b853e3f9282cc39b08e1415e31382849e4f15bc3068f270c054156306860b0b6217e2829c47d09c6125a828cddb1cca061471f504f8f361e9e45687a699ab334c66a837ca09b11f401a8498a097050c0324ef586863bd2824c5a70d4614a2823c5a70a5141167958312a0873cac187504185ce0df281fc76505de19fa1dbc343086a0eda81dd03b0326061c6dd503d85d63bca81dcdc7031a38c281cc95512fe0bec4bc503786860eda81ac7d703d11f263e4811911561ef2819c445061d40c631486e2a05f0a7c799502d853e0a0a437c8a310dd40ae3128280a05306546f747f9903a1fe2813c13f0231409629886e2956f024c55b489391261b22811c11303d140862da88778bbe18123dfc877115a213a035c8ad0f7d01a6035800100d1407e1ba8470a03b1acc290501b8d3e14823e0c89b0f81406601280291bbd21664518858a02b18a480a50178092033405c50158c4e1b8a809c7c911561f4a808c049018202ea807c2eb1fd54036024802b018201e23ecc81d0fb1402e2788ec8a01311140f6500788b61e1a802c1fb0f05400e23e802f0931400627884fd1d993ffe1d182829ffb1b3c36c87549fdf00c47f74ffb89061b8a7fcc6251fef0a7c13f4ff1832e3fc404d4817915a205a7facb9107762e127f9c39d08e13fc626881789fd300440be4f8389be0a1279bc29f1e6d220e0188fe89033031c79b452b8092033429547af91062062263c81d0f5d130e26384c31f053fbe14f80a09fdb1a743b0867e8faf220c3eb4feb8c4a19fa7f4c29f04553f9e05e80bf009203ca7f2c2eb1fc7189413f4fe18092030405c4fdf88fa13ac01985d709313f7602480c901713f6e31282849fb3007c0454fd789a60b8c13f4fd58d4219f27e9c0cf1fa30b8405d4fcf803e019a7e6c4670f051f3e44187ce9f9700bc03d4fc98e921d3c3714fc7809e12b27e2c29d045d3ef67de808a9f871a743c3445b88b611b41be4fc1899e3efe1a2801a9f7b3bfc31e4fbb85d219fa7dcc5ef09593ede09f81e700f63ed612683129f671e1c33987829f630bac05d47f790be1fda7bbc0271eed3ebe27680a09f5b0204012818f01113eae0e081c306f93b7611d8edc9f5300940478eff0c7521ee42f887a9f4f13ac0504fa5806a126a7d1c02f09353e8638f870b0cba1d7a7cfc34107320d427cec0650f631ec445587989097212c2654f9b905a213a7ccc02701163e5e28b8f958f5e207442a479d91361e727b1c39b00f522ee7b188ba9f271ecc7c8c8ad10ed3e3e7498f8d897236021d4c33b02be0ea27c5c33b07513e2640f8f87917a22ea7c2c577036e05927c1c0f702c93e067ba808a9eff1ecc416c8ad10593df603d80ec9ef705947bccf030f493dde044848d1eeb1ebc40e88309ee70de40e44f71906e226c3da4f6f8e1a3b72413c827105222e23ffc8a30ffd203e45e880e9edb170c3714f6b82aa01da0e7c709070e073a7b4c43b0cf93c4e12983611e261f8a401c2391ec11e563ca880290af22cc42b4f679b8637042598dc49ecb0d041fd83950dfe0d42402c3610e3220147b1c8bd11393d861c88f578e123d5a7afcf5504b11fa644787e89ebb208c450c8a311413d6e0a58f598f26229a7abc2590e323d563f4888f11493d4e1a0839506a13d461c8870906721bb40e7c71906921ff444f41cb83960dd40e74f4f83d61f563d388ad0fa922463ca88268f8b228c3e24871911e21c23cbc79711221b223fec8b30ff93d363cb880506c11f9e45187e690d722f4435488d911e22327a5c72f0dc53d260aa807a8f8f12cc61347938f261f1a7a3c3430e221ccc3714f3f8e1a16a479f4f45883e3d0e39283a786760e9a7a0c86b117a1f8a79fc49f0bcd3cf630f827e95b32b645c083c517113cee37e87549e7300cc04d4f3780623bf2235c46b08b20df279ac2b909da00c404e487990f220be44d882e9de300cc77844ad88fe12b2799c03309d60272798c2ab01393cbe1a281331ded3cb61868f2b8f4e22b43fa4f29817202ec03c8077027210e4793c39f1ded3c9616b867c8f1f022c3d4878f105e123a791c2a70c953c861638f1a9e3f141434f8524811702040454f1d8d56192a78dc08301513c6616a80ba9e2f22cc4494833915620ca78ac6890c753c4e45e88049e230af434283309e1f09a403c4f0d808a02a2785c27100f13c2628285249e0f1e94782c8ab0f6105360a6837c9e0722ac3e44f018f9622b43d94eff90f6217c3d64efd89ce0272295c507017514a629484cd0a553bee378874090c3218c4304ef9882e0cec1de83a69def1c4c122837c9deb10dc39983b69de7143405f4ef189d61262777c41b03be113a776c7110cee3bae12485f897b70e1c1c68bda9dd3156c098856e9dcf16a42dd4ee5812608040d44ee387020ce41e783489dc309d4131837c9dbf0e041dd84489dbb16a42f242218442006a38bc7090e2d2ae61c0838b1571) (ReplayFast.packedGroup 6 0x45de070807ea1f700b487d5175850e08ba8b9c2d104fd45c627f81b7015545be0248fb18a1a3ec27e9c50d1fa53dd67ba848ea2db1ecc3d3808aa2d7187430d86e2911f03dc0c4888e8bb308ac11785d906a145a625282bd0bbe19f28b3c4410625459630e861b02a5458e1758284a2c316d4247515f89fe43828aec24d00cd456e14d864aa2a713a48a950b78c32142434b90b6a2b317b430150a389fe428a8abc4ff214145562f685b2a2a7176c82651518d5a17448a7c26b0c1945362528f711e19452e150822ea2933f648278fcea28f055c10d5145850e022a8a1c1bd017d45062bc86e2a14f033c85382e120ca070c0e08fab1dc211a419a513f85d6427a89ec03f003e1e943d488330f3a20bc2529069091e123489dc5a90476179437a913990da216c2dd51378ab615a289ac18921ad41fe416879d20fe1232899c2a10c9544c6153809ca25f0a84885c271221544b627485cf200544ae30f829b220144a63d3808ea1f300bc87c51278e9a1b8a892c5a50f0d448e2d291218f0e447e3c2872f0ed1447621b87330ed13db62e68f6c908716ec434884290e3133426c864a86c321c41b0511b817201441be5119a06e1cc4356864ca1a31404868511781ee44563d987cb111d132e3e784caa20f1864883511385aa427a888c57710961f440b241538a8a151c371414d82a60532887c831098e0222886c7a50111442e01691098ba208ba883c6990c9544162199036a20704fc29e8118a20313a435690ff8b9e192a87ec0310556026287dc27100e943e60278076a1ef09bc1d050f58b4a15ba879c735076d04de1be8133026e006a878cf05014d43be3808548843b16dc10e50ed853241aa875c69d0cf943a62f784a8a1cf16d477850e58932125c871c5450e02171437150e1857a3c6a86fc04f00354376082801aa1b7157c25550d9a05a09fc15e83a31e363c040b45095a12a123a86bc0f702c943560aa807ca1a700c414f80989e7313ac79c50d180723c82867c5a50ad94336433886c9023204441050cb8a96129a864c50b00aa0af405f50c7857a425a462c815118943160dc880c915706dc45550c38bbe180a860c8850cd142fe00f8088a17b3b8419a50bb8c4a42e628490b78bde19f285ac039014d42ce1468fd8a1630b8405e50af851a40fa856c509095542ae2e390a98bd616ca853c0cf05c2143405e50a58072428e0db80a6a14300e478d509d8a1601547d84827904e1d02846c50b00aa02fa83ac7a7207d41be2f8824aa07f0094045501d8116000478d500f84e201ea10ec21d06c13fb61638f0c9f5306dc4478007014d3e1630882c70cd509ce02a882884c30984139837c9ef7142c02a80b89eef00e43d28f051e353ca6027847f21193c4e2bb88aa9dd3217c3a04edf843a210a76ec01f1e2522f60248f28916702047bb48b181023ea23c7c0270f1d22b638a8ee8915700947bd48a389de41d244dc4ef20dd073e37681ce91330a5484e48978a1a40fa44ac5a12039224e3118fec911f02147c2487f8e1a3b722f3c70d0bcd17a638685e88bcb1c342f2448d88ea1232248c4750921124e23a8492891711d4245448f88ea123a1d5c33b07550e9619d83a48e371c2438d47198e121c622a8c70f0aa11d7e385875e894f11dc253416b810a05aa0b1c08502c505a6042816882cf02140b344a188ee1282252c4770949059604281648157020c055434986720d22056c0830159029e04180a6894711dc2514863882e3b7a044c08101110236040808c811f020404748458a1a403a414c5091f711f7641487dc902b20a440a47eb90521faa40ec8a310891f8645187e08f2320743c847d1903a1f423ddc81d0f75202e456880a801b22b4006483f90c620fa10ec88f043921a644788688fdf223c3f7483d911e20f2433c8b311251e2e459878a90bf22cc458485b9166219a408c8b310211fb645987ec8fb722f43ed47f1917a1fc240dc85f10351e3644d878c906f226c41b48079156201a3c4c8ab0f112126455887e908f22ac42d46c991321b22422c8950d91210e44b86c88997211c265480b908a132a404c8490995201e42184ca86c3202c1b047e190120d823efc80706c108763ef821c8fb71f6c10e47dd8fc208723c5c7dd043900363c5800c8f231e44006478d8f1a00323c4c78900193c3627d80831e193e8e23e8fa29f43109c7d04fa588fa3e92258c47f096112a623f84a895730e3455c47698e221da229dc4810a75125e23e8496820b0d14082435186820d42775c7131dd517e638985f89dc71bdc77144af88fe12ba255c47f095516ce24185b2892b11f424a449b88fa126a24cc47d0931156e38a855aa0cb143483250178a0e405a84fc2a11e793bc623e8ef0a13b033c16a81bd017a426e26c827ea133033c02a850b1e313dee040818901ee3dec0475097852a09fa84ac82d0f35424e14a822ea1231ad43c2508f84d608ba846c02d0035422e0dd837ca1130b641be488590be2212843c295045942162e285d30dc5420e14a82d504fa09fc26c8629076e02f27e8c50d1fa1420615e8668a0ff0444032506d81c241b2054c045010611dc3cd87b3106a019403380a70152128c092842504723c4a83ec731050541ee025907a90ef093443b5075810241d283dc04d06f941e6308866a9e273f3c032838f1e253d067a0825290f3)) (q (ReplayFast.packedGroup 6 0x13b415d809ea64f1114189532589ce037c798532380560a8c77e53218326023a98fc7bf0c754a0e01184b9091947b680891ed25054c76013848c8c2716a430990cd1edd4c6e01f84a4a6330a3404553178b4214a2367c6cf0a914c562e88648a62716842b7531181ba3cda987c0e70a514c3636f86cf261a138c2a4530d8dbe1b3c2d884990a914c2e081853aa6133de404453078ea21922982c45d2607099c19b41ef871207ba83bc4e720ed45e602c9178a33b015c8ce530189d6125a97fc073073e056a97ecfa90f494bee342856f0aca04c4793860d06ca01cc0ad47d583e21f547d64e67832a063c733521fa43e019297cc8ad0ac94bde01f84b500c94bd612992f39eaa1c628a2c7a722893e5e7cb8088900b093c40252f1807213d485a87b125a54bbe0c287bca5db015428584aaa1d3142487452eb864e1832974c85b113d4b9e25c8516a5cb003c11852e38d6e1832970c4f30d16146296fc4fb24f928c65188a410226291a96ec4f50a2d4b6e0ca8088a5b31bac38c52d79dea19fa96ac023212a4b4a095c12f0256006a969c4b900460192968c02701154b3e27a8f1aa59b13c496252cb89ea3e7601c8f9d1e354b2634e860ca58f0b94174837ca15317148544fa99e063c1427f8fa8a58b1e9c4278518a4671a649194f599eb2052a8c4c02723114b0e2f7860aa58304d400d52bf805a08c295ec439257710d47ed48bf8e3e49343a0885f117d0246048802d01d94ae627a80aaa56f13d428c4af380521232578caf315e218c457b52b58dce1cfa8f2c6ed23c94ace392873ea563228444552af901e22ba956c0271f021232955c4ef0a314aa638987110cf14a9e01c8066a54b137c14152a380ae12b23c7c4750f1d4a862c28516a53f03dc8b8529d81ee062c8b8529b9e0a3c328b8d11522e14a666478f0d1a054a5e83d807aa52b0044007813ca5271e94045501b8a0a406a948c61109e6201a947c68d0a3543c601c90f10f494a3614686890c794a2e01580d500ed4a263f887e2a50f01142525285830a0a3404652718f4e3c149388088a50701dc03c82432391477e01591dea503141c291527f88c60cca93ec045094549ee15392798c3e0a0a93bcef51fb549d67ca851aa4e7007c01c90a1014e3f3c032842502460bd411c8edca4e30004053526f89a649b61d78282a4d700fc25152699f3612323dec0270111130e0a1818301ee04643de8f051e06130a8efc4ed23bd499e28690108ca31ba438b46498c92134c328526580c23d82931c12303ba052a930c1f70162074292fc4270ebd497617781c30179496e0278828a4b312cc28b525788ea12e43c752558c4a425a929c72b1f1549462159036a49f015428580baa49b1c7c3af4f599eb21c62925c731206e10cc84f52498dfa3cec2748548a48f107422552458836112a921c4e3200549062038f9e876f05bc1db523f883648f61c6871924773d7422552398b4a15a291bc68d113548d627a851924223c6a919c6190c9948c6355922f89ca1482914c0db013d1fb63d487a7105e48a4247429184a60a443f687e4a45b00d4847c5d7211d420e44c9082a413482444d522b887a1da2798c0311e6148a601f879b106a019403384a5244f0e3c8d548018fd22002911c253244616ea853c6a1214d489626f864aa447216c3f252218e323d74224504b8042412a90fd20d0a2d48760ab814f06f9486e8788798a4331e343d4521788de086a90ac46f066d484e878884ca4231eec42a520f900e2132906c7a310a9482e01f9185803e4612904c83710a1481e2cd8568a40b3e54045511181ee4442901c8510a291fce78287f2a40313fc0d980aaa3ff005403d51fd81ae43f28b1c02309f612d485a8f7f9efe123a860c62522c5202686088088997132c0b451fb8e6240da8fcc5cf1de144c62769130a3ef093419851f58f46019a8f9c4d304fd47c602284fb014d47be2ab84aaa3db3f8421c9010a3d70b1c05551e9812609fa8f3c4dd205922f6285804f095a22f425551cf8056473a790c5011e4147961c38718a3c70304024802b00ed478642f873ea3bf035c8eec2b3013942c606290b0a3b719a48ecc8850f71130e01c84c2a3af06b485a51d589d63fba8e9c5d70461474601984eb239f035c79851cd89fa19a278ac6111e2946ee02491baa39704fc03d505f84ca417a8e4c15902a20df28e3c04900ee01e40ac815104ca41041be81c7016d422605c90890175471624389dca38703d41188347022d470604487a51e0646fe07b91b2a37b0bb4177837ca0830b8c820508988724222065c02d0092032c78751bb81963c628dcc79b0f4e42fa8dbc5d71f4946d61b281cca36706bc2bb8164a30b063c8c251b189ee12928d7c2ef1fcd46b6028805306f941860e39060a30b461404451ab84763d0443f51a99e0a465a809d01303d5469e8c791a583d6468e3eb87b6892b173c24a51a1805a467e03b807b04d203ba8cec05906f9466e3d28f05231f13fc8c744c3835a130c0535199a30e1eca8cbc04509f6463a8cac04509f606b40c280a71e0e02228c9c54b094e46462ef8608a31f06cc053518d828628c28c5c03900c946267ba8088a30f1e9c7d651858f521e74825518384fe0a0c121918188660bc28bfc5ef0c0d45f627682b9006202828bdc4ed01b60acc04f51798be612ba8b6d16d1e19) (q (ReplayFast.packedGroup 6 0x1e2e19e878a839f0ce40e75301870e4f1a7f8c0c31fe14a1e06d934ea4bb13ec943524b853a49b2854c0d92645189e31390a8a45b0a5491643f187e2492a929c42324a54906286925ca1631434858487990f2123a885c3f9275542ae30f932e8f8700cc98046218c4e16ca1acc6ff24810d4e31090aa85231364326414b8522442c0a582a50c3e009c23a8083067e0cf46618c350f8600e4a148cfb0f121e3469187990f6a1a5ca1080670ba24cbc12693430c910a4617986ad2216052c1dc862b004e11d40418353067e0d6419e8c3500721e243c687a50f321ed47ec941f19f60a44a10c0390972342427285030a42168c8c78cb2a83f009c1a98359096a0a461488066a82b3c040b5510b82960a9488547c3804e11d402284fb0f860af484f540d8a323e6e7cd848e8f87020c19f833d0f1a1ed478d414b99a2052c23a8083186a00e40ca92188d8b09dc35686bf8ba218320a5c6bf282a052c67d46bf99a211d40138083067e0cf402287890f4a4b6a1adc435025a07420a5c0a3281a50840a5835b009e009c043833f0672334496d81950f521f0408b813f23410d6e27a8cb3031e3eb43d287ab0f4e16740d98f050fae213c28d80ab03da1a1415e844105fe330c158941e829741b402e814b268a325a0a5c1d30c56009c1ad8353067e1b1435f833b0672334466192db032a0a243d687a910361f041f1811702961cf442f87c2a84350346845415911e06243e787ab0f795036281940d198650cc0718cb3031e3eb43d687a510363c14a0a8cd10c3e0a9427f81b31f5202aca108c96a867140c998540d81ca5032a18c42d05e150be3448668a85b09c403e542b8c2218cc334542981060cfc19e803921a21e343da54278b4603a2a12c0e51e1d50561449414a7870b5c9995219867e0cf401392190f793da67b48678a78300b49e15177a2ee1adc13b93c10a51115e0df8457042d508e0128088a8430af4999541f84ee0cbaa0ec4751165506e354864ca83300bc7d1855f00f5505e15e827e8f2313d423a8083067e0cf401c84b9004614643c888549f4f00cc7d3541586760ce40c9844507bd504e01f92d2a82313bc25b931a8a2b3e6c28a426184c201f2a07c297075a0b4c13e540d89ca1ac4292540ba39201ea7b5c04901923daaa04d34d06f9501e28184aaa80b2284409507781b241daa01c17909ae02e2a00c2bd21414ffe27e8808a7d713c49f553fd8072463a9fdc797115e1d027fdc4811ff546fe0c191bea7f303147e853f7807e412a98fd31f11354fd68b48798a7e713cc3438518a3ef0af48fb4f258c4a1a8479253f18bae4cb2784c6a71e114fbe27485cf093112562748494a7db00bc24b50f3905620c44178f050f46214478d806705fa14620bac17521e54fae2ce8516a4fb12d493e51f589fe029a8d3d1f5106123160d991a68d03108c39583a7118a1d7a33dc68109b219ea9f4c47f00b2006a9f3c0db1e694f960ca8d8aa4ab0b5c92a53e38e4a1d029eac1891be9414637793d4a07740ec82853e18e0a3e7a9efc2410cb63dba9eec3d70c6e1cfa9edc6e927b30e4438c53d787b60d229eac6370e4a0f2c39f53d387264b629e8c3910e354f3e4078f428ff7203c3fd53cd87124f2e3769220a7931b9c38c53c78dda0d229e2c12d03914f0e134822ea783083c19b53bf8e4a3e2a9dec4f521e343c485f53bb903e4ee67c3875ea76f1ff41a453b58e324ece3a093b190be227a9b2c50126c948f6373923ca373007c01c91b900cd4ebe2da91888fc3010402187e0a75b09c4074516989f645a23d7c7af0f554eae3828f52a7531d4432653a78f3a018a9d2c8e300353fc60de81971fe2026c00a84cd01713bf606c8efca747092417853a1873e0df29cfc0ab0fe60c3a933c2eb24cd4e760d6818501561ecc3d387cb0112000c0b1539b805a0d2c136822aa69300ac06a9348a7330c341c4830ea72f14c42ad539581164e4e1438fe4a723097c9c7c5f304954e361be9041075a09f29c5c05500354e261a5826f04554a060689280a70f0af47fc5385a1a20b1c9c053838316445e88b90a589fe42929c0c7f306194dfe018937d856a02829bdc8510f3a00fc25b904aa6f3167428e5357807e12dc9ab53778a1601547bd84ab0356152c2c945238b46148a9abd35711354dd68c3884ea6e718943415365a6ca3c6a9b8c04f00f14dbe1d9827ca6db134c141536b874640b29b4c4dd0035483e9078514a3e70a648f9521ba43601929b3c00f045d4d963dc88850cd54d8e27c931aa6c300b4849535f8a063f1a9aec5030a454d6e0e18ee0a6b313d401c851926af48340335355896e226c90690689dfb00ac77e5353858e4d46796808ca69f06741578098a69b03fc0dd8178a1b30a7c86c534b85464d260ce8098a68f0a7413f40e184d2038419b5345856e187c936534387e208b29a0c5b5045907f605f81fd01754cfe278851aa67b13c428c522589a2489299dc33b0842203299cc23b266f16a42f34fd58a1a0b847ea533589e61a1c28d5333875e0a02998c6ab09ca1492839c7a90f3a1e94419803f09f2019483984a2a65f0a84141532d89c64132995c4f30a31210e30886171085441e2e884ed0572441a8b4c0451e0a20cc8b48f1aa3e7031416a91f3013a003c84d80baa3e70b548f95329853213b488cc61f04fe0a0c1699118813f) (ReplayFast.packedGroup 6 0xb9ca054161a06609c40b084ef0d1a1fe423a94430052213c429884d105a2214419848f0b6a472c6e594738c1218442ef84a509421994002858b2521472e138802d009201ec6278ef320de4aec8e451af8c225142819c16109de1a34a21884d1066213c416806b04e200b402487f900f604fc81984ef0052123c2da86090462177c1a384a5000e045c0c88ddaa06713bca21884f105a00a4811c48f0b6a3f126dccef320de36e280cc12d06f90f7e579819120460f7a6dcc271005a012403d8029091e16d41188341257a4722632c3cd20110586a3b8dc300921fe463282eb02c131a6145903298cb51dc6e180490ff246bc0b0c1611bd92076a288db882c3319463492e110a621543ec87f7109e20b440b806b1f221844138802d0d1a121403d813f20322bcc29f8541091e16d42db92bf045e0d1c143829d0c7a376439d84450322207418781e907be045c40982c502c20eaa8d7d4771b861a340248ef303560f8c7f28287053a37642868271005a319c6e18049235e472c6dc4133826651caa4ec29d1fc9526e014848ea39721543ec88530fee11149938187049a472c0f454938c2221e2840d081211943260d590c8a91321341f1547788fe51b4a3b4c3398564234217843d0f0530ae21d842d0f051fe63fc948928c230ac61984b519f130ae25c84b3185551862859460a9131fe468787150e26012425784b3290231aa6f5c2b51d611fe63fc8d0b097212cc6f58c0b184e11fc02a80311f7d37ae6f5948118cd37ae23f946c8ff31fe46f59489292552668339462a92f3b2c25a8da2a92b07a42cd905ca9273b2425a8da0a9230d1c08e548f9afe12d474c5489a9025222a46c2ef05da4722a45d1c90add52266f58deea90f0994a42c5f10c1547b628691eca0cf097c833548381fe05fa8f6d1ed04e246ba6f5c4b309721fe46cd8deb290309c48064deb89661fe42428f671bd6373c34683e3109e1f2ca4091bf1b7152066e7868d07c621543ec859d0092520426c802d04e2492c03d8dd9027e11140c881f0a9030124016827100f604fc0a8815920823f9c0d581eb03223764a3ec3af28f30a7413e51af809200b403d8271009246bc952c2ed20dd46be0ac91c920c246ba3fcd47928ee4a943fc50dd80624372a3ac7cb237d1f260a191bf030603dc3e44dc5810a37122c9c1af0aee164a952c50b00aa3fa625685ed0956155c2a994749be702142bb884b0fa246fa6e8c2a3075e066c93792a51fd202826e2c57710111fe62858055095a17b42ef84ab04e603cc6e28df11ba237cc7bd924f0d12184409c82bd05ce41042a981cd09fa19a444088871f221fe4137947d050e0a2c758924b069618a4a3f822ca8fb18f4187873908821114758829d06961032a28c08528a151e62858055095a177c13984b928ee51e4a3e8d80a8eb015423f829f006251d400d904104de08bc2ea86e3020a18a4a40547d8972369c13980550a1612ac25685ed28fa177c2ab8d730c2213cc34683e310a6221433482bd28eb015423f829f006251d400d547d8d1a152c28580551aee155c2a984f10b3a0f8c427884d1f22211ca3e84c90c1e164c0d581af017e359c8209481853e00c4816826f076a08bca3fc5d50dc551f602a847f053e00c400d9475208209bc117822b0b6a0d2c31d828b1b1d51ee21a81cca8f303cc6a18d351a8234cc927868928e313cc30882bd28e151de02a850b0956154c2ab91ed095a17cc01682711e5201ec082815920c241047f3417380360bac7ed8fe702e64af40e65475a11a09f4a39c43502e607328f6c049018200ac8f654718cd24f5c1f1546f832607b2a36c049005a3efaa35ce7d237e393216ec2dd017a10bc19954698312063c71854678452006aa32c22d1eca0cdaa31c011045d45761a08232a11300dc8ae93668383033c02a8f7b03824222a30c7130e2a0154258535b837a05ea16cc2ad0d5a17441359421045a0d0416c5303832a399288dc4f309de367a16cc0cf10e24d6c16c82dd223611a62349302a6b7033c05d80bd066201449ad545f804e51769028518a2b7187c8ad545b89e613bc73d5459897212cc6b754578e2612c2148c4cd0521515627c926a9f373e6c9f5545389e251462bb8806a89f04fc1268068a89b0d1ca25c1432096001c08b54358d5a4c52133c2672869059e2bb81af02cd512630f82d50501511e30f82d5266551161a2834302f9510e2598518a88312cc955414b8542052aa1fc08f0f5e0f7a940c5a3250150f62d085209e3b17442728f1ca79b03349e6543b8e063e7a8a0c57b22814cfe0c48088829717440a551058506441413f43f184660fc43274cd18f4e213c1f1c59d267d052e354814b0c921ce4983833b0672009c6688cc30512022c3d6881b032a0f8a0a5d11302963222a1cd275011150de009822aa86b0d2c116451da6ea1472a19c4d50035446e7d5911aa8531c5409c837c881b10340b78412a8431c4c302541f831e46229eecee108d60cba9ebc84910994d069a0848ea79b141c99853c7804e12cc7cd92aaa75704b4844534f8dde4f729a1c3072799407627a901ca5ab12e496a48ab8aee22aa91fc6e7247d3e163448f84a2ef038c8bb527d89f649f2997c6ef27ad4b6e01492daa6471ba438c5321803e4c82261c0210985420e0679082a4c310e493047dd867a1f723edc33d0fb5)))) (q (q (ReplayFast.packedGroup 6 0x16d43468c5498ef0de40ad4c6598a23a0a40bc5b5102d317627891ae98b3134c7fb4c578d1a0a2c9934c55902e4d5a629c44518d2064486481e88daf00fc36b4c51a7d62074011884f105a123c2da88510f3a31360a1881700d13036277803f2636019c127816c903b35cc6d393eb00522072579c6110c79207642788530fee20b43e5848f0b6a29ec346881d1b1529ee6e891bf1ac523a62da875a903b0a2c9938817849a1d6e018829f045d184e085878887bf128c250804702db16a489c85e4816f05843fc80b728c230346298c7718b631ac91b803f02d902de0b080b71a6a36f43fc83df0a16373c01f852d82da4faa1efc161016e34d40118dbd1bea03cc3fc83df1bae1a1c27986110a32213c428882d0f3a123c2db8db709e61464429888518b2315405d82bd0cd219ac2ef852d095a373a296c02309e61464427882d091e4a0c37a88510f3a2134419935724d6504c2f1852d024a052412987e31e9a1d6c3cb43df816e36f40b08d3518b231546fa80f30ff2194c83282eb249e02ec7f38dcf006e0f7c9f584ef0046213c4268851105a20cc3ce9283091e4c6c93580670dea08ec296861287bf194c27783df0d0a4fac0118475109e2134416883318ae123c98d826f20410f7e277802308ea4d5c44d884f109a20b44198c57091e4c6c1bf91aa816f37d4346816101e61fe447480b7189a34cc6288dcb004613cc30892e1109e214c426882d110a20cc941848f0dea16dc1ef82bd0cd219ac40b881d0a1631946e148179bea23a405b8dcb0c2213cc3fc81611a664b8442988850d1a03cc1ef82bd0cd619a4427882d0046123c2db8055102e370a40ec8e9016e372c3fc81611a664b8442988851bea1a34279861101e60f7c15e86690bbe19ac427882d0046123c2db8817095a370a40bc0231b964b84427882d091e4a0c37a88510f3a213441984f318a231349ab926b2826178c128852d024a1d643ae8f1687bf1a3427992e1109a213c7c8882d2506008c24786f50b6e16d4428879d1066493c6e19357263649aca0985e304a214b409283df04fe422426c80ba87bf18446288c4d050e0a7431e8dbf0e76219c44f87df0e320b1453d40b791d237d4346816101e61fe41ef8023016e0af417382e3102e13cc30892e1109e214c41687f7110a123c63486690cd616dc579850b10392bce3fc83df016e05840798df511d20af417382e3102e4b84428879d0d1a214c6db84f30c22221433485df095a2bca40ec70d00464b84427882d091e4a0c37a88510f3a213441984f309b220746ec8c5d18cb4d5c93585e30eb21d742a782510a5a3c5a40ec4752496050ca09881c95e7058407987f91bea23a41ef80b7057a0b9c171881725c221443ce8143282637a240bc68d18ca01542858f7b26f2319463c868d109e214c41687f718d2377414e8d31285212aa05bc3df11d237d40b080f30ff2493c579884f10a2215440b882d0f3a1f6469b8db7016d34de69b8db7806e412a69bc1ab249e02ec26c827f050a0a1c14e83a327ee36dc6ec4c6595e621443ce93f71bd92bce91b92e11bd90f7e4748df50d1a058407987f908ea302c6a184f30c224b844278853109a20b43fb83df057a31a469b82e3053a2bcc63280b900a234c48204c659bea05846a186110ff211d46988c6495e713649258af29a6309bc1a59389045a00748b04c659816418469888f3810a514a1efcd4325c221543ec884d1066214c3fb884f105a205c30884f30d1a03cc23a924f1a76402c01b84a3094a152c1ef8fe709b209fc142829d223a34dc479866318d123ce4798a610b1a202a1efc05300a24b8442a87d9109e20b440b8f91109a18442798475035631946059067001e1a34014848f0b6a4d9c14383df0c7931960e38af3a8a234c21efc029091e16d4579853d18160df4833949f046234dc1cc844507be481c632500b817602dc26c81ab04fe0a14143829d074652a2474cdf502c203cc3fc900b1a660bac0118c51189a1434329868d08ea493c05d8dc3001e48dc2779357109e2134126824f1f2220b44199283091e4c6c93586f50b6a16dc43f852d045e21b4309828710ce18f4391880b0d3a23a2805c2eb02c203cc2868df50d1a1fe492780bb1fce00dc7f28fdb050e0a74805851910a21e7482588550fb2213c4168817074606aca54cdb71a6d527e14e834b04653f8616287590cd51b5e44d816d90a21e74825416182c2527c36b837b00560304024829f21a6027426684cf1fc2006c0b68104a93f31cc0b053738a1a1c4438982eb26e5058680881611bdd403e016900e82c340440b05111810a44428f1c42f07fa11c2808d1e320220124060802b02b20544173949ea023404426c8ff6a94f0f4c0e7549f85c60df414f949ea94b03fc00d54a39eaa095aa50c3410461527e7e0809ca8e71a2c47651cb89e613bc76950339eaa1c6a6dcc049207905860b08df49b6f11141ef416182c236e46db861105d6375a6dbcdb928ee05843fc8db704e2373c2778dd70d0e510c427882d057a214c44286690bbe00a424785b50c1136de1758db898af315c83094511b6d36e60b08dbd0ff240cc3438dd71b724faa819c16104e200a4a3b8dcf09de1fe423a9443109e214c426882d110a20cc24785b51b7251cc6eb4db9909e20b413880491b7105868198161189e09c4016804905c6) (ReplayFast.packedGroup 6 0x20bc427848f0dea437460693eb1cf143769f58d74a1af4e4c810c4f128bd05960b081649ed716d4306416582ca1b26a30947682cb02dc0b286c91ed6408472c8e9f21131a1c2799081a6ea1462810d02121021a1c319941f1cc1420601682711e154086013808b0f1e1e9c2da884f25561a14808c2710c19402e0e1808a9ed74e4c3c785b51ed53fc62da878e8d93009c72f818f0d91059605b802702ca3fa63468fd7a59a4c627b5c2712591059605b81651ed639e4769937525c13dae0b280b7005a09c478586850d163a1c0c793af0c193c2e01393c7255616d44279145045d3586040818920e1059605b802702ca39e49f5884f0f4e4e520b9c3431fb5059628680b7010e0bac7f380491f62009c0168fe502ca358495e829d038a056497f817308e2266c4b182fb13a9358628680b7010e0bac7f384ef004e3f940b28287038a4ab47cc81730a7a166c240913698a700b478546c98112070e3d3884f27d505961758fe51fb60a1c14e8ef5011621143d38685109e4aaa05bc0b70d92346c0b281c318a635847eb948e9ac302dc0b286c918a6346c0e18f6b1ac212d47228fd788fe015428584ab0aae154c86e4f6b9fae02dc0b286c903863dac6298da1096a030c23a8ec900aa142c256924f0bbe0af476b86110d1202142bb93fe9fbb00c49a54d1b9a363fc27e6c6111bd713f4a2841658d9200c40b248798b4a3f320b2cfd7016e1b240b28f6b0386030c9a58eb11dae3a846878d0b0c221a241459011053e368404e8023099a21e405e80b90b6a0b9c02890670eb5059605b81c302ca06f472641658d9200c405b81ab1ed61b2406181c31fae021423a8ed70aee184427e884b0fa203dc0b28181031637ac04c4fd7a0b61b227b5c1c31da93d0692583af1bbb066426f817a8d93070c6f744cb8ce619dc30241c3816e11d40e184cb097212cc36480c31e82003c0158d1b1afa360c6ad87cd04e6493c04284f10aee177c6c282bd1bb93d067b58d809bbb1a1c30888088d9300c43644dc58972369a364c6c9096612e406184751fe23dac2788ddd0d1a366c02a850b249e12b415e85df1b893c5e30886689b8b36a46b186111b89377625c8f6b1b4d1b2625c84b30d91370e1398d9a8a2b09cc6ce44cb816e070c28a84ca8b5713cc2778e9e8a2b00c46e185ab0a2a008c0618ff109e24d2c23a8ea51c721844a28882b091e16d414f875b013a08cc1cb84d306a21b348824dc3806216ac3468515004611d42788519109e2134428882d0f3a123c2da8ff1018637743089451193232746e14ddd818634a46928dc3853e1d6c04e8fd7211209bc2668fab017116ae75180310b55346e0078011018606f40cb94028b57145469a84f10a32213c3e58ff10186347c68d8e53010a15dc2d58ecf1ef606ac869818121ad34d63458eda8a2b030c69a80c31fe2145434282eb269649dc422451589e2377402a80511fe2030c832924126e60bac9a58fdb068640dc90e86db0ab615ac2b6853d0b36145494144cb816e070c2658d81016e314c0e144cb9e2e370c62984f109953c5e78b86c981861b24175924f1b353c5e2778dc318a63c5c265c031018611d47f8829f013202740c084d326d636a46b18611010a15dc07b84ca9e2f370c34684ef093a030c286924120ca4dcc17586251f6202f4007803700a206f49a58fdb06863bd481b921d0d061b6c2ef855b094a15b441b859b240537760618fb09b87314c6d34d35801e3ec2629c02b1ed51b26061916e838702dc0e186c898a3417c0a6807c838712e42598de91a7e142c02a84ab0aae518406481551fba01f40e18c6f20bd1fe69eb90788d93374c2788c5100aa37a405b86c90ff237d2628c4f10d9202dc6fa868d08ea1464429884d110a31443fc8df70c2251446f48dbb0f9a06f42ef908098a31fe41398de88ff31a3428c884f105a4a0c29e88510f3a2134419926b2826152c09f92388ad3152c2b447cd8a1612b22d5c4f1004611d428c884f109a20b4405883318a24a0c24785ab24d61bd42a688428c2b185442146c98d9234fa209c41304f6103a3d0c70306a11b260b080b68b0f4904832814d21f50586064804902aa43ea05bc7f902c202dc2c386c882d305a414145879d42161c73e479f84e63b5a2c3cda10f9a3ac42228ed5004634d43cd87a10f321e7c41687f710661f5c246848f1a1614f42da8143032207c40f4859b0b0e06ac2c2926b1d92314c97d8f7a9a6b412c6878d0b006e00fc69a8ec88f9b1f346e88e4c8f9b1f34a3a879a8f9b0ad40ae802328d6050c0c187cd00d21f04417824d289a4d0269bc8e9091d05a61d1816898cb184427c8806903b184427c880a8d9302dc6f741ef8bbe189417590ea816f05843fc80b709e2207472e881d18ca416c6c093eb109e214c426885110aa20b4442879d0fb23a9430886870046123c2db85b9250611d40a1853f1a6e412c6618cc700d201542858005007600f42ce84ad2522177c2ba86650d921d742c781ef101936de011884f105a123c428879d109a20cc01f931b2826019c0a4c87f047605247a04d378286504c74d4c65903a3a8a62ac4ef25ce314601f84ef0046213c4268851105a20cc3ce9283091e4c6c89d8066903b20746288c6518aa0154018847f1f7e518469ac50b1fd1315662a923725c2416c73d4c55909e20b473b8023091e)) (q (ReplayFast.packedGroup 6 0x45e364811686970614984834a822f01240b280b7004e128c30b8e7514d2403c09f93191d0213e414680270f5a1e943d4887b10661f0478a85b5005a09c430485df257e08bc1a3829d1d62065408b811f000e121c2524a698c2e059405b8049094632c46568c25291a3bcc0a88159196232b4146804903563c4c71781c720c2417c9524617816e009c0b284a3051a4c643d68c29184a36e443d8049005a09c430b85b514d1185e09f93190f521f0404386090c2e063c8e1461798aa3bac30b4c558906006a614c4a3184a02dc0c7804918a602c405b802726321eac3eb81ab027e1e94781816503d21114758947d28d53096024900e94d33c5476b4617a8663f9a28ac6170aea201a251c1651da90d2e0c291b282cb02dc013847502ca12e425984a30a2a35f46c180550a1612ac25682730be6155c2ef8d8509e229a41a58c1d8c221a1c040808b0f5a1e943d388852522213c332857f0a350d2e60c8c1d050e0a3c6bc8157a71a0d2c22f815721ed29a6343808701e635a4a38924e8a2b0584364816509663a6c251c165096612e4251868b0d1a29a428a8daa94d329a4251868b0d1a3b6c28580491f7129a60b284b309461a3476745998e36132645d875e894702dc0b284b9004e11d4251816114d2309498c87ad0f4a1e9c442884f04e613c42858055095a177c255854b0a36132415e8c171b5113264238f03010242340d581bd099215fc94891351acd13262cc84c90aee19946b34c2582c2371260dc34b074129a605b81650966128c0b084b91b3a370c01393190f4e213c3d6888510f61e941468c29184a020423a911b1b3e146c30892911e2a18f439185b90b6e15fc2b990790cca219c160886d266d16ae7969318894702dc0b284b9004e021c25193190f5a1e9c442884f0b5603cc53480550a1612b492782730bbe0af460b83e31aed305e2798f1694d316ac05b802709464c643d3884f02ca0f8ca2c45ab8d9202dc01384a326321e9c42787ad110a21ec3d2828d02ca12cc040847504e229a4278851b0b5639ec30892911e2a15fc2da91910cc916ae6538ca90092403c8f6869d1c5a521ca2985ab239129a60138cd1263116ae3078896894702dc0b284b30972021c25185ab01e636746ba8dab249e015428584ad09e60af42ef859d07c6214c4268885108e19a426493768b5702dc0b284b30b561b245344affa6ea0f8a534c289050e012473c8d031a0a3ab4016900f04e208ac0ac8151045e41049c6824b04fa063c2fd83ef15fe0bd457045ab894602dc013808b0f4e213c2d584f3016e009c04587a7109e146c3f6c59d1d0516ae1f18e868947059425980b7004e4e4c04587a7109e09cc1f18e7882cb02dc0b28a691d4616ac34384a30fda3a92540c56f289e18323f6c4f12726009c04586870fda09cc74d44a38d0e36149c986871b0a09cc2788d7d1836305c023c687004e020423a878f01164ab47cc85b90b6e18b43d28807106614bc2ba857d10ce128c250886d008e17922d5c4f1016e29a45408ea31ab6435c81085ab004e11d428c884f10a621344168885263a123c29e862f0a160154147808118aa1f342ef942b057a423492781fd03ee15ba62ace8d181a514c71e45ab851e16ac28c884f10a21e9c416879d217e4c7489b8e89181a062471a4a9991464f1c9558a9910a2315498e4d5b816e05945348a811d4635841398d8509e618446c6828f1af230346ad808108ea1464a29884c9b1b09cc6c284f328bd35860b28a69016e2a047518d7d1b1a0a3c6bc8c0d1ab613bc6b04d8d804e2a7e90292aa953320ac41888330f465044834922728252a065348165016e009c04380f315323a8c54086871cc213c42ce8f9b0c663e62540c4f1016e0594534808701e62a647518d8d004e1464a2f884f10a60a3c3d3882d110a022498e848f0c5e18dc08a924f057a518428580550f9a177c2f684ab153e2a04334855306823f247464d8d804e36342d58519109e21443d3882d0f3a022498e91371f5a39626c6c081223635a46be8d31831e41c254cd09d2726194c0138a990115327e27787ec95331e9c427802709e22a643f693eb1cb12a669f58d6894d302dc0138fe914d202dc54c80550a1651841398c9f0d0a1a2c69587cd0b4a17cc255855708b61e1c3c2872f0ed248ac21d908c993f009c81092cd01124cf41448287109e20b475994610a16015460687cd1a6217cc2558557271a062464f4c438c5209fa54cca69016e059454c8d352396009c28c884f0f4e022c0448289188636347568189181a39226c6c519109e20b498e80270f4e02244288c558f3a44da621cd8d03123594606c1bd1e812a6653480b702ca435c3428a992726194c013808b255a1e943d488330f3a20bc24786f5181a3b3a54ccc3f188636749c984ef0ca6009c040847501164ab47cc87a50f5214f4419882f091e1bd41ef854b0afa48e4403814f0c1e225c90e906700a64a92534d0dd1a6a059405b808701e6437462a8f7b249e10e4a30850b00aa009c84082870f9a17cc2558a9d0aae17fc2fd8a69045a0c041a08a9921d70e541be5081a59a022a62ac0b721021a2c7438ed31b56167462a5081a396009c28c884f10a21e9c416879d01124c7487590811cf244de0889412a1d73eb46ba50dd82ca02dc9c982730ca6009c04592ad0f4a1ea43d388330f3a) (q (ReplayFast.packedGroup 6 0x35449f58e009aa3009c698808b0f4e213c92b85b502d2038413586b522fe4fac7044d31850e34c26a7c465066534c613586b50661010e04380e101d60af480380431a6235446cc8d7109f601148cc8f1a9a630af417980271a62415c71a8fd90f4a3c1478682d71af934c60708e0324163872021d007057a021c07080eb004e370c698804302d2022c3d28f051e1a49546cf4d319a9e34c434382d71aad34c627780e11a8e02046984dc3a00e0af404380e101d60bcc0138dc31bfa05a40458c9f05ae388a6fec2bd1b860384143828f20421194709920b1bf9420604380e101d64202803c08701c203ac80390818d6a09ac82e9057850e0a3c81084651d61401e35a808701c203ac803905704d6010c82ecf6b0f1d010e15e8287051e408423282d70085415e35a802704d6352c0b4878f1aae16d48bf4d4b850e0a3c81084651a95401e35a82bd010e03840758dc304d62a74305860d0d0e17bc2da941f1c11370e01384f51b863ddc04540e181c2401c35a85a51efe11bc3c287870e5e033c88e922b017a1364142503186860a12811d11d0f09408613586b5066d401e16a80e09fd333d425a8c2e9fcf0e4497a4fb985aa0cc27bfc2e126e605cc8534f2d86e617e2792c0cf2106118c16a832c9e2f356c6a74edf809e12ba76ec5c70c4317b43104ecd84d24d82756c1951d613a3601c921a8cf71c4433d4e898356058a73cc79b0f6649ca727c29514e5392601390229c7b123c2da90928f5f1ebc1f04db988c636e271acfd9209e462a716c7110f09363e27a945c8593140401c87a50f523c143ce80a71e360b240324d8d843604b410b4c218d6a14242f78c21254636347704d138c221a1c31e4ca98c221a1c31d4c47832a023a610c6b52585307e6b3832e8a5f487486740e18d6a11bc71a80e0898b45040bf40e181c20a1c35a846f04d638b2070c0e1098a495468980e71b42009c04587a7109e1eb443d86b508de18ac259852f0c221a1c99a863d0b3616c639c87868a5f311462385b11b3d010e27a8027010211d46108c1f1b1e18443438519246a213c4298043008a20b44058885091a123c2978c1720f216e42db85e70e5243323fcd2690a3103863fc826b098a1ad42378ca9050e038419b832f01ce0af492a862b1b4236a461b8c3b0d0e48d402285b11b3532a613584c50d6a11bc65486b508de38d492a8da1004e05a46d44ca981ce32a271ac29501c11fe6262906d1aa513163fc86b508de09ac26282871c5b0cbc92a85a51acd13162378fd90f5a1e9443d8f050b4a13123fcc7f90972345471245b18d6a11bc2d287870f0a1cbc135860d0c1616c42ea85f30dc61d542a982a9219e0cbc21d921c9b8b16040534db9852e0cca3fcd25504d6345435a846f0ff238b41438dc5065e0af42d287850eae3b5c01c80270c2214046dc93649c5b1fe401c80271fb24ab43d4853d0f3a01942d2905c8ff309ac68a86b508de38b4143832f057a38942d287850eae1fe47144e2f8baa1bfc1164e2d8d6a360c3c74dc580720a1c0138dc3057a0cbc126935900ce18cc84a4dc38072009c27a92351b7342843198f7e8ff34fcc27986870ff1363616f87650cf5131635a826b0f0e183439c85b50c7e131430790c72141360e2da914e842b06ac10a4d7d80721ea43ce87a51e0a33cc67b8ecd0a02029c85082c9824610941648edc993f009c64f4d7988de359e3c287871ac31cbc21d87689ab714242f78f249a271ad42378d129a2b1ad42d3c5a7261d344e1358ca89a231354267852699530a5419b4c558baa171c3714c2980aa12aa612c6b3262d29a6385870d0cc9210e359860c8fb71acc2d08a808d9301240668c528ccf51846804587850a415c81844f984e23f120fec687292505a634384f328b9059602480c90b0d055e12683470459045e28580550f9a17cc255855702ad02de0b28ea1016e009c0b493190f5a22143fb887b051a045c27c80550d921844344928d0e7207f415e830f08821f342ef86670eae16943c141fd8a160154846924f03fa07ec3e685df09fa1e7e33283a18eae1e0a173c5a50f0905a60b28117016e0b9c1448eb1181a393c14384f904e63b640138475031203dc04487a51e0637ac2bb860f02d10b9e05b802701161eb43fb816509f2045c13994610a160154242879f0f9a17cc25585570aa6344c1739041243a0e8434285a508b6447c80343a1857a0c34187824d08820e841a685a50a9215ba3cfd08d035606f47898e4e822f13e408b8165016e009c04380f3249e0af476a93190f5a221436486110d1201543e685df23991b260b2879f09f3059476484f9016e0a3436484b50f1e16dc2dc802726321ea43ce8617049e4ab43d284750fb64c643d4879d007e1e9441987ad10f602043088c65251a4d8c29787230e1a184c19e8ede8fb702dc25a92ad004e00fc419808108ea184c3c5886d0bca46c2364c11702ca368230bc4b520d1184e309806489f3045c0b280b7292e368c76586171db21b2427c82891d623034727803f004e020423a818901ee462404488b30dea1e94419878926c608fc2d685758fb621942dd44f9804e13e468a8d11010211d47ec92ad0f4a1ea429f8541106620bc9b1848f0b52210c2dd880710ca15d43cb46c99b4600fc8c28e7e8c2f3b2c0138653272a13dc89e411782c2045a251d0612119) (ReplayFast.packedGroup 6 0x38bc7cf90f4a0bb1ab482e879b8f36462282ec287031237e4356861f1fe349bc9d4479b8b6a3fc22d6c4f5237242fc12687a5065e3c14a00410d821a09dc2d686b720ba1adc13b80e5050e0cdc03e84410a52166c09f8bf70f361f560c787d48f3745dc74145ad97ee3b542d68bf7008e3a0a2d6d06d021b2fdc6d3810d20de2fdc01c91851d05043668a810c8aeb009c04592ad0f5220bc24786f50f3a1e9423a8237810238d401c8237254d04368378bf71b4e3b545fb802708ea0bcc8408bf7021a118c11ec1951d6504360c084f5004e11d40408039042a123c24686f5022204348c58f9d0f3600342d6823d0ae942068c488b320ff02243d4879d0f4a1bd404080392372462c11bc2370c2539e64168e78846f051c11b4215807220ac418882f1e0a1e8c4288214a0df2fdc7135057a0fa4412805c5030a41401e35684e522b53fc615893069fd7009c04587a7109e1e944198f051c964b727dccf051066392a11bc2370b5a488a7b5c26b24293c4613e862924a138ce9548e329d5f16d44214ead8e8e1b8a73dc82b10623c143d18e7a9d1309349534215a31613d496e80a7027e166c10a4e7ba54e47dc8504e6980724a9c27a92b71e3609347884e3d8d5a21c2709cf0521412fde0218277005a2fdc07286b7284a34c4026804b1c260a1c7f892e29c27380c235833697ef010c016827717ee009c7098ead1d620a3c71e4e4ba5be16148f84e139c260a3c5fb804301c2495476685b5004e123c417885127e646240c78e689c7b023c3d4882f1c7938ce1be8dc5066a388e218867e9c27384c0214e1d8d6a3dac2474dc585b637125fbc04317ee384a700c2a91c01384e7f88ecc88a7114c83d4e0988ca0cda701c34104553806232902097ef010c5fb828723760b5484d4dfd8d724c5a5fbc28700862fdc134802d01ca1adca128337260a08ac026804b08a60d041be8d318e26182a5fbcd3117ed14ee29e853a9a63010c6988ecc97ef2fdc0708e7d004e010c76685b5091e20bc42880e1256e1a1c6a84dc585be0df26e1c6a105ae0cc26dbcf0d057a304a587d3ab0171196e786865b24b9010e58780429b07064c6c5404380861adc0138db7011e1ea44178d83091d36de16480e11afb063c6b94b0f9afa063c13580430d6e0a3c14382c9231216d43198637045a2c3c6c54d7d81c20b246b94d7781a630926b7cee10661356628184ac9aa349547424d4b875e09f253ecee10c1918be1a090ea8593010c164862e8fb70b5c7ed462f804e022c3d4879d255a14f43c785b50fb50b26021826b05920a1c013862f011246243d485b50f3a1f0453e462f831e0b22292c6b70a490b2614382c901a61adc1358fb88593038492a8bf70592352c98142c9807203841798027010211d490c8089231218cc3178e850f5a2214164850114d1352e92a80e11d0a03846a582bd28fa51a26a5c501004e42847ce87b3197b20b464fc11109192fde0708e04961f2c3c2038bf682c70b5c7f54157804e063c0a18fad23121ea42da879d0f8201a40ab944a8087010c0b18da09533063c04741c384d6327a021c1c3008609ac013808b0f521f043ce8a990f1d29f6116834714f9010e135804302c632f2698c5b5283d32f61478eb1050e327e16a8c12982b20cc3d24c138d6a0cb20e1c1630385099e16a908c8387038473e41638086009c0b182671826402c92a816301c2070c0214c13850e3f94609802722363eb43d487a7105e213c24786330a31304e07092550385099e13380271826402a133c04302c6356c07081c39aee1a1c27980e1004e05a428c828f109e35ac3d382d528fa02240c48d5882c7099c013808b0386058a54cc5b51531058e0b1802704ce022c1798169193e038492a8e7a80a7014c8374aed8d6a183254cc18f28960d1c8434a7d831e512a0b1c02704ce022c3d3884f27d6010c133802702d2038416a908d24aa0a5484b827d02c618a41db8e69032a2bb2133c04305e60a1c147826714fa0b548448a991fca425c75784d904fa51f41d18e4b1f5a063c8c280f70f4a00dc7818e89017d29f6147828705aa29f407082f31fca39a473d947d193e38cc0c490be94fb038453e8e7684cf011c1334c13804e3eb43d487a7105e213c24786332679099e021805528c209ac147828701c20b549c7908d04ce058c7f28e6882c742340d5827328fa09f471983a301ee06240b18f79217d099e13580e1004e4fcc42787a7105a42fc24785b51cca08b41a0826720c251a254cc4ef007e36dc64f8a9925ce42fc31981e325a929f601f80270d0e4fcc451884f20fe2142196c465065d011e0e18fac80874204021808701c203ac65e8d3109ea0cb47cc8a7d0b3a13d40138d8f182630540238d6e94fb1e3c2da80271b1e1a14070816909ea3e64135859d22fe35da196c2f3004e0a1c1358331065a1a1495b884f105a123c2da85b90c6e08b47b28a7d14da08e47b08ab29a63038465e808701d6009c6a38d4b201532f6013808108ea34c427a8039197a495c7ec8d8f1f321e94263862d1e0a37144254cbd9a6213d4021808701c203ac013828704d60cc434286a1256e1e444278853109a21446a8882d110a3c143ce848f24e618bc5348cbc9aa313d4427884d10a21e9c782879d217e42d40ea918a9a63010c04380e101d60bcc0138d3102d2022c3d38c9f109e))))) (q (q (q (ReplayFast.packedGroup 6 0x437a83fc183035a05743cc907f186e035c51e81a3055e165283fc0390286130c969853d0f86339a7cbc84d26691f6e1a187da994302ac64acf05291128de0d98c4894670db41b88343068a21660e88176908f0d0c14d92788f8f0a542ca472d8682474a2cac26920fd03f607e8cb48b27154461184b719b5154625c87c681fb3314287836d06e228dc0e680fd018a42c47bd8551035e32840218c948aa33dec89d80cb06c60dc40ad8143146503f6065850f068a326407e85512276464423f8055003a006a2a8c3431f2d03f663780fb8aee06bc2ce84f1003e19541a58185001603f407d90bf0f4a1eac3d38f03108e51443eb884f02ce164c2ca872d03da4fac20b875f096e230442c8550a32316746228655181544ee0658c450086309a7cbc2e11fb5334e0128f96946f3314065919119a631bc0628c3706c60dc40ad8143146d334e0658c370b3a13c400f8517109e1e9c04481932276334a8c8c0cb186e143c25b84b919fa339c23f805504e63efc69280330386444c68e50df868a11fc86f51778092421a864c6f327c529c614f8a709e23024c0d44df1830a391a614ceff19510b260c282c8800b0014004929086ff12e45fb42c99e0637ac00591b283870b2402181c306fe37a2164c2c91e22070a164c2c9038637c40a180550a161a1c25685df0b3a4cd486488530306221460b82bd211a142c614813928c231bc6dd81c71dc245da864c687266a214c42a87d9110a07ac8648c16a2ff1c0c37151778d6a45028b7c43d21190b260e182c91e23032c69f837f8d0e2bfa164c1c300860dfc75c80cb09720b246f4437f86fe378c6f8c14300aa142c34384f30c223eb40c787ad0f561e9c44287d7109e146c2cd84ad0bbe305c33282bd0eae42340d581e90882424257cc26b15d90dfe01184b90d0e13cc28c884f105a21443ce814300d2093470e41c386fe0aa40e1437f80863b241bf826b0d6a0b5484b82951e220cba1bfceb106fe0a3c6f7437f9d620644329826b05e60b5414a8df106fe09f21a6c34d0baa08b21bfc3430146518402a908d271e0edc830911d06fe2b4c5748af90472109c165928904a545962359120a2c3007c0b4515ba226369a8a7c4b317ed44de3088687263d435e1358e02a13b12dc6b650078a7a1f0a021d1f3008537c616a83b504f914b639c877e8087010c6f780430a5a427269cd0070f5114b62968043019612d401f82c9222637c2296c043019614b49168d928a5b14b40c7814300863eb43d487c11a72175c75e4d39803e3af41358035093614f408f8347046114b6021922d1cd9011e00f8065209e40fa021c043008e032c69f40479a7214b46e380439a72435c25980470196010c8898d74a1af12cc01f91850966032c02191131d0538ae42788510f4e20b43ce90bf226e4a0a69cce2b21ae032c9168d38a1af456c71584b7229e48b486b8de4a29f09ac15685d10d5a08b4a108341229e378a8adce2b245a37028a2c79710ca16fa715ce2b21ba45128a7c2ad22014516065922d1b2938ae0658e2b245a35b2715d113245a007c25b8e710d0e05a414788a31cc6062416a947d1c5545062eb860ca27b00fc259884f109a214441688330f3a123ca0880670b6a21da296c03f096614b2880c49522ca440289dc2d522730a5c6a5511f817e0c6c05c511b91421942837c1af237e15dc83750f79f921e1a875d11d2105437625b920aa1af00fc9058de10d0e412c906932aa19b13b48ee50c7896a482a84ec0cb1b4137c673f91851be1426e1589446a127177c126860aa1130e441294f25852a3c9254cc0251531421e23e802f1f7d420e14d94488cab15dc0d78185010213f41a5808900161e943d3884728a6213c2ca865507c5420601791c900ed1efe3df8ca8a0ff00b4701506f8f9621742ca505d89fa37ca803c82f09253fc60d481789c7f062471f4e09856238226a7c2b10d5e353a73dc12d039938263578e089cf349d40454e2f89663aaa459cd73030a358a3cdd43b045516b6169936e8aeb013ca03414b81ca14a2086c14b225e0432205c2ad20b908de277925882af040c0be414b82ae052a10ac3af0815055e08685d1200e04320a5c2151b4208dc013814b01161ea4417848f255a2fdc23a82f302ad08de7128215804e052c04587a9105e123c2da87a7109e4ab429e810d0d5a2fdc17982151fd64b742cd8575186e30ec6cd85650c1a180c2a9855704c63b842f6846b05a61e1c3c2861f05360a043a68f46842b052c08686ad1aa608542cd84f11f310856013808b0f5220bc24785b50f3a4ab429e8a8082af1bd404587a90f3a08dc3d2414b821a055c5fb82f3042a052c75881950f3636820a5c215021a055c35682f317ee36843cd81891c9a3434143814b004e187c93793c30c963b5c2da85011cf2123a10ac10d02ae0a1c04385ad042a03ac82e4215850e04343568475042a4f9445991890a7a16d4324826b1c5d085623782148f37009c23a90808b5b04340ab8287010e1e6c07585ad050e1e6c35684f517ee009c23a82f31cf6123c24685b520fe456c93794688f370a1c23182150b5b1ab43cd861f03123fc46b14215850e1ab401385ad03020854246811125960af479e505d8d5a09ac2e894652869055e143905d1aa6055c702505da0ba0a1c23a8e15032a22cc8c4853d0b6a09aca1a8e2f845a) (ReplayFast.packedGroup 6 0x16849ae53c38366050c74653af8b423ac29d5c7610cf14ea60de80cf1ef54e560a990f49c971ecc41a8e4aa72713c4973521389ea00e490992e6a29b19fc33c82bd0bbe45329c7c2bd2175404e8df859d0306050c809514788da451a60bc687182d4e2e30884fd285d319623b8c649fd712cc7f55381804e12cc54f5379809e09c42eb8fcb21b7400c7d184cd21b54dde060902ea6df04fc807536b809e314a9b0c0d502aa50b29a0ca9918eb030479a461b809631d22fac5f50c354cfe06280b6a64f09342eb875a9a6f09344168d36a41b1464906918aa61f188c8724fd19f7a1ce46c7c46f0d6a44926b7c28d0d1a363a16ecfd100a20b8435082dd1add4c261bf80b6a60b0a9c30f84e102ea0a0a97ec8771f9d487e27784b7243d3e4e78a8f931fd94bee0639330a5eb0a7c77e528d8c224a3296ec4b522d14b561268eaea59b141444a52bd8a062252955c545092d4a968bd81972651148e2718522a3d714048f55035a06a1eda94cc55b0ad94a2614b93c2a50b038c3599046a4f70a741414f719ee24b7a93cc3e9050549de2168439043149c62198282a4d310e41785259887250a269cc83f114d023e0138d39011d443e013910f0925495e9c08f1aa26b0a8c7d34f79804a44d47bc933e9e9f063c7a78fac8c2700843095241816e03b2919c04f095a17f403c52278f6620d4427865b256d486e344939ea4330aec3a8923281bf037c784520b8d1613cc28d50738a7a41ca904c19b26fd481e0d691f0a40b032c086520383b64912400c3491002095a097c12d025e02e230dc61b0b6547de05d8439017147d639583a6a3db0c0422441c18a16070209ac537026a04128f3c03923e9477600e8ce0a1834824a084d2b857a340e1a18ced852a09f265dc03504d61cb23e6c0550f99329e27a90a08b17162c2c68a609947067404f4ca189724b8490890d098fb0d1423f938a98f705548674c758ab6433a627d1cb1a3930fe0aa90f49533032c05b4a718a9604fc8674a33857a05ca07ec2f12061007628780fd05e6472c51980b7003a33b423e8a71006a3efa538d1cb003a28cc07e82f30a1e02dc6769177187e32ec54c805521ba340a00eca9901fa0bcc8e5850f146602dc1a0828d003a45dc0168a710f5a21ec13882310b6a32a451b8cee94e328cc00e80fd05e6472c28780b722ee51b426d8ca315320a34046928503025114649401d81fa2a64146801d20ea213a00eca7101fa0bcc28780f315320a3434691cb146602dc627847f00aa493c28584ad1f7e0af42ef801d01161eb44428c17146e00d46774c4f81fa1a3462780fd246e30da627c3e3194d2a6628780fd14e2472c1798a33016e318463a868d18fa31ec15e8c4f053a2a6462f88530fee31a263ec34118f9323e1a0828718fb00d42eb823298f728cc53880fd05e6472c28780b718c245dc53891cb18ea03f434682f30a1e28cc62780f31816493c36b8c66953329c407e82f32396143c51980b718c211f463a834528da00d4605801b246e01546334a3786864302519ca7101fa0d0c51b82bd146631241638fdb18f128ce8e580fd153231f4647828d1942213c3d3808d250a06045198c7a994303f48e58a99191e1a341f18c7c953328dc15e80fd06860b1c7ed8d24946f472c53880fd05e646ac1438a3718ea32ec64784f519421a2c69591dd0f661e9c54c51dd991e4a64850925b187d32d6427884d0f4e3c1480e4a37996a03f417991ab050e1a3451b8ca123ba0bcc8d58c69053a31fa8eed1870fe9328627a8ca1203a02ac3d687a70fee213c18781df0a3532863d987b91e0a1e9c3fb884d011a0c3c0f2851a946f03f43468a71189e312427a8a371941475e776860aa27b008c89e51cb868642aa8ddc28721af0d0c93c4a71a32229c485890d701fa0bcc8eb8ca319da336c34684ef237632048d581b3008a0a8c0538ccf0f721fdc6348343057a0b1c7ed8ceea377328c01582f306da0d8c02480c11f823efc04e82a308e2333c22288daa35f0f445bf4a718062472c7df8a71053e46ba538c0fd05e60db41b191bb08e2435c79a91dd194633b46678445051629c28eecf3523af03f4179850f016e473614f91aaa3970d0c8f351bb8062435c1a08345077246ec00d847f0b2626c40e789f4a37700c415a8343235e46e604e91b189a640b28d7c0fd05e6143c1a191ae8daf12dc36b51ab86de0db41a1827d0506189417850d781fa0bcc1b690d706de0d0c8d5862523620124178829f04f946c607e82f30a1e0a7c86b83431e6646be13e80af01e146ae1a1902c8fe71fcc6345191868649ea2cac0f1205d03f666280fd0b2a32d286bc47d00663efa2cac59519153046155803121ad16562ca8c111f5944ee78387bca0ff213c938884c982330442ca818525f9412e259810c98231654043836d06e20d0c1a28c99146606a40e8817f09be0a5c141459598de30441558594982331bc82584f5068a304483f8037008a00e4613847f0062006a83fcf0506860d140538f1b03560af47c1817e982341fc637919120963c1427a8343182200e478d82bd03460abc13e504b98de1e6489d904aa32328cc64c504b986e00e482584b91fbe339a89dc82b18de00ac86f91d1068233f467380290966123c2da8277046141fe637836d06e205740e481ad09ea41fc78291d723e230dc67e90b18056)) (q (ReplayFast.packedGroup 6 0x2b2410f8abd04721b1c2c48b3f161a1c2438b8391067622747a681b1036a38c2363d3e1158a2b3c5618717090e229444f886910ae150c36385be957b2b9c2c48abc959351aca3b842f1f0640ec5a6819f1176082c5284ac196222c945828b2716521bd438b889d1f0e3e849268b230cc62c842ff8ac9164a2b741d58b2891872b04581858915f922eea58903b169a067c7c19477085e5224a358459048e083c3be88bb15822c0c2c8856115f522ee9f08415044e2c044618b3116262cac5968fa1295e22ea461c415044e2c0437788c3166e2c1c5668b3b0756087c57043ab8e4a0cec1d548c3882a089c5808ad111862c32568c6ef082a0cec4618b3f15a21c2410f8ae704720e449ec889d1e9a04a42b08b1c918718c432e8fa11182230c450888d0d1e1a4428782fd0ca22934571807301e52c065858b4116022cbc59c8b3d0e5619743af911b118152c6a44824704f952be37586f1167922ee45d8716833f080c0cf4257872208e412b54ad87221d0aa51c39125b10eae11c870b07224f6444e880f1e9a06d41d55475843e09f28d8ceb11b0e12dc7534b4da0760d04a3b837708b6068c5a68f832912091c8d8839902b601741a886e5006252b404d806d28ea246c497891704721c5c1c894a2a07751dc21782472076134c26f817b02fe080c7cf80110e0606a43ad94ad843e4bfc04e4a51949228f42c48a50a92f39bc2ce8ebca077522412382849f0751dc2179489048e06047c19497041e06045a6903b295e137426994ad0142003ca3a54af848e522414094ad844e525c3be821f0c1952ae0398608a9533aa473781871c855266359900aa92f1164a4b9477085e5224123839906a21c0c36893e129324bfc2b288ad211a52a442180eea9530e641a887030eb552661cc815b005a06041a886d127c2526404d84cf09a205ec5a69475009e4be2a4cc1811f0638faa4bc18128ee10bca4482470416525c7c1cf8302f5525e71f91b9806246e2a49ce8b031638e2a47c1951d1552360ca8e14954b3a2c0ca8dd2831b358c69f818d1b152a8e5518aa514c2160c52b4aa58b0a16245525477873251daa44c399085a51de31786cb06a151d61cc801b005a056aa38c1f9085e0732574cae915e92d361cc8b4ca5e707e4a384ec1923608e448b4ae995a62bbc5548ae89c7f3b0471f8ec11bb53f9e11c8fe6955308e484483910dd64bca22cc6b51f3e1c0c36583410c1a11647704aa395522a8c2c88a58a8e310bc7aa546b8e2210c431753c18cba22fa928c42d0e2609243174fe39452519a7aac85903913b060ca818b1b752d361a886d102092c6e84486e71eaa1c5a123c3990856091c238829527812b1e5638b4d163616445944b4d8b12161458e4ac795922b1c2c18ad084bb097474b86871d21097634686891d81092e0ca91c2848f4f841cc83510d961b44215824704f6087c317820f049617cc12e424b8496016412ec55b0ac9091e215839906a21b2c3818341293207e4101839906a21c0c21586cb0c5e1b34928825d0416434c3688f65041e05e426b84d109be193c13f8fe30492091ca328b4d28d63a2c759828d1bb551aea358df50516374aa35c289051e3a8aa32c4ad0ab5097612e82d128c609fc26f8178a7830e641a8815b0e064f027f1c39506821c4488e92c71fc5516695793fea8a3090c058926885ef106417b544f82aa013c945544d89c62252a25c54528932ddc0a954478a0e2252a1ac0452337466c7d641ad88ea06b2a19c4e711294f0e27f93c29eeb008c7ba8fd8a29b011427d914ca85700ac060809ca74306cc8f550658a1a0124832807700f247dc09793a0a54313d4415882f1e0a20cc428902ba3e24a8496f4ef985ae40aa408c3b90e7d0bde17b8ef9102211228dcc29f23711a6e34d922ea84b09c442145c38d52170aa10c24305e14c3e614808ca3c3417c03d516b8dda4794756d1e1113d173630f82808b87170c8b5874d0b9a19222e1c64b0c9a17342e18eac96ab2d845aa865d16c52f1e5e38718a5df180c13185f8a43f1cac3af506f8ca63baa7cbc65d0ebe1a4c44688c29e0347c490882368fc306143f046558b3a009c32a488fa5223e5a3f0cfa90f4a4bba3e9c045280d1f3e40793fe8f7f223c78090a48e4f1efc99a4661807e487a0d6c1ad09ea03dc0c1859d237e3ea46f9906f22e21f3c3e98727084e19843db81eb24be463c0a287e11181334e27a80290112334c7dc87a4a4b301f403c804d23912f26269930e85df0bbc779457b8af615e48424bc7a5621a4a3a2d2af1f151d0e11c82f504a51b6636c86db0ab60de42fc46bb84864962228c7430d761d120ffc42f03fe0742226c45106aa11325e1c21108e12dde1da858696a73d748f24b4f8832105c5bb4b4d969a2f0c5a7859117912d365e38b4d0b062d4a5e3c5850b122f1aa0fc04f005e43e403c855f0bfa3b7aa03d3eb2422463a982c4ed2609500e64a918ea80300bc901c04f00f5404e0d79012a28f16948a350c9878e43228f1c38b240522f663e88bc80a7097c0294f8583ea478a3e4c0210f910706a3081c08beb14047c245c98b9217d299fc0c7267d037e27380de8e5b00d439653ff884647d290cc4ed24310d36137834ca513189494453d7855a50d29e4c391279149860969260995b007465640a989f602a2402c7091009470e00891c2a78f) (q (ReplayFast.packedGroup 6 0x227c7c3885f27c62cd45a086590846487a107cb33167a294c59f41ff82f605dc1dc88bf149e0b2c37882cd0e4a4f8c45a88af116e228440787ef0752083c181863503fd083e3ba877d02ee0ee49ec8b5f157a30120ffc17b02ee1194107859b0772110409f81ff05250b3652782cb0de222fc0bd87750efa05dc22a8465041e166c1fc83e5077211041cc813f059a1c4c928862f046a056c02e83a51ec20eac5f5917d0c6a3a8a1d2c30305ea2f4a166c6f1059a2fcc5f793d90c6a2aba166c6f10e3e3bec45a88b7114222349ec8be717d6196418186350d210b2e52788bf02f61dd43be817707ca0fec1658bed17e22fd4181839129462274452886b0fe21fa444682cd17aa49445f4823b0cb217a412c8693096e2f7a166c3030cba08e421382cc8597293c45f817b0eea1df40bb8455041e0fec1dc8a8d101e3e1c3f88ac31812301ca518303114a1fa45628bd70472107c16583a5014605740af81c916c52b160bb83fb0eea30243be8c0702f60c0c9288c0104764222561c17707f60ee4211872b0752494c3af815d28e22d545b092510cb22d72546ca4f117e05ec3be817708aa119410783fb07321f8c44e94a318060c0c0ad805d199218bc11a8254949f22fc3ba81770ac60f941fd83b9149e2f8c5ff8bfb151a22749e84a8d8e56203c1d49253151a2d6a527c8bf0eea158c0bb83e50772293c5f08be50dce4f2438f93b2949f22fc0bd87750efa158c0bb83b90e4a29145fc8bfd0c6a1144457880f0752494c5468b58948b05dc1dc83910dce29149f148bf95821dd43be856302ee0f941fd83b9149e2e7c5d18b9d17162e8421186e7117e196432e8b9b24a22dea560c22514cd293e0bd817707ca0fec1dc8a4e957b494c546c15d28e1293e3ba877d157a2a340ae815f28e22d1c5278b48957b2e445c78b8d0c6a1bc438b8aafa7621142546ca8d17522eac527c6eb0e4a293c77d4a8da4a61cac4098815114222e477d8ba715171bac38b417b8eea1df40bb8465041e158c2cd8a6707ee0fe41f283fb0772110409f822502f60eac5458aa102ba2abc5b48b7116ce2a345b94aaf954205745578bbf17822ed49e8940524a52abe550815d155e2edc5e68bcf151b2a349579252955f2a840ae82fd155e2a3445a8abd11424f445dc4aaf955e2ec2546c6f115192af645a88af1142203c9e8925317a12a2e57a8aef15ee2bac56987d58dd62a2a1d5cdd303ff1f5472e417b8732083c0bb83fb07ee1df43ba846514ce0894114815b0ac2158c1fc83e50772028480684d103fe05ec30592510756397471c818315d10eae55e83ab177a2da417e8bac87570eac5b88b6716ca2dcc5b686f108464f021d5c3ab169616445d943ab85fa2f2c5db8bcd179e2d44375842307552af65e28baf05fa2daa557d2510c152a9673b8df11bd129de53b8de2954351a46dd81831b8d2a5e3898608952b13d425c8e8c94cf291c0bb83f714ce0e64210815a813300ac04c4a91a4a209f2547d3b127c52a3645d8efb0e3e2eea545c72507224ed253bc18f1cdd29b60798a9901dd299e105817707324bfc0ad806f1f89297e25a8bf694bb09a419d4a55a7aa394a529c4230cb222fa528c39902b5293e45a88a10e2d292602e815a948f119c0bb48c389ea48323a2c4db00351b1e3068ef70c0514ce0158fae89af03bc03680be88b304d408285330ac91086138833ba6ce314a123c6a90c91067e25c945e82ef091c0cf8177048651d20bbcf6502ed07e647688d505fa233a0bbc39908b2067c1b984710416091c3a28177152a0e6422c819f06e611c4105824715261b1c1cc8459033e0dcc238820b048e299c1cc8459033e0dcc238820b041e091c546824708b20e640cf837308e2074c10581f914aa1bc410194a3113a227c453886b10be21842cf85890676230c0ae949286770e6422c819f06e611c41058235048e2a5c3b98a910d1a0bf4345873d14ee1b0492885e5151d05de3a2839908b2067c1b984710d8e07e410581770de20f3439288bb116a22bc450880f07520cec22c8399033e0dcc23881f9041629721d4c42107510ceea5192d906aa3e2c0af8a5282ef0e6422c819f06e611c40fc820b14be1b1c19d839908b2067c1b9847104161084536824708b20e640cf837308e2082c0fc8203046a0d44381817721a638fa0bbc17702f6004400a84d709a202e404d8aaf15664f6c3848391113a3d340dc948d1b61230e71c817702f62a9400884d101351d161cc8459033e0dcc238820b27c22a84363839908b2067c1b9847103f2091c9f0874516b22f84210815f079a1c947c5881511720d4437288ba8e8b1b1c1cc8459033e0dcc23881f9048e4f8437388c30e89291645a88a10e31230e10586e727b2227c42f8a8b11770f349f1474596862e2c210815f079a1c943a293e28d8f0e6422c819f06e611c4101820b27c2291c1cc8459033e0dcc2388203041e1b1c39c81f90416074ca578a510ee629245268717114e21842cf8a4b0a262912363c459033e0e641b98471041607e4101820f149e1dbc52844159256006a0dac9230035067e7b2819e8363197492f419fa8d651dc2178f8320762d340cf94b1044e22ec0d88acb1662162458f41b1a7c23e0c81d8b4d033e06c437486f5162d06c69f0824728d651dc20a842f1f0640ec5a6819f296222eca4488c31582) (ReplayFast.packedGroup 6 0x1bc220fc4e52599017e35986b50b7e107c02f82870c1e32fc05b91aa8c1f323c02f45bf80be0a1c86b805f0b7e0a3468e45bf80be0a1c1a085bf0c0208cc0188c6e8b7f1ad402f8287068208ac396803118c246ac35980b6883f46ec02f436f81b63cca185c5b5195107f67bb8fd880bf1ad402f41f5803e12d483992ac81fb3f6477f8f1480bf1acc02f40b5858e140492b405f80be342a048d03f209e185a02fc6850d3a017c2ff860104e2024412680b500620a7c8ae40b5816a1f3407e8c0b189231840b4c02109724d6207ec025207e1e943d48f050f3a03f465f8cef1846434464040fd86de0db41788c4f01fa05a425c8c190b7e303a07ecc45192212e495340b5989e164c31780fd00524e040b48d068123017c34e85ff0c0200d424c84d31f8202443e680b5015e40c207ecc0b18ce00849ab40b58d3a00742d286dd06da1b841b887690ab640c405a8aa281230dbc1b680fc80bf1a743428cc51a16313c315805f03ea024405b917719dd0246627836f06da0d0c178830b18f2009404587ad10f60a1430780910c7507d6627801d083e1d0c0fe93f3109e21343d38f0503e907f662787d51e0a21240fe90b127e6213c3d3903f0d0231220fecc4f0e8a00a404881fc8fab2134995474599023fb466d47438e86007220fc01d083e1d0e06490d4883f313c315801d0e8621d443e8f05098e07d40028c8109663214858903f083d00162798875109200120fac1f5207e31247908037210d1d0e6278ca9012316d4048468189e6001678282c70bea3c84055858f00090c2e0fa801c812300b4a50405f8d3a342c66280910d0a0dbc1b6830b05e2017c6228c0f0b7e21d43d28681207e302a340cc4f102632a22dfc2c7189e0d0c78288491e423fb460b8037184e177c14284d90959017e62780210d02184402f889b263e12dc54f884d0b6a3c1486885be8d03324439684f519de12e4a2f91cd18f1017e627805f22c24fcc427884d1f223c1465490d10b6a16fe3a18c4880bf313c25c805f0d023c8416387b30f723e444428ca91a26305c3779339081f16a4436885b0b7d0c2e34e8d0b198a1a14627862b016e1cb46118cef06161d0c01885b518fa44dc66d430b989e1844279862b016e308c051801d083e18bc859850b00aa1eb43d38885109e1f3499a85df0cca305c2bf8589057a3de48a18c9283eb035486a4091998a1a743428d0b03ea103c6928181189e18ac1b7836d09e618443a287ef06161cb4630841f016e495c1788a63006e2d944ab80911f7d0c2e1dc862b0dba1b4c3aa87d506161fd47c8863b102716d43a147ef8c560d0c15e82c704fa0a7c396841e8e8b313c04687ad10f61fdc31e87450625107e62480b718c1103e1a1840f057a51e4627862b19ae0b1c63f80b70e5a333a207c181189e18ac1b7836d081e335c3968ccf016e0bc463f8b6526a6298c0498c5e881f313c315801d03a60dbc1b68467081e0bc405b872d19cd103e1a1834116f22d945a78b75070210242258b7d10461bcc3ff834883eb313c34e834303ea103c307861124f6335a0fac343068222dc56c81f5083e0f1c1e68ad4883f0d0c1a08b7f07ba2b5a207c3430682103c20f8b8916fe1dcc3bc8b93171e2e4438f86ed2766479220fc40f189e1a143f7881312ba205420f842306161fd47c8863d10b22e543b98ba892bb1a1439c87790ed618f44af895d148a2e6240ac40f0fde204c40a8f43172d20563b993ff1e862eaa409c813102a228445c91e5172a1de48648ba68fdf0d045c087730ef22e1c5c187ef1709103e00e81d306860d042078b7f082e2e0c1c6896f889622fe41188a10e35103e00e81d3189e1a141c0840f082e112c411881f1142203c8f288bf0e721dac31e896f12e22ea4522c87528a6494a45fcf43174d103e220801d03a60dbc1b6836306e20d0c1a088bf081e335245fc3810ed62e4c5c78b53248d22de1a18341116e0efc8d748b786860d0456a83bb15ad21668f2889f10be43223f7c7250dce51643a043c58e3e1d020fac3b906da0d8c1a183410ee61de43be847117562e445c28ba5078a2b940fa858916911f561a183411fea1d161a1834107820f4c5bf474380625282378cf05259d1a4e27a92568d031cb4640462f984631846708cdb096e007c54f46239052003c87484d30c46125c24c8531210917a625c8023007213d43198519246a230c9ac884d04720e3c7828743014e1f8c1fdc42502463d321d5c4b9118505ee35b852882ef05dc1cc8a4702b505de0aa817b073205dc53383ab08ca0fdc1f282250b6a17442eb8c5304fa0d04928860b0d661a740778a6d1d8641046318ca51982338c678828d031e4c3a0bdc39902ee0eac22a817b07f20f941a08015009a012483d946b25e6216438a8aa1158d0eae0bb83f707f200ac05084d307ca49ea1d2c0271f02124a166c48108fa1522114c2290e060d04a3393690e8a0b2e39b8ffa85274ec445d420fa7920e447af41ff8cc61a020bdc77d02ee0fe41f283fb077205ec56081ff041e2c1c5858b0915ae18d455793c8841f07fc560877d0ac605dc1fc83fb0772083c59b8b1516721f54570420f82ee0fdc1f28a9103fe2b043ba856302ee0fe41fd83b9041e2b8c56f8adb15ce2b943758a52841f07fc3ba856302ee0fe41fd83b9041e52bc58b8a451631083e10793d9113a)))) (q (q (ReplayFast.packedGroup 6 0x3d4a5a3c30708912d0e9e7889c968319148314b3f871a1c6a3edc16f086a1f6a59ec3931eb52cee1018ff286430e6c1908470967310642244b37872a0fdc2384b359fe62cce1dc81ce96630e342278f5d26452cbe11d8258965b4b1404644b1a33a12c2595c39326452c9e8d680be83b3045408888fe82bf057c0ec8e3090032a8415d933f1cde060c72146f78dee2002592c70d04820fea591c8a123c9048e091933a84931c4c124837c964336f43468dc8963f13a487f4b1d8c321a5c33c4b17a1a20b1c28091da96271ec49534b118d521d1c32346bd844609fa2dec5bd0d7a1702570c72522d52956017905290971c542b6466f8486212a291c0272631117e27a8e788437083403d42138272156a0c4c66f0f05045e98c8f95251d038e071818f031238c40438e3f1c9a045c71c82130d1a2c5c72941178312063c718811720da358a109c189031e38c40438e3f022e358c0718e4d225e29541468161005a09c46fc8fc50b6a175c43a8e431caa4e0492d8e4681c7045c0c781891c62021c0c08e3f1ac6038c64e8c9902aa168c109821b08be10bc83d90fa80133c14308880700123c82234c24d274d07d638a8713095107063558503245d045e0c48469038239340438e3f031e38c40128ae11bf2045c72984e52501045e06885070a46390c2d18e39193a32641469319208e1a7c72a81f51c8e0a7408b4ae1831e062471881c11c9a168c2348e39004a021c01c8ae11622295498c87a51e0a3c8472a85052036134c2718e4325ba391c8af90b8962307040c48e4d031e38c42d180871c7e48c426c82b71e392b8601c8189038239342348e39004a062404386ab0d3e295472a85a7a6323c1c79044698382062472686b7031e062471881c10b4e39320e0cb11010e38fc57082b10312327464c8b13031200940c78e31010e38fc5888ae1163a391c0e084b9213237e427a88c302221fe20e0c2b119321a1458f8e4309720434067846903812c7658880871c7e2b84158818f031238c42318c9d1932060425b8b1d0d0a2c7c7218e2b046e166c08680cf066e11a410b82631f552c7e1588c9d1932440258ecb11010e38fc57082b10312327464c889b1c562c4e8808e4295c32c440438e3f031e06247188b131c862c5c5708e47163338ac44d4ae18312063c71880871c7e2c4458b84f115c12c5e3428b1588ce1d448924ae183122c4c7218e3915c237e464e8c99010e38fc0c78e31033e0a1c08b4b13a2a62c42570cb1103122b848a98e4295c3009425c8ae09623062464e8c99010e38fc287805d031e38c40128195030229545888e43162612dc723922d1c721a3498c87a50f4e3c144278b151bf203b427a8039014e4284868851b03560af472a859b0c463f6c10b83e704fd2c5698c87ad110a21ec146868d192e326c3e682730bbe39542788c1d251a184478a847b08f21bbc332875927f52c4e0c4808714aa2c4c343868d1caa495471c4b13831200940438a5516262c449168e42962706240128fd71c712c4628784b926120dfc6fc8d6f1c712c363468c4e9617177c3e64b0985f24b2a123c751048d2c1e096843d1ded2c161cf856c960749e40504b01885610b47ed4afd872a0e6c1184afb885610b4142474b89ba133c15d874b0c992bde15e889295eb41f437147538e8e1d347fd474b8e961d4c7fd4acf85c63cf2327c2a709da187c327803122fa42ac3ad83f5159d2bbe0618ca287e3187c92583f095d708e417e908890af09043318f6e8d8704c4a32454390ae217c361854295d310bc0e84ae784720bec1294ae5883248f2418c82f10a220c43d1882b1e0a39a2571c26914bb29743cd807c90fb09dc14c8dc290eb0a3478a887510fa3c142638f2100024c62570cadf250604449658e3505f20eaa56fc03909ea008c25c90f295bb415c32644df89be05fa56dc61f09da138256cc38923d90ea639283a895af06dc852857728292b5688a90a495a715148294a4d851a29347414ad18c520ec493d4a4d8ba20a1c12382890ea23992525ca4b060a290a520ca41039e2932567c233072e2b3637f83509597187c855909f09da45f42e884330fb6193a564cef121c61f0a1f8c61f09d242ac2ed803507e12a360138a8c958f47dc0e64ac58046425495345f780b217dc2564ac3854e3cf2560d2e102da504255ec0e918492abe1118602954717fc3ad4a9189ca4af2546d1692525299e272889494c71a249c24a5389ce4af2527c0d909ce3c7a523c4e325990b7628682dc948b09ac3ad4971807e4fd4033495fa4aa3a1a4aec6e7276922de0eb924489af135c079482783ca209c9234859871a079491d92d8826f10e409b484b88724062424c6f307a60d22423c1e7089520562018813840e3c4209dc13b25811fbe09581768fb70fd48fd46c38d861d020a6c27726e101e603c804d0096314203cc07700f209940a647d589ea13cc6da47c78de2183c6734745896a0432370c4b52635183e3078cc5108e3472307c60f0e8a1d0c37886d306c61b841b8815b0a924c4a3a2ccc50c1e039c02f90468c5f1844280884a8c1f342c662801d01c2183c3a2862e8c1f33143078687198a007407087430e8a31246058039097234ac91a4745982233123a1c7c719891cb60728f088de332ec66246819e0e479a261d007098518be3ed8c788c1f0b5468145bf8072) (ReplayFast.packedGroup 6 0x169444f847110be20425d3c4dd0d76133c3238c4f11e2237412183170906005c26a847f073e2e9c62f80b928624aa496388e5119a04c447083571dda164447a43578dde194c4738ee711de05b442d8357113e1c6a62fcc4f09ba135433787130e224aa46968b8d11d92e9e35d8c4f11ba005c26a87810e2219bc05c86bb11e21e043888c4f0906120418b88dd087650843b086e30dca11fc7768ba711b609ec5a14bf18d762fc2628c8e50c6223b2624c0b704ba3a52622c423161f1cac264c4c923c9237635d84d509ba237433f8b8f11e223d446a88ed11ce3e84460886f11424f7c47288ef23ca089446b48dd8d7623c4587877511b92f9e583856c91bb005c009801911aa23b49d288ef17ce1b9c47684dd09aa194c33e85fd0e2e237447288a50a2618c4446868e97cf1b9c88e88d9171e239c38b889d10d6203c9ef88e517ce088c4684c278a261a3a5c7c48308fe2e3a587c8f10d76236c46a88ed05fe106426e84d511de1b9c1c68c270cfa09142fe871925622c3a613c38d0dce447446c83c12441308e1c9871898330e4c1c589e2981f1bcc37389bc981710cc85546638cc6497a604c24328612ffe4f183a7139d1aee3008bff07361df43b988f50bfe017c00980170032239c47788e5274a194444e886b10ae162446a8583119a1aec47043a78e4a105c1e083a6968723bc46c838d0e32105c1e08b42980f090c9344c05871a113c41188a10e321b9c3748a209807382c2598e0c8427120423f821297ff2ffc10f88db11e2235ca5388ee980328844ee8a1f294e26da5ffc6010bfe2e9e47888e711de239446d88d10dce0e3431b85a90e324ba42dd4ba1974226445d3898c97432e8431a863314410c5e1358316961f23b4241847f11ca180c31885f90ca61a4234ac48308fe0d7411c823b17a6235447388f51dd6194c926433580ba3d8218bc8f1119e0bcc241847f0d6a23b447793c9113a22947c3888d0d2a0cd43c088f51f42235418b88d10c6a1a443298eeb17190cd635a848308fe1dd48eb83348d2b23c435a88ef0dce1dfc34a88c9161e23725e9c48308fe08e411d88d51dda239a587c8ef119e0bcc9328bd30472235234ac8f10d6a1dfc388878708de00640098017274a233c47688ef05e6133c26a85250f8e2c3c46e8bd30a26235411c93c9114a223417986e71ec211f423f86950c62389473e8ebd1d9206cc8b14bfd82b6068c096948295d304b45744889911622244508f87279226a47d08a2e97f722a44488b4697f30f4c1e089ac968f0e2420b83c1168d2fd620b83c108912fce4ac83d312c12fc62d08d1097df109c7cb4bdf81022f7a165c43105952c4601192f68c3b18745884b07873e2c1a565c29f15952b9e1c48ae697b3143c5ec4bed804e123a1f8c2b707e12fae2e3915497d3175c82643a9879a0ea25f3c3cb1e891a6e282869a85db0c6ca28405385da014a5f2c059272117de28485f68ce7183c65f431d863a19ca054c01f01512f8e2598f0a900b09444024be19a6241525efc4ef20e12f6631593088387074c0e1451589fa145240ec47710392f5e05b80f097ab13745ea4b0f802e13541ce8b0e97ab0c9413f4bd3890611fc8eb4bb9977227ea4d2c239047626925e8c1b71c612a96267847f1d564dfc5524bcf8972366a5e6c24111a908265e682090422232a5e6c013002e0064494820527492f2e1f282288597137426d837708560b2a5e2ca03090e28825e0c9f91446121c50249a39346121c4ce4bbf928e121c4a14bbd93e217fc4b14bbb976a26f42b1810f121d2ee62438a0e976f287424389fe976b11f424087050a912ece4da811513f507660ec89b3021e241a5d8c9ff022a26ea0afc0190302136c0be89d1142e057c4a84baf927604544a14673887619cca1043f588120fd25d6c3050c663a525d5c4dd09aa2ea62168e22974f18c44c44ba589ba09fa5cec4cf00262e725d1ce3f11952e8650e863714552e7e0718de2973b0284102809c8ce31bf42a4425b890611fc3388eea84ab096c1ab8254817702ec0fd80be973710ac14248498e221cbc7fd47fb870221221a4c7fb06912e6623e8d95172f11f423f8ebd096e3ae25cac013002e467a5a9c4db16a52e4e345945c8cb73c14419865a9723007c7ce4b8f848a17e25c6c8e70cb223d21fac3f505052e2e2ea8ffa971326bc1e389c2970f47144eb4b85970a0ef41e08990970b25fc1e589e49707137414143c3878625f41ed89d087870f0c1e389909703133c009809d07fa026a5bfc4cf00264df25bec8d70776236243fc24f04a2008c56f848f008a13d434692370f22430491a884d0e1a21fc1618f0510e6431485a4b7b8d16510a5bcc3fb0fc6094a246c4b309f6009c24692ad0ff220ac17c929a96eb12cc6694b738dea093c419884f15812dc60aa928a96db24844e183cd13c92dae02784aa96d310dc21d828496a700640bc83f302fd2d3627b80450366029c8d19008868b0d140818f6c8b572d4c0c88b4c816b14341758b2680031a2414680b5058e00042d54b67805e4962337c39f0cdd0f1637383c496cb1c7c77d4b63871a4c8c5b0cf5d16712d7e216831f16bb082c7f94b5b87b20f445ec4b59832a37025aac29d27352d4e9818dc6969f1cc43aa435f8dce48f438c835f1eb52d365a6818f1bb52d369818dbe9697012ca524b4987f2)) (q (ReplayFast.packedGroup 6 0xe34373871f083a1c6444e88a91f0e22443af86630ca6266c17689410b2227ac2b0855d120a27a48f1811307ae23464d8821f1301233e3bb89f70efa27541808981044e529c4d848c188920f5c1e98981044e26c2264c1f914010c5649783d1137907e64fa8487143d026e4828487121501d604d81f900ea1374241848109aa1ddc3b68b3b062a177c33c88ef071a13241a086ff119e23b447a8b8d083a235422488d70dc61c74398875f11b223041de88a111a24c8c47248d7999a09ac81082270c09235641188a116762cfc47748cf89922cec03a809b0eee07e44e944c9813601d43b688f511de0c542ef8b3b013601d43b68777083a233c5d388e30e5623b446b8b8d0991233e47788cf11ae235459188c091ab2cec20e88ef071a0c542ef809b00ea1db43bb88ed171a23643af91e527961b0444e83cf10d623442f2827b1799233e59d841d11de235c1c683bb27950c5618a88ee8d770d0437f86e2862b0c5403a809b0eee23b218ac8e711be0c5459d809b00ea1db447a88d7119e10748f29343114a0f3c5be87e911a209ec57588d4862b237c35d87131676026c03a876d0eee1374241848109aa2e3c33f87c71f920c5446b88d1079e073a18acb3b04f60c545be8e8a8d772cec04d80750eda1ddc0fc86bb174e2e3c47188f511ae194c20b8b0e93a71aec10f8ba691bf026c03a876d16761c4c37f848309020d04371873117e21c7423f88df113a3e1c47a81b10ebe41bc46a48df967e2cea46dc3bb27fd23364e689d30362265a465c8df13750c5e511921f1395026e18b8bd30032004c00b93a503f201d46888e2d0136235c1a086ff10921e1204dc1f911b623b446580750026133c04e809b0812238c1dd8b311d610c5e466831691cb089c47248cd8032004c00b93a503f20bcc03a88cb11ae0d0437f88492121232e0fc88db11de0e3403a91e5115222447778863119a23643ed88cb03ca0f4422648df9382120c23f81b10ebe265432986591dd626e2339c3bb10c63ac4759881f0d0e4ee218bc1f911b607e45e98e2d1a22237c03a867308120c5c7458eb111da2cc63468eb3189e1d4a18bc8df0ce62f4c5c081d3062e238c03a840911b21cc43ed8b41119a239420d8b3111dd238e46c88ed04f60bfc46a431783f22f4c71680750776238c18b87530682235a18bc07511be19cc20487550e5e0c5a339c1f917a638b403a848308fa12045d386731f921d4c63f86ff169e2e8a63fcbd3174e07e403a847d0ce6004c3c2884918cf1bec1194c519192479438c86eb136531164e983bd13252fc620e841713a52f4e03a876b062d2ece13d89a0974f234418288ec97473a2c46883bd11b12e0646f8075035213741fa48e380ea1bfc46b4317862e238a59dc1f911b5237e59d84db08fa232c46f805f0ce651144768d11189e1a340718dee91bf00640098017274a2e040fc88db11960ee403a884911ea23bc20e8859059a237a5c0c74f00e92cee03a84db174651144658b8111ae2cec37e811511bd2cee00c8013002e4e9459d8074970300640098017274a01d437f8b3b90920c5a478c8a90e35238637e884891931bf416643cd976624a20fcc0750026005c00c876f0ef607e21abc42f025a3d52121c39104763d5a03ac243119e0f3403a88f111c2235446488db0602234413d88ef0dce0d5a464c0750026005c00c88c891c3004c00b801905f6236c464c7730efa07e647a81f927491a5625a8c66879b23c412188cf11de0e4434a871a862f23d40fcc589119a160c10988e080eb090c2418481188a01d40fc88cf11e223b446d83890f0223bc38d88a5115222344488b4711b23d1c88e87030ca62fc434841f9899e137462281f907ee19341f2801909b60fe40be8b8100ea0c5c23388f1174e232c72f8dd5030a38ea0fccc45079a0e5403a835103f21b9446a8fe711dd0f366228395062e10b423880750486233c47885a50efe23bc5e98b1a83f3090c46740758486233c4788c4504861aec1ca831709ba133c009801711da07e4181842d11a20fdc113864718a2239413d8eb30dde23641e6872511963e1459d88cd00ea23241c78da70e7a347c12781231171311663f88f1181e090c35d88cf11da23bc46b93d90606227c468885f188a0f9c86488d8988b090c46788ef18fe23c446b8c8511da0c0c46881f90d7609ec46c872522d61a243468c451d6223d43ba8d10990b31fc12188cf11da0c0c46881f911ae23c41e3827b11b131fe12188cf11e223bc46b91e50d2b22747c38695163531e63438dd698cf12cc6bf4bf397e625d2630ca21136e0f4c4ee4bf198a223c235dc8cf11da0c1c46d42438d7623c41218bf118c1318e6318631143e073c4db4c639376073c5144c61848623c435d8ba6931b26341ed89ba98bf25ec0e7898e97e3088c6284ba791da18d446844158026005c00c84150c6224b25c4c22517412d0e2418481068245fa46ec97f07a625ea42dcbf917110d5e5a188da848723c41218223044a23bc46888d707b6073a121c8f111ba1aec241847f174e090c1ab8eed0f012046388878086af232446d88e511ce0e2c3778ee710b6227c99188ee8487137435d84cf0c8e2fc446e8243062e11f41ab9431016e3a5476394731d7d0d5e46e842d07362e9c47886bb062e120c23f88c911ca1bbc1ab8eed0efe23bc47a871f1656) (q (ReplayFast.packedGroup 6 0xc721a1cb2f063b25cc03a83290d521acc05b831d1352090499b82710d29096641188a10e36209443087e70bf6289430089730476096425c859e836b0ddc4f6836313aa0d0c1ea89f5071a0d64200876b13ee1de445f8013002e00645fa844d1dde27141dc83d912821ccc1db81b48ef327dc4ea89f5071a01d426e8013002e00640e981e503be06d44a0843d025a1c6c454889117ea271439981c982de0edc0e483f3016209fa1acc9d513da27d41c68013002e00643c1877903ca077c0f381b5128224141ac87db136231444e28f5d10c51de64fc841d13ea0e34227882311424b6446489e887ab0ddc1b1834307aa27544f689f5071a1dac4fb84010b061c6c44e88a9101e22443e78779128249141dc83d327c226c23bcc37706c627541a183d513ea1dac4fb8401071a1c6c44e880f025a01d40fb87788f9f01d40e981df128204b43bcd2ff12c60c0417d8981133609ec1d389c48c87084c2b24583890211fc97c44018ade27543b589f70906120420083d3078226c44e287051e8d10064f689f513aa1dac4fb86e7120a308c4548891114a1fa40f3838d00ea120c240923f15ca112c4a0899b082e3ecc4e282ed1e8e09ec38088d687ab27544f689f9083a27d43c1838d07aa100448281e712dd10064f689f9080227a42af858288030e3420e8013002e006496c8859113a22a40da8891248e077c4a087db0f9e27121eac9f9090211fc20088c907aa0d644d883bb138a1f6c4a088ad0b2227aa1eac3b90026005c00c81b507a20f541df89b11302271437f8643169d1006464856e86870d8c1bb878506860d8c1bb878686870d0c1b189d506ee27b44f989f5071a004c00b801910921bec37f89ef1362479444f88a90ffa224477189810802271413d899b05fe2d8c77783d112821f6c0da434386c627544fa8341068626c44e284018776073a1b1c8c10ede23043bc88d111820ddc03a84cf0026005c26a80190a420ffc200834106c60db44d88b5d08e2241410288d8880327e44f989f509ba135446f8401133619fc32e82fd05f2258c4c08b8f043e27c44d8824123ca22744358f870bca1b040d844019182234426a8377099e14844f683ff11ce0e6c47143ff80ea133c009840107fe1d4423388ef814229b2473c8c106ee27b426a84cf0a42234403a84830026120400b88ee91bf23044fc837713da27cc26a84cf0a42234403a84830026120400b88df11da239c477cd310ea63f2405b8b5f11c601ec23680f091db120c23f86530cb23bac4f848e787361374241848109aa238c7e492a91999238e216807508e207ec2c4894091bf23044fc837713e6135426785210e16234426e84830902266c33f865d199a332c3a98fc9016e384446f824d171e180c2da8ac504e2361246fc9f513e601d423f896317c208e41c8836706e611c45ae8aeb03f624143f183fb128123464688074918301d446088d1863e238a460c8d113ee23044fa86e7086201d446f8b5d120a308c44e880f11ce239423848e780ea136c0098017003207ec1028941036a05e41d48ef513892396240847f06d2156a46fc9f7118227d4373877313e610c41dc846711ca241461188df113e260442f863508a1239646888c113ea10c40988177166a26c2468c9f7118227d43b989f309aa0ddc267852108621c4403a848308fe23444f88eed133615b410588d512c60bf411c860f041e017447180f301e23fcc3a580b691c72f5403a48d191820ddc3b984d5099e148421888d111aa15b246fc013002e006459b83fd1362236608781b491ab01d419384dd099e01cc1058ff301e203cc05b82bb0c9923462ef88c10ee6182a460c37713da27e42c189f913da162410989408b07160c4f54377918223544fa88d913f20ddc1c68393070e275448289b102ee04c409689eb0b2225021bbc9f513e627e403a837713aa0c9c108877b073627dc373871f0e32227444f8f8710be3e844cd842d08e20ee43a0437793ea27cc4fc84410f021c6c44e88a910d6203c44888df11a227141a1873111c60ddc4d848e391a2271439883b913f2137426a83cf130209ec5a0867f133627bc5c7885713e10dde24184810dfe0e5c371822506f60ddc36348d187760ef446848df883a112417f83051336260413d91f51389236646089f311aa27d43b689f70eea2754373838d0e32227c46c88df10be088c4c083d708a1237e31a8223130123664fa86e7071a1c64452888d13e627bc31889f3090611fc3018eed171e266c32982ff0d2123564fa88c10c1a23044f9896311aa27543bd877513ee27e437393c90e3e227444f8f8710be3e844cd85a1085a01d418f89f7042223044f988d90e7e18ac31a8a6d053e260246cc9f700ea084446084dd099e004c00b801907722d745e1807b072a03c407989b1016e0f743268093036923564b18391118227cc183860f119e27dc3b689f9083a1c6c4548891089234c43a983b90df623544d88227169e26041de89c491ab0ee437d83bb079e27144c08645169d233e22089f30e724f244088781115222445a389c50e662d0c4d883d31ea1230646a896313ea0e443be87770ee227544fb89f9083a1b9c38c88a511521fa444888d913de233c46048d992c616d4304825b15ce266a46bc9f512c62604a56899b04b6182246ac9f5049a2ef403a877d0eee1dc44ea89f713f2) (ReplayFast.packedGroup 6 0x1a14239847f0e36227444f88a710d6217c43081f9118e24740f2923d15ca167c3a0835d132a12cc28886c10e421c8c7d985e710123b420fcc1b50246049c0f381c9294e077e3b5847f142a24bc4de81e507020bb445b844b129e106410989a91416096c512849f08263aaa0e4c12703ce303c0918483090207e418e8a15137a0e041b189cf0e663d1c21b870103be0724176c4031045077e091876b00ea106c20c894f13523ecc12d82ed0c11072603a84dd08960ddc0e981df121e253c09681c888071ffc3fd43638ff61e5445c93e2863b049c0f38c0f02460e3438c81f9024e079c607805f0e22120c240889f10be0c7438086e30e3a1d0218ec89f0246049c0f3885f0ffa303c3b5874108a24f8c38e8c010ff618dc4d68c5f07e609ec1db8995127626d40ef8ae483f3049c0f38c0f036a048c3b5848309020c7424383630e0e07e45ed8f470e362a3c1ea43638486048c09381e7063a01d41b188b51142100408991e5121e080435482f300ea180435989730602263c0498a6c88032cfc4de436380be049c0f38c0f0e22120c24087410e3a51fa18ecc0f140226cc1c68719113e1ff43fd41e7824e06d402f812303ce0c741b18bb9080628041c686e70e322274454880f11220e9c1ea87330801100e0da81f90dd60e3438c889d113e22a4407885f11220e9c77d83d50e3a10061f783b7177e077c92243d5938e121c4e543638e22120c24087051e8e1b8c38e81f3143e1bbc3a08363115d0dde60c8846863b079c18e81f9176a280218ec12303ce049c1c686e70e3222a4448838d036a2ed41ac88b706390d6649284871255079e09381b502461c442fd8b430e3a1ccc0f381f30032136c0be8a15125e273c0f2841706b2243c60c837686b3289449780750902005c26a86c31416127c55281f70b0a253a0f3c1230e222d0c3998703024e090c1ac81e71f3e089420189730602263a0f3c9cf082e28544878c1903ce0dde225881f06c7203c5ff43598e222d0c38e81f3871a2572093c1230ed6090c3888a2d142e0e3438d889d113e22a440787fd1122049c1ac836313a2105c22581df12a210f498089bf16861c740f943638ed61c443998b43039e26fa1acc76b0e2213741ac89d10e662d0c4df83cf132209ec4d582fb0d7a25d21acc3bb170a089c4df4127836a017c3b58a2d142e0e3438d88a91122227c3fe889d101e1c44241848108fe28842438a03024e26fc3828f470dc6274438e876303e60ee41a1d3e106a20da494c41f3882e3e2c225815d03a6077c0f389511cf62442093c76b1dc62644980833910d60e3403a801709aa0ee422283d1077624c44e8873304f60edc4d58951017e0bec4ba85ff144e09045928f6f12220b1c1008e048247017c0da812313ca23841b18b868247276c0da89e30e12090c03a87390dce0d644ee84870ca2275c44e889f114e22a43fe885f0f26049c4e1834320a21c149f1897f07722db41bb8f9f03e6240c10f893f1832498c091824f12c1049e4ee848713ae120c24087331e8e10dc38289af070e4cbc4bf827b260226644d789dd0912121c1dc83dd206e24840b7893f084a26bc1c383390e121a140098231049a17fc18989df0fea0904592806b101a049c08c43598dce1ce424184810e2e227c42f83d504b317547a3424380be06d423f825913c60d642fd89df06c6279437386010d6a258474d84b504850f564f286e713860f549f1822717090f564d790c913850d6612c89db036a278c02f8075090612044ee84870dd2275c47089e50d3a194444f88a710be1e4c1ac870507aa3d1c4e1905112fe4f8c1dc8b6d27c207cc10f8903127e25840308c1924c50d6602f848713ae2384328889f0ffa0d621eac05f11c227944f186e9090612043828f47138641444bf93e306ef01d41dc8f1116d90d664f2911d068726bc42d930084b306d4241848104b2074c3b58359142a285c1c686e70686283c38c8487113e22a44fd87fd11222fd44e48f470e0a26d41e9932f16722ecc4c34343942a1dac50b86e7071a017c388807506861c644fd88a911222fd44e48733086e2d0c4da83d30226112459c83cd1212106c4d08945016205bc9e24359836a096423f81df06b2253c1098a0b06ee17ec512849f0d6a3a6a1bbc35904b2077c4a781e7121e04b40f2892f03a601d497f807509ba120c23f86b50d521acc3048a6d1dda47a21acc25903ce077c0e9838d0e3622a4448858306b20ddc21e86b50d521acc05b81d1025a15b21bbc38d0ed625445fa893d0d3a44721acc2130abe23e218ec643177d096602f81b504b228541c6831d068627ec3758719115222441ac43638df621221acc44d089e1dac20c8417142e26844e483d704f6261a1a1ca15071a120c24088e10e02285c7a386e713921c647ae8bf4863b28541c6805f141e121c37489fb11c2301438c835d0836106444e8945134221ac109825b140e3cfc50842598ed609641c4838d070225cc51689bd063a273c1e0844d1042217c10f8225131e414450f431d8e22120c24087331e8e2d0c38284c884b31dac12c844d1dde113c1dc8419082e0c744d58939132e0f6439983b712350c763b58259089e105c77780751f66447449e821324c215b212cc1b5104621bc45087e70e3609640da8a1f090611fc18e8a250bfe3bb44b98ae713510c761a184b52672)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x57c12c81df294e28a20efc1c90702048c093877502be09641dc834706860d8c9e581df23ca106c20b889f0226045442f84510c6a0b3c1bb83c107e6104c48d43c180ea265c930893c86ef01d44bc9261126d0d8e1c086f90772044c48783631042217c08a892f27c611444e783f305d90d8e03a821f089226a420d9261129d0d0e0e4815f060e0c14599898f044625ca167c8fb11ee0fcc48042598772073c516421f85fe2ce20afc123036a0724093877502be09645158a2d13ca0e1c10f91e507760f4444e88a913a224c43f888910e6609ec1db89ab12a20bfc20c844f0366447432982ce84b31dd412c89e307a6087a18ec47f05ef38bc75842598de60d1c03a801709aa087c1e983dd10b62484399827b076e081c04980bf1332168407780eb05e60c8c02e880317e5087e23f8e2f275d057e09181c9024e1dd426e84cf0c9a057c12c8eb3043e0bb65148635131d09661a383db11b9087e0e781c883cf0c6c13f415f80ea28ac51689e513220e3418283cf1ea24f2c745897508320c6c4d541278392048c0da807509b6133c23e84d5003214843c38431024e28ac50b851304b2119c10f83fd07ce24c40f3817d02be20041ab421f945a0ee43c3846708ca1354267852100ea1374009864d14da3d44050897507d2235410f4259886201d426e848309023ac412c83c31e8e1c0413f8a0316be044c488425980ea0c945ae820983f215ba0f2c075064a2d74009801705d9049e0918787086213542678521039206d403a8013002e049c50a8a1305ee0c741928b5d121207941ee8929041209620f2c287068e16d403a847f1d62044c25981e5074a024c6ec431d94261374267864d130e18d41ed8eb285ef0d1c1dc81e507fa0fa44c389c90c6a2b820f2c1f90799049e0e481230f0e13542678521068e049c51483870e36227c42f81e508ca119c17b83fd125a07e45d842f780ea137426780130c9a29b405083e9219227320f2c123024e28a40e483870e36229c3c98787068e079417b898d039d0bde0da84b9024610c403a832516ba2434931894d03f611c4472856c824f048c3c3843109aa133c29081c9036a01d400980170a26049c17b8eb107ba0f1c1ed892f139e263c10280930e6609ec192832101e60edc26b807a85ef144c3c384db0032119c17b83fd07ce05f44978e7d0306393217bc4dd099e19344c786351da9049e0da851302461e1c26a84cf0a4201d426e801303ca119423382f707ce0fa409342f78392048c0da91e5113e144c0f2885f0f0e0bdc1fe81f9063a43244e3431d822a432448f42f787721144864863512f9087e3c384dd03ce0ff414141e7868e07e40ec8925022623da0f2c1230f0e10c426a84cf0a42072403a8013002e3ac41ee83c707b607941928b5d03ce0bb448f41e7890612047a387010add079603a84dd090612041e18f470e0209fc4c18b5f022623ea0e4c123036a133c241848109aa07240f384310eea14840f289bb181e26d44de85130e2e227c453885f10c2087c75882f712f60f2c18e42f780ea004c00b832516ba23fc0f1891d05db081412cc093064201ec07941e383c6167a10fc21f07fa0f9c48e88bb1359087e2338465077226ec03a84dd099e004c326897b14da18d4050873f07d21c944d641e58246079c3ba871116861d8423f822503ca2f8436c837902ee15b20f3c1c902461c4410f89af16861ccc4e1822703ca2e140f3421f839209644de81c9043e0966113871116861ccc09181e503ce0f5c1e0897c84870d9c1cb8be0843f072410f81230906120412182ed04b2216a176c9bb071a1b9c38c889d101e01d417683231d160bfc4ca827b05ed090e4dd84dd099e19344bd863507ae3aca10fc1c9048626bc09189bb137a0ee4241848105da087c392831d84b226b210fc3b9043e18d4111897a85ef0e9c4d642ed937a26ec241847f12b2182c1838eed03be2652121c3b90246079c0f2421f8dce0e34756871883cf1c445a18761090611fc7768b8f03ce278451489a712da0bec0ef41e78e222d0c3b08b8f08fe120c776873303ce26644d4899712ae2fec9e441e78e222d0c3b08b8f03ce0bfc17e896083cf11fc241871116861d842fc8235171e1ccc38e81e713c62c6c4b041e783be273c4b9838905ee089c4c741df8dce0e345b087188393048c388848308fe28ac51689bf168607244f28761071a077c1dc81e51dda2e3c4d5897505fe2ce47ae93d083bf077c0f2c2250c15077e3888b430ec2279439989d11456120c23f8eed171e26ac17f8227065e2e1474541c98e222d0c39989d1024628ac516848308fe07241138225132225d430583c906063bb449889ab22162aa450141c9824628ac0da807509ba133c00984d50eea285c29085131d62119423383f707f2049e32688ee82471dcc3b881b5024e048c0e483d307820f640ef83d704860ee43b581e517f225ec2008733086e09ec44e899510d60bec5f985ff137209040f38f6f0c0231820f3c6530ed10796240847f03ce0794382834283cf1c445a18733044e25f20f2c1b5090211fc5dc83d50e660edc5df81e5090e16144568a0883cb260c13d899d05f6087c4b241df8e22120c240891d123e1ccc7a38b430e0a0d620e4c127036a048c0f381c903be0794a5389b483f31c0416641e5824606d409381e70392077c1c6876b181e) (ReplayFast.packedGroup 6 0x7fe47e8995021e246a0f0c05d0efe17fc3c1805f08fa12041f485490d961b942b6905f027204840ee81e10e2e2274453886b0f2607940f189a10b1224e20f2ca19122607944a941e390ae28442c4894883c3289451789a903fe273a093c07509ba133c00985a503c21df40f186470c1a02dc536820d024e0a8c581421f87d202820f0c09b0ac6048c2d2878104ae1e0435a85a5059d04f60918075027a087c3c081e104ae0ca4167c2710391096e76c84b31da5095e009801700f62bb40e441e183c2158c04d421f83c204f41dc809b09ba133c3be864703c6158c09341e38efa0c8a093c0750026005c05b80f100f60e6c2388bab024d0786091813d0efe01d43c1832b03920ee426e81e116be2e6c5ae41e18efe01d43c1832b0026120400b847f00f60e6c23883752531072603a80f301e21aa499f413d824616943bf8783027a01d419586a924820a7c5ce413d80ea082c092c017201d026e04d85a50b05026e0da8123178204940e486b5178a132403a8013002e04f435986a9016e29b4078809b170e1df45dc8651113e217c2c48bbf085e0f141dc8ff31ec611c204dc1b5090e1b9c38f807509b600641c6841d0e32227c454885f11224d3c4c1809306b20f6445b844b177e07840e5809b06b605f209ec1250d6604943548123039213240da8bc50dce04945e0813d0d6a1c5c05b807501e222744078f8703c61c7c2ff82651436198c4d182f1286210cc5c383a707a9078e0e484c9036a2f143738717114a1fa402e812512d6182412d82571345072609287770b0504f634e812582462f0426481b509ba13545db8125027a2e1c1c6841d024e194c954867f0392121c991889d113e3e1c3fe875f0e3a1cac0ef83d5136609ec7718982839310741c689fd151622747c3875f062e1c7413d81df131226dc18283cf279504f609281230ef61354267852100ea1374093867f063e0ffc5af856e824f18345c78602824b180c26481b5178a1b9c0918bc10e3e2edc3bf878100ea18341cd8327171e194c5d58bc3077204944fe86310e7e22d445788a11f0e4c8c1aa924c824b2f14545889f10be2d92091c13d024e049426481b502462edc0e4871100ea120c240801709aa11fc30686031dda2e3c32981e3017e2efc3ba8761170e0e3420d89a305fe183c60286e303a6076c372809b178e01cc287821f01e1026e04d8906841b083403980f083c704f42d0821300ea049c09186030c1a04940da847f0ad601cc58385511fd104f609281230392133c26a852106be1e1c21888d50add049609384dd0246133c0e486470e2206d4241848109aa11fc09285210f0e0b3c2188343016e0d7c1cd88d50c061b1c7768b8f0ca61d8437186e50e0a078c09e856d00ba04e41b18a15142626d44d0894512121c2438b8339070e227445283fb111a1a3c34884b3057e38821b1c363145226f44a7890f184e0e1493187c511150d8e38b88a5114e22343c98c27121a25340f2c39324c5077650f890b141e251c1c981dd1eb1078e38881250392048c167848309020d7c0938603171e1d8437186e50f0e10c426a84cf0a4223540da8ba106c6287450f890b141e308c28988a710c2078c49583fd03c90d8e1b18127024607245d08711024a0b3c241848106be180c5c787610dc61c143c3843109aa133c290863118c626ec1dc83dd03ca24b21b1c127024607245d08711024a0b3c241848106be180c5c787610dc61c143c3843109aa133c29088d5145a24444df81cf021e0ee40f2893086bf049c091860c8687048c0e48787024e0c8e9758074824b13741918b6902490c8e03a85a10ac6169410f80cb01ae2e5210fc12709ba048c26781c90c8e06d403a847f0c1a0c8c5d0813d827a12d42598da2827b367425c8eca824b048c09381c904b2137426786470e2204f40924207a0be183209ec36900ea004c00b85a10ac6169405b91e101e104963ba8123024e072412c84dd099e191c38880750906004c240801708fe04f42d085630aba169405b80f100ba01ec1a18125040e180c1328eed0bf21d843718705043e2eec497421f8dde1c5c454889106be2484496891d12362ae41e9821e86bf1bbc38b889f10be0d7c4d7810f12050d7e1ec8450824b28b44f28931141a2444328838d024a07847ad4207882a18c451489e1040e24321a1ca2113ba287c485892b040f0e341ec81e106bd04f62b18bb500ea081c3ba8123024e072412c84dd099e191c00b80190b42157405b8a6d01262e84363813d039610340b78eb310b60f0c4df42598da60b320e4c76d03921cbc09381230e2206d426784830902135423f852104b20e0416788e11f922edc2648bb923ca144c4548eb111220eec1e783d107aa0d641db8bbf1dde0bfc2c288ad130a09ec4cf42cf89aa048c2678521024e06d423e848108fe0dc4306855b059e007463d8592859f06d403a847f19ea12d461780730ad909660e487110e5e077c0938123036a120c23f89b71376121c4d988e10c1e0bfc3018eed1329077e24184810d75072609381b5039223843b78b86839306d409386d30ede0b345c34127824e1bec240847f0eda057e16692f8824f11f4240812702be43bc500415f83922ccc0af412782be0ee409181c9024e1dd437c825903be278c4f091e5113e045442f93e308a224844e1863507e625fa0efc1230392)) (q (ReplayFast.packedGroup 6 0x21fc9ab41e586020bd44cc41e38812204a0ecc9af12b20bec4ca41b5836a24741df89ac836b0f441dd891e82bf28ac4f2830712e9048e49889190c6a24b204dc1d901361ad409186fb0eee120423f815e8247133c26a889503b21aa4091809b03c608240f28075099e004c00b8a6d17ae01ec0da81e708562d741f3821e83cf0794009801700f6048c03a87830ac6079c049820d13ae26bc08a8920841b08344de8a01022a24ba106c1e504160e24091809b04121c6c44f885f041a27044df89b3123a1c7c1ec8efa841b048c3c181e50dda076404d85fb04f6269410d829305f6045448d420b92b2259408a891683cf0794a1b41b580ea048c04d81e304122f5c0f28013002e01ec53680b709ba079c1418123013608240ec81b500ea136c00c809302fa082c3c1856103960bb417b82ff07121c6c44e880f041a247449988db123d083618e83bf16b5082e240847f0efa07e497c420980ea16943c1820b0411079e0918b8310f201d415a8a6c83c7026c09181b5002e006423f81e304b208a20f1c09b03ce089c38181e503b2017c0918075002e078c3c182cb07ca0e545ae8471201e2e7492041e380ea133c00980170b4a078c5eb80a100f60fbc7cf41e78d5207620f2c1d90c02026a0ecc12300ea13742678013002e07640f281e7046a182c12d87810efe193410881e100f6083212dc1e509ba08d4698809b0df6120c24080131c062bd212ccd0f0966340212bc7810efe0e6c5e1423583ce07940ec809b024617542e8827104de08d412b87850b4a083212bc075099e13543bd8521016e49045ce80f0846b01d43c0877f17860db416541e785e6183c26781e509ba08d4326875300ea079c698423585e6183c0f2809b0246120c240847f04d6095c12c87031a62182c371871d046a1e0419787311dd6194c12d839111e222443f59089062a0d744f38993188a2b6218ac39121120d742cc425b945e278c4c789cf17e20ef43af8f8915b108d604d825704b21c0c179860f09061204091826b1a621b8c38e860b036a01d426e8013002e135400c847f063e19fc2fc8379046a05dc03d825b1fc628bc4d4890f0cba2fbc03084b31b3d096e1c890332111095e091809b04d60bcc30781e5036a01d426e848309021354a1b895512e625dc4b687031a62182c371825b0f0225d418f86350cfe255c32e825684b71c744b682f300ea1cc44ad825b0ef60c7c4b489570a262fba12dc42312aa0bcc241847f065e2584775838d077a194c9dd844884b30794009824d0455079604d847d0902079437d85490136079437d84830c8a048c12c825b08fe088c30584d509ba01d418c867f0bf208d4698848105e6183c37187310e3a089c0ec87850b420c544bb895712b625844ac896d084e19ca18ac31513c6275c5548998862b2fc41c482530fc61f9c7c38823119a218c46542ff862a0c7217bc9d913ce164449f425b899e135444a825a85db259c4bb859112690b3e17e830713310a4e4b289d705f6267212dc12304b21e1404d81e50c8a088c14f81e284b3026c0f286fb0c8a088c0ec812300ea13742678013002e135423f877b064a148405b825917c219fc5af829f1ef9096603a832506ce0dcc5ae8471059a43d20f2c1d9024601d426e87810efe08440f28afb0641079603a81d902461e043bf832503ca08442678013002e135423f860b03c201ec5f08845112a03c20f2c36706e62f0a0f0c07509ba120c26a847f16be3fcc33f8f2c83b3026c09181b503c2076411183b903c9095e26784d508fe225412d41e5899e137432684d508fe089413885fd18be19e412b81cf145a28bc5148a2505da079212bc4d509ba19e423f89bf138226ec4dc863503cb196476984b51b55076609181e10efe1e040098d3103ca380c1a080750422136c1fe944504b2095c0ec86e70dd6280a0f2c12303c21e0423284550efe01d4108809b09ba136c2418481003207941fe8b3707ce05f439b86e30dca1c040ec8257925e2dfc55041d987ce0ff40ec89b3137e26b448e8293151507661fe801909b60f9c0be83b900ea11f48f2889d113e203c42f8257022a076440089c714060d5c1d48bae84af247c9f1893083cb048c0f0878103ca026a10dc335041b01d42d08bd683cb005c00c8bcb286d0786241801308fe07fc0f082f304d60aa4609860f0c1634c49c48dc51dd5078609181e50f0a133c26a889503c107fe241848106e20dec7e441e18ea2169405b8075099e29b4078937f056a09c40f041e5899e13543bd84650a420ffa0f1c0750026005c536821b24810786203943683930b1c093c02722d9026e04d86b309aa026c267943c8137026c4648126827b1c4ca55884a824f04f4091809b036a01d4241847f024e1dfc3c1832b0d521a7405b81e3039201740f0855f00e6182457485f906f208d40bb81e5041a07fc5048591128d08364da8589127507fe0ff89690b1224d20ffc3830ded079651781cf138107860da8123027a049c3c1877f03c6095c0da8123024e1e0c03a877f065604f434e86a9016e078c26e8c09173607820f1c47f08ce0bda0f0c123024e1e0c03a877f06561a7435480b718120e6c2ff805f027a026c2678013039229b4238805d03c2028459b82cd0d961b942b6905f027204840ee81ff03c6243c497810f1379078e38b889d114e21ac3c981e303c9) (q (ReplayFast.packedGroup 6 0x78c49f89151276089440a864b128e2eb449b41e38362026c2d2848108fe0454091855b036a01d418d815f07261c6c44f885f0426043c09281dd0e2a158409081d903be0784452886903b624844d78225102a27744bf86330b7907861ba877b0eea08441dc81e1123a24c44998b3717121c7c39f41e1877201d410f83e907f225ec4d689bf0c6a4aca0efc94d125a26ec0ed89e107f208420ecc09b08fa11fc7358e6d03b212dc4ff890d167a4f4a0dac48108fe06c4091855b06f2084c2b08715024a07742d28013002e01ec5f082d706ea0da403a80b501e1057e240847f013606c408a81230ab60de410985610e2a04940ee85a5021e01d423e8013002e253c48781b503be01ec4b9815f00c22f846b682e103aa076c0d780f3125e278c6ae819b0421077e4878a29140201d418d81d903aa076c49789e304220fe408989bc83b3026c26e84cf08fa12047368e570d1a1a2c7388e730ea6191c18b8f6c836b06c40918561121e026c109894f1452120423f855b06ea1c5409281dd0b4a01d426e847d002e135405f89a902be06d40ed89e30ef61dd41938257145e19fc077874b0cba097476341b5822a049404d81b10b4a048c109894f0ac2243c26a8017017e057c0da89a9145201d426d847d003237fc5ca8277036e395c71882f902f2066c788898e836b026c03a847d08fe03c419389e303b639ac84e8e6c82bf06c408a81230ac2243c04d8213129e169423e8013002e01ec4b980611ada06cc6a641238136049408a8123173104b604d847d08fe35ec74884b71d1d048e0d881230eea043c2b58075090611fc039860b1dda06d40968c1303ca077a096c075021e15ac039860d044e06d423f8483024601d4087856b00e6182c776805d0362026c3ba876d0b4a049423e815f16a607640ef80d714ee0684096891683b301d426a82f303c2135c049820a82bf06d41dc847f0906048c03a810f0ad601cc3058eed02a206c404d87750eda1c4409281dd0b4a11f421e91c903a2521c06587690e3a077c0af81d903c225b44b9825d22d50786167829313c106d623f8483024601d4087856b00e6182c776809b0c1a054402e81b10eda169426d847d003250ec5d28813041604b453b94a9201a05f40bc843703a104b61068931125e3b041074123821e15ac03a812d00e634c4087856b025a056403a8073024604940ee81b10b4a120c24087531f921834566809b0ef601d426d847d00321bec5a7943703c605f4a5481b4825b04940d88123021e15ac0ee85a500ea136c00981e103f20da41bd812d159a1d4c0ff81e317fa319c5a741ff8136136c23e801902f252a448a89270b2224ca0fcc11508fe11f4092809b036216940ee810f0ad6048c0f091b10ef601d426e801309aa056c97f836b06ce0e64306875317c21bec33f822b24c2078c10441e1890612047e481ff06d6056a091c10f0ad604940ee81b10b4a01d426e84db099e004c3c0812303c20c9c07992ff06f6084415a937f07d20fe439b8b8b0465078623f81250246043c2b58781073a06c42d281e118ee2f820f0c07509ba135433f831f05ed048e3c0810f0ad604940ee80750026005c0398d310c16048c2f88bab2815048e03a8073013606c42d2848308fa11fc775812303c23b12091c09b0f0201d423e82f301ae0c9423281a914ee048a0f0c09b0f0205440bb807500e606c42d2812508fa07841dc81df1d7a1a2c514896d1ea226ea0efc09b08fa3a4a0eec115021e026c23e81dd187e47720d8c10f0b050456087848108fe4be408789e913ea1bac4f981df05da049438b82cb113a3fec7c3871d022a212439889f9138a06c4211899b11da1d7a08ac9f301361374267847d13ee045432389ef0c623b0a08ac9f713e6026c2d2847d03f204544c086351d85045608789e913ea01d4111822712c626c4467811513aa087c49141f983be0bb44f9812505963fec38e810f13d227d43758717113e217c315873c83bf27d4372871705da043c4f481f90d9a1b4c03a84830026120437d8fc903be26c408a811312462414772823283f32294434810f13d201d44fb81f90772086c4d8811502260f6c49189051dca260210dc9f70dca27cc04d870313de18c42e041f98136043c4fb889f0dca150c4f4410f8136043c4f982cd0dca1bf4380870513ee27d44f789b1070e1c6431888a510d21702092c4cf09aa50f2087c10f03f21832087c4cf09aa043c2b1852100ea01cc17f410f8136133c26a81250a42043c5cc41dd813611f423f859319c1043e1668013002e01ec09284cf062a099413c809b0ada017426e847d0da61b9437e87010e0a1e1c3bf86470c0610c477b942902420774761877f0f0e10c410d8ba10452043c2898631142d043e4dd810f12590c5e26e84d50ec217f433c4315899e13540928521060f026c23e8ebc824b168409282ff81362e6217bc84501e1086e10d891085db27cc04d84dd08fa13543898711255227c44fc865919e10b2e04d847d19c22c343e3429385f6269a13dc3d9104d096e01183aa84b3280c4ff8635130508d6014940c845301d4102801307fa0c84118421f87fa3c4210dc90d0c62242a091c917125a24cc498891b0246222432e869084230da480f41b5925e248448e81b5039d079681c81e512da0c144b0420d925a245c17e891a84132d3c0da82f683cf) (ReplayFast.packedGroup 6 0x412a156c82d17d90266157809904d246e41f788828547177c34142258d160892149c04501ee09e688a90a281673f7c0594257a25a3a0a059c2790166088c43e825684f302cc1118257052639dc01590cd008a39bc7428e8309661a1c91a82bd18b2473a12bce5d04ae09e4111802b016644c210fc4f5043d09062da949a8167042c05980d71ae50896163923484170b1c94f40b39cba082c059850f01e209041128279052639dc6e88e31008a13d431282a30aee3e9c0c080f721b108960598fdf0449090689692190481082e72e80b30a1e03c4156820b1fbe09e2105c20b04810ab688380b30a1e03c48968240844b516c11242938166381213cc0b31cee39bc7028e8309660966022868d270e48d2105c0b309d6082c7028e851cca3a0c14590030b6a006212bce5d0483516c0598225844a39da114c4391ee60bc2112ce6f1c0a3a1410fcfed24222dea059d1f30166087c79982a3044600cc1128cb9003a471a112c1a31e71088e0858d72843f143c10f862b016e39ba10fc0b3205e143c10f8c75153239c210fc0b302163cd46ba40b3821603046b940af802600c484f90ab0c9e02cc0578adb00361cd429c8f6c83ff187c56e41f98e2619ea0f9d3f9001e143406286a105ba027426992a883c33c146db410b821648b40ff41dba182090425b935711860e3c5bc410b9cde07840fc81ff05e639dc27784b70a1e076c10f8043021a36b46e480830d0e1fe41d5810b03e5087e0f081db03fe39dc4af914f24aa372a0edc1e103fe39dc25b805d0a1e076c7428043042703ac20541db855a174471e86ad04d618640ed80eb021a0cc46d684cb2299076e0ed93d683e700fc25b8477113643049ab88c3109e08ec1c7800d04a616bc3c587e483c3084c0ff8e7703c207cc7388687042107ce0118e7703fe084c0f084b70a1e087c02186871c0e07cc57c421f9aa207fa0f0c26b1cde12dc277802303c1086e27784b7281a1fe4a2090c126ae16a437a885104761e74911838f1621084e10781fe84234954739420f80620acc1359108841b065485f420989de12dc9ab940d049a16d4117416da81a1fe437a816c83ff39dc0ff82091cba3a0c91b884f0f4e42cc6e342099cee07fc104820f1cbe008402e850f041a0844730420d8d0e0832107ce7703fe0084104805d0a1e083c108d05b0b29083e104820b041b4c9c9ab420b8d1a1a2c743420989de12dc7418e6f1cba078e346802303c64d5a0ffd15303be18ac0ff8e768403293454f41ff807e12dc7378dc71cba06d45268f750f4a1e9c8a48b73255907e600f80231b8107de1278ac083e716d4247865b105507965268b92836315bc0d8856c83c709340f0c8e92819077e2e8864e83bb010c73b41db8a1a1a5c30c82e1055a09ac33f876f065d076633b8d6083af187c14241d5867a0cfc3c441b5949a4b420d8c701204906262ba935f248629542fe855f2801057e1518f32825b0ed4872411f8046124a08dc6110d122c5a001c11f0006046a092d2112741048e40793be82432d9c8e490cf01dd04560c48786821f0ebc142409b87da4f82049d411182a3f6203ac0cb1d1d005e00f89708027004c3598307021e005c0e9801300ea143c04986b501e5024e287810f01362e6400b859d002601d44f687770ee21df44fb89f513f2275438f81f307ae0f644c080931245043e00980170d6611fc04d869d200211f43548ec30d6a01d426e8473021e3adc7478ebb0b3a4a3c308884f109a23cc3d38f051c824e8470b80c11bbe044c9258ea6821f004c00b86b3060e004c34283e3109a3c148cb810f0025044e0c9828f0119043e3428075013611f41f1884f0f4e3eb408780c11bc5043e04d847d1c31006630880050c75005e00b80130d660c1a00bc0170b4a005c009809b08fa1aa47618019013611f434e8ec48033194c0098685013601d426d847d0032184408786b51d26044c721817f02f24474100820521ea23243c1411388fe11f404d8eb909e2143c03a8473010a15dc6f5880b109a1ecc28c8fed1732032470c410f80ea07dc10990ce802f11f404d8e6e8027026c03a847d0026120400b84d508fe043c08a81b1024a16940ee81230e2a15842ad82130242057c08980bf036a04b46b68b9500f6035c0ec412d822a049404d81b10b4a048c26a8213002e044c05f810f0ac2057c09681b5113a1c24240847f0ab6048403a847d19ca365470c8b950366035c47c89391d260e4c15f82c31e9906d604d8b968227045404d8125172e043c08a81b1024615840af812d114a20f404d84bd02261302096ca8b0e360e4c4834113821e045409281b10b4a077409187150ac2120423f855b0242057c0da8075063607641098113121a241c47c86eb1516227444f88a91f0e217c44881d512060e3447c81d711ee01d4096830511f6024c7888b53034104b620d807508fa04b422481b30772300c06081a883ab1dec3ba82111222244c1dc871f08521cfc343875e8227043c08a8125036216940ee81230e2a1584240847f0ab604840af81b500ea0c6c0ec821307261c6c44f885f0226250c0ea81db124a275c10f877b0eea084412c8a03140a0ee438f92b4822704540af809b07261c6c44f885f021e04940d885a503ba048c38a8561090211fc2ad8121036a01d418d81d904261374267847d0dd6044408981df03c2)))) (q (q (ReplayFast.packedGroup 6 0x4b844268f051fda389a04dc02d0bae0e9a03ec07d042602cc11a8db105ba34fc13883171bea0c94426809b0d421f4c25991411bc5026e639801d0a1e03bc6e9809b0d1a51046f14325a35236c218bc2710ba21a5c30642dd80fa084c11a8db1067602ca11ac07d0426143c11a802d019609c4024913f016e378c2eb839c846b01f410980b31a7e4dec1ac8d3e842702cc10982351fbe00c400e87d3096612dc6758d9504e20c5c74980d705ba0b7c92c431784e21a3467580311ff20af417282e91e1a47243dc92970fee2d5419842359fbe007411a84b3096e386467583251b2908d6109832d24aa08d418b433198d23aa211ac2710a1e4d04707868d04690cb692a81e3062f416c70c41e38c5613bc28780b71aa6078c70742419bf202dc72142138166090410942dd84e20aac35080d7066109067ef91070701084e00e8213220e389a109cfdf0a1e441c7618d2102924cfc15582dc829302dc761407d8166052410982411b62007418b80350a1e37dc2eb832d096e126c69f8271245a03bc1ca807c865b1a1c0229235058e48b46e943179b6201140418c731bee378c34384b3043e0e1ca2092351ba634fc427884d057a20b440e8f0510660a547668571240e4b7c62185b50baa171c6dd854b09160ddc371424181663f7c1968031003a0ce41c28241062e3a4c15580d701322b8a18bcceb04e21844343804500623fb41ae82c70f661ee47828ea926ca3e44442884d0eae305c99a85df0b3618242da86390e72220c5aa8783062e115494b424184820e1211ac4ef046a1d6a1c2c687070a1b5c6ca43858d0e011404184b3043e0e1ca2092351b0230ec427884d057a0aac135882d103a3c14419875b04fe15c490392df0b6a175480a8d630a96122c1bbc1030a750ce602283771d890cb670c8e29065a090613884b327e6213c41682410eb50cb625993f310a21e7419c421382920cb41098355a2a637d2109c149065a37d40a4832d1bee36c46f1821f1ba644bc2878212865b3f7c059832d0702389a196c50f225e3cd412ec20f01e105260a480b30a1e37dc021821104ba18ac1c28de3006a175c36b83a884bb37d41c88df50b3a0cb41c641df8d524c520a4cfdf03be18ac059850f0292010c1c2825d290236520a4c50f1d8a16749a080b7046e36a4179884f109a052442841df9fbe143c0ef83551d85052641688330f3a05221d4cd3f00920e9e138839d9f4601ec1cacfc527c208c21c8d1531bc50e368978d3e84bb18ac28780b704ba1b5a1c4c4ed09d63b0a1aac0a306aa02da1c3c21f0c2213bc34384b327e6214c4428a6900461e441ab4385808602da196c02306590e0e3468c7880d701ac08e4381808a3b0c1bbc4b3280d0dce17081f886e347cc6ab43638e1a1c3c250435f8d0e500a1aecfed058e1fca1adcdd11b150d6625b93ea829312cc01f80230cc250440338149091d0d5e02293f30d0e213491a8f0503b647c21aacedb0086389a1a1c02303cf1a340f3434187e60cba19fc01123fd0cf60118f9a867712dc01f9406866b16d419a4339a7ee354a19ac4ed0c3e3c8a196c1430cc10cae3a8941a865316d41234325805603048324323909e20b418e848e86431aa454e431f8d5229ca18ec5b50c9d0c6624785b505df0a9c342922510e20c52167cda90d163602108cdd30d1637da059c0b31ced0806154832c82170ec414140b3821648b405941e183c21e9209ec2771825042e72e82010d1a0b3c526810b042213bc012811726321eb43d2887b0fee3c14419813d0b6a190439c859b09de381402291f10b0a129c34e8fc30bbe11047da860a827b009498c87a510663c14277811709de381402291f10b0a129c34e90c2821702cc08582111ae60124017801d236e314c13885d700a6403c0a881590ac604f4a0591bd25760bba009c013169504de0098136862f004c3f7413b802604ea18ac01315b504ae009812a8617004c98243078026519a17bc01328d9088e00984e08443004c110401b8026006a108ce5d021602cc16782011ae6175c13886090bbe3a1452684ef08ee009460e42018166042c12b8d728137175c1a9827118a650b48018fa306764b9426884d327c2026c1cc840520f6054c3b3873683cb224c0a940b383ca088c059914f1cdd02ce05981e50446042c1008e6f0c56143c05b82f7051a35a46fd8b7504220c16312924b01c50bde315850f016e4e047f5868d1bf50846016828d1cc209c43438be284030c1417b8201229e398c1478211229e032c6ff92271f220c2c766420189de08047318e57051e1a345ac8b2c840318ac28780b704021a347458dfb051e3faa100c027270208041478e8a860b13bc6b68d6b0966453c013828f1ad20bfe346945c84470794059810b1a66143c7b3822324aa372c343822309de370476682358b6a08d215ac269005a2972111c50f1b8218ac54c8dad1b7a29b4590821f1b961a7454e41e58216143c16781e504460ad473842238216088c6b686c503c9088e16784b303ca481411141e59d060b3c0858d7303ca0bde2598e6e85db0adc2e8824683cb079473742d7856e4c520f2c2d703ca186434284ef003a32e472e8a4d0f1e4ab47cc8feb0b6a14f42cd8e05112e1834132948a83cb13bc0138e5d03ca3a1216bc02704023972167c0b31b8d0b362da82cb854a091a15acd751532) (ReplayFast.packedGroup 6 0x1a0a0b2c2b7077901ee03d9255042101ee1088653001a059403d84b703de374c6f18adf0046123c2da81e7004612dc0068df50c321a5c150909f10e245a48a687991d12132a0f7c00d02ca01ec25b8211006a0d4c8a985d7236e12642a2854703de08d46fa41ef896e00346628c5b0dc607bc26984cd0d0a1d848a642358d1a07ba03dc49d0166003469f804b805a09c40aa804b00f507be26984cd008a4cf491a884d057a20cc7ed925d1e8e0a8a0b2c00d1b6208d4315816504220034287850d016e0b646e6868d03de430216cc23502ca084400685d71ba61a340109357049a4b2211ac00d1b620844006850f06aa44fc1bb8de482cb084424e80b3001a0592112c2710bae4b220b2cc7318de36c40b28d3e842300346fb849d01660844112827905b21274059800d20da48b411a8db1070e378a16cc00d1b66003424e80b320da0eec6a0427984d63c92112c211093a02cc00682250966378c11284b7046a175c01a849b093a05542a2861b201d08960068279044a374c9f9884d1e0a00347f68db0844b00346d980451baa08946d94279801a143c05b8de302c2003469f85d7001a09e41c190c10bbe00841ac9356842300346fb833104220b641c6c6ad04d612dc2e884ef213e0af478686050f6a177c41b931a85b30b641db421185b20cc401f84b7001a454c31583b7044a08446e64331801a0e3216cc00d1bee127405982d9078a18ac1988211801a084401184b7001a13bc44d90c104364d5c3fc940d10a621346368c710bc2178c12886f5110a20cc2dd926b10ca153c2a687971e9a18547f04331a2a60cc21e2c49d0166058411a42c5858a1d7433643c38c3e0a9499943c189de1ecc41a884f20550efe2d29216877b1a6498343bb877600343438df48777020c25b84ef08ee430444d884d1e0a20cc78691f124d6197c2c2858d241d0ede0068db0876312cc27787a50f5220cc3ce882f2636185ca09931d17da08ec1c785a90dea488a049c01f096e011404084771fb2024c3d287a70e1a075405443ab856249fa1d4c7bf1ca50e9e2a5852e872f11bc8914395a6e6429a1c8c6d125f10e1696883818f5220bc5f685b50f4a20cc04888772635091e1238e8a86ef02dc6d941f7a5a21e9c42787a90f3a1e9441984b3255a1e3c37a84ef004e084c0fb861682db12cc2779441109a3c144198f0d24ba0afc0b6435d831e02ca1acc24d0c110d0e0c7943886771d1c3c0427b8c220a34345808109de01147f682c71f261ecc3dc9365196a1e9c7c8881d0fee4a3c0468d130e520c3c9cc86ef04f50cc60068de2864b009408b42ff8526365216ec0b3056700942ce8116852713bc25b801f042509e60068df484b3213c42887a70f3a3f641818fce8483007c25b84ef26aa226ca2e884d05ea4a6a11fd21d02a615ba11ac00d1a7d084e14682fe83c7052471340a7a13e42ac0b883b300360134178400d847e078c0538c4f001a00c4043849d00fa065c68d81db22fa389c7518d211b4e00848ea8ec304262b7c76d848f053e3fbc18b85b50466134417482e5045e0e5ca0441e3810e127403e93611fbe0cb2053c087093a0034053807d03b7036c0cb90fc814f021c24e807d0482078c0068197064a090401484ef008a020c315850f016e121423b8331046a0b7412c8cc3198e076c342913d0a2e4a84247862d1c96202c2c0857d1ee2029a120c087093a01f40068d1b032e09048ea8e18848300340cb832504823654749823504b23b12120c00d032e475211fc087093a4d8403e421f832e2b2a104d42105e2220c3ad83670f4101e65b8804b82aa012c87a9397219d016e2d78208801b3f7c043849d00fa127402d84ef00f2390c006821f1d261a3428c884d01aa00ac07b847726963aa40c5823f1c32499c62e8ec4847f09e4721421f81aa00ac8988ec2801b087c006849d00b5003603c8d95004200fc721808501ee11dc74992370d1a213c42690c1001a16bc11f84770fba21cc7e685e4843f01e45658ec2820b0acc88c405b81b63cc42698fdd055600c48f99097220a0b4436d86cd04d6220c7cf835106d2041400d942d00b508263ee88730bc907fe0ce913480f3021c24e807d00f2087c0ff835d08ee0ddc06d8c11055600c427780290482503410485b508420d62120c0db055609020ffc21f01b643f403c81ff0526495472a41ff808a036c79884d305561a1c0ff429383020a4a120c6851ed5087e03c862b090a143c19d8e3904821a3410f8045246a4e1c72a433b8676078e9b081e286770d0c9b0833b1b010d0e022834286ef18449f988f310990d6661d8da9214e354a1a1c68d2882213478290a283ff505c91a407980f24f9c72981ff1b4e0cec1ac41ffa7ce03dc06d90fd0302143c9a082791c4d01e6287807903fe0d0c72941ff80f245f40ce82b909da008c01882090d0a07fa03cc031189e143c1bb80b71b4e3a8c6908e2701aa087c76d8ff905d201e21bbd17d1e6a060406180d51aa60a4c6b1435da3e637e21acd1f31c4d0d0e05b8e27067703dc0118279254206dc9418111152909e602282788673495476243318a1e02dc6c08d531b4e087c12c8da8865b12cc25b8d94864b035486941db804600fc25b84ef0a3248d40ed884d1f723c0218bcc591fdd0b7625b8ea51c520d0c7624235896e4fcc4268f0521a20e1c7494213896e)) (q (ReplayFast.packedGroup 6 0x2a404990bf00a64fcc9168111060a3a92032c00d245a00342eb807b00fa016c149803f096e1274707918500ca02cc3428107217e3f640718c0d0221016e09084ef00fa12dc03d805b0152014c7ec851902020a1c0068035211e3a8a090c00d00fa01ec02d80a91fb20a1c27784b700a61464342861f163d016e006812100b648b4751405b80b600342eb81211a6a019202dc07d001a01ec24e805b0bae048486e80b300ca1a140a490bf1fb206541438eb31d46118c135832f05c2389a032c07b00fa007c25b800d006a13bc9aa945d049a45d202dc07d00f6019402d81211d660524106405b8ca601ec03e805b1145019600680650d0a05b4a4e8e2682931a14083c00d0bae01ec03e803f096e13bc0a44065801a175c03d807d006a4d541268fc480b701ec03e801f007e12dc04084ef08ee4d5428c90c1049e2134428879d00ca041c02d878882db186415b8b1e82931e943d488330f3a4bf498d407d801a01f403d814902da07946d4827b245a36020f2c00d245a003403e91b7187630dc1a98153006a175c24c84cd00f600940b681491b024c643d28f0515ee3c320b6c00d02da48b403d807d001a00940a48da9006a175c24c84d31f4a13bc23b8d81051a4c6408b87ad0f4a221404092910a8e15143438611187630dc6f5857f183a358c83c85df057a16cca2441e1a93e41049a3416d801a01f461b8c3b1aa61434175835303ca46da0a4c07d001a454c6d34121a2a60032088c28f051a3a2a080c30305f241a43d88f0c815301ec00f803f096e020427784770f4a1ea43d38f05106607543ce884f1e1a0d8c7e7851905fa02a2029c07b1fb2007c01f84b7010213bc23b884d10a23c1441981d50f3a0d8c939400d80fa01ec0068053096e007c0808ce519d20444761829304860d5c19c4111801a014c1c6800d00a6040425b804500f613bc2878e930482096434285170782525c3d38b151fb20a247544101822201ec0518101209612dc6638ea319863fac05485e90559044625b804500f6090412c8feb046e0c0c7dc87990c2d040625b80a300f6043403d82110ba22dd4080819505963a2a080c07b16ea007c25b848d1fd604445844053801a028c03e807b1b2a0cb4086807b16ea009c03e84ef1b02084c6d3909f057a45b414481e11b15003600680531c3209e40298e190a1e0034021833880a70034179807b0966009c5fb805304361a14080904b06aa033c1d892d104d60a1c90a410180f60ec43de40538966003403d8bf700fa456c6a9400d80fa01ec277850f02da00347498e191d523654196824302920a2400f8b93227e3b12006c07b09de12cc0138053001a084c5ec8e0e801b014c006816d0a1e078c03d8211291e01ec0fb868b05123ad489f8e1480a700340b6807b00fa4f92006c07b004e12cc277850f001a18ac112400d80f61ef40b6850f03c600340808120801b313c03d87bd0f4a20cc5ef868509664624a0e86f50a7a01f400684ef093a36046a98c3b1b160b3c34582890c32014c44b822f243a48e42a583de845f143c05980f30352111451f8a43166e3fcc518416d80f601f40b6822f04870bfc749422f845e05b60b6850f03c2078a108cb1900f5078603d934501c505b60b6807d00f612747618d95114643743428b15016505b603d8bdf096646242da86850a1e078c15b9306824307dc1d8410180f61ef43d4879d17be12cc01f8fcf06060ec203ec10100fa127414a8269005a4954766822b0d6a17541218350820301f424e816d020201f4154807b04d207847d6410180fa48b403e82a905e61d0c03d8121229e032c134802d1906304c766940f15a22d5411582d10b8e175483d837d0dc60404183407d805a01ec03e8211054609c42eb81951f8a3a2a151c211030201f4090807b093a0a342eb900309a2038c0ca818f207e02cc3d281611e0a09c40aa900f067e4afc9b3817902fa06ac1f691f11c290846108807d0bae09c403d84ef02aa403c9b38287011a1e94419827102aa403c86780372325084603e85d704e200b403d849d016608443d3884f0c1a1a141f1407d80fa3a4c03e82e50546048403d849d051a0d740718195207e1e9478291f103563d04754407d85ca0484016807b09663fac138807d0c664a845f642e586620b941514355893a0d72172c00d05ca29da198c121045f18ac03d84ef0a1e12cc11742a380f60a8c5ba8e93093a048403d828d011a13bc3d3884f251e0b662ce804b01650a8e15184b305b20b960b08e1885b30a8c259812100f612740598e930d1a0a34668808c85470484277807b05b20a8c74942d98d1a0a3459642a38c5613bc287822f804e089605b82131c1d05b683680b2824305b4916812082db01ec89781210196412c761412182da175c138912f005a01ec0908fc5047908468ba808c824313bc03d816d0bae3e8c1388a97189e00b4006850f1f8a4afc117809b0e0a0d441438037009201341b28609011a177c3d281211066432a0b6d12f1d8609c48978ea302da1a2c108416da25e3b6c92a816d22a63b6c112816c846b064c75a4211805a01f20b6c16d225e3b0a0f7c62504e200b45aa927b268e0eb483d82e5281505b68978ea3225e01ec01384b304e200b40f78feb02da0a2417c8eb31e1a1ecc4168e4883df143c89781e280fb2f8c03dc07b03a6127403e41e78ece) (q (ReplayFast.packedGroup 6 0x314c75e835114d900262018008819300b406488bc8443041c1138def04424c643d28f051b4238941f384ff21424e3c76b4227820e02dc75e4107820e097c11383f3801a3b3a083cfdf26f2097c6fa83f3044e097c0838c4f08161a2c202440b844e097c278851b109e1e9c6d38e83031e42fa1f9c3f3044e1a2c12f8c4f080b0d8476d43cf8f9a4bb42f68553079d0fce12f8107189e0fcc0768404880f0a247ec44058b4a2a9a083c22704be313c2cd859d1bea369c74183611db61a2c0838eb3047a0a2404687a51e0a43441f98e26820f3b6c233878705ce1d246b0922b211a03b40838e26880717d42c791ea87ef0a2c00c43ed86ce0bc212fcfdf04bd0f1e1f6941f0abe0fdc801425f878e097a200c00d1bd10fde26684aa84bf089c12f83f7001a03cc6f48d3f003a13c41fe928f10a621344428f051b8e4ff41b08db10f9a493c2ef83ff857a4e2c6fb43fd8b3a371a1fbc22704be03cc1fb43f9803e045a1fbc00d09e20fdc059859d022e007c6cd43f78d1a23ac27883f704f60c921fbc28d003a13c400f81170b3a175c1b086031d0a177c1c2425f844e00d412f85d7236e12642a291410c06134c126800d07f237a4006868d051a0fdc3d687f70626110467e912505ce3ff414943f98b4a119c0ec934687ef0a347ec93e50119097e2d285d717d246dc1ec84cd09a6151c2a291410c062fac137825f0bde0e4c1b686dd22421da423392490efd07663c381d90f0902a6027855701521584619433f82aa0cfa113c2271da90fce5f484d317d613342eb8fa50f9a0f642a385450be645041378392879313ac1e443eda7da133401792330935089e7ef822687d7459c3c343e79e0a4344712422787ce0f1c24285d7044e2fa42698beb236e15142a384cd0bae00d41ec91410c0609bc12f85df0bde0e4c63e8c2f1a2e046c64343938b4a07d4371839305fd089e0798def051a127411386030d1217bc76b422795622a7453982271a7212ea1f3c3e7078e36842eb91410c0609342ef8def1d92007c85984f7007e1e943d488330f3a129c538806287cf0f1c6f78ec91cfa368400f90b3007e050c3d4846922810f963b28fba87bf1a2492d8ed6847708ec2f980a8867f433c2d28c3f005e0d44132804f0e2a155c054845b224a0f7c8728f3b099a0cfa1c9c45b07bd000e38d91e515160e4c00143df8ec61e12113c65123ca2aac1138a8487bb054c7d243878bde4b0c301824d0b6a0e1a1e7c467079d0f6e15e90b88127116c0498d1287b3053c2ab90ce87ab4e3c91a43d388b64494173912103b245ba1e8c5ef155e4b0a1e7cfc922490f36000824d058e0a3443a85b50c0e177c60b8881110e1e9c3dd901c879700b413883508793400ca0f93ec867f07d45b58fc70aa617cc2f68fc90f0e1154230833e86c320a487485ef0a12003c38a85530c062f249d590848477154c3e685ed28c23f2461984550aba1e0424d87632109010614686890c220b1c280887500023c842fa8fed23d64e64334823b267201042148360824313ec09043c78bae40421e2d1eb07831eec15643bd804612e4a0643bba4ea06d21dbc5771c990d5625c8f9886730a2482192d084671a047ec41578332055a116c5530951088600f80271b25080e84f81bb98165082083c2c714f1005e89f80168203419c0288220802f495400b862b189e0d4c34b85d10c320d5419c90ab020e04041508b010e624aa4912876f0e9a2c74371822d04de3bdc23881bb269a2d2410182330aaa4a52116c2a11ea608b21d8d4610945041e30f8106858b13f4162433d89720cf2057d191015d0d662798b9285fb1b6c17e4235846a3a12008c01106b10a4e388829282031334080438d8d522c5204cc0d701310e1e25c8ac4816b28dc05a410b8c52042a1c2c4f118390026041800887071ba440242fd8daa2dda05ad37301690ab6041862e802f44bc00b4165837e131200bc165220e4954076909f0d2e174415080170cee180a00bc697220e0ab400b82e7035216ac17e8e9a82cb17440b2437d9d922f3c75c437785121e3a1aec0b31ce90d6629b83578276156a156c35523961a5c28486190bde3da458e92a90ba242dc2e4876d0ede132c156826f20ce156425843558d2e0a8498a4351809e3d2219fc04f06770b2c17f433987d642aa198c5090bee0cb60fa82fe860f167472e430583420fa426242ffa33a47bc1be42fd949628fa172d0291d610b3e1518f2e84b317dc12c42cb8e2a515a15bc33b224e1e02156c7870ec2449a151c43d087219fa149c6fd1e9509ee2ce8d7284f316747324259a85246748564243807213fc95387b11e3509060ca9128846f0154927914301e508be02a8fd2844b3f648a4945d0f4a0bf42df421b806e20a2109c82900ae3b849614211958e02e2106c3a3287d042e152810a83ef0af434141e58b6a12420b6cf9f201d005e92a80168293463c73e4121896a0e12083c2a120ae1922082c1b317a1040630c82a1213e19d432540c1804a311a049c7392249005e006801722a63af200bc00d1d42024c04386970c3244fc712912f1b4203b425a85d1054242ac98a8871151a005c144810106023ac41f58a9a8153417ca054093801a441c6f7407da2f6065c082407b8db61b342a440658046469c247405b81823cca029c4ed2855003603d807d00b60a4c25b800d00ca) (ReplayFast.packedGroup 6 0x3a8427880b71f1a3604707825900461a1c9f983bd0ff221442da853d04d906fe1ab8ea082434d8403cc0011ba601e413e8121000206fc11d43618366484a11dc0f304760d5a124c0551052312211dc4f10f8e0c1c11d8e5d06c2015492794610a163dec97687cd23ee06ac2a585570aa6092423085ed1f921e043ab8597230e21721b0c3611b02383c752835f80720d7a11dc3cd04761a1c6c08e931c1e09661c38ea484773e3c54e41bf80f209f409080010f8e06fc1ab8259005e4bb42ab87cd28c2012411d4259816e13c472b859d04b24dd428d4259a4b631220dfc35709e20c1c72e8e0f0366063c83f83b680f300046e98001079601e409084670b4a38b43e383cf1b02119c2d28e2d0f8e03b470787bf1c7206648a38217037e096489043cd816e3a4a1e5c27d00020d5a03cc00100f209f21e3c00d1b9d0cfe87c804f078d01e603c87c7067e0d5a03cc00d0f8e01e474d43c58072466a13ec0011d410486000827d02410f0638984ae8243048475083071ba613c474587c7078200347498e9b1b02397400f819328721a1c1b08ea487833a2c0068e9b1cba044c3d3884f076f4cd41c941219ba63a843e383b702223a2c0068e931d3636047ec87ad10f616941b083d91d4a0654689930f0e7216d489281210c1a180c2368ef6876f3a843e3800d1d260cfc74d427d816e000413e8ea1060e0edc6e984f102220d546c043b786ae374c01381111c1e0e4c343845e84fb00043e38ea104fa0d5c24280788727496c752427d80023a843e3835707261a1c13e8ea48727374c2788111033e36021abc00d1d350d463fb88851e0a0102198d46119bd0ba62bb81b7078908a62ce809c835f351c0d78d44840f00e4a0141ef801a36ba0bbc02d020d059e01b8c52820f09c490140b18b8e4562000c107000202c47614125a1a2484490540b18002313c08381e31daa003476780b11b4e32841c38eda8163003476780b10fda3a0c04e925b1db502c600680791d9d0276092920a80f305542d290cf07b230fc42585530ce2048487782068003041c0008079013a059c737868d07c62134782884f0f96003475c949709e200c40bb8e1900aa416c00d8ec501ea18440f7828b1d52374472181af11e646cc4a58181062e02c447541ef89e21a341f1884d1e0a05dc70c905b1d8a184414f88530fee262c3938deb0b6a390c3ad8dd1049a315c7544177a74206cc76293870155059e346829f02ee38640618fdd02cd05de346829f02ee365401c81ef1d8a184416393650eae08a414582e708ce3aa2114c68d14c6205c00c41ef801a3ae467381ee82ef03549a4816794e60a2c75440c9a4b6386a04ec0790d1a000405b80c902ee2f5c04e8d5309722a7204ec01d00621a34278829f02ce0524539809d03de35cc14584d30366362c7fb8a5b1ba208a20bbc03108ea1a34006827102ee381470f83e324b6480c4268e290c2223cc6fc82d98eb6220c6e8943a82ef1a341388031053e1d6c44185d502ce480c0958f9f02ee37440e5810516a22d141808b5682cf00342788e7707c606cc4268f05274202ac9c38ed0819302dc03c800101921a3427881671aa6008c1de84b90ff216d428c853d10a209b63ce825f8b4a2a020b3c4f10d1a00340a48d9b239a07bc6d4825f058e06040cb929f1ac5052601183bd0972205c9ac40c9801a03547ee868d053e29cc145944f1d5501e608380791d79024e2b780930ad901e603c8001016e3684712803904da2f5c73e81490f661f2c0188e251a160a7c16c91b921a6027406483a30302134c25a81671fee3b24726843303de05c49f482f084db01e405b8da10002389427f80391a1611d416c80c91e3612d43dd8ec904da07bc156825f032e0eda16cc2bd058e3fe476b427d8bde14241a983d9258608b42fb860304de17541c9426da39a07bc12f8181032e445c728425f853e3fbc18b84d3205a460c2198243a746182a0f7d2c304de07ba099c47507824342064c039004613fc78d82431a6e1eca03cc1071d7a02dc00080791c4a13fca278e7d036604cc7588f291ba203d41db8e4d01923b5c7fc82bd044f060c8b8413387be39f4712828b088a4e7c14f8f29057a2d44099827c819311d406441ef9ff20ba419840c987824e8203cc0b700023894764804500f239f40a487b30f6e20b43eb82271d62342c68784751ba207bc1db80c91dad089e71282710c1a089c2da853d0052124a113c1b3088a0644a4a8b4c82431e1c218877e812714c41ab4001820e000404982210242024c000800d1bd21a34278828d033e366a090c0930002041c0908221801a3ae2090c09300021004278802705b2045a049c0931bdd03261e08fec81270a3404980b70192000496887a51e0a3894764804500960522064cdef012602dc000828d1b4238940908ec88127041c75e40018002024c02783cb14da314a000c1071bc6024c1108107044e032470c8ce7005a0d44126826d00023b14284862507ca0cc2113c4f1292e0c92049c2210d1a024c05b9241044e34fc6d884b9194200e41ea8df6844f1a34278828d033e29cc6a983cd07a236a2049c221020e024c6f180ed0d1a0a345398e19079a0f447624093820e378c11084f1020e024ca4b83f91b29024e146946119ce36547ec87ad10f61f3413983d90be6024c76242218442013c083802d04e2))))) (q (q (q (ReplayFast.packedGroup 6 0x3ea46a942399b0204b612d812d002a143c11c80b70476397211cc015025a08e412d83070972008c278832325cd096e09684f104720054287825b016e383c202814884b704b40068e9b0472005412d8e0f04be38e40cb917c84bf008c25c90a501ee06dc3d98ad5197a4bc212dc0c315de142c123c30b1ef508e60968dd3025a08e42878307002a12e472e84f104760cf49f58355016e16d442782870f4e1ef40c98246847308e41c6812d1ba604b4745801509e2065425c87bd283a46243d487a70a7a16d43ce884f0a321a1412f42538f3a14f42da86a904bd08e609680150a1e01e4342850f016e12e470784f50072096c91a81690f22146411c838f109a094c78287e3216a331c1fd422fa4aa37b2096c12d23e608ba108c211095508be92a812d002a08bc25c8e29053a381419e82e18b6a291214ec29d27ce389a14ec4750c224fcc42681db11e637e2117c015097200e4096829d05c209d41179151280e3a0a170d4071d090a7606d802309720aac13588311c3909d627a84f31c5108be3438148825b00540968275001a12e42878017021a0dfc767822f09e20c1213ac12d1ab61002096c275025a005414e91131db613cc17083059d061fb4973884f0f4e063c3de42e1801a4264767429d84ea04b400a87c705390ade1b383690b4a108a14ecdf50d5a0a746e3800d1bd2142c02a8c73004612e43e685f30bda4bb47cd85570aa616d4576846b056e29f488f876324550a7600690991bd109d600a84b9021a04b400a84b91b6237d401c832b280e371a096c015025a0dfc200412d802a04b413a837f1bed09d61bf84b908ea143c30881c327e621346e393a91bd636ea096c01506fe37dc00a837f0faa1a1c25c8023281a16d457c4015802a04b46c040af815e3cd212ccad1053a0d349c6412d825a0054749412d825a096400a800d1d36143c8fc8ef103c31f342fd8078825b096400a800d1d3609cc00a82e1002a3a9401a8dd3001a3a6c66482590f8e2fa42eb84d325da46dc5f5855702a6151c02a87c703c2006c7458135025a0bf415e842084b33f7c12c41e78a1220a487486230bde175c1a991b700ae15742af81530c12419c93b81e684b300546e98e0f04b209d4170d1531d4509d60068e9b19921f1c5f48edd236e134c2058fd90f4a3c148ab81530a8e0af417e42599ba61efc71c4015a45a00546ca4213801a366a0a7c6110d0e4cd4393884f10aa3e443ec82590c7104b614780c080fb34bc1828d42802b005403e814f0442084c3e3800d1a0200cc27582991df20dbc05984c3025a391a109c00d23e6387a0a7cd5b00fb00548f98015029e0e247ef850f1c323b0c01c807d1cde084c0a19497118a06446e88ea8842701f473790131c8501f606d8ca300f9053e7ef8e19029e39bc1af8ec4829f053c0ed8e42829f03dc14c8ad515ae06041d1936d2451005613a800d029e00541398eb8802b1f1c13a83df029e09cc109839501661674170801f02863eb47a787a903561e7477980370029084e0068395016603ec723414f84ea053c0068d5b1d71053e1ef82750f8e053c00682131c3e0f1405943df84ea0f7c3e38213080109d63e3922d084e003475c8ec50662143c2178e6f03863b0c3e685f30bda09d4976442f801a426475c4427a45a109c21744319c3639cc0d9818f277910be70c8de3085300e48cd8e6e882310443c04427a45a38646f1842706571ab419544279d8a007c76186110d0e0a547e887bf051e390c75485ad08c62b443b484258d6a0b9a211c6af22c910863d6841d910a2c2c60b441b98523f621e0c7150781105e8cd8e82882b173c24a84e90c3a180c38985ed02a5104688e875108210ea61d48e26840f389c1038e82856f1aa415b4413880a500a206c0170689102e143926d0221101628783f98d0a01e21a0ce3103863592182cd41038634ca0d7c105035d06c626992aa802b018c12686a10a1a0b840fc80bf001e2f2433e85eb002a224c57681530af63fc417081f90a1a02fc00a800f092e126c5e484d10ba617147ea817f02f20c142fe8340829f1694352846f1c5a0b9c3b2876107f217140d8814f243a3b84a4243f98d4a11bc17387610eca16947168a7d0c06053c2f59394847f1d943b0823e842714240fa86a10bde188c7b482128423142c02a855704210f9e28481f518410d361a686e287cb43ac15b43df801a356c6ef432b88de363c1738d61223a0a4614d85cc85030af430f829b0d5a11bc140911d05cd09d62a985570d5a420c235911d056d098e14887810876098c13a82fe854b0a9430f832a87af1aa435f43458d3a01e2009d0ab005a0ed4009834520be452a053d17d005a029c0d14387870e387a1eac5ff0c023f1c266900287a30a241468eb2879f0a341d243cd82aa42ba1c3cecf26321e9478287ad110a1fdc67d83871d9d0d46146808b02ab1eb41a887a4809705540bb804a8797003470f43b798164e8a1c3ccff00823b421b0c62525ae3f6a1abc00d1da109f60ca8ea88407080c8a541219e560c2203cc0011d4601e47ef812084b30f5c0f641bf8aee223a090c0011d2600040908ea11cba02dc0df823b8b3a383c1b08d80837f02dc0008079024206fc7508e5d009e11d42ce8e0f010606cc1c9888f266a15dc42a8e390fb23744745819126de07aa090c0791fbe04840008e93037e) (ReplayFast.packedGroup 6 0x2214782840281d700f404f8069007611d41748d62813f00f4179809d0a1e02dc04f4069813a00ec6d3403d80fa01046e88069007a063401d8475013e020c6b1827b037d027e01d8d5280d300f403e8041007602740348dd11ac901a604e803b1aaa30f4620818d035a35d201ec1ed008100ee020809d0a1e04b417980b7007612e4279868b25c221443ce83bd0b6a32846268e048077143c17980b71942027c07584b9004613cc34587f9194214fc01d8dd11c2900ee25c92e1109e32846448853110a13cc345861114d20ef42db80230ff21bd429e88510f3a3e44006828b0c7a1cec87a8867027e21b49698069007a00ec1289339058a1f7a075c61109724b844268ca108ea37ac6fc409f85e612140f14041813e03ec04e850f01d60bcc34580b7008234bc69981b3192a47aa020c09d0a1e0104075c00d013e03ec04e850f047201f40d28d9d0166070c0758e00813f027404f812c81f702740c3809f1a7e02740c3850f00830bcc04f80b70d1613cc0138d53058e0104061c09d1b4d010698c87ad0f4a1fdc4428f05035e30d4020409f8a1e0bcc05b84b900463284970884f0f4e36c498c8e26813b03ec0068d9b013a143c00b81da813b03ec04f868b034e02741c68d7307c6213c3e58a7a813b03ec61d809f034e030c6b9827b013a02bc6a940c381f6362c04f82f3034e143c00b80c31aa60b1c94e8d630d52187c153828323062b0c1d98242813f069c07d850f002e08e403e818d055e027c10b8c351872354c0d686ad0422358a10bc0fb1ae508460cd84650ea21042062cdd11ac5027e2858055018a027c0cd821083db47cc11c41a78a1e005c07d8da901f634fc0f681a50d1613cc0d380fb004e09eca1c9345116507b607d8d3f034a069c07d827b004e1a2c27983bb1b0650e20cfc19f25d9069e2878017034e076e07d8da88397187c02c828323023cf20d3c38d01f634fc07d8d8b0a1e069417981a701da1a2c279802701f64f94a1c859b0512354c16393530d520ce41268a790c1611040ec41a781f6069434584f3004e4f94a1c87cd25da166c3158c4f0a1e005c0cfc55728c217cc35483d281f7067c09680fb001a143c00b81cb1da103ee0cf80fb0801067e0cf81a701f604b4287801703da38a413a8df703b60522107cf3522fa087c07841ed850e03ec09682f30a1e005c279868b19420ef42da8db10eb6187c8c1419fa8c203ec2878017033e02bc6fb419f825a067c0e5c4f30d160c741de419f8a1e04b4179819f01e612e43458320834f069c07d812d004612e42878017039638a413a8df715be123c2da82ef0291076e25c802315be0c620e5c1a701f604b4279868b19420ef42da864f1b61069e07d850f002e069c0ed8df7057613c40e586850ea20b5a0edc1a7025a143c00b81db1d6a3a140f684f1088a12e428c88530fee0c4c12683d683db076c0d3850f002e1a1407d8df71d0a0cd419e41db834e03ec2878017018637da0e5c3290779069e09684f30d160ef42da850f033e193c17980f305420c7a0cfc4b90046069c09640c38a16030c1234169804612e427a819f256e05a442682f51c25067e17c83031626428207dc12d0a1e005c0cf81db039607b452680fb268a39520f6c4b9059a3dd20edc19f025a008c25c84f30d160d641de82870651072e1c6819e835f1c2c386866c833f04b425c850f002e067c0d78235217e4624a0e87a90f4e16d429e879d109e4e4c2cd86a9150106be01184b90d160d641448a4d04f214720cfc12d0972143c00b81af09e23ad414483771fb24ab40cf85b50f5214f4342826c835f008c25c81a789e61a2c97083bd0ff2094c42841a5825a34fc3e38015025a08e403e818d034a009c2788d731876369c13d8c211b521a1c1a141a59a7e143c0d280eb0d5a0ac423287511c12353c4088262834b143c00b8d731b52195484d8d62831b01f411c818701b63f720c3c239025a00540d3838d00f9053e8ec9078810b003478b407d831a08e409687c700fa00346cd83e71ae6362c6d491f31aa6064413d81b3041e369c170814e80fb01f40c68239025a00543e3800d1b360f9c69f8d731b061ef43d587d70f4a3c146c5850f1b5213cc35a818701d6354c0428da7051e1a1c72740858d6a35cc14d827b036602120c3cd731b5200346cd8c3b0a1e070c6d386b504ce0b5414d81c7038a2b3c9ee4085815607b415e8441066501f6096818d0472005403e91f3090a11d4287800d035e061c6b18da706fa02142bb827b1ab6223c6d44187830e06920d7d32900f906966b98d63047621349f5407d830e143c0d2807d01d6072c0d78a3c80fb121428781db001a085c03e827306f901f6051850f00fa35cc6d4850f0caa0d0210bcd3f17ee369a0edc50f002e420c0068d731ac636a40ed86551a75076e13392ed086a155c0e641879b1635cc0c38d62831b04b46c58217031a08e4096801503b6358c6d384f108ea47cc14c8d53036e062c888861120d636a210bc18d047204b400a81a79a7e03846d3418d84724a9411c818d0f8e069c2878017053611bc35785a51c5a0ccc16882d3243a0adc8458218834f1f1c11c818d053616940d3846f0d5e48541df8e2d066619bc10b418d8a1e08e40c680170d5a11bc6c7839705ce35841d98290831b04b46b1812d1a7e04b40c680150472033c3de87a50477)) (q (ReplayFast.packedGroup 6 0x106429884d110a00267828008801f02740058001000a005434682f30a1e3bc42da8041001e36a41fb8d8a801f07fc00740418016354a01dc00b007634fa007c0f102bd002e28780010c56001400a82f3068a010400584010a1e0104002801505e601a4076800b09e2003c000868d17d246dc266806b0c2236c4041803921a2046c09282c726ca1ecc2ef859b07fa15fc40584ad0952234c02c855f24ee0bc2035c00b008237da034c00b008200346f4800b0082003c002801505e60004315850f00aa142ca3092ed0f9a177c2f680350bae46dc5f48c7d0a7a13442ab855d02a601a41fe80791bee17fc010823100360d1c07a8459046e0ed415e935b27160604035888080d346dc976850f000a0054179855d0aae00d43e685df0a1601542788001251e214c442801b08b20ffc11b40419fbe010400282208083001400a80010c560104002801505e601a47ef808b239a3b7401c800d00021a34a0180c30c22434408d8125058e4d943d985df0b3633ac73787571f22027c754828b0d263c54689824f0125030e0028ec4813f067423387831fde3f24266822c81271bbc061408b800a3862034cfdf000a003475c87cd0002001400a82f30c56143c03c85fb154500ee7788001000a0054179862b0a1e0782005c001000a00540438069051a007c04587a7109e0034007809d09e24a3c2cd87a90f821eb443d80350bae46dc24c853d09a63b4478a928d00761bbc15e82c101864d1c1c28eab0126002c0ca9026813b001400a809f000101a60008005002a42cc3d687f7051a003c3468069013a175c5f491b7099a134c0fa8beb01d620a42f780570c06182402f824d20ce054c186876703ed03ae85987a51e0a38a46538547057a3494852815305fa395204ec50f000a0054179800f000242cc3d3884f0f5a221443d828d001a1a3431584f30c22106c946920b0b6a1ce4377859b006a2fa48db803b099a134426982bd058207d45f58be5018619943ab807900be054c39b878308562bf417f4069801e001400a82f300021a3403490b30f4e213c99e92ed006a0154285850f013a0af411b8135003502762eb868d006a31f43e685ed00aa518413990b30f521f043d687f7051a007c186824d00c203ac00d824b1d6901a63e685df0002001400a90b30f4e213c3d6888510f61a34179850f09e61844085928d2416199415e87390b361d5c927908d200a03ca007c005002a0034000800f1bbe42cc3d6888510f60a3400f800d19b23374346809f09e23aec308841b00764a3416086ef01860e14332847b08f21d648a2400f800a378c0078005002a0004346862b21661e943d38f05109e03ec04e90d1008201a207dc001000a005428782f3001e18ac1a28005002a000476290b30f4e213c3d28f050f5a221443d828d001a1a34279861108364a34868920b0e721bbc6408c830b360f6401d82bd05822f9406180fa80770a3420d90b30f5a21ec94686ef110a1fdc006868d182e0c3412780c2801f001401d8005002a000434682f30a1e003c079924f057a042c6e083e3083a214a085c4212165003e002800f1bc503ee332845b0741030e2079336801f000430884f300aa142c00280150d1a007c859828d022e3ef43d6800f0841027e3158040813b0f8c6ff40698862379a01dc2731d89003e2cd8739057a22143e680bb0bbe1e7a000c00d00023b3c8a98005001a3ae4000c0011b4e313c000809d000a3652000c0011fbe01a4000800f007501f61f685d88077001400a82f30a1e083a007c001189e142c18a946109da0a9c97685350b850006002801505e6143c00780a301da01f47618df5000200ec0518c4f013e348410381e71db5027e01c80a31e421ecc3d38fd9050e0ea49378be8800337d41e88fd90f4a3c1486882f30a1e000434e8eda80fb313c04e807d1bc6143c00b93451d8a021600f80391e421ecc3d380e3011101f66f1850f002e3b1400f80391e421ecc3d38084801f143c04f807d189e003c71380c300fa1f342f69461189e03ae56885d707b9030e627807d001e01a60028ec2801f01a49f785cf092a003c31083c10216054a034c0051bc6001400f8069109e1e9c061808880d3001403440c3a68a2e7a03ec50f00fa027e00b82731c4d01f603e8e27000a005402a87cd1bea0bcc287801f07a23f643d487c100023b0c2fd85ff047a3e9401a853d003608c407a949080fb313c03e809d8d52105203ec0051bc6001400f807d010b09f4044407d800a1e9c42780699d8a001400a920b1c3200142cd850f0f9a067ca4b400580fa01a40028085013a36a46b9800d1b36027c346821b2805027e034809d001a366c61d80051b5200746108238813b01a4002809d0a1e063417983451b51021603480c280fb0274034850f00fa0bcc05b8005068a355a03ec069047201f43e3809f01d6021415781f281d7027c11c8069000a0dc204fc069034a084a034c12d00d20274002803b013e0bcc07584f5029103ae28783451bed027e01c84f5004612e40b4822480d304b404e850f05e602dc00283451c510106287803d85e60d1201dc2f30a1e1a140004005813e020c01e800500d200ec23a827b241603ec4474005813e00f4034809d0a1e0bcc05b803b008203ac0cb835b0d160bcc329828b000a006468985b50e72169418b875b1856508207dc853109a) (q (ReplayFast.packedGroup 6 0x262808008836309043d941af9e5206b685583b30025000600082e4834f000461641a580023b620cfc0011a1d06760008eb083330004686418d800234220c3c00119ed05b60008cf482d300047404167800233ca0b0c001195505360008cae8293000469e413780023462096c001196104960008da2822f000473f4113800212fa085c0011d41041e0008dee81f7000476a40f18002342a077c0011d6d03b60008ebc81d7000473640c980023382061c00119c502ee0008da48167000476b40ab8002396a054c0011cf9029e0008e4c813f0004722409d800238da04dc0011b3102660008ec88117000474c4075800233e2035c0011b4101360008d70808300046bf4019800230c200ac0011bc100167128001800a44bc000400fa156427c053800d87de06ec1154005801e000428780051532389c00a800d001e000403a925b04523b6a00ac0010096003c741400d800a00640078001002a143c0068e9d03a601ac000800f0032003474e8c4f01350066000850f000a2a640078041209600640268e208033010400a80010b3a06cc8cd80191e9d01d600783f28083003c00080410056035c0a683f28083003c6fa4015801e3a0c000906d002900760159286802b003c000804b1cbd001600780051d85003e007801d002a00042878a990082021c1e5936b009a03ba035ca6d26d5007600e800f00ea01aa00ec005001e01ac006804101160cc400080490a1e0bcc025801d0166142c25684ab0aa6155c016807904e2403c2f985ed0bf6096495f80a90dfe05b2045c001009600146ff807589e20aca035c041001e0014000850f00d601d4065816104922bfc72b40758002001470584f120da37fc2ce8025031e50e434380c880d701040068005000201d470b4041801e0104000806b0146021c179850f011501ae27a800100960b72020c00f0146021c000850f008201ac045c04b01de4daa035c0010082013602783c1005a041c13482951d9a08ac04f943a8083003c00680a3010e00042878041009639640778167082501060008269005a495414a8ecd045617542e382690d6a182c5f08eeb009a08040b6400f8002003c025801d01360104000850f01162a641e54041800201ac025801d080a003c04c8041013a026c0d983e3109a3c1495c82bd001a3fe4768409d803a000404d80b2808308a4020409b8056041c02783c104e23ca43ad888305b250ec09a917916d6502c26c83ad2059010627a800104e2012c01580b3020e0104947859b02a23ca416c8458813301ac2028001001e026423a809b072613d40358405013a000402583070a362134782800d001e026423a809b036602ac15e80ba813713d4000804b060e146c42682710056184404d88f3020e0b6471c40bb80d6003c7fc8e9e81330274006800100d610140028e8f07c6496c04c8e96813b01ac000804b1cb9026e00684f500823a6a04cc4f5000a0104749406b8002003c04c808d0001003e000850f013a2a64007804b14da0034035936b1b5d01ae2878001001e012c04e800d14da4dac1e380b304520d146f6400f8002143c04e8a99001e01aa005c00b066d003e000800f0136312c04f81ee8137003c000802d001a026c6d7400f8002003c06180eb009e02ea075c001001a00b4179874304ee31ac6f686a10402119416d82df2392306c94b40c3801e00043439403006e100405dc3c1013d003e000802d001e026c006822e801f00043439403006e003c807409f805a041c1798743281e47241688be480d701ac6e3409d800a378a04dc00f020d024e01682e316aa04da046c0d705560ad2045c005044101ae836800080d32a0c2fd8a84803300dc9b7400f84d200b476682950f350016287922d081a0004002804901360002002c00506ae00141e5801500d2001400080b3001a3aac0078de9003244b476740198326003467d8cff0002044c147930f02aa16d47668e9a801f01a40028001225a0034755800f1d361a2c767828b21ce0062034c015000a0f2c1ab8001225a00140068cfb19fe3b3c9168e9b00d20f346f44069801a340400e8ad1159100ee0cc8214801f4744000400b88ba114a002c001225a003c2878005002a003c287800a801f000400a800f04ae0004896803b002a003c00080cb1c4e06cc3f6804f04ee3f2c09f8f4e807700040348015001e44b46fa401580960002007c00f0c56143c00a800b8076002c077403b867e000200ac00100d2003c00e804f0a1e468400a829504d2013c1e0802f045650ec568803b03624212034c0d7079100ee02783c122e609fc169908123920c6c7e54015809e436a007c62b0002143c0658004801701e400087c31de2013c1ea85fb1f96157c76f400580f200043e692ed009e17fc2fd9418800300140058d95013a01ac01d8005002a003c00580011aa630d461c83cc807700ec279806a807700ec04587cd0bbe4bb42a98557000a0054035800f28c2024c000861100d2166c146800b0d1a0bcc315850f00f2017c2f985ed27ca116c7e487830eae199483a888081171f342ef850b00aa024c000806b0c2201a42cd8005002a003c146868d011a022c3d682bd10f6221405d863d0cca1ce41d0409380d2002c13d408b800a0054000828d08420232035c00b1b5101a62788005002a0004192800f801e00ee0058212801f00ec007800b1a7d) (ReplayFast.packedGroup 6 0x6401c85a7021e347469080e71e421ecc3d382c70a02168c06b80a300de3f6425a8287075e0e1c9378f412496055c9ae81fb202a0d3c01d410fa68a039e00c80391e421ecc3d38407058e00942d385010b463acc07391531d51039e03784b503823aaa05dc3af1bba043a037c02521422e443d987a7105a327c3de401982c64a1405d80e70032058c037800b1b2e34546bd8a910361039e07382bd00de02ec00c934501c64a7c6ae40e7803201bc05d800b1b2e058c1e180e701c635741058d7a81cf039c35883aa8177454c00cc16901760094329801920da01aa05dc169004a035c00c906d017505a601292851a2a05a20b9cad1040105a60d380d71b51054e996803515a2172c0a9905280df01bc0258d1500d501be0258d810306427c242800b014601bc1db82a1039635640b1c04b00d501be0b1804b02e60a240c1804b02c601bc6c493e502d101be0258163268a038c0b487bd00de1e920c1c02502c6012c0d341738392366a0b4d13b1fd9058e242800b02c64a146d44163809602ea0b0c24d07d5056606b8da9004a069a00cc04b003202ea094c1dd02d102be0cf80ae822f0a2499040ef8612195c18940d78016045c06b85a30429035e00b80fb01de045c06b87bf11560a3492a821281af04a40534033820e029c0358033250e035a094c40d0016045c2d2846f0d4a38b417986f1002e04a428485f70f0e4a240b18ffd047d04a608b85a50d4a11bc716800b05e61bc400b812882a3154c0f04129a5121a9423785a51b1e0b9c313876102a60e443aa41178016291c05480ef022e06cc27f818f024f43c40354117815203bc8cd8045022d03be0838fdf001502360468d72818703a43519316811b1f846b1406f9f52357a01ec41f002d002e00581db0016168400b400b807a3b0c046800b007a030c07685050d3e168c29084d31a2a008427f92a90072339c74981a326320a3475c87a503fa20cc15e867f0cfa1d942ef85f100dd035e9c1819c8187002c01e8429011b00f407685052866378a01ec08d0a0a1a7c005803d042e030c06b85a32036134c9548d151a3a3a8c3df80df1ca63b3c25a81611519035e01c8416818700f46fa408d81f600f6005803d09fe023401c919b0f7e030c06b869f0a0a41242d1852109a2134c95480ef051a005411981fd03560af40b9867d217217c4723810f1fb60ecc1da921d2626433c79d8011224a08140bc40ef8a0a1a7c2d1852109a64aa43078e3901be3a6c96e87a5249606fa06bc69f1cba293400a81fd0c4a0f6c73b40c381460bcc070810d0c1e12d41f38e76811b002c01e808d01ae030c34f8505004631cc63785a32036134c06f8de9096a4b743cc882b254e4b5424740df8b46406c269869f0a0a17bc2fb822d1ed2487430190ef0add035e02e82170193028c55e408d9a2a037c179860f0046371c1f393c3096a37a201ec08d007a03841a2408d868a43b4083403d801600f4307808d096a02641f3810a811b008c9e180a8802b008c98c87a90f3a1e944198f05051a00e404184fb024e47c493e82c3057e04a4011847503aa20cc14684b501223dd495683630c26094410e400b8016365400a800b1b4d005600a800b030602346cd803d0192141434f828d024e0af40fc802726321e94519804509f620cc45586250cfa177c2f884a70a96358c6b98fdb076614ba064c2f3010e028c0e98abc811b005400581831b3636040708045233635ca00ac015042e0232061c0dd209102360058d3e80df0e9c253401580d6002e0c1806f002a002c9428e6e802b005403fd4351d7100560058a4f1bc5002e20680ef001601fca1a801480ff41b4075400b8192030c06b802b0d4209dc787800b011901be0ac81510306086c03792851ced01be03792851d0501be03f92851cba148c3d28833051a049c15e804509f6141434f81f90b424b3498b84d3290e19fc33e87650bbe129c2a5856d00da01bc7e091c88437060c0a881590436141434f92cd09a64aa4a438fad0f4a3c1467e919b240200dc15e867f0eca4724807421ba86a054203fc6a701ca1cb4269850500fd05660a88183068a03ec07080a9286a02620a8c1830436293c9428dc70d3e4c5c6f492cd008a147c63785050d3e18949548029231e1ecc3e5882d237e36eca4381510a7a1594989813102b2472496383b30eca0a8c5d4843e82a3124c2da942480ff0bcc3a1827700fe05640a894871c65086e92a834483eb46fc05341838432496c28481f5186e1a7c41490bb03064b0a10cd2550819085e27392cc8407028c10141658766059210ac4e32035084e025804083473a4c14684ff271e07f20c1c26f00ae4b1a0b0d24b07a105560c18e54829b42a40d1400b8552002a08bd25b013102ae055814d02c2045c075815503690036855909f001a01f206ccd8101b2042a108c689058e1404222828b03664e7a0a4c149004e0062107c0250249080e01a85db0405081e1d78a348403421499641ffa34a42d20fbcdd1033906c66c88d87004a3fb414481b083e700b403ec61f054242ac84f9183086601f20f7cce519d20d4474941ed8ba2187c89941e78c2250ba0f1c6dd05f9055e2bc815683c315e498541db8d36005a0dfc1111fb106ee6598cb71d060d4472e41a79b02369c61c8c3506a104960c6819902160d4407d4019808200640d383510249)))) (q (q (ReplayFast.packedGroup 6 0x49f42ef854b00461ecc3da882d0f3a462c033813f0119026e001803b1be902362b3824d0a7a07943034029805212d49e1408b82860084031824d00fd02260a6907680ff1acc305405786d20dd402b833a80ef01642f98d5880e7168c359889508b6359c89084d305ce10dc142402f9a2a138c2d093c720161ae401740718d5648c42e8887080c3169435a8d78809f11bc212402b9ffa1ad49778aec801b0ae479a917d0062187c7fb90ab001a0fbc18d8882801f0a9c299802b23be003a020c03523a50056280814f0159004e01c82c726c90026890832717c1001e27282a48007000c038804f00823652001c01300e2013c6d380070006140c03080370956155c03980d700123eb43d28f0500e2063c0278015010e028c04681b324020a5415e85ad28fa07446c581a9051e2afa030c0d700c101ce0388013009e0562038c0d7007201868cd8008809f001c016800324b6437c004818f04e24d7c2f98503009e0b2c2ba80250aa6502c7d687a50f523c143e08177027e09c4794813523860ecc2ea80a50b0d010600184e3257a001a017c18901d1002600180070a06513400a8e850026000c0038503002a0094043800901c616ac0dd829724de2252004c013002a3a0c01280890f4a1eb44428015001200bc737802501121e9430885010006020c23a88070b42000c35b8015004a02243d28fa91c623c1400380870296402c6b984d3007243c485080410b02163c15e81a916524474142402f802a3972009c0031522001e003802f0006004c00a80a31cee1d149f88e6e805f004c02e80708027001c00980151ae5004e00180132486002c00a808701460184001827725c5004e0098007002a035c03f8e85005e005403b80731cb901de00a8e6e80e729340e4402f81ae005401285cf03763a12009c0151cee001ea1a81b30006004c045850100e6063c0128fad233643c43d48037000e366c3e080e514aa00bc8818076811750d406b8ed0810b018c12686b70c1501fe0268002802750d40398013000601341e28d9080e7004c03f943501ae00940518e9b22a60e1a038c003002a021c0644061984a210c35980e90c06099403880730bf24c34989401980323092009c0131f5a1e94782800303664ff48f88d9b1d3601360728dfc80273eb400987a51e0a121400581b323e23b4200cd3ad1085004e7d687a51e0a4e82001c0150006006400987b30f4e01340da80ea809b4664009c003002a018405d80251e423fb401b8013009a05b41ae8167013601d40c3802d06a2006c0d68084809b004c030800305e602ec00c8015274204b4656804d035e02aa009c061000647ac00a81048007035c0598003002501063de87a51e0a438489c4013802a02a2001c003002601043e380bb00d6067c0d740419f5a1e9478181f480273eb43d28f0500061f1c01280410026022c8ca809d1e19010600187c70176035c051804100273eb43d28f050a0202ec84f90ab057a0b4c1d18f1b1e1a4e7401b809b00ea027c0168013003501060f98040814b0af49004003800600640764003831e02ec00a808701463eb43d4919b008a03ec052828f01f2043408988410fd609543e08045022620fc4538003052a09ac5b740a581763eb43d4919b008a03ec00387c1031e00540128087014602942dc80e7021a03e6536814926d6022a073c4870226046408e883b028a4eda04ec0e70139029605d8fad0f5220bc5f6919b008a044c41d885f0f5a21ec07d8475098e0ab401284930a8203e4143819d0c221e94782818f02121d0405286388213020c28a40a58d0a140490082bd014a01e409e812681f3184431f811310761c8c77440e7857a51f205dc015078a02a200cc0bb0032035c10140bba2560062042c0d72742069200cc0d7016648b41074015802a021400c915301f5021600a8019004a0214315922d024900660428015004a006405d8125002a038407d4019810a005400c80e7002a02ec3d987a725b60e340ce40e78a02035c86890a10502042a05dc01501d9021600a806181ae02ca00ac01500771aac27281ec802b043c01d80d71db6039c00c810f21661e9478291e7037206ac27f828d03fa0afc16182bd0f5220bc3e0879d0f7e035c01d8d2305e6168c01c80250106349c6948d251caa021405d8475002a3ad4768819517ca3b740ab815102a61b4437281630ade14f43388705023e4c742db806100c6051c1fd87df113a1e2c595878d01f20424433873b17b9018617d8061070628e455a82051575058e09f921d00c60ecc12682852386137a0a9c5a30dc6040c2a98165243a15b20a8c5b50baa443c371853d02a1039e00c810f09fe0a340fe82bd0f7e00ec06b8d291a4a3954996815301cd043e68a810f01ae3a920abc6cd03c5054e2ee81e2821f34542808019021e42d40d590a1057a1f1c2d180d719921efc71c80bb213e3a8c0df87a5098e20cc9f88e9308ea0ab42c686b324fa3a6c80583d909a62f94142845b2045043e05180190f661e9c0878d151d264b6c74587bd01c606047ec828708ea33243dd87c701ae0ebc9a28d4b02ae3a8c15685711e8249ec0be8c07202a1754a31410f8f661e9c3e38d151992508c0ca81531d15039e01a8ad3040102160f78ec480df04fc989403b8032021401280190072169c073810f00763b0c68e8d21075e055c0b9403b804a) (q (ReplayFast.packedGroup 6 0x1acc55b4093a5ea0012032c03f00c9023636f86ce80eb518403a4029805201aa045c12b14a2056c1cf822a8007000c6aa40898006355a042c0031c4d020e0018df880fb000c70740618006352202dc0031b6101660018c8080a7000c70a404d8006387a025c0031aa501160018e288073000c702403780063862019c003191900be0018c8a805300a400280cb081900a602e8012800b000c0024013800e02ca007d373146e418405a4007800e003c00980031c1e1b2408540138006003c065804d0009003e001806b000e36046a980130017034c0bd40078016003c31586110d12001c0168029009200bc54c804b01da02a49bb8107003603d40c78033116242bc01282bd0b6a1eb43d487ab2006126c27c87f70f821f5c266853d033a02fc08c844503563edca374033809602a4016818f11624d442da824d073900be36480298006001497a8db104e24fc470c92d10f5a21ec7578f14801f000c005800f001600a489780fa80531b24005401d80061684002400b8016004e2d0806a8017000c0098d5300d6141c00a8d3f00161a245338da6802b141c06384e70a4d004e359806a801b139ca23400b8012369c00390af0f5a21ec94687391e2a16d43fb806b0d6616840b088428013000c03584e5288e354a003c00900260034009828700a6002c00982890c3e42ac003819d0a0e405c27281750445001e0168049003603d49a283f1000e012c05380ed0152009c1a5401380060a1c0028efd1b620a34007d12f1c4d003600690170a560bdc00783d1051a3484049400f850e003477e82f70a56405c6fa8c730516024c6ed400d850e0bcc05b80fb01da0a3402d810680174f340834009800600246d3806b1aa6141c00592fb1a7d002e0048da700d60a240038d8a8013000c0358d53050e0a3440c8d3e8007003c00580090006139c2d08013001a3cdc06e8e5d21a24fc43598e6f2016023473b400da6220032009d31125ea35ca007c009264a000a005c00900064c94005801d0012000c27385a1184a1acc805800f01b1002e017800309fe002c34493a1058e1ee43da87f7110a1e7463481e70bbe00cc00a80130072022a00ac02f003a06cc004800309ce13fc75480150b4200a4a4c8eaa8067000c97a8008805f074c001800901ae00bc6e88e5502aa03dc56a80891b5100be06b8ea50006002475a8191088a00bc97a8da8805f06cc0a1903527f900560058d811b160a2c00a4013805e00246c082c700260312017c00321520022001c00301da00767ef8008802b111403e4003801200c400580d70166184427f8003015211d46f980a70366067c0788009010600742698015021600bc0c08095012e40b484b85ad223a05bc0b882bd14c2006c90080370f66202c2c5857f14ae296446285610276050c130806a805f002400180a90016035c059861109fe11d46f980a7002a042c0d991fd055601ac0a193fd0f6e1f5c1358dd1033a06440f581e90b36110435a8c1e802b035c059801503ed007600580d70166184427f8003015211d46f980a70012007405092090556067400a810a803b002c00180a901ae02cc004861109fe11d46f980a70336067400a810b030206cc8e782ab00d6050c9fe81ff0f6e166c3eb86b504d607a4305844103b20cba00ac2110015000e0178015001213fc00580d7021602cc0538611036e000c035801d289e067404c818b08ee4442001c02f02160054001805d008a00cc0764045802a029c07b8577036e002c06b80b30c220024017810b09fe11d488882ad053206043e8922902d6134c7ff402f802a002400580d7009602cc03580a70aee04cc017401580120054017cfdf01d900560048197002a002406b80a31fde0c5c6e8829f09a649c410440158b4a065c06b82f301b611bc3078d8d08ae067c23780610d6a42f2004c0030012041a009c0f7044d0026004800b01ae000c6e98df718de31cc3448611002a37a4281802f0096168c69f811b0026177c3ab8d592546016422d809e805f000c00a8de90016035c6fb8dd3058e13fc0518dc727421ee444281e70bbe4d7c55e40158016035c0018df71ba61a2416384ff008a00bc6e381b3274200543dc87570b421acc04f87f7110a11040f39093062100be06b80031bee374c02585a31a7e43449f88de30d660232004cd15000600bc6f4804d1a7e008401c8c7318de035c6e3814327fa00a43d987b51bc61f2c3ce91bf00c636ec12686b70b4237f4576860b001202942e985c51dd6512c989402f809a002c06b80031bee18446398c6f09fe028c28180850d0a16840178d15112a01dc6f18dc709a2015c23584751be6027c3c391211b7644741b2843d02b605fc98981030ce102160018d3f015a02ec05585df000634fc010803902864ff43da879d010902ee00580d7000637dc30884ff0cd20af435c85a12016134c84b40ad8006221c3dd93fd015734546e3400986ea0de400440a582b64bfc1b38be0813f1acc3c2409b81ca05ea03ec00b058e486a007ce9300523a6a006c0d71d09002e00580fb0006041c06b80a3001e00340ce400f9e6a00c406b80a30772003c06d807c801f035c79a80a304ba3cd406a800e8017026c005809d8d56139c0f6400b8136002c5298ece8017026c97a8da70d66026c99293f100163b6c7618ea321a21684046c7b5106e011427d84b5094a) (ReplayFast.packedGroup 6 0x1aa404b8d67223a075a004c013009a3f643d4879d0f5a22143fb887b0f4a02cc27e8025033206340408441002e03ec00486111e2a4a3437787390f061d5c3358665057a0bec20c85a900e2026423b8c65007e14542b9806310ce0e2c0a087de806706ac0198f13014d00ee04185530b42002c3598edd21ed001e0018c24800b012405485a10882001c01d86b3000900e60058fc300a61d943b087551e761bec0574005800a371c9f88e831cde00e4742806d016201bc6124039949a3f643d6887b0b624a32003c0a9000600e400380731d0902d602680ed1de2041c1469045215d02c673b84b51cdd024e045839f149101be00180ab036a1ea43ce8a4d255a14f4742806d1cee01bc58840518ab6014409c809280bb0dec1b58a491095016e03d80ec807b017402d4003807a000a01cc039000500561dc8014805f00bc1964057805e015a01bc037208d015602a867c80eb01d468240af8ade18341cf86030aca04c477b40ad809a02b401b8048811f013405680370062006404781930091010e021804d015602bc00c8047218e0122057c0a5009902b6612804c808f011c9f8804c815700dc61240a589ce028e0168894802b11141e88121022d001600a8004802f005c1fc40a1802e06fa03cc01700f1027e1d88004813b005c088409ba93a0012049d03d0009024600b8b5c811f005c745408b825e0012044c7cd00090216619800481074bb4002407d8cce001203dc005002e02da03ad461000901ce7d8800480e34234002406d84e60012035c897000901860e3800480b7005c0794059817e0012028c051000901562868004809f005c751404d802e042a025c0171d49012600b8e5c808f005c7494045802e38e2021c0171d3500f6066800480730124002403781a20012019c1bd000900c60638004805f142c002402d8a0e0012015c0550009007682080048033374c00bc019000a005c7bf8005002e426435a8017005600740ce402b800a0b540678db8803b001400b915105aa033c1dc804f08de363c3978333168200aa00bc005002e007401782f30f8e0b5492a81290a1601543e682670be600b419d843519d90076017801d002e029a00ec0050196000c00e8185003e4702007c185001d007600e86b7000a00c400e80d3208d00c600e802f800a034c283852509a600140698507002e0b5478c80bd00a251ec142401d803a041a016c3692369009e04a8106802f001417980190f8e1ad40188027005a005c017850b0f9a17cc02b85ed25da11ac2a983e4805f00640168017006200ba016c0190d6a00c4013801d05e61f1c0168c210066041c04c8037245a03b201bc0050196297c0014033803203ea016c01901f6006400e802d00632264002402f800a02cc0218098805b001405481c30165009e002807500860dcc09b401da3e6001200cc6b70031006e761808f1be9006600280d3262d00460028051038a02e2006c28d01f90016002800d009600bc01980110032007410b801a803b037c002401b800a496c061401980663082008c04d009600dc0068019000600f400e8271000a293c02d8037010a026c03e869f0a5218342da83cf0a7a4c4c2b2802d00da004400d4019800a0064042808b03b6016c2d190c700710066002869f09ee141401384b50e8a01f4859828d07010036025802f000a00dc00680450062016c02c807d0032013486384b5007e00e42d18061010a42cc14687a5255a011c419853d027e15a4a2a40618d5617440388287207e30540444019800a140c03e803100b6003402e8045006601dc02b8061010a42cc14687ad10f63c542da80730031018600285032462509c99840598062016c002800d008a016454887450099016623a8033000a02143a2861101c2013401c818f20ba020c135850300ee015c35b85a108d62bb404f80b10f0e1cbc0a840318116001402280310109012e9f88004801f0b24886400d800e0112004c2c1049e0c32001c04b0006527404940038126016400482eb1fb601ac34f850706c20ecc312867d0be2003c1b48a3700061a7c61293130b422d747938fc30baa2d3a001c093009614f4048806b013a291c6ca85a10d46002c282800300b200240068061259a13442698897074a4b442da87ad0fee09cc42186031afa028c363807b014209cc0518603112e4aa40d080a5022a1e140ec8671164e14c45f340a5849a4aa42208309057a19fc593876f059e040457840a180b2360203dc2450d46225c28292a90b42291c005807b0142418407f9483164e05e41f481d881470da49cb8b0481433cec82c878680c31a8c06893168007002414380611fca000a030c28700b20a347f28060813b00246d34091801a34fa02cc04b1aee01aa006c00d000a139c9668058801b0034063806a801b01ac006806b09ce3c7c02c4089896a024443b936280b30164018808880b3022c0014027a866016a005c02f146e168401386f1198a183c0058058804f16841b686dd0ed2017c0178507002a48c429084e31a4a34746378ce7051a1a24308805f004e14b47de40978d520b9a04ac0af0115024e0038da8811702740024065896a0192029c5a1013d00c60189311007100c601893f1006d00c6992807d0d12139c049808b2412014c14581d3000e139c0a180311fdd022e23a861120ba020a018c09500620a7c0454095984a))) (q (ReplayFast.packedGroup 5 0x260048a7680bb4f1c0004037806e000202dd31300010166612800080a7210c000404f8016419a00ec00b003901360518000809313940004005800a0f82020c4e7000100f60048de2807700247624035801239ba019c00503d100c600281f0805f002c77b402d800a0c3a014c0050611009e00283128043002475c401f8d66000200dc0310001005e2d08000802b000400b8015004202ac8638e82802b3b3c0368075004a3b6c0008009000a002c03b8eb3002e00840558e67011200ac00f8087009e3a0c1e887bd0b421acc61287ad0f561fdc3eb8007262614f400d85b50c1a09340778015001e0af47298071013e01841cd9120800f0014003813f03d206ac02c8b5f03b10096000800b00ee00ec22a8461005d00860048ec2802f37d4009c0a5000100460008023106a20e441687a3091e4b54033400b80160002004d3f10001001e0168001800e02540838005012a013417682a103be42ac0ce80010e720e8c14487af0181001e002821900260084059804d00f603ec00b80ed0066041c14690b3001a1eb42da87f7016a0c3c12682bd00822fa401a8fc5068e134c0ce8001041a0a12002c00503a6001c0268029088a0674004803d012a374402d80a7200e1f22004c00700120014026844505da0672004c00700b600242668be88013001c002804d088a06740e9805b02be00a403c8685001206840ae8011004a024c5248399009218241d78007000a0134222819d00a60c04013840900ba01a40e78aac80bb0014003804d08861114223805d15662a1c54986ef06924efa02ec005000e0134221844527b6073c44e8a7f02462a22029c007000a01342228a6b039e2992024c0070bae016a013c005000e01342228a75039e29ba012c009000e00140268445033a074c03c805f005200943a7877700ba15b42b78531202a0fd2012c009000e00140148143000a074c003804d088a067402d815f034205742218447147228ec3738719113a203c9df82068013001c002804d088a067402d815f004e00240124027800e00140c78106804b001c002918d0051002600280070052013422281d3011629241cc8a40800f110435985a100a61e1c397800700da48ac6b38070800f0014003844100a61684359878700164fc40e98009011a0a4c298856d004a44841ba83651491009622080530b421acc3c380a309ca1cbc04d8024801300142208053184a028c2d086b30f0e1394397802509a6074c989856525f204c436f92ff00fe3bb49a34005800a02ac0048027020e00ce7ef805a8013002400240258eaa3cec1c84009809a0024144828d033a0e3407d40098432169422080330012) (q (ReplayFast.packedGroup 4 0x12c30880890be600ac0098019003e0044011800900fa009400b8057011e028404e87ab001e1f5c022800700b614f41d285b500a609bc027805f085a359a000c013001200540028de921660a343d687f7000200347684001809a134c00b801f0c56026c00d806b0122000200dc0170ada016c2988050800b020c044806d0056007c009801100c6002403e8015004a005c026855709a6008400d8df7046a3ad485987ad0f561fdc40d87d70016001c02d853d079e16d43188053000a09bc1d1801d0509008604e828b1bb5006e34480830aae005c044806300161fd47c88f1515e616d439c8053010a09bc017400b809a134c04185530aae009c016824d057a014c0388285001610d41da81cc8023002401080110036010402e4011801200840238015007a42cc14687ad00da1fdc0144009801213dc00f84b5007e004437085df00c2180c12685b500c9002624e8043007e005400f8013007a42cc14687ad0f4a1eac3fb88330fae00dc01a8009005300ec006c689001a009c2da824d00a5002602684d3003e00dc00b84f70012129c2ef806100520152004c54b0ada04fc00480310b0a00ca014c2bd0051005600a8049009900a61268028800300e4000406381560002001c0030001002e0058c5480af002c02b406180fe000202fc00b013d) (ReplayFast.packedGroup 1 0xb2000c02c8013002a018c004807d000202b473b8dc700da42cc1468e850f5a1a243fb800a8003000400a804300da)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok36657 : (runProg 6 (evenMask 217) (s36657,get4 s36657 0) p36657).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012556.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1.H2 := by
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
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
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
  have Z151 := (m.upC 3 0 [2, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z324 := (m.lowC 6 0 [7, 4, 14, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z381 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z387 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
  have Z394 := (m.upC 7 1 [5, 15, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z397 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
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
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z577 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z582 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z672 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z673 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z674 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z685 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z699 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z726 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z728 := (m.upC 14 0 [15, 12, 46] (by decide))
  have Z731 := (m.upC 14 0 [15, 10, 46] (by decide))
  have Z733 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z737 := (m.upC 14 0 [12, 10, 46] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z742 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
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
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z852 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z862 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z938 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z947 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z951 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z1006 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1012 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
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
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1089 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1092 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1109 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1110 := (m.upC 21 0 [23, 29, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1115 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1123 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1126 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1129 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1130 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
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
  have Z1148 := (m.sepC 22 (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1156 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1157 := (m.upC 22 0 [23, 30, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1176 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1178 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1182 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1183 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1188 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1189 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1202 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1205 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1208 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1214 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1223 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1225 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1226 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1230 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1233 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1234 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1235 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1239 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1241 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1244 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1246 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1247 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1248 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1249 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1258 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1269 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1270 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1284 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1296 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1360 := (m.pinC 26 0 (by decide))
  have Z1361 := (m.pinC 26 1 (by decide))
  have Z1362 := (m.upC 26 0 [27, 24] (by decide))
  have Z1363 := (m.upC 26 0 [27, 30] (by decide))
  have Z1364 := (m.upC 26 0 [27, 18] (by decide))
  have Z1368 := (m.upC 26 0 [24, 18] (by decide))
  have Z1369 := (m.upC 26 0 [24, 10] (by decide))
  have Z1371 := (m.upC 26 0 [30, 18] (by decide))
  have Z1372 := (m.upC 26 0 [30, 10] (by decide))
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
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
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
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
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
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1636 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
  have Z1881 := (m.upC 36 0 [38, 4] (by decide))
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
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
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
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2032 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2037 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2137 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2391 := (m.upC 46 0 [47, 38, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2407 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2497 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2503 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2558 := (m.upC 49 0 [53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2564 := (m.lowC 49 0 [48, 51, 53, 33, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2578 := (m.upC 49 1 [51, 53, 57] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2581 := (m.upC 49 1 [51, 57, 33] (by decide))
  have Z2582 := (m.upC 49 1 [51, 57, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2585 := (m.upC 49 1 [53, 57, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2587 := (m.upC 49 1 [57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2708 := (m.upC 52 0 [53, 60, 36] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2714 := (m.upC 52 0 [54, 60, 36] (by decide))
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
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2810 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2827 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2828 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2831 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2842 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2854 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2905 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2915 := (m.upC 56 0 [57, 60] (by decide))
  have Z2916 := (m.upC 56 0 [57, 48] (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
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
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2980 := (m.upC 57 1 [56, 49, 41] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3167 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3188 := (m.upC 61 1 [60, 63, 29] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3226 := (m.upC 62 0 [60, 54, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3241 := (m.upC 62 1 [63, 60, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3337 := (m.conC 10 (by decide))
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
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3479 := (m.bitC 16 1 (by decide))
  have Z3483 := (m.bitC 16 3 (by decide))
  have Z3486 := (m.bitC 16 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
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
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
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
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3922 := (m.poolC true [25] [4, 32] 0 1 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3988 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3992 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3995 := (m.poolC true [7, 22] [32] 0 0 (by decide))
  have Z3996 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z4000 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z4004 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4016 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4020 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4024 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4028 := (m.poolC true [7, 49] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 50] [32] 0 1 (by decide))
  have Z4033 := (m.poolC true [7, 55] [4] 0 0 (by decide))
  have Z4035 := (m.poolC true [7, 55] [32] 0 0 (by decide))
  have Z4036 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4040 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4045 := (m.poolC true [7, 62] [4] 0 0 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4064 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4068 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4072 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4076 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4088 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4096 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4100 := (m.poolC true [11, 49] [32] 0 1 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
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
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4180 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4192 := (m.poolC true [14, 19] [32] 0 1 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4200 := (m.poolC true [14, 22] [32] 0 1 (by decide))
  have Z4204 := (m.poolC true [14, 25] [32] 0 1 (by decide))
  have Z4208 := (m.poolC true [14, 28] [32] 0 1 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4220 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4228 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [14, 49] [32] 0 1 (by decide))
  have Z4236 := (m.poolC true [14, 50] [32] 0 1 (by decide))
  have Z4239 := (m.poolC true [14, 55] [32] 0 0 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4260 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4264 := (m.poolC true [19, 25] [32] 0 1 (by decide))
  have Z4268 := (m.poolC true [19, 28] [32] 0 1 (by decide))
  have Z4269 := (m.poolC true [19, 31] [4] 0 0 (by decide))
  have Z4271 := (m.poolC true [19, 31] [32] 0 0 (by decide))
  have Z4272 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4280 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4284 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4288 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4292 := (m.poolC true [19, 49] [32] 0 1 (by decide))
  have Z4300 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4301 := (m.poolC true [19, 59] [4] 0 0 (by decide))
  have Z4303 := (m.poolC true [19, 59] [32] 0 0 (by decide))
  have Z4304 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4320 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4324 := (m.poolC true [21, 28] [32] 0 1 (by decide))
  have Z4328 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4336 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4340 := (m.poolC true [21, 42] [32] 0 1 (by decide))
  have Z4344 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4348 := (m.poolC true [21, 49] [32] 0 1 (by decide))
  have Z4355 := (m.poolC true [21, 55] [32] 0 0 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4360 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4372 := (m.poolC true [22, 25] [32] 0 1 (by decide))
  have Z4376 := (m.poolC true [22, 28] [32] 0 1 (by decide))
  have Z4380 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4388 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4392 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4396 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4400 := (m.poolC true [22, 49] [32] 0 1 (by decide))
  have Z4404 := (m.poolC true [22, 50] [32] 0 1 (by decide))
  have Z4408 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4412 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4424 := (m.poolC true [25, 28] [32] 0 1 (by decide))
  have Z4428 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4432 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4436 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4444 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4448 := (m.poolC true [25, 49] [32] 0 1 (by decide))
  have Z4452 := (m.poolC true [25, 50] [32] 0 1 (by decide))
  have Z4456 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4460 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4472 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4476 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4480 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4488 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [28, 49] [32] 0 1 (by decide))
  have Z4500 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4504 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4508 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [28, 62] [32] 0 1 (by decide))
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
  have Z4596 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [41, 49] [32] 0 1 (by decide))
  have Z4608 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4612 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [42, 49] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [47, 49] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [47, 50] [32] 0 1 (by decide))
  have Z4660 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4664 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [49, 50] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [49, 55] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [49, 59] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [49, 61] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [49, 62] [32] 0 1 (by decide))
  have Z4700 := (m.poolC true [50, 59] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [50, 61] [32] 0 1 (by decide))
  have Z4712 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 28] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [7, 25, 49] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 28, 41] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 28, 50] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 28, 55] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 28, 59] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 28, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 42, 62] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 49, 55] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 49, 59] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 49, 61] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 49] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 49, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 50, 61] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [14, 19, 59] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 50, 61] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 28] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 41, 50] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [28, 50, 61] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 61, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [24] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [58] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 6] [24] 1 0 (by decide))
  have Z5966 := (m.poolC false [3, 12] [24] 1 0 (by decide))
  have Z5969 := (m.poolC false [3, 15] [24] 0 0 (by decide))
  have Z5971 := (m.poolC false [3, 15] [58] 0 0 (by decide))
  have Z5981 := (m.poolC false [3, 23] [24] 0 0 (by decide))
  have Z5982 := (m.poolC false [3, 23] [24] 1 0 (by decide))
  have Z5983 := (m.poolC false [3, 23] [58] 0 0 (by decide))
  have Z5984 := (m.poolC false [3, 23] [58] 0 1 (by decide))
  have Z5985 := (m.poolC false [3, 29] [24] 0 0 (by decide))
  have Z5987 := (m.poolC false [3, 29] [58] 0 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [24] 1 0 (by decide))
  have Z5993 := (m.poolC false [3, 34] [24] 0 0 (by decide))
  have Z5994 := (m.poolC false [3, 34] [24] 1 0 (by decide))
  have Z5995 := (m.poolC false [3, 34] [58] 0 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [58] 0 1 (by decide))
  have Z5997 := (m.poolC false [3, 39] [24] 0 0 (by decide))
  have Z5998 := (m.poolC false [3, 39] [24] 1 0 (by decide))
  have Z5999 := (m.poolC false [3, 39] [58] 0 0 (by decide))
  have Z6000 := (m.poolC false [3, 39] [58] 0 1 (by decide))
  have Z6005 := (m.poolC false [3, 45] [24] 0 0 (by decide))
  have Z6006 := (m.poolC false [3, 45] [24] 1 0 (by decide))
  have Z6007 := (m.poolC false [3, 45] [58] 0 0 (by decide))
  have Z6008 := (m.poolC false [3, 45] [58] 0 1 (by decide))
  have Z6017 := (m.poolC false [3, 53] [24] 0 0 (by decide))
  have Z6018 := (m.poolC false [3, 53] [24] 1 0 (by decide))
  have Z6019 := (m.poolC false [3, 53] [58] 0 0 (by decide))
  have Z6020 := (m.poolC false [3, 53] [58] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 54] [24] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 54] [58] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 6] [24] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 6] [58] 0 1 (by decide))
  have Z6041 := (m.poolC false [5, 15] [24] 0 0 (by decide))
  have Z6042 := (m.poolC false [5, 15] [24] 1 0 (by decide))
  have Z6043 := (m.poolC false [5, 15] [58] 0 0 (by decide))
  have Z6044 := (m.poolC false [5, 15] [58] 0 1 (by decide))
  have Z6053 := (m.poolC false [5, 23] [24] 0 0 (by decide))
  have Z6054 := (m.poolC false [5, 23] [24] 1 0 (by decide))
  have Z6055 := (m.poolC false [5, 23] [58] 0 0 (by decide))
  have Z6056 := (m.poolC false [5, 23] [58] 0 1 (by decide))
  have Z6057 := (m.poolC false [5, 29] [24] 0 0 (by decide))
  have Z6058 := (m.poolC false [5, 29] [24] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [24] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [58] 0 1 (by decide))
  have Z6065 := (m.poolC false [5, 34] [24] 0 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [24] 1 0 (by decide))
  have Z6067 := (m.poolC false [5, 34] [58] 0 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [58] 0 1 (by decide))
  have Z6077 := (m.poolC false [5, 45] [24] 0 0 (by decide))
  have Z6078 := (m.poolC false [5, 45] [24] 1 0 (by decide))
  have Z6079 := (m.poolC false [5, 45] [58] 0 0 (by decide))
  have Z6080 := (m.poolC false [5, 45] [58] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 53] [24] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 53] [58] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 54] [24] 1 0 (by decide))
  have Z6106 := (m.poolC false [6, 12] [24] 1 0 (by decide))
  have Z6110 := (m.poolC false [6, 15] [24] 1 0 (by decide))
  have Z6126 := (m.poolC false [6, 29] [24] 1 0 (by decide))
  have Z6130 := (m.poolC false [6, 33] [24] 1 0 (by decide))
  have Z6132 := (m.poolC false [6, 33] [58] 0 1 (by decide))
  have Z6134 := (m.poolC false [6, 34] [24] 1 0 (by decide))
  have Z6138 := (m.poolC false [6, 39] [24] 1 0 (by decide))
  have Z6145 := (m.poolC false [6, 45] [24] 0 0 (by decide))
  have Z6146 := (m.poolC false [6, 45] [24] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 45] [58] 0 1 (by decide))
  have Z6158 := (m.poolC false [6, 53] [24] 1 0 (by decide))
  have Z6162 := (m.poolC false [6, 54] [24] 1 0 (by decide))
  have Z6254 := (m.poolC false [12, 33] [24] 1 0 (by decide))
  have Z6258 := (m.poolC false [12, 34] [24] 1 0 (by decide))
  have Z6269 := (m.poolC false [12, 45] [24] 0 0 (by decide))
  have Z6270 := (m.poolC false [12, 45] [24] 1 0 (by decide))
  have Z6271 := (m.poolC false [12, 45] [58] 0 0 (by decide))
  have Z6272 := (m.poolC false [12, 45] [58] 0 1 (by decide))
  have Z6282 := (m.poolC false [12, 53] [24] 1 0 (by decide))
  have Z6286 := (m.poolC false [12, 54] [24] 1 0 (by decide))
  have Z6310 := (m.poolC false [15, 33] [24] 1 0 (by decide))
  have Z6312 := (m.poolC false [15, 33] [58] 0 1 (by decide))
  have Z6314 := (m.poolC false [15, 34] [24] 1 0 (by decide))
  have Z6316 := (m.poolC false [15, 34] [58] 0 1 (by decide))
  have Z6317 := (m.poolC false [15, 39] [24] 0 0 (by decide))
  have Z6318 := (m.poolC false [15, 39] [24] 1 0 (by decide))
  have Z6319 := (m.poolC false [15, 39] [58] 0 0 (by decide))
  have Z6320 := (m.poolC false [15, 39] [58] 0 1 (by decide))
  have Z6325 := (m.poolC false [15, 45] [24] 0 0 (by decide))
  have Z6326 := (m.poolC false [15, 45] [24] 1 0 (by decide))
  have Z6327 := (m.poolC false [15, 45] [58] 0 0 (by decide))
  have Z6328 := (m.poolC false [15, 45] [58] 0 1 (by decide))
  have Z6338 := (m.poolC false [15, 53] [24] 1 0 (by decide))
  have Z6343 := (m.poolC false [15, 54] [58] 0 0 (by decide))
  have Z6454 := (m.poolC false [23, 33] [24] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 33] [58] 0 1 (by decide))
  have Z6469 := (m.poolC false [23, 45] [24] 0 0 (by decide))
  have Z6470 := (m.poolC false [23, 45] [24] 1 0 (by decide))
  have Z6471 := (m.poolC false [23, 45] [58] 0 0 (by decide))
  have Z6472 := (m.poolC false [23, 45] [58] 0 1 (by decide))
  have Z6485 := (m.poolC false [23, 54] [24] 0 0 (by decide))
  have Z6488 := (m.poolC false [23, 54] [58] 0 1 (by decide))
  have Z6494 := (m.poolC false [29, 33] [24] 1 0 (by decide))
  have Z6509 := (m.poolC false [29, 45] [24] 0 0 (by decide))
  have Z6510 := (m.poolC false [29, 45] [24] 1 0 (by decide))
  have Z6512 := (m.poolC false [29, 45] [58] 0 1 (by decide))
  have Z6526 := (m.poolC false [29, 54] [24] 1 0 (by decide))
  have Z6533 := (m.poolC false [33, 34] [24] 0 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [24] 1 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [58] 0 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [58] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 39] [24] 1 0 (by decide))
  have Z6540 := (m.poolC false [33, 39] [58] 0 1 (by decide))
  have Z6545 := (m.poolC false [33, 45] [24] 0 0 (by decide))
  have Z6546 := (m.poolC false [33, 45] [24] 1 0 (by decide))
  have Z6547 := (m.poolC false [33, 45] [58] 0 0 (by decide))
  have Z6548 := (m.poolC false [33, 45] [58] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 53] [24] 1 0 (by decide))
  have Z6562 := (m.poolC false [33, 54] [24] 1 0 (by decide))
  have Z6564 := (m.poolC false [33, 54] [58] 0 1 (by decide))
  have Z6569 := (m.poolC false [34, 39] [24] 0 0 (by decide))
  have Z6570 := (m.poolC false [34, 39] [24] 1 0 (by decide))
  have Z6571 := (m.poolC false [34, 39] [58] 0 0 (by decide))
  have Z6572 := (m.poolC false [34, 39] [58] 0 1 (by decide))
  have Z6577 := (m.poolC false [34, 45] [24] 0 0 (by decide))
  have Z6578 := (m.poolC false [34, 45] [24] 1 0 (by decide))
  have Z6579 := (m.poolC false [34, 45] [58] 0 0 (by decide))
  have Z6580 := (m.poolC false [34, 45] [58] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 53] [24] 1 0 (by decide))
  have Z6592 := (m.poolC false [34, 53] [58] 0 1 (by decide))
  have Z6594 := (m.poolC false [34, 54] [24] 1 0 (by decide))
  have Z6605 := (m.poolC false [39, 45] [24] 0 0 (by decide))
  have Z6606 := (m.poolC false [39, 45] [24] 1 0 (by decide))
  have Z6607 := (m.poolC false [39, 45] [58] 0 0 (by decide))
  have Z6608 := (m.poolC false [39, 45] [58] 0 1 (by decide))
  have Z6617 := (m.poolC false [39, 53] [24] 0 0 (by decide))
  have Z6618 := (m.poolC false [39, 53] [24] 1 0 (by decide))
  have Z6619 := (m.poolC false [39, 53] [58] 0 0 (by decide))
  have Z6622 := (m.poolC false [39, 54] [24] 1 0 (by decide))
  have Z6624 := (m.poolC false [39, 54] [58] 0 1 (by decide))
  have Z6661 := (m.poolC false [45, 53] [24] 0 0 (by decide))
  have Z6662 := (m.poolC false [45, 53] [24] 1 0 (by decide))
  have Z6663 := (m.poolC false [45, 53] [58] 0 0 (by decide))
  have Z6664 := (m.poolC false [45, 53] [58] 0 1 (by decide))
  have Z6665 := (m.poolC false [45, 54] [24] 0 0 (by decide))
  have Z6666 := (m.poolC false [45, 54] [24] 1 0 (by decide))
  have Z6667 := (m.poolC false [45, 54] [58] 0 0 (by decide))
  have Z6668 := (m.poolC false [45, 54] [58] 0 1 (by decide))
  have Z6702 := (m.poolC false [53, 54] [24] 1 0 (by decide))
  have Z6704 := (m.poolC false [53, 54] [58] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 29] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 34] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 45] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 23] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 45] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 12, 53] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 54] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 29] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 45] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 45] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 54] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 45] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 45] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 45, 53] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 45, 54] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 45] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 29, 34] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 54] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 54] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 45] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 45, 54] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 12, 45] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 15, 34] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 15, 53] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 23, 33] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 45] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 23, 54] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 29, 34] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 29, 45] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 45] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 39] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 45] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 34, 53] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 54] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 39, 45] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 45, 53] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 45, 54] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 54] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 23, 34] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 23, 45] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 23, 53] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [12, 23, 54] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 29, 45] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 33, 45] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 34, 45] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 34, 53] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [12, 34, 54] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [12, 39, 45] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [12, 39, 53] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 39, 54] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 45, 53] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [12, 45, 54] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 29, 33] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 29, 53] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 29, 54] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 33, 45] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 33, 54] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 34, 45] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 34, 53] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 34, 54] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 45, 53] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 45, 54] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 53, 54] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 29, 34] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 29, 54] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 33, 54] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 45] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 45, 53] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 45, 54] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 53] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [29, 34, 54] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [29, 45, 53] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [29, 45, 54] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 45, 54] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 53, 54] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 45, 53] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 45, 54] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 53, 54] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [39, 45, 53] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [39, 45, 54] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [45, 53, 54] [] 0 0 (by decide))
  intro h8 h10 h18 h38 h46 h47 h74 h82 h85 h100 h108 h110 h116 h128
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u10 := posOk (f:=f) (i:=10) ((cell (p:=z) (x:=9) (s:=0) (by decide) (by decide)).mpr h10)
  have u18 := negOk (f:=f) (i:=18) (fun eq => h18 ((cell (p:=z) (x:=17) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u47 := posOk (f:=f) (i:=47) ((cell (p:=z) (x:=46) (s:=0) (by decide) (by decide)).mpr h47)
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u82 := posOk (f:=f) (i:=82) ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mpr h82)
  have u85 := posOk (f:=f) (i:=85) ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mpr h85)
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u81 := (R u85 (R u82 (R u65 Z862 65) 82) 85)
  have u21 := (R u85 Z1042 85)
  have u27 := Z1360
  have u91 := Z1361
  have u37 := Z1871
  have u101 := Z1872
  have u44 := (R u108 Z2223 108)
  have u111 := (R u47 Z2382 47)
  have u52 := (R u116 Z2647 116)
  have u57 := Z2912
  have u121 := Z2913
  have u124 := (R u128 (R u116 (R u108 Z3095 108) 116) 128)
  have u64 := (R u128 Z3264 128)
  have u69 := (R u101 (R u85 (R u65 Z239 65) 85) 101)
  have good : Claims4 f s36657 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3568,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z814,(R Z4612 u124 124),Z814,Z814⟩,⟨Z1542,Z5868,Z1542,Z1542⟩,⟨(R u116 Z2686 116),Z7073,(R u116 Z2686 116),(R u116 Z2686 116)⟩⟩,⟨⟨(R u37 (R u1 Z201 1) 37),Z3820,(R u37 (R u1 Z201 1) 37),(R u37 (R u1 Z201 1) 37)⟩,⟨(R u85 (R Z1092 u69 69) 85),(R (R Z4828 u8 8) u100 100),(R u85 (R Z1092 u69 69) 85),(R u85 (R Z1092 u69 69) 85)⟩,⟨(R u101 (R u65 Z1703 65) 101),Z6130,(R u101 (R u65 Z1703 65) 101),(R u101 (R u65 Z1703 65) 101)⟩,⟨Z2857,Z7466,Z2857,Z2857⟩⟩,⟨⟨(R u65 Z447 65),Z4076,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1212,Z5113,Z1212,Z1212⟩,⟨(R u37 Z1974 37),(R (R Z6580 u46 46) u110 110),(R u37 Z1974 37),(R u37 Z1974 37)⟩,(R u121 Z2980 121)⟩,⟨⟨Z671,(R Z4332 u100 100),Z671,Z671⟩,⟨(R u27 Z1395 27),Z5341,(R u27 Z1395 27),(R u27 Z1395 27)⟩,⟨(R u47 Z2386 47),(R (R Z6823 u46 46) u110 110),(R u47 Z2386 47),(R u47 Z2386 47)⟩,(R u128 (R Z3312 u124 124) 128)⟩⟩,⟨⟨⟨(R u10 (R u1 Z37 1) 10),Z3615,(R u10 (R u1 Z37 1) 10),(R u10 (R u1 Z37 1) 10)⟩,⟨(R u82 Z921 82),Z4688,(R u82 Z921 82),(R u82 Z921 82)⟩,⟨(R u27 Z1565 27),Z5987,(R u27 Z1565 27),(R u27 Z1565 27)⟩,⟨(R u101 Z2738 101),Z7142,(R u101 Z2738 101),(R u101 Z2738 101)⟩⟩,⟨⟨(R Z298 u69 69),Z3860,(R Z298 u69 69),(R Z298 u69 69)⟩,⟨(R u85 (R u82 Z1128 82) 85),(R Z4874 u8 8),(R u85 (R u82 Z1128 82) 85),(R u85 (R u82 Z1128 82) 85)⟩,⟨Z1786,Z6286,Z1786,Z1786⟩,⟨(R u116 Z2892 116),(R (R Z7661 u46 46) u110 110),(R u116 Z2892 116),(R u116 Z2892 116)⟩⟩,⟨⟨Z512,Z4148,Z512,Z512⟩,⟨Z1238,Z5173,Z1238,Z1238⟩,⟨(R Z2058 u100 100),(R (R Z6664 u46 46) u110 110),(R Z2058 u100 100),(R Z2058 u100 100)⟩,(R u57 Z3110 57)⟩,⟨⟨(R (R Z719 u74 74) u110 110),Z4396,(R (R Z719 u74 74) u110 110),(R (R Z719 u74 74) u110 110)⟩,⟨(R Z1446 u124 124),Z5388,(R Z1446 u124 124),(R Z1446 u124 124)⟩,⟨(R u128 (R u108 Z2478 108) 128),(R (R Z6857 u46 46) u110 110),(R u128 (R u108 Z2478 108) 128),(R u128 (R u108 Z2478 108) 128)⟩,Z3357⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3660,(R u1 Z99 1),(R u1 Z99 1)⟩,⟨(R u27 Z954 27),(R Z4755 u8 8),(R u27 Z954 27),(R u27 Z954 27)⟩,⟨Z1606,Z6019,Z1606,Z1606⟩,⟨(R Z2779 u38 38),Z7353,(R Z2779 u38 38),(R Z2779 u38 38)⟩⟩,⟨⟨Z380,Z3883,Z380,Z380⟩,⟨Z1155,Z5059,Z1155,Z1155⟩,⟨(R (R Z1844 u44 44) u52 52),Z6456,(R (R Z1844 u44 44) u52 52),(R (R Z1844 u44 44) u52 52)⟩,⟨(R u57 Z2923 57),Z7746,(R u57 Z2923 57),(R u57 Z2923 57)⟩⟩,⟨⟨(R u10 Z567 10),(R Z4216 u100 100),(R u10 Z567 10),(R u10 Z567 10)⟩,⟨(R u121 (R u91 Z1284 91) 121),Z5192,(R u121 (R u91 Z1284 91) 121),(R u121 (R u91 Z1284 91) 121)⟩,⟨(R u10 Z2137 10),Z6728,(R u10 Z2137 10),(R u10 Z2137 10)⟩,(R (R Z3181 u46 46) u64 64)⟩,⟨⟨Z755,Z4468,Z755,Z755⟩,⟨Z1504,Z5480,Z1504,Z1504⟩,⟨(R (R Z2567 u18 18) u52 52),Z6936,(R (R Z2567 u18 18) u52 52),(R (R Z2567 u18 18) u52 52)⟩,Z3415⟩⟩,⟨⟨⟨Z161,Z3762,Z161,Z161⟩,⟨Z1021,(R Z4783 u8 8),Z1021,Z1021⟩,⟨(R u128 Z1645 128),Z6062,(R u128 Z1645 128),(R u128 Z1645 128)⟩,⟨Z2821,Z7432,Z2821,Z2821⟩⟩,⟨⟨Z396,(R Z4020 u8 8),Z396,Z396⟩,⟨Z1184,Z5084,Z1184,Z1184⟩,⟨(R u101 (R Z1904 u69 69) 101),Z6538,(R u101 (R Z1904 u69 69) 101),(R u101 (R Z1904 u69 69) 101)⟩,(R u121 Z2944 121)⟩,⟨⟨Z630,Z4272,Z630,Z630⟩,⟨(R u27 Z1377 27),Z5308,(R u27 Z1377 27),(R u27 Z1377 27)⟩,⟨(R u108 Z2256 108),Z6771,(R u108 Z2256 108),(R u108 Z2256 108)⟩,(R u128 Z3239 128)⟩,⟨⟨Z789,Z4540,Z789,Z789⟩,⟨Z1524,(R Z5677 u124 124),Z1524,Z1524⟩,⟨Z2606,Z6993,Z2606,Z2606⟩,Z3486⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3575,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨Z819,Z4628,Z819,Z819⟩,⟨Z1546,(R Z5872 u124 124),Z1546,Z1546⟩,⟨(R (R u116 (R Z2697 u100 100) 116) u124 124),Z7080,(R (R u116 (R Z2697 u100 100) 116) u124 124),(R (R u116 (R Z2697 u100 100) 116) u124 124)⟩⟩,⟨⟨(R (R Z269 u8 8) u38 38),Z3826,(R (R Z269 u8 8) u38 38),(R (R Z269 u8 8) u38 38)⟩,⟨Z1109,(R Z4836 u8 8),Z1109,Z1109⟩,⟨Z1728,(R (R Z6145 u46 46) u110 110),Z1728,Z1728⟩,⟨Z2863,Z7634,Z2863,Z2863⟩⟩,⟨⟨(R u10 Z462 10),Z4096,(R u10 Z462 10),(R u10 Z462 10)⟩,⟨(R Z1222 u8 8),(R Z5135 u124 124),(R Z1222 u8 8),(R Z1222 u8 8)⟩,⟨(R u101 Z1996 101),(R (R Z6605 u46 46) u110 110),(R u101 Z1996 101),(R u101 Z1996 101)⟩,(R u57 (R u27 Z3003 27) 57)⟩,⟨⟨(R u10 Z676 10),Z4348,(R u10 Z676 10),(R u10 Z676 10)⟩,⟨(R u27 Z1399 27),Z5352,(R u27 Z1399 27),(R u27 Z1399 27)⟩,⟨(R u47 Z2392 47),Z6830,(R u47 Z2392 47),(R u47 Z2392 47)⟩,Z3317⟩⟩,⟨⟨⟨(R u10 (R u1 Z44 1) 10),Z3620,(R u10 (R u1 Z44 1) 10),(R u10 (R u1 Z44 1) 10)⟩,⟨(R u82 Z929 82),(R Z4712 u124 124),(R u82 Z929 82),(R u82 Z929 82)⟩,⟨(R u27 Z1572 27),Z5995,(R u27 Z1572 27),(R u27 Z1572 27)⟩,⟨(R u101 (R u85 Z2746 85) 101),(R (R Z7161 u46 46) u110 110),(R u101 (R u85 Z2746 85) 101),(R u101 (R u85 Z2746 85) 101)⟩⟩,⟨⟨(R Z323 u8 8),Z3864,(R Z323 u8 8),(R Z323 u8 8)⟩,⟨(R u82 Z1132 82),(R Z4888 u8 8),(R u82 Z1132 82),(R u82 Z1132 82)⟩,⟨(R Z1812 u100 100),Z6316,(R Z1812 u100 100),(R Z1812 u100 100)⟩,⟨(R u128 (R u116 Z2896 116) 128),(R (R Z7691 u46 46) u110 110),(R u128 (R u116 Z2896 116) 128),(R u128 (R u116 Z2896 116) 128)⟩⟩,⟨⟨(R u27 Z531 27),Z4164,(R u27 Z531 27),(R u27 Z531 27)⟩,⟨Z1246,Z5177,Z1246,Z1246⟩,⟨(R Z2062 u100 100),(R (R Z6668 u46 46) u110 110),(R Z2062 u100 100),(R Z2062 u100 100)⟩,(R u57 Z3117 57)⟩,⟨⟨(R (R Z723 u74 74) u110 110),(R Z4412 u124 124),(R (R Z723 u74 74) u110 110),(R (R Z723 u74 74) u110 110)⟩,⟨Z1470,(R Z5416 u124 124),Z1470,Z1470⟩,⟨(R u57 Z2490 57),(R (R Z6872 u46 46) u110 110),(R u57 Z2490 57),(R u57 Z2490 57)⟩,Z3375⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3668,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R u91 Z980 91),(R Z4761 u8 8),(R u91 Z980 91),(R u91 Z980 91)⟩,⟨(R Z1628 u64 64),Z6030,(R Z1628 u64 64),(R Z1628 u64 64)⟩,⟨Z2801,Z7367,Z2801,Z2801⟩⟩,⟨⟨Z384,(R Z3976 u8 8),Z384,Z384⟩,⟨Z1167,Z5066,Z1167,Z1167⟩,⟨(R u37 Z1885 37),(R (R Z6472 u46 46) u110 110),(R u37 Z1885 37),(R u37 Z1885 37)⟩,⟨(R u57 Z2929 57),(R (R Z7770 u46 46) u110 110),(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨Z582,Z4236,Z582,Z582⟩,⟨(R Z1329 u18 18),Z5206,(R Z1329 u18 18),(R Z1329 u18 18)⟩,⟨(R (R Z2168 u74 74) u110 110),Z6736,(R (R Z2168 u74 74) u110 110),(R (R Z2168 u74 74) u110 110)⟩,(R u128 Z3188 128)⟩,⟨⟨Z771,Z4488,Z771,Z771⟩,⟨Z1508,Z5493,Z1508,Z1508⟩,⟨(R u82 Z2574 82),Z6943,(R u82 Z2574 82),(R u82 Z2574 82)⟩,Z3441⟩⟩,⟨⟨⟨(R Z166 u8 8),Z3780,(R Z166 u8 8),(R Z166 u8 8)⟩,⟨(R u82 Z1027 82),(R (R Z4789 u8 8) u100 100),(R u82 Z1027 82),(R u82 Z1027 82)⟩,⟨Z1649,Z6067,Z1649,Z1649⟩,⟨Z2829,Z7442,Z2829,Z2829⟩⟩,⟨⟨Z400,(R Z4033 u8 8),Z400,Z400⟩,⟨(R u85 Z1189 85),Z5088,(R u85 Z1189 85),(R u85 Z1189 85)⟩,⟨(R u101 Z1937 101),(R (R Z6547 u46 46) u110 110),(R u101 Z1937 101),(R u101 Z1937 101)⟩,(R u57 Z2948 57)⟩,⟨⟨Z643,Z4288,Z643,Z643⟩,⟨(R u91 Z1381 91),Z5318,(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨(R (R u108 Z2272 108) u124 124),Z6781,(R (R u108 Z2272 108) u124 124),(R (R u108 Z2272 108) u124 124)⟩,(R Z3263 u111 111)⟩,⟨⟨(R Z798 u8 8),(R Z4556 u100 100),(R Z798 u8 8),(R Z798 u8 8)⟩,⟨Z1529,Z5700,Z1529,Z1529⟩,⟨(R Z2619 u52 52),(R (R Z7003 u46 46) u110 110),(R Z2619 u52 52),(R Z2619 u52 52)⟩,Z3512⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3591,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z823,Z4656,Z823,Z823⟩,⟨Z1550,Z5966,Z1550,Z1550⟩,⟨(R u37 Z2703 37),Z7116,(R u37 Z2703 37),(R u37 Z2703 37)⟩⟩,⟨⟨Z285,Z3833,Z285,Z285⟩,⟨(R (R Z1117 u18 18) u21 21),(R Z4845 u8 8),(R (R Z1117 u18 18) u21 21),(R (R Z1117 u18 18) u21 21)⟩,⟨Z1736,Z6162,Z1736,Z1736⟩,⟨(R (R Z2881 u52 52) u64 64),Z7644,(R (R Z2881 u52 52) u64 64),(R (R Z2881 u52 52) u64 64)⟩⟩,⟨⟨(R u10 Z472 10),Z4116,(R u10 Z472 10),(R u10 Z472 10)⟩,⟨(R Z1226 u8 8),Z5158,(R Z1226 u8 8),(R Z1226 u8 8)⟩,⟨Z2016,Z6617,Z2016,Z2016⟩,(R u121 (R u91 Z3038 91) 121)⟩,⟨⟨(R u10 Z683 10),Z4364,(R u10 Z683 10),(R u10 Z683 10)⟩,⟨(R u27 Z1403 27),Z5361,(R u27 Z1403 27),(R u27 Z1403 27)⟩,⟨(R u47 Z2401 47),Z6839,(R u47 Z2401 47),(R u47 Z2401 47)⟩,Z3327⟩⟩,⟨⟨⟨(R u82 (R u65 Z67 65) 82),Z3641,(R u82 (R u65 Z67 65) 82),(R u82 (R u65 Z67 65) 82)⟩,⟨(R u82 (R Z933 u81 81) 82),(R Z4733 u8 8),(R u82 (R Z933 u81 81) 82),(R u82 (R Z933 u81 81) 82)⟩,⟨(R u91 Z1586 91),Z5999,(R u91 Z1586 91),(R u91 Z1586 91)⟩,⟨Z2764,(R (R Z7301 u46 46) u110 110),Z2764,Z2764⟩⟩,⟨⟨Z334,Z3874,Z334,Z334⟩,⟨Z1136,(R (R Z4898 u8 8) u124 124),Z1136,Z1136⟩,⟨Z1817,Z6320,Z1817,Z1817⟩,⟨Z2901,(R (R Z7706 u46 46) u110 110),Z2901,Z2901⟩⟩,⟨⟨(R u91 Z548 91),Z4184,(R u91 Z548 91),(R u91 Z548 91)⟩,⟨Z1250,Z5182,Z1250,Z1250⟩,⟨(R u121 Z2093 121),Z6715,(R u121 Z2093 121),(R u121 Z2093 121)⟩,(R u121 Z3138 121)⟩,⟨⟨(R u47 Z731 47),(R Z4432 u100 100),(R u47 Z731 47),(R u47 Z731 47)⟩,⟨(R u85 Z1482 85),Z5429,(R u85 Z1482 85),(R u85 Z1482 85)⟩,⟨(R u121 Z2516 121),(R (R Z6895 u46 46) u110 110),(R u121 Z2516 121),(R u121 Z2516 121)⟩,Z3382⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3691,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z1006,(R Z4767 u8 8),Z1006,Z1006⟩,⟨(R Z1632 u64 64),Z6043,(R Z1632 u64 64),(R Z1632 u64 64)⟩,⟨Z2805,Z7375,Z2805,Z2805⟩⟩,⟨⟨Z388,(R Z3992 u8 8),Z388,Z388⟩,⟨(R u85 Z1175 85),Z5072,(R u85 Z1175 85),(R u85 Z1175 85)⟩,⟨(R u101 Z1891 101),(R (R Z6509 u46 46) u110 110),(R u101 Z1891 101),(R u101 Z1891 101)⟩,⟨(R u121 Z2933 121),(R (R Z7785 u46 46) u110 110),(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨(R u108 Z600 108),Z4248,(R u108 Z600 108),(R u108 Z600 108)⟩,⟨(R Z1356 u74 74),Z5218,(R Z1356 u74 74),(R Z1356 u74 74)⟩,⟨(R Z2194 u44 44),Z6740,(R Z2194 u44 44),(R Z2194 u44 44)⟩,(R u128 Z3199 128)⟩,⟨⟨(R Z775 u111 111),Z4508,(R Z775 u111 111),(R Z775 u111 111)⟩,⟨Z1512,(R Z5507 u124 124),Z1512,Z1512⟩,⟨(R u116 (R u82 Z2580 82) 116),Z6974,(R u116 (R u82 Z2580 82) 116),(R u116 (R u82 Z2580 82) 116)⟩,Z3449⟩⟩,⟨⟨⟨Z179,Z3789,Z179,Z179⟩,⟨(R u116 (R u82 Z1031 82) 116),(R Z4802 u8 8),(R u116 (R u82 Z1031 82) 116),(R u116 (R u82 Z1031 82) 116)⟩,⟨Z1653,(R (R Z6079 u46 46) u110 110),Z1653,Z1653⟩,⟨Z2839,Z7450,Z2839,Z2839⟩⟩,⟨⟨Z404,(R Z4044 u8 8),Z404,Z404⟩,⟨Z1199,Z5096,Z1199,Z1199⟩,⟨(R u47 (R u37 Z1960 37) 47),Z6564,(R u47 (R u37 Z1960 37) 47),(R u47 (R u37 Z1960 37) 47)⟩,(R u57 Z2952 57)⟩,⟨⟨Z650,(R Z4303 u124 124),Z650,Z650⟩,⟨(R u91 Z1385 91),Z5325,(R u91 Z1385 91),(R u91 Z1385 91)⟩,⟨Z2276,Z6785,Z2276,Z2276⟩,(R u128 Z3298 128)⟩,⟨⟨(R Z803 u8 8),(R Z4572 u100 100),(R Z803 u8 8),(R Z803 u8 8)⟩,⟨Z1533,(R Z5705 u124 124),Z1533,Z1533⟩,⟨(R u116 Z2627 116),Z7013,(R u116 Z2627 116),(R u116 Z2627 116)⟩,Z3536⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3602,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z828,Z4672,Z828,Z828⟩,⟨(R u27 Z1558 27),Z5982,(R u27 Z1558 27),(R u27 Z1558 27)⟩,⟨(R u101 Z2729 101),(R (R Z7131 u46 46) u110 110),(R u101 Z2729 101),(R u101 Z2729 101)⟩⟩,⟨⟨(R Z294 u69 69),Z3841,(R Z294 u69 69),(R Z294 u69 69)⟩,⟨(R u85 Z1124 85),(R (R Z4849 u8 8) u100 100),(R u85 Z1124 85),(R u85 Z1124 85)⟩,⟨(R Z1761 u100 100),(R (R Z6270 u46 46) u110 110),(R Z1761 u100 100),(R Z1761 u100 100)⟩,⟨(R u128 Z2887 128),Z7652,(R u128 Z2887 128),(R u128 Z2887 128)⟩⟩,⟨⟨(R u10 Z481 10),Z4132,(R u10 Z481 10),(R u10 Z481 10)⟩,⟨Z1230,Z5163,Z1230,Z1230⟩,⟨(R (R Z2034 u8 8) u38 38),Z6624,(R (R Z2034 u8 8) u38 38),(R (R Z2034 u8 8) u38 38)⟩,(R (R Z3076 u44 44) u52 52)⟩,⟨⟨Z700,Z4380,Z700,Z700⟩,⟨(R u91 Z1423 91),Z5372,(R u91 Z1423 91),(R u91 Z1423 91)⟩,⟨(R u47 Z2408 47),Z6848,(R u47 Z2408 47),(R u47 Z2408 47)⟩,Z3351⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3651,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R u27 Z941 27),(R (R Z4748 u8 8) u124 124),(R u27 Z941 27),(R u27 Z941 27)⟩,⟨(R u91 Z1596 91),(R (R Z6007 u46 46) u110 110),(R u91 Z1596 91),(R u91 Z1596 91)⟩,⟨(R Z2774 u38 38),(R (R Z7337 u46 46) u110 110),(R Z2774 u38 38),(R Z2774 u38 38)⟩⟩,⟨⟨(R Z348 u69 69),Z3879,(R Z348 u69 69),(R Z348 u69 69)⟩,⟨(R u82 Z1140 82),(R Z4988 u124 124),(R u82 Z1140 82),(R u82 Z1140 82)⟩,⟨Z1831,(R (R Z6328 u46 46) u110 110),Z1831,Z1831⟩,⟨(R u128 Z2905 128),(R (R Z7735 u46 46) u110 110),(R u128 Z2905 128),(R u128 Z2905 128)⟩⟩,⟨⟨(R u91 Z557 91),Z4200,(R u91 Z557 91),(R u91 Z557 91)⟩,⟨(R u57 (R u27 Z1258 27) 57),Z5188,(R u57 (R u27 Z1258 27) 57),(R u57 (R u27 Z1258 27) 57)⟩,⟨(R u121 Z2109 121),Z6721,(R u121 Z2109 121),(R u121 Z2109 121)⟩,Z3158⟩,⟨⟨(R u47 Z742 47),Z4452,(R u47 Z742 47),(R u47 Z742 47)⟩,⟨Z1500,(R Z5451 u124 124),Z1500,Z1500⟩,⟨Z2558,Z6923,Z2558,Z2558⟩,Z3388⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3719,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R Z1014 u52 52),(R Z4777 u8 8),(R Z1014 u52 52),(R Z1014 u52 52)⟩,⟨(R u128 Z1641 128),Z6055,(R u128 Z1641 128),(R u128 Z1641 128)⟩,⟨Z2811,Z7425,Z2811,Z2811⟩⟩,⟨⟨Z392,(R Z4004 u8 8),Z392,Z392⟩,⟨Z1180,Z5077,Z1180,Z1180⟩,⟨(R u101 Z1896 101),Z6533,(R u101 Z1896 101),(R u101 Z1896 101)⟩,⟨(R u121 Z2939 121),Z7815,(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨(R u108 Z611 108),Z4264,(R u108 Z611 108),(R u108 Z611 108)⟩,⟨(R u27 Z1368 27),(R Z5282 u124 124),(R u27 Z1368 27),(R u27 Z1368 27)⟩,⟨Z2211,Z6764,Z2211,Z2211⟩,(R u47 Z3225 47)⟩,⟨⟨Z781,Z4524,Z781,Z781⟩,⟨Z1516,Z5596,Z1516,Z1516⟩,⟨(R u82 Z2585 82),Z6983,(R u82 Z2585 82),(R u82 Z2585 82)⟩,Z3475⟩⟩,⟨⟨⟨(R Z190 u100 100),Z3813,(R Z190 u100 100),(R Z190 u100 100)⟩,⟨(R u116 Z1035 116),(R Z4822 u8 8),(R u116 Z1035 116),(R u116 Z1035 116)⟩,⟨(R u37 (R u1 Z1677 1) 37),Z6094,(R u37 (R u1 Z1677 1) 37),(R u37 (R u1 Z1677 1) 37)⟩,⟨Z2853,Z7458,Z2853,Z2853⟩⟩,⟨⟨(R u10 (R u1 Z415 1) 10),Z4056,(R u10 (R u1 Z415 1) 10),(R u10 (R u1 Z415 1) 10)⟩,⟨Z1205,Z5101,Z1205,Z1205⟩,⟨(R u37 Z1970 37),Z6572,(R u37 Z1970 37),(R u37 Z1970 37)⟩,(R u57 Z2956 57)⟩,⟨⟨(R Z666 u69 69),Z4316,(R Z666 u69 69),(R Z666 u69 69)⟩,⟨(R u91 Z1390 91),Z5329,(R u91 Z1390 91),(R u91 Z1390 91)⟩,⟨(R u101 Z2320 101),Z6818,(R u101 Z2320 101),(R u101 Z2320 101)⟩,(R u128 Z3305 128)⟩,⟨⟨Z809,(R Z4588 u100 100),Z809,Z809⟩,⟨Z1538,(R Z5811 u124 124),Z1538,Z1538⟩,⟨Z2646,(R (R Z7062 u46 46) u110 110),Z2646,Z2646⟩,Z3551⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3570,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z815,Z4616,Z815,Z815⟩,⟨Z1543,(R Z5869 u124 124),Z1543,Z1543⟩,⟨(R (R u116 (R Z2694 u100 100) 116) u124 124),Z7074,(R (R u116 (R Z2694 u100 100) 116) u124 124),(R (R u116 (R Z2694 u100 100) 116) u124 124)⟩⟩,⟨⟨(R u37 (R u1 Z207 1) 37),Z3823,(R u37 (R u1 Z207 1) 37),(R u37 (R u1 Z207 1) 37)⟩,⟨(R u85 (R (R Z1093 u69 69) u81 81) 85),(R Z4832 u8 8),(R u85 (R (R Z1093 u69 69) u81 81) 85),(R u85 (R (R Z1093 u69 69) u81 81) 85)⟩,⟨(R u101 (R u65 Z1704 65) 101),Z6132,(R u101 (R u65 Z1704 65) 101),(R u101 (R u65 Z1704 65) 101)⟩,⟨Z2858,(R (R Z7476 u46 46) u110 110),Z2858,Z2858⟩⟩,⟨⟨(R u65 Z450 65),Z4080,(R u65 Z450 65),(R u65 Z450 65)⟩,⟨Z1214,Z5114,Z1214,Z1214⟩,⟨(R u101 Z1985 101),Z6590,(R u101 Z1985 101),(R u101 Z1985 101)⟩,(R u121 Z2981 121)⟩,⟨⟨(R u10 Z672 10),Z4336,(R u10 Z672 10),(R u10 Z672 10)⟩,⟨(R u27 Z1396 27),(R Z5349 u124 124),(R u27 Z1396 27),(R u27 Z1396 27)⟩,⟨(R u47 Z2388 47),Z6826,(R u47 Z2388 47),(R u47 Z2388 47)⟩,(R u128 (R Z3313 u124 124) 128)⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3616,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u82 Z922 82),Z4692,(R u82 Z922 82),(R u82 Z922 82)⟩,⟨(R u27 Z1566 27),Z5990,(R u27 Z1566 27),(R u27 Z1566 27)⟩,⟨(R u101 Z2740 101),Z7143,(R u101 Z2740 101),(R u101 Z2740 101)⟩⟩,⟨⟨Z300,Z3861,Z300,Z300⟩,⟨(R u85 Z1129 85),(R Z4876 u8 8),(R u85 Z1129 85),(R u85 Z1129 85)⟩,⟨Z1787,Z6310,Z1787,Z1787⟩,⟨(R u128 Z2893 128),(R (R Z7675 u46 46) u110 110),(R u128 Z2893 128),(R u128 Z2893 128)⟩⟩,⟨⟨(R u27 Z518 27),(R Z4152 u100 100),(R u27 Z518 27),(R u27 Z518 27)⟩,⟨Z1239,Z5174,Z1239,Z1239⟩,⟨(R Z2059 u100 100),(R (R Z6665 u46 46) u110 110),(R Z2059 u100 100),(R Z2059 u100 100)⟩,(R u57 Z3111 57)⟩,⟨⟨(R (R Z720 u74 74) u110 110),Z4400,(R (R Z720 u74 74) u110 110),(R (R Z720 u74 74) u110 110)⟩,⟨Z1447,Z5389,Z1447,Z1447⟩,⟨(R u108 Z2479 108),Z6860,(R u108 Z2479 108),(R u108 Z2479 108)⟩,Z3359⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3661,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨(R u91 Z967 91),(R Z4757 u8 8),(R u91 Z967 91),(R u91 Z967 91)⟩,⟨Z1614,Z6020,Z1614,Z1614⟩,⟨Z2794,(R (R Z7356 u46 46) u110 110),Z2794,Z2794⟩⟩,⟨⟨Z381,Z3884,Z381,Z381⟩,⟨Z1156,(R Z5063 u100 100),Z1156,Z1156⟩,⟨(R u37 Z1879 37),(R (R Z6469 u46 46) u110 110),(R u37 Z1879 37),(R u37 Z1879 37)⟩,⟨(R u57 Z2924 57),(R (R Z7756 u46 46) u110 110),(R u57 Z2924 57),(R u57 Z2924 57)⟩⟩,⟨⟨(R u10 Z576 10),Z4220,(R u10 Z576 10),(R u10 Z576 10)⟩,⟨(R u121 (R u91 Z1293 91) 121),Z5199,(R u121 (R u91 Z1293 91) 121),(R u121 (R u91 Z1293 91) 121)⟩,⟨(R (R Z2138 u44 44) u46 46),Z6729,(R (R Z2138 u44 44) u46 46),(R (R Z2138 u44 44) u46 46)⟩,(R (R Z3182 u46 46) u64 64)⟩,⟨⟨Z758,Z4472,Z758,Z758⟩,⟨Z1505,Z5481,Z1505,Z1505⟩,⟨(R u116 Z2568 116),Z6937,(R u116 Z2568 116),(R u116 Z2568 116)⟩,Z3433⟩⟩,⟨⟨⟨(R Z162 u8 8),Z3763,(R Z162 u8 8),(R Z162 u8 8)⟩,⟨(R u116 Z1022 116),(R Z4785 u8 8),(R u116 Z1022 116),(R u116 Z1022 116)⟩,⟨Z1646,Z6064,Z1646,Z1646⟩,⟨Z2824,Z7434,Z2824,Z2824⟩⟩,⟨⟨Z397,(R Z4024 u8 8),Z397,Z397⟩,⟨(R u85 Z1186 85),(R Z5085 u124 124),(R u85 Z1186 85),(R u85 Z1186 85)⟩,⟨(R u101 Z1932 101),Z6540,(R u101 Z1932 101),(R u101 Z1932 101)⟩,(R u121 Z2945 121)⟩,⟨⟨Z639,(R Z4276 u100 100),Z639,Z639⟩,⟨(R u91 Z1378 91),Z5312,(R u91 Z1378 91),(R u91 Z1378 91)⟩,⟨(R u108 Z2262 108),(R (R Z6773 u46 46) u110 110),(R u108 Z2262 108),(R u108 Z2262 108)⟩,(R u128 Z3241 128)⟩,⟨⟨Z790,(R Z4544 u124 124),Z790,Z790⟩,⟨Z1525,Z5678,Z1525,Z1525⟩,⟨Z2613,(R (R Z6995 u46 46) u110 110),Z2613,Z2613⟩,Z3508⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3577,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z820,(R Z4640 u124 124),Z820,Z820⟩,⟨Z1547,Z5954,Z1547,Z1547⟩,⟨(R (R u116 (R Z2698 u100 100) 116) u124 124),Z7108,(R (R u116 (R Z2698 u100 100) 116) u124 124),(R (R u116 (R Z2698 u100 100) 116) u124 124)⟩⟩,⟨⟨(R (R Z270 u8 8) u38 38),Z3828,(R (R Z270 u8 8) u38 38),(R (R Z270 u8 8) u38 38)⟩,⟨Z1110,(R Z4840 u8 8),Z1110,Z1110⟩,⟨(R Z1733 u38 38),(R (R Z6146 u46 46) u110 110),(R Z1733 u38 38),(R Z1733 u38 38)⟩,⟨Z2869,(R (R Z7637 u46 46) u110 110),Z2869,Z2869⟩⟩,⟨⟨(R u10 Z463 10),Z4100,(R u10 Z463 10),(R u10 Z463 10)⟩,⟨Z1223,Z5136,Z1223,Z1223⟩,⟨(R u101 Z1997 101),(R (R Z6606 u46 46) u110 110),(R u101 Z1997 101),(R u101 Z1997 101)⟩,(R u57 (R u27 Z3012 27) 57)⟩,⟨⟨(R u10 Z677 10),Z4355,(R u10 Z677 10),(R u10 Z677 10)⟩,⟨(R u27 Z1400 27),Z5354,(R u27 Z1400 27),(R u27 Z1400 27)⟩,⟨(R u47 Z2394 47),(R (R Z6833 u46 46) u110 110),(R u47 Z2394 47),(R u47 Z2394 47)⟩,Z3319⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3632,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u82 (R Z930 u81 81) 82),Z4716,(R u82 (R Z930 u81 81) 82),(R u82 (R Z930 u81 81) 82)⟩,⟨(R u91 Z1580 91),Z5996,(R u91 Z1580 91),(R u91 Z1580 91)⟩,⟨Z2753,Z7297,Z2753,Z2753⟩⟩,⟨⟨(R Z324 u8 8),Z3866,(R Z324 u8 8),(R Z324 u8 8)⟩,⟨(R u82 Z1133 82),(R Z4890 u8 8),(R u82 Z1133 82),(R u82 Z1133 82)⟩,⟨(R Z1813 u100 100),Z6317,(R Z1813 u100 100),(R Z1813 u100 100)⟩,⟨(R u116 Z2897 116),(R (R Z7699 u46 46) u110 110),(R u116 Z2897 116),(R u116 Z2897 116)⟩⟩,⟨⟨(R u91 Z541 91),Z4168,(R u91 Z541 91),(R u91 Z541 91)⟩,⟨Z1247,Z5179,Z1247,Z1247⟩,⟨(R Z2063 u100 100),Z6702,(R Z2063 u100 100),(R Z2063 u100 100)⟩,(R u57 Z3118 57)⟩,⟨⟨Z724,Z4416,Z724,Z724⟩,⟨(R Z1473 u21 21),Z5417,(R Z1473 u21 21),(R Z1473 u21 21)⟩,⟨(R u57 Z2493 57),Z6881,(R u57 Z2493 57),(R u57 Z2493 57)⟩,Z3376⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3670,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R Z985 u81 81),(R Z4764 u8 8),(R Z985 u81 81),(R Z985 u81 81)⟩,⟨(R Z1629 u64 64),Z6032,(R Z1629 u64 64),(R Z1629 u64 64)⟩,⟨Z2802,Z7368,Z2802,Z2802⟩⟩,⟨⟨Z385,(R Z3980 u8 8),Z385,Z385⟩,⟨(R Z1169 u21 21),Z5067,(R Z1169 u21 21),(R Z1169 u21 21)⟩,⟨(R (R u37 Z1888 37) u38 38),Z6485,(R (R u37 Z1888 37) u38 38),(R (R u37 Z1888 37) u38 38)⟩,⟨(R u121 Z2930 121),Z7773,(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨(R Z590 u44 44),Z4239,(R Z590 u44 44),(R Z590 u44 44)⟩,⟨(R u82 Z1344 82),Z5208,(R u82 Z1344 82),(R u82 Z1344 82)⟩,⟨Z2170,Z6737,Z2170,Z2170⟩,Z3193⟩,⟨⟨(R Z772 u111 111),Z4492,(R Z772 u111 111),(R Z772 u111 111)⟩,⟨Z1509,(R Z5503 u124 124),Z1509,Z1509⟩,⟨(R u82 Z2577 82),Z6944,(R u82 Z2577 82),(R u82 Z2577 82)⟩,Z3443⟩⟩,⟨⟨⟨(R Z167 u8 8),Z3784,(R Z167 u8 8),(R Z167 u8 8)⟩,⟨(R u116 (R u82 Z1028 82) 116),(R (R Z4796 u8 8) u124 124),(R u116 (R u82 Z1028 82) 116),(R u116 (R u82 Z1028 82) 116)⟩,⟨(R u128 Z1650 128),Z6068,(R u128 Z1650 128),(R u128 Z1650 128)⟩,⟨Z2830,Z7444,Z2830,Z2830⟩⟩,⟨⟨Z401,(R Z4035 u8 8),Z401,Z401⟩,⟨(R u85 Z1190 85),Z5090,(R u85 Z1190 85),(R u85 Z1190 85)⟩,⟨(R u101 Z1938 101),(R (R Z6548 u46 46) u110 110),(R u101 Z1938 101),(R u101 Z1938 101)⟩,(R u57 Z2949 57)⟩,⟨⟨Z644,Z4292,Z644,Z644⟩,⟨(R u91 Z1382 91),Z5319,(R u91 Z1382 91),(R u91 Z1382 91)⟩,⟨(R (R u108 (R Z2273 u100 100) 108) u124 124),Z6782,(R (R u108 (R Z2273 u100 100) 108) u124 124),(R (R u108 (R Z2273 u100 100) 108) u124 124)⟩,(R u128 Z3292 128)⟩,⟨⟨(R Z799 u8 8),(R Z4560 u100 100),(R Z799 u8 8),(R Z799 u8 8)⟩,⟨Z1530,(R Z5702 u124 124),Z1530,Z1530⟩,⟨(R u116 Z2621 116),Z7006,(R u116 Z2621 116),(R u116 Z2621 116)⟩,Z3515⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3593,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z825,Z4660,Z825,Z825⟩,⟨Z1552,Z5969,Z1552,Z1552⟩,⟨(R u37 Z2708 37),Z7119,(R u37 Z2708 37),(R u37 Z2708 37)⟩⟩,⟨⟨Z287,Z3835,Z287,Z287⟩,⟨(R Z1121 u18 18),(R (R Z4846 u8 8) u124 124),(R Z1121 u18 18),(R Z1121 u18 18)⟩,⟨(R Z1737 u38 38),Z6254,(R Z1737 u38 38),(R Z1737 u38 38)⟩,⟨(R (R Z2884 u52 52) u64 64),(R (R Z7646 u46 46) u110 110),(R (R Z2884 u52 52) u64 64),(R (R Z2884 u52 52) u64 64)⟩⟩,⟨⟨(R u10 Z475 10),Z4120,(R u10 Z475 10),(R u10 Z475 10)⟩,⟨(R Z1227 u8 8),Z5159,(R Z1227 u8 8),(R Z1227 u8 8)⟩,⟨Z2028,Z6618,Z2028,Z2028⟩,(R u121 (R u91 Z3040 91) 121)⟩,⟨⟨Z685,Z4368,Z685,Z685⟩,⟨(R u27 Z1404 27),Z5362,(R u27 Z1404 27),(R u27 Z1404 27)⟩,⟨(R u47 Z2404 47),Z6840,(R u47 Z2404 47),(R u47 Z2404 47)⟩,Z3337⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3642,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u82 (R Z934 u81 81) 82),(R Z4734 u8 8),(R u82 (R Z934 u81 81) 82),(R u82 (R Z934 u81 81) 82)⟩,⟨(R u91 Z1590 91),Z6000,(R u91 Z1590 91),(R u91 Z1590 91)⟩,⟨Z2766,Z7305,Z2766,Z2766⟩⟩,⟨⟨Z336,Z3875,Z336,Z336⟩,⟨Z1137,(R (R Z4901 u8 8) u124 124),Z1137,Z1137⟩,⟨Z1819,(R (R Z6325 u46 46) u110 110),Z1819,Z1819⟩,⟨(R u128 (R u116 Z2902 116) 128),(R (R Z7720 u46 46) u110 110),(R u128 (R u116 Z2902 116) 128),(R u128 (R u116 Z2902 116) 128)⟩⟩,⟨⟨(R u91 Z550 91),Z4188,(R u91 Z550 91),(R u91 Z550 91)⟩,⟨Z1251,(R Z5184 u124 124),Z1251,Z1251⟩,⟨(R u121 Z2100 121),Z6716,(R u121 Z2100 121),(R u121 Z2100 121)⟩,(R u121 Z3144 121)⟩,⟨⟨(R u47 Z733 47),Z4436,(R u47 Z733 47),(R u47 Z733 47)⟩,⟨(R u85 Z1487 85),Z5430,(R u85 Z1487 85),(R u85 Z1487 85)⟩,⟨(R Z2537 u81 81),Z6898,(R Z2537 u81 81),(R Z2537 u81 81)⟩,Z3384⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3694,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R (R Z1011 u18 18) u52 52),(R Z4768 u8 8),(R (R Z1011 u18 18) u52 52),(R (R Z1011 u18 18) u52 52)⟩,⟨Z1634,Z6044,Z1634,Z1634⟩,⟨Z2806,(R (R Z7385 u46 46) u110 110),Z2806,Z2806⟩⟩,⟨⟨Z389,(R Z3995 u8 8),Z389,Z389⟩,⟨(R u85 Z1176 85),Z5073,(R u85 Z1176 85),(R u85 Z1176 85)⟩,⟨(R u101 Z1892 101),(R (R Z6510 u46 46) u110 110),(R u101 Z1892 101),(R u101 Z1892 101)⟩,⟨(R u121 Z2934 121),Z7794,(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨Z608,Z4252,Z608,Z608⟩,⟨(R u27 Z1362 27),Z5221,(R u27 Z1362 27),(R u27 Z1362 27)⟩,⟨(R u108 Z2198 108),(R (R Z6742 u46 46) u110 110),(R u108 Z2198 108),(R u108 Z2198 108)⟩,Z3202⟩,⟨⟨Z777,Z4512,Z777,Z777⟩,⟨Z1513,Z5528,Z1513,Z1513⟩,⟨(R u116 Z2581 116),(R (R Z6976 u46 46) u110 110),(R u116 Z2581 116),(R u116 Z2581 116)⟩,Z3469⟩⟩,⟨⟨⟨Z184,Z3792,Z184,Z184⟩,⟨Z1032,(R Z4809 u8 8),Z1032,Z1032⟩,⟨Z1659,(R (R Z6080 u46 46) u110 110),Z1659,Z1659⟩,⟨Z2841,Z7451,Z2841,Z2841⟩⟩,⟨⟨Z405,(R Z4045 u8 8),Z405,Z405⟩,⟨Z1201,Z5098,Z1201,Z1201⟩,⟨(R u37 Z1961 37),Z6569,(R u37 Z1961 37),(R u37 Z1961 37)⟩,(R u57 Z2953 57)⟩,⟨⟨Z656,(R Z4304 u124 124),Z656,Z656⟩,⟨(R u91 Z1387 91),Z5326,(R u91 Z1387 91),(R u91 Z1387 91)⟩,⟨(R u47 (R u37 Z2287 37) 47),(R (R Z6787 u46 46) u110 110),(R u47 (R u37 Z2287 37) 47),(R u47 (R u37 Z2287 37) 47)⟩,(R u128 Z3299 128)⟩,⟨⟨Z805,(R Z4576 u100 100),Z805,Z805⟩,⟨Z1534,(R Z5706 u124 124),Z1534,Z1534⟩,⟨(R u116 Z2630 116),Z7014,(R u116 Z2630 116),(R u116 Z2630 116)⟩,Z3545⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u69 69) u81 81),Z3603,(R (R (R u65 Z34 65) u69 69) u81 81),(R (R (R u65 Z34 65) u69 69) u81 81)⟩,⟨Z829,Z4676,Z829,Z829⟩,⟨(R u27 Z1559 27),Z5983,(R u27 Z1559 27),(R u27 Z1559 27)⟩,⟨(R u101 Z2732 101),Z7135,(R u101 Z2732 101),(R u101 Z2732 101)⟩⟩,⟨⟨(R Z295 u69 69),Z3854,(R Z295 u69 69),(R Z295 u69 69)⟩,⟨(R u85 Z1125 85),(R Z4855 u8 8),(R u85 Z1125 85),(R u85 Z1125 85)⟩,⟨(R Z1762 u100 100),(R (R Z6271 u46 46) u110 110),(R Z1762 u100 100),(R Z1762 u100 100)⟩,⟨Z2888,(R (R Z7654 u46 46) u110 110),Z2888,Z2888⟩⟩,⟨⟨(R u10 Z482 10),Z4136,(R u10 Z482 10),(R u10 Z482 10)⟩,⟨Z1233,Z5165,Z1233,Z1233⟩,⟨(R (R Z2035 u8 8) u38 38),(R (R Z6661 u46 46) u110 110),(R (R Z2035 u8 8) u38 38),(R (R Z2035 u8 8) u38 38)⟩,(R (R (R Z3077 u44 44) u52 52) u64 64)⟩,⟨⟨Z705,(R Z4384 u100 100),Z705,Z705⟩,⟨(R u91 Z1425 91),Z5385,(R u91 Z1425 91),(R u91 Z1425 91)⟩,⟨Z2435,(R (R Z6850 u46 46) u110 110),Z2435,Z2435⟩,Z3352⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3653,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨(R u27 Z945 27),(R Z4749 u8 8),(R u27 Z945 27),(R u27 Z945 27)⟩,⟨(R u91 Z1597 91),(R (R Z6008 u46 46) u110 110),(R u91 Z1597 91),(R u91 Z1597 91)⟩,⟨(R Z2776 u38 38),Z7340,(R Z2776 u38 38),(R Z2776 u38 38)⟩⟩,⟨⟨(R Z349 u69 69),Z3880,(R Z349 u69 69),(R Z349 u69 69)⟩,⟨Z1141,(R Z5009 u124 124),Z1141,Z1141⟩,⟨(R (R Z1839 u44 44) u52 52),Z6338,(R (R Z1839 u44 44) u52 52),(R (R Z1839 u44 44) u52 52)⟩,⟨(R u57 Z2915 57),Z7739,(R u57 Z2915 57),(R u57 Z2915 57)⟩⟩,⟨⟨(R u91 Z558 91),Z4204,(R u91 Z558 91),(R u91 Z558 91)⟩,⟨(R u57 (R u27 Z1267 27) 57),Z5189,(R u57 (R u27 Z1267 27) 57),(R u57 (R u27 Z1267 27) 57)⟩,⟨Z2112,Z6722,Z2112,Z2112⟩,Z3167⟩,⟨⟨Z751,Z4456,Z751,Z751⟩,⟨Z1501,Z5453,Z1501,Z1501⟩,⟨(R (R Z2563 u18 18) u52 52),(R (R Z6926 u46 46) u110 110),(R (R Z2563 u18 18) u52 52),(R (R Z2563 u18 18) u52 52)⟩,Z3390⟩⟩,⟨⟨⟨Z139,Z3750,Z139,Z139⟩,⟨(R (R Z1015 u18 18) u52 52),(R Z4780 u8 8),(R (R Z1015 u18 18) u52 52),(R (R Z1015 u18 18) u52 52)⟩,⟨(R u128 Z1642 128),Z6056,(R u128 Z1642 128),(R u128 Z1642 128)⟩,⟨Z2813,Z7426,Z2813,Z2813⟩⟩,⟨⟨Z393,(R Z4008 u8 8),Z393,Z393⟩,⟨Z1181,Z5079,Z1181,Z1181⟩,⟨(R u101 Z1898 101),Z6534,(R u101 Z1898 101),(R u101 Z1898 101)⟩,⟨(R u121 Z2940 121),(R (R Z7840 u46 46) u110 110),(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨(R Z612 u74 74),Z4268,(R Z612 u74 74),(R Z612 u74 74)⟩,⟨(R u27 Z1369 27),Z5283,(R u27 Z1369 27),(R u27 Z1369 27)⟩,⟨(R Z2222 u111 111),Z6767,(R Z2222 u111 111),(R Z2222 u111 111)⟩,Z3226⟩,⟨⟨Z783,Z4528,Z783,Z783⟩,⟨Z1518,Z5602,Z1518,Z1518⟩,⟨(R u82 Z2586 82),(R (R Z6986 u46 46) u110 110),(R u82 Z2586 82),(R u82 Z2586 82)⟩,Z3477⟩⟩,⟨⟨⟨(R Z191 u100 100),Z3816,(R Z191 u100 100),(R Z191 u100 100)⟩,⟨(R u85 Z1070 85),(R (R Z4823 u8 8) u124 124),(R u85 Z1070 85),(R u85 Z1070 85)⟩,⟨(R u37 (R u1 Z1678 1) 37),Z6106,(R u37 (R u1 Z1678 1) 37),(R u37 (R u1 Z1678 1) 37)⟩,⟨Z2854,Z7459,Z2854,Z2854⟩⟩,⟨⟨(R u1 Z417 1),Z4064,(R u1 Z417 1),(R u1 Z417 1)⟩,⟨Z1206,Z5107,Z1206,Z1206⟩,⟨(R u37 Z1971 37),(R (R Z6577 u46 46) u110 110),(R u37 Z1971 37),(R u37 Z1971 37)⟩,(R u121 Z2977 121)⟩,⟨⟨(R Z668 u69 69),Z4320,(R Z668 u69 69),(R Z668 u69 69)⟩,⟨(R u91 Z1392 91),Z5331,(R u91 Z1392 91),(R u91 Z1392 91)⟩,⟨(R u101 Z2322 101),Z6819,(R u101 Z2322 101),(R u101 Z2322 101)⟩,(R u128 Z3306 128)⟩,⟨⟨Z811,Z4596,Z811,Z811⟩,⟨Z1539,(R Z5814 u124 124),Z1539,Z1539⟩,⟨(R u116 Z2674 116),Z7070,(R u116 Z2674 116),(R u116 Z2674 116)⟩,Z3563⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3572,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨Z817,Z4620,Z817,Z817⟩,⟨Z1544,(R Z5870 u124 124),Z1544,Z1544⟩,⟨(R (R u116 Z2695 116) u124 124),(R (R Z7076 u46 46) u110 110),(R (R u116 Z2695 116) u124 124),(R (R u116 Z2695 116) u124 124)⟩⟩,⟨⟨(R u37 (R u1 Z212 1) 37),Z3824,(R u37 (R u1 Z212 1) 37),(R u37 (R u1 Z212 1) 37)⟩,⟨(R u85 (R (R Z1094 u69 69) u81 81) 85),(R Z4834 u8 8),(R u85 (R (R Z1094 u69 69) u81 81) 85),(R u85 (R (R Z1094 u69 69) u81 81) 85)⟩,⟨Z1712,Z6134,Z1712,Z1712⟩,⟨Z2859,(R (R Z7477 u46 46) u110 110),Z2859,Z2859⟩⟩,⟨⟨(R Z455 u74 74),(R Z4084 u100 100),(R Z455 u74 74),(R Z455 u74 74)⟩,⟨Z1216,Z5131,Z1216,Z1216⟩,⟨(R u101 Z1987 101),Z6592,(R u101 Z1987 101),(R u101 Z1987 101)⟩,(R u121 Z2982 121)⟩,⟨⟨Z673,Z4340,Z673,Z673⟩,⟨(R u27 Z1397 27),Z5350,(R u27 Z1397 27),(R u27 Z1397 27)⟩,⟨(R u47 Z2389 47),Z6827,(R u47 Z2389 47),(R u47 Z2389 47)⟩,(R u128 (R Z3315 u124 124) 128)⟩⟩,⟨⟨⟨(R u10 (R u1 Z40 1) 10),Z3618,(R u10 (R u1 Z40 1) 10),(R u10 (R u1 Z40 1) 10)⟩,⟨(R u82 Z924 82),(R Z4700 u124 124),(R u82 Z924 82),(R u82 Z924 82)⟩,⟨(R u27 Z1570 27),Z5993,(R u27 Z1570 27),(R u27 Z1570 27)⟩,⟨(R u101 (R u85 Z2742 85) 101),(R (R Z7146 u46 46) u110 110),(R u101 (R u85 Z2742 85) 101),(R u101 (R u85 Z2742 85) 101)⟩⟩,⟨⟨Z317,Z3862,Z317,Z317⟩,⟨(R u85 Z1130 85),(R Z4882 u8 8),(R u85 Z1130 85),(R u85 Z1130 85)⟩,⟨Z1788,Z6312,Z1788,Z1788⟩,⟨(R u128 Z2894 128),(R (R Z7676 u46 46) u110 110),(R u128 Z2894 128),(R u128 Z2894 128)⟩⟩,⟨⟨(R u27 Z522 27),Z4156,(R u27 Z522 27),(R u27 Z522 27)⟩,⟨Z1241,(R Z5175 u124 124),Z1241,Z1241⟩,⟨(R Z2060 u100 100),(R (R Z6666 u46 46) u110 110),(R Z2060 u100 100),(R Z2060 u100 100)⟩,(R u57 Z3112 57)⟩,⟨⟨(R Z721 u110 110),Z4404,(R Z721 u110 110),(R Z721 u110 110)⟩,⟨(R Z1468 u21 21),Z5401,(R Z1468 u21 21),(R Z1468 u21 21)⟩,⟨(R u128 (R u108 Z2480 108) 128),Z6861,(R u128 (R u108 Z2480 108) 128),(R u128 (R u108 Z2480 108) 128)⟩,Z3372⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3663,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨(R u91 Z971 91),(R (R Z4758 u8 8) u100 100),(R u91 Z971 91),(R u91 Z971 91)⟩,⟨Z1620,Z6022,Z1620,Z1620⟩,⟨Z2797,Z7362,Z2797,Z2797⟩⟩,⟨⟨Z382,Z3886,Z382,Z382⟩,⟨Z1157,Z5064,Z1157,Z1157⟩,⟨(R u37 Z1880 37),(R (R Z6470 u46 46) u110 110),(R u37 Z1880 37),(R u37 Z1880 37)⟩,⟨(R u57 Z2925 57),(R (R Z7757 u46 46) u110 110),(R u57 Z2925 57),(R u57 Z2925 57)⟩⟩,⟨⟨(R u10 Z577 10),Z4228,(R u10 Z577 10),(R u10 Z577 10)⟩,⟨(R u121 (R u91 Z1296 91) 121),Z5204,(R u121 (R u91 Z1296 91) 121),(R u121 (R u91 Z1296 91) 121)⟩,⟨(R u108 Z2145 108),Z6732,(R u108 Z2145 108),(R u108 Z2145 108)⟩,(R (R Z3184 u46 46) u64 64)⟩,⟨⟨Z761,(R Z4476 u100 100),Z761,Z761⟩,⟨Z1506,Z5484,Z1506,Z1506⟩,⟨(R u116 Z2570 116),Z6938,(R u116 Z2570 116),(R u116 Z2570 116)⟩,Z3434⟩⟩,⟨⟨⟨(R Z163 u8 8),Z3775,(R Z163 u8 8),(R Z163 u8 8)⟩,⟨(R u116 Z1025 116),(R Z4786 u8 8),(R u116 Z1025 116),(R u116 Z1025 116)⟩,⟨(R u128 Z1647 128),Z6065,(R u128 Z1647 128),(R u128 Z1647 128)⟩,⟨Z2827,(R (R Z7438 u46 46) u110 110),Z2827,Z2827⟩⟩,⟨⟨Z398,(R Z4028 u8 8),Z398,Z398⟩,⟨(R u85 Z1187 85),Z5086,(R u85 Z1187 85),(R u85 Z1187 85)⟩,⟨(R u101 Z1934 101),(R (R Z6545 u46 46) u110 110),(R u101 Z1934 101),(R u101 Z1934 101)⟩,Z2946⟩,⟨⟨Z640,Z4280,Z640,Z640⟩,⟨(R u91 Z1379 91),Z5313,(R u91 Z1379 91),(R u91 Z1379 91)⟩,⟨(R (R u108 (R Z2270 u100 100) 108) u124 124),Z6776,(R (R u108 (R Z2270 u100 100) 108) u124 124),(R (R u108 (R Z2270 u100 100) 108) u124 124)⟩,(R u128 Z3246 128)⟩,⟨⟨Z793,Z4548,Z793,Z793⟩,⟨Z1527,Z5679,Z1527,Z1527⟩,⟨(R Z2616 u52 52),Z6998,(R Z2616 u52 52),(R Z2616 u52 52)⟩,Z3509⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3579,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z821,Z4644,Z821,Z821⟩,⟨Z1548,Z5956,Z1548,Z1548⟩,⟨(R (R u116 (R Z2699 u100 100) 116) u124 124),Z7110,(R (R u116 (R Z2699 u100 100) 116) u124 124),(R (R u116 (R Z2699 u100 100) 116) u124 124)⟩⟩,⟨⟨(R (R Z271 u8 8) u38 38),Z3829,(R (R Z271 u8 8) u38 38),(R (R Z271 u8 8) u38 38)⟩,⟨Z1111,(R Z4842 u8 8),Z1111,Z1111⟩,⟨(R Z1734 u38 38),(R (R Z6148 u46 46) u110 110),(R Z1734 u38 38),(R Z1734 u38 38)⟩,⟨Z2875,Z7641,Z2875,Z2875⟩⟩,⟨⟨(R u10 Z466 10),Z4108,(R u10 Z466 10),(R u10 Z466 10)⟩,⟨(R Z1224 u8 8),Z5137,(R Z1224 u8 8),(R Z1224 u8 8)⟩,⟨(R u101 Z2000 101),(R (R Z6607 u46 46) u110 110),(R u101 Z2000 101),(R u101 Z2000 101)⟩,(R u57 (R u27 Z3014 27) 57)⟩,⟨⟨Z679,Z4356,Z679,Z679⟩,⟨(R u27 Z1401 27),Z5359,(R u27 Z1401 27),(R u27 Z1401 27)⟩,⟨(R u47 Z2395 47),Z6836,(R u47 Z2395 47),(R u47 Z2395 47)⟩,Z3321⟩⟩,⟨⟨⟨(R u82 (R u65 Z64 65) 82),Z3633,(R u82 (R u65 Z64 65) 82),(R u82 (R u65 Z64 65) 82)⟩,⟨(R u82 (R Z931 u81 81) 82),(R Z4724 u124 124),(R u82 (R Z931 u81 81) 82),(R u82 (R Z931 u81 81) 82)⟩,⟨(R u91 Z1584 91),Z5997,(R u91 Z1584 91),(R u91 Z1584 91)⟩,⟨Z2754,Z7298,Z2754,Z2754⟩⟩,⟨⟨Z326,Z3868,Z326,Z326⟩,⟨(R u82 Z1134 82),(R (R Z4891 u8 8) u124 124),(R u82 Z1134 82),(R u82 Z1134 82)⟩,⟨(R Z1814 u100 100),Z6318,(R Z1814 u100 100),(R Z1814 u100 100)⟩,⟨(R u116 Z2898 116),Z7702,(R u116 Z2898 116),(R u116 Z2898 116)⟩⟩,⟨⟨(R u91 Z544 91),Z4176,(R u91 Z544 91),(R u91 Z544 91)⟩,⟨Z1248,(R Z5180 u124 124),Z1248,Z1248⟩,⟨(R u57 Z2067 57),Z6704,(R u57 Z2067 57),(R u57 Z2067 57)⟩,(R u57 Z3123 57)⟩,⟨⟨Z726,Z4424,Z726,Z726⟩,⟨(R u85 Z1475 85),Z5422,(R u85 Z1475 85),(R u85 Z1475 85)⟩,⟨(R u57 Z2497 57),Z6886,(R u57 Z2497 57),(R u57 Z2497 57)⟩,Z3378⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3689,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z989,(R (R Z4765 u8 8) u124 124),Z989,Z989⟩,⟨(R Z1630 u64 64),Z6041,(R Z1630 u64 64),(R Z1630 u64 64)⟩,⟨Z2803,(R (R Z7371 u46 46) u110 110),Z2803,Z2803⟩⟩,⟨⟨Z386,(R Z3984 u8 8),Z386,Z386⟩,⟨(R Z1170 u21 21),Z5069,(R Z1170 u21 21),(R Z1170 u21 21)⟩,⟨(R u101 Z1889 101),Z6488,(R u101 Z1889 101),(R u101 Z1889 101)⟩,⟨(R u121 Z2931 121),Z7774,(R u121 Z2931 121),(R u121 Z2931 121)⟩⟩,⟨⟨Z596,Z4240,Z596,Z596⟩,⟨(R u82 Z1348 82),Z5214,(R u82 Z1348 82),(R u82 Z1348 82)⟩,⟨(R u47 Z2181 47),Z6738,(R u47 Z2181 47),(R u47 Z2181 47)⟩,(R u128 Z3195 128)⟩,⟨⟨(R Z773 u111 111),Z4500,(R Z773 u111 111),(R Z773 u111 111)⟩,⟨Z1510,Z5504,Z1510,Z1510⟩,⟨(R u116 Z2578 116),Z6972,(R u116 Z2578 116),(R u116 Z2578 116)⟩,Z3445⟩⟩,⟨⟨⟨Z172,Z3786,Z172,Z172⟩,⟨(R u82 Z1029 82),(R Z4797 u8 8),(R u82 Z1029 82),(R u82 Z1029 82)⟩,⟨(R u128 Z1651 128),(R (R Z6077 u46 46) u110 110),(R u128 Z1651 128),(R u128 Z1651 128)⟩,⟨Z2831,Z7445,Z2831,Z2831⟩⟩,⟨⟨Z402,(R Z4036 u8 8),Z402,Z402⟩,⟨Z1193,(R Z5092 u100 100),Z1193,Z1193⟩,⟨(R u101 Z1941 101),Z6558,(R u101 Z1941 101),(R u101 Z1941 101)⟩,(R u57 Z2950 57)⟩,⟨⟨Z645,Z4300,Z645,Z645⟩,⟨(R u91 Z1383 91),Z5323,(R u91 Z1383 91),(R u91 Z1383 91)⟩,⟨(R (R u108 (R Z2274 u100 100) 108) u124 124),Z6783,(R (R u108 (R Z2274 u100 100) 108) u124 124),(R (R u108 (R Z2274 u100 100) 108) u124 124)⟩,(R u128 Z3293 128)⟩,⟨⟨(R Z801 u8 8),(R Z4564 u100 100),(R Z801 u8 8),(R Z801 u8 8)⟩,⟨Z1531,Z5703,Z1531,Z1531⟩,⟨(R u116 Z2623 116),Z7007,(R u116 Z2623 116),(R u116 Z2623 116)⟩,Z3528⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3596,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z826,(R Z4664 u124 124),Z826,Z826⟩,⟨Z1553,Z5971,Z1553,Z1553⟩,⟨(R u37 Z2712 37),(R (R Z7122 u46 46) u110 110),(R u37 Z2712 37),(R u37 Z2712 37)⟩⟩,⟨⟨Z288,Z3837,Z288,Z288⟩,⟨(R u85 (R u82 Z1122 82) 85),(R Z4847 u8 8),(R u85 (R u82 Z1122 82) 85),(R u85 (R u82 Z1122 82) 85)⟩,⟨(R Z1759 u100 100),Z6258,(R Z1759 u100 100),(R Z1759 u100 100)⟩,⟨(R (R Z2885 u52 52) u64 64),Z7649,(R (R Z2885 u52 52) u64 64),(R (R Z2885 u52 52) u64 64)⟩⟩,⟨⟨(R u10 Z478 10),Z4124,(R u10 Z478 10),(R u10 Z478 10)⟩,⟨Z1228,Z5161,Z1228,Z1228⟩,⟨(R Z2032 u38 38),Z6619,(R Z2032 u38 38),(R Z2032 u38 38)⟩,(R u121 (R u91 Z3041 91) 121)⟩,⟨⟨(R u10 Z688 10),Z4372,(R u10 Z688 10),(R u10 Z688 10)⟩,⟨(R u91 Z1421 91),(R Z5370 u124 124),(R u91 Z1421 91),(R u91 Z1421 91)⟩,⟨(R u47 Z2406 47),(R (R Z6842 u46 46) u110 110),(R u47 Z2406 47),(R u47 Z2406 47)⟩,Z3339⟩⟩,⟨⟨⟨(R u82 (R u65 Z71 65) 82),Z3644,(R u82 (R u65 Z71 65) 82),(R u82 (R u65 Z71 65) 82)⟩,⟨Z936,(R Z4739 u8 8),Z936,Z936⟩,⟨(R u91 Z1591 91),(R (R Z6005 u46 46) u110 110),(R u91 Z1591 91),(R u91 Z1591 91)⟩,⟨Z2768,Z7334,Z2768,Z2768⟩⟩,⟨⟨Z343,Z3876,Z343,Z343⟩,⟨(R u82 Z1138 82),(R Z4918 u124 124),(R u82 Z1138 82),(R u82 Z1138 82)⟩,⟨Z1822,(R (R Z6326 u46 46) u110 110),Z1822,Z1822⟩,⟨(R u128 (R u116 Z2903 116) 128),(R (R Z7721 u46 46) u110 110),(R u128 (R u116 Z2903 116) 128),(R u128 (R u116 Z2903 116) 128)⟩⟩,⟨⟨(R u91 Z554 91),Z4192,(R u91 Z554 91),(R u91 Z554 91)⟩,⟨Z1252,Z5185,Z1252,Z1252⟩,⟨(R u121 Z2102 121),Z6719,(R u121 Z2102 121),(R u121 Z2102 121)⟩,(R u121 Z3150 121)⟩,⟨⟨(R u47 Z737 47),Z4444,(R u47 Z737 47),(R u47 Z737 47)⟩,⟨(R u85 Z1493 85),Z5445,(R u85 Z1493 85),(R u85 Z1493 85)⟩,⟨Z2541,Z6899,Z2541,Z2541⟩,Z3385⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3696,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R (R Z1012 u18 18) u52 52),(R Z4772 u8 8),(R (R Z1012 u18 18) u52 52),(R (R Z1012 u18 18) u52 52)⟩,⟨(R u128 Z1636 128),Z6053,(R u128 Z1636 128),(R u128 Z1636 128)⟩,⟨Z2808,(R (R Z7386 u46 46) u110 110),Z2808,Z2808⟩⟩,⟨⟨Z390,(R Z3996 u8 8),Z390,Z390⟩,⟨(R u85 Z1177 85),Z5075,(R u85 Z1177 85),(R u85 Z1177 85)⟩,⟨(R u101 Z1894 101),(R (R Z6512 u46 46) u110 110),(R u101 Z1894 101),(R u101 Z1894 101)⟩,⟨(R u121 Z2935 121),(R (R Z7805 u46 46) u110 110),(R u121 Z2935 121),(R u121 Z2935 121)⟩⟩,⟨⟨(R u108 Z609 108),Z4256,(R u108 Z609 108),(R u108 Z609 108)⟩,⟨(R u27 Z1363 27),Z5233,(R u27 Z1363 27),(R u27 Z1363 27)⟩,⟨(R u108 Z2200 108),Z6745,(R u108 Z2200 108),(R u108 Z2200 108)⟩,(R Z3209 u110 110)⟩,⟨⟨Z778,(R Z4516 u100 100),Z778,Z778⟩,⟨Z1514,Z5530,Z1514,Z1514⟩,⟨(R u116 (R u82 Z2582 82) 116),Z6979,(R u116 (R u82 Z2582 82) 116),(R u116 (R u82 Z2582 82) 116)⟩,Z3470⟩⟩,⟨⟨⟨Z188,Z3810,Z188,Z188⟩,⟨(R u116 Z1033 116),(R (R Z4810 u8 8) u124 124),(R u116 Z1033 116),(R u116 Z1033 116)⟩,⟨(R u37 (R u1 Z1666 1) 37),Z6090,(R u37 (R u1 Z1666 1) 37),(R u37 (R u1 Z1666 1) 37)⟩,⟨Z2842,Z7453,Z2842,Z2842⟩⟩,⟨⟨Z406,(R Z4048 u8 8),Z406,Z406⟩,⟨Z1202,(R Z5099 u124 124),Z1202,Z1202⟩,⟨(R u37 Z1962 37),Z6570,(R u37 Z1962 37),(R u37 Z1962 37)⟩,(R u57 Z2954 57)⟩,⟨⟨Z660,Z4308,Z660,Z660⟩,⟨(R u91 Z1388 91),Z5327,(R u91 Z1388 91),(R u91 Z1388 91)⟩,⟨(R u47 (R u37 Z2290 37) 47),Z6790,(R u47 (R u37 Z2290 37) 47),(R u47 (R u37 Z2290 37) 47)⟩,(R u128 Z3300 128)⟩,⟨⟨Z806,(R (R Z4580 u100 100) u124 124),Z806,Z806⟩,⟨Z1536,Z5707,Z1536,Z1536⟩,⟨Z2632,(R (R Z7024 u46 46) u110 110),Z2632,Z2632⟩,Z3546⟩⟩⟩,⟨⟨⟨⟨Z35,Z3613,Z35,Z35⟩,⟨(R (R Z852 u18 18) u21 21),Z4680,(R (R Z852 u18 18) u21 21),(R (R Z852 u18 18) u21 21)⟩,⟨(R u27 Z1560 27),Z5984,(R u27 Z1560 27),(R u27 Z1560 27)⟩,⟨(R u101 Z2734 101),Z7137,(R u101 Z2734 101),(R u101 Z2734 101)⟩⟩,⟨⟨(R Z296 u69 69),Z3858,(R Z296 u69 69),(R Z296 u69 69)⟩,⟨(R u85 (R u82 Z1126 82) 85),(R (R Z4864 u8 8) u100 100),(R u85 (R u82 Z1126 82) 85),(R u85 (R u82 Z1126 82) 85)⟩,⟨Z1765,(R (R Z6272 u46 46) u110 110),Z1765,Z1765⟩,⟨(R u128 (R u116 Z2890 116) 128),Z7657,(R u128 (R u116 Z2890 116) 128),(R u128 (R u116 Z2890 116) 128)⟩⟩,⟨⟨(R u10 Z484 10),Z4140,(R u10 Z484 10),(R u10 Z484 10)⟩,⟨Z1234,Z5171,Z1234,Z1234⟩,⟨(R (R Z2037 u8 8) u38 38),(R (R Z6662 u46 46) u110 110),(R (R Z2037 u8 8) u38 38),(R (R Z2037 u8 8) u38 38)⟩,Z3105⟩,⟨⟨Z711,Z4388,Z711,Z711⟩,⟨(R u91 Z1426 91),Z5386,(R u91 Z1426 91),(R u91 Z1426 91)⟩,⟨(R u47 Z2444 47),Z6853,(R u47 Z2444 47),(R u47 Z2444 47)⟩,Z3353⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3656,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R u27 Z947 27),(R Z4751 u8 8),(R u27 Z947 27),(R u27 Z947 27)⟩,⟨(R u91 Z1598 91),Z6017,(R u91 Z1598 91),(R u91 Z1598 91)⟩,⟨(R Z2777 u38 38),Z7341,(R Z2777 u38 38),(R Z2777 u38 38)⟩⟩,⟨⟨(R Z350 u69 69),Z3881,(R Z350 u69 69),(R Z350 u69 69)⟩,⟨Z1148,Z5057,Z1148,Z1148⟩,⟨(R (R Z1842 u44 44) u52 52),Z6343,(R (R Z1842 u44 44) u52 52),(R (R Z1842 u44 44) u52 52)⟩,⟨(R u57 Z2916 57),(R (R Z7742 u46 46) u110 110),(R u57 Z2916 57),(R u57 Z2916 57)⟩⟩,⟨⟨Z560,Z4208,Z560,Z560⟩,⟨(R u57 (R u27 Z1269 27) 57),(R Z5190 u124 124),(R u57 (R u27 Z1269 27) 57),(R u57 (R u27 Z1269 27) 57)⟩,⟨Z2117,Z6723,Z2117,Z2117⟩,(R (R Z3179 u46 46) u64 64)⟩,⟨⟨Z752,(R Z4460 u124 124),Z752,Z752⟩,⟨Z1502,Z5477,Z1502,Z1502⟩,⟨(R (R Z2564 u18 18) u52 52),Z6934,(R (R Z2564 u18 18) u52 52),(R (R Z2564 u18 18) u52 52)⟩,Z3412⟩⟩,⟨⟨⟨Z141,Z3752,Z141,Z141⟩,⟨(R u82 Z1016 82),(R (R Z4781 u8 8) u124 124),(R u82 Z1016 82),(R u82 Z1016 82)⟩,⟨Z1643,Z6057,Z1643,Z1643⟩,⟨Z2815,(R (R Z7428 u46 46) u110 110),Z2815,Z2815⟩⟩,⟨⟨Z394,(R (R Z4012 u8 8) u100 100),Z394,Z394⟩,⟨Z1182,Z5081,Z1182,Z1182⟩,⟨(R u101 Z1899 101),Z6535,(R u101 Z1899 101),(R u101 Z1899 101)⟩,(R u121 Z2941 121)⟩,⟨⟨Z618,Z4269,Z618,Z618⟩,⟨(R u27 Z1371 27),Z5305,(R u27 Z1371 27),(R u27 Z1371 27)⟩,⟨(R u108 Z2250 108),Z6769,(R u108 Z2250 108),(R u108 Z2250 108)⟩,(R u47 Z3231 47)⟩,⟨⟨Z784,Z4532,Z784,Z784⟩,⟨Z1519,(R Z5650 u124 124),Z1519,Z1519⟩,⟨(R u82 Z2587 82),Z6990,(R u82 Z2587 82),(R u82 Z2587 82)⟩,Z3479⟩⟩,⟨⟨⟨(R Z192 u100 100),Z3817,(R Z192 u100 100),(R Z192 u100 100)⟩,⟨(R u85 (R (R Z1089 u69 69) u81 81) 85),(R Z4824 u8 8),(R u85 (R (R Z1089 u69 69) u81 81) 85),(R u85 (R (R Z1089 u69 69) u81 81) 85)⟩,⟨(R u101 (R u65 Z1692 65) 101),Z6110,(R u101 (R u65 Z1692 65) 101),(R u101 (R u65 Z1692 65) 101)⟩,⟨Z2855,(R (R Z7462 u46 46) u110 110),Z2855,Z2855⟩⟩,⟨⟨(R u1 Z424 1),Z4068,(R u1 Z424 1),(R u1 Z424 1)⟩,⟨Z1208,Z5108,Z1208,Z1208⟩,⟨(R u47 (R u37 Z1972 37) 47),(R (R Z6578 u46 46) u110 110),(R u47 (R u37 Z1972 37) 47),(R u47 (R u37 Z1972 37) 47)⟩,(R u121 Z2978 121)⟩,⟨⟨(R Z669 u69 69),Z4324,(R Z669 u69 69),(R Z669 u69 69)⟩,⟨(R u91 Z1393 91),Z5338,(R u91 Z1393 91),(R u91 Z1393 91)⟩,⟨(R u47 Z2383 47),Z6820,(R u47 Z2383 47),(R u47 Z2383 47)⟩,(R u128 Z3310 128)⟩,⟨⟨Z812,Z4600,Z812,Z812⟩,⟨Z1540,(R Z5815 u124 124),Z1540,Z1540⟩,⟨(R u116 Z2677 116),Z7071,(R u116 Z2677 116),(R u116 Z2677 116)⟩,Z3564⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3574,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z818,Z4624,Z818,Z818⟩,⟨Z1545,Z5871,Z1545,Z1545⟩,⟨(R u116 (R Z2696 u100 100) 116),Z7079,(R u116 (R Z2696 u100 100) 116),(R u116 (R Z2696 u100 100) 116)⟩⟩,⟨⟨Z247,Z3825,Z247,Z247⟩,⟨Z1095,(R (R Z4835 u8 8) u124 124),Z1095,Z1095⟩,⟨Z1726,Z6138,Z1726,Z1726⟩,⟨Z2862,Z7486,Z2862,Z2862⟩⟩,⟨⟨(R u10 Z460 10),Z4088,(R u10 Z460 10),(R u10 Z460 10)⟩,⟨Z1219,Z5134,Z1219,Z1219⟩,⟨(R u101 Z1988 101),Z6594,(R u101 Z1988 101),(R u101 Z1988 101)⟩,(R Z2998 u124 124)⟩,⟨⟨Z674,Z4344,Z674,Z674⟩,⟨(R u27 Z1398 27),Z5351,(R u27 Z1398 27),(R u27 Z1398 27)⟩,⟨(R u47 Z2391 47),Z6829,(R u47 Z2391 47),(R u47 Z2391 47)⟩,(R u128 (R Z3316 u124 124) 128)⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3619,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u82 Z927 82),Z4704,(R u82 Z927 82),(R u82 Z927 82)⟩,⟨(R u27 Z1571 27),Z5994,(R u27 Z1571 27),(R u27 Z1571 27)⟩,⟨(R u101 (R u85 Z2745 85) 101),(R (R Z7160 u46 46) u110 110),(R u101 (R u85 Z2745 85) 101),(R u101 (R u85 Z2745 85) 101)⟩⟩,⟨⟨(R Z322 u8 8),Z3863,(R Z322 u8 8),(R Z322 u8 8)⟩,⟨(R u85 Z1131 85),(R Z4885 u8 8),(R u85 Z1131 85),(R u85 Z1131 85)⟩,⟨Z1791,Z6314,Z1791,Z1791⟩,⟨Z2895,Z7688,Z2895,Z2895⟩⟩,⟨⟨(R u27 Z524 27),Z4160,(R u27 Z524 27),(R u27 Z524 27)⟩,⟨Z1244,Z5176,Z1244,Z1244⟩,⟨Z2061,(R (R Z6667 u46 46) u110 110),Z2061,Z2061⟩,(R u57 Z3116 57)⟩,⟨⟨(R (R Z722 u74 74) u110 110),Z4408,(R (R Z722 u74 74) u110 110),(R (R Z722 u74 74) u110 110)⟩,⟨(R Z1469 u21 21),(R Z5415 u124 124),(R Z1469 u21 21),(R Z1469 u21 21)⟩,⟨(R u128 Z2481 128),(R (R Z6871 u46 46) u110 110),(R u128 Z2481 128),(R u128 Z2481 128)⟩,Z3373⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3666,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R u91 Z979 91),(R Z4759 u8 8),(R u91 Z979 91),(R u91 Z979 91)⟩,⟨Z1623,Z6024,Z1623,Z1623⟩,⟨Z2800,(R (R Z7364 u46 46) u110 110),Z2800,Z2800⟩⟩,⟨⟨Z383,Z3922,Z383,Z383⟩,⟨Z1158,Z5065,Z1158,Z1158⟩,⟨(R u37 Z1881 37),(R (R Z6471 u46 46) u110 110),(R u37 Z1881 37),(R u37 Z1881 37)⟩,⟨(R u57 Z2926 57),Z7766,(R u57 Z2926 57),(R u57 Z2926 57)⟩⟩,⟨⟨(R u10 Z579 10),Z4232,(R u10 Z579 10),(R u10 Z579 10)⟩,⟨Z1307,(R Z5205 u124 124),Z1307,Z1307⟩,⟨(R u108 Z2157 108),Z6733,(R u108 Z2157 108),(R u108 Z2157 108)⟩,(R u128 Z3186 128)⟩,⟨⟨Z764,Z4480,Z764,Z764⟩,⟨Z1507,Z5487,Z1507,Z1507⟩,⟨(R u116 (R u82 Z2571 82) 116),(R (R Z6940 u46 46) u110 110),(R u116 (R u82 Z2571 82) 116),(R u116 (R u82 Z2571 82) 116)⟩,Z3437⟩⟩,⟨⟨⟨(R Z164 u8 8),Z3776,(R Z164 u8 8),(R Z164 u8 8)⟩,⟨(R u82 Z1026 82),(R Z4787 u8 8),(R u82 Z1026 82),(R u82 Z1026 82)⟩,⟨(R u128 Z1648 128),Z6066,(R u128 Z1648 128),(R u128 Z1648 128)⟩,⟨Z2828,Z7441,Z2828,Z2828⟩⟩,⟨⟨Z399,(R Z4032 u8 8),Z399,Z399⟩,⟨(R u85 Z1188 85),Z5087,(R u85 Z1188 85),(R u85 Z1188 85)⟩,⟨(R u101 Z1935 101),(R (R Z6546 u46 46) u110 110),(R u101 Z1935 101),(R u101 Z1935 101)⟩,(R u57 Z2947 57)⟩,⟨⟨Z642,Z4284,Z642,Z642⟩,⟨(R u91 Z1380 91),Z5315,(R u91 Z1380 91),(R u91 Z1380 91)⟩,⟨(R u108 (R Z2271 u100 100) 108),Z6777,(R u108 (R Z2271 u100 100) 108),(R u108 (R Z2271 u100 100) 108)⟩,Z3252⟩,⟨⟨Z796,Z4552,Z796,Z796⟩,⟨Z1528,(R Z5699 u124 124),Z1528,Z1528⟩,⟨(R Z2618 u52 52),Z6999,(R Z2618 u52 52),(R Z2618 u52 52)⟩,Z3510⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3589,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z822,Z4652,Z822,Z822⟩,⟨Z1549,Z5958,Z1549,Z1549⟩,⟨Z2700,(R (R Z7112 u46 46) u110 110),Z2700,Z2700⟩⟩,⟨⟨(R Z272 u38 38),Z3830,(R Z272 u38 38),(R Z272 u38 38)⟩,⟨Z1115,(R Z4844 u8 8),Z1115,Z1115⟩,⟨(R Z1735 u38 38),Z6158,(R Z1735 u38 38),(R Z1735 u38 38)⟩,⟨(R (R Z2880 u52 52) u64 64),Z7643,(R (R Z2880 u52 52) u64 64),(R (R Z2880 u52 52) u64 64)⟩⟩,⟨⟨(R u10 Z471 10),(R Z4112 u124 124),(R u10 Z471 10),(R u10 Z471 10)⟩,⟨(R Z1225 u8 8),(R Z5153 u100 100),(R Z1225 u8 8),(R Z1225 u8 8)⟩,⟨Z2011,(R (R Z6608 u46 46) u110 110),Z2011,Z2011⟩,(R u57 (R u27 Z3015 27) 57)⟩,⟨⟨(R u10 Z682 10),(R Z4360 u124 124),(R u10 Z682 10),(R u10 Z682 10)⟩,⟨(R u27 Z1402 27),(R Z5360 u124 124),(R u27 Z1402 27),(R u27 Z1402 27)⟩,⟨(R u47 Z2398 47),Z6837,(R u47 Z2398 47),(R u47 Z2398 47)⟩,Z3322⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3635,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u82 (R Z932 u81 81) 82),(R Z4728 u124 124),(R u82 (R Z932 u81 81) 82),(R u82 (R Z932 u81 81) 82)⟩,⟨(R u91 Z1585 91),Z5998,(R u91 Z1585 91),(R u91 Z1585 91)⟩,⟨Z2760,Z7299,Z2760,Z2760⟩⟩,⟨⟨Z332,Z3873,Z332,Z332⟩,⟨Z1135,(R Z4892 u8 8),Z1135,Z1135⟩,⟨(R Z1815 u100 100),Z6319,(R Z1815 u100 100),(R Z1815 u100 100)⟩,⟨(R u128 Z2900 128),Z7703,(R u128 Z2900 128),(R u128 Z2900 128)⟩⟩,⟨⟨(R u91 Z546 91),(R Z4180 u124 124),(R u91 Z546 91),(R u91 Z546 91)⟩,⟨Z1249,Z5181,Z1249,Z1249⟩,⟨(R u57 Z2070 57),Z6713,(R u57 Z2070 57),(R u57 Z2070 57)⟩,(R u121 Z3132 121)⟩,⟨⟨(R u47 Z728 47),Z4428,(R u47 Z728 47),(R u47 Z728 47)⟩,⟨(R u85 Z1481 85),Z5423,(R u85 Z1481 85),(R u85 Z1481 85)⟩,⟨(R u57 Z2503 57),Z6892,(R u57 Z2503 57),(R u57 Z2503 57)⟩,Z3380⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3690,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z995,(R Z4766 u8 8),Z995,Z995⟩,⟨(R Z1631 u64 64),Z6042,(R Z1631 u64 64),(R Z1631 u64 64)⟩,⟨Z2804,Z7374,Z2804,Z2804⟩⟩,⟨⟨Z387,(R Z3988 u8 8),Z387,Z387⟩,⟨(R Z1172 u21 21),(R Z5070 u124 124),(R Z1172 u21 21),(R Z1172 u21 21)⟩,⟨(R u101 Z1890 101),Z6494,(R u101 Z1890 101),(R u101 Z1890 101)⟩,⟨(R u121 Z2932 121),(R (R Z7784 u46 46) u110 110),(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨(R u108 Z598 108),(R Z4244 u124 124),(R u108 Z598 108),(R u108 Z598 108)⟩,⟨(R u82 Z1351 82),Z5215,(R u82 Z1351 82),(R u82 Z1351 82)⟩,⟨(R u47 Z2188 47),Z6739,(R u47 Z2188 47),(R u47 Z2188 47)⟩,(R u128 Z3197 128)⟩,⟨⟨(R Z774 u111 111),(R Z4504 u124 124),(R Z774 u111 111),(R Z774 u111 111)⟩,⟨Z1511,Z5505,Z1511,Z1511⟩,⟨(R u116 Z2579 116),Z6973,(R u116 Z2579 116),(R u116 Z2579 116)⟩,Z3446⟩⟩,⟨⟨⟨Z178,Z3787,Z178,Z178⟩,⟨(R u116 (R u82 Z1030 82) 116),(R Z4800 u8 8),(R u116 (R u82 Z1030 82) 116),(R u116 (R u82 Z1030 82) 116)⟩,⟨(R u128 Z1652 128),(R (R Z6078 u46 46) u110 110),(R u128 Z1652 128),(R u128 Z1652 128)⟩,⟨Z2837,(R (R Z7447 u46 46) u110 110),Z2837,Z2837⟩⟩,⟨⟨Z403,(R (R Z4040 u8 8) u124 124),Z403,Z403⟩,⟨Z1194,Z5093,Z1194,Z1194⟩,⟨(R u37 Z1959 37),Z6562,(R u37 Z1959 37),(R u37 Z1959 37)⟩,(R u57 Z2951 57)⟩,⟨⟨Z647,(R Z4301 u124 124),Z647,Z647⟩,⟨(R u91 Z1384 91),(R Z5324 u124 124),(R u91 Z1384 91),(R u91 Z1384 91)⟩,⟨(R (R u108 (R Z2275 u100 100) 108) u124 124),Z6784,(R (R u108 (R Z2275 u100 100) 108) u124 124),(R (R u108 (R Z2275 u100 100) 108) u124 124)⟩,(R u128 Z3294 128)⟩,⟨⟨(R Z802 u8 8),(R Z4568 u100 100),(R Z802 u8 8),(R Z802 u8 8)⟩,⟨Z1532,Z5704,Z1532,Z1532⟩,⟨(R u116 Z2626 116),(R (R Z7010 u46 46) u110 110),(R u116 Z2626 116),(R u116 Z2626 116)⟩,Z3531⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3599,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z827,Z4668,Z827,Z827⟩,⟨(R u27 Z1554 27),Z5981,(R u27 Z1554 27),(R u27 Z1554 27)⟩,⟨(R u37 Z2714 37),Z7128,(R u37 Z2714 37),(R u37 Z2714 37)⟩⟩,⟨⟨Z293,Z3839,Z293,Z293⟩,⟨(R u85 Z1123 85),(R Z4848 u8 8),(R u85 Z1123 85),(R u85 Z1123 85)⟩,⟨(R Z1760 u100 100),(R (R Z6269 u46 46) u110 110),(R Z1760 u100 100),(R Z1760 u100 100)⟩,⟨(R u116 Z2886 116),Z7650,(R u116 Z2886 116),(R u116 Z2886 116)⟩⟩,⟨⟨(R u10 Z480 10),Z4128,(R u10 Z480 10),(R u10 Z480 10)⟩,⟨Z1229,(R Z5162 u124 124),Z1229,Z1229⟩,⟨(R (R Z2033 u8 8) u38 38),Z6622,(R (R Z2033 u8 8) u38 38),(R (R Z2033 u8 8) u38 38)⟩,(R (R (R Z3073 u44 44) u52 52) u64 64)⟩,⟨⟨Z699,Z4376,Z699,Z699⟩,⟨(R u91 Z1422 91),Z5371,(R u91 Z1422 91),(R u91 Z1422 91)⟩,⟨(R u47 Z2407 47),Z6846,(R u47 Z2407 47),(R u47 Z2407 47)⟩,Z3341⟩⟩,⟨⟨⟨Z88,Z3645,Z88,Z88⟩,⟨(R u27 Z938 27),(R (R Z4741 u8 8) u100 100),(R u27 Z938 27),(R u27 Z938 27)⟩,⟨(R u91 Z1592 91),(R (R Z6006 u46 46) u110 110),(R u91 Z1592 91),(R u91 Z1592 91)⟩,⟨Z2771,Z7335,Z2771,Z2771⟩⟩,⟨⟨(R Z347 u69 69),Z3877,(R Z347 u69 69),(R Z347 u69 69)⟩,⟨(R u82 Z1139 82),Z4962,(R u82 Z1139 82),(R u82 Z1139 82)⟩,⟨Z1825,(R (R Z6327 u46 46) u110 110),Z1825,Z1825⟩,⟨(R u116 Z2904 116),Z7733,(R u116 Z2904 116),(R u116 Z2904 116)⟩⟩,⟨⟨(R u91 Z555 91),Z4196,(R u91 Z555 91),(R u91 Z555 91)⟩,⟨Z1253,(R Z5187 u124 124),Z1253,Z1253⟩,⟨(R u121 Z2106 121),Z6720,(R u121 Z2106 121),(R u121 Z2106 121)⟩,Z3155⟩,⟨⟨(R u47 Z739 47),Z4448,(R u47 Z739 47),(R u47 Z739 47)⟩,⟨Z1496,Z5450,Z1496,Z1496⟩,⟨Z2547,Z6920,Z2547,Z2547⟩,Z3386⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3708,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R (R Z1013 u18 18) u52 52),(R Z4776 u8 8),(R (R Z1013 u18 18) u52 52),(R (R Z1013 u18 18) u52 52)⟩,⟨Z1640,Z6054,Z1640,Z1640⟩,⟨Z2810,Z7424,Z2810,Z2810⟩⟩,⟨⟨Z391,(R Z4000 u8 8),Z391,Z391⟩,⟨(R u85 Z1178 85),Z5076,(R u85 Z1178 85),(R u85 Z1178 85)⟩,⟨(R u101 Z1895 101),Z6526,(R u101 Z1895 101),(R u101 Z1895 101)⟩,⟨(R u121 Z2937 121),(R (R Z7806 u46 46) u110 110),(R u121 Z2937 121),(R u121 Z2937 121)⟩⟩,⟨⟨(R u108 Z610 108),Z4260,(R u108 Z610 108),(R u108 Z610 108)⟩,⟨(R u27 Z1364 27),Z5264,(R u27 Z1364 27),(R u27 Z1364 27)⟩,⟨(R u108 Z2205 108),Z6746,(R u108 Z2205 108),(R u108 Z2205 108)⟩,Z3211⟩,⟨⟨Z780,Z4520,Z780,Z780⟩,⟨Z1515,Z5586,Z1515,Z1515⟩,⟨(R u116 (R u82 Z2583 82) 116),Z6980,(R u116 (R u82 Z2583 82) 116),(R u116 (R u82 Z2583 82) 116)⟩,Z3472⟩⟩,⟨⟨⟨(R Z189 u100 100),Z3811,(R Z189 u100 100),(R Z189 u100 100)⟩,⟨(R u116 Z1034 116),(R Z4814 u8 8),(R u116 Z1034 116),(R u116 Z1034 116)⟩,⟨(R u37 (R u1 Z1672 1) 37),Z6092,(R u37 (R u1 Z1672 1) 37),(R u37 (R u1 Z1672 1) 37)⟩,⟨Z2850,(R (R Z7455 u46 46) u110 110),Z2850,Z2850⟩⟩,⟨⟨(R u10 (R u1 Z411 1) 10),Z4052,(R u10 (R u1 Z411 1) 10),(R u10 (R u1 Z411 1) 10)⟩,⟨Z1203,Z5100,Z1203,Z1203⟩,⟨(R u47 (R u37 Z1969 37) 47),Z6571,(R u47 (R u37 Z1969 37) 47),(R u47 (R u37 Z1969 37) 47)⟩,(R u57 Z2955 57)⟩,⟨⟨(R Z665 u69 69),Z4312,(R Z665 u69 69),(R Z665 u69 69)⟩,⟨(R u91 Z1389 91),Z5328,(R u91 Z1389 91),(R u91 Z1389 91)⟩,⟨(R u47 (R u37 Z2291 37) 47),Z6791,(R u47 (R u37 Z2291 37) 47),(R u47 (R u37 Z2291 37) 47)⟩,(R u128 Z3304 128)⟩,⟨⟨Z808,(R Z4584 u100 100),Z808,Z808⟩,⟨Z1537,(R Z5784 u100 100),Z1537,Z1537⟩,⟨Z2639,(R (R Z7025 u46 46) u110 110),Z2639,Z2639⟩,Z3550⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z3614,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u82 Z920 82),(R Z4684 u124 124),(R u82 Z920 82),(R u82 Z920 82)⟩,⟨(R u27 Z1564 27),Z5985,(R u27 Z1564 27),(R u27 Z1564 27)⟩,⟨(R u101 (R u85 Z2736 85) 101),(R (R Z7139 u46 46) u110 110),(R u101 (R u85 Z2736 85) 101),(R u101 (R u85 Z2736 85) 101)⟩⟩,⟨⟨(R Z297 u69 69),Z3859,(R Z297 u69 69),(R Z297 u69 69)⟩,⟨(R u85 (R u82 Z1127 82) 85),(R (R Z4866 u8 8) u100 100),(R u85 (R u82 Z1127 82) 85),(R u85 (R u82 Z1127 82) 85)⟩,⟨Z1773,Z6282,Z1773,Z1773⟩,⟨(R u116 Z2891 116),Z7658,(R u116 Z2891 116),(R u116 Z2891 116)⟩⟩,⟨⟨(R u10 Z485 10),Z4144,(R u10 Z485 10),(R u10 Z485 10)⟩,⟨Z1235,Z5172,Z1235,Z1235⟩,⟨Z2052,(R (R Z6663 u46 46) u110 110),Z2052,Z2052⟩,(R u57 Z3106 57)⟩,⟨⟨(R Z718 u74 74),Z4392,(R Z718 u74 74),(R Z718 u74 74)⟩,⟨(R u91 Z1428 91),(R Z5387 u124 124),(R u91 Z1428 91),(R u91 Z1428 91)⟩,⟨(R (R (R Z2461 u44 44) u46 46) u64 64),Z6854,(R (R (R Z2461 u44 44) u46 46) u64 64),(R (R (R Z2461 u44 44) u46 46) u64 64)⟩,Z3355⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3658,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R u27 Z951 27),(R Z4753 u8 8),(R u27 Z951 27),(R u27 Z951 27)⟩,⟨Z1603,Z6018,Z1603,Z1603⟩,⟨(R Z2778 u38 38),(R (R Z7347 u46 46) u110 110),(R Z2778 u38 38),(R Z2778 u38 38)⟩⟩,⟨⟨(R Z352 u69 69),Z3882,(R Z352 u69 69),(R Z352 u69 69)⟩,⟨Z1154,Z5058,Z1154,Z1154⟩,⟨(R (R Z1843 u44 44) u52 52),Z6454,(R (R Z1843 u44 44) u52 52),(R (R Z1843 u44 44) u52 52)⟩,⟨(R u57 Z2918 57),Z7745,(R u57 Z2918 57),(R u57 Z2918 57)⟩⟩,⟨⟨Z565,Z4212,Z565,Z565⟩,⟨(R u57 (R u27 Z1270 27) 57),(R Z5191 u124 124),(R u57 (R u27 Z1270 27) 57),(R u57 (R u27 Z1270 27) 57)⟩,⟨(R u10 Z2126 10),(R (R Z6725 u46 46) u110 110),(R u10 Z2126 10),(R u10 Z2126 10)⟩,(R Z3180 u64 64)⟩,⟨⟨Z753,Z4464,Z753,Z753⟩,⟨Z1503,(R Z5478 u124 124),Z1503,Z1503⟩,⟨(R (R Z2565 u18 18) u52 52),Z6935,(R (R Z2565 u18 18) u52 52),(R (R Z2565 u18 18) u52 52)⟩,Z3413⟩⟩,⟨⟨⟨Z151,Z3756,Z151,Z151⟩,⟨(R u116 (R u82 Z1019 82) 116),(R Z4782 u8 8),(R u116 (R u82 Z1019 82) 116),(R u116 (R u82 Z1019 82) 116)⟩,⟨Z1644,Z6058,Z1644,Z1644⟩,⟨Z2819,Z7431,Z2819,Z2819⟩⟩,⟨⟨Z395,(R Z4016 u8 8),Z395,Z395⟩,⟨Z1183,Z5083,Z1183,Z1183⟩,⟨(R u101 Z1901 101),Z6536,(R u101 Z1901 101),(R u101 Z1901 101)⟩,(R u121 Z2942 121)⟩,⟨⟨Z621,Z4271,Z621,Z621⟩,⟨(R u27 Z1372 27),(R Z5307 u124 124),(R u27 Z1372 27),(R u27 Z1372 27)⟩,⟨(R u108 Z2253 108),Z6770,(R u108 Z2253 108),(R u108 Z2253 108)⟩,(R Z3233 u64 64)⟩,⟨⟨Z787,Z4536,Z787,Z787⟩,⟨Z1521,(R Z5670 u100 100),Z1521,Z1521⟩,⟨Z2594,Z6992,Z2594,Z2594⟩,Z3483⟩⟩,⟨⟨⟨(R Z193 u100 100),Z3818,(R Z193 u100 100),(R Z193 u100 100)⟩,⟨(R u85 (R (R Z1091 u69 69) u81 81) 85),(R Z4826 u8 8),(R u85 (R (R Z1091 u69 69) u81 81) 85),(R u85 (R (R Z1091 u69 69) u81 81) 85)⟩,⟨(R u101 (R u65 Z1698 65) 101),Z6126,(R u101 (R u65 Z1698 65) 101),(R u101 (R u65 Z1698 65) 101)⟩,⟨Z2856,Z7465,Z2856,Z2856⟩⟩,⟨⟨(R u65 Z443 65),Z4072,(R u65 Z443 65),(R u65 Z443 65)⟩,⟨Z1210,Z5111,Z1210,Z1210⟩,⟨(R u47 (R u37 Z1973 37) 47),(R (R Z6579 u46 46) u110 110),(R u47 (R u37 Z1973 37) 47),(R u47 (R u37 Z1973 37) 47)⟩,(R u121 Z2979 121)⟩,⟨⟨(R Z670 u69 69),Z4328,(R Z670 u69 69),(R Z670 u69 69)⟩,⟨Z1394,Z5340,Z1394,Z1394⟩,⟨(R u47 Z2385 47),Z6821,(R u47 Z2385 47),(R u47 Z2385 47)⟩,(R u128 (R Z3311 u124 124) 128)⟩,⟨⟨Z813,Z4608,Z813,Z813⟩,⟨Z1541,Z5816,Z1541,Z1541⟩,⟨(R u116 Z2680 116),Z7072,(R u116 Z2680 116),(R u116 Z2680 116)⟩,Z3566⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p36657 ok36657)
