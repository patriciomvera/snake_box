import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H1_R1_H4_R1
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
private def s23319 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 1008900883859898412) (lf 57349) (lf 57349)) (node (lf 103915460010125) (lf 9298167911833444024360) (lf 103915460010125) (lf 103915460010125)) (node (lf 8855446076609906966728) (lf 130852890460196) (lf 8855446076609906966728) (lf 8855446076609906966728)) (lf 17114833147)) (node (node (lf 900812294652502150) (lf 1135033559263707238) (lf 900812294652502150) (lf 900812294652502150)) (node (lf 1368215) (lf 9372062987713613070400) (lf 1368215) (lf 1368215)) (node (lf 16846119067) (lf 140751448047696) (lf 16846119067) (lf 16846119067)) (lf 141304359002305)) (node (node (lf 102815008792731) (lf 136351119769646) (lf 102815008792731) (lf 102815008792731)) (node (lf 139100905971869) (lf 103363220307976) (lf 139100905971869) (lf 139100905971869)) (lf 134705543946405) (lf 3350935)) (node (node (lf 99517413531813) (lf 9297915703657241051164) (lf 99517413531813) (lf 99517413531813)) (node (lf 117661570236550) (lf 120955675049996) (lf 117661570236550) (lf 117661570236550)) (lf 140203907735783) (lf 3178881))) (node (node (node (lf 1335443) (lf 1144013270727770164) (lf 1335443) (lf 1335443)) (node (lf 105015240155279) (lf 9297969755648862617644) (lf 105015240155279) (lf 105015240155279)) (node (lf 6241820741) (lf 120958896275516) (lf 6241820741) (lf 6241820741)) (lf 114852675792889672658419772)) (node (node (lf 918828891447050372) (lf 94568469331996) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 16711688377) (lf 9298185950421209350228) (lf 16711688377) (lf 16711688377)) (lf 139103053766813) (lf 3162371)) (node (node (lf 51129237069837) (lf 138550948364346) (lf 51129237069837) (lf 51129237069837)) (node (lf 4228243487) (lf 114358336749576) (lf 4228243487) (lf 4228243487)) (lf 8121000009) (lf 3260753)) (node (node (lf 1368103) (lf 9150485866255372320796) (lf 1368103) (lf 1368103)) (node (lf 114912455598217) (lf 96766553096206) (lf 114912455598217) (lf 114912455598217)) (lf 141303419347153) (lf 15033524320))) (node (node (node (lf 11074117765) (lf 1135012668542779456) (lf 11074117765) (lf 11074117765)) (node (lf 1369129474381430824) (lf 1117024660526923820) (lf 1369129474381430824) (lf 1369129474381430824)) (node (lf 16711868629) (lf 96768029491236) (lf 16711868629) (lf 16711868629)) (lf 139104127525053)) (node (node (lf 14161240211) (lf 123155906297886) (lf 14161240211) (lf 14161240211)) (node (lf 1548349) (lf 1117024664285020260) (lf 1548349) (lf 1548349)) (lf 12913153246644708950046) (lf 3326221)) (node (node (lf 1302559) (lf 139652204838996) (lf 1302559) (lf 1302559)) (node (lf 11806208975238779568176) (lf 8781641045777941495816) (lf 11806208975238779568176) (lf 11806208975238779568176)) (lf 68726792478821) (lf 3441003)) (node (node (lf 89462576903014139050622984) (lf 9372062967922403770396) (lf 89462576903014139050622984) (lf 89462576903014139050622984)) (node (lf 1053962173398220938) (lf 107761669537806) (lf 1053962173398220938) (lf 1053962173398220938)) (lf 2056419) (lf 131951597019160))) (node (node (node (lf 40134926082057) (lf 1035945571368353878) (lf 40134926082057) (lf 40134926082057)) (node (lf 4094074917) (lf 9298023806540972556346) (lf 4094074917) (lf 4094074917)) (node (lf 16711753881) (lf 114361021104176) (lf 16711753881) (lf 16711753881)) (lf 140754603065534)) (node (node (lf 10671546515) (lf 95669054717996) (lf 10671546515) (lf 10671546515)) (node (lf 33538661785629) (lf 78074452492296) (lf 33538661785629) (lf 33538661785629)) (lf 15504007331) (lf 3326245)) (node (node (lf 1351717) (lf 17047617662) (lf 1351717) (lf 1351717)) (node (lf 1613893) (lf 96766418878476) (lf 1613893) (lf 1613893)) (lf 132507057627309) (lf 3408249)) (node (node (lf 59926672416805) (lf 8265006128515753967656) (lf 59926672416805) (lf 59926672416805)) (node (lf 7449731087) (lf 129752707727386) (lf 7449731087) (lf 7449731087)) (lf 16980549861) (lf 1144000076588236828)))) (node (node (node (node (lf 548871) (lf 963865987097739310) (lf 548871) (lf 548871)) (node (lf 846773498580074636) (lf 9150611973642008690728) (lf 846773498580074636) (lf 846773498580074636)) (node (lf 1080987069898670280) (lf 1605700) (lf 1080987069898670280) (lf 1080987069898670280)) (lf 17114816747)) (node (node (lf 221195) (lf 139654083993726) (lf 221195) (lf 221195)) (node (lf 3825639465) (lf 9298113886230101524552) (lf 3825639465) (lf 3825639465)) (node (lf 68725987057749) (lf 130857722298476) (lf 68725987057749) (lf 68725987057749)) (lf 141304224751857)) (node (node (lf 120407194820755) (lf 109963242962996) (lf 120407194820755) (lf 120407194820755)) (node (lf 9298023808194401697948) (lf 129751499767816) (lf 9298023808194401697948) (lf 9298023808194401697948)) (lf 1099004218327990436) (lf 3547567)) (node (node (lf 125906229469349) (lf 9297933718055750565916) (lf 125906229469349) (lf 125906229469349)) (node (lf 1646665) (lf 7231916387398939181068) (lf 1646665) (lf 1646665)) (lf 131407411994799) (lf 10604339230))) (node (node (node (lf 73733) (lf 963872584167505978) (lf 73733) (lf 73733)) (node (lf 131404458745999) (lf 9371783753541599313964) (lf 131404458745999) (lf 131404458745999)) (node (lf 14832804037) (lf 129755526299716) (lf 14832804037) (lf 14832804037)) (lf 141304224768189)) (node (node (lf 9961593097067773902854) (lf 105563585773596) (lf 9961593097067773902854) (lf 9961593097067773902854)) (node (lf 9150449853405299277976) (lf 1144046260975550548) (lf 9150449853405299277976) (lf 9150449853405299277976)) (lf 139103053717661) (lf 3449251)) (node (node (lf 6241624093) (lf 136352327729216) (lf 6241624093) (lf 6241624093)) (node (lf 12953575583) (lf 140746616209416) (lf 12953575583) (lf 12953575583)) (lf 1621361843396968488) (lf 3408215)) (node (node (lf 11745435815) (lf 9371909845535072895004) (lf 11745435815) (lf 11745435815)) (node (lf 876635) (lf 120955809267726) (lf 876635) (lf 876635)) (lf 1153054011731837136) (lf 16912572540))) (node (node (node (lf 1105927) (lf 1008916277022687304) (lf 1105927) (lf 1105927)) (node (lf 132503030849705) (lf 9372062976718496792620) (lf 132503030849705) (lf 132503030849705)) (node (lf 15101255833) (lf 120957285662756) (lf 15101255833) (lf 15101255833)) (lf 9445872513899808129212)) (node (node (lf 5704491033) (lf 94569274638376) (lf 5704491033) (lf 5704491033)) (node (lf 68723839311931) (lf 1117024664419237990) (lf 68723839311931) (lf 68723839311931)) (lf 6510321745) (lf 3260687)) (node (node (lf 87421577519247) (lf 16107962464) (lf 87421577519247) (lf 87421577519247)) (node (lf 141300197744817) (lf 78074720927756) (lf 141300197744817) (lf 141300197744817)) (lf 1639378441399517228) (lf 3260781)) (node (node (lf 101716705222821) (lf 8412724190796216795166) (lf 101716705222821) (lf 101716705222821)) (node (lf 14027432077) (lf 130851414065166) (lf 14027432077) (lf 14027432077)) (lf 2007157) (lf 774704907143184412))) (node (node (node (lf 9740205152083657170950) (lf 1026943869671735392) (lf 9740205152083657170950) (lf 9740205152083657170950)) (node (lf 134702859460773) (lf 1135039059975962682) (lf 134702859460773) (lf 134702859460773)) (node (lf 1117010369560772760) (lf 107764756545596) (lf 1117010369560772760) (lf 1117010369560772760)) (lf 70927023841377)) (node (node (lf 14429642887) (lf 109962706092076) (lf 14429642887) (lf 14429642887)) (node (lf 106115557187741) (lf 7231763262812585050120) (lf 106115557187741) (lf 106115557187741)) (lf 6778806341) (lf 3211569)) (node (node (lf 55528894308389) (lf 1080987066072563736) (lf 55528894308389) (lf 55528894308389)) (node (lf 11953940559313576148996) (lf 120955675049996) (lf 11953940559313576148996) (lf 11953940559313576148996)) (lf 9298240007368016167084) (lf 3187075)) (node (node (lf 33538124849165) (lf 9298023796645367906344) (lf 33538124849165) (lf 33538124849165)) (node (lf 1958095) (lf 7231862351899992031258) (lf 1958095) (lf 1958095)) (lf 16443547829) (lf 1035914785042776094)))) (node (node (node (node (lf 1138821) (lf 900818890849321012) (lf 1138821) (lf 1138821)) (node (lf 1062952877763625100) (lf 1135039058768003112) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 14698586323) (lf 1949806) (lf 14698586323) (lf 14698586323)) (lf 16846119099)) (node (node (lf 1155085) (lf 94568200896536) (lf 1155085) (lf 1155085)) (node (lf 8120639529) (lf 9298185943824139583560) (lf 8120639529) (lf 8120639529)) (node (lf 12839492374438441861204) (lf 8117450201319434911804) (lf 12839492374438441861204) (lf 12839492374438441861204)) (lf 141303956119745)) (node (node (lf 8043618172539944263818) (lf 139650057355316) (lf 8043618172539944263818) (lf 8043618172539944263818)) (node (lf 1564735) (lf 6493992579054663139336) (lf 1564735) (lf 1564735)) (lf 16040911015) (lf 3260741)) (node (node (lf 125905692565637) (lf 9297969746852769595420) (lf 125905692565637) (lf 125905692565637)) (node (lf 5436416009) (lf 8781532961585907662860) (lf 5436416009) (lf 5436416009)) (lf 9372026984762365821102) (lf 11678081070))) (node (node (node (lf 2483134469) (lf 900825487919087680) (lf 2483134469) (lf 2483134469)) (node (lf 1071961176731410574) (lf 9298023798844391161900) (lf 1071961176731410574) (lf 1071961176731410574)) (node (lf 1098999269653364932) (lf 129756331606096) (lf 1098999269653364932) (lf 1098999269653364932)) (lf 141304224719085)) (node (node (lf 927828394254614662) (lf 123155772080156) (lf 927828394254614662) (lf 927828394254614662)) (node (lf 105016045559963) (lf 9371972933313251541088) (lf 105016045559963) (lf 105016045559963)) (lf 9298167940976811278492) (lf 3211529)) (node (node (lf 121508719730843) (lf 123158724870216) (lf 121508719730843) (lf 121508719730843)) (node (lf 17114325179) (lf 8707655911099364409352) (lf 17114325179) (lf 17114325179)) (lf 8255299691) (lf 3277149)) (node (node (lf 15503515811) (lf 9371954881531346681884) (lf 15503515811) (lf 15503515811)) (node (lf 1925325) (lf 90169483231246) (lf 1925325) (lf 1925325)) (lf 1153054011597390000) (lf 810731505138958360))) (node (node (node (lf 11208302727) (lf 1008922874092453972) (lf 11208302727) (lf 11208302727)) (node (lf 132504104607913) (lf 1080980470479093806) (lf 132504104607913) (lf 132504104607913)) (node (lf 15101239497) (lf 7674638258362913259556) (lf 15101239497) (lf 15101239497)) (lf 8658083951)) (node (node (lf 10182981059645553131524) (lf 109962437656616) (lf 10182981059645553131524) (lf 10182981059645553131524)) (node (lf 33539064438813) (lf 1144052859924365436) (lf 33539064438813) (lf 33539064438813)) (lf 15101305041) (lf 3375385)) (node (node (lf 104464276209814) (lf 16107995236) (lf 104464276209814) (lf 104464276209814)) (node (lf 141300197695665) (lf 9445372553860781031436) (lf 141300197695665) (lf 141300197695665)) (lf 139104396091627) (lf 3211631)) (node (node (lf 828759099802173604) (lf 6641602578033813061672) (lf 828759099802173604) (lf 828759099802173604)) (node (lf 15906611405) (lf 8117414147233648443406) (lf 15906611405) (lf 15906611405)) (lf 8121131061) (lf 900805696709787676))) (node (node (node (lf 92919001325701) (lf 1135030260728823904) (lf 92919001325701) (lf 92919001325701)) (node (lf 134152768102564) (lf 9150593972437638709312) (lf 134152768102564) (lf 134152768102564)) (node (lf 761947) (lf 130854501072956) (lf 761947) (lf 761947)) (lf 70927023611969)) (node (node (lf 1261038683667218440) (lf 16107536428) (lf 1261038683667218440) (lf 1261038683667218440)) (node (lf 106115557138605) (lf 84671522357256) (lf 106115557138605) (lf 106115557138605)) (lf 6778560549) (lf 3522869)) (node (node (lf 88255274378863047984037892) (lf 1080950782456741916) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 1026937276964864197) (lf 90169349013516) (lf 1026937276964864197) (lf 1026937276964864197)) (lf 9298240007367613317292) (lf 3416479)) (node (node (lf 11068532865974057410596) (lf 1080973873006575656) (lf 11068532865974057410596) (lf 11068532865974057410596)) (node (lf 1513262256791076936) (lf 129752707727386) (lf 1513262256791076936) (lf 1513262256791076936)) (lf 1693423836756607032) (lf 864783496760524840)))) (node (node (node (node (lf 1204359) (lf 1026919680415924276) (lf 1204359) (lf 1204359)) (node (lf 34637904994319) (lf 6862999537914772619308) (lf 34637904994319) (lf 34637904994319)) (node (lf 14698569875) (lf 120958090969136) (lf 14698569875) (lf 14698569875)) (lf 70926889492573)) (node (node (lf 9887652997285959254020) (lf 138548666662936) (lf 9887652997285959254020) (lf 9887652997285959254020)) (node (lf 12416622745) (lf 1135039060915486792) (lf 12416622745) (lf 12416622745)) (node (lf 12839492374438441811996) (lf 9445723865418042146884) (lf 12839492374438441811996) (lf 12839492374438441811996)) (lf 9482770506747171569856)) (node (node (lf 1946378253) (lf 123157785346106) (lf 1946378253) (lf 1946378253)) (node (lf 8523358271) (lf 8707601867903835865096) (lf 8523358271) (lf 8523358271)) (lf 6913040425) (lf 3195211)) (node (node (lf 8412490009117514285188) (lf 9150449837458353291292) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 1712329) (lf 9445723834631716569100) (lf 1712329) (lf 1712329)) (lf 132507192107185) (lf 13422911560))) (node (node (node (lf 4630814725) (lf 1026926277485690944) (lf 4630814725) (lf 4630814725)) (node (lf 35737416622125) (lf 8412724198492798189612) (lf 35737416622125) (lf 35737416622125)) (node (lf 1761431) (lf 140752253354076) (lf 1761431) (lf 1761431)) (lf 141304224522429)) (node (node (lf 1204243) (lf 138548935098396) (lf 1204243) (lf 1204243)) (node (lf 104466222637210) (lf 9298276029010826690656) (lf 104466222637210) (lf 104466222637210)) (lf 6510272543) (lf 3195149)) (node (node (lf 120958896808090) (lf 138551887888456) (lf 120958896808090) (lf 120958896808090)) (node (lf 9371810785588751483038) (lf 9445615746041636225032) (lf 9371810785588751483038) (lf 9371810785588751483038)) (lf 16846266603) (lf 3277151)) (node (node (lf 1384489) (lf 1080990364875931676) (lf 1384489) (lf 1384489)) (node (lf 1695883) (lf 8117306060842591354894) (lf 1695883) (lf 1695883)) (lf 1666398940121808978) (lf 963853892469833752))) (node (node (node (lf 1171591) (lf 1135023663659057236) (lf 1171591) (lf 1171591)) (node (lf 1080969475564880044) (lf 1080966177230372916) (lf 1080969475564880044) (lf 1080969475564880044)) (node (lf 14295834777) (lf 8117450188125295378468) (lf 14295834777) (lf 14295834777)) (lf 140204578824383)) (node (node (lf 10268893331) (lf 16107503656) (lf 10268893331) (lf 10268893331)) (node (lf 35738221977629) (lf 8117197971152999383048) (lf 35738221977629) (lf 35738221977629)) (lf 140752589652176) (lf 3326235)) (node (node (lf 11208532131) (lf 16108011622) (lf 11208532131) (lf 11208532131)) (node (lf 1153027620231151792) (lf 8117261023746805940236) (lf 1153027620231151792) (lf 1153027620231151792)) (lf 132507057823949) (lf 3482023)) (node (node (lf 828759099802157192) (lf 8412526037910170271784) (lf 828759099802157192) (lf 828759099802157192)) (node (lf 7449747535) (lf 1261594) (lf 7449747535) (lf 7449747535)) (lf 16980582645) (lf 1035913685531148316))) (node (node (node (lf 756688309476966532) (lf 1035953267949748324) (lf 756688309476966532) (lf 756688309476966532)) (node (lf 1515687) (lf 1117024661869101120) (lf 1515687) (lf 1515687)) (node (lf 14832853203) (lf 129755526299716) (lf 14832853203) (lf 14832853203)) (lf 70926620958785)) (node (node (lf 1269787) (lf 109962840309806) (lf 1269787) (lf 1269787)) (node (lf 139101174472877) (lf 9445426594857286320136) (lf 139101174472877) (lf 139101174472877)) (lf 125909316706469) (lf 3359035)) (node (node (lf 125905424130211) (lf 8264898035527627112476) (lf 125905424130211) (lf 125905424130211)) (node (lf 1026937276964839556) (lf 96766418878476) (lf 1026937276964839556) (lf 1026937276964839556)) (lf 13503516619794991923246) (lf 3383707)) (node (node (lf 130304007577765) (lf 9298113868637915480104) (lf 130304007577765) (lf 130304007577765)) (node (lf 184724396580936) (lf 96768029491236) (lf 184724396580936) (lf 184724396580936)) (lf 2056315) (lf 1134999474403246120))))) (node (node (node (node (node (lf 286725) (lf 1144008872681259052) (lf 286725) (lf 286725)) (node (lf 130304812884133) (lf 9371954888128416448552) (lf 130304812884133) (lf 130304812884133)) (node (lf 1008921229322191048) (lf 140748495257636) (lf 1008921229322191048) (lf 1008921229322191048)) (lf 16980599019)) (node (node (lf 900812294652502148) (lf 136355549110392) (lf 900812294652502148) (lf 900812294652502148)) (node (lf 104465954029718) (lf 9372081002112122585152) (lf 104465954029718) (lf 104465954029718)) (node (lf 1126020867820241050) (lf 129757136912476) (lf 1126020867820241050) (lf 1126020867820241050)) (lf 141304358969569)) (node (node (lf 120407194837147) (lf 139649654702126) (lf 120407194837147) (lf 120407194837147)) (node (lf 139100905906333) (lf 107761266884616) (lf 139100905906333) (lf 139100905906333)) (lf 1099008066820260036) (lf 3375425)) (node (node (lf 95119098552453) (lf 6641602571436743295004) (lf 95119098552453) (lf 95119098552453)) (node (lf 126457663258758) (lf 129751768203276) (lf 126457663258758) (lf 126457663258758)) (lf 132507192058063) (lf 3309953))) (node (node (node (lf 729663413244969092) (lf 864793392365174842) (lf 729663413244969092) (lf 729663413244969092)) (node (lf 131404458762415) (lf 7084387488397454164012) (lf 131404458762415) (lf 131404458762415)) (node (lf 14832804051) (lf 130854501072956) (lf 14832804051) (lf 14832804051)) (lf 114852675792889672658288700)) (node (node (lf 918828892453707914) (lf 95667980976156) (lf 918828892453707914) (lf 918828892453707914)) (node (lf 12416524441) (lf 1080990368634028116) (lf 12416524441) (lf 12416524441)) (lf 139103322218709) (lf 3252619)) (node (node (lf 51131384569883) (lf 109964048269376) (lf 51131384569883) (lf 51131384569883)) (node (lf 8523341855) (lf 120955406614536) (lf 8523341855) (lf 8523341855)) (lf 8120999977) (lf 3293521)) (node (node (lf 3154452519) (lf 8412670146501176623132) (lf 3154452519) (lf 3154452519)) (node (lf 13490495625) (lf 103363622961166) (lf 13490495625) (lf 13490495625)) (lf 141303419347121) (lf 15301959780))) (node (node (node (lf 13221601413) (lf 1144019867797536832) (lf 13221601413) (lf 13221601413)) (node (lf 1369129474381414440) (lf 1135039059036438572) (lf 1369129474381414440) (lf 1369129474381414440)) (node (lf 14430150809) (lf 103365099356196) (lf 14430150809) (lf 14430150809)) (lf 9445872513900345131228)) (node (node (lf 115459056910483) (lf 136350046027806) (lf 115459056910483) (lf 115459056910483)) (node (lf 35738222026805) (lf 9298276031209849946212) (lf 35738222026805) (lf 35738222026805)) (lf 12913288357932333383710) (lf 3162383)) (node (node (lf 2080595991) (lf 123159664394326) (lf 2080595991) (lf 2080595991)) (node (lf 11806492703664705601592) (lf 9445723832432693313544) (lf 11806492703664705601592) (lf 11806492703664705601592)) (lf 68726792429613) (lf 3178861)) (node (node (lf 97318121824421) (lf 8412471989217083588638) (lf 97318121824421) (lf 97318121824421)) (node (lf 14027432133) (lf 114358739402766) (lf 14027432133) (lf 14027432133)) (lf 2056403) (lf 1134990678310223896))) (node (node (node (lf 9740061028098481635332) (lf 131955757768790) (lf 9740061028098481635332) (lf 9740061028098481635332)) (node (lf 11363716799950966136868) (lf 1080980471284400186) (lf 11363716799950966136868) (lf 11363716799950966136868)) (node (lf 1117015867253227720) (lf 120958090969136) (lf 1117015867253227720) (lf 1117015867253227720)) (lf 140204511707326)) (node (node (lf 14429642899) (lf 98967589650476) (lf 14429642899) (lf 14429642899)) (node (lf 68723570810925) (lf 6051171642093026263048) (lf 68723570810925) (lf 68723570810925)) (lf 15772442787) (lf 3457321)) (node (node (lf 55528088969251) (lf 138555109113976) (lf 55528088969251) (lf 55528088969251)) (node (lf 55531042054213) (lf 103363488743436) (lf 55531042054213) (lf 55531042054213)) (lf 139104127590605) (lf 3424633)) (node (node (lf 33538393350157) (lf 8412580081105698816040) (lf 33538393350157) (lf 33538393350157)) (node (lf 1712335) (lf 90170288537626) (lf 1712335) (lf 1712335)) (lf 16980549845) (lf 837756401438113822)))) (node (node (node (node (lf 286739) (lf 1135002772938129454) (lf 286739) (lf 286739)) (node (lf 1062952877965025444) (lf 1080990365681238056) (lf 1062952877965025444) (lf 1062952877965025444)) (node (lf 1080987069898653896) (lf 1704016) (lf 1080987069898653896) (lf 1080987069898653896)) (lf 17114816731)) (node (node (lf 1155211) (lf 1144050654123114616) (lf 1155211) (lf 1155211)) (node (lf 8120639541) (lf 8486529204579442917448) (lf 8120639541) (lf 8120639541)) (node (lf 53332555767837) (lf 7231970450385677025328) (lf 53332555767837) (lf 53332555767837)) (lf 141304224751809)) (node (node (lf 120409073868947) (lf 123157382692916) (lf 120409073868947) (lf 120409073868947)) (node (lf 9298023808194401632412) (lf 130851011411976) (lf 9298023808194401632412) (lf 9298023808194401632412)) (lf 1099008066820014244) (lf 3178821)) (node (node (lf 125905424130181) (lf 1080959578549895196) (lf 125905424130181) (lf 125905424130181)) (node (lf 5436416069) (lf 8117414146134136815628) (lf 5436416069) (lf 5436416069)) (lf 140203773452463) (lf 11275427880))) (node (node (node (lf 2483101701) (lf 1008908580441292858) (lf 2483101701) (lf 2483101701)) (node (lf 855780697969049742) (lf 8265006130714777223212) (lf 855780697969049742) (lf 855780697969049742)) (node (lf 16443482325) (lf 130855037943876) (lf 16443482325) (lf 16443482325)) (lf 139105067180253)) (node (node (lf 9961593105863866925062) (lf 109961632350236) (lf 9961593105863866925062) (lf 9961593105863866925062)) (node (lf 1414164371881811994) (lf 1144046261109768278) (lf 1414164371881811994) (lf 1414164371881811994)) (lf 9298167940976811344076) (lf 3547567)) (node (node (lf 51131384569869) (lf 138551351017536) (lf 51131384569869) (lf 51131384569869)) (node (lf 17114341567) (lf 7231916385199915925512) (lf 17114341567) (lf 17114341567)) (lf 1621351947657871400) (lf 3424599)) (node (node (lf 11342766215) (lf 8412724189696705167388) (lf 11342766215) (lf 11342766215)) (node (lf 12175328519692063621130) (lf 129751902421006) (lf 12175328519692063621130) (lf 12175328519692063621130)) (lf 1153054011731837104) (lf 17046790270))) (node (node (node (lf 1006706695) (lf 1135017066589290568) (lf 1006706695) (lf 1006706695)) (node (lf 132504104607919) (lf 9372080991117006307372) (lf 132504104607919) (lf 132504104607919)) (node (lf 16711868617) (lf 129753378816036) (lf 16711868617) (lf 16711868617)) (lf 9335178535360133824700)) (node (node (lf 5704687641) (lf 95668786282536) (lf 5704687641) (lf 5704687641)) (node (lf 33539064504365) (lf 1135039062928752742) (lf 33539064504365) (lf 33539064504365)) (lf 8657838173) (lf 3293455)) (node (node (lf 105014032031887) (lf 136354475212896) (lf 105014032031887) (lf 105014032031887)) (node (lf 106115557171377) (lf 78074720927756) (lf 106115557171377) (lf 106115557171377)) (lf 13429788191944845590572) (lf 3309933)) (node (node (lf 97318121808009) (lf 9371972897029367824414) (lf 97318121808009) (lf 97318121808009)) (node (lf 14832738501) (lf 7231916388498450808846) (lf 14832738501) (lf 14832738501)) (lf 8389599349) (lf 810733704162213916))) (node (node (node (lf 9740205152083657170948) (lf 1035951068926492768) (lf 9740205152083657170948) (lf 9740205152083657170948)) (node (lf 103366442524836) (lf 1080973874617188416) (lf 103366442524836) (lf 103366442524836)) (node (lf 1117015867253129368) (lf 114361826410556) (lf 1117015867253129368) (lf 1117015867253129368)) (lf 70927023841345)) (node (node (lf 1253401) (lf 116559775957036) (lf 1253401) (lf 1253401)) (node (lf 139101174472891) (lf 8117206978352254140424) (lf 139101174472891) (lf 139101174472891)) (lf 6778806309) (lf 3309873)) (node (node (lf 55528894341157) (lf 1144046256949018648) (lf 55528894341157) (lf 55528894341157)) (node (lf 11953940565910645915652) (lf 129751768203276) (lf 11953940565910645915652) (lf 11953940565910645915652)) (lf 8855504637150434525356) (lf 3219847)) (node (node (lf 59927477723173) (lf 9371810772940340330536) (lf 59927477723173) (lf 59927477723173)) (node (lf 1695887) (lf 107762474844186) (lf 1695887) (lf 1695887)) (lf 16443416757) (lf 1144001176099864606)))) (node (node (node (node (lf 1204357) (lf 954862086377865268) (lf 1204357) (lf 1204357)) (node (lf 8707709976289488437388) (lf 1144046258022760488) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 14295916691) (lf 2097280) (lf 14295916691) (lf 14295916691)) (lf 9372081034554964132026)) (node (node (lf 1206980094170578948) (lf 105563317338136) (lf 1206980094170578948) (lf 1206980094170578948)) (node (lf 8120639513) (lf 1080990367828721736) (lf 8120639513) (lf 8120639513)) (node (lf 12839366271999406669852) (lf 8117504248913009967172) (lf 12839366271999406669852) (lf 12839366271999406669852)) (lf 141303419248833)) (node (node (lf 8043618171440365453450) (lf 105565599039546) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 4362592315) (lf 6936714436824497684488) (lf 4362592315) (lf 4362592315)) (lf 130857387704486) (lf 3293509)) (node (node (lf 125906229436549) (lf 1080966175619760156) (lf 125906229436549) (lf 125906229436549)) (node (lf 14027399365) (lf 9445615748240659480588) (lf 14027399365) (lf 14027399365)) (lf 9372022478413690945710) (lf 12080734260))) (node (node (node (lf 4630618117) (lf 954868683447631936) (lf 4630618117) (lf 4630618117)) (node (lf 1071961176664227982) (lf 9371810775139363586092) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 1761367) (lf 140751448047696) (lf 1761367) (lf 1761367)) (lf 141304224719037)) (node (node (lf 927837190347636870) (lf 125354795368476) (lf 927837190347636870) (lf 927837190347636870)) (node (lf 138001528627387) (lf 1117024664016584800) (lf 138001528627387) (lf 138001528627387)) (lf 9298154428528259072156) (lf 3227913)) (node (node (lf 121508719730829) (lf 125357748158536) (lf 121508719730829) (lf 121508719730829)) (node (lf 12819226783) (lf 7231970428395444469768) (lf 12819226783) (lf 12819226783)) (lf 13355992209000642732130) (lf 3293533)) (node (node (lf 15503581351) (lf 1080989265364287516) (lf 15503581351) (lf 15503581351)) (node (lf 1679499) (lf 6493992582353198022670) (lf 1679499) (lf 1679499)) (lf 1007733) (lf 864774700667502616))) (node (node (node (lf 1122439) (lf 1026937272601968724) (lf 1122439) (lf 1122439)) (node (lf 864788446912544936) (lf 1080987067548958766) (lf 864788446912544936) (lf 864788446912544936)) (node (lf 16711950549) (lf 8117360116132747804708) (lf 16711950549) (lf 16711950549)) (lf 14093889002893577404478)) (node (node (lf 1237015) (lf 123156577386536) (lf 1237015) (lf 1237015)) (node (lf 68723570860077) (lf 76974940848136) (lf 68723570860077) (lf 68723570860077)) (lf 17248821469) (lf 3424537)) (node (node (lf 104464276209806) (lf 136354743648356) (lf 104464276209806) (lf 104464276209806)) (node (lf 869299194305118384) (lf 84671790792716) (lf 869299194305118384) (lf 869299194305118384)) (lf 132507057873069) (lf 3260783)) (node (node (lf 792726454291169416) (lf 8264916056523206393896) (lf 792726454291169416) (lf 792726454291169416)) (node (lf 14832738445) (lf 8117450176030667472910) (lf 14832738445) (lf 14832738445)) (lf 8389566549) (lf 954848892238331932))) (node (node (node (lf 110511187370117) (lf 1144037459110920203) (lf 110511187370117) (lf 110511187370117)) (node (lf 134153036538020) (lf 9298167925027583557696) (lf 134153036538020) (lf 134153036538020)) (node (lf 6241869851) (lf 140750105870396) (lf 6241869851) (lf 6241869851)) (lf 70926889590881)) (node (node (lf 10268893321) (lf 136350985551916) (lf 10268893321) (lf 10268893321)) (node (lf 106115557138589) (lf 84671522357256) (lf 106115557138589) (lf 106115557138589)) (lf 59930162274341) (lf 3359031)) (node (node (lf 88255274414894044227608580) (lf 9371657643955939688476) (lf 88255274414894044227608580) (lf 88255274414894044227608580)) (node (lf 954875284611965060) (lf 6493992581253686394892) (lf 954875284611965060) (lf 954875284611965060)) (lf 1957999) (lf 3441021)) (node (node (lf 11068532865973856010252) (lf 9150485872852442087464) (lf 11068532865973856010252) (lf 11068532865973856010252)) (node (lf 1513262256791076936) (lf 7231916395095520575514) (lf 1513262256791076936) (lf 1513262256791076936)) (lf 16712114361) (lf 954855489308098600)))) (node (node (node (node (lf 1335431) (lf 1035926879670681652) (lf 1335431) (lf 1335431)) (node (lf 61026184060943) (lf 7084360466799689891884) (lf 61026184060943) (lf 61026184060943)) (node (lf 981902380739747986) (lf 129754184122416) (lf 981902380739747986) (lf 981902380739747986)) (lf 70926889492541)) (node (node (lf 112711552966797) (lf 139648178307096) (lf 112711552966797) (lf 112711552966797)) (node (lf 16711622837) (lf 1144046260170244168) (lf 16711622837) (lf 16711622837)) (node (lf 139103322218715) (lf 9445723872015111913552) (lf 139103322218715) (lf 139103322218715)) (lf 9482770506746634698944)) (node (node (lf 4093878299) (lf 125356808634426) (lf 4093878299) (lf 4093878299)) (node (lf 4228341807) (lf 96766150443016) (lf 4228341807) (lf 4228341807)) (lf 8121016393) (lf 3178833)) (node (node (lf 8412526037914533249156) (lf 9371810766343270563868) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 14027399305) (lf 6051225688587089690638) (lf 14027399305) (lf 14027399305)) (lf 141303419363537) (lf 13422362691))) (node (node (node (lf 9463472261) (lf 1035933476740448320) (lf 9463472261) (lf 9463472261)) (node (lf 35737416622121) (lf 9298167914032467279916) (lf 35737416622121) (lf 35737416622121)) (node (lf 14430134423) (lf 130857722298476) (lf 14430134423) (lf 14430134423)) (lf 139104664527069)) (node (node (lf 221203) (lf 139648446742556) (lf 221203) (lf 221203)) (node (lf 137451705696443) (lf 9372063005305799114848) (lf 137451705696443) (lf 137451705696443)) (lf 8523620383) (lf 3244301)) (node (node (lf 990895282651873420) (lf 139651399532616) (lf 990895282651873420) (lf 990895282651873420)) (node (lf 1581121) (lf 8117504215927661133832) (lf 1581121) (lf 1581121)) (lf 16040943843) (lf 3318163)) (node (node (lf 3288670245) (lf 1117024659453181980) (lf 3288670245) (lf 3288670245)) (node (lf 1925339) (lf 9445471634152094990350) (lf 1925339) (lf 1925339)) (lf 2056437) (lf 1008889888743620632))) (node (node (node (lf 1237127) (lf 1144030862913814612) (lf 1237127) (lf 1237127)) (node (lf 1080969475564880040) (lf 9297996781644673400884) (lf 1080969475564880040) (lf 1080969475564880040)) (node (lf 16711950537) (lf 8707854084876131860516) (lf 16711950537) (lf 16711950537)) (lf 140754603163886)) (node (node (lf 10671562903) (lf 136350717116456) (lf 10671562903) (lf 10671562903)) (node (lf 68723839311925) (lf 8707493781512778776584) (lf 68723839311925) (lf 68723839311925)) (lf 15504023779) (lf 3195173)) (node (node (lf 15235063971) (lf 138553901154406) (lf 15235063971) (lf 15235063971)) (node (lf 1153027620231119024) (lf 9445426597056309575692) (lf 1153027620231119024) (lf 1153027620231119024)) (lf 132507057823917) (lf 3391859)) (node (node (lf 1417261) (lf 1080962877890134056) (lf 1417261) (lf 1417261)) (node (lf 5436465167) (lf 103364428267546) (lf 5436465167) (lf 5436465167)) (lf 16712114405) (lf 131951865454620))) (node (node (node (lf 900803497552822404) (lf 1135032459752079460) (lf 900803497552822404) (lf 900803497552822404)) (node (lf 1515671) (lf 1135039060378615872) (lf 1515671) (lf 1515671)) (node (lf 16846135515) (lf 130855037943876) (lf 16846135515) (lf 16846135515)) (lf 14167680482238421467232)) (node (node (lf 32437673631771) (lf 123156980039726) (lf 32437673631771) (lf 32437673631771)) (node (lf 139101174472861) (lf 90169080578056) (lf 139101174472861) (lf 139101174472861)) (lf 134706081079493) (lf 3391803)) (node (node (lf 99517413499043) (lf 8412471988117571960860) (lf 99517413499043) (lf 99517413499043)) (node (lf 15503909065) (lf 103363488743436) (lf 15503909065) (lf 15503909065)) (lf 13503584176538449985582) (lf 3408255)) (node (node (lf 103915728511117) (lf 8412724196293774934056) (lf 103915728511117) (lf 103915728511117)) (node (lf 132505178579145) (lf 107763145932836) (lf 132505178579145) (lf 132505178579145)) (lf 8523849851) (lf 1144006673658003496))))) (node (node (node (node (node (lf 155655) (lf 810743599766863918) (lf 155655) (lf 155655)) (node (lf 130303739076749) (lf 8486529186987256873000) (lf 130303739076749) (lf 130303739076749)) (node (lf 1080978823360118984) (lf 1441840) (lf 1080978823360118984) (lf 1080978823360118984)) (lf 16980599003)) (node (node (lf 106507) (lf 138554572365948) (lf 106507) (lf 106507)) (node (lf 1515577) (lf 8412670170690432434248) (lf 1515577) (lf 1515577)) (node (lf 1810525) (lf 130856648556636) (lf 1810525) (lf 1810525)) (lf 141304358904001)) (node (node (lf 120409073885339) (lf 102266661453876) (lf 120409073885339) (lf 120409073885339)) (node (lf 7084401006900703232156) (lf 114358336749576) (lf 7084401006900703232156) (lf 7084401006900703232156)) (lf 1099008066820260004) (lf 3440961)) (node (node (lf 125905692598437) (lf 6862963500321660567580) (lf 125905692598437) (lf 125905692598437)) (node (lf 126458200129670) (lf 130851279847436) (lf 126458200129670) (lf 126458200129670)) (lf 132507192058031) (lf 10201686040))) (node (node (node (lf 1089541) (lf 900822189384204346) (lf 1089541) (lf 1089541)) (node (lf 131403519221903) (lf 1080966176693501996) (lf 131403519221903) (lf 131403519221903)) (node (lf 14295916741) (lf 114362363281476) (lf 14295916741) (lf 14295916741)) (lf 114852675792889672121417788)) (node (node (lf 7527046286980775231620) (lf 98966515908636) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 16711622825) (lf 1117024663211278420) (lf 16711622825) (lf 16711622825)) (lf 139103322218701) (lf 3318163)) (node (node (lf 4093878285) (lf 123158187999296) (lf 4093878285) (lf 4093878285)) (node (lf 12953575611) (lf 129751499767816) (lf 12953575611) (lf 12953575611)) (lf 6778593321) (lf 3342673)) (node (node (lf 6912548903) (lf 1080980469271134236) (lf 6912548903) (lf 6912548903)) (node (lf 14027399305) (lf 107761669537806) (lf 14027399305) (lf 14027399305)) (lf 132507057660081) (lf 1966219))) (node (node (node (lf 13221798021) (lf 954873081494143048) (lf 13221798021) (lf 13221798021)) (node (lf 132503030849709) (lf 1144046258291195948) (lf 132503030849709) (lf 132503030849709)) (node (lf 15101255881) (lf 107763145932836) (lf 15101255881) (lf 15101255881)) (lf 9445872513900345131196)) (node (node (lf 5704458259) (lf 138549069316126) (lf 5704458259) (lf 5704458259)) (node (lf 35738222026797) (lf 9372063007504822370404) (lf 35738222026797) (lf 35738222026797)) (lf 12913288357932064948254) (lf 3211535)) (node (node (lf 2080595983) (lf 139652339056726) (lf 2080595983) (lf 2080595983)) (node (lf 106115691421873) (lf 9445795890026731372552) (lf 106115691421873) (lf 106115691421873)) (lf 1639378441399517284) (lf 3195245)) (node (node (lf 92919941079177) (lf 1080956280149180446) (lf 92919941079177) (lf 92919941079177)) (node (lf 14832771277) (lf 120955809267726) (lf 14832771277) (lf 14832771277)) (lf 1859795) (lf 1143997877564981272))) (node (node (node (lf 9740205143286557491204) (lf 1135024763170685014) (lf 9740205143286557491204) (lf 9740205143286557491204)) (node (lf 103916265447589) (lf 1080990366889197626) (lf 103916265447589) (lf 103916265447589)) (node (lf 1008923978503880856) (lf 129754184122416) (lf 1008923978503880856) (lf 1008923978503880856)) (lf 2105473)) (node (node (lf 10671546503) (lf 102266124582956) (lf 10671546503) (lf 10671546503)) (node (lf 68723570745373) (lf 78074452492296) (lf 68723570745373) (lf 68723570745373)) (lf 1053968771944571042) (lf 3457325)) (node (node (lf 29140078370853) (lf 139654620758136) (lf 29140078370853) (lf 29140078370853)) (node (lf 11953940565910847266882) (lf 107761535320076) (lf 11953940565910847266882) (lf 11953940565910847266882)) (lf 139104127590573) (lf 3449251)) (node (node (lf 59927477755949) (lf 1080969474959999016) (lf 59927477755949) (lf 59927477755949)) (node (lf 16040730831) (lf 6493992588950267789338) (lf 16040730831) (lf 16040730831)) (lf 16980549813) (lf 864777999202385950)))) (node (node (node (node (lf 77978150488493595035746308) (lf 837768496066019380) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 1062946280693858444) (lf 9150620980841263448104) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 5839167571) (lf 1802332) (lf 5839167571) (lf 5839167571)) (lf 17114816699)) (node (node (lf 1171595) (lf 1144052853146370172) (lf 1171595) (lf 1171595)) (node (lf 4362543129) (lf 1080989268317077576) (lf 4362543129) (lf 4362543129)) (node (lf 68725987057693) (lf 7674728336952530599984) (lf 68725987057693) (lf 68725987057693)) (lf 141304224555201)) (node (node (lf 6862900449933387776138) (lf 16107601972) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 9298010295745849426076) (lf 140746616209416) (lf 9298010295745849426076) (lf 9298010295745849426076)) (lf 1892455) (lf 3195205)) (node (node (lf 99517413499013) (lf 6862999529118679597084) (lf 99517413499013) (lf 99517413499013)) (node (lf 44535120437257) (lf 8781496932788888633356) (lf 44535120437257) (lf 44535120437257)) (lf 9372026984762366017742) (lf 11274838056))) (node (node (node (lf 4630585349) (lf 1135009370007896122) (lf 4630585349) (lf 4630585349)) (node (lf 1071961176731410598) (lf 1080969475228434476) (lf 1071961176731410598) (lf 1071961176731410598)) (node (lf 16443416773) (lf 140750642741316) (lf 16443416773) (lf 16443416773)) (lf 139105067180221)) (node (node (lf 96217938911367) (lf 116558702215196) (lf 96217938911367) (lf 96217938911367)) (node (lf 1414197357364871227) (lf 9150612004428334268512) (lf 1414197357364871227) (lf 1414197357364871227)) (lf 8265136760400524181660) (lf 3383707)) (node (node (lf 103914386186381) (lf 139650862661696) (lf 103914386186381) (lf 103914386186381)) (node (lf 12819325103) (lf 7674638242969750470664) (lf 12819325103) (lf 12819325103)) (lf 1925227) (lf 3178845)) (node (node (lf 15503532199) (lf 1080987066340999196) (lf 15503532199) (lf 15503532199)) (node (lf 1695949) (lf 130851414065166) (lf 1695949) (lf 1695949)) (lf 1085498367919390896) (lf 756688309610414104))) (node (node (node (lf 9597689991) (lf 1144024265844047944) (lf 9597689991) (lf 9597689991)) (node (lf 132503030833321) (lf 1080966176827719726) (lf 132503030833321) (lf 132503030833321)) (node (lf 14430052505) (lf 130852890460196) (lf 14430052505) (lf 14430052505)) (lf 9445872510601273245884)) (node (node (lf 5704687645) (lf 102265856147496) (lf 5704687645) (lf 5704687645)) (node (lf 33539064504349) (lf 1135043461646352504) (lf 33539064504349) (lf 33539064504349)) (lf 8657838161) (lf 3326223)) (node (node (lf 855771350710796430) (lf 138553498501216) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 141300197728441) (lf 6936615359831718608908) (lf 141300197728441) (lf 141300197728441)) (lf 1639378441399468076) (lf 3342701)) (node (node (lf 101716168319113) (lf 1117024659587399710) (lf 101716168319113) (lf 101716168319113)) (node (lf 15906480325) (lf 8117360104038119899150) (lf 15906480325) (lf 15906480325)) (lf 8121131109) (lf 837755301926486044))) (node (node (node (lf 92919001325703) (lf 131956428857440) (lf 92919001325703) (lf 92919001325703)) (node (lf 1098981675520925860) (lf 8412724209487914467392) (lf 1098981675520925860) (lf 1098981675520925860)) (node (lf 1117015867118911640) (lf 120958896275516) (lf 1117015867118911640) (lf 1117015867118911640)) (lf 70927023808609)) (node (node (lf 1677910025) (lf 123156845821996) (lf 1677910025) (lf 1677910025)) (node (lf 139100906021045) (lf 8781289765007005958152) (lf 139100906021045) (lf 139100906021045)) (lf 7315693637) (lf 3375413)) (node (node (lf 88253503491431971867082756) (lf 7895918118056491204636) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 125908377215173) (lf 130851279847436) (lf 125908377215173) (lf 125908377215173)) (lf 9298240007368015970476) (lf 3375485)) (node (node (lf 59926403915789) (lf 8412616109902717845544) (lf 59926403915789) (lf 59926403915789)) (node (lf 16040714383) (lf 114359544709146) (lf 16040714383) (lf 16040714383)) (lf 9298276040562678857908) (lf 810740301231980584)))) (node (node (node (node (lf 1335429) (lf 963869285632622644) (lf 1335429) (lf 1335429)) (node (lf 1433647) (lf 9298275998224501112872) (lf 1433647) (lf 1433647)) (node (lf 14698602707) (lf 107763951239216) (lf 14698602707) (lf 14698602707)) (lf 2072701)) (node (node (lf 1206988890263601156) (lf 109961363914776) (lf 1206988890263601156) (lf 1206988890263601156)) (node (lf 12953526453) (lf 9150620998433449492552) (lf 12953526453) (lf 12953526453)) (node (lf 12839492374438441861148) (lf 9445669822222513602628) (lf 12839492374438441861148) (lf 12839492374438441861148)) (lf 9482770506747171700960)) (node (node (lf 8043618172539877081226) (lf 109963645616186) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 4362592303) (lf 7231862342004387381256) (lf 4362592303) (lf 4362592303)) (lf 8121016421) (lf 3342661)) (node (node (lf 6641602578041397330052) (lf 9297996768450533867548) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 1646789) (lf 8117504218126684389388) (lf 1646789) (lf 1646789)) (lf 141303419363565) (lf 12483387450))) (node (node (node (lf 303109) (lf 963875882702389312) (lf 303109) (lf 303109)) (node (lf 1450033) (lf 8412616112101741101100) (lf 1450033) (lf 1450033)) (node (lf 188022327492630) (lf 129757136912476) (lf 188022327492630) (lf 188022327492630)) (lf 141304224653533)) (node (node (lf 927837191354310794) (lf 16107405340) (lf 927837191354310794) (lf 927837191354310794)) (node (lf 138001394393243) (lf 1135039062526099552) (lf 138001394393243) (lf 138001394393243)) (lf 9298167940976408625308) (lf 3326217)) (node (node (lf 103364630364300) (lf 16107765832) (lf 103364630364300) (lf 103364630364300)) (node (lf 17114325167) (lf 7674728314962298044424) (lf 17114325167) (lf 17114325167)) (lf 16040960235) (lf 3342685)) (node (node (lf 15503515783) (lf 9150611967044938924060) (lf 15503515783) (lf 15503515783)) (node (lf 1794255) (lf 6936714440123032567822) (lf 1794255) (lf 1794255)) (lf 958547) (lf 900803497686532120))) (node (node (node (lf 10134610055) (lf 1035944471856726100) (lf 10134610055) (lf 10134610055)) (node (lf 8855301943827497320616) (lf 1135039059170656302) (lf 8855301943827497320616) (lf 8855301943827497320616)) (node (lf 15101239449) (lf 7231970443788607258660) (lf 15101239449) (lf 15101239449)) (lf 141304358985967)) (node (node (lf 2080579607) (lf 125355600674856) (lf 2080579607) (lf 2080579607)) (node (lf 68723570860061) (lf 76974940848136) (lf 68723570860061) (lf 68723570860061)) (lf 141302345474257) (lf 3162395)) (node (node (lf 104464276177038) (lf 138553766936676) (lf 104464276177038) (lf 104464276177038)) (node (lf 9445602264933595545776) (lf 7231817308207136849932) (lf 9445602264933595545776) (lf 9445602264933595545776)) (lf 139104127639781) (lf 3285391)) (node (node (lf 828755251310133384) (lf 8412490009113151242280) (lf 828755251310133384) (lf 828755251310133384)) (node (lf 15906480269) (lf 9445615749340171108366) (lf 15906480269) (lf 15906480269)) (lf 8389566517) (lf 1008892087766876188))) (node (node (node (lf 110512261111941) (lf 1144037459983581280) (lf 110512261111941) (lf 110512261111941)) (node (lf 1396149973103722518) (lf 9371954901322555981888) (lf 1396149973103722518) (lf 1396149973103722518)) (node (lf 1007707) (lf 114362363281476) (lf 1007707) (lf 1007707)) (lf 70926889590849)) (node (node (lf 12416393353) (lf 138550008840236) (lf 12416393353) (lf 12416393353)) (node (lf 139101174472885) (lf 6936669400828223897608) (lf 139101174472885) (lf 139101174472885)) (lf 130307497681093) (lf 3408183)) (node (node (lf 95119098552483) (lf 7379454319987958022172) (lf 95119098552483) (lf 95119098552483)) (node (lf 1026932878649892996) (lf 6936714439023520940044) (lf 1026932878649892996) (lf 1026932878649892996)) (lf 69826438291503) (lf 3539325)) (node (node (lf 103915728511141) (lf 8265096200508301541416) (lf 103915728511141) (lf 103915728511141)) (node (lf 184723389923400) (lf 7674728324857902694426) (lf 184723389923400) (lf 184723389923400)) (lf 17249018041) (lf 1008898684836642856)))) (node (node (node (node (lf 1204363) (lf 131953476067380) (lf 1204363) (lf 1204363)) (node (lf 97318524477583) (lf 8264952087519248678956) (lf 97318524477583) (lf 97318524477583)) (node (lf 1744981) (lf 130853695766576) (lf 1744981) (lf 1744981)) (lf 70926889361469)) (node (node (lf 774704907278172292) (lf 86871887822876) (lf 774704907278172292) (lf 774704907278172292)) (node (lf 12953526441) (lf 8412724220483030745172) (lf 12953526441) (lf 12953526441)) (lf 123709890977949) (lf 9482770504547611443392)) (node (node (lf 6241361947) (lf 16107651130) (lf 6241361947) (lf 6241361947)) (node (lf 4228341791) (lf 103363220307976) (lf 4228341791) (lf 4228341791)) (lf 8121016361) (lf 3211601)) (node (node (lf 8412526040113556504708) (lf 8265042150715703230492) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 1646729) (lf 90169483231246) (lf 1646729) (lf 1646729)) (lf 141303419363505) (lf 14228217940))) (node (node (node (lf 11074084997) (lf 131954281373760) (lf 11074084997) (lf 11074084997)) (node (lf 35737416605737) (lf 9371954890327439704108) (lf 35737416605737) (lf 35737416605737)) (node (lf 15101255893) (lf 140753327095916) (lf 15101255893) (lf 15101255893)) (lf 139104664527037)) (node (node (lf 10403111059) (lf 109961766567966) (lf 10403111059) (lf 10403111059)) (node (lf 137451571470490) (lf 9372081019704308629600) (lf 137451571470490) (lf 137451571470490)) (lf 8523538463) (lf 3260685)) (node (node (lf 990895282651873420) (lf 123159530176596) (lf 990895282651873420) (lf 990895282651873420)) (node (lf 70922862567473) (lf 9445669789237164769288) (lf 70922862567473) (lf 70922862567473)) (lf 16846282987) (lf 3342687)) (node (node (lf 2751766537) (lf 1135039057962696732) (lf 2751766537) (lf 2751766537)) (node (lf 1794187) (lf 96766553096206) (lf 1794187) (lf 1794187)) (lf 2007267) (lf 1026904287253135384))) (node (node (node (lf 1368199) (lf 1008923973604081750) (lf 1368199) (lf 1368199)) (node (lf 1080969475564863656) (lf 9298023803242437673012) (lf 1080969475564863656) (lf 1080969475564863656)) (node (lf 15101141145) (lf 103365904662576) (lf 15101141145) (lf 15101141145)) (lf 1153061709118554302)) (node (node (lf 10268893319) (lf 138549740404776) (lf 10268893319) (lf 10268893319)) (node (lf 35738221912093) (lf 9445363544462503018504) (lf 35738221912093) (lf 35738221912093)) (lf 15772459235) (lf 3227941)) (node (node (lf 15235080355) (lf 16644964472) (lf 15235080355) (lf 15235080355)) (node (lf 1153027620096901296) (lf 90169349013516) (lf 1153027620096901296) (lf 1153027620096901296)) (lf 139104396091597) (lf 3252619)) (node (node (lf 33538393350181) (lf 7084387486198430908456) (lf 33538393350181) (lf 33538393350181)) (node (lf 909391) (lf 107762474844186) (lf 909391) (lf 909391)) (lf 16712114389) (lf 1116978478823964700))) (node (node (node (lf 900812293645844612) (lf 1144039659006836836) (lf 900812293645844612) (lf 900812293645844612)) (node (lf 1564839) (lf 1144046259633373248) (lf 1564839) (lf 1564839)) (node (lf 14832853147) (lf 140750642741316) (lf 14832853147) (lf 14832853147)) (lf 14167680482238421270592)) (node (node (lf 85232590831888008332066826) (lf 125356003328046) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 103915996946589) (lf 1114120) (lf 103915996946589) (lf 103915996946589)) (lf 134706081079461) (lf 3473723)) (node (node (lf 125905692565667) (lf 1080956280014962716) (lf 125905692565667) (lf 125905692565667)) (node (lf 15503794311) (lf 107761535320076) (lf 15503794311) (lf 15503794311)) (lf 13503584176538181550126) (lf 3441023)) (node (node (lf 130304812916909) (lf 1080987067146305576) (lf 130304812916909) (lf 130304812916909)) (node (lf 132506252353741) (lf 120957285662756) (lf 132506252353741) (lf 132506252353741)) (lf 8389615675) (lf 810742500255236140))))) (node (node (node (node (node (lf 286727) (lf 954858787842981934) (lf 286727) (lf 286727)) (node (lf 130304812884109) (lf 1080989266169593896) (lf 130304812884109) (lf 130304812884109)) (node (lf 1080987069898670284) (lf 1540156) (lf 1080987069898670284) (lf 1080987069898670284)) (lf 16980598971)) (node (node (lf 122891) (lf 139654083887115) (lf 122891) (lf 122891)) (node (lf 4362543157) (lf 1080980472223924296) (lf 4362543157) (lf 4362543157)) (node (lf 68725987057755) (lf 140752253354076) (lf 68725987057755) (lf 68725987057755)) (lf 141304358772929)) (node (node (lf 102815008776339) (lf 105565196386356) (lf 102815008776339) (lf 102815008776339)) (node (lf 9298023808194401697964) (lf 120955406614536) (lf 9298023808194401697964) (lf 9298023808194401697964)) (lf 1062975421309026468) (lf 3522881)) (node (node (lf 99517145063557) (lf 1080958479038251036) (lf 99517145063557) (lf 99517145063557)) (node (lf 126458200178822) (lf 140746884644876) (lf 126458200178822) (lf 126458200178822)) (lf 140203907735727) (lf 10470121500))) (node (node (node (lf 872488965) (lf 954865384912748602) (lf 872488965) (lf 872488965)) (node (lf 131403384938639) (lf 9297996777246626889772) (lf 131403384938639) (lf 131403384938639)) (node (lf 121510330785989) (lf 120959433146436) (lf 121510330785989) (lf 121510330785989)) (lf 114852675792886373586534460)) (node (node (lf 1171471) (lf 102265050841116) (lf 1171471) (lf 1171471)) (node (lf 16711622809) (lf 1135039061720793172) (lf 16711622809) (lf 16711622809)) (lf 139103322218653) (lf 3416479)) (node (node (lf 6241361933) (lf 16107700288) (lf 6241361933) (lf 6241361933)) (node (lf 12953575599) (lf 130851011411976) (lf 12953575599) (lf 12953575599)) (lf 8120770601) (lf 3359063)) (node (node (lf 11342766243) (lf 8265105201110486532124) (lf 11342766243) (lf 11342766243)) (node (lf 876623) (lf 114358739402766) (lf 876623) (lf 876623)) (lf 141303419117745) (lf 16644137080))) (node (node (node (lf 882795696314450053) (lf 963880280748900424) (lf 882795696314450053) (lf 882795696314450053)) (node (lf 106114751783081) (lf 9298276000423524368428) (lf 106114751783081) (lf 106114751783081)) (node (lf 16711950551) (lf 114360215797796) (lf 16711950551) (lf 16711950551)) (lf 9445872513900345000124)) (node (node (lf 3557007385) (lf 139648580960286) (lf 3557007385) (lf 3557007385)) (node (lf 35738222026781) (lf 9372081021903331885156) (lf 35738222026781) (lf 35738222026781)) (lf 1843297) (lf 3244303)) (node (node (lf 2080563215) (lf 125359358771296) (lf 2080563215) (lf 2080563215)) (node (lf 141300197744829) (lf 9445804897225986129928) (lf 141300197744829) (lf 141300197744829)) (lf 1639370194860933164) (lf 3244397)) (node (node (lf 97318121824393) (lf 1080980469405351966) (lf 97318121824393) (lf 97318121824393)) (node (lf 15906513101) (lf 129751902421006) (lf 15906513101) (lf 15906513101)) (lf 137455329886418) (lf 756690508633669660))) (node (node (node (lf 9740205152082650513412) (lf 1144031962425442390) (lf 9740205152082650513412) (lf 9740205152082650513412)) (node (lf 134702591025317) (lf 1117024661466447930) (lf 134702591025317) (lf 134702591025317)) (node (lf 1117015867253227672) (lf 140749300564016) (lf 1117015867253227672) (lf 1117015867253227672)) (lf 70927023841401)) (node (node (lf 14429708439) (lf 105564659515436) (lf 14429708439) (lf 14429708439)) (node (lf 106115557187765) (lf 6936615357632695353352) (lf 106115557187765) (lf 106115557187765)) (lf 1876069) (lf 3178801)) (node (node (lf 55528357437477) (lf 139654889193596) (lf 55528357437477) (lf 55528357437477)) (node (lf 11953868501719538221060) (lf 114358605185036) (lf 11953868501719538221060) (lf 11953868501719538221060)) (lf 9298240007368016167116) (lf 3473785)) (node (node (lf 59926672416781) (lf 9150449844055423057960) (lf 59926672416781) (lf 59926672416781)) (node (lf 14027448463) (lf 6936714446720102334490) (lf 14027448463) (lf 14027448463)) (lf 16443547861) (lf 1008893187278503966)))) (node (node (node (node (lf 1106053) (lf 864790093830291508) (lf 1106053) (lf 1106053)) (node (lf 1062952877965025420) (lf 1117024660258488360) (lf 1062952877965025420) (lf 1062952877965025420)) (node (lf 14430150867) (lf 1933420) (lf 14430150867) (lf 14430150867)) (lf 16846250171)) (node (node (lf 1269899) (lf 85772107743256) (lf 1269899) (lf 1269899)) (node (lf 8120705081) (lf 9150611991234194735176) (lf 8120705081) (lf 8120705081)) (node (lf 68725718556701) (lf 8117450194722365145136) (lf 68725718556701) (lf 68725718556701)) (lf 141303956250817)) (node (node (lf 8043492070650799079562) (lf 138550545711156) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 9298023808193998979228) (lf 90169080578056) (lf 9298023808193998979228) (lf 9298023808193998979228)) (lf 16040911075) (lf 3227973)) (node (node (lf 125906229502117) (lf 1080962877084827676) (lf 125906229502117) (lf 125906229502117)) (node (lf 4899512329) (lf 8117450174931155845132) (lf 4899512329) (lf 4899512329)) (lf 8855513644349823500462) (lf 11543863340))) (node (node (node (lf 106501) (lf 1144016569262653498) (lf 106501) (lf 106501)) (node (lf 1071953480082833550) (lf 9150449846254446313516) (lf 1071953480082833550) (lf 1071953480082833550)) (node (lf 134705007206597) (lf 120960238452816) (lf 134705007206597) (lf 134705007206597)) (lf 139105067049149)) (node (node (lf 783713206178758790) (lf 117658213859356) (lf 783713206178758790) (lf 783713206178758790)) (node (lf 11585104751533025091610) (lf 9298185957018279116896) (lf 11585104751533025091610) (lf 11585104751533025091610)) (lf 9298167940976811344028) (lf 3178761)) (node (node (lf 121506572230797) (lf 116561655005256) (lf 121506572230797) (lf 121506572230797)) (node (lf 12819325087) (lf 8117360100739585015816) (lf 12819325087) (lf 12819325087)) (lf 7449976939) (lf 3195229)) (node (node (lf 11745419427) (lf 9150593952646429409308) (lf 11745419427) (lf 11745419427)) (node (lf 1794253) (lf 140747018862606) (lf 1794253) (lf 1794253)) (lf 1153054011731607728) (lf 774702708119928856))) (node (node (node (lf 10134560903) (lf 963886877818667092) (lf 10134560903) (lf 10134560903)) (node (lf 132504104607917) (lf 1080969475362652206) (lf 132504104607917) (lf 132504104607917)) (node (lf 16711868569) (lf 7231916400593078714404) (lf 16711868569) (lf 16711868569)) (lf 2089087)) (node (node (lf 10182981046451145162756) (lf 105564391079976) (lf 10182981046451145162756) (lf 10182981046451145162756)) (node (lf 68723570860085) (lf 1144050660901109880) (lf 68723570860085) (lf 68723570860085)) (lf 70925010313297) (lf 3227925)) (node (node (lf 87421510402190) (lf 139653010145376) (lf 87421510402190) (lf 87421510402190)) (node (lf 141300197728433) (lf 7231763265011608305676) (lf 141300197728433) (lf 141300197728433)) (lf 132507057873125) (lf 3162479)) (node (node (lf 101716705222793) (lf 1135039058096914462) (lf 101716705222793) (lf 101716705222793)) (node (lf 13758931085) (lf 8781442890692871716878) (lf 13758931085) (lf 13758931085)) (lf 8121131093) (lf 864776899690758172))) (node (node (node (lf 110511187370119) (lf 1117015862219309152) (lf 110511187370119) (lf 110511187370119)) (node (lf 134153036562613) (lf 1080987068756918336) (lf 134153036562613) (lf 134153036562613)) (node (lf 1794139) (lf 129754989428796) (lf 1794139) (lf 1794139)) (lf 70927023808577)) (node (node (lf 3825410057) (lf 125355869110316) (lf 3825410057) (lf 3825410057)) (node (lf 139100906021037) (lf 9445372551661757775880) (lf 139100906021037) (lf 139100906021037)) (lf 7315693605) (lf 3391797)) (node (node (lf 88255274414894044227608610) (lf 8264852999531353325596) (lf 88255274414894044227608610) (lf 88255274414894044227608610)) (node (lf 125908377247941) (lf 140746884644876) (lf 125908377247941) (lf 125908377247941)) (lf 9298226494919463764140) (lf 3391869)) (node (node (lf 59927477723149) (lf 8486403086197690269736) (lf 59927477723149) (lf 59927477723149)) (node (lf 1712209) (lf 120956614574106) (lf 1712209) (lf 1712209)) (lf 2039929) (lf 837761898996252712)))) (node (node (node (node (lf 1138823) (lf 1008905281906409524) (lf 1138823) (lf 1138823)) (node (lf 26941189316623) (lf 9372080988917983051816) (lf 26941189316623) (lf 26941189316623)) (node (lf 14430134419) (lf 114361021104176) (lf 14430134419) (lf 14430134419)) (lf 70926889607261)) (node (node (lf 1206988891270258698) (lf 16107372568) (lf 1206988891270258698) (lf 1206988891270258698)) (node (lf 12416622761) (lf 1117024662405972040) (lf 12416622761) (lf 12416622761)) (node (lf 12839492372788973043740) (lf 8707854102468317904964) (lf 12839492372788973043740) (lf 12839492372788973043740)) (lf 9482770506747171700928)) (node (node (lf 1286173) (lf 116560715481146) (lf 1286173) (lf 1286173)) (node (lf 4362592287) (lf 8117306057544056471560) (lf 4362592287) (lf 4362592287)) (lf 6913040457) (lf 3162443)) (node (node (lf 8412526040113757855906) (lf 8265006121918684200988) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 13490495625) (lf 9445669791436188024844) (lf 13490495625) (lf 13490495625)) (lf 132507192107217) (lf 12886040640))) (node (node (node (lf 565253) (lf 1008911878976176192) (lf 565253) (lf 565253)) (node (lf 26941189365801) (lf 1080980470344876076) (lf 26941189365801) (lf 26941189365801)) (node (lf 1761491) (lf 130856648556636) (lf 1761491) (lf 1761491)) (lf 141304224653501)) (node (node (lf 7600842271574514024582) (lf 136349911810076) (lf 7600842271574514024582) (lf 7600842271574514024582)) (node (lf 138001528610971) (lf 1144046261780856928) (lf 138001528610971) (lf 138001528610971)) (lf 8523620439) (lf 3178765)) (node (node (lf 120956816408716) (lf 136352864600136) (lf 120956816408716) (lf 120956816408716)) (node (lf 17114325151) (lf 8117450172732132589576) (lf 17114325151) (lf 17114325151)) (lf 15906726115) (lf 3162463)) (node (node (lf 8486285992611741450374) (lf 9298185919634883772444) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 1925327) (lf 7231862345302922264590) (lf 1925327) (lf 1925327)) (lf 1007699) (lf 954846693215076376))) (node (node (node (lf 11208351879) (lf 131955623551060) (lf 11208351879) (lf 11208351879)) (node (lf 1080961229026328744) (lf 7084387492795500675124) (lf 1080961229026328744) (lf 1080961229026328744)) (node (lf 16711852233) (lf 8117414159328276348964) (lf 16711852233) (lf 16711852233)) (lf 141304358887615)) (node (node (lf 5838675991) (lf 126455112319016) (lf 5838675991) (lf 5838675991)) (node (lf 35738221977645) (lf 6493884492663606050824) (lf 35738221977645) (lf 35738221977645)) (lf 17248821457) (lf 3195163)) (node (node (lf 855771350710796430) (lf 139653278580836) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 1153027620231151800) (lf 7674539165976971395084) (lf 1153027620231151800) (lf 1153027620231151800)) (lf 139104396091621) (lf 3309935)) (node (node (lf 828759099802173576) (lf 7084360464600666636328) (lf 828759099802173576) (lf 828759099802173576)) (node (lf 663631) (lf 8781641049076476379150) (lf 663631) (lf 663631)) (lf 7852433461) (lf 1026906486276390940))) (node (node (node (lf 110512261243017) (lf 1144037459110920259) (lf 110512261243017) (lf 110512261243017)) (node (lf 1564857) (lf 9298185939426093072448) (lf 1564857) (lf 1564857)) (node (lf 745499) (lf 120959433146436) (lf 745499) (lf 745499)) (lf 70926889394241)) (node (node (lf 101165338640520) (lf 139649520484396) (lf 101165338640520) (lf 101165338640520)) (node (lf 106115557073053) (lf 7231817306008113594376) (lf 106115557073053) (lf 106115557073053)) (lf 130307497681061) (lf 3424567)) (node (node (lf 99517145063587) (lf 7822176177757792567324) (lf 99517145063587) (lf 99517145063587)) (node (lf 1026937276696404100) (lf 7231862344203410636812) (lf 1026937276696404100) (lf 1026937276696404100)) (lf 13503584176538450182222) (lf 3359103)) (node (node (lf 97318390243469) (lf 1080980470076440616) (lf 97318390243469) (lf 97318390243469)) (node (lf 184724396580942) (lf 1343524) (lf 184724396580942) (lf 184724396580942)) (lf 140754200461496) (lf 1026913083346157608)))) (node (node (node (node (lf 1335435) (lf 1135006071473012788) (lf 1335435) (lf 1335435)) (node (lf 131403519221927) (lf 1080962878158569516) (lf 131403519221927) (lf 131403519221927)) (node (lf 5704933445) (lf 107764756545596) (lf 5704933445) (lf 5704933445)) (lf 68726792364093)) (node (node (lf 918820095354028164) (lf 92369446043676) (lf 918820095354028164) (lf 918820095354028164)) (node (lf 12953526425) (lf 1080989269122383956) (lf 12953526425) (lf 12953526425)) (lf 139103053766869) (lf 9482761497348356702400)) (node (node (lf 33537051025421) (lf 136351925076026) (lf 33537051025421) (lf 33537051025421)) (node (lf 8523341883) (lf 107761266884616) (lf 8523341883) (lf 8523341883)) (lf 6912811049) (lf 3244369)) (node (node (lf 8412526040113757855876) (lf 8412616103305648078876) (lf 8412526040113757855876) (lf 8412526040113757855876)) (node (lf 14027399365) (lf 1163278) (lf 14027399365) (lf 14027399365)) (lf 132507191877809) (lf 14362435670))) (node (node (node (lf 13221568645) (lf 1116998270033264704) (lf 13221568645) (lf 13221568645)) (node (lf 1369121227842879528) (lf 8486529189186280128556) (lf 1369121227842879528) (lf 1369121227842879528)) (node (lf 14430150857) (lf 140753461313646) (lf 14430150857) (lf 14430150857)) (lf 139104664395965)) (node (node (lf 14161207443) (lf 117658348077086) (lf 14161207443) (lf 14161207443)) (node (lf 137451705688218) (lf 9150621013826612281444) (lf 137451705688218) (lf 137451705688218)) (lf 12913288357932333449294) (lf 3293453)) (node (node (lf 120958896808076) (lf 138552693194836) (lf 120958896808076) (lf 120958896808076)) (node (lf 70922862534705) (lf 8707854069482969071624) (lf 70922862534705) (lf 70922862534705)) (lf 1941613) (lf 3309929)) (node (node (lf 3288670217) (lf 1144046257217454108) (lf 3288670217) (lf 3288670217)) (node (lf 1925259) (lf 103363622961166) (lf 1925259) (lf 1925259)) (lf 2007251) (lf 1035911486507892760))) (node (node (node (lf 1122313) (lf 1026938372113596502) (lf 1122313) (lf 1122313)) (node (lf 1482805) (lf 1144046258828066868) (lf 1482805) (lf 1482805)) (node (lf 16711950489) (lf 107763951239216) (lf 16711950489) (lf 16711950489)) (lf 140754603163838)) (node (node (lf 14429659287) (lf 139649252048936) (lf 14429659287) (lf 14429659287)) (node (lf 68723839311917) (lf 5682236760618164142088) (lf 68723839311917) (lf 68723839311917)) (lf 15772475619) (lf 3309861)) (node (node (lf 124255955353763) (lf 16913399932) (lf 124255955353763) (lf 124255955353763)) (node (lf 565315) (lf 1146892) (lf 565315) (lf 565315)) (lf 139104396091565) (lf 3375481)) (node (node (lf 26941055082509) (lf 1080966176425066536) (lf 26941055082509) (lf 26941055082509)) (node (lf 647183) (lf 120956614574106) (lf 647183) (lf 647183)) (lf 16712114357) (lf 1134992877333479452))) (node (node (node (lf 7379454317793297612932) (lf 1144039658134208579) (lf 7379454317793297612932) (lf 7379454317793297612932)) (node (lf 1564823) (lf 9298276011418640646208) (lf 1564823) (lf 1564823)) (node (lf 14698569883) (lf 120960238452816) (lf 14698569883) (lf 14698569883)) (lf 141304359002361)) (node (node (lf 87421711769747) (lf 16107552814) (lf 87421711769747) (lf 87421711769747)) (node (lf 139100905971885) (lf 96766150443016) (lf 139100905971885) (lf 139100905971885)) (lf 130307497435301) (lf 3522875)) (node (node (lf 125906229436579) (lf 9150341751067296202780) (lf 125906229436579) (lf 125906229436579)) (node (lf 126458200178888) (lf 114358605185036) (lf 126458200178888) (lf 126458200178888)) (lf 132507192090855) (lf 3539327)) (node (node (lf 130304007577741) (lf 9150593959243499175976) (lf 130304007577741) (lf 130304007577741)) (node (lf 132506252353737) (lf 129753378816036) (lf 132506252353737) (lf 132506252353737)) (lf 8523833403) (lf 864785695783780396))))))
set_option maxRecDepth 524288 in
private def p23319 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x76c00f80110cf2208c3e785c70fca09c40cc84db0a3a20ea3f2c08f011a09dc13d814d0fca202607d8bd8900f076c00f8011032a022c402cbf7181e07b45af47bd8a460d743eb80c70f791f0e1de83b309621bcc3dc82f302a51ee63fa86730ff11ede40b8673103d1bce37988710cea20da379c6730cf221020a9c51d0a46054c339886910da1bcc4354153910a21ec3798880829f053c13f81528de7136c37947b5824e1ec608e8b528de7007c00888248da717842ab85030d53170432145dd8bca191a285cb6902322f7a1a0c3bd0766023c0458137026a0c04255425f864a0ae20abc2950bd6055a078c0f10f4d055e17a826e81e30ee400b80f10866055c22b838082af0a1412f80f10f16055c40b850b0bb617dc13b82a1101e0d043388cf51041142e1428817086600741de841b077e007c40c850b0bee09dc150880f068219c440e88210c02171c32e858109c9142e2dd85d90682207c334881d10420cac32e85810a32206a0abc4330772005c0ab42858bbe0a6c2fb425f81e210cc1dc801702ae007c12f80110a1617dc2ed819b0bba17642dd878b0d521b4c142885910a619a442b885b065619742c0851910a90a163c5850b0bee176c2ec85dd003e097c008819b0da61aa42dd828510f619a4672887c850b14941428461109619a4672884c850b032c142832b0cba1f0428c86ef8b021efa369c85110d21494424846101961eea354c6a910a221a429286d310911aa637786770d5221ec0658ced08c2149442546ef87660ef4255801106f220cc41b8839108205a42448c5906c620c4369c461019633b2285c0f108660ee400b83870da6115c22d82a70be60a840788433003a0ef420d82770dde142c37987b10a1e16042e3860119de22123d8c27904ee19742e085128de71bcc33880cb10a11bce065885a8ddf20cc06587b28da703c421986d18772005c1c045d78ee21bba11dc60d0cbd069635686f304e903c61dc801701e2111c0abc45b070103c611d85f705360a9c07884570896213c0d2881481e308ec2fb80f1054209dc3c58157088220d442e88470cee19c4432886310ce180432e85810a3e21820abc5f7054e09ec13b808f011a175c3dd80d502ae1f9a2ebc5f7054e0a6c15086d10bee0a9c150827b04ee023c04685d70f6603540ab87e48baf17dc13d82770ce21b4c15385d70a3e1ed2369c08f011a035467a81570fd51b46676834101961aa642c867710650d0640f8677101d08ee3c585db0bbe08ec40a881908961494408423b8bb617743c5823b0896113c1a088530a4a21121a0c0cb0f7a14943da42858f8a19a43e1423b8bb617642dd878b10be219411d885d0cee19a441a886310ce0cac28c865d0b02218211dc5dd109e117c0d2c0cb0f7103c63c58277050a0a8415386d1034a115c2208453108e20d43dc882910ba018418982c30cee19c4431886510ce03c430086d30cba1aa42c38705047620220d2c78b0da20a9c150828504ee023c0d287b7109e20cc2258447108a214403086770ce2215c42c885b01e2180436982bf0cba1aa441385870e0a0c4c1618807047708ec1a046d185360a9c150828504ee023c3d8880f102a112c2238811102e018433b8671103a207c41080f10c021b4415f865d0d5a20342c386f3062620140d18274904b1424281855b032906963c581a50196175e15382a104ee1ecc3df87b9088e142e3dd8ced0ce21f043e286010b0219720d2c1a50bae142c412882984ee023c41482bf0c1a181c433866b10c9209613b808f0896111c28f8849104a19c415f860d1099175e15088350896147c418450b8bae0a9c2f982a1050a0ecc0088313058609d437986ad0dda098c065816102ca05a43dc87af0f7a112c223837319da15942854cf98bb217da67bc32b19eb180432f4cf385f604ea678c5e904e133be33b886c99db1eec3e186770f651c9e0f78c5c84631de4393422f845e09f411841b782b206da675c47d021d193632685bb0c9133a630382bc93d71704282450783621384289435d8a0e16f4285435986ba09dc1ac49e793d6278433689e699cf09dc13e81d494f329e4566866b159d3396195865e99c70a8c0eb473f8082329a1a4c35106920a0a295c7130a561a96352873e99c3022c10283d5008202823a3c7470e1f1d743874ca1853a075c13e83549117010c650486f8116010c1e780a0907f222c4378671107d337e0fb80a099bb038465141d383a609e40ec4cdb877a008a66cc08d0165335e0d98cd589b6144a669c03103be334604a8ccf847e333635c876b0dd1332e04680b1016601f403d80e706660a8c6514cc98792022c1f180590046027c20580b101c203fc1998150994f022c6534cc786be13b401683688d47025435d86a30e1e0da2662c4ed0a8d330e35e8cc18eaa1cc265fc02b037a019a65ec535078132ee38986df8e761b7a65cc5970a6a15aa65bc21b015532960188ca5012b021404a40ab810e02aa3adc07d00f61ca615181d08b7316e439487710eb532d60e5807c99670f1c2cb8cb187ca1012657c6b7195b1da436146d58ed21b52655c6d70ed61b12654c74b0e761afa653c3c9014132960b886dd8d761d7436e440b87ce02ca204c409075a102a651c1ad05050aae16282aa831705e40c5802299430f3c1ba4c9f835a144a64ec05b070d060e0ba81830045) (q (ReplayFast.packedGroup 6 0x1bbc12885b102a60bd417d82f9053a1c141df83b90766007c008835b04fa0cac19381d103ae1d9c2c9819d074a178426d850306e610a43de46ef8dde1e7a3d6c4230b8d1e7e07887050f4d1d9e3e087dc8ec7170c323415381e2054c382c2a519f105ae19a858e82a705ac0a946fb90da220c33c883c82a703c443688830cf2054c41e829d06560d5a378c5e1102917be13e827703ad05ae0b580f10bde1e9c377c7a10cf21e5a2f7c29d065609441aa416b81e20594128835882cb17bc41f415390da19b4444413b854a17da078c13b02a603c437785ef0c0205ac3fa886d0a3a148c435816510d105ae07886790dde054c09d85ef107a18040b545ef8f9217ba377c13b02a603c467b87b28277054c078813b0dde1ef437846f3872a0dca378c7d50ce61f7a377c13b011e022c09b413b81e2054c37987db065604ec14f83bd076612ac214842b0f860d5a176c33105d91aae35586f082a704ec22e815301e1097e300865a82a71e2c29387988277097c3d580f10276199c3d4413b8f0a1bec0a9813b09521a9c20e80cb0ddd04ee37d815302761c14254c4a709511c163e986a7018e204a353c2f5052a055e2f2826e827704ec07886fb02a6128c0ab84a9811e022c679415788a2055c29387d082af11440ab80c70a4e204209dc6fb02a6023c04587f309461a9c0ab813b09511bee12f80f10f2e1bd633787aa8d4f1eb417d82f50951097e07881530d4e097a377c81301921f2a353c7a50682180435384a70946197c32d83310b021bec37a86ef0e0a1f3406488268e0b023c404851d0fb11bee3d687c701921fca353c6010cb60ee400b858109b20ffc1c1425f84be1a9a37ac51d0f7d1bbe28e87e88d4f03c4324c7a90cea1e5a12fc25f0f1e1e9432487bb0f2119260a980f10f0a0cac17682930f161ea43ca81a305a617f418d82ad0df61a9c37a82750a4e035c3cc84450f3d0d06047808d029d0bb6047860d057d097e3c2825f05e20bdc163c787018e1e4a12fc32b04be0a543d7835484bf1e94045824f041e022c00f8011049e156c0cd820882a71e840a980f10cda097c16383410f8a200c17c82ec85ff157c32642c781e219cc3d48cf704bf03c433c866d02a60b1c37987ff107a210c2af86010c920c0c17f87e482a703c40a987c904be17be421867910e9097e07881530de60b1c2f7825f0fea21b429385230fda2124434846706da1b4a376c7050d5b1d943b1425f81e21bcc3008679107a05ae3f8851d0a4620ec41c81658b02136c289827d0cb9054e16380f102d6097c0a9867302ca0bcc3de87de82cb1d9c3ed87bb10160cac3dc829102d60b043db86ef0ba205943ef82630a3a0ba43768881105a1ab42c0831b0df219742fc82ac82a703c412f87b9058e05ac2f787ef0a4e148c3f6884910d2119c2f3836d02a51fbe17987bd0fa91fb6293851d10920dec43547db8f8a21d433388708f8b19cc336888c8f7b023c04587b58f6a30323ddc08d04961ef23b3c86d0ce62212377c1170f7205ac0ed87b7061a1eec37783250c1a197212fc0f1058e05ac17d82f504be1d9c3ddc7c10f8a19b43dd80c7102d1f163e280c710411f063ea866d0fc11d9e19586010cba1d9c377851d0fb616043ec4767903a160428e881a8ddf147406386ef0f81097e07887f50cda1fec19586010ecd05ae0ed808f0116007c008825f0f4219cc33687fd10021fe43f787fb0c9a18042ab8647027a06643fb85e50f8e1fb4168816b100d20060ed87a10ce619b43fe825f100220b4417832b101d20060ed87a10ce619b43fe8801101a0cac40787a8900f023c0458806901f193430085570cba160428e852310f120360ed808f0116007c00887e1111a0b443268557033221f40b3880798ae2f9c0908b749003022c047813c8ffb0efc1d98889110a1934300856b0fcf178432347b38f4219b43d543418cda22241278802858f03c416383b3077a12ac256808f011604d41a082fb0fce19e43d947e790a21eec06588168f6720cc3d980cb101d0b1e0788423085210ac16347c98cda19bc41b47bd8b0e08ba3b3c65f0ff5097e047825e8dc71b8c3ac87668f5f093c3d242ed8116222417688028c8b0a5413742ed8abe083a163c3bd0766023c04582ed026a12c43de82c70fce19141ac87fd0f5e031c3ed824f0f911ebe3d7824f0f811ff63fe824f10391f9e047808b026a201a163c08f19d2022c09a808d04de09dc13d8295029a19143ea882b106e1f9c16388008c8b19b433c88430ffe20f4300855f0c891ef604783b3077a022c09a84b119d2023400f801103b61ef4139826f033209dc13d8295029a20343368679108620f430088158aae1912406c08f0faa20ac41b87e705ba200607d8bda8f7b023c1d983bd011604d4258880703b6007c0088195011e022c09a866d0cf220043de880d0fc91ef6300862b0f7a2082406c3590c8a20340b28bf6901b2074410859906561972400c08f011604d43d684a990021f1a176c7c3095218bc32082ed0f5a1fd43e386790fe20bd4400c0c70fd90bb617682ff1002201e40b87bb018e1f52400c6790fca0be43e487af018e1ff23f2c80f0f66031c3e742ff85ea0bfc3ff867910010bb61df801f03b6201c17a82ed0fca20dc337886d10ea171c406827104ee19742c0835d09c9203600f80110332136c28e886a8fcb) (ReplayFast.packedGroup 6 0x33ce0ff886e99df011427f837899db1a7c34e86010cc533ae33f864699bf14d4668c5990ad5217e1f0885e999b139c2b54ccb837e0e3c033884906cd331e29c853717cf109421685c696eb11c42494b538d82024a578c6b70125285e278838f06d1059e0b38368942b0e7403e4863806e218a446c413018522261cb888580a601ea441c3951115220605d811d01f921f614180e581c20394011487b995a02a243cc0bb01f921d62f3843090e318642a6486d8a82125a435c01900f521a61b988678bce1412432c4430701218e2a3874710ad21861e78043013d217e0258cb690bb0fac02c8215016d1dfe37f877e90b7049c04b485989f214042e3485788420daa42ac5db09b61412429c03f00a60e5c03e481b804e024a3ebc22519b11e1623b86f08f07012c054477187d20e023b7c3ed01691dae02580aa8ed30fac05a43318c1a0cc415d4005828a1c2400280a8838f071c0e782828ecb0fac02c80b08eb3012c35b8cad015514ae1af852a8e9f013466544a9810a12a23a0c0850fad1bc601786f08d470d7c351473b87da206a384c0890f091c060458cde86cf0d7c1b3436b86be0daa1b2c35f06c90da61af836881fb022407e40a9810e02a2155c31b0555024e0428092812f021404b4099810a026237fc7090dfd09d63b282748dc31c0437046d98e021b62366c7010d990eae3b583aa8db71dac36d46e58eb21b9239bc7710edd1c6639d87828d431da4350400d8ed2003238bc7690e9d1bde3b487368a671d0429943ab8e320eaa350c717075509d637b8274801b1a84006483586be0e3c276802d1069214601f83748fab022c3ea484f811e33aa088c08f02210436047810c8227023c0894115811e0452426c38f198d02be04680ae816f023405b410f811e043a051c08b0145029604580a4813b022c04e40b1811a02c2205c08d0815028604580a0813f022c04f40b387da02ca3aac3e70fe91a26344870485db0c5c17640f18cca03c23a9c7530e731d5439c46f1810a046405d86f10131212e1ce807a90931be43584847808a0f2c217850106f121161f483c0905f11ec4174843875a0ed42564841843a0a0a3abc73b0ead20fe328857a907b13bc2a6483b807e0f2c214883987460dca41bc04f00a20a0a41ac3690e8e151a35ac7010d69020e0f68c4281030204007808290670f2c214804506e5067e30f8494832f067c00a81968167023402b8227016520c60a48282905f11e42e346d78ed61b5a416c3c306e520ae5b18c2102422f6a414c1bf00d1209e35886b98ed61ae2412c18503a5208e02283748e631cc43aa87109043182c32f45498c3e152240fc027037e02546668242903b2854500866d142d206e32b82290b21206640c812b02462d4a40ccb69023e2f7a40bc3c9080d205649689250cda24a2407c00f101d204e20785c69023006c0cc480f80360652351c03309da1a8a406c4930ebb1cbc38e47458e8a1dac38e406b87961d72034c06b000201a23aec4ab085e109c40446cf8eba1b3a395c7650e55202e0d4822c90130f04403c53d0a76171a05ac08d0169200e01f83a306e9200604783c08fff181c15d47fd853e0d4a3fdc4cb09291b0638086c08ff3013466c472f8ed61cba3f9c08b0fe51fde1c883f88feb02343f9c04d01611fc601380948fdf0fe412187ed8dd61c8a295c52b06d118ce01380668c5318a431985c68fd7014c1cb83828fd306ec66947e58c3e07bc09585491952025a3f1c74b0e651f8630a833b0d311f7e01381bf19a11f6e2fa869e8dd71cec37544a9806612a23ecc01d00260f5405247d7805e026465485468e971cec3a547d5879e029211dc33104751f4e01f83a306ed1f3e15281d68f9b0a6413747cb8b36101a361c6c30ed21aba3e4c6f90e391f1e01987c5812a1f061f987bb8d821c0439247b7865e0ae23cecc61099e318a359c75d0d651e663b58744802f199400b468586561a141ad477981f60aba176c31306321f8c17687ea8eef1de43bb478588ee051407e470d84fe0d6a383c3b901291be63b5870c8de303f4368c6d50d6d12a6049836707731b043808714849b1cdc3b4871a82a71c1c3848774819b1de437c4017802e1e940a980cd07fe1e62066c15309b2129c00b87b70f0e1e743cc845d01921e1200bc7b70766023c046801107120dcc0a780170f8a1e2200bc153002e129c07887a509a20ee438287b70f4e00441d9838906e603343e987cf06c619bc3eb87e10aae180417685b106ba1bc4126818906090ee612883590c8216c2066c0cd06c61e72163c08f011a022c5a98145169103363ce801107660e241b980cd0f46155c1ae81890f25005e07887050f4e054c368801709521a9c16340178f6e00441d9838906e61e9400b86d30f81005e3db87a50cde1eec1c483b9002e097c2c083828da3054c36884490f091f16047808d0f872e940a28bdc8f83148441c47bf82422bc2368c3890da11eee00883b307120dcc369852110f91ee611c87908f6f054c21e83b9002e1ebe22883808deb1e5c37a87a683b30c9c0ec47678f7a1e1a377c45d08920e020ecc1a9048e08aa0a9c7a502a603c400f80110dde0a7412882f905ea1d9c2d585af0aae06743d781d88ecf054c37782f505f203c4128829d003e00443b38557033a07443d9c27d06b51ebe1dc83b30f3f0e94201476781e2))) (q (ReplayFast.packedGroup 6 0xfd26cec3af1b390aae11c82ab03e21b9437e4e5d807e0dda72dc3ed00b2143c1c14e5987b20fda411c3c31045380e1c58ac11c05395e0cc819702b609a42e34e5587aa081c0514e5387921c023cfc3a500760f8c547879e9ca31fe46b78dd69c9f00cc1b34e33878638ca726c3c509a210022aac38f009615522a8c3d1077615442594e4b87c61344724c3990805391e0f380949c8b135c2044e438b7a10c25a9c3c307260dca3cfc3c90f3d1cd624a8b530e69390631b85689c7f0d2c71ec1c904b9379e6f380969b170f446c54e3b851617c26cbc3c91a5934ee0138d9680b7016c69d4e39879e0dca6cdc12f1b3538de14081d69c6b047c002437980860de26cbc04b07b6365c0324e33873e0dc2718c72107e538be194815104f60d5a3e0c7c1012538b602c83eb070138ae45b8e299166148c44f4e27872a0dc2712c38d07e534fe0078d3e9c470f2c1bc4e2187b6386a50bc039142d387e010819a9c3b0b144834e1b87160fd270cc3db07e51e0e0a287829c2f07a404c4931926224f41b189469c2b0f9c0584e138b9e17c2708c3370cc1364e1e98133014931960d6807c943707bc50d4a2783f236b2511c04b1b26019a510c1e30e4e319250dc1e91895286650c8a3114420b0c5134a199432288c1678a1a94330b2416d8a189c1f07940f08c4281b3037406c80229c1b00cc04a4e0b87b602aa704c5850705281e0dd8a069c0f1c6c1fb40058daa32b41ef80049c0b06ec13081729c0713b41c583689c0316546d64dff86d232ec0b94d31806634c26fec0e3004537ee2878386952b17ac138477b81c2008a39bc5fb152a188c39b877a9bf30f6c1fa4ac18f920fd2546cac1151937de0df81bb16311aae35587749beb14744dc4a658a3a29926f9c0cd0ed937c602580669bdf0e440258dae999700b46654ac19bde283c2928ac09bdf149c2908a06951b27c45468523152d37b61bd846c9bd70f942cd840090f7012c43d86b6898b050421984c49bd3049c6e48de79986124a6f2c71d0df233da6f1c0530701378623883d70755377e2208380896b1aec35c870f0e3a0d9c1f9841d098e12be25783af09693776199822c9bb70f2404f4dd9879210126ebc07b00fa06a40794dd58076358a6e9c3e70805374632884c29b9f04cc0fd80a2910300fc1cb8d6a88e711cc4404dcd8e62125a6e5c7bb07ed372601781270125371e3e483669b8b00cc0494dc386be00cc210812701261adc35d86bd0d421c3c660886d90da0daa6e0c00f003211f40978113109e0294258832f05de1ffa6b1c3d51ac515c61ce807f089e0e022b4c569076215c26dfc5851b7b06cc2894dbb83520742302c023035e0a0a301c6030c0a0f026dcc00f003606726c3c03109de361a6dbc5ff055d36d62e9848f0c4536ce02c83eb19b12a562fd8652951f014c1c0844900f52a2e335831906850c5e18b834293e70f0c42849ef86021f324f6ca8b13e627bc28a89ec95172a3c291851d15152a3e54a8519151d36c618b86ed8cea0a3c2f886ed068536be1ed83f50e4a02aa6d6c5350ad936ae1e384008ff711c43fd4da9905e18ac2554da7806207b404a43a7874e151a6d2c3d907e9368e26483f09b4307dc0524d9f866e198a6c5c4d31b151c0602087009b3b0eec2b54d9b88fa12b26ccc423085634626cbc6b507e5365623e81129b2721ec3574d919982124268bc5710ad6180c68b4d8f88463462217c5390a6e10bc21385c69b1b21ec38d47258d9a1c92370c6e10e991ad635a87249b1718d42554d89804e361e2a38ca9012936163dd80949b0700bc04a46e7995a1b9a6c0c5350b2135c62f48d709aff0da438987150dbe1ad40b8800700cd35f60dc82569af71ad40334d7989b6171a6bbc03909e60daa6bac6f9109935ce21c83809ae3063c1364d6f8fe60ccc3fc480987d2202269cc1131a72043a6b6c39d1ad70fac02983830e9e0e0265bc3e1196d35a61e9812f013d359e140822c9a9f353c4274d65896212b42f186030b8d33de01b8cf69ac707fc0504d6180ba144c1bf4d5f890211fc379c4f509f6171a270c4290de506c60d884e102bd3576297854681e703d407982829ab717842824d5987ba1a82420c0b1108233626abcd1b0131355611382290505210619988409aa700f40268cb49aa3085466c4d4f82960f04089860f0575353635c881a9a9705fc0114d4984ee05426a3c4d30955351621c82829a870fb40584d37879a34da418c14b1061350668c83c09a7f006c0cd4d3d807a01ea69dc05d050532be0548caf012534e619787fe9a6f13fc6684d3580960192699c03309da34c668d80929a5f132c2484d2d8076027a695c3d5040a01040524d298a6a2112693c3d503fe028a692c3b910ad348e0ef80948de305143784d21853a074268fc17700451f5e1f687d69a3b025468dc3b906d1346629c8d178a6e171a384c0bb02321c2268ac82f0b8e14e41e0497f8a4225fa689c3cd0781344621b841a9a1b0f346864d0f80420662686c4ff104521263f88827904e18ca2aac027037a285c424863286db0f3427a84fb06da20bc25985550781342e23f85c69a130f442b38d078c7620bc1e04d05865a1ffa43cc11910f1334629a81f919a1340e0938421095134061f687f2819f10840674889807e222267fc3d119fb18d42b34cfb89e20da267bc42106cd) (q (ReplayFast.packedGroup 6 0xcc7014f7b80b20fac1c18db303663772044c3dd01113de629785788fc71f8c2a64f7783ca187c2a64f75899e0fe27b9c65f0b253dc61eb8f6a9edf3aec13785e5095d1d3e3a78c0a9edb0cf46194e518d260d626bac32b0cc11d3e728874f1ae93dae0168e029ed30f0430782bc9ecf14441c34f6587ae380a6bacd751cbd3d860f28c069aeb3d846ba8c0e8d631ac437c8a169ec71c7437c8f5a9ec33d3459240c580420672006c0c5001935d66ba871c9ca339446054d6784fe359a7afc74b0a993d7605e80229e4b108479247ed87ea1fb411f4f5b807233ea7acc52312b9256628e89589eaf09f40a84f55839a07141414f5381b60a0a6b6c03b1ad939461f58f53073a39427a9cf4d170521760a0885c9ea300840ca4f4f84521da27a6c3d71e9700dc701454983ca15227a4c2151b653d063a187170aed1ba6374854c9d270f4c7494f35825e11f4259454b8e96152a374c2430f321ba2044c0891e6937763b28ddd1b651d3e1f5874e9ca3013401d8e508e9f0e2402c838107060e2c5bf874f1e813d1e09681509dff0f4c77f4f459e8612b431f882e9e830e3c7a04f43896212bc215882e9e830e2c5904bdf8232049c5ef4d4b8326352a687c0131a1d3cfe1d783bb0ad9210602b88408aa30f442b485510add3cf6093812518413cee04c83b906cd375e6eb8c4c990f13346434dd783d231c26c2c1fd0c8215a26b5c033187f36141fa477b899a30fa03acdb304421d941f5804d039e1dec03a83830702039c651477b839e36cc110821d0eca0fac6eb804d1ad63c441c385070ef53ce60fe8e9e9a2b0f4468a4f3787a2159c1dd84aa9e6b11dc3504f3383923c62798c4cd07e53cbe0e680789e5b00f46b54f2b8bd21f32685c4811a153c0601983d71e013ca62738f2786d21c3c38f8e5e9e4b0d9c3e4c7c907f13c8e1d783bb0add3c8635c8f1f8e3a398278ecdcb01253c6e21b85c69e3309940cb4f17875a0edc2b74f158b7617042844f13870e3c4607382829e1f0c1c080830e9e1b18dc67a4f0b89e23bca41fc3dd107d1dee026808d038e01d43bd4ee386d238163e48da282a719ac0a94035806a38123a7c03b0e9d0d0e33a834285570b141554dc187a637022b8c0530ae11bc623b86f09b63172c6d84a8f873a2a3a6c3c1ed1b0d1f9604287e494430b04510472783ce1c9a041c1ef0105340e1af8d0290af00dc42b4ecf87aa3b8a2e8c3c31d9d0a2e14585d09cd700f47354dfb87d237ea6e7c3d31b9d3c261e480a29b6f0c7c6db426d85ea09b271cc0431c710de61e78378952b0a6454a49ef8bca27ba783c7c91bf13c162738ef29e072594496867512cd3c061c58ef99df20fd274fc3d11d3d3bfe23e88449dfb014c77dc39b19693be63e483689dc30f8c7704ef783b6139c2b74ef58c823b92779c38b06d21f246d24ef187163692777c471098105ae0b5858c9d6b00f475a4eed89b6327a692c0331a4a3722254c35f09513bae1e787008fab010c3ea49f3874227ca774c47b0de53b9e1e284d11ba53b9623e813109653b8e10380a09c970f147254ee1878e16942024cb5807a32d276fc21b19a53b7609f88a09db703cc03f484b80a6212a76cc3e307013b5e27888d49dab126c1e04da387ae368a769c4d1080d39c60f386a29af70e3c0df8d7b109933261e480a107ce0e6402c8e7119921d942028383035e0ccc12285850459353e0098d4e840b08142b74ed1872224d2767c3e31d9b0e4c2024ecb873e222a0b8c00702e135f610a8d7c9d9310f41bf4ec78b3e32c2762c471092d38c624983d7198238c2677c3cd19dd20e601f88389d8706f41c8802b1cf113861e584e09b370f4c6cd4ec1808610a471c4ebf87be02a26bdcd7b0e2935662388d589d7b167c1d083c31961375e02687d68eab01343aa8dd71ce91dfe18f85ff055a1dfc3294bdb87aa0292545c509079a14121b7c36f0a060f4421841538bf6054c545482b828a2f6a311c5fd0c45206640c882a9d7717ac3e64eb98d5a17c21a1c28f0b960b242fe834302a7054c31045d18ba2098a136c2950bca09b275bc08d173d38ee2e88e3a9d6b072c0cc4eb3866a1982758c32d0b2121ee43d881a8af70f842bd46ed8b961bb2757c6290d313ab619a8cf4944f16645134eab852e17a40c482709d53139c6984ea786520d5a752c29b04dd3a8e14d85df04d93a8632f858c9d3f19042b64e9d8f42008a74dc3990811375e1998dd69d33176c09d47538afa1d4c25f46cd8d9a1cf274bc2f706b13a5601e8265039a0652749c12f0149348e0188d229cef0f6c02581bf1ced3a4631f85c69d1f10e428882828f070f7c3c146e78dce08fa745c0411d153a361c883f48403010410080a09d1708040524e89853209aa731c0590e46398c3ab83a90aed15ee2bd80aa9d0f014c03e4e8588660e1a3aec75d09293a0e1128db29d030a9c67c4811801e20422bdc6cb0eae15ea00dc01b0a0e0e0a73fc3e3073639f602983829c930f8c7244e7b872239e61ed804b07ea1ad40334e7787220fd435a86329ceb01342054e738076329a738c0590815025e66780969cdf0f4c0978d2c9cdb0a5c1354e6b838a05640ca4cc39986025a734c4fd09ee171a733c4e7032d39966e58dc89cc70fac391871b0eae1bdc26184bf028210cc05b8387042a14342be4e6189920f5c1fb4e5f87ae) (ReplayFast.packedGroup 6 0x13d468a4b13807e0e5c029807e94f706fc0dd8b129443288472e4a738c9e29ea18bc66f14e50a3614683169dff077c7fb4e3f87ca3fe21a1c08f1dfd07d60fa8e3e86270c4c1a1415b89ee056a645c2a119153ede1e48ec69c130f547044fab88fe3eda632c5a31f5506d60da8c648ea70f743a94e6387ba398a811c609078140861cf883294a7294c7598ab69bd7135c6f54ccb8096332a6c6c3db009636347124f638a5e0f742bc4e5d8e4e31ba432c8031cba0eb44324e1b87163d8c70d47c980720e2c27887c89fe30da4398849482b7056c2878ff09a6b0fd435a8d34a03f0f6c7b5501d872a34320b3c02d0d661c3c0b38df08a0b171428247cb87ca1f2a80dc16b045540662c6816b1041405e21e8e2ca0270e94809501584361fa2809c5a109ae36aa808c5a51f693b061cf8ec090530e3c414500f8b0a335a806c3db1c0600046d7500b8c32187c639486b802621aa804c4711bcf10840938de697e72fcc0a28bca9c9f004c00c807c9b833fbc1164a7b94f229ec6ddc66f1b7529ee3338a7a9b7719d45684d658cd229c2539c6670cda29ca43cc1ed03ce313a373c6e7015509261248dba89bf022c097847d09a23edc1e08dc11aca137c1c145898b1206cc7e546d1805e21e43688e4ea00f139c1bc500586f21f542b284b2801b00a40064f3788523cdc27d84f5105e362a801c4db0705137601f885106e6179c26e85049b27081c6c9500180a60e0c776807c9fff003c02e8cd506e93ff629785489c13081c700c6371c0132c67048cb09ff70e642024ff98b2e101a7b4c2bd0c223da2745c12d1d15322e34785f698ab322c0f181df18a9322e64581e9189d3fde0f48c5c81bb036c06e80b09feb199c4954ff39f32253a7f8c53709c9377e22b8dde911b038407f888c9fdf336419980b09fdb00f40cc82971eaa20dc7ae4feb87a218d47004fe9823e078c04c4fe7882e038c0614da18082368275fc04b1d7d31ee29a8c7a8daf01641f5838281fb1b5c07e476b87b61daa7f2c38d1b4a1c9442f4e21812a1ae438e8e209fc70f5c61f4fe183a201e248ac91512120b0c4914fdf809602ac36386b3197f0e4465f4fdd8a4a3e126a8cd510fbd3f6e38e86b91b0512d60198d31012a045c25a4fd987222342483c90712260b3c4954fd7804e0e4461f4fd582aa04327e9c47d011e1df27e8c04309c11df61e88d288e57194c3be872b08691f0601787c097b7081c5ed4d1787a2345c31d8568995332a46ae4fcf9ab21ada7e6c04509c13f2e26f85129f930f647b544ad871e12b27dbc4371f6d3f1e1da84b29f8b07ec437435186a21a7a7dbc0c11f6d3dbe14c8f6e9f83168c7e04fc38b463cde269863507a23cdc6cc85669f770f447dd4ee988f23ba27e0c6350ad135a630c8f8c9a9f0f4c0468d6908fa04bc6a74e178bca09ca39ec11f0062385a36cc6d90e793efe38e8da4947331140f68b7c943b26cc4be8169131d274e50e89d302d228e27decc6903d231123a2c7451ab93c2e01c8f0a8ec716fc3b144a1894215ba2a8c0330d721be4049836906ce045c2a84075873a01d26a9c0db02a101d603a80811aa636ca7ddc6411cbd3a4617781128e8314bc3a0462f8c5e3a427d7cfaf18d5286e6e580948107020c50d4fb989e20ee27d6cfad17512a4e54b8a930a3a27c257ac12502322bd250dca1b18dd3ede211841a838707240e182829f6b12b46074c5b89e2316a770c39b1dc13b66029839b1db13ece1b483670aa3139c20e85509f632c740f48b0e846709e41194ea987a215a479f8ea909613e761f18f9c846709dc1194b43899213345a14faf899a31ca7d6c12b17453eae0fe8e409f53087c2c74fa7877612ca754c1171d513e9661a812117c11f263e483689f4719041e8856e9f4332b43b54dd187c211dc0a28dd09f3719042a84f79865616426a9c21d044203ca10fc21f1f3524ce1d28404895b1a8c25689330c7e0e746a94933895a3de477e853f06c20d742568f7909da0e6c4994f9f8b4e39127bcc03318163de45cf4f9b84460a0a699c3e31da512b657e84ad1f3518fe0f68bf6895b1a8c0f78c07109a34cc08b87130e9613b46818119181a2f641e2808f08fa134472f84ad0c2a18fc31784231f1a171c608853b07ca0f027cec39908013b4e1e28ed29f373dfc6054f998c9e2054337867112953e5e24183c09f2b0e641c14f3383ea3cca3d6c4ed0f590ee642d83b910ad29de5578ac30cf229da7c9c3df0d412cf61c78b3c9ebf3d7c35f4f9180a60e127c7c01907013e3629785449f170ea42484f89876a0ebc2024f87842a094a68ec4e71a393e161ed8c3e9f030fa434f869b0bea195c747c05b07023a3c1c14f7987b6380a79dc2db11c53cb668581149b8f1074436cdc707e9218e0f68bb08f5b00cc093842110c621b442d442b88561eb226ac3c509aa37aa436c3a90d7a330435d870f10d939c601984ab0962107408b8f3a9cbf11f409884b09c9f046404947bb8f76206a298c3d9187d0bae2978cc480cb0c9417587fe801b0034032406980d2302a23ac53108ea1a82034c38b00d1333e6678e468e9f0f647bc40698e9e3e043a78e711e5a1d3c59281bf1cbe1c746a6871d0e3e1be43598e4f019201a27c1c29505053cb63a78f2d1f03306c7bfc3d71ef93cb63a78e710e9e397c38e86b91a462ffc1ce8f2c9efb)))) (q (q (ReplayFast.packedGroup 6 0x3ec45886731171147649086731231142e460867311890abe45b891f01f6230a0d6c06f05e20bcc13e8299106e0bd42b4868f063a01dc78b853f05ce0b041ad86850cca142c66c8abf0ef22b0c0d682710b7e172406180f9055e12f43e8862512b6258c28e88dc8fa31dcc3b686ad019a1f446db896511be0b4c4a047d1923e23341698916855f22e445388bb063e0aba3bcc0730a2d142e14c806f05ea0bc42b482f300ee09f418e868f1f363954173860500263f5471584bd0a15181614c827d00ee20dc50a43bf87660efc2b741ad84fa02343028cd880ef01bc17a82f11e2e06ac0d68a0500ee0e0a348c38d1ad50c76349835a849f26dc4d18489135501be14c824f00de09f41a942d58766069a052c31d0ef1026e75c877280e30b54311406f85322824052809b12e601bc09a824f0d220a640e88ce300e201b403b818902ee1f443e985210fba008a3e9c7a300451f463e880228d23026c0378135014a3cac7154525915a173c45b40af809a02ba243c237113d01be04d8973011601bc1e98a051d1200f40298fa702f60282169c2911c25048e34881230a4a25fa091c9b50a4e25ea037c299013604e44b98e8901ee0104037809d00820604743406f8082022c037802302f6027204dc0a51f060ca41888257049e40d475d8123075e044408a89ef0f9a28141ac85c90bbe17a47448665013604fc24284d31b160f1434a820f1a1e01dc2d68573041e22744778a2105a6150c5c142d39236255c16987368137004c09783c907aa026c687807712ea1f4c1d68a8f18f224c444e8c83090e267a4bacc07113a187c60648ef91d223cc29088ee913b25544b185211271048e75d812313de2814744803d12ea1ef409f889d153b00f40298a1493eb132460b499f933e302c730871d0e5e124c2108c08933f13246054975849e048c5028e890f9a17a401e85df06b21a4c22e84d3027e2a3444ec18101411ef623e84aa8247093c0918e511f060ca40528257097722c444e84bb11751a464ba899e8d1b26bc4d5852312f1048e81a8f83065204441da810d00320a6413785df0d4e095c12783590dde1a52052cf83065240d408b87bd014a0434088844900320ed422e8380814b045c4b989f50116048c1d8868d014a003c00a8fa68d1b1a4474441238532093c3de83590d261a344fa8a9d158a35c45ee84d302452f761ea8566953b27d454e8ac5822e3a24550c04101392a761278a9d0d230a646b8824f0f7a0d643498691030211745464a9d8a7e082a507c3ad1f8d27d66038bd9128b047c5af4123986a31bc0918be0927b24f4245848d154124f654e848f155d22fe6348c7702462f723dec24f06b23e0c1948257206a1a9c744829901ee00f408b8f6f0f7a22fc04f809d075e05ec088897300a63e9a45fcebb097a0a6413785df0d2a16f408b8f6f158a04340888019076a22fc2ca8513205e12da463c44d096d22fe1078a0f18d912f608b893d206112e64fa848f140112de25e84b9118e12dc45f44b9897212ec4a24d438456350c1164fa78532008c744803d01ed3d9e194815092e70a644b94ac980ba0fa47b34ac78ce626f2562c1171ede2062561c15903311a3e347828495270ec47d34a0f941e248416888f4941f0b9416a88e4897b253c4a184bd118128367c8838107d2141a505c1ef18f1093e14c824f1413177c13749a7941e2a4c28d8527141526864dd8df512f90536194814c849f0a64506824e92b3106c30985c684af0cac7c1424f84ae093c7448a0910220a643718cb501ed254e3368673158d1b8e14c89a684af254c7448a0904ae26840c7895083830a440e086e30be1254e4a98a0904962afc4ac88d8957f0c9c0d98f82941f2a4c564851f141d05367ea814c941b17a4137495393421f342f4895294133a240c4825112a226864d08e890396281614c80f693db1f4c07b49a1853226844d3c39d01ed26864d389a09353199c50149a78a4a148446d49a1926e148c468497592ea148c4d045178a2e27b24b9c26f0b7e030a28bc9730a2e14942908a0c92e725cc28d851f141125ce5028527157d25be5628ac30cd22ab249ec48f091a24f24b6c96d12de269c25e89b092df12ec25c89a892db25bc4b684b712e5385602b8e14a06b0a64192826f0b760aea819d031116212244565031917224fc245894ca05f11341c141a78356069a36cc4330db140b623884c902e52a2e54583728ff718643fd4cb180b20f8c6588db2a04f11f48134d1b805a346c3f841a7834e008a815c6090cb532f62d08f9c82e710846f4416f811a0fb465e400382e6000c0b74c53965e314c0df8b16965f06ec0de8b2e93d716ec4f550298b8a17042414f9786c24092271c15f0b8a17042718f9699cf339c12d5025a04a2ffc2788c28905720ac5d1502787c60f02812c4ed09de2fea7fcc145144535ee025802d1af538fe08b87d499571c2465587829b87049c3e046d988e61b647774dbb89ce1d163a28e5894b70f1c71f46b1810a11c41ef8dc28c4f020403e805101e518863588df0855f17f43108df3055d189631285b30c4d265614b828293230ca40aa498d931a0b2c17182e1132926364c8898d05ca296a4c8c2d305a2264252bc2e305a6295a53cc66f141d0b1616282df05ae296a539ca7314f236ec53e4ff780a60e5c01f888900fa110c7768f909cbb) (q (ReplayFast.packedGroup 6 0x3da0a1c06d053233c422480f7032611740da8cd50b06378a07dc1ad134d03365498e9e8137027404d40a5835a01bc179889f116e149c22e88aa813b0c9c125835a80e3027403886870d2611540d6806f05ce0bd4160814301f61d7c06680a5091e2b4425c8a68814b2aa453185ff1b6e029407c8f67138d050e566848f154903ee04e80710d0e1a4c03783470cca115417382f505820a6407d8143157e06842478aa308ba146c54341a18d262b2c22e851b1531050e0d0848f142229545688a691946050c56541a193ee29445548a6319462a8c0a1c5750efd03ee03782f508aa1994148845d0be2173c2e5852715110276343869300de0d1c1a78665035a0bcc17382f505820a644c989bb137a26fc2e585fd013a1d7c07d898b0efe15d44dc8ca3091625f207dc06f05e61a4c0d689bb00da2afc6fa8eab12f9027618f80cd0eee0c6c6db8653131603e42b98f67045a25c40d081a9028625f414881a480e31a4c03782f305ce01c44c980710d2601bc3328455035a0bcc17a82c1013a1bfc3ba89bb134a26f42e78622813b01c42308693035a01bc17982f5058226f42fe831b1316026e55f89a080e301bc33282c1013a026c16985d300e217f431187730eda1ab406680a50d0e1a4c0d6806f0582150c4e680fb159d150e332848a86370c6c156407181360b4c2e9809d00e21a4c03783470cca06b403682e70532150c55f8f83034233c407b816100be17ac0e08a668bd708dc526454394ca299a169c69300de0b9c17a8a690d260b4c06684b900de0bd4343869315a112e603782f5058217fc0528db701f23d9c4e742d381360274349806f0cca06b417a875f05a62b32245c2910be1026e349806f08aa0bd4553869308aa01bc1738a63013a1a4c22a81ad154a01bc33282c10522172c04d8622813b11843498455013a27da230ceab00d9027603782e705ea0b0404e40fb9b6e03e47b3409d8d0e1a4c33289df013a03e407d8f67138902765098db70bfe1bfc3ba8db5142101c6343869300de199422a82f105e60b9c17a82c109a602744c38a370f6a03e45128a43148a01c46f98db680e3174c038409d853201bc178806d19e2064c179809c88632a2c28441ad80da1184037829919e206b407b431d91862d920d6c1931d5612e4313407783ce318a039cb55023a2e3a036c29901ee01bc17982f100e62a542f5807705ce0a641388459035a1d9c0368413018610c442883af02220ca4418815484e300f4347424f871e2cea091c5fb192d01ce03782f305e20a6407b88c500ee1bbc5b4806f05e60bc417a88c1053203dc03986e300de0bcc17a8123065209c42458543063a093a245c6e3053203dc03782f305e223144f686ef05ea1812138c06f05e60b9c44e807500260532091c6e3053203dc03782f305e223144f680730dde0bd42458123046a09c4302c60516c909c62a1861904e20c7618e8a9f091e26ca138c34716dd048e14c806f0dc61bbc07b827102450d162108a9e82470bcc17888c516c20d1417982f1118a0b9c44e81c7002604343d8812280e71bbc039806f05e20bcc14c80f716d6231601d809c8bf713bc62c407180e236d42fd8a289187049c61347dd8c7e303a377c06f05e61f7437786e3024e22ac4598521116d230647a88a1091e23aa057c329064e02ba44ec345038e189a3eec07718191bbe14c80f70dc609c225cc347050909c614c85df04e201bc17881ad050a0d1c7aa448d87b634d2245c2f305ea12f2127c93d049d122624584b9091a12244bb448b93f228042458980897312e44bc4605927e25541b1893880ef01bc302845505ea0bcc507807700321bba3e8c329132201d41ad40778c0a112403b43bf88ba3e4203bc06f0c0a01dc1958a0505321a1c1ad87dd038e0bc414c845d077d01de0378a050c0a115417a82f3141e01cc14c80770bbe09a43e847dd80de09a414c80730c0a0bd41798455141e28142ef87d188ba134c26887d1068a20dc1c047d3947231e23e8c35b0b6209f40e88a8c80ef01bc17a82f30c0a11545028a9305e20b9c14c87d104e217042e2803d1cae01dc03683bd09651f4641789588c0b0a6430280f68d1f0714561460580de0bcc17a84af152a0bc4221842308b21a3c1da83bd08fa030c03686048d1f01bc17982f5095e11642118443152a0b9c25883ad0d1e3e3c089468f875a01bc17880c300ee1816408838080ef0ecc036c03d00da347a039c06f05e20bcc17a8f2300e63e6c1e88455096101ce03b829900de0bd417382f305e201cc5028f231e2e15a4089811100320ca40aa807506b633642ca822c80ef3d9c037807304ae18147c18347068a231c03b460580de0bd417885690d2601cc50284d90b2e0f1c2b78fcb1cfd0efe0d6827080ef01bc17a82f10ad21a3c50282e705e601cc79181111caa0efc03b803d035a01b40bb8023055f3f9c061841308c506b601e881100f901de14c8a9503a20aba039c06f05e20a640d6807302b23ad407b4073853201bc17a82f11e2e06b42b4884105ce0bcc72a868f069e01dc13e8a951f361814009800f1faa053407b807307021124157c4bd055e2fba302c2990c0a03da3bcc3d71c3506b614c81ad01ed142e56b81bd16e512f625e9032855f0abc285851d1c5106b603b806f05e206b454a8159007a066228ec11d02322e62285c50b0a3a) (ReplayFast.packedGroup 6 0x39b22edc5db191512be21484ae92af016c1c3495382322d6249ec1b3050524ce2c681b30b2124c601881e9012924861e68372923f0e7c1e18dd2884718d41e885a303f23f0c2b68f3f09fa34642118d8a9237077c5be482d859e260a3e8c03f10591eee3e887ba8bd306a42f449178066391a481c3db143524065598ab50cea29ba47ec39d0a1e39f247ccdcb1a451a66331869891df160434c48eb9b96391a004ccad0a5e1a840048cb691af3d0c7a284230c5d23367748f229197190431c85aa918f0f1c7ce48c183be30fa451c71d03b6154244ecabb157a19d453a487d8b3236b241bc27b04ee05523efc27704f604040a847d18fa228c43338a2e8fa319bc3358a468f77292c51986751491033632080cc83370a5414e819a8f6311c430c8d2e8eeb0e340168d7e8ee704cc7cd476d825a07ec3ea472b83b633322dbc56d0ad618542738ff08b6b00cc3208e9f0ace076c68e45b38b6e1d7c2f885b30b6a1caa2dbc7770462194c2db84348afb194441f857d0752143425f84331f211d9e1e183708eb311c43024755801e091466c47218c321f8c3fd4707899211c471846c799821c846d146938a5e361a18fc1e7063d19762648e648a43078462e44a9837e39ea07ec783028a11dc05d80fd0d8909c638d8e60811310cc1bf408583ce303c04284e703be076c5fb84ff09fa13dc6048f0118160f1c04484a9071e09c457e8d190b8e0f8c76c8e7f00a6404c66a8c9f182639ac0788d4b078212047f344a99822139c27f8c091e02302c01983690e1632b42548afd10be06fc5cf852b07c601642868f948953304411a803d074a1d545cf822f043623e2044c08509ce077c5fb84ff18123c0460581e3180e076c29a85971d3e0222138c38f15fa10dc76c40899a4a3032042c1e303be076c0448c0d180e02142548c0a810b0f8c5fb86e3181a021431b8c130c5a09c457e85210cba1a4c11a81bf1b66377413c81b3035233e40a64693982208d45cf822f0d25148657e86e3182208d413e82770a423fbc5cf822f0436075c0df88ca8a4309dc13e81d7102109c637182710e0e09dc3638c11046a2e7c117821b11fa33e44808521074a23e2383cc13182208d4116865d1cea2e7c349c21b0ca2240a042c0850952302c1e386e30ade304429686ff18120d7c7e78dc889533c846e4442f885e26644cd866d132d10be21789c10ce226ba217c66f0cf226c2044c42f046a0d7c0198bf7180e3e8c296853518221c1c57e869317b212a408b8088895319047d183bb07a23e6c258841d023212a41c684d118151a4e32085691f460f440988fbb1dca1a4c1348d8e8d270c3c0cb830d0d260a743b34707980e19042b48fa30a722fdc11a803d0e0e04c47dd87590b7e09a472b830f061a0734349876785620d6a3acc64107a2363c772470797b204646038fa30a6a3044296803306be02260448af08d8f01347f7442f97ee301c2178c0882cf0e3402581670d8e382a37fc3931a191bbe1ef821b0ca215f2373cfef02a11b8e1e38cb88a230174288838287e320341f846ad89ce33fa347c47110e218642658d910e911a1e029839d196910be677842f1f45189e29a85991e71188e0de8bfe8c0b021c7c944a5894a3b522fec2a10bed17ee19588208bd70ccc43e45e986663d4a2efc5d505b6098a2e9c3010bb903a62ef8ea481b303a46fe405181b201420d5c1ab0305173e815825f0ad9160e1c88da48aeb10748034547826639522a1c3e31ff5149e286874e8a3711c42648734897b32b43c1445788ae114434f44b98f763a32246c115026d122e1e48932877f09146d9407d94ee0efc03e44878eb21fc2230c9e7103a19ac33a867715750efe4a9896e86d70e6436b432187261b5a18fc52f0a8e1d0c3a68cad0d8232dc000809486370f2410042d384360f843734257871a39e20e0c9d713ba0b3c4f441b58cea31ca0d6c3db1fad04361e2810c834b3d243ef414d91b6235c28a88d4821b0e9406ac4d1080502be48782c31241029619080d50349026e1c6848c80fb29b433a8aac80db133c6124051940a0e7403680a500a2064c0c4807c80df27d460c4051853201bc0288347106d01c6019870706d50146028806f014a1184038806d05e20bcc17382f51542026c194832b015e006408687b5095e110c25b40af8326285204dc299015e01bc17982f1014a2a84028806d0326118403884e705ce0bd41ad809b1faa00647278efb071211641d184af063a12f45b4803306d21c3c38f8c2f1bf22ea204dc7b5095e11643134051853201bc052806d0326118403882f305ce026c2218459015e01f4727814d00a2095c4b641a39146121c4504143935a2b1c4dd40fb935e25e4293899c81370a640378461035a0bcc04d806f014a0584230805f00e206b417882f305ea03ea057c075015e0d6a07dc8a3113e22e429288b71162228411b81a30ce60702052c06d053233c2038c06d1d56115403782f105e60bd40a180fb019a0a640a180fb00de0bc417a8f3f05e601c407b88c5014a0b9c3da87d1022103ee14c806f05e60bc4038814301ee231405281b50f6a1f4407d429193ee123c50840fb88ba01b42f4806f05e60b9c088847f090235e407d41b58532050c03680f70bd220ec0da8502823304645ec41b580da11740d684db134d068633388de82870a640a18449077e))) (q (ReplayFast.packedGroup 6 0x2ea401c838b149a1c5438786c10e3e277c6d18c18975333fc5b44b9d984e30545b2852b9e42348a23bc08f079a2ea46894035806a215a138cc0b07d211dc1388bdb1baa2e745d0803909e20e2c0dd852b0a1a22fa65cc39d0ee12f6e13889f787b627da45fc39d1cf909c623b8271117e20ec5d248bf917e2e92138c27110763022138c27108ed22fe29a83d5011621145d48d1c84e300ec1388bdb022e38246758bd91a3a32e4616427199d62f6468e8c27117e00141384d1d8a6a0f54045884500760fa402983970ee2144421c8be099d714d41ea808b108a30245d4cd5f100511de5d48fd308ee33ac68e8033173a2f6452687150d82348c39e8ba10c4e2e8a68ec477169133ae23b8d1c997b0f4429a8cbc88ef11dc5af4cbd8c8232f2368c1df120511de5d48fd317b2266c23b86d09753347c6758b9d19fe2ea268fcceb1a3b31ec5e04d0183620e1a675c3db19d6340470d8bfc9a0333ac680902d16b934066758cff807233f61c58cfb9c0a2932675cc0918f7014c1ce8771079a20e42218888941331ec241841515911cc642b8731141132f601983db071632f477b8ef882e711c40b94ccf95920a0a666c3db0cb932f60198e2099770e2c1ed8a118066284265cc3db099a00147034cb78d761c3c526480d899211c44068e608e530e5c44488530a221ca2657c13d10321e1a4d9ca571fd6139c0ed89b2834f069c0e84c9f84063c6264bc6030bb903461e8847d02dd002e21082610016034201accbb00691b0e36187829917081c74f420984123faa53ac4cb172d27e64fc8a7495033c5463b4a7f8f7608f453f8d65150131ee24184e30832008a63bd029090616fc2844017802e03c44128dac98a340a41e04959827e227c4ac88a48c8f406c2c744b58c0612d43234c1f811e357c1e047cb89ae1f2a53dca7b18b92fbe6358f6d182d2f8627180230832030a5bbcb21037e06f4628450b837e142a48dcb8912362dda5c7cdc9164527b626989ec96af2d5c58d4b7387a214d47f583ed203205ba5accc7b1d3d2d5e0f18b1c967739dc62e4af18566184a56bc42506e52b466e08cd8959b04643e04acb80d22f1a563c3d11de92b161018fa2955b080c5564abf9a1a11446774a5787a2165452b4abb8026387a556c5951c81230601888c0954f20ec79b8aee954b04ac6244aa383d22efa50dc53514352a866f08f1e892318543978490952b084c478475d88e213243ae8e60952701d45e24a8b825231ba544c3d30e0114ee29d842a950f2ecc7858bce94ef09dc1354a7580760f547678a6d8272027a534cce11905299e0348ae48a93187c7c5854894cb0cdc6c04a638b161a5a52bc53519f929563358960895736642554a518c82081c6c98133004a3eca462c1fb025a2312526c38b19f52926019838b187d291e2cc81fd0c5a36b2521c603090528e619b89c6946f079c6024a33899230e2517c0bf1cd128a64bb81149443367469c4a1b841215aa508c4f11df1283610d8dae9417108401b838b10d9282621084928e4b1c946d146ad89de06ec3564a059cde0fb46b7804d007634040598ce102a209ec06e8fe093f334041ea816f020634b215ec6110579125623884c9092927de70d8bf693eb1064734416383da07ac5b1406789922da2006c02b0e3a1c6c38f86f90d660da41b3806702c6003208dc11b01f927ce2668bae93df00ac31049ed8c7212ba4f4c4c91b85279e0e988d890d3165479b4775837a1dd2428c33d04851ad635a8da2833f04ac0cf46ad8a9a000c16d8242896b16fc241446b88da204c23543bb8c6a0f4475481db1ce212d41dd86ac828b21a44284121828a0f7c0908cae93bf021470649dd811e120440448138bce204a4ebced91cfe27cc1d08eed08862c4a4e7c38b1ee9258e335866f12c50b3e16782cd1171247648e88b5059a24324e6c27d0a22198a4e3c8212046197a4a8cf5912a1271620e876693830f0c1cf8dea91df23bc34f452780b236cc1f582150a4e0e1a465c8cb1cbd0dfe1f183c307260e047ff837e937b0e64716452183d6148204dc02d013526ee0d4858e937304b45ed41d983b21642300c6010bb233aa4dbc1e5181d26d66eb8b84936700cc6ab49b184f638da4d7c2930be126ae5b4861f16c51dce1038772840b0f5410249a580a628324d1c3c71979268616f8a5691fb00cc1b447d187d223f2312c5d90c490e861d087d08a230fa428844df8732137a4cfc3cb200911d61ee847486df179c1b7403583ba00d24cec1130f69266e0a28bd893330c9414a82e706a9265e0188902932317643008642864f0c9c7bc498b96fa282c634407397be01ca345cc1f067a30522efc2870bbd0946128829d013a164a036c06d184d05b614e868a8017002c0b649838bc2140a310c1bd071e1882386c27b0e1926065ab811d172913761d884dc92ff0f2c2148e2692f7014c1ce8d3c92f319646c04977818239a24bac64b027e22d24b9c71d12df0f5c798496d801e004c21b841b076a0e024adc49b094e34e23f1cc7303c6319a2f4c1bf11b1125e13e86570a250b4e71c888b083a139c3f184968003079c169821b0002333a151c2a30bd1094614e82510d09192e79e895b02522da2303c6070c95256e79e8b62809f023c0278f5c8d570ca419380b48d170c9c123835a8c4b1a2c2fe42638c4a1aac13149598302) (q (ReplayFast.packedGroup 6 0x2fd40de8e83191a3fa435f86eb10a2082464a41218242146a0a3ca010cd6280a090c0d106da2c842da80d10242074c1b68b7708621b641b68c7f119214d41f4878b1a2611bc3c6803106da14fc2b980950d6e32b446c85950ab6157c46a88dd09d631843f4881f062a2f0c64086051d7e085c30b833f0a66051c13a443182420db436c85e308611b660ef8c608bc704841b68c6100b20fa46a845b586da109c63a412186da04845bf451b86da2dfa090c36d01a20484590449f872a146a090c36d084e00c41f4849f03b607a463585b50a6a31d41e68cdf183e2fb463f8bc3009604822dac59907d208943b48d81066e3c3443e83cd18e9127e1b684271d0631d42cc849f0712146c39d813d0c9622d228dc3cd07d214d40478c1f1a26159c1ba8371001e178c1c1850f1a15127e01880950d761acc0de8df1174d109e1b68b7f084e10c6068836d1641109e213836d142e1c543608d2318c1109e1b68e830aaa2f0a1b6c49f16e2127c0688b0f093e146c7e983e901a214d421381d3086216d428581db07220f5c1fa871d0e361ae4656881b022e1b645028fa30e5606fc73b878b11a20db45db472b97ca1e0c5d946d983c6047c5f245b58722009c7e983d102de16d42ca850b03b61b6432088cd188916d61e8816f08f211ec2b985b50de63f8c0ed8b5918a916d61e8853517b510c6068851b093e109c0e983911fa614d421885b50b2a142c0ed872b0c8232f42a8897317751cae50281e3188116d61c883d10b6a28142f48be51766047c4cb872b1a6110c61c880270a6a10c42ca873d0a16076c7948fa28e7b009c7e9850b0db31f8c1eb84cd0d6b046478e450b8722009c7f14431811a0fa41e885350b6a286c27388fd0e2a1b0470681db0ada2dcc2878d06884f0fa41e885350b32189c35a86d903b63fac43e8cdf0c7618ac7de84f50de6142c4178427003a0044218841b06f605ac75046d987d214d42cc8e830fe21adc35c8cad0e3a1b6439e876b042a163c287850b0022138239ec39112de21a45dd46d98d6a3a0c7e98bb70f062fa235ace830c4e16641c88fd307d20f4429a83610d6a076c43e8cdf0c76139c28488fd1a62136c385858f195a08543b58b9b023e2ed235ace830c4e0e447e987f1132e1ae45cd8bb50e3a047c4d9896f177514ae19e84cd0fdd142e1f483d10a6a34a468484fb105d127e24f86d90062146c24f80d10a161cf4460838b0d6a190458f852b07ae3f4c04a86b90e3a246c2ca83f7099a2be43788aee92370f4429a856709f613d43d2c82f0f4a1df235acfd30d6923061f4850b0a363f4c1c48e2d0f8b016421c83ec8edf156c4bf473d8a363f4c24f80d10c4e3a0c35acfb10062025435b8ae515ea0014579450b893e0344285803107ae30fc295c1df1635142e28580310a363f4c24f80d10c4e14ac7d883d70b32189c7e980950f8a1adc26686b50e7a2a9c57a80048e7b21a457c46b595d22bdc71a8b328a57189c0188cbb149a2b7c57387150d821cf2285c51b1fa6127c1e880d102de3a0c23d84790a560f5c4608b2b0de6295c63384cd1599127e1c8849f0ef2146c35a83d71fa600ac0de850b10d2246c4b7871f0d661dba48dcb511ff22d6a285cb4f1ff22d5224fc7790d6a142c28d83d102de11e423d8e83011a0fa429a81db12361bcc4668d07093e143c711801509c9142e28d83d102de11ec23c8b3b01a21ad43bc8e830a16074c5c487bf172625bc508c7230dd63d2411f47bf8b2a236235ac51b01a2284465f81d307220f5c1f483d10a6a1efc0de8c8f0d6a1e2c0ed8eff0782190476188cd179532fe28d8a1107220f5c1e8816f0f7e1ad464781db1dfe19044668c5e991f00ac61f4bdb8ace190450dc3d114352cee379897e94233a0c1c886271d860f5c0158aa3187d146e068851b161e146c624851b197e2dc24f4c39113d1281659d8bb493f30e34681499780960e340138d1b1fba212228dc0d10a362c8c76189f90f7e0f5c35a81bd0722146c068899703a6281464749978a363a0c5e247bf872214ae1eb8a108a3727e40688ceb0a3614ac58d46d180621b4228dcceb13f200c41f480d10a6a16645ed84c919fa2c7c1e6899703b615ac6d68c1f0c2a1efc28d4bdb99d62f6c0688ae499d727e465fc391196f0f5c4f44bdb93f203445ed8e831b6608543f48b1a97b706f41c889f901a23a0c0e98a05072236cc10a87e91a06317a4fcc9f917012ea621984be973b136446949f993f2034436c8391037a3a0c0e98cff140a2df24f8c05907d21b5c4f88a638b0a3362502c39511a127e636c83910db2368c38f86b3005606f43b7cdf116951cee1e681fd148e337c37984f509f610944b684308db3034456a46b58722230223bccbf07221ad2138c4f11a490346605827100ea034450289f881a3034413884770db22d74373c08507ae292236cc881188911de03a8c4081a309c46b68b9d0db200c423b80d087db1b9c05840d1973a1b6413880d1009a01d41f68535073a39f43b8851108722f641c58f5b0e2a1c3c360871f0e7a25bc62e8c670b2a18dc39d828302a20d342fa8a630edd2e7636c8271173a3d243f44b9d80ea220462f47f5883a203236cc0d104e21de436c8b6510762da236cc04d07da1fd4440814116aa0f5c264839d0db21dc223bccb71a45034613880d107da14d423b8075173a) (ReplayFast.packedGroup 6 0x1d7c118843482cf16641118d81065609620a6c4c9184103461f4859901a2088c53240d19e22016c3b840359a96055c2b4403189e200d2015c4f10e6100566058bf7006200542a3814d0062005406881670056074c58e81bb093e23642ca833f037607743bc852b16710536018801501a2059c58d802b806200542a380d1006200540b381d3029a0e440de80310a6a00541a181670056127c16c816b052231a446c8595091237c435784bd17d512262958bd485b30e440de802b05b2122224fc0311fa20052244cbcb17e60f6c51142d9805618845de414d872200c400a8fd10062005402c80d102ce074c1f481bd02d6317c14885e919b22324468855b0b0a0534225838685230774634416b805613c4793416781160f5469483e90a6a16640ff887d1fd6341c2879018802b00c40b5801501a20b640b38b1715c60f6c767804314162c520b3c2d9002a00c40b58e0901a2059c767802500860a446298bb904ae3162148c39109120a44387871f139e0fd41ed8bba89130a441c88cf685b300540688afb002a0b645fe44778c7a15ba16cc03102d6382426c80151d0603440e98bf9037e0b62226c6670efd0b6670482d911a510fe30882ba886300b425442d9899e300a0b5c16b002a0344587416b886200c44378015189200c40ff844d01a2074c0ed8431002a0e4421f82d91cc206fc391871b0dd632b40b5878317c505ae3df816a889b00c421884c903fe0e4421f81bf03b628443fb443f98ba04a4213c707083a109a218c01518920054622836d872200b42648f248523313c5db8029805212a20b5cbb3176a2eec0df8850802b034401880151c120a445a1816b0f920db459b416b81a200c400a829106da05aa148c031002a0a441b6c0431d9d0a461488779184d0a461488c0882cf022c1ea8d2907d2382410385350b32291c66f887d203218f428785091a16171c021841102ce0df471c433f87162c7a00ac03107aa0cfc00a804314d90cfe018801505b30b6424f417186623ac415d401581a200540b8431580b21b5c222838682e32c1c0b5ccff160505761c58b2a828f04e405140158062057416c801480bb051c4f0401581a200c41ea833f002a05ac0ae80430a6a022c69483e903a601741f481670c160e542c689330ee206c406c8be080bb0174323837d037a3f620b5c03102ba0b64018808b07aa34a400a80590086059c1f4860b0a6a24cc2718be101b20e54716416787d228220aec03107aa14d400a808b1a522a041f481670b2a12d42b780d1067e074c0ae816a82cf034419f816682d322944598169113d059e0e98170802b0054018816705b321bc2ad888285230e340158cfa82cf034419f801503a616540b3816b89b20d640de84e513c21a2c616416780560e34794838d0062022c1ea8d29002a165426c833f06b203440e984810056057479185dd19f62cbc0b384f113c627644fd82d71f5d059e26c89d313a209847d7415d83b610c200ac031067e127c29a83d501a2057400a84e703a60a440b5803101160f54694801509ce0cfc24f815d022e034468584db02ce1594051416787aa0fa429a81d30ada076c3ba8647037a2b242888445087e059a0b5c0d1067e00c41ea8535002a074c273849f02ba05ac148c5e10bce15b40ed8775037a0a44613416b80620164068833f01160f5469483e90a6a00540e984e7093e057408b8d0b09b6396c6fd816b0b1e163421f844d088a10e44e3844b1aaa09cc15486810ada076c3ba81bd02cf12246134015893e057429a803117ba045c04583d51a520cfc06880150c62179426c835903a606f44f289fd13b60b647d7415d87d214d4018808b07aa34a4240833f01a205742b58f3f09ce178430a87e703a6342c26d816b0b1e163410a86010d0211dc1b683150eea059c5e881dd179911de02c8e5b044e37ec2268439050609cc154415d867e03440ae882502e306f446c415d82e200c429a808b07aa34a419f80d117ba057468586310bca076c0e984d9086211dc272c06d185911de48588d302d2251a218c4f10ee905761f4850f09ca057432341718062022c1ea8d29067e034429a843102e2159400a85e503a6287200acd0b0a1e139400a809e82e300c404583d51a5210c40ed8535067e03445ee882502e22cbc4be4171872205c2218c1030ec905c6273802b1b461c7436d81bd02e211da19fc03101a20cfc693808b07d214d42cc83d503fe34a479f86030ad610c463b808b07aa34a41f4859903fe3cfc30184830822109a218c11707aa15ac2378c1f163e00e458384c9071616da19fc0311a4e045c018808b07aa34a41f485350b3207fc79f86030ad617847418615067e0db424184111502109e1ca8e3886db14d460f8d0b09b6163c10a836d07b63f7a1b6cbd307221b1c24a433f81160fa429a859907aa07fc6948f3f0c0615ac1b08c7707aa14d42cc81ff0ad6139c015838d06d21c2c656808b07d234a479f85e11d06342c26d858f042a0c543b58bc4862b00ac1c683690e22330430a849484eb0cdc67a403180620db462342099a1634a2090c8e311ca0b0c47340318a3604841b680d10062189c5bb81d30b6a1e2c13a877c80630db40908fd304122fb463581e90062047c04c86b7000a2f0a104c12104120f440b7827588f211ec59d420986da31ac0f4803102423f4c21380d1166a))))) (q (q (q (ReplayFast.packedGroup 6 0x14d41e683d502b6042c1c4825d06960d3c2fe84d9059e07d40b587b502860b0a167c2cf15923d4c23342cf87d2039c1bd8fa883eb04dc1748f2c821714441f48015006a080c0a681f501a3016c6b98282806b00546708034809f28cc6194035802a0fa401a804f01a200f41678975002a155c2ad859506b225ec795810a859f014c425844f073a0e020d5c053007a008c4fa8d2881e73a642b840d981e6014c01e807f0ee205e406c8f54827b00f41a987fd1e5d042e2ca85b7059d034600a804f09fa00d40ad89750b2a156c2ac8557021204f440c80d10bb6328432286f51a520af41a18c5d18e6068c45c88b70b0e042a068c04f12ea155c2ad859501a203a40d540d19032013c4ba85570ab2156c2ca80350a7e1bd469482bd01a2317445488a1047a0c4c74c889e85af1e3c602878b046e1e420dace990f4d06ae40c81ab117222a40da88b685870b64271429989c60cec16c427f92120b8c49c426f88ae3e02104c92714aa257a0bbc90d018e225a0b8c0131ea1055e2f7829d09c9048622887708213023c104410587d202c47f7856c809f041400a86c7006a013c0848121027e014c0b8826f0b7e055c07486f5007a0fa454e817700460a6440c80c31fce228413f83870b6a0d542c085e4853305dc029817102ae3c8c07486f51fda16dc14c899906520442090c121002904260278105002a00f43638035021206740c1813f05850b3e2f28330858716dc1ac83f305ad060e029839d00f6113c4d2410b8cce22ea084c13f0d8e041402786f50ac216dc694855f07d2014c00a803d006a04240c1810b06b20a662f287108217106409d8a8f0b76120c325810b059d013e0828053002a013c0b88157024215a20b8c03d039a0a6403c412180a600f40c08a14809f041400a803d009e0674010813f0ad2367469c86d8809f0414363803502120d6409f86d9002a05d40e681b9007a0fa429a804f02e2192c26c89591152229c16186008213005454e81058d8e042401a86f507d225d42ae86030bba34a42af86150a4632842178117027a041409086ae8e6322a445b866f117510be36380350a46328408489750abe1bd41f4855d0c06177416b85ef1a52208438a83f38c96136421742d798e60fcc45488a505ae2282383c707124d1cae16b890c899f133c635470792ba19bc4b0433198e616d44738f3b11e9042609f8707006a1b1c291871519421bd400a853f0e221794198810910320c4a388cc7307e61c4445488b903020b6c45241098e2a17bc65083e9002a042408883af1e46271c0c085e5015e31ca38ac7cf1592112c288471198e60fcc0d5c8a911720b7c45041098bde26c41f480150a6a04247918113002600840ce8297132a09bc66e81a90b763dca084c5ef19420fa42b081811a5202bc08489c718e606ac3e785e48e0f14d429183e9006a17bc2728297054a09e43638ca10e0e02bc198859114e608ac1f9805901621edc08088b48e0f31cc33ac95f12ba19d44934523806a1b1c1f480150a4625d2167c8b1114e22941678fae8deb023c657452386b2192c09f88a9113e22cc3c382b70dea22e416d88a501d2148a37ac55f0aba325c0cb42b798ba06fc580417182e2183415b893305051b6e0298015007a285236cc8191169048629281208d8f16544ba40c580260312357cc6b0eba31b2244c48918d51a061fc8c6a8c63105420884668c433f9c011461787d20ccc7a7461198ea31fc68182908c0b0cec59e8c948c033ebc4d645e999421e3c37a85b48bcb3c0c4b18ff51251068646e81a111b50c4e45388b711720c4c45445e3870e11141c145e1903a26a44ff45b787d2160445f45b58fc62e1a2c7c89d062e2ae43358a708a47148c45b458d89b22e74492823d11d915b61f48db30166161478945339f323c0a295c92511f608e447645258a4a0b2c70e4525920a0b5c489451b8bde254446c42c9926608ac2c840af920e02bc16482db120913ae7cc896089cb26c427281d686670cdc199859089cb328c4dd44e3972e326c6928c94899f04940948b94849f0a441278c9309963252127cd311a4a093a01ac13f006912f66128d3116cd0a4653a8b94806b0a4401a416787d2059a148c01503f2166425e82910ad112f60ab86a71c7905ae685810e806b192c01a816b18d5127e0c4825c89130e441c58b32881b016c1c485111a8a1dc20cac01f03290d0e4c68989105a261201ac035103204f41a14167802a07e40b343f3824a04a45cc4365858a09721a1c599116903460688a19134229741658a60867f08c448082d985b234c465b8c9886770e441c58b3885b32e4c5cc8add005a3b8a162c1c900b6062a118c4cd099232646988b98817b16640fc8013004202f40608195033a39a40e481c3043e25e201ac599002a04fc01a829103f215a411881570392343a148c1f909fa0624322825c846328842b44035827e192c01a816b87d200540fc88a102ce229417182cb11721ffc453414d8b32088c0a640d787ae1c1c1f9871d0df20d9461340d186760b1450c4035811e3a0c00a81f90b32035c5808053039604fc068897b1e560a64687803481a3005401e81cb03f2056c7358197032a13f40108d0b021e20dc1ce80d0829b3604195825481af05341c8864b027e22ac45884d9088a114422d845d0cca22bc45688b70a4a223c20689af01ae) (q (ReplayFast.packedGroup 6 0x5401a820300a2380426c8015006a034c00a803500e6014405f8017040638041f4806d00b21c341f6406d802a00d410180511c02005c05f814f017a01b469485fb0f6a12ea05ec051017e04da036c7a100da1e1a039c017002a00d4028815b0b32334451384fd05f60424695824e802f005401a820300a2380426c801680b703c432481b4802f014402d80bf002a00d41018e0107d214d400b8c6700e615ac2b7863d0c5a02f40718483082a2b243188ce3032e204418083871a5616140a181a281c714d400a82030ade38044228011003e022c0ce814306021e1a039c035002a01cc069c0411d9d01ce00a80350406014405f80171c0213fc30284e700e502fe00a80350406056c29a808f1a5211fc2408d0b1cd211da00bc05b002a00d410180511c020fa429a80170ad615bc31e862d017a02fc6948483082a2b243188ce310220e1c2c080c5902a3e647f9867912c902fe008801f02ca06642f78cf4802f016c00a80350406014470083e90a6a139c27f80bf018a18b42ab80171cd234a420c901901a6016430b8d4b057e0c1467081d881af132c61740d38aae0054101853501a633e413b8f0d0591034e3838cf50b1617bc085879d129102fe00a805b006a080c0288e01018a18b42ab8e69002e34a420a8411071202fc7408464818b005467081370f6a22e445886771151016e00a80350406014470084d9002a338400a815b00a2334427e8109006a080c700805b01a6050c2cc8015018a3342069c01500a2334427380350406380469b829900b600542cc805119a200d4062ca471cd21bec69484190b320054101816706c902fe1c4846280b700542cc805119a200d41018e011d320972028c015006a080c1f4853500a218b42b1855d0c6e016c17a8ce5032e24cc2c8829d048e075a02dc015006a080c028863d0ac618dc05e855d00b633d40b3851a80b70fa429a80510aba00d42b1862d0c7a0ebc00a820302b624cc02d85c7017e10dc06989b10bde26546dc838108a2031420d40d3875e343c40887af083502fe00a80350406014431e85630c6e02f42ae8707024102f6142813b032d016e29a80510aba0fa42c88933006a18dc2b1862d0c7a0ebc00a815b0ae63ccc1118cf900b60a0c2e380d3087602fc1c0841b08a21c1c02789251296253c4a1828f063216ca036c06d02322602036c4cd0285014600a803500a2166406b826500da1a1429a80510b32005401a80d700da0b9c1798595050a09942ac83d5075e080c1f480bd1a1e044c3da8e2a80db01442ca80d7006a005413282690ab216641e683d50406056c1f481610a7e038c2c38581047605340c385ef03ae10344ab82d51fce03e403684d902ad01b6036804e82af23ec49288ed055624620a6c3e9102206dc1c38439086e0a0c32c85c681c701442ca84d900a2005401a82030a6a0fa42cc80d704ca02f42ca828501c6319c027858c82871474080c11916b5038e3dd858f08c21e7453f823d062e19cc54140d780a215642cc8595002a00d410181970bde035c14e835a81af01442ca84d90a6a0fa40288599002a156401a8203032e1654183823b017a09e418787150bde36e41ea81370a663c3c6338d43009e14aa05ec5ef1362075c65181a90b2501b6266861080a30ebc1d98015006a080c0ad83e90a6a15a427e80bd04ca05fc0c9806d05ce0c9c028805b0046035c071814306b5038e1f4834f0bfa136467285c306de119c0718ded1f51035e29a89330c2628bc141406d802a00d41018569017a064c0bf818904ca139c1f48535079a0f541d783b301ae04040a1823b050a0c2c08b813700da10341998659145101b626c833f058601b448041438caa195c734805b004602fc20b8cce8217236413788f082030fa449985910bd6040434d869708b6111c0688381065a0064246830a82030a145398c6709c628cc2c640d7802a00d41018569093e02f2039c2c300e614744a98d2516b502f600a8035040615a427383e90a6a0f341ea83b3058202f406b81570bde1394187830704f20a9408b81010c1a1f7c09b876512ee191c115818b06fa042c45e8939124636c449b410b821623c4493823911fd042e1e6810b07220572080c6970299035e00a83d5017a00d4101856909fa139c1f48535079a0ebc0ad817102020c9c0a1816b069a19542068e6903ea10dc4ab841b0b16107422c8177097a035c478806f11b209be11b88fe83eb0fa4747416b89ce13641ad823b061a045c0fa88371b6625242c586d7071205aa036c06d1a620a420a1c53507d2040419383d5002a00d410181710ad20ebc4998143069a0a0c15480d10872114413742a9869a0a0c02d820302e215a434a8ddf087209be20d8e690c260ad4174824f8f6a22d20a1c4d902850486027894882030f5405e8015006a080c0b8856907d214d41d7830f060e04dc1588101056a1d9473482c90476093c02d826f086e048420d426f84de3442127c7db0d060aa421b8455083508c64ae89610cce257a0ecc117129205ae118824e829b29cc14c410b965a0e3c64640bd802a00d4101856907d214d41ea83b3021607240b382c50386016c05e80bf01c204dc73480b1061a0c3c30681d88217005401a82030ad20f3408588750b8609741a784d919ca050e4a4804f12c219a44af410b802a00d4101817107d205342b484fd09ce) (ReplayFast.packedGroup 6 0x36602816b07a2199400680ed03fe1c042a38d630146003c097807507d636cc3b283ed043a38bc13d81d504b903b60bb800d02fe031e00a8b84801b031c0b583d10cca005408f81ff0b9e00342668651156e221c0ff8a451baa0d7c066813303022b8401b838d12de2a6c38e871b08b6117422884450df211d4567896b15522aac1b485cd09d203b420f85b90869060626683d707ee1944391871b0e321bdc0ad8dd1137e04bc5ec413387ae2e8c580802d071a363404d886d1336032409789be801b37541e884cd175a0034585411f82ee2d7a063c0c7182903366458133040e366406640c7802a30ac0bf801502ee05ac61583d10cca2df40ff85cf03fe375432883d1099a2e94581811f17b204bc7d587d91b4226fc68b884f1b2a20dc1978cf102aa297c06d80c712d500361c6835f010e012c6c68e19133600340978da1180105e61f580590ca20f5c266817882ff19441eb84cd00b20fac1fb81798e36059473186f7042a14343b484c5070d05de0b58171181219441e883d7099a199400a83f70e3a1ae470681db0b9e25820b8c015182105be35c8dc4817f2adc6ba825f017e24020b5c66509b2059e266894882cb0fac02c84cd07ba1944391871b1cc61d5c37b850d107e0e1c1d48ba882bb173c522415b85ca0b7433e415782521d720a9cfdb07ed0536016838d084221b20a1c38d0f8d04f655b8d7514dd048613089310dba000a08fc7830d9a3742085c9e514f2284a084c4b5078104160828987143e0b345124105820a0b841688a58820b264c165898e820329043378a2c81f329ac54b866f153503ce478872b124d03c678d838681b32a5c54d86671531034e21f8801057102fe330865b04ee16ec2fb40bd83d22a92057c3eb0629027626b89a280e70f742be4009810e0022036c3e309bd00e601c8dfe80b70e2c80640358502210200fca3d145619ac51d40178c16171c20a841108d1005601a801700da005431a864106b10056036803500b6014c00b83e9002a14d400f85951fd60c9c101813c803f0fa402d8015007a005c0ad85350ae60d641608203158a3a7c27e80f3105e1df400f8e950f521e9c1ad8685064a1eac226879480db01cc1de808b00da03c400b40738a6a00541f4815b002e3f4c02d806d07a2341c42283d108f611e47348205007a2a3c09a8f4280db00d41f4805b002a00f400b8fd307a212140ad85350ae60b041018ac50c82380474f84fd01e620bc3be816f029e1e5c3c787a70f520bb432485cb18ce1cdc3dc85870f55016e00a801702b601b400a801700b602bc1f4853506b2080c74f80bd0a6a02bc1ac8ac509fa080c74f815b105e01cc3be809d05ad02f638685ef053a328c12840af87a20fa429a859903f2189c66883271fd613f41ab81c900e5016e00b801502b6016c036c59514ae13f43d2405b802e3f4c1e8801502b60fa429a805b1a0e0d043c4899b1d6d016e00a801700b6056c29a80bd040a03c4417847b07a2159c21580bf00da0164082406d802a005c02d80bd1fa6056c29a820501e220bc423806d057a11bc1e881db0a7e053c05780e9030204d47a184c701a6193c06c8bd9128a0c4a06ccc6b09120fe41eb871b0dee130c3e1899b0f8e2d32069c1350bca38ac6398945020102be00a8017006a016c05e8fd302b614d410280f1105e11ec21580bf108e172415e846f077a0f442b383e90a7e17b4057871518d63ebc2448d3f07ae1a0438d86f701b2034c32785811d0a12fa069c3e9067216142f180d281b30fa44e381f508b60362078cfd307a21df40b783410f122f64163882b023e04d43c340bd802a3f4c1e8815b09fa20bc3be816f06821e243d4879710560b6c16f8793031e1e3a02dc035002e121400a815b0a6a14fc1608203158a190427e882f0efa058405e87a90f2e016c0c487930baa0a1c1314035802e0f4400a803519a1036622584b681af243c44c80cb127d034e0578faf11a6242c4a78925129a0a240a940bf8be6099c2f6406d802a005c29a8ac507a2334452b815b07d215bc0368d070022007c04581990bde33d42f4407382b60a54417877d0022065201ac01509fa0f440ad83e90a6a289c3158d07105e39a4215801d1a21005e00a8035017e2ab400b82030582058429f84d9009e034c03980d703960d6c1888325065623b448c894f0bfe0ab437e86e503e602140f840d7955a080c29a81971a1e0a1435382e705e6081479181130f6a1a32069c017073a005401a80bf155a013c26c801701b2072c1f4805301e2080c0ad8e7d0ee2035c2b480d30b0a14ac63340f1802a005c01e8035040602fc55682850306067206bc63d0c5a3c6a069c5690b02163a05fc01502b6005c27e80bf021200d41018e0107d214d426c80d30bfa03640e581cd02f21c341ad832506560c9c2ab8053007a14d41ce8771086e39a430982af19b5013e02784cd01ad038e029839d0a223b6a069c015006a080c05f8e0109b2005c029803d01b206240bc8e9901a6038c0d5801d1d3a1e5c3d38679009d038e31682b3060d034e00a81c5039a0fa406940d98db6005a069c39d01a102fe00a8017006a02fc0298563075e0fa429a839d0a2203443b884371cd2196457840bf802e005413b827907660e7406c40bd8f1e1e5c3c5805b047a319a039c29d193d01b61428715032d014609b88b4802f))) (q (ReplayFast.packedGroup 6 0x346460f415782ae30420d1c6d700b202341e780431dd638e404f81b103461d920abce8302ad06660f7819884af0f5c2648eee82af055c60440bf87de02fc63942518f062d6a0abc157173e08e45af424f9d862d720cec391115506561e7808b072a222c71c81950bce0674433415782ae0474127415782ae2f643b6825704a2308a12bc76d07de005463782518252093e1c8842682af2f643b68157180d091e1f587c4828f07fc1ea8146847b06e47c3423987b627a2066c1f3019908c630f84f31aee08c438983a90a9508c66e68d76845706ec27786e88203132423881008347223401141998fca0ea40cc40018002068a111cf85187e0f645e7421384e63a8c13582950b761a62038c1e700e100261ed8e6108e2002438d420587b2197204ac1e700020252001c1e504c206ec2778002807313cc01c41f38b6200542d741f189de21c20e6c3db1e9505fe4ca830882bb0e0400d862081e713b4079400180021afa014c029183605740f98fd1005230640f9815d005207340f8806f072a38e420e888b09ce05fc60e81d58e8a075440641f3805231847a68c1483b3014c65c41d583b638fa0ced029101105760148b79039a05740148c67033a075431c84d303b20f2c214839509c225fc6a38833001e0ed41c1838110aa10e46f6869f069a03da0eac1d503e30e547688afe83ab305460c8aff00660e340ea419d805207340ec803f10762224037819c83b30f5c7be8c1483ab13b477141cd805231820aec02902ba073463081d5107630520eac1d516f21c9c1ca8833152907561eb8b8916561c9c7eb41cd982e2d8462e81cd1831055e30f815682bb00a40ae8c60839b1c9c23884c9033105767bf8b7880031d5c000402982ba00a20d1c1e71b05057603481a3178e302c0d1815d08622c920e4c02d04ad02a64cd80a882bb057460541c59bca3892014c0291811068e7a68c0a83171c2c42b418989da23520c3c5411d8900a60c3818b030e010c2708c0b0052061c1ca81671c721074445886110de24d44a48117104a115440688d9112e018459f4187830e20ec014818709c201140d14187830e302c01483d70311068e0e98df711b106265c18e651905061e605802902cf1324641410583ca1ab2014c02903160412080c88b06f210741c483f08053041402184e1020a00a40c38c0b03a60e544458e3910ce136c0c48167099227f408089a6830f0414014818682cf06fc0dd8b0e8053041402183cf1816059c10084e10051063e7bb85750a9100a61eb83951116139c0c783f70e3a1e640c48f77163a00a45df418f899206265e280291645059e0828fd1181604141e7818f07ae0fdc38d83cf031e0fac04583d703460e5426c888b1c721b5c71684f908822f9c286843302ce2acc2fc860305262ad42e585f10ebe1ddc61c86f708e23bbc0c484bf0646194a0c7c1a3009d04160c78105007e302c44484e1007e019c0ce418f8392079c0828053072e2224394818f1fee07120e4c1e7020a014c1cb8d3d10a6063c4788185038b110c40183ad0701041660581c5020a2b4a0e2cc0b038a0e5449a8391161907160f388f1072a24d40e28213020a07244bf84d313da18e4273811705ee3e043a08b0a83930f5c0da88f915f507161ca83d710660e440da81b7805e23aa0dac4c9160d06ae094880c834702341ca804506ea0dcc2808016833f014c209840f134a008a0cec94908aa2a3c1d68838833304ac661819e832b16fc282401787d6016471686d71bbe10f422184db002e11aa0c5c3cf1072200c437885303163fda0bfc3cf107210941cb88030086022c3e8817f0289064e2778a06831f20e41d6803f072e0ddc42988f12002062e0c2872883130f7437b8717098221747b14187872a060e4458e390dae060626d886682ff216402985e70ee205de4ee816b80a6110c7f3818b1625059e21e844312d105761c5839d1269054e1ca8db3023f25fc66b86d6820b0e5476840039eee1b8400140178c0610f434a8609002e0f02000c52f04360f8418f80010a3215e2079c03303ce3d7c72340bf82ce0054332816b04be02fc00683cd09b2190455f883b06b2074c38388d9050a057415b856501e50406229845b1c7102fe26680150202194405f800d0cca136441d8abf002a25843308d751d66339a080c11f07ae13340068665002a05ac0b384d90936129c2518abf133e05dc0bf810104da01944da810502a62e32080c00d002a04020bfc56512fd04061e689b5020105ae00a800d099a19944a484d902fe05ac33284cd129208c40bfc429079a0574223845b09f60dcc2fb800f04f233541c24177879a1c14312825d0aca057205fc665017d05ae6ba867482bb114c22d8370823f00341e68665002a07f42e7816b0c823ce46c2811f1e7e13ec2148231088e116c68c841b00262482080c6650202057209ec02d071a3be2099cdc50d721c74778411f87a219040fe8f391e7e12aa076c12d1ca9033626c804f1291003660584cd02e203b40064073a056196c30583c0801b05c4328811f001a13343328015019a04cc26c8547027a0cf45d1821b1fca2c041ce8e590e461c6c3ab86f700e504f611a835914fa3acc527821b173d04ce1ea8665027a2adc529833d0b9e086c1038ba2819b08d43328015174a086c52984d9019a0d643458a7d1d66293a076c1791cb1) (q (ReplayFast.packedGroup 6 0x228c0a1411b87de00541c6811b07ae0fd45b6817916dd046e1f7801516da3c2c2118b5c821f05e44b7410180223dc4607409f82ca369204dcb9f013601ac008810103fe0f4c09781ff071a043c04f8a511f761c3c263871f1c31043e1ed838d021e2b04528410f97b227bc08d8c428203026c008810f03ee0402087c06b01360f4c087812f80823684749811701fa2f62087c0110203407c4f78bfe813f0f4c23e812f1d26004c0878d39028212c42638d8c813701ac008838d07de2d7c7da801507ae026c5d6838d1f6a0f5c0168ef31de2139c38e87230d221ae438c81db1b8a3f042a8864113e62ebc5d1865102b5026e1f78015005a0e344cb81db1e0e0d9c1b484e71f82026c3bd809f1a75026e778871d013603240b74039837a07ac1308038817b320c00a8c8480d704c47418101002201ac1b68a69017a32120a6c05907d61d941f680e71a020392098c131029a01ac1f78015178d05360a9814d0021054e0988011178a0fbc00a802d07b6380c61a4131826200440a980831791054e0088131029b0e347838cf6826300440808131190633840a68bd71e162ee20a6c9ef189104c67b583db07b22f5a080c01102022d7a08fca17189904064fc8c0c817b3c2c624409f81921f02041c3d9029901ae7b88011980a020c58f8083013e004402184e116450046041809f017a3a0c5918ad515c23f341f7801516120fbc00a83e9072a13844bf800f002227ac3b883830872143c42a8d5b0262131c235806b01ee0a7c13b88ef1042031459440bd813e020c5918101017a2b8404683eb023d02f61e583ef072a10a44bf883309ce2b8436b8e2d1dda10e405e8cd509b621544f5876904f209f44e68d5b02a211f477287bd1a8e0d5c26385a904aa29cc0ed8b470e8a2d12080c083013e2c8c1ed810115aa0e54270842912fe0044012896d164a09ac27d84f50de6131c68a862b141e045c78e41018106027c5918ad502022c9a098c02f120607b457d41018d263f3458740bf80860f3c1ca8267040a222a041c083013e302402184e11819020e0418e83181202fc041809f181a0fbc00a839512fe20cc27381011756218c3f886bf0e960e9c7eb410182620e4408041318c7e06b2080c04b07de005431187dd109102fe041809f16fa3a0c05f8b8081073024041809f020104961408f56823f13841ca897f085225b427d8e5c8203054c60640bd872a047a041c09f010602f40808c1112fe139c1ca88330a7e14bc4028d88820302f405fcb49072a20cc12740bd978a2e0405e80bf03b614fc1f785a90722012c0138e791afa36ba05fc027190e240a05ec0bd1702009c1a7850b03b60e446f7823d1cf102f65c083d70722009c61f81ef1841020e1eb8083017a320c1e5842909c20e544bf8013001e25b45c180bf04c6131c08081170971040646b8843200502fe23e81311dca043c6ca832f02aa039c31784db070902f61eb83cd181a190421484e1072a25fc5638cef004a25b427d84f504d6095c26384d3093a045c78e8391126a153c05e8d7505d2184c37940bd8c8207f405e80bf04760c1a05fc92312720fe438d8cad127619ac1288b50817b3aac678823304a5020e05e8c8317060f5c270804501063f5a05ec3d7017e009c05e842909c20e544bf8cef12da09ac2638f1d1fae07ec4da812504c902f605f83d7072a3434013810107220fd461f871d017a353205fc3cd1702093421484e1072a25fc677896d09f613d4139826b09a604d412b8ce90aae247405f426b89ea13ec21483cd1b521bca12bc82f096509365c083cd08fa10a4270839512fe33bc6c5801309f609cc126825712b609ac2ad8ed084d70e44474827f16f5095e12b894884c7009c35a425f93363afa12bc5570f7909362668b6e83f7009c1ed8f1d024a09ba080cbd11d86315a04fc1011636027c0808c5e813f0404242809f033a0e5436b83ef002a36cc2c281fa82fb008c0be886e847307cc2c085f51d5d07ee01486650199068e2de86a8833b0e547bd415787221c943c1409f8202027c5bc8239177904060808c0902ae068c6048101033a3a0c0ab419d82020674585415782ae2b840d581fb0faa045c1ed84c907ee1c7439783951c7210745ba41ab872a38e420e81aa840b216428089dc82af2b5424281571cc1027e02183cf04be027a0d5c1ab160106761028ad482af1c7435c8b8e820330240ab8101033a068e1ca81a2833b30240ab8101033a098c1ca8e2d08661b5c135814109923964126825684c715cc242826d0f6a098c5b58167004e0f6478e4263872a38b421c86d707d60234131876484db132413683d91cc909b61ca8e2d086e0fac04683d909922dac1e681fd03620dc420e8cc707ee344c2b7871d08de1242135c50d0ed208543a7875704d50676242864b027e0672131c15104fa144c7e590291a2506761ca819c83630f3427d81b081a70aec30780d284bf045c136410184be098c080426d872a1fd471c410180860f3c4378cf303b6027c08b8101178d098e12f826d04c509be7618c4284db21bc0ed83951116139c6ae874b04d71c8c2c1426390de33cc0fb825c84bf097c5a48263072a14bc0438aa107221e6a134c64b027e22e2131cb83072a098a133c39515ad09961ec8bb515463f5a131cd0d049d097e1ec89e884bb3b0c625410187b213246dd81008363) (ReplayFast.packedGroup 6 0x26c029839700221dc405f80bd090a26ac325875c817f002404d8053072e00443b8883b16d202f604580bf013f222c0b58e38813700440048729004b002403a8b9f01363334012409b801201be41d8c0c80d710e40e380e2804b00947e28b5e802f005c5c0402986063a42012c0090746009477581cb0022005c01f8b8107d20764589857108921324325813f01f5009600483ef0022005401f8025079e0e8c3e88144804b0fbc00880151706005c5bd8b690c3e00943a48cc10c961252012cb5d02c620f200bc83b00110046004883b181a0f5c32e800916be0e5c4458ff71c710036029839710c9002603583d7002e0034008800900de024411a853f07de0e541f4809b07961384214897f1066003c012896d0ee20e0c47584390a1e21542638d5b08da12bc3de80f7026a0a7c11c86750051026e04d809e802f003400880bd046a01bc29f83ef099a005a05ec3d7013f00340088009036e01ba00bc5ad00510026063801715aa010c27080090137031c0da4009818e0f5c00480c901362c7405e80c280130e5400480c715da027c5754009818e01bc0068011164e002459140c9818e2c8a061c00d002208d4037853f10de2184105812d0329005e00b80c715a9005e00b8059079e010c046806f0a7e0e541338e2d0306222c21c80bf018605f2063c06b001a004411a806f0a7e0fbc0df8391072a3b4446885ad03e6074c2f789b10a2219940b0883303ea338c4ca87cf053a22544848937124638ec0658761125e175c21685df051624e41608607122902f61e78200802f0034008806f046a14fc1f783eb00b216b40458043079e0e541b983750052060c71686d71bbe10b421e801719ae33540ae80730ed209e47458ea709d5027e71c841d1116139c03784c903a9026e037800d00220fdc38e872f0f32063a041c061111d01be041806f1649020e03780bd01063f4404d4083817a01bc04d8fcd00de020c1f780151615020e0378083017a026c1f7800d002208d400a8ae1043608bc04f88ff0ede238205ec0c700de02f459180431d9e06aa063c06f018e407404d40c780de020c1f78015001a004411a80c90992031a064caeb15b22c5c6298edf1681031e006801115ca2b543688b0e817b01bc04d408380de2c941f78015001a0044041809a813f2b540ef8b0e8137003458f406f80d6027c02184e100d6027c04d806f018e2f1c0648573017e0fbc05e815717e10326037809b178e0e44025800d0022283464440c7813601bc12e8bc6813f0034008806f01362f1c73b8b8281370034008823500d60e5468681bf03a63f62037c06b00b2026c037800d00220fac11a83950dae144404f81d70f9e0a7453183ef00520e4407c858b19b1027e035809b001a00441ca8391037e27c204dc06f001a00441f782350b5a00a41eb84cd07ee05e46444083846a0672037c00d002208d403583ef002a0672035c00d1811016e11a81bf13cd003600681cd00b50036006809e80b7020c1f7805b046a0034533405b801a01ac037800d00b62c9a006c02d001a12a40168f65010600341f780c680b7016c04d823501060fbc03480c880b7026c02d811a81930324572411b813e0326006808307de3f947e480c7846a2b2a02dc21b00b5027e592808387de00540418b27013e020c6708f0b161d027e1f7801501062c9c064809f018e19041c580331b4a228c298409f813e03260418ad4813f0e2c041809e818f0e2c04d808315aa08d40198b570a61020e0638ce101060f5c1c683ef002a0fd438e86f9023d031e06480c70107046c6708083001a3f94097cf0b1761046e041800d1fca04c2041c38d1b4a00b41ec886d083a04f427380830192046c3b9812f04060502097c3d9027a139c041838d005a21b420e811b0ee62b1c0468361008e053208dc00d025e338408d8bf703ba301a097c38d1b4a00b41ec886d083a04f42738083019204bc0ed814182f22e1c31a8f231b15046e1ec83eb00b20e3408d8cd8826303245a5408381060fbc0b8408381063032063c3ef018d04be1c6800d07b236cc08dc1bf042a1fb2064c00d07de0054064812f0262046c1eb8690826300b41c68da51fca14c438e81db03c615443208bbe825f003404281a50019046e5e4838d07b637e40e4871b046e3e82064c0c90a7e0fbc4fc80bc81930e340068da50e3a1ae440d871f0d6600b41ec886d019220a2087c5511f7d027e6818b228137003457e406f9d062b92035cb1b001b01ac008802d001a0f5c7018c1a801b0fbc03580110136027c006806b00de004467083ef002a0f5c31a83d1005a0e341fa886d0e3610746568f3504be2a1a006c06b07de00541eb806f00220d8404f8b61001a18d41f78015005a0e341fa88a30445027e03583ef07ae01bc008802d071a027c6e384d30c6a36cc02c83eb07a200543de8100813f36cc10a83ef002a0e34633809f183904066b383ec801b0034633406f80d6318c1f7806b002201bc1c683d70389026e6338361002a00362d7800c80d70044035809b0202373c1e9808d1d0601641f58db30eca3fbc6a7821d021e07fc051815101ce327466a858909420f02087cdcf07d6353c74183d30e0200b41c68361204a091c60783690e261d5c2938c108203026c035801102020fbc00a8c11023604bc1c6810f182504be2d183d70c6a0e341dd84c71c4a)))) (q (q (ReplayFast.packedGroup 6 0x5a037c74302b901b60ab8d9b0a7a14ea028c59b1c8900e62fa846c8007000c58f804f000600e408d8051163209c459f40518072013c001811b00da13b402881ed07722c8a028cb1100a22c5a036c0030072026c08d804f00da07b427983b902e101b60b78b16809f392c04d4003813600e408d804f18f239fc286802f00da01c443c88c3182a026435f874b0dd61a94613902517f6000c0dd8097048614a4037854c80e301b476c83e907360244053859f1d8e3e2420483b108723e7c54784491186004c04081cf038e087c1998591047604543e1813712e101b673f839b07d2029c1e28ec710f239342bf814d02a9013e0278c0e80d73e5c1dc404f823600e404d804f09da39fc286806b00da07b41dc8da70d7e1d2c37586df0d4a306408280f30376334c121852900df0864376406d8d622ff2035ce7f07360fa41e28e4d0afe053408c8dc50d6e1b543848bd880a31084038404f87d23b641cd859f1d8e10247c483b1078a013c21c8f9f151e11240098081039e071c10f83330b2208ec08a8fa501220142027c39b1d8e0f141d8859f1f1210241f4835d1db2024427684391f3e2a3c22480130102073c0e3821f0666164411d811517be04dc4594039823600e40278b1f023600e4027806b15b62c641cc8fb706ba074c5988df71dad01ae276811b0072013c035806d07320f246f58afb1f6e2bfc5838b0d10ae1d1c0b3406d814e0e647db806d06ba13b40e9814f15f62bfc4cd815080d7046c01c8ad5009f1e7c5be879f16d61e7c73f850f1db20d741cd804f00d610dc5b08b5d03c213b42888b69084200c43478b6316de18a426b859b1f0234840c9406b9cfe0fa41cd80a7078a135472684d10afe16040a6814f16ba13b44cd89c913962d845b786690ce20502027c4ed07d20d7476c839b0b3e3b1c7c4840907620f1421c8f9f0892020443581cf038e087c19985910476045409b87b5116500e608d8039013e0d74027839d001a1444029803b0eb5013e06384ed02d60e7428887d102be00343d181d908720fa41ce8e7d0a221f44029803b00d6008c547807b1fce113c462806f0192013c32680c3155d05ae1ce85110fa2057c27687a303b2014c006803b1cde188208dc16b02ee026c08d8b1f164a2c6c0bc89170d7a330435b835f1646049c2108d25030e1d620bcc9170d7e1d2c0f383e9078a331429681570de22bca08dcc09013605dc0b58c0f180a079c3d68c0d03ce39fc1e28d330afe053408d417781362bf43cf8b5e82d7026c77e8b1f02ee05ac04d8efd02de2c220bbc09b1dfa05c62cf83e907323934591416f89da34920b5c16b1dfa394c56a416b8d0e00e2061c61b0c3e030a0b3c1e103e1059630c873482c730645838d7b1869056e60c8b0713be012c0ad415d8c3215120adc1bf104d00b60df802d0d8637c20abc08f08fa0f020aacbd90f861e120a9ca43078105460dd89c2829b023c813407780ee1a8a000cad300022c220a1c21b010a121a094c8591045002e094800a80b7017c02d414183c208aa054c3df015100d613c8034821f043c6d6413d8dc6005209aca5b002904ce6598014806f165c00a400b806e002a098c3cd183d01b61e9806c825f1a4c584411f87860f8c1c98b5308060dd40c08ec8812b30a404a8c1482372f644cd8784821f0f1c00a40fb87ca0052071c52f03ca20d2004c009099d037e0048bee8193002463540c7801230c2061c009193502fe0048c60817b002463f409f801231d204dc0091815019e0048bc28073002458240178012311a008c38f007100365bf8009801a02f405f800900ea00441f78067002a1b9c60e400d817e0f64006809b00210036004800d00ea3012006c0bf07b2003400b809b810a2922006c00d1742002405f80c70136027c1ce8033001a019c779813309ce3eb463280c2818f003404f809b174200241ce80bf0066019c2118f050185027e04f809b801a026a05fcb5f001235b405ec00d173d027e006812e802f005c006c3ef013e02f405f83db00ce00540068085149230aa04fc0bf0012014c1ce809f07de019c00a8c1c813f027c65a80088187019c0fc800903960fbc00a8eb50186065a05fc011071602fc05e801100660f6c61f8085180902fe05f8067013e07e400481cb07de02f4048839d002200cc00a8ef30266139c3258eb5032e3194061c507050a145a05fc067013e07e400481cb00a602f41ce8d3d002200cc1c58ef31cce019c087863b0c821f3205ec09f00ce33845af409f93ee0042033c067181d026e0068009182a01d45d2406f8b3a0d2424b869c80cf3d34008402583d610840948230802f00345e04011981200360048881173e0fbc0048011001a0f6c00a8017107630d40b38e64802f0044004839700a61dc404d8067013e019c008800907d21fac287809b00a60e5c3b883ef004a00fc69e885301be3d5400b8485086e2a3c22780cd0c520d1c4774067802200241f487eb0a1e026c02983970ee200fc033808b079e222c71c8501033e05dc409406780220fa4004803f10762a3c033813f0c9622c2006c3ef00120094008803f072e014c1f487710fd6143c04d800d1a7a214c06f8f5500de121421b8a8f089e033432b83471d5d027e04583cf1d16027a006c009004a026c0298397017a1c9c69e8853012220ec0068f3d027e061445040bd8012) (q (ReplayFast.packedGroup 6 0x31b4003805d0a1201b45ee405d87aa00041f3808b078201bc2df85c508fe01dc0a38c6d000e10140158ce100e6074c53d8070800f10542e285bf000233841f385a1006e1d8c63980730cb6074c53d84cb00ba0ffc003405d8bc217f402e407780020f9c767800f07da0a0403d85a500ed01ee1038ce107aa14242b5407787ce00dc568407380020f9c3f98d971baa01343fc8103020101c61ff84d708b6196c1ac810b18e501be1ea808b00020f9c1e08c071caa04b4241406d81f614d409a87cb094a0422033c5c51c85014e2fa8350808b21bc04f400180022e7a017c00100cd007600e8c1900022a4c591401d964602f400e804d046a15cc1f38e751fde08b40d98e7e805b0f9c245402b87ce205a00ecbc50003026c72580011819000e2d28542800300ac29f8003005a026c00083c9009600bc021837306fe10f47ce85ab08820dd4273807100a63014297821b037e217c00e86c50d96193c3cc86eb1f1a1f84120402f805601c4022802f160613b4581835f0a5e1d640c5402f981201c4015852f005d012e1cc809a805b026c1cc80010136394c015853f00e2000c1e4808b1f3e0f8c039804b005a010c08f402d8a5e14fc616902506ba194443f802c8097000404d8e530a5e14fc1af83611f2e012a015cc0f0056000404d83e3073230142d28dd88057026c1cc807100a6217c36487390d961d5c04d8c0f013a00ac60940638ca2237a029c04515f9012e3ac87430e1635a442b8c2c808b026c3cf8000805f021c1af884d1ab21c2a013c6a107561e043a88026805711c404d83e307c2194437784cb0a1a022425f400180022d7a008c5a50021009e2bb85150cf50076025821b0af5003600e80c11a163502000c0030001001e6b083808003001c608809b07320004006802717ee00ac607852f181a30246e483c306fe011441186bf16a6139c3a5843d02ba3e742d38c1280571bfc604402781362fdc8108c08801b0004006809b004e34cc808838f15f9009e000800d01360e641f180270b4a36ac26381731819009e7da838f160e1ac45844001800e30440068c0501360244042806300022bec1e386ff1c9639245818b07098e4022006c09b07c6043404d89d71812026c73f850d1db210cc6088007001a2ff423886b117fe02747708c0317f21944265821b0ea5003604d8399004e026c77e8bd901760032013c03d01363bf402983e30732006c047802301720036602803d00a63044042821b13be1afc35d86eb0d9e08fc0dc807f01d630340178127019d001e04d800700ee275c57e4007981201dc04d84f1004e2c2c0068ee1000e3072013d01500ee026c57e8c051dc2003600680770136009c61d86b11c9630da013c12f013639fc036850d1c960f8401381270d6211c401584cb1879009e61a8c390a5e07b417586511e8100360b0902500de001c60e86931835001e03b809b07c602140dd89df004e349480a8ca50d6e308c61b8b0b000e32b41e2800d09a2232c054406f805e01ba03bc555181201dc6558bd880ef3044031869301360dfc6078c0507c60e4c2d28dab087a10dc0d88e3280e3000c608406f812a30aa036c3a51f3d018e1f08142804f13c40f48120800b07b42778ca90131000e0378003024e01b2001c06d08e201bc1ef800301360f9400289c1073e0f0c03881330806131c60780770332012c013887b01261cd435f86b70d7618643758cad0d66319c0df80ab010a018c121821701de0a34052870280e301b4001809b00de27041d0841d08e237a42658c1280db000c04d83e5181a0e7c1e180d4800b01bc038806d17b2001435b8dc880db01bc038809b00060f0c1cf83e50b3e10042638ebd138211c403d8097004e024c35e8cc1092610743b3806d181d025e1f28097138a37a203dc47100060f0c1f2859f0802131c75e8077004e1cd430c8c1280ef2c34017816480e3026c001839f07ca167c7268c0c80df000c04d89c1073e01bc5af8ec11c7210940388bd9023a3032038c0031c721074445804307ca30340d8807100ee2a2a038c11700061f540ed84e700e101de4dc8c0e80e31a3c609406f80ee2d7c001809b073e3b0403d806f17b2270403880fd161901c6001809b00f62f641cf8ec100de029c4cd80c30e5a38e4212841d07860f9426587b10932187407e8b0900e22c02061c6d508e5029e07e8b0680f7026c00189c11826000c04d839f00f604cc607409780da2c2203dc003073e3b0471c8425085a3034238888b09ce1fec399874b00f604b404b8f6110e1025e30c808b07860f9440383c1090204a45fc852105a501ee001839f1d82303444584e70faa076c39040778006026c1cf8fb716bd01c60458535006e081c0a9810e80df010c04583c307ca365c63d813904021374628814480db14d4098402d8eb201ba008c3c70a8500361d28e4c8007000c00a83990265000e604809b001a000c0088b6b00be0e3c6818fb51c96056a008c011005a01b42108ccb183501b602f8162805b0f241f284d1071e306c036802d17b100461e483e50b3e3edc7298ed3080e0d742288c351f2e0d12006c00d0006004435884ad071e01da008c09b001a000c5af8c0d084200446bd8c0480230f241f2859f1ca63edc203835d09da114454f400d9c9600340018d7b095a02fa006c0031af6392c00180bf001a373c54480c90022) (ReplayFast.packedGroup 6 0x1be071806e80f309ec07080db01ca01e40ba80fa820f00ac2c280fc820b02340598282817f00d409380be820309e413b80b681f301fc02680c681ef03b415180f480bf017c07b404780be011a04bc05f012d025602f809481eb221457e40ed9d0e2bf203cc07915f902060408afc81c70e9457e40d981ea2bf201fc03f15f900ee01d8afc807b00f457e404d809a2bf2036ce1700d901c640f802080bb017403840d381c60082060c67f132102e603f840480f3013403c4093837e008203dc32b00ef0a7405740058182024c05c800500690086010802b00be029c054836100f603f41cc80d30266161404a835d1d36111c5464021814e00841e3839900ed019605885e4804301cc053807f01aa00ac054836101a6392c03d80fd073207d42c2850f0b16014420480e7088e00a407680d900ca260c0098021033603e2032c0e7014e3e2406c864d0202044c03287068203036417d870681a7029c1cc80d281db0e3c05440d19c223acc04740a98152001c053407781da034a020c037021d00b602080d08023004403b400180020044016405d80ba000207fc01115a2000207ec36b000101c60388f68819b004406640fb80e200440d340df8022037a079c011101503c6355800081cb01c407240ef80e217aa076ccb1000103ae70a800081cf004463340dd81ba000206acfef0001034e0088f7b000101a6000801100d103466648000819f004474b40c980e2180a059c0b30001031e66c80008187052c000405780ae000202ac055000103060088c1a817f004460c40bb80e20f0205cc011183902de008822c816b08a400040b180220d62057c01106b502b6008820e8157004410540a98022317a053c011017d02960088c04813300440e840978022075a026c04d0001025600881d2812700445fc402380e2008a047c0b50001021e05880008107102c000407f87ce000203ec893124601844674059802216aa003c39f0002016400083e707861014003840b201e1b5c000407b937a000203ac00100222b0c4088ad080c7000402b81a90815014e00882790f65005603880011472005405a400780020e7c3b38007123d010e008820c806b2d84008c011013500ae6d9800080230044014c001048e26f200fc27b1a91001e00380008023004404d401b800205243b24011800200442d384d7005600a2008c001012a010c00080710126007c02983991dce01ec043807d012a1984031801107ce00d403a805906d626f43b28db3003603442898cd50892111c1a585bd0b823ccc3218047010629cc0118117048a041c185407d80020e64773806300a6007c0498011010e0f9c01a891f012a102403d866106d61d946d980d10a263354122824b0b7a1704799864300fe3c3c142807c80c70e640008093003e014c77380110c9a018c03d808f0c3609a2047c00100ea2bf464884ad171501ee000807515fa32642568b9880c70254021800080a70e640298000803f0e64000801f00a70f9c1e480351d8e3764201807b00a6040c0318fcb015d014e00083e7016202d40078245194d007e0008485005200441b58e8307ce00d428985bd0b82190c6d98cd70732006c021801f137a11243b28059012601d457e8053071e023c18e808280a70004242802900220dac74183e7006a144c2de85c10c8636cc66b83990036010c00f89bd089210f43b28059012601d457e808f01060c742768053091e2a12047c485201609a2041c00100e20f9c0468035010e0a0c03a8afd06963ccc023802301fe041c0bf80279156020c44f401f80020f9c0468087006a0a0c0008e9b090a00a4008801f06d636cc0d18dbe803f000474d83bf00023a6c0438029012a024c1f38011006a007c66a836a803f000400f824b1b65007e3308001123e01d457e8399004e12b4616801f13163ccc3e94027970e186402980271721014e1c784ed1521007e30c801e805300041f3808d010e00d42d384d7012e000426b83e70b4e101c1d7808d0022021c01a87d7044a0064141834900a60964014808e812f0a0c1a485f519d90256741800081270044607408f84b609640e18210811b000402a81490161022e22d870681131d94000408780020f9c110814b016901fe09184ed18b501ee00083c91bb61d540514077981e28dc5af407380b20002038c08d000101be0178402805b0f9c04680b1081620c4113802c808717446d983c306fe0e4c021832080db29dc1094063811a0f9c1e0405d81a6052c19680b480b7176432140439c92403c21e8766804f194429783dd090a11c4265861910e621dc55e80270da62ac2017c3e307d600ba00fc01f146219c4525400788a2405a001c00300863b3c003402d9ace02b41f68ad101fe06bc01140078006032443780070002032400183e707aa3b3200ac335138d001e2ad8eca8007000c603853907aa081c316856f19c23c52001c0030a8e301a001c0150002026c0038535076e0f5402e802d00063172016cce10a6a00b402d8b1c805b000473985530059016e638823500be074c0df806300b61684639405d9b3e198c19a80b4802b000404d80070a6e14d41db8e551d9e04b4007840b01620fb40738dbd070d001e00380c901da00041ea808b07d60f0400a8059090640a42df80f11b7a144c09280b6800f00041ea808b07ce33841e0806f0b7e171423f8077028e))) (q (ReplayFast.packedGroup 6 0x1a45af40058012029c010800500d200d2002c001009e003401080a70152039c048803301c6036c02880bf0009003600080a7013a039a004c0a501360004051800900170004609400980123a6c0278007180e16842cd800b186a309c0698c368017301c006838f001500364db8007185230ac7fe874d0d821fc4070400b805a340c5af40098136301c004800b012202b40278c070012026c005800d025602444db8edc8017013c005807916d1002e03c8b6b000e2d9401280db16b90026603800f0266004c00a802f009e02f4042885b0d761b3c35f86df012204fc06f8009009a301c04380c701ee00fc01e8471013e005c6f383b90016131c27381b900da05a200ac04f0002013403f800701f20f1c04380b90b4230e461680f7007a00c460140138002013404d807f01f20f1c04380b90b422dbc01d80f6801f038c04d400d809e3032001c00300f10006066807f0002076c00a8011078e0104006804d01f20354079800f006e117c037400f819a003401380f8801b008433280cd000200441e38013002a01fc0068067003202aa006c0210cca03340008011078e004c00a800d0bca03d422d845f012a06fc03e88dd0cd6237a006c0cd004600340078083004f005400081db019a01fc3328011078e0104009810100ee1792006c00d002a00040ed80cd00fe0044020807500c6009a011c00d0002076c066866500f60a140cb400d8002076c066801500fe199400883c7008213f40098029001a003c04180ff0202014c33285f7004500a633280cd000200441e38013002a076c020807f00c604ec07f804d01420a742f2400d819a01fc00a800103b6004402083c70cca003407f880f050a00a414a8076805319940668013004700542f2400d819a01fc0008011078e13dc27e805702b2008c00680cd024a03aa013c13d012e03fa00ac001002a03b40524015809e033403f800100220f1c06481db0cca329c7848003001e03942e982c101063414292401380fe0052000c01300c200a406080cd00fe19940008045002a034411d83c7016a010c32f80db0b76170401381070ce9009e1e383af0182001c03f80cf00ee019c178829f0732009c04c8503157501160008013019a01fc33285e500ee019c14f81a1012600de07180808003004c0308029019a01fc3328019006e011402a80f501e2117c22d845305fa000406a804d00f601f402c866b01ad000602780cd00fe030409b808d05fa001c141805700c6020403e8001008e064402c866b12aa24fc49c836318110166488889b0196250202ac04f008a00dc33280cd00fe006400980610052030400a80d1078e02cc05a8043020a0a0c09b805500b2020c043818d02f603ba022c061005203045af804f024e303201bc04f0cca033403f80190026018401480c1000e0a94153829b006e045c18e8309047603d422d8081071e024c4684037809e0a6c13b82790cca033403f80190026018401480c100b204dc02d80f508b608241fe8045006e154c05d80b70206023a022c04f054a0a9c04080cd0cca01fc00c80930089016e14d85f3054a09dc33280cd00fe018401480c1000e0054068865f078e170402185031a7e020c2c580fc80b31994184823b01e1006615080768027013c014806105de0c0c17c80c1019a01fc33280fb00b20ebc0098019116a1c1c3da808d0222030c02d809311b1016e03182a5050500660278665019a01fc07d83af078e004c1fe83fb018a01ec02d85c100320374153805e8033009c04c8019010636fc07e4013819a01fc02680f901c6021c06a80f70026026408987311aa601ec0404059819a01fc332806100520be407d805d020e157c02c405d819a01747ce4029809e0184066807f0cca02c4014810905fe19341e380fb00bb022c05c4029819a01fc332802900ba0f2400a405d8052199403080cd00fe00541e380ac8053013c33280b10052192c09f80f08053199405880cd00ca03a403d8079019a00a401083c900fe000c19e805d037e0702032c66500c900a601d80288213013c17f88c70c9902d619b80b5011d03ee7568275011d03d607a892d125619a449240f581ea259c33b894e81eb19ac338894c81e322ec454866b1171030610380788133013c08b899c80f7018c15280a101b60262030c0cd00f623dc06088e70cd619c433788f111ea23b4479868908be0ffc03040c180f623dc066807f0cca01dc033829f05420184479866d11e20ffc476407b819a01fc3328015019a01fc33288f107f60304473807b00ee0a7c03040c1809e033447883fd11da0f1c33c867711e6030447a4061912223244748061010103360278665019903b60428b5e81cb0bec05840e180f22d7a057c0e30171007e6a9801f01ea020401e8248815706fc0d0409780ae01346dc8811052e025a051c4d7182501de07880ae80cf03c403b40498126012201ccdbf00b2019c01c4049847e18cc10a804901050286031809680f300b404d404580fa237c335866f11ba236c064805a805b01e4016804480f3303c003831b06ba01a46048095004206fc0c44069879201fc026803b010e03546ed80a100f23d1a022c0110156329c01d8021037e0254464402981c603b2008c011005201a40ed8044805300440ed83c9194e1cfc051803b0042303c707812d0051036e03f804d01f2038c01e80f7010d) (q (ReplayFast.packedGroup 4 0x4400580030a3e0002003c0090032001a005c00b009628d2000c00100162752001c003001628fa002c019001200540214001800200640158249002d000e0008003001e24f40154001800a000406c400b80320024009400580320004004800b001a001200cc0010039002e02580190015005e025801700150036006800a801f006c001800100560224005800f003e005a008c0090021005603c80098042002a001c0730029000600080090042024c1c7802b009623440b68002800300240008021801a268c04d4005800a026a00ec0db01350066028809a800f001c81240179c8a026a00ac02f01a9000e00189228027001c1ae4001800e0002006c4d70135002600180e1002201c2003c0070135001602780e3081203e40038037049200e407e4001800231f2001c09b00120b04002800316bd0016002800718110016002800d010a383435d86b30d7e1bac1c78048801b000403f8005009a03e4043800d010a004c1e3801701c604cc05c80150b4203dc01e8fb91805005e00083c7000e30b42d080ae8027001c60480e3009e0034002808500fe013404380f9002630d407b803d00d5004e0068005010a01fc026808701f2004c00b803d01ed005e027806b17f9004e0068005010a13cc0094015809e007461b4013809e0ee4606400d8012) (ReplayFast.packedGroup 0 0x7000a))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok23319 : (runProg 6 (evenMask 217) (s23319,get4 s23319 0) p23319).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012556.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H1_R1_H4_R1.H1 := by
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
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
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
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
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
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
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
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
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
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z737 := (m.upC 14 0 [12, 10, 46] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z742 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z859 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z878 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z887 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z909 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z911 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z913 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z914 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z916 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z918 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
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
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z964 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z973 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z977 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1032 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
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
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1120 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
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
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1156 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1182 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1183 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1202 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1226 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1231 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1234 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1240 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1245 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1248 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1249 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1324 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.pinC 26 0 (by decide))
  have Z1361 := (m.pinC 26 1 (by decide))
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
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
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
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1477 := (m.upC 28 1 [29, 30, 60] (by decide))
  have Z1483 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1489 := (m.upC 28 1 [30, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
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
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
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
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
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
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1621 := (m.upC 31 0 [29, 23, 63] (by decide))
  have Z1624 := (m.upC 31 0 [27, 23, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1636 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
  have Z1885 := (m.upC 36 0 [44, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
  have Z1893 := (m.upC 36 1 [37, 4] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1896 := (m.upC 36 1 [38, 52] (by decide))
  have Z1897 := (m.upC 36 1 [38, 4] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1902 := (m.upC 36 1 [44, 4] (by decide))
  have Z1903 := (m.upC 36 1 [52, 4] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1960 := (m.upC 38 0 [39, 36, 46] (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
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
  have Z2032 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2037 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2144 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2155 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2263 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2350 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2355 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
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
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2403 := (m.lowC 46 0 [47, 44, 42, 38, 62] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2407 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2438 := (m.upC 47 0 [46, 45, 63] (by decide))
  have Z2443 := (m.upC 47 0 [46, 39, 63] (by decide))
  have Z2449 := (m.upC 47 0 [45, 39, 63] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2544 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2545 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2584 := (m.upC 49 1 [53, 57, 33] (by decide))
  have Z2585 := (m.upC 49 1 [53, 57, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2587 := (m.upC 49 1 [57, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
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
  have Z2669 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2714 := (m.upC 52 0 [54, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2734 := (m.upC 52 1 [53, 60, 36] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2740 := (m.upC 52 1 [54, 60, 36] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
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
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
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
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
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
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2915 := (m.upC 56 0 [57, 60] (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2948 := (m.upC 57 0 [56, 59, 49] (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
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
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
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
  have Z3161 := (m.upC 61 0 [60, 63, 45] (by decide))
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3174 := (m.upC 61 0 [63, 45, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3188 := (m.upC 61 1 [60, 63, 29] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3194 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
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
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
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
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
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
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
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
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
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
  have Z3830 := (m.conC 9 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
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
  have Z3887 := (m.bitC 63 0 (by decide))
  have Z3891 := (m.bitC 63 4 (by decide))
  have Z3974 := (m.poolC true [7, 11] [4] 1 0 (by decide))
  have Z3978 := (m.poolC true [7, 13] [4] 1 0 (by decide))
  have Z3982 := (m.poolC true [7, 14] [4] 1 0 (by decide))
  have Z3986 := (m.poolC true [7, 19] [4] 1 0 (by decide))
  have Z3987 := (m.poolC true [7, 19] [32] 0 0 (by decide))
  have Z3990 := (m.poolC true [7, 21] [4] 1 0 (by decide))
  have Z3994 := (m.poolC true [7, 22] [4] 1 0 (by decide))
  have Z3998 := (m.poolC true [7, 25] [4] 1 0 (by decide))
  have Z4002 := (m.poolC true [7, 28] [4] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [4] 1 0 (by decide))
  have Z4010 := (m.poolC true [7, 35] [4] 1 0 (by decide))
  have Z4011 := (m.poolC true [7, 35] [32] 0 0 (by decide))
  have Z4014 := (m.poolC true [7, 41] [4] 1 0 (by decide))
  have Z4018 := (m.poolC true [7, 42] [4] 1 0 (by decide))
  have Z4022 := (m.poolC true [7, 47] [4] 1 0 (by decide))
  have Z4026 := (m.poolC true [7, 49] [4] 1 0 (by decide))
  have Z4034 := (m.poolC true [7, 55] [4] 1 0 (by decide))
  have Z4038 := (m.poolC true [7, 59] [4] 1 0 (by decide))
  have Z4042 := (m.poolC true [7, 61] [4] 1 0 (by decide))
  have Z4046 := (m.poolC true [7, 62] [4] 1 0 (by decide))
  have Z4058 := (m.poolC true [11, 19] [4] 1 0 (by decide))
  have Z4062 := (m.poolC true [11, 21] [4] 1 0 (by decide))
  have Z4070 := (m.poolC true [11, 25] [4] 1 0 (by decide))
  have Z4078 := (m.poolC true [11, 31] [4] 1 0 (by decide))
  have Z4082 := (m.poolC true [11, 35] [4] 1 0 (by decide))
  have Z4086 := (m.poolC true [11, 41] [4] 1 0 (by decide))
  have Z4090 := (m.poolC true [11, 42] [4] 1 0 (by decide))
  have Z4094 := (m.poolC true [11, 47] [4] 1 0 (by decide))
  have Z4098 := (m.poolC true [11, 49] [4] 1 0 (by decide))
  have Z4102 := (m.poolC true [11, 50] [4] 1 0 (by decide))
  have Z4106 := (m.poolC true [11, 55] [4] 1 0 (by decide))
  have Z4114 := (m.poolC true [11, 61] [4] 1 0 (by decide))
  have Z4118 := (m.poolC true [11, 62] [4] 1 0 (by decide))
  have Z4126 := (m.poolC true [13, 19] [4] 1 0 (by decide))
  have Z4130 := (m.poolC true [13, 21] [4] 1 0 (by decide))
  have Z4138 := (m.poolC true [13, 25] [4] 1 0 (by decide))
  have Z4142 := (m.poolC true [13, 28] [4] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [4] 1 0 (by decide))
  have Z4150 := (m.poolC true [13, 35] [4] 1 0 (by decide))
  have Z4154 := (m.poolC true [13, 41] [4] 1 0 (by decide))
  have Z4162 := (m.poolC true [13, 47] [4] 1 0 (by decide))
  have Z4166 := (m.poolC true [13, 49] [4] 1 0 (by decide))
  have Z4170 := (m.poolC true [13, 50] [4] 1 0 (by decide))
  have Z4174 := (m.poolC true [13, 55] [4] 1 0 (by decide))
  have Z4178 := (m.poolC true [13, 59] [4] 1 0 (by decide))
  have Z4182 := (m.poolC true [13, 61] [4] 1 0 (by decide))
  have Z4186 := (m.poolC true [13, 62] [4] 1 0 (by decide))
  have Z4206 := (m.poolC true [14, 28] [4] 1 0 (by decide))
  have Z4210 := (m.poolC true [14, 31] [4] 1 0 (by decide))
  have Z4226 := (m.poolC true [14, 47] [4] 1 0 (by decide))
  have Z4234 := (m.poolC true [14, 50] [4] 1 0 (by decide))
  have Z4250 := (m.poolC true [14, 62] [4] 1 0 (by decide))
  have Z4262 := (m.poolC true [19, 25] [4] 1 0 (by decide))
  have Z4266 := (m.poolC true [19, 28] [4] 1 0 (by decide))
  have Z4270 := (m.poolC true [19, 31] [4] 1 0 (by decide))
  have Z4278 := (m.poolC true [19, 41] [4] 1 0 (by decide))
  have Z4286 := (m.poolC true [19, 47] [4] 1 0 (by decide))
  have Z4290 := (m.poolC true [19, 49] [4] 1 0 (by decide))
  have Z4306 := (m.poolC true [19, 61] [4] 1 0 (by decide))
  have Z4310 := (m.poolC true [19, 62] [4] 1 0 (by decide))
  have Z4318 := (m.poolC true [21, 25] [4] 1 0 (by decide))
  have Z4326 := (m.poolC true [21, 31] [4] 1 0 (by decide))
  have Z4342 := (m.poolC true [21, 47] [4] 1 0 (by decide))
  have Z4366 := (m.poolC true [21, 62] [4] 1 0 (by decide))
  have Z4370 := (m.poolC true [22, 25] [4] 1 0 (by decide))
  have Z4386 := (m.poolC true [22, 41] [4] 1 0 (by decide))
  have Z4390 := (m.poolC true [22, 42] [4] 1 0 (by decide))
  have Z4414 := (m.poolC true [22, 61] [4] 1 0 (by decide))
  have Z4422 := (m.poolC true [25, 28] [4] 1 0 (by decide))
  have Z4426 := (m.poolC true [25, 31] [4] 1 0 (by decide))
  have Z4430 := (m.poolC true [25, 35] [4] 1 0 (by decide))
  have Z4434 := (m.poolC true [25, 41] [4] 1 0 (by decide))
  have Z4438 := (m.poolC true [25, 42] [4] 1 0 (by decide))
  have Z4442 := (m.poolC true [25, 47] [4] 1 0 (by decide))
  have Z4446 := (m.poolC true [25, 49] [4] 1 0 (by decide))
  have Z4450 := (m.poolC true [25, 50] [4] 1 0 (by decide))
  have Z4454 := (m.poolC true [25, 55] [4] 1 0 (by decide))
  have Z4462 := (m.poolC true [25, 61] [4] 1 0 (by decide))
  have Z4466 := (m.poolC true [25, 62] [4] 1 0 (by decide))
  have Z4470 := (m.poolC true [28, 31] [4] 1 0 (by decide))
  have Z4474 := (m.poolC true [28, 35] [4] 1 0 (by decide))
  have Z4478 := (m.poolC true [28, 41] [4] 1 0 (by decide))
  have Z4482 := (m.poolC true [28, 42] [4] 1 0 (by decide))
  have Z4486 := (m.poolC true [28, 47] [4] 1 0 (by decide))
  have Z4506 := (m.poolC true [28, 61] [4] 1 0 (by decide))
  have Z4510 := (m.poolC true [28, 62] [4] 1 0 (by decide))
  have Z4514 := (m.poolC true [31, 35] [4] 1 0 (by decide))
  have Z4518 := (m.poolC true [31, 41] [4] 1 0 (by decide))
  have Z4522 := (m.poolC true [31, 42] [4] 1 0 (by decide))
  have Z4526 := (m.poolC true [31, 47] [4] 1 0 (by decide))
  have Z4530 := (m.poolC true [31, 49] [4] 1 0 (by decide))
  have Z4534 := (m.poolC true [31, 50] [4] 1 0 (by decide))
  have Z4538 := (m.poolC true [31, 55] [4] 1 0 (by decide))
  have Z4542 := (m.poolC true [31, 59] [4] 1 0 (by decide))
  have Z4546 := (m.poolC true [31, 61] [4] 1 0 (by decide))
  have Z4550 := (m.poolC true [31, 62] [4] 1 0 (by decide))
  have Z4554 := (m.poolC true [35, 41] [4] 1 0 (by decide))
  have Z4558 := (m.poolC true [35, 42] [4] 1 0 (by decide))
  have Z4562 := (m.poolC true [35, 47] [4] 1 0 (by decide))
  have Z4582 := (m.poolC true [35, 61] [4] 1 0 (by decide))
  have Z4586 := (m.poolC true [35, 62] [4] 1 0 (by decide))
  have Z4590 := (m.poolC true [41, 42] [4] 1 0 (by decide))
  have Z4594 := (m.poolC true [41, 47] [4] 1 0 (by decide))
  have Z4598 := (m.poolC true [41, 49] [4] 1 0 (by decide))
  have Z4602 := (m.poolC true [41, 50] [4] 1 0 (by decide))
  have Z4606 := (m.poolC true [41, 55] [4] 1 0 (by decide))
  have Z4614 := (m.poolC true [41, 61] [4] 1 0 (by decide))
  have Z4618 := (m.poolC true [41, 62] [4] 1 0 (by decide))
  have Z4622 := (m.poolC true [42, 47] [4] 1 0 (by decide))
  have Z4626 := (m.poolC true [42, 49] [4] 1 0 (by decide))
  have Z4630 := (m.poolC true [42, 50] [4] 1 0 (by decide))
  have Z4634 := (m.poolC true [42, 55] [4] 1 0 (by decide))
  have Z4642 := (m.poolC true [42, 61] [4] 1 0 (by decide))
  have Z4646 := (m.poolC true [42, 62] [4] 1 0 (by decide))
  have Z4650 := (m.poolC true [47, 49] [4] 1 0 (by decide))
  have Z4654 := (m.poolC true [47, 50] [4] 1 0 (by decide))
  have Z4658 := (m.poolC true [47, 55] [4] 1 0 (by decide))
  have Z4662 := (m.poolC true [47, 59] [4] 1 0 (by decide))
  have Z4666 := (m.poolC true [47, 61] [4] 1 0 (by decide))
  have Z4669 := (m.poolC true [47, 62] [4] 0 0 (by decide))
  have Z4670 := (m.poolC true [47, 62] [4] 1 0 (by decide))
  have Z4671 := (m.poolC true [47, 62] [32] 0 0 (by decide))
  have Z4674 := (m.poolC true [49, 50] [4] 1 0 (by decide))
  have Z4686 := (m.poolC true [49, 61] [4] 1 0 (by decide))
  have Z4690 := (m.poolC true [49, 62] [4] 1 0 (by decide))
  have Z4691 := (m.poolC true [49, 62] [32] 0 0 (by decide))
  have Z4702 := (m.poolC true [50, 61] [4] 1 0 (by decide))
  have Z4710 := (m.poolC true [55, 59] [4] 1 0 (by decide))
  have Z4714 := (m.poolC true [55, 61] [4] 1 0 (by decide))
  have Z4717 := (m.poolC true [55, 62] [4] 0 0 (by decide))
  have Z4718 := (m.poolC true [55, 62] [4] 1 0 (by decide))
  have Z4726 := (m.poolC true [59, 62] [4] 1 0 (by decide))
  have Z4730 := (m.poolC true [61, 62] [4] 1 0 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 49] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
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
  have Z4804 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 49] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 22, 49] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 28, 35] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 28, 41] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 28, 49] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 28, 55] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 28, 59] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 49] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 42, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 47, 49] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 49, 55] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 49, 59] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 49, 61] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 49, 62] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 50, 55] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 50, 61] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 49, 61] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 49] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 47, 49] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 49, 62] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [19, 25, 49] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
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
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 49, 61] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 49, 61] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [41, 49, 61] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 61] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 59, 61] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 61, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 55, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z6297 := (m.poolC false [15, 20] [24] 0 0 (by decide))
  have Z6298 := (m.poolC false [15, 20] [24] 1 0 (by decide))
  have Z6299 := (m.poolC false [15, 20] [58] 0 0 (by decide))
  have Z6300 := (m.poolC false [15, 20] [58] 0 1 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 20] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 29] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 45] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 12, 29] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 12, 63] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 20] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 29] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 45] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 20, 45] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 20, 54] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 20, 63] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 45] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 45] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 45, 53] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 45, 54] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 45, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 6, 20] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 33] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 63] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 20, 45] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 20, 63] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 54] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 54] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 45, 63] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 12, 17] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 15, 20] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 15, 53] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 20] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 45] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [6, 20, 23] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [6, 20, 29] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [6, 20, 33] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 20, 39] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 20, 45] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [6, 20, 53] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [6, 20, 54] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 23, 33] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 45] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 23, 54] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 29, 45] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 45] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 45, 54] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 53] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [12, 17, 29] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [12, 17, 33] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 20, 33] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [12, 20, 39] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [12, 20, 45] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [12, 20, 53] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 23, 33] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 33, 39] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 20] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 45] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 54] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 20, 23] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 20, 29] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 20, 33] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 20, 39] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 20, 45] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 20, 53] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 20, 54] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 20, 63] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 29, 33] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 29, 54] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 33, 45] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 33, 54] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 45, 53] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 45, 54] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 45, 63] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 53, 54] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 53, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 54, 63] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 20, 45] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 20, 54] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [20, 23, 45] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [20, 23, 63] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [20, 29, 45] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [20, 29, 54] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [20, 29, 63] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [20, 33, 45] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [20, 33, 54] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [20, 33, 63] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [20, 39, 45] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [20, 39, 63] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [20, 45, 53] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [20, 45, 54] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [20, 45, 63] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [20, 53, 54] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 45, 63] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 45, 63] [] 0 0 (by decide))
  intro h8 h10 h16 h21 h38 h47 h52 h56 h72 h74 h80 h85 h99 h108
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u10 := posOk (f:=f) (i:=10) ((cell (p:=z) (x:=9) (s:=0) (by decide) (by decide)).mpr h10)
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u21 := negOk (f:=f) (i:=21) (fun eq => h21 ((cell (p:=z) (x:=20) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u47 := posOk (f:=f) (i:=47) ((cell (p:=z) (x:=46) (s:=0) (by decide) (by decide)).mpr h47)
  have u52 := posOk (f:=f) (i:=52) ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mpr h52)
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u99 := posOk (f:=f) (i:=99) ((cell (p:=z) (x:=34) (s:=1) (by decide) (by decide)).mpr h99)
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u1 := Z1
  have u65 := Z2
  have u27 := Z1360
  have u91 := Z1361
  have u35 := (R u99 Z1765 99)
  have u37 := Z1871
  have u101 := Z1872
  have u44 := (R u108 Z2223 108)
  have u111 := (R u47 Z2382 47)
  have u116 := (R u52 Z2647 52)
  have u57 := Z2912
  have u121 := Z2913
  have u25 := (R (R (R (R Z6297 u16 16) u21 21) u80 80) u85 85)
  have u89 := (R (R (R (R Z6298 u16 16) u21 21) u80 80) u85 85)
  have u59 := (R (R (R (R Z6299 u16 16) u21 21) u80 80) u85 85)
  have u123 := (R (R (R (R Z6300 u16 16) u21 21) u80 80) u85 85)
  have u97 := (R u101 (R u99 (R u65 Z1698 65) 99) 101)
  have good : Claims4 f s23319 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z4342,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z1138,Z5401,Z1138,Z1138⟩,⟨Z2058,(R (R Z7409 u16 16) u80 80),Z2058,Z2058⟩,(R u121 Z3132 121)⟩,⟨⟨(R Z192 u72 72),Z4702,(R Z192 u72 72),(R Z192 u72 72)⟩,⟨(R u91 Z1390 91),Z5751,(R u91 Z1390 91),(R u91 Z1390 91)⟩,⟨(R u101 Z2322 101),(R (R Z7611 u21 21) u85 85),(R u101 Z2322 101),(R u101 Z2322 101)⟩,Z3294⟩,⟨⟨Z647,(R (R Z4823 u8 8) u72 72),Z647,Z647⟩,⟨Z1545,(R (R Z6782 u16 16) u80 80),Z1545,Z1545⟩,Z2587,Z3613⟩,⟨⟨Z920,Z5086,Z920,Z920⟩,⟨(R u99 (R Z1813 u97 97) 99),(R (R Z6965 u21 21) u85 85),(R u99 (R Z1813 u97 97) 99),(R u99 (R Z1813 u97 97) 99)⟩,Z2837,Z3887⟩⟩,⟨⟨⟨(R u65 Z31 65),Z4466,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1182,Z5441,Z1182,Z1182⟩,⟨(R u10 Z2135 10),(R (R Z7438 u16 16) u80 80),(R u10 Z2135 10),(R u10 Z2135 10)⟩,Z3180⟩,⟨⟨(R Z296 u72 72),(R (R Z4753 u8 8) u72 72),(R Z296 u72 72),(R Z296 u72 72)⟩,⟨(R u91 Z1427 91),Z5805,(R u91 Z1427 91),(R u91 Z1427 91)⟩,Z2365,Z3317⟩,⟨⟨Z680,(R (R Z4847 u8 8) u72 72),Z680,Z680⟩,⟨(R u27 Z1570 27),(R (R Z6810 u21 21) u85 85),(R u27 Z1570 27),(R u27 Z1570 27)⟩,(R u52 Z2661 52),Z3692⟩,⟨⟨Z936,Z5154,Z936,Z936⟩,⟨Z1857,(R (R Z7070 u16 16) u80 80),Z1857,Z1857⟩,Z2899,(R (R Z4022 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4546,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R (R Z1226 u8 8) u56 56),(R Z5503 u56 56),(R (R Z1226 u8 8) u56 56),(R (R Z1226 u8 8) u56 56)⟩,⟨(R u108 Z2252 108),(R (R Z7489 u21 21) u85 85),(R u108 Z2252 108),(R u108 Z2252 108)⟩,Z3204⟩,⟨⟨(R u65 Z450 65),(R (R Z4777 u8 8) u72 72),(R u65 Z450 65),(R u65 Z450 65)⟩,⟨Z1500,(R Z5857 u56 56),Z1500,Z1500⟩,(R u47 Z2404 47),Z3380⟩,⟨⟨Z724,(R (R Z4875 u8 8) u72 72),Z724,Z724⟩,⟨(R Z1627 u16 16),Z6872,(R Z1627 u16 16),(R Z1627 u16 16)⟩,Z2758,Z3805⟩,⟨⟨Z1010,Z5191,Z1010,Z1010⟩,⟨(R u101 (R Z1904 u97 97) 101),(R (R Z7097 u21 21) u85 85),(R u101 (R Z1904 u97 97) 101),(R u101 (R Z1904 u97 97) 101)⟩,(R u121 Z2939 121),(R Z4106 u56 56)⟩⟩,⟨⟨⟨Z161,Z4630,Z161,Z161⟩,⟨(R u10 Z1324 10),Z5661,(R u10 Z1324 10),(R u10 Z1324 10)⟩,⟨(R u108 Z2269 108),(R (R Z7570 u21 21) u85 85),(R u108 Z2269 108),(R u108 Z2269 108)⟩,(R (R Z3262 u111 111) u123 123)⟩,⟨⟨(R u91 Z550 91),(R (R Z4799 u8 8) u72 72),(R u91 Z550 91),(R u91 Z550 91)⟩,⟨Z1517,(R (R Z6733 u16 16) u80 80),Z1517,Z1517⟩,(R u121 Z2529 121),Z3496⟩,⟨⟨Z883,(R (R (R Z4900 u8 8) u56 56) u72 72),Z883,Z883⟩,⟨Z1712,(R (R Z6934 u16 16) u80 80),Z1712,Z1712⟩,Z2795,Z3859⟩,⟨⟨Z1108,Z5366,Z1108,Z1108⟩,⟨(R u37 Z1974 37),(R (R Z7304 u16 16) u80 80),(R u37 Z1974 37),(R u37 Z1974 37)⟩,(R u121 Z2977 121),Z4186⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z4390,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨(R Z1142 u85 85),Z5405,(R Z1142 u85 85),(R Z1142 u85 85)⟩,⟨(R Z2062 u72 72),(R (R (R (R Z7413 u16 16) u21 21) u80 80) u85 85),(R Z2062 u72 72),(R Z2062 u72 72)⟩,(R u121 Z3142 121)⟩,⟨⟨(R u37 (R u1 Z212 1) 37),(R Z4718 u56 56),(R u37 (R u1 Z212 1) 37),(R u37 (R u1 Z212 1) 37)⟩,⟨(R u27 Z1396 27),Z5759,(R u27 Z1396 27),(R u27 Z1396 27)⟩,⟨Z2341,(R (R Z7630 u21 21) u85 85),Z2341,Z2341⟩,Z3301⟩,⟨⟨Z657,(R (R Z4828 u8 8) u72 72),Z657,Z657⟩,⟨Z1549,(R (R Z6790 u16 16) u80 80),Z1549,Z1549⟩,(R Z2591 u116 116),Z3620⟩,⟨⟨Z924,Z5100,Z924,Z924⟩,⟨Z1818,Z6972,Z1818,Z1818⟩,Z2845,(R (R Z3982 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u10 (R u1 Z37 1) 10),Z4482,(R u10 (R u1 Z37 1) 10),(R u10 (R u1 Z37 1) 10)⟩,⟨Z1194,Z5453,Z1194,Z1194⟩,⟨(R u108 Z2154 108),(R (R Z7450 u16 16) u80 80),(R u108 Z2154 108),(R u108 Z2154 108)⟩,Z3188⟩,⟨⟨(R Z322 u8 8),(R (R Z4757 u8 8) u72 72),(R Z322 u8 8),(R Z322 u8 8)⟩,⟨Z1446,(R Z5813 u56 56),Z1446,Z1446⟩,Z2374,Z3333⟩,⟨⟨(R u10 Z690 10),(R (R Z4856 u8 8) u72 72),(R u10 Z690 10),(R u10 Z690 10)⟩,⟨(R u91 Z1585 91),(R (R Z6817 u21 21) u85 85),(R u91 Z1585 91),(R u91 Z1585 91)⟩,(R (R u52 Z2669 52) u56 56),Z3718⟩,⟨⟨(R u91 Z967 91),Z5171,(R u91 Z967 91),(R u91 Z967 91)⟩,⟨(R u37 Z1885 37),(R (R Z7076 u16 16) u80 80),(R u37 Z1885 37),(R u37 Z1885 37)⟩,(R Z2906 u116 116),(R (R Z4042 u8 8) u72 72)⟩⟩,⟨⟨⟨Z88,Z4562,Z88,Z88⟩,⟨Z1234,Z5507,Z1234,Z1234⟩,⟨(R u108 Z2256 108),(R (R Z7495 u21 21) u85 85),(R u108 Z2256 108),(R u108 Z2256 108)⟩,Z3208⟩,⟨⟨(R u10 Z472 10),(R (R Z4784 u8 8) u72 72),(R u10 Z472 10),(R u10 Z472 10)⟩,⟨Z1504,(R Z5863 u56 56),Z1504,Z1504⟩,(R u47 Z2437 47),Z3386⟩,⟨⟨Z761,(R (R (R Z4885 u8 8) u56 56) u72 72),Z761,Z761⟩,⟨Z1641,(R (R Z6886 u16 16) u80 80),Z1641,Z1641⟩,(R (R Z2777 u38 38) u56 56),Z3814⟩,⟨⟨Z1026,Z5292,Z1026,Z1026⟩,⟨(R u101 Z1935 101),(R (R Z7105 u21 21) u85 85),(R u101 Z1935 101),(R u101 Z1935 101)⟩,Z2946,Z4130⟩⟩,⟨⟨⟨(R Z166 u8 8),Z4650,(R Z166 u8 8),(R Z166 u8 8)⟩,⟨Z1351,(R Z5703 u56 56),Z1351,Z1351⟩,⟨(R u108 Z2273 108),(R (R Z7578 u21 21) u85 85),(R u108 Z2273 108),(R u108 Z2273 108)⟩,Z3267⟩,⟨⟨(R u91 Z558 91),(R (R Z4803 u8 8) u72 72),(R u91 Z558 91),(R u91 Z558 91)⟩,⟨Z1529,Z6738,Z1529,Z1529⟩,(R u52 Z2544 52),Z3546⟩,⟨⟨Z898,(R Z5038 u56 56),Z898,Z898⟩,⟨(R Z1735 u38 38),(R (R Z6940 u16 16) u80 80),(R Z1735 u38 38),(R Z1735 u38 38)⟩,Z2801,Z3866⟩,⟨⟨Z1112,Z5371,Z1112,Z1112⟩,⟨(R u101 (R u99 Z1996 99) 101),Z7310,(R u101 (R u99 Z1996 99) 101),(R u101 (R u99 Z1996 99) 101)⟩,(R u121 Z2981 121),Z4234⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z4430,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R Z1146 u85 85),(R Z5413 u56 56),(R Z1146 u85 85),(R Z1146 u85 85)⟩,⟨(R u121 Z2096 121),(R (R (R (R Z7421 u16 16) u21 21) u80 80) u85 85),(R u121 Z2096 121),(R u121 Z2096 121)⟩,(R u121 Z3150 121)⟩,⟨⟨Z247,(R (R Z4736 u8 8) u72 72),Z247,Z247⟩,⟨(R u27 Z1403 27),Z5777,(R u27 Z1403 27),(R u27 Z1403 27)⟩,⟨(R Z2350 u38 38),Z7691,(R Z2350 u38 38),(R Z2350 u38 38)⟩,Z3309⟩,⟨⟨Z668,(R (R Z4837 u8 8) u72 72),Z668,Z668⟩,⟨Z1553,Z6794,Z1553,Z1553⟩,(R u99 Z2639 99),Z3637⟩,⟨⟨Z928,Z5125,Z928,Z928⟩,⟨(R u52 Z1837 52),Z6999,(R u52 Z1837 52),(R u52 Z1837 52)⟩,Z2856,(R (R Z3994 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u1 Z41 1),Z4514,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R Z1198 u85 85),Z5462,(R Z1198 u85 85),(R Z1198 u85 85)⟩,⟨(R Z2168 u74 74),(R (R Z7465 u16 16) u80 80),(R Z2168 u74 74),(R Z2168 u74 74)⟩,Z3195⟩,⟨⟨(R Z348 u72 72),(R (R Z4761 u8 8) u72 72),(R Z348 u72 72),(R Z348 u72 72)⟩,⟨Z1476,Z5842,Z1476,Z1476⟩,Z2379,Z3352⟩,⟨⟨Z707,(R (R Z4861 u8 8) u72 72),Z707,Z707⟩,⟨(R u91 Z1592 91),Z6826,(R u91 Z1592 91),(R u91 Z1592 91)⟩,(R u37 Z2714 37),Z3746⟩,⟨⟨(R u91 Z977 91),Z5177,(R u91 Z977 91),(R u91 Z977 91)⟩,⟨(R u101 Z1892 101),(R (R Z7082 u21 21) u85 85),(R u101 Z1892 101),(R u101 Z1892 101)⟩,(R Z2911 u116 116),Z4070⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4594,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1245,(R Z5555 u56 56),Z1245,Z1245⟩,⟨(R u108 Z2260 108),Z7504,(R u108 Z2260 108),(R u108 Z2260 108)⟩,(R u47 Z3219 47)⟩,⟨⟨(R u10 Z484 10),(R (R Z4789 u8 8) u72 72),(R u10 Z484 10),(R u10 Z484 10)⟩,⟨Z1508,(R Z5871 u56 56),Z1508,Z1508⟩,(R u108 Z2472 108),Z3432⟩,⟨⟨(R (R Z773 u80 80) u111 111),(R (R (R Z4890 u8 8) u56 56) u72 72),(R (R Z773 u80 80) u111 111),(R (R Z773 u80 80) u111 111)⟩,⟨Z1650,Z6900,Z1650,Z1650⟩,Z2781,Z3820⟩,⟨⟨(R Z1037 u116 116),Z5314,(R Z1037 u116 116),(R Z1037 u116 116)⟩,⟨(R u101 Z1939 101),Z7122,(R u101 Z1939 101),(R u101 Z1939 101)⟩,(R u57 Z2950 57),Z4150⟩⟩,⟨⟨⟨Z181,Z4666,Z181,Z181⟩,⟨(R (R Z1357 u74 74) u89 89),Z5735,(R (R Z1357 u74 74) u89 89),(R (R Z1357 u74 74) u89 89)⟩,⟨(R u47 (R u37 Z2278 37) 47),(R (R Z7586 u21 21) u85 85),(R u47 (R u37 Z2278 37) 47),(R u47 (R u37 Z2278 37) 47)⟩,Z3274⟩,⟨⟨(R (R Z590 u16 16) u44 44),(R (R (R Z4809 u8 8) u56 56) u72 72),(R (R Z590 u16 16) u44 44),(R (R Z590 u16 16) u44 44)⟩,⟨Z1537,(R (R Z6764 u16 16) u80 80),Z1537,Z1537⟩,(R u52 Z2557 52),Z3570⟩,⟨⟨Z906,(R Z5069 u56 56),Z906,Z906⟩,⟨(R Z1759 u97 97),(R (R Z6946 u21 21) u85 85),(R Z1759 u97 97),(R Z1759 u97 97)⟩,Z2805,Z3875⟩,⟨⟨(R Z1117 u21 21),(R Z5378 u56 56),(R Z1117 u21 21),(R Z1117 u21 21)⟩,⟨(R (R Z2032 u38 38) u56 56),(R (R Z7329 u21 21) u85 85),(R (R Z2032 u38 38) u56 56),(R (R Z2032 u38 38) u56 56)⟩,(R (R Z3075 u44 44) u59 59),Z4270⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4446,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1156,Z5431,Z1156,Z1156⟩,⟨(R u121 Z2109 121),(R (R Z7428 u16 16) u80 80),(R u121 Z2109 121),(R u121 Z2109 121)⟩,Z3172⟩,⟨⟨(R Z272 u38 38),(R (R Z4749 u8 8) u72 72),(R Z272 u38 38),(R Z272 u38 38)⟩,⟨(R u91 Z1423 91),(R Z5784 u56 56),(R u91 Z1423 91),(R u91 Z1423 91)⟩,⟨(R Z2355 u38 38),Z7758,(R Z2355 u38 38),(R Z2355 u38 38)⟩,Z3313⟩,⟨⟨(R u10 Z676 10),(R (R Z4842 u8 8) u72 72),(R u10 Z676 10),(R u10 Z676 10)⟩,⟨(R u27 Z1560 27),Z6803,(R u27 Z1560 27),(R u27 Z1560 27)⟩,(R u52 Z2651 52),Z3663⟩,⟨⟨Z932,Z5145,Z932,Z932⟩,⟨(R u108 (R u99 Z1849 99) 108),Z7026,(R u108 (R u99 Z1849 99) 108),(R u108 (R u99 Z1849 99) 108)⟩,Z2889,(R (R Z4010 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4530,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1203,Z5488,Z1203,Z1203⟩,⟨(R u108 (R u99 Z2205 99) 108),(R (R Z7478 u16 16) u80 80),(R u108 (R u99 Z2205 99) 108),(R u108 (R u99 Z2205 99) 108)⟩,Z3200⟩,⟨⟨Z406,(R (R Z4766 u8 8) u72 72),Z406,Z406⟩,⟨(R (R Z1494 u85 85) u89 89),Z5850,(R (R Z1494 u85 85) u89 89),(R (R Z1494 u85 85) u89 89)⟩,(R u47 Z2389 47),Z3373⟩,⟨⟨(R (R Z720 u74 74) u80 80),(R (R Z4866 u8 8) u72 72),(R (R Z720 u74 74) u80 80),(R (R Z720 u74 74) u80 80)⟩,⟨Z1603,Z6847,Z1603,Z1603⟩,(R u101 Z2734 101),Z3754⟩,⟨⟨Z989,(R Z5183 u56 56),Z989,Z989⟩,⟨(R u101 Z1897 101),Z7089,(R u101 Z1897 101),(R u101 Z1897 101)⟩,(R (R u57 (R Z2929 u25 25) 57) u59 59),Z4090⟩⟩,⟨⟨⟨(R u99 (R u65 Z127 65) 99),Z4614,(R u99 (R u65 Z127 65) 99),(R u99 (R u65 Z127 65) 99)⟩,⟨(R Z1251 u72 72),(R Z5594 u56 56),(R Z1251 u72 72),(R Z1251 u72 72)⟩,⟨(R u108 Z2264 108),Z7525,(R u108 Z2264 108),(R u108 Z2264 108)⟩,Z3252⟩,⟨⟨(R u91 Z541 91),(R (R (R Z4795 u8 8) u56 56) u72 72),(R u91 Z541 91),(R u91 Z541 91)⟩,⟨Z1512,Z6725,Z1512,Z1512⟩,(R (R Z2485 u80 80) u111 111),Z3449⟩,⟨⟨(R u65 Z859 65),(R (R (R Z4894 u8 8) u56 56) u72 72),(R u65 Z859 65),(R u65 Z859 65)⟩,⟨(R Z1656 u80 80),Z6926,(R Z1656 u80 80),(R Z1656 u80 80)⟩,Z2791,Z3830⟩,⟨⟨(R Z1041 u116 116),Z5346,(R Z1041 u116 116),(R Z1041 u116 116)⟩,⟨(R u37 Z1961 37),(R (R (R (R Z7294 u16 16) u21 21) u80 80) u85 85),(R u37 Z1961 37),(R u37 Z1961 37)⟩,(R u121 Z2973 121),Z4170⟩⟩,⟨⟨⟨(R Z188 u72 72),Z4674,(R Z188 u72 72),(R Z188 u72 72)⟩,⟨(R u91 Z1380 91),(R Z5747 u56 56),(R u91 Z1380 91),(R u91 Z1380 91)⟩,⟨(R u101 Z2307 101),(R (R Z7594 u21 21) u85 85),(R u101 Z2307 101),(R u101 Z2307 101)⟩,Z3283⟩,⟨⟨Z618,(R (R Z4816 u8 8) u72 72),Z618,Z618⟩,⟨Z1541,Z6778,Z1541,Z1541⟩,Z2577,Z3589⟩,⟨⟨Z913,Z5081,Z913,Z913⟩,⟨(R Z1763 u97 97),(R (R Z6959 u21 21) u85 85),(R Z1763 u97 97),(R Z1763 u97 97)⟩,(R Z2829 u56 56),Z3881⟩,⟨⟨Z1134,Z5388,Z1134,Z1134⟩,⟨(R (R (R Z2037 u8 8) u38 38) u56 56),(R (R Z7399 u16 16) u80 80),(R (R (R Z2037 u8 8) u38 38) u56 56),(R (R (R Z2037 u8 8) u38 38) u56 56)⟩,Z3105,Z4306⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z4366,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z1139,Z5402,Z1139,Z1139⟩,⟨(R Z2059 u72 72),(R (R Z7410 u16 16) u80 80),(R Z2059 u72 72),(R Z2059 u72 72)⟩,(R u121 Z3136 121)⟩,⟨⟨(R Z193 u72 72),(R Z4710 u56 56),(R Z193 u72 72),(R Z193 u72 72)⟩,⟨(R (R u91 (R Z1393 u89 89) 91) u123 123),Z5752,(R (R u91 (R Z1393 u89 89) 91) u123 123),(R (R u91 (R Z1393 u89 89) 91) u123 123)⟩,⟨(R Z2325 u111 111),(R (R Z7620 u21 21) u85 85),(R Z2325 u111 111),(R Z2325 u111 111)⟩,Z3296⟩,⟨⟨Z648,(R (R Z4825 u8 8) u72 72),Z648,Z648⟩,⟨Z1546,(R (R Z6783 u16 16) u80 80),Z1546,Z1546⟩,(R Z2588 u116 116),Z3614⟩,⟨⟨Z921,Z5089,Z921,Z921⟩,⟨(R u99 (R Z1814 u97 97) 99),(R (R Z6968 u21 21) u85 85),(R u99 (R Z1814 u97 97) 99),(R u99 (R Z1814 u97 97) 99)⟩,Z2838,Z3891⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u97 97),Z4470,(R (R u65 Z34 65) u97 97),(R (R u65 Z34 65) u97 97)⟩,⟨Z1183,Z5443,Z1183,Z1183⟩,⟨(R u108 Z2144 108),(R (R Z7442 u16 16) u80 80),(R u108 Z2144 108),(R u108 Z2144 108)⟩,Z3181⟩,⟨⟨(R Z297 u72 72),(R (R Z4754 u8 8) u72 72),(R Z297 u72 72),(R Z297 u72 72)⟩,⟨(R u91 Z1428 91),(R Z5807 u56 56),(R u91 Z1428 91),(R u91 Z1428 91)⟩,Z2367,Z3322⟩,⟨⟨Z681,(R (R Z4849 u8 8) u72 72),Z681,Z681⟩,⟨(R u27 Z1572 27),(R (R Z6812 u21 21) u85 85),(R u27 Z1572 27),(R u27 Z1572 27)⟩,(R u52 Z2662 52),Z3694⟩,⟨⟨(R u27 Z941 27),Z5159,(R u27 Z941 27),(R u27 Z941 27)⟩,⟨(R u108 Z1859 108),(R (R Z7071 u16 16) u80 80),(R u108 Z1859 108),(R u108 Z1859 108)⟩,Z2900,(R (R Z4026 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4550,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R (R Z1227 u8 8) u56 56),(R Z5504 u56 56),(R (R Z1227 u8 8) u56 56),(R (R Z1227 u8 8) u56 56)⟩,⟨(R u108 Z2253 108),(R (R Z7490 u21 21) u85 85),(R u108 Z2253 108),(R u108 Z2253 108)⟩,Z3205⟩,⟨⟨(R (R Z455 u74 74) u89 89),(R (R Z4781 u8 8) u72 72),(R (R Z455 u74 74) u89 89),(R (R Z455 u74 74) u89 89)⟩,⟨Z1501,Z5860,Z1501,Z1501⟩,(R u47 Z2406 47),Z3382⟩,⟨⟨(R u47 Z737 47),(R (R Z4876 u8 8) u72 72),(R u47 Z737 47),(R u47 Z737 47)⟩,⟨(R Z1629 u16 16),Z6873,(R Z1629 u16 16),(R Z1629 u16 16)⟩,Z2771,Z3810⟩,⟨⟨Z1016,Z5202,Z1016,Z1016⟩,⟨(R u101 Z1932 101),(R (R Z7099 u21 21) u85 85),(R u101 Z1932 101),(R u101 Z1932 101)⟩,(R u121 Z2940 121),Z4114⟩⟩,⟨⟨⟨(R Z162 u8 8),(R Z4634 u56 56),(R Z162 u8 8),(R Z162 u8 8)⟩,⟨(R Z1329 u25 25),(R Z5676 u56 56),(R Z1329 u25 25),(R Z1329 u25 25)⟩,⟨(R u108 Z2270 108),(R (R Z7572 u21 21) u85 85),(R u108 Z2270 108),(R u108 Z2270 108)⟩,(R (R Z3263 u111 111) u123 123)⟩,⟨⟨(R u91 Z554 91),(R (R Z4800 u8 8) u72 72),(R u91 Z554 91),(R u91 Z554 91)⟩,⟨Z1518,Z6734,Z1518,Z1518⟩,(R u121 Z2532 121),Z3512⟩,⟨⟨Z887,(R (R Z4901 u8 8) u72 72),Z887,Z887⟩,⟨Z1726,(R (R Z6935 u16 16) u80 80),Z1726,Z1726⟩,Z2796,Z3860⟩,⟨⟨Z1109,Z5367,Z1109,Z1109⟩,⟨(R u101 (R u99 Z1985 99) 101),(R (R Z7307 u21 21) u85 85),(R u101 (R u99 Z1985 99) 101),(R u101 (R u99 Z1985 99) 101)⟩,(R u121 Z2978 121),Z4206⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z4414,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R Z1143 u85 85),(R Z5408 u56 56),(R Z1143 u85 85),(R Z1143 u85 85)⟩,⟨(R Z2063 u72 72),(R (R (R (R Z7415 u16 16) u21 21) u80 80) u85 85),(R Z2063 u72 72),(R Z2063 u72 72)⟩,(R u121 Z3143 121)⟩,⟨⟨(R u101 (R u65 Z227 65) 101),Z4726,(R u101 (R u65 Z227 65) 101),(R u101 (R u65 Z227 65) 101)⟩,⟨(R u27 Z1398 27),Z5774,(R u27 Z1398 27),(R u27 Z1398 27)⟩,⟨Z2342,Z7633,Z2342,Z2342⟩,Z3303⟩,⟨⟨Z663,(R (R Z4831 u8 8) u72 72),Z663,Z663⟩,⟨Z1550,(R (R Z6791 u16 16) u80 80),Z1550,Z1550⟩,(R Z2593 u116 116),Z3632⟩,⟨⟨Z925,(R Z5111 u56 56),Z925,Z925⟩,⟨(R u52 Z1830 52),Z6986,(R u52 Z1830 52),(R u52 Z1830 52)⟩,Z2850,(R (R Z3986 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4486,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R Z1195 u85 85),Z5457,(R Z1195 u85 85),(R Z1195 u85 85)⟩,⟨(R u108 Z2155 108),(R (R Z7451 u16 16) u80 80),(R u108 Z2155 108),(R u108 Z2155 108)⟩,Z3192⟩,⟨⟨(R Z323 u8 8),(R (R Z4758 u8 8) u72 72),(R Z323 u8 8),(R Z323 u8 8)⟩,⟨(R (R Z1468 u21 21) u25 25),(R Z5834 u56 56),(R (R Z1468 u21 21) u25 25),(R (R Z1468 u21 21) u25 25)⟩,Z2376,Z3339⟩,⟨⟨Z691,(R (R Z4857 u8 8) u72 72),Z691,Z691⟩,⟨(R u91 Z1586 91),Z6819,(R u91 Z1586 91),(R u91 Z1586 91)⟩,(R (R u52 Z2670 52) u56 56),Z3719⟩,⟨⟨(R u91 Z970 91),Z5172,(R u91 Z970 91),(R u91 Z970 91)⟩,⟨(R (R u37 Z1888 37) u38 38),(R (R Z7079 u16 16) u80 80),(R (R u37 Z1888 37) u38 38),(R (R u37 Z1888 37) u38 38)⟩,(R Z2907 u116 116),(R (R Z4046 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u1 Z89 1),Z4582,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z1236,Z5508,Z1236,Z1236⟩,⟨(R u108 Z2257 108),(R (R Z7498 u21 21) u85 85),(R u108 Z2257 108),(R u108 Z2257 108)⟩,Z3209⟩,⟨⟨(R u10 Z475 10),(R (R Z4785 u8 8) u72 72),(R u10 Z475 10),(R u10 Z475 10)⟩,⟨Z1505,(R Z5864 u56 56),Z1505,Z1505⟩,(R u47 Z2438 47),Z3388⟩,⟨⟨Z764,(R (R Z4886 u8 8) u72 72),Z764,Z764⟩,⟨Z1643,(R (R Z6888 u21 21) u85 85),Z1643,Z1643⟩,(R Z2778 u38 38),Z3816⟩,⟨⟨Z1027,Z5302,Z1027,Z1027⟩,⟨(R u101 Z1936 101),Z7108,(R u101 Z1936 101),(R u101 Z1936 101)⟩,(R u57 Z2947 57),Z4138⟩⟩,⟨⟨⟨(R Z167 u8 8),Z4654,(R Z167 u8 8),(R Z167 u8 8)⟩,⟨(R (R Z1354 u74 74) u89 89),(R Z5713 u56 56),(R (R Z1354 u74 74) u89 89),(R (R Z1354 u74 74) u89 89)⟩,⟨(R u108 Z2274 108),(R (R Z7580 u21 21) u85 85),(R u108 Z2274 108),(R u108 Z2274 108)⟩,Z3268⟩,⟨⟨Z565,(R (R Z4804 u8 8) u72 72),Z565,Z565⟩,⟨Z1530,Z6742,Z1530,Z1530⟩,(R u52 Z2545 52),Z3550⟩,⟨⟨Z901,(R Z5053 u56 56),Z901,Z901⟩,⟨(R Z1737 u38 38),(R (R Z6943 u16 16) u80 80),(R Z1737 u38 38),(R Z1737 u38 38)⟩,Z2802,Z3868⟩,⟨⟨Z1113,Z5372,Z1113,Z1113⟩,⟨(R u101 (R u99 Z1997 99) 101),(R (R Z7322 u21 21) u85 85),(R u101 (R u99 Z1997 99) 101),(R u101 (R u99 Z1997 99) 101)⟩,(R u121 Z2982 121),Z4250⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4434,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1147,(R Z5414 u56 56),Z1147,Z1147⟩,⟨(R u121 Z2100 121),(R (R (R (R Z7422 u16 16) u21 21) u80 80) u85 85),(R u121 Z2100 121),(R u121 Z2100 121)⟩,Z3155⟩,⟨⟨(R (R Z269 u8 8) u38 38),(R (R Z4740 u8 8) u72 72),(R (R Z269 u8 8) u38 38),(R (R Z269 u8 8) u38 38)⟩,⟨(R u27 Z1404 27),(R Z5779 u56 56),(R u27 Z1404 27),(R u27 Z1404 27)⟩,⟨(R Z2351 u38 38),Z7742,(R Z2351 u38 38),(R Z2351 u38 38)⟩,Z3310⟩,⟨⟨Z669,(R (R Z4838 u8 8) u72 72),Z669,Z669⟩,⟨(R u27 Z1554 27),Z6795,(R u27 Z1554 27),(R u27 Z1554 27)⟩,(R (R Z2642 u116 116) u123 123),Z3639⟩,⟨⟨Z929,(R Z5134 u56 56),Z929,Z929⟩,⟨(R u99 Z1845 99),Z7000,(R u99 Z1845 99),(R u99 Z1845 99)⟩,Z2858,(R (R Z3998 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u1 Z42 1),Z4518,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R Z1200 u85 85),Z5463,(R Z1200 u85 85),(R Z1200 u85 85)⟩,⟨Z2170,(R (R Z7467 u16 16) u80 80),Z2170,Z2170⟩,Z3197⟩,⟨⟨(R Z349 u72 72),(R (R Z4762 u8 8) u72 72),(R Z349 u72 72),(R Z349 u72 72)⟩,⟨Z1477,(R Z5847 u56 56),Z1477,Z1477⟩,Z2380,Z3353⟩,⟨⟨Z717,(R (R Z4862 u8 8) u72 72),Z717,Z717⟩,⟨(R u91 Z1596 91),Z6829,(R u91 Z1596 91),(R u91 Z1596 91)⟩,(R Z2722 u21 21),Z3747⟩,⟨⟨(R u91 Z980 91),(R Z5179 u56 56),(R u91 Z980 91),(R u91 Z980 91)⟩,⟨(R u101 Z1893 101),Z7083,(R u101 Z1893 101),(R u101 Z1893 101)⟩,(R u57 Z2915 57),Z4078⟩⟩,⟨⟨⟨(R u99 (R u65 Z118 65) 99),Z4598,(R u99 (R u65 Z118 65) 99),(R u99 (R u65 Z118 65) 99)⟩,⟨(R Z1248 u72 72),(R Z5568 u56 56),(R Z1248 u72 72),(R Z1248 u72 72)⟩,⟨(R u108 Z2261 108),Z7506,(R u108 Z2261 108),(R u108 Z2261 108)⟩,(R Z3233 u59 59)⟩,⟨⟨Z512,(R (R Z4792 u8 8) u72 72),Z512,Z512⟩,⟨Z1509,(R (R Z6716 u16 16) u80 80),Z1509,Z1509⟩,(R u108 Z2473 108),Z3434⟩,⟨⟨(R (R Z774 u80 80) u111 111),(R (R Z4891 u8 8) u72 72),(R (R Z774 u80 80) u111 111),(R (R Z774 u80 80) u111 111)⟩,⟨(R Z1653 u80 80),(R (R Z6917 u16 16) u80 80),(R Z1653 u80 80),(R Z1653 u80 80)⟩,Z2783,Z3822⟩,⟨⟨(R Z1038 u116 116),Z5320,(R Z1038 u116 116),(R Z1038 u116 116)⟩,⟨(R u101 Z1940 101),Z7131,(R u101 Z1940 101),(R u101 Z1940 101)⟩,(R u57 Z2952 57),Z4154⟩⟩,⟨⟨⟨Z182,Z4669,Z182,Z182⟩,⟨(R (R Z1358 u74 74) u89 89),Z5736,(R (R Z1358 u74 74) u89 89),(R (R Z1358 u74 74) u89 89)⟩,⟨(R u37 Z2285 37),(R (R Z7587 u21 21) u85 85),(R u37 Z2285 37),(R u37 Z2285 37)⟩,Z3276⟩,⟨⟨(R u108 Z600 108),(R (R Z4810 u8 8) u72 72),(R u108 Z600 108),(R u108 Z600 108)⟩,⟨Z1538,(R (R Z6766 u21 21) u85 85),Z1538,Z1538⟩,Z2560,Z3572⟩,⟨⟨Z909,Z5072,Z909,Z909⟩,⟨(R Z1760 u97 97),Z6947,(R Z1760 u97 97),(R Z1760 u97 97)⟩,Z2806,Z3876⟩,⟨⟨(R Z1120 u21 21),Z5379,(R Z1120 u21 21),(R Z1120 u21 21)⟩,⟨(R (R Z2033 u8 8) u38 38),Z7333,(R (R Z2033 u8 8) u38 38),(R (R Z2033 u8 8) u38 38)⟩,(R u108 Z3094 108),Z4278⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4450,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1158,Z5432,Z1158,Z1158⟩,⟨(R Z2112 u97 97),(R (R Z7431 u16 16) u80 80),(R Z2112 u97 97),(R Z2112 u97 97)⟩,Z3173⟩,⟨⟨Z293,(R (R Z4750 u8 8) u72 72),Z293,Z293⟩,⟨(R u91 Z1424 91),(R Z5785 u56 56),(R u91 Z1424 91),(R u91 Z1424 91)⟩,⟨Z2358,Z7807,Z2358,Z2358⟩,Z3314⟩,⟨⟨(R u10 Z677 10),(R (R Z4843 u8 8) u72 72),(R u10 Z677 10),(R u10 Z677 10)⟩,⟨(R u27 Z1564 27),(R (R Z6806 u21 21) u85 85),(R u27 Z1564 27),(R u27 Z1564 27)⟩,(R u52 Z2655 52),Z3689⟩,⟨⟨Z933,Z5147,Z933,Z933⟩,⟨(R u99 Z1851 99),Z7054,(R u99 Z1851 99),(R u99 Z1851 99)⟩,Z2893,(R (R Z4011 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4534,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1206,Z5492,Z1206,Z1206⟩,⟨(R u99 Z2211 99),(R (R Z7486 u16 16) u80 80),(R u99 Z2211 99),(R u99 Z2211 99)⟩,Z3201⟩,⟨⟨(R u10 (R u1 Z411 1) 10),(R (R Z4767 u8 8) u72 72),(R u10 (R u1 Z411 1) 10),(R u10 (R u1 Z411 1) 10)⟩,⟨(R (R Z1495 u85 85) u89 89),Z5851,(R (R Z1495 u85 85) u89 89),(R (R Z1495 u85 85) u89 89)⟩,(R u47 Z2392 47),Z3375⟩,⟨⟨(R Z721 u80 80),(R (R Z4867 u8 8) u72 72),(R Z721 u80 80),(R Z721 u80 80)⟩,⟨Z1606,Z6857,Z1606,Z1606⟩,(R u101 Z2738 101),Z3756⟩,⟨⟨(R u52 Z1002 52),(R Z5187 u56 56),(R u52 Z1002 52),(R u52 Z1002 52)⟩,⟨(R u101 Z1901 101),Z7094,(R u101 Z1901 101),(R u101 Z1901 101)⟩,(R u121 Z2931 121),Z4094⟩⟩,⟨⟨⟨(R u99 (R u65 Z129 65) 99),Z4618,(R u99 (R u65 Z129 65) 99),(R u99 (R u65 Z129 65) 99)⟩,⟨(R Z1252 u72 72),Z5596,(R Z1252 u72 72),(R Z1252 u72 72)⟩,⟨(R u108 Z2266 108),Z7554,(R u108 Z2266 108),(R u108 Z2266 108)⟩,(R (R Z3258 u111 111) u123 123)⟩,⟨⟨(R u91 Z544 91),(R (R Z4796 u8 8) u72 72),(R u91 Z544 91),(R u91 Z544 91)⟩,⟨Z1513,Z6728,Z1513,Z1513⟩,(R u121 Z2516 121),Z3489⟩,⟨⟨(R u65 Z866 65),(R (R Z4896 u8 8) u72 72),(R u65 Z866 65),(R u65 Z866 65)⟩,⟨(R Z1657 u80 80),Z6931,(R Z1657 u80 80),(R Z1657 u80 80)⟩,Z2792,Z3835⟩,⟨⟨Z1095,(R Z5348 u56 56),Z1095,Z1095⟩,⟨(R u37 Z1962 37),(R (R Z7296 u16 16) u80 80),(R u37 Z1962 37),(R u37 Z1962 37)⟩,(R u121 Z2974 121),(R Z4174 u56 56)⟩⟩,⟨⟨⟨(R Z189 u72 72),Z4686,(R Z189 u72 72),(R Z189 u72 72)⟩,⟨(R u91 Z1381 91),(R Z5748 u56 56),(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨(R u101 Z2310 101),(R (R Z7595 u21 21) u85 85),(R u101 Z2310 101),(R u101 Z2310 101)⟩,(R Z3285 u56 56)⟩,⟨⟨Z621,(R (R Z4819 u8 8) u72 72),Z621,Z621⟩,⟨Z1542,(R (R Z6779 u16 16) u80 80),Z1542,Z1542⟩,Z2584,Z3591⟩,⟨⟨Z914,Z5082,Z914,Z914⟩,⟨(R u99 Z1799 99),(R (R Z6960 u21 21) u85 85),(R u99 Z1799 99),(R u99 Z1799 99)⟩,(R Z2830 u56 56),Z3882⟩,⟨⟨Z1135,Z5397,Z1135,Z1135⟩,⟨Z2049,(R (R Z7401 u16 16) u80 80),Z2049,Z2049⟩,(R u57 Z3106 57),Z4310⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z4370,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z1140,Z5403,Z1140,Z1140⟩,⟨(R Z2060 u72 72),(R (R (R (R Z7411 u16 16) u21 21) u80 80) u85 85),(R Z2060 u72 72),(R Z2060 u72 72)⟩,(R u121 Z3137 121)⟩,⟨⟨(R u37 (R u1 Z201 1) 37),(R Z4714 u56 56),(R u37 (R u1 Z201 1) 37),(R u37 (R u1 Z201 1) 37)⟩,⟨Z1394,Z5755,Z1394,Z1394⟩,⟨Z2329,(R (R Z7621 u21 21) u85 85),Z2329,Z2329⟩,Z3299⟩,⟨⟨Z654,(R (R Z4826 u8 8) u72 72),Z654,Z654⟩,⟨Z1547,(R (R Z6785 u16 16) u80 80),Z1547,Z1547⟩,(R Z2589 u116 116),Z3616⟩,⟨⟨Z922,Z5090,Z922,Z922⟩,⟨(R u99 (R Z1815 u97 97) 99),(R (R Z6969 u21 21) u85 85),(R u99 (R Z1815 u97 97) 99),(R u99 (R Z1815 u97 97) 99)⟩,Z2839,(R (R Z3974 u8 8) u72 72)⟩⟩,⟨⟨⟨Z35,Z4474,Z35,Z35⟩,⟨Z1184,(R Z5450 u56 56),Z1184,Z1184⟩,⟨(R u108 Z2145 108),(R (R Z7445 u16 16) u80 80),(R u108 Z2145 108),(R u108 Z2145 108)⟩,Z3182⟩,⟨⟨Z298,(R (R Z4755 u8 8) u72 72),Z298,Z298⟩,⟨(R u91 Z1429 91),(R Z5811 u56 56),(R u91 Z1429 91),(R u91 Z1429 91)⟩,Z2369,Z3326⟩,⟨⟨(R u10 Z688 10),(R (R Z4852 u8 8) u72 72),(R u10 Z688 10),(R u10 Z688 10)⟩,⟨(R u91 Z1580 91),(R (R Z6815 u21 21) u85 85),(R u91 Z1580 91),(R u91 Z1580 91)⟩,(R u52 Z2663 52),Z3696⟩,⟨⟨(R u27 Z945 27),(R Z5161 u56 56),(R u27 Z945 27),(R u27 Z945 27)⟩,⟨(R u108 Z1862 108),(R (R Z7072 u16 16) u80 80),(R u108 Z1862 108),(R u108 Z1862 108)⟩,Z2901,(R (R (R Z4034 u8 8) u56 56) u72 72)⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4554,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1231,(R Z5505 u56 56),Z1231,Z1231⟩,⟨(R u108 Z2254 108),(R (R Z7491 u21 21) u85 85),(R u108 Z2254 108),(R u108 Z2254 108)⟩,Z3206⟩,⟨⟨(R u10 Z463 10),(R (R Z4782 u8 8) u72 72),(R u10 Z463 10),(R u10 Z463 10)⟩,⟨Z1502,Z5861,Z1502,Z1502⟩,(R u47 Z2407 47),Z3384⟩,⟨⟨(R u47 Z739 47),(R (R Z4882 u8 8) u72 72),(R u47 Z739 47),(R u47 Z739 47)⟩,⟨Z1634,Z6882,Z1634,Z1634⟩,(R (R Z2774 u38 38) u56 56),Z3811⟩,⟨⟨Z1018,(R Z5204 u56 56),Z1018,Z1018⟩,⟨(R u101 Z1933 101),(R (R Z7101 u21 21) u85 85),(R u101 Z1933 101),(R u101 Z1933 101)⟩,(R u121 Z2942 121),Z4118⟩⟩,⟨⟨⟨(R Z163 u8 8),Z4642,(R Z163 u8 8),(R Z163 u8 8)⟩,⟨Z1344,(R Z5698 u56 56),Z1344,Z1344⟩,⟨(R u108 Z2271 108),(R (R Z7575 u21 21) u85 85),(R u108 Z2271 108),(R u108 Z2271 108)⟩,Z3264⟩,⟨⟨(R u91 Z555 91),(R (R Z4801 u8 8) u72 72),(R u91 Z555 91),(R u91 Z555 91)⟩,⟨Z1520,(R (R Z6735 u21 21) u85 85),Z1520,Z1520⟩,(R Z2537 u97 97),Z3531⟩,⟨⟨Z894,(R (R Z4902 u8 8) u72 72),Z894,Z894⟩,⟨(R Z1733 u38 38),(R (R Z6936 u16 16) u80 80),(R Z1733 u38 38),(R Z1733 u38 38)⟩,Z2797,Z3861⟩,⟨⟨Z1110,(R Z5369 u56 56),Z1110,Z1110⟩,⟨(R u101 Z1987 101),Z7308,(R u101 Z1987 101),(R u101 Z1987 101)⟩,(R u121 Z2979 121),Z4210⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z4422,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R Z1144 u85 85),Z5409,(R Z1144 u85 85),(R Z1144 u85 85)⟩,⟨(R u57 Z2067 57),(R (R (R (R Z7417 u16 16) u21 21) u80 80) u85 85),(R u57 Z2067 57),(R u57 Z2067 57)⟩,(R u121 Z3144 121)⟩,⟨⟨(R u101 (R u65 Z233 65) 101),Z4730,(R u101 (R u65 Z233 65) 101),(R u101 (R u65 Z233 65) 101)⟩,⟨(R u27 Z1400 27),(R Z5775 u56 56),(R u27 Z1400 27),(R u27 Z1400 27)⟩,⟨Z2345,Z7644,Z2345,Z2345⟩,Z3306⟩,⟨⟨Z665,(R (R (R Z4834 u8 8) u56 56) u72 72),Z665,Z665⟩,⟨Z1551,(R (R Z6792 u16 16) u80 80),Z1551,Z1551⟩,Z2594,Z3633⟩,⟨⟨Z926,Z5115,Z926,Z926⟩,⟨Z1831,Z6990,Z1831,Z1831⟩,Z2853,(R (R Z3987 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4506,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R Z1196 u85 85),(R Z5460 u56 56),(R Z1196 u85 85),(R Z1196 u85 85)⟩,⟨(R u108 Z2157 108),(R (R Z7452 u16 16) u80 80),(R u108 Z2157 108),(R u108 Z2157 108)⟩,Z3193⟩,⟨⟨Z343,(R (R Z4759 u8 8) u72 72),Z343,Z343⟩,⟨(R (R Z1469 u21 21) u25 25),Z5840,(R (R Z1469 u21 21) u25 25),(R (R Z1469 u21 21) u25 25)⟩,Z2377,Z3341⟩,⟨⟨Z705,(R (R Z4858 u8 8) u72 72),Z705,Z705⟩,⟨(R u91 Z1590 91),Z6821,(R u91 Z1590 91),(R u91 Z1590 91)⟩,Z2700,Z3742⟩,⟨⟨(R u91 Z971 91),(R Z5174 u56 56),(R u91 Z971 91),(R u91 Z971 91)⟩,⟨(R u101 Z1889 101),(R (R Z7080 u16 16) u80 80),(R u101 Z1889 101),(R u101 Z1889 101)⟩,(R Z2908 u116 116),Z4058⟩⟩,⟨⟨⟨(R u65 Z115 65),Z4586,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1240,(R Z5528 u56 56),Z1240,Z1240⟩,⟨(R u108 Z2258 108),(R (R Z7499 u21 21) u85 85),(R u108 Z2258 108),(R u108 Z2258 108)⟩,Z3210⟩,⟨⟨(R u10 Z478 10),(R (R Z4787 u8 8) u72 72),(R u10 Z478 10),(R u10 Z478 10)⟩,⟨Z1506,(R Z5869 u56 56),Z1506,Z1506⟩,(R u47 Z2443 47),Z3390⟩,⟨⟨(R Z771 u80 80),(R (R Z4887 u8 8) u72 72),(R Z771 u80 80),(R Z771 u80 80)⟩,⟨Z1645,Z6890,Z1645,Z1645⟩,(R (R Z2779 u38 38) u56 56),Z3817⟩,⟨⟨Z1029,(R Z5307 u56 56),Z1029,Z1029⟩,⟨(R u101 Z1937 101),Z7112,(R u101 Z1937 101),(R u101 Z1937 101)⟩,(R u57 Z2948 57),Z4142⟩⟩,⟨⟨⟨Z175,(R Z4658 u56 56),Z175,Z175⟩,⟨(R Z1355 u89 89),Z5732,(R Z1355 u89 89),(R Z1355 u89 89)⟩,⟨(R u108 Z2275 108),(R (R Z7582 u21 21) u85 85),(R u108 Z2275 108),(R u108 Z2275 108)⟩,Z3270⟩,⟨⟨(R u10 Z567 10),(R (R Z4806 u8 8) u72 72),(R u10 Z567 10),(R u10 Z567 10)⟩,⟨Z1533,Z6746,Z1533,Z1533⟩,(R u52 Z2553 52),Z3563⟩,⟨⟨Z904,Z5065,Z904,Z904⟩,⟨Z1752,(R (R Z6944 u16 16) u80 80),Z1752,Z1752⟩,Z2803,Z3873⟩,⟨⟨Z1114,Z5376,Z1114,Z1114⟩,⟨(R u101 Z2000 101),(R (R Z7324 u21 21) u85 85),(R u101 Z2000 101),(R u101 Z2000 101)⟩,Z2998,Z4262⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4438,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1148,Z5415,Z1148,Z1148⟩,⟨(R u121 Z2102 121),(R (R Z7424 u16 16) u80 80),(R u121 Z2102 121),(R u121 Z2102 121)⟩,Z3158⟩,⟨⟨(R (R Z270 u8 8) u38 38),(R (R Z4741 u8 8) u72 72),(R (R Z270 u8 8) u38 38),(R (R Z270 u8 8) u38 38)⟩,⟨(R u91 Z1421 91),Z5780,(R u91 Z1421 91),(R u91 Z1421 91)⟩,⟨(R Z2353 u38 38),Z7747,(R Z2353 u38 38),(R Z2353 u38 38)⟩,Z3311⟩,⟨⟨Z670,(R (R Z4839 u8 8) u72 72),Z670,Z670⟩,⟨(R u27 Z1558 27),Z6796,(R u27 Z1558 27),(R u27 Z1558 27)⟩,(R u52 Z2649 52),Z3641⟩,⟨⟨Z930,Z5136,Z930,Z930⟩,⟨(R u108 (R u99 Z1846 99) 108),Z7010,(R u108 (R u99 Z1846 99) 108),(R u108 (R u99 Z1846 99) 108)⟩,Z2887,(R (R Z4002 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u10 (R u1 Z43 1) 10),Z4522,(R u10 (R u1 Z43 1) 10),(R u10 (R u1 Z43 1) 10)⟩,⟨Z1201,Z5467,Z1201,Z1201⟩,⟨(R (R (R Z2194 u35 35) u44 44) u59 59),(R (R Z7476 u16 16) u80 80),(R (R (R Z2194 u35 35) u44 44) u59 59),(R (R (R Z2194 u35 35) u44 44) u59 59)⟩,Z3198⟩,⟨⟨(R Z350 u72 72),(R (R (R Z4764 u8 8) u56 56) u72 72),(R Z350 u72 72),(R Z350 u72 72)⟩,⟨Z1483,(R Z5848 u56 56),Z1483,Z1483⟩,Z2381,Z3359⟩,⟨⟨(R (R Z718 u74 74) u80 80),(R (R (R Z4864 u8 8) u56 56) u72 72),(R (R Z718 u74 74) u80 80),(R (R Z718 u74 74) u80 80)⟩,⟨(R u91 Z1597 91),Z6840,(R u91 Z1597 91),(R u91 Z1597 91)⟩,(R u101 Z2729 101),Z3749⟩,⟨⟨(R u91 Z982 91),Z5180,(R u91 Z982 91),(R u91 Z982 91)⟩,⟨(R u101 Z1895 101),Z7084,(R u101 Z1895 101),(R u101 Z1895 101)⟩,(R u57 Z2917 57),Z4082⟩⟩,⟨⟨⟨(R u65 Z125 65),Z4602,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z1249,(R Z5582 u56 56),Z1249,Z1249⟩,⟨(R u108 Z2262 108),Z7512,(R u108 Z2262 108),(R u108 Z2262 108)⟩,Z3239⟩,⟨⟨(R u27 Z518 27),(R (R Z4793 u8 8) u72 72),(R u27 Z518 27),(R u27 Z518 27)⟩,⟨Z1510,(R (R Z6718 u21 21) u85 85),Z1510,Z1510⟩,Z2475,Z3441⟩,⟨⟨(R (R Z775 u80 80) u111 111),(R (R Z4892 u8 8) u72 72),(R (R Z775 u80 80) u111 111),(R (R Z775 u80 80) u111 111)⟩,⟨Z1654,Z6922,Z1654,Z1654⟩,Z2784,Z3823⟩,⟨⟨(R Z1039 u116 116),Z5321,(R Z1039 u116 116),(R Z1039 u116 116)⟩,⟨(R u101 Z1941 101),Z7136,(R u101 Z1941 101),(R u101 Z1941 101)⟩,(R u57 Z2953 57),Z4162⟩⟩,⟨⟨⟨Z183,Z4670,Z183,Z183⟩,⟨(R (R u27 (R Z1377 u25 25) 27) u59 59),Z5737,(R (R u27 (R Z1377 u25 25) 27) u59 59),(R (R u27 (R Z1377 u25 25) 27) u59 59)⟩,⟨(R u47 (R u37 Z2290 37) 47),(R (R Z7589 u21 21) u85 85),(R u47 (R u37 Z2290 37) 47),(R u47 (R u37 Z2290 37) 47)⟩,Z3277⟩,⟨⟨(R u108 Z611 108),(R (R Z4811 u8 8) u72 72),(R u108 Z611 108),(R u108 Z611 108)⟩,⟨Z1539,Z6768,Z1539,Z1539⟩,Z2573,Z3574⟩,⟨⟨Z910,Z5078,Z910,Z910⟩,⟨(R Z1761 u97 97),Z6948,(R Z1761 u97 97),(R Z1761 u97 97)⟩,Z2824,Z3879⟩,⟨⟨Z1132,Z5383,Z1132,Z1132⟩,⟨(R (R (R Z2034 u8 8) u38 38) u56 56),Z7354,(R (R (R Z2034 u8 8) u38 38) u56 56),(R (R (R Z2034 u8 8) u38 38) u56 56)⟩,(R u108 Z3097 108),Z4286⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R Z4454 u56 56),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1180,Z5436,Z1180,Z1180⟩,⟨Z2117,(R (R Z7432 u16 16) u80 80),Z2117,Z2117⟩,Z3174⟩,⟨⟨(R Z294 u72 72),(R (R Z4751 u8 8) u72 72),(R Z294 u72 72),(R Z294 u72 72)⟩,⟨(R u91 Z1425 91),Z5796,(R u91 Z1425 91),(R u91 Z1425 91)⟩,Z2359,Z3315⟩,⟨⟨(R u10 Z678 10),(R (R (R Z4845 u8 8) u56 56) u72 72),(R u10 Z678 10),(R u10 Z678 10)⟩,⟨(R u27 Z1565 27),(R (R Z6807 u21 21) u85 85),(R u27 Z1565 27),(R u27 Z1565 27)⟩,(R u52 Z2656 52),Z3690⟩,⟨⟨Z934,Z5150,Z934,Z934⟩,⟨(R u108 (R u99 Z1853 99) 108),(R (R Z7068 u16 16) u80 80),(R u108 (R u99 Z1853 99) 108),(R u108 (R u99 Z1853 99) 108)⟩,Z2894,(R (R Z4014 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z4538 u56 56),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1212,Z5493,Z1212,Z1212⟩,⟨(R u108 Z2250 108),(R (R Z7487 u16 16) u80 80),(R u108 Z2250 108),(R u108 Z2250 108)⟩,Z3202⟩,⟨⟨(R u65 Z443 65),(R (R Z4774 u8 8) u72 72),(R u65 Z443 65),(R u65 Z443 65)⟩,⟨(R (R Z1498 u85 85) u89 89),Z5852,(R (R Z1498 u85 85) u89 89),(R (R Z1498 u85 85) u89 89)⟩,(R u47 Z2401 47),Z3376⟩,⟨⟨(R Z722 u74 74),(R (R Z4869 u8 8) u72 72),(R Z722 u74 74),(R Z722 u74 74)⟩,⟨Z1621,Z6862,Z1621,Z1621⟩,(R u101 Z2740 101),Z3757⟩,⟨⟨(R u52 Z1005 52),(R Z5188 u56 56),(R u52 Z1005 52),(R u52 Z1005 52)⟩,⟨(R u101 Z1902 101),(R (R Z7095 u21 21) u85 85),(R u101 Z1902 101),(R u101 Z1902 101)⟩,(R u121 Z2932 121),Z4098⟩⟩,⟨⟨⟨(R u99 (R u65 Z130 65) 99),Z4622,(R u99 (R u65 Z130 65) 99),(R u99 (R u65 Z130 65) 99)⟩,⟨(R Z1253 u72 72),Z5606,(R Z1253 u72 72),(R Z1253 u72 72)⟩,⟨(R u108 Z2267 108),(R (R Z7567 u21 21) u85 85),(R u108 Z2267 108),(R u108 Z2267 108)⟩,(R Z3259 u123 123)⟩,⟨⟨(R u91 Z546 91),(R (R Z4797 u8 8) u72 72),(R u91 Z546 91),(R u91 Z546 91)⟩,⟨Z1514,Z6730,Z1514,Z1514⟩,(R u121 Z2519 121),Z3491⟩,⟨⟨(R u65 Z872 65),(R (R (R Z4898 u8 8) u56 56) u72 72),(R u65 Z872 65),(R u65 Z872 65)⟩,⟨(R Z1658 u80 80),(R (R Z6932 u16 16) u80 80),(R Z1658 u80 80),(R Z1658 u80 80)⟩,Z2793,Z3854⟩,⟨⟨Z1106,Z5352,Z1106,Z1106⟩,⟨(R u47 (R u37 Z1972 37) 47),(R (R Z7297 u16 16) u80 80),(R u47 (R u37 Z1972 37) 47),(R u47 (R u37 Z1972 37) 47)⟩,(R u121 Z2975 121),Z4178⟩⟩,⟨⟨⟨(R Z190 u72 72),Z4690,(R Z190 u72 72),(R Z190 u72 72)⟩,⟨(R u91 Z1387 91),(R Z5749 u56 56),(R u91 Z1387 91),(R u91 Z1387 91)⟩,⟨(R u101 Z2311 101),(R (R Z7596 u21 21) u85 85),(R u101 Z2311 101),(R u101 Z2311 101)⟩,(R Z3288 u56 56)⟩,⟨⟨Z640,(R (R Z4820 u8 8) u72 72),Z640,Z640⟩,⟨Z1543,(R (R (R (R Z6780 u16 16) u21 21) u80 80) u85 85),Z1543,Z1543⟩,Z2585,Z3594⟩,⟨⟨Z916,(R Z5084 u56 56),Z916,Z916⟩,⟨(R u99 Z1801 99),(R (R Z6961 u21 21) u85 85),(R u99 Z1801 99),(R u99 Z1801 99)⟩,(R Z2831 u56 56),Z3883⟩,⟨⟨Z1136,(R Z5399 u56 56),Z1136,Z1136⟩,⟨Z2051,(R (R Z7405 u16 16) u80 80),Z2051,Z2051⟩,(R u57 Z3112 57),Z4318⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),Z4386,(R u1 Z10 1),(R u1 Z10 1)⟩,⟨Z1141,(R Z5404 u56 56),Z1141,Z1141⟩,⟨(R Z2061 u72 72),(R (R (R (R Z7412 u16 16) u21 21) u80 80) u85 85),(R Z2061 u72 72),(R Z2061 u72 72)⟩,(R u121 Z3138 121)⟩,⟨⟨(R u37 (R u1 Z207 1) 37),(R Z4717 u56 56),(R u37 (R u1 Z207 1) 37),(R u37 (R u1 Z207 1) 37)⟩,⟨(R u27 Z1395 27),(R Z5757 u56 56),(R u27 Z1395 27),(R u27 Z1395 27)⟩,⟨Z2332,(R (R Z7622 u21 21) u85 85),Z2332,Z2332⟩,Z3300⟩,⟨⟨Z656,(R (R Z4827 u8 8) u72 72),Z656,Z656⟩,⟨Z1548,(R (R Z6787 u16 16) u80 80),Z1548,Z1548⟩,(R Z2590 u116 116),Z3619⟩,⟨⟨Z923,(R Z5098 u56 56),Z923,Z923⟩,⟨(R u99 (R Z1817 u97 97) 99),(R (R Z6970 u21 21) u85 85),(R u99 (R Z1817 u97 97) 99),(R u99 (R Z1817 u97 97) 99)⟩,Z2841,(R (R Z3978 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u1 Z36 1),Z4478,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1193,Z5452,Z1193,Z1193⟩,⟨Z2148,(R (R Z7447 u16 16) u80 80),Z2148,Z2148⟩,Z3184⟩,⟨⟨Z300,(R (R Z4756 u8 8) u72 72),Z300,Z300⟩,⟨(R u91 Z1430 91),(R Z5812 u56 56),(R u91 Z1430 91),(R u91 Z1430 91)⟩,Z2371,Z3331⟩,⟨⟨(R u10 Z689 10),(R (R (R Z4855 u8 8) u56 56) u72 72),(R u10 Z689 10),(R u10 Z689 10)⟩,⟨(R u91 Z1584 91),(R (R Z6816 u21 21) u85 85),(R u91 Z1584 91),(R u91 Z1584 91)⟩,(R u52 Z2667 52),Z3716⟩,⟨⟨(R u91 Z964 91),Z5165,(R u91 Z964 91),(R u91 Z964 91)⟩,⟨(R u37 Z1880 37),(R (R Z7074 u16 16) u80 80),(R u37 Z1880 37),(R u37 Z1880 37)⟩,Z2905,(R (R Z4038 u8 8) u72 72)⟩⟩,⟨⟨⟨(R Z87 u74 74),Z4558,(R Z87 u74 74),(R Z87 u74 74)⟩,⟨Z1232,Z5506,Z1232,Z1232⟩,⟨(R u108 Z2255 108),(R (R Z7493 u21 21) u85 85),(R u108 Z2255 108),(R u108 Z2255 108)⟩,Z3207⟩,⟨⟨(R u10 Z471 10),(R (R Z4783 u8 8) u72 72),(R u10 Z471 10),(R u10 Z471 10)⟩,⟨Z1503,Z5862,Z1503,Z1503⟩,Z2435,Z3385⟩,⟨⟨(R u47 Z742 47),(R (R Z4883 u8 8) u72 72),(R u47 Z742 47),(R u47 Z742 47)⟩,⟨Z1636,Z6883,Z1636,Z1636⟩,(R (R Z2776 u38 38) u56 56),Z3813⟩,⟨⟨Z1021,(R Z5281 u56 56),Z1021,Z1021⟩,⟨(R u101 Z1934 101),(R (R Z7104 u21 21) u85 85),(R u101 Z1934 101),(R u101 Z1934 101)⟩,(R (R u121 (R Z2945 u89 89) 121) u123 123),Z4126⟩⟩,⟨⟨⟨(R Z164 u8 8),Z4646,(R Z164 u8 8),(R Z164 u8 8)⟩,⟨Z1348,(R Z5702 u56 56),Z1348,Z1348⟩,⟨(R u108 Z2272 108),(R (R Z7577 u21 21) u85 85),(R u108 Z2272 108),(R u108 Z2272 108)⟩,Z3265⟩,⟨⟨(R u91 Z557 91),(R (R Z4802 u8 8) u72 72),(R u91 Z557 91),(R u91 Z557 91)⟩,⟨Z1527,Z6737,Z1527,Z1527⟩,Z2541,Z3545⟩,⟨⟨Z896,(R (R Z4903 u8 8) u72 72),Z896,Z896⟩,⟨(R Z1734 u38 38),(R (R Z6938 u16 16) u80 80),(R Z1734 u38 38),(R Z1734 u38 38)⟩,Z2800,Z3862⟩,⟨⟨Z1111,Z5370,Z1111,Z1111⟩,⟨(R u101 Z1988 101),Z7309,(R u101 Z1988 101),(R u101 Z1988 101)⟩,(R u121 Z2980 121),Z4226⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z4426,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R Z1145 u85 85),(R Z5412 u56 56),(R Z1145 u85 85),(R Z1145 u85 85)⟩,⟨(R u121 Z2093 121),(R (R (R (R Z7420 u16 16) u21 21) u80 80) u85 85),(R u121 Z2093 121),(R u121 Z2093 121)⟩,(R u121 Z3149 121)⟩,⟨⟨(R u101 (R u65 Z238 65) 101),(R (R Z4733 u8 8) u72 72),(R u101 (R u65 Z238 65) 101),(R u101 (R u65 Z238 65) 101)⟩,⟨(R u27 Z1401 27),Z5776,(R u27 Z1401 27),(R u27 Z1401 27)⟩,⟨Z2348,Z7646,Z2348,Z2348⟩,Z3308⟩,⟨⟨Z666,(R (R Z4836 u8 8) u72 72),Z666,Z666⟩,⟨Z1552,(R (R Z6793 u21 21) u85 85),Z1552,Z1552⟩,(R u99 Z2632 99),Z3635⟩,⟨⟨Z927,(R Z5123 u56 56),Z927,Z927⟩,⟨(R u52 Z1834 52),Z6995,(R u52 Z1834 52),(R u52 Z1834 52)⟩,Z2855,(R (R Z3990 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u10 (R u1 Z40 1) 10),Z4510,(R u10 (R u1 Z40 1) 10),(R u10 (R u1 Z40 1) 10)⟩,⟨(R Z1197 u85 85),Z5461,(R Z1197 u85 85),(R Z1197 u85 85)⟩,⟨Z2160,(R (R Z7462 u16 16) u80 80),Z2160,Z2160⟩,Z3194⟩,⟨⟨(R Z347 u72 72),(R (R Z4760 u8 8) u72 72),(R Z347 u72 72),(R Z347 u72 72)⟩,⟨(R Z1470 u25 25),Z5841,(R Z1470 u25 25),(R Z1470 u25 25)⟩,Z2378,Z3351⟩,⟨⟨Z706,(R (R Z4859 u8 8) u72 72),Z706,Z706⟩,⟨(R u91 Z1591 91),Z6823,(R u91 Z1591 91),(R u91 Z1591 91)⟩,(R u37 Z2703 37),Z3743⟩,⟨⟨(R u91 Z973 91),Z5175,(R u91 Z973 91),(R u91 Z973 91)⟩,⟨(R u101 Z1891 101),(R (R Z7081 u16 16) u80 80),(R u101 Z1891 101),(R u101 Z1891 101)⟩,(R Z2910 u116 116),Z4062⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4590,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1242,(R Z5538 u56 56),Z1242,Z1242⟩,⟨(R u108 Z2259 108),Z7502,(R u108 Z2259 108),(R u108 Z2259 108)⟩,Z3211⟩,⟨⟨(R u10 Z481 10),(R (R Z4788 u8 8) u72 72),(R u10 Z481 10),(R u10 Z481 10)⟩,⟨Z1507,(R Z5870 u56 56),Z1507,Z1507⟩,Z2449,Z3415⟩,⟨⟨(R (R Z772 u80 80) u111 111),(R (R Z4888 u8 8) u72 72),(R (R Z772 u80 80) u111 111),(R (R Z772 u80 80) u111 111)⟩,⟨Z1647,Z6891,Z1647,Z1647⟩,Z2780,Z3818⟩,⟨⟨Z1032,(R Z5308 u56 56),Z1032,Z1032⟩,⟨(R u101 Z1938 101),Z7116,(R u101 Z1938 101),(R u101 Z1938 101)⟩,(R u57 Z2949 57),Z4146⟩⟩,⟨⟨⟨Z176,Z4662,Z176,Z176⟩,⟨(R (R Z1356 u74 74) u89 89),(R Z5734 u56 56),(R (R Z1356 u74 74) u89 89),(R (R Z1356 u74 74) u89 89)⟩,⟨Z2276,(R (R Z7585 u21 21) u85 85),Z2276,Z2276⟩,Z3271⟩,⟨⟨(R u10 Z579 10),(R (R Z4807 u8 8) u72 72),(R u10 Z579 10),(R u10 Z579 10)⟩,⟨Z1535,Z6747,Z1535,Z1535⟩,(R u52 Z2554 52),Z3564⟩,⟨⟨Z905,Z5066,Z905,Z905⟩,⟨Z1755,(R (R Z6945 u16 16) u80 80),Z1755,Z1755⟩,Z2804,Z3874⟩,⟨⟨Z1115,Z5377,Z1115,Z1115⟩,⟨Z2011,(R (R Z7326 u21 21) u85 85),Z2011,Z2011⟩,Z3052,Z4266⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z4442,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1154,Z5417,Z1154,Z1154⟩,⟨(R u121 Z2106 121),(R (R Z7426 u16 16) u80 80),(R u121 Z2106 121),(R u121 Z2106 121)⟩,Z3161⟩,⟨⟨(R (R Z271 u8 8) u38 38),(R (R (R Z4747 u8 8) u56 56) u72 72),(R (R Z271 u8 8) u38 38),(R (R Z271 u8 8) u38 38)⟩,⟨(R u91 Z1422 91),(R Z5783 u56 56),(R u91 Z1422 91),(R u91 Z1422 91)⟩,⟨(R Z2354 u38 38),Z7756,(R Z2354 u38 38),(R Z2354 u38 38)⟩,Z3312⟩,⟨⟨Z671,(R (R Z4840 u8 8) u72 72),Z671,Z671⟩,⟨(R u27 Z1559 27),Z6800,(R u27 Z1559 27),(R u27 Z1559 27)⟩,(R u52 Z2650 52),Z3661⟩,⟨⟨Z931,Z5141,Z931,Z931⟩,⟨(R u99 Z1848 99),Z7015,(R u99 Z1848 99),(R u99 Z1848 99)⟩,Z2888,(R (R Z4006 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u10 (R u1 Z44 1) 10),Z4526,(R u10 (R u1 Z44 1) 10),(R u10 (R u1 Z44 1) 10)⟩,⟨Z1202,(R Z5477 u56 56),Z1202,Z1202⟩,⟨(R u108 (R u99 Z2198 99) 108),(R (R Z7477 u16 16) u80 80),(R u108 (R u99 Z2198 99) 108),(R u108 (R u99 Z2198 99) 108)⟩,Z3199⟩,⟨⟨Z352,(R (R Z4765 u8 8) u72 72),Z352,Z352⟩,⟨Z1489,(R Z5849 u56 56),Z1489,Z1489⟩,(R u47 Z2388 47),Z3372⟩,⟨⟨(R (R Z719 u74 74) u80 80),(R (R Z4865 u8 8) u72 72),(R (R Z719 u74 74) u80 80),(R (R Z719 u74 74) u80 80)⟩,⟨(R u91 Z1598 91),Z6842,(R u91 Z1598 91),(R u91 Z1598 91)⟩,(R u101 Z2732 101),Z3750⟩,⟨⟨Z985,Z5181,Z985,Z985⟩,⟨(R u101 Z1896 101),Z7085,(R u101 Z1896 101),(R u101 Z1896 101)⟩,(R u57 Z2924 57),Z4086⟩⟩,⟨⟨⟨(R u65 Z126 65),(R Z4606 u56 56),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R Z1250 u72 72),Z5587,(R Z1250 u72 72),(R Z1250 u72 72)⟩,⟨(R u108 Z2263 108),Z7516,(R u108 Z2263 108),(R u108 Z2263 108)⟩,Z3246⟩,⟨⟨(R u27 Z522 27),(R (R Z4794 u8 8) u72 72),(R u27 Z522 27),(R u27 Z522 27)⟩,⟨Z1511,Z6719,Z1511,Z1511⟩,(R u108 Z2478 108),Z3443⟩,⟨⟨(R Z776 u111 111),(R (R Z4893 u8 8) u72 72),(R Z776 u111 111),(R Z776 u111 111)⟩,⟨(R Z1655 u80 80),Z6924,(R Z1655 u80 80),(R Z1655 u80 80)⟩,Z2790,Z3824⟩,⟨⟨(R Z1040 u116 116),Z5341,(R Z1040 u116 116),(R Z1040 u116 116)⟩,⟨(R u47 (R u37 Z1960 37) 47),Z7161,(R u47 (R u37 Z1960 37) 47),(R u47 (R u37 Z1960 37) 47)⟩,(R u57 Z2956 57),Z4166⟩⟩,⟨⟨⟨Z187,Z4671,Z187,Z187⟩,⟨(R u91 Z1379 91),Z5741,(R u91 Z1379 91),(R u91 Z1379 91)⟩,⟨(R u47 (R u37 Z2291 37) 47),(R (R Z7591 u21 21) u85 85),(R u47 (R u37 Z2291 37) 47),(R u47 (R u37 Z2291 37) 47)⟩,Z3280⟩,⟨⟨(R (R Z612 u74 74) u80 80),(R (R Z4812 u8 8) u72 72),(R (R Z612 u74 74) u80 80),(R (R Z612 u74 74) u80 80)⟩,⟨Z1540,Z6769,Z1540,Z1540⟩,Z2574,Z3575⟩,⟨⟨Z911,Z5079,Z911,Z911⟩,⟨(R Z1762 u97 97),Z6949,(R Z1762 u97 97),(R Z1762 u97 97)⟩,(R Z2827 u56 56),Z3880⟩,⟨⟨Z1133,(R Z5386 u56 56),Z1133,Z1133⟩,⟨(R (R (R Z2035 u8 8) u38 38) u56 56),(R (R (R (R Z7398 u16 16) u21 21) u80 80) u85 85),(R (R (R Z2035 u8 8) u38 38) u56 56),(R (R (R Z2035 u8 8) u38 38) u56 56)⟩,(R (R Z3100 u116 116) u123 123),Z4290⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z4462,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1181,(R Z5439 u56 56),Z1181,Z1181⟩,⟨(R u10 Z2126 10),(R (R Z7434 u16 16) u80 80),(R u10 Z2126 10),(R u10 Z2126 10)⟩,Z3178⟩,⟨⟨(R Z295 u72 72),(R (R Z4752 u8 8) u72 72),(R Z295 u72 72),(R Z295 u72 72)⟩,⟨(R u91 Z1426 91),(R Z5803 u56 56),(R u91 Z1426 91),(R u91 Z1426 91)⟩,Z2361,Z3316⟩,⟨⟨Z679,(R (R Z4846 u8 8) u72 72),Z679,Z679⟩,⟨(R u27 Z1566 27),(R (R Z6808 u21 21) u85 85),(R u27 Z1566 27),(R u27 Z1566 27)⟩,(R u52 Z2657 52),Z3691⟩,⟨⟨Z935,Z5151,Z935,Z935⟩,⟨(R u108 Z1855 108),(R (R (R (R Z7069 u16 16) u21 21) u80 80) u85 85),(R u108 Z1855 108),(R u108 Z1855 108)⟩,Z2895,(R (R Z4018 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4542,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R (R Z1224 u8 8) u56 56),Z5494,(R (R Z1224 u8 8) u56 56),(R (R Z1224 u8 8) u56 56)⟩,⟨(R u108 Z2251 108),(R (R Z7488 u16 16) u80 80),(R u108 Z2251 108),(R u108 Z2251 108)⟩,Z3203⟩,⟨⟨(R u65 Z447 65),(R (R Z4776 u8 8) u72 72),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R (R Z1499 u85 85) u89 89),Z5854,(R (R Z1499 u85 85) u89 89),(R (R Z1499 u85 85) u89 89)⟩,(R u47 Z2403 47),Z3378⟩,⟨⟨(R (R Z723 u74 74) u80 80),(R (R Z4874 u8 8) u72 72),(R (R Z723 u74 74) u80 80),(R (R Z723 u74 74) u80 80)⟩,⟨Z1624,Z6871,Z1624,Z1624⟩,Z2753,Z3799⟩,⟨⟨(R u52 Z1008 52),(R Z5189 u56 56),(R u52 Z1008 52),(R u52 Z1008 52)⟩,⟨(R u101 Z1903 101),(R (R Z7096 u21 21) u85 85),(R u101 Z1903 101),(R u101 Z1903 101)⟩,(R u121 Z2933 121),Z4102⟩⟩,⟨⟨⟨Z141,Z4626,Z141,Z141⟩,⟨Z1307,(R Z5649 u56 56),Z1307,Z1307⟩,⟨(R u108 Z2268 108),(R (R Z7568 u21 21) u85 85),(R u108 Z2268 108),(R u108 Z2268 108)⟩,(R (R Z3260 u111 111) u123 123)⟩,⟨⟨(R u91 Z548 91),(R (R Z4798 u8 8) u72 72),(R u91 Z548 91),(R u91 Z548 91)⟩,⟨Z1515,Z6732,Z1515,Z1515⟩,(R u121 Z2525 121),Z3495⟩,⟨⟨(R (R Z878 u85 85) u89 89),(R (R (R Z4899 u8 8) u56 56) u72 72),(R (R Z878 u85 85) u89 89),(R (R Z878 u85 85) u89 89)⟩,⟨(R u37 (R u1 Z1666 1) 37),(R (R (R (R Z6933 u16 16) u21 21) u80 80) u85 85),(R u37 (R u1 Z1666 1) 37),(R u37 (R u1 Z1666 1) 37)⟩,Z2794,Z3858⟩,⟨⟨Z1107,(R Z5359 u56 56),Z1107,Z1107⟩,⟨(R u47 (R u37 Z1973 37) 47),(R (R Z7301 u16 16) u80 80),(R u47 (R u37 Z1973 37) 47),(R u47 (R u37 Z1973 37) 47)⟩,(R u121 Z2976 121),Z4182⟩⟩,⟨⟨⟨Z191,Z4691,Z191,Z191⟩,⟨(R u91 Z1388 91),Z5750,(R u91 Z1388 91),(R u91 Z1388 91)⟩,⟨(R u101 Z2320 101),(R (R Z7606 u21 21) u85 85),(R u101 Z2320 101),(R u101 Z2320 101)⟩,Z3291⟩,⟨⟨Z645,(R (R (R Z4822 u8 8) u56 56) u72 72),Z645,Z645⟩,⟨Z1544,(R (R Z6781 u16 16) u80 80),Z1544,Z1544⟩,Z2586,Z3596⟩,⟨⟨Z918,Z5085,Z918,Z918⟩,⟨(R u99 (R Z1812 u97 97) 99),(R (R Z6963 u21 21) u85 85),(R u99 (R Z1812 u97 97) 99),(R u99 (R Z1812 u97 97) 99)⟩,Z2833,Z3886⟩,⟨⟨Z1137,Z5400,Z1137,Z1137⟩,⟨Z2054,(R (R Z7408 u16 16) u80 80),Z2054,Z2054⟩,(R u57 Z3118 57),Z4326⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p23319 ok23319)
