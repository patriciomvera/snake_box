import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H3_R1_H1_R1_H2_R1_H2_R1_H4_R1_H1_R1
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
private def s36062 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 9482761497348356702400) (lf 990873288056635412) (lf 57349)) (node (lf 88255274378863047984037892) (lf 1116985075893731368) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 12953526449) (lf 9298194927933650157598) (lf 12953526449) (lf 12953526449)) (node (lf 134155788370084) (lf 1112518861070893088) (lf 134155788370084) (lf 134155788370084))) (node (node (lf 1171471) (lf 3408183) (lf 87966299488288) (lf 1171471)) (node (lf 59926672416781) (lf 954870335869190202) (lf 59926672416781) (lf 59926672416781)) (node (lf 6241755205) (lf 9371900847131911159852) (lf 6241755205) (lf 6241755205)) (node (lf 110621361574202983892762670) (lf 999877188910170124) (lf 110621361574202983892762670) (lf 110621361574202983892762670))) (node (node (lf 14429659287) (lf 3195245) (lf 120958090969136) (lf 14429659287)) (node (lf 434227) (lf 1080987068958376032) (lf 434227) (lf 434227)) (node (lf 8120885333) (lf 9372062987713613070400) (lf 8120885333) (lf 8120885333)) (node (lf 7852564533) (lf 130849266237452) (lf 7852564533) (lf 7852564533))) (node (node (lf 86441664369572614550798358) (lf 878300893853155356) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (node (lf 12819325083) (lf 6862963500321660567580) (lf 12819325083) (lf 12819325083)) (node (lf 105785658228184424664186958) (lf 12013142028) (lf 105785658228184424664186958) (lf 105785658228184424664186958)) (node (lf 2089087) (lf 8117360104038119899150) (lf 2089087) (lf 2089087)))) (node (node (node (lf 1597579) (lf 3326223) (lf 6051252716781923729434) (lf 1597579)) (node (lf 1368103) (lf 1026915282369413164) (lf 1368103) (lf 1368103)) (node (lf 97926681115943860034904130) (lf 9297996775047603634216) (lf 97926681115943860034904130) (lf 97926681115943860034904130)) (node (lf 16040960235) (lf 1112510066051481648) (lf 16040960235) (lf 16040960235))) (node (node (lf 5436088335) (lf 3522881) (lf 122056528871456) (lf 5436088335)) (node (lf 97318524477583) (lf 1008911878976176192) (lf 97318524477583) (lf 97318524477583)) (node (lf 6375989263) (lf 9372080991117006307372) (lf 6375989263) (lf 6375989263)) (node (lf 62129856946225) (lf 1153002877057400844) (lf 62129856946225) (lf 62129856946225))) (node (node (lf 828750302635278484) (lf 3375481) (lf 655428) (lf 828750302635278484)) (node (lf 16443154597) (lf 1144039662764933220) (lf 16443154597) (lf 16443154597)) (node (lf 12691792315561036808216) (lf 8855401042256591503444) (lf 12691792315561036808216) (lf 12691792315561036808216)) (node (lf 974935) (lf 1071977664975962124) (lf 974935) (lf 974935))) (node (node (lf 7010483411371519295630) (lf 1135014318951071772) (lf 7010483411371519295630) (lf 7010483411371519295630)) (node (lf 16980123829) (lf 7822257242551085383708) (lf 16980123829) (lf 16980123829)) (node (lf 9371950412022486253726) (lf 806234502782550030) (lf 9371950412022486253726) (lf 9371950412022486253726)) (node (lf 9445881518900173848766) (lf 1062927584633421838) (lf 9445881518900173848766) (lf 9445881518900173848766)))) (node (node (node (lf 1543626759) (lf 3391773) (lf 8117360110635189665818) (lf 1543626759)) (node (lf 10920724719606218145828) (lf 900827139535339566) (lf 10920724719606218145828) (lf 10920724719606218145828)) (node (lf 1646665) (lf 9150593959243499175976) (lf 1646665) (lf 1646665)) (node (lf 110016824881924623630434348) (lf 129754385449028) (lf 110016824881924623630434348) (lf 110016824881924623630434348))) (node (node (lf 14161207443) (lf 3260747) (lf 108862657576996) (lf 14161207443)) (node (lf 3288719405) (lf 1026930675532202056) (lf 3288719405) (lf 3288719405)) (node (lf 14698586323) (lf 9372026949020989390894) (lf 14698586323) (lf 14698586323)) (node (lf 132507124990128) (lf 87966299193356) (lf 132507124990128) (lf 132507124990128))) (node (node (lf 18143888236565) (lf 3408255) (lf 8781650087062056714310) (lf 18143888236565)) (node (lf 1466519) (lf 1144052856904466556) (lf 1466519) (lf 1466519)) (node (lf 16846119067) (lf 9150593984532266614870) (lf 16846119067) (lf 16846119067)) (node (lf 8255135803) (lf 8117234003248553295886) (lf 8255135803) (lf 8255135803))) (node (node (lf 4362346521) (lf 1008893187278503966) (lf 4362346521) (lf 4362346521)) (node (lf 4362592303) (lf 8855392004271011168284) (lf 4362592303) (lf 4362592303)) (node (lf 53332555735073) (lf 98416223354900) (lf 53332555735073) (lf 53332555735073)) (node (lf 70926889525345) (lf 84672327663636) (lf 70926889525345) (lf 70926889525345)))) (node (node (node (lf 13490266245) (lf 3195179) (lf 8781713113267584204826) (lf 13490266245)) (node (lf 7181131821) (lf 878307492533633076) (lf 7181131821) (lf 7181131821)) (node (lf 1679499) (lf 8412580083304722071596) (lf 1679499) (lf 1679499)) (node (lf 9298240007368015970476) (lf 1112518865097424988) (lf 9298240007368015970476) (lf 9298240007368015970476))) (node (node (lf 99516071190661) (lf 3293533) (lf 990888681219326000) (lf 99516071190661)) (node (lf 97318524526761) (lf 1135023663659057236) (lf 97318524526761) (lf 97318524526761)) (node (lf 134154714497172) (lf 9298239979323086733370) (lf 134154714497172) (lf 134154714497172)) (node (lf 2056419) (lf 1153011673150554124) (lf 2056419) (lf 2056419))) (node (node (lf 121506840682651) (lf 1008913529116033048) (lf 140752253354076) (lf 121506840682651)) (node (lf 8120639529) (lf 8412426952121298173980) (lf 8120639529) (lf 8120639529)) (node (lf 139103322218709) (lf 9372081028500401651824) (lf 139103322218709) (lf 139103322218709)) (node (lf 14020102025498824900700) (lf 7305631307199385174030) (lf 14020102025498824900700) (lf 14020102025498824900700))) (node (node (lf 1008911880453079196) (lf 878297596123529256) (lf 1008911880453079196) (lf 1008911880453079196)) (node (lf 17114325167) (lf 9298275991627431346204) (lf 17114325167) (lf 17114325167)) (node (lf 6913040483) (lf 98416626106394) (lf 6913040483) (lf 6913040483)) (node (lf 141304358772929) (lf 8707601874500905631764) (lf 141304358772929) (lf 141304358772929))))) (node (node (node (node (lf 9518817198302440767492) (lf 3318163) (lf 1071938082557263892) (lf 9518817198302440767492)) (node (lf 125906229436579) (lf 783720902490964012) (lf 125906229436579) (lf 125906229436579)) (node (lf 17248559281) (lf 8264916056523206393896) (lf 17248559281) (lf 17248559281)) (node (lf 13208400242012121219110) (lf 98417297195044) (lf 13208400242012121219110) (lf 13208400242012121219110))) (node (node (lf 5301854223) (lf 3522871) (lf 1062937480237973536) (lf 5301854223)) (node (lf 130304007577765) (lf 1026922978950807610) (lf 130304007577765) (lf 130304007577765)) (node (lf 6241755149) (lf 8855446056262632734764) (lf 6241755149) (lf 6241755149)) (node (lf 140203907735759) (lf 1152999578522468364) (lf 140203907735759) (lf 140203907735759))) (node (node (lf 14429708439) (lf 3342701) (lf 122057602613296) (lf 14429708439)) (node (lf 1466531) (lf 1135030264486920288) (lf 1466531) (lf 1466531)) (node (lf 6510272537) (lf 8855392028460266979400) (lf 6510272537) (lf 6510272537)) (node (lf 16712114389) (lf 999907975236206604) (lf 16712114389) (lf 16712114389))) (node (node (lf 105014166282395) (lf 954848892238331932) (lf 105014166282395) (lf 105014166282395)) (node (lf 12953542837) (lf 8412490002516081475612) (lf 12953542837) (lf 12953542837)) (node (lf 123710025195735) (lf 135804584968204) (lf 123710025195735) (lf 123710025195735)) (node (lf 115457138711701987074490430) (lf 9445525677347623534606) (lf 115457138711701987074490430) (lf 115457138711701987074490430)))) (node (node (node (lf 7158066364012550996100) (lf 3227925) (lf 87971265249306) (lf 7158066364012550996100)) (node (lf 6912532487) (lf 1080958476085649452) (lf 6912532487) (lf 6912532487)) (node (lf 97926681115943859833552900) (lf 9371810772940340330536) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 1941613) (lf 1062947930162167856) (lf 1941613) (lf 1941613))) (node (node (lf 5436219405) (lf 3227973) (lf 8781713116566119088160) (lf 5436219405)) (node (lf 131403519221903) (lf 1035935129564659776) (lf 131403519221903) (lf 131403519221903)) (node (lf 13893165199) (lf 9298023799943902789678) (lf 13893165199) (lf 13893165199)) (node (lf 70926084186193) (lf 84666958954508) (lf 70926084186193) (lf 70926084186193))) (node (node (lf 32437673615379) (lf 3473785) (lf 14764703812) (lf 32437673615379)) (node (lf 466983) (lf 1144040762276560998) (lf 466983) (lf 466983)) (node (lf 6376104027) (lf 8855446078252865290324) (lf 6376104027) (lf 6376104027)) (node (lf 2023639) (lf 1153043558988234764) (lf 2023639) (lf 2023639))) (node (node (lf 8191210140627843072142) (lf 783713205909569566) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 12148121757) (lf 9371783744745506291740) (lf 12148121757) (lf 12148121757)) (node (lf 70925010329693) (lf 98415820800014) (lf 70925010329693) (lf 70925010329693)) (node (lf 70927023841393) (lf 120955809267726) (lf 70927023841393) (lf 70927023841393)))) (node (node (node (lf 1237127) (lf 3490079) (lf 84667764604954) (lf 1237127)) (node (lf 1333096279248805926) (lf 1008913530592428078) (lf 1333096279248805926) (lf 1333096279248805926)) (node (lf 5436416069) (lf 9298275998224501112872) (lf 5436416069) (lf 5436416069)) (node (lf 139104396091627) (lf 13289021510) (lf 139104396091627) (lf 139104396091627))) (node (node (lf 29139004465171) (lf 3211601) (lf 1062939679261327396) (lf 29139004465171)) (node (lf 62125695688745) (lf 1117002671837872200) (lf 62125695688745) (lf 62125695688745)) (node (lf 14698569875) (lf 8265042163909842763828) (lf 14698569875) (lf 14698569875)) (node (lf 1007733) (lf 1062937480237678604) (lf 1007733) (lf 1007733))) (node (node (lf 51129237069845) (lf 125353654517827) (lf 14764703824) (lf 51129237069845)) (node (lf 1368215) (lf 9371720692151699734552) (lf 1368215) (lf 1368215)) (node (lf 51133398294557) (lf 9372026971011221946454) (lf 51133398294557) (lf 51133398294557)) (node (lf 17114816747) (lf 5903651735997144842254) (lf 17114816747) (lf 17114816747))) (node (node (lf 88521357631641) (lf 1035935127282958366) (lf 88521357631641) (lf 88521357631641)) (node (lf 4228341791) (lf 9371909845535072895004) (lf 4228341791) (lf 4228341791)) (node (lf 8657838113) (lf 990890334245060628) (lf 8657838113) (lf 8657838113)) (node (lf 70926621089857) (lf 6493974571253223391252) (lf 70926621089857) (lf 70926621089857)))) (node (node (node (lf 109962438164612) (lf 3326251) (lf 738678305187987488) (lf 109962438164612)) (node (lf 1342130966965370924) (lf 1008905281906409524) (lf 1342130966965370924) (lf 1342130966965370924)) (node (lf 1695883) (lf 9371810775139363586092) (lf 1695883) (lf 1695883)) (node (lf 62129856929895) (lf 15972810803) (lf 62129856929895) (lf 62129856929895))) (node (node (lf 7822122132367603810436) (lf 3244383) (lf 1071953475719954480) (lf 7822122132367603810436)) (node (lf 132503030849705) (lf 1008923977362178134) (lf 132503030849705) (lf 132503030849705)) (node (lf 6376054855) (lf 8265042170506912530496) (lf 6376054855) (lf 6376054855)) (node (lf 1859763) (lf 990888681219162124) (lf 1859763) (lf 1859763))) (node (node (lf 10805813397) (lf 1116999920173121560) (lf 130857722298476) (lf 10805813397)) (node (lf 12416622745) (lf 6346436651858344083484) (lf 12416622745) (lf 12416622745)) (node (lf 9298167940976811344076) (lf 98416222961676) (lf 9298167940976811344076) (lf 9298167940976811344076)) (node (lf 16980599021) (lf 87970459942926) (lf 16980599021) (lf 16980599021))) (node (node (lf 303139) (lf 878307491728326696) (lf 303139) (lf 303139)) (node (lf 11806208975238511067168) (lf 7379472335485979164702) (lf 11806208975238511067168) (lf 11806208975238511067168)) (node (lf 15504007331) (lf 12013748250) (lf 15504007331) (lf 15504007331)) (node (lf 141304224686305) (lf 7305703368091958116372) (lf 141304224686305) (lf 141304224686305))))) (node (node (node (node (lf 1335429) (lf 3383707) (lf 8707854076080038838292) (lf 1335429)) (node (lf 125905424130181) (lf 878304193461829676) (lf 125905424130181) (lf 125905424130181)) (node (lf 141300197630113) (lf 7822203205952626606120) (lf 141300197630113) (lf 141300197630113)) (node (lf 1108016365720846502) (lf 12013830180) (lf 1108016365720846502) (lf 1108016365720846502))) (node (node (lf 927828394254614662) (lf 3506491) (lf 990879885126402080) (lf 927828394254614662)) (node (lf 1433647) (lf 1116994971498381370) (lf 1433647) (lf 1433647)) (node (lf 5436465223) (lf 8855464070661142249516) (lf 5436465223) (lf 5436465223)) (node (lf 9372026984762366017710) (lf 792714901499052044) (lf 9372026984762366017710) (lf 9372026984762366017710))) (node (node (lf 1677910037) (lf 3285391) (lf 130853695766576) (lf 1677910037)) (node (lf 11363716797751741530132) (lf 1035953271707844708) (lf 11363716797751741530132) (lf 11363716797751741530132)) (node (lf 6510256201) (lf 9371909869724328706120) (lf 6510256201) (lf 6510256201)) (node (lf 16980549813) (lf 122052099571724) (lf 16980549813) (lf 16980549813))) (node (node (lf 105014166282383) (lf 1008913529384468508) (lf 105014166282383) (lf 105014166282383)) (node (lf 12550840493) (lf 9297933718055750565916) (lf 12550840493) (lf 12550840493)) (node (lf 140202699612375) (lf 2023436) (lf 140202699612375) (lf 140202699612375)) (node (lf 141304358887647) (lf 9530015758) (lf 141304358887647) (lf 141304358887647)))) (node (node (node (lf 4630618117) (lf 3424537) (lf 738675006653104154) (lf 4630618117)) (node (lf 15503532199) (lf 1135001673426501676) (lf 15503532199) (lf 15503532199)) (node (lf 98530627489893313900199942) (lf 8486457129393218813992) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 68726792478765) (lf 108863664209988) (lf 68726792478765) (lf 68726792478765))) (node (node (lf 1225023082331373580) (lf 3162439) (lf 8191147092427720228900) (lf 1225023082331373580)) (node (lf 1071961176731410598) (lf 1116999922857476160) (lf 1071961176731410598) (lf 1071961176731410598)) (node (lf 7583965263) (lf 8855392014166615818286) (lf 7583965263) (lf 7583965263)) (node (lf 13577380161132323242032) (lf 10334978060) (lf 13577380161132323242032) (lf 13577380161132323242032))) (node (node (lf 102815008792731) (lf 3375485) (lf 15838576708) (lf 102815008792731)) (node (lf 93696104730989123072213014) (lf 1135039060579942512) (lf 93696104730989123072213014) (lf 93696104730989123072213014)) (node (lf 14967087323) (lf 9150621005030519259220) (lf 14967087323) (lf 14967087323)) (node (lf 1153058410315284664) (lf 1071986461069115404) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 2214846493) (lf 837756401438113822) (lf 2214846493) (lf 2214846493)) (node (lf 864793395117523100) (lf 7896107269240841109532) (lf 864793395117523100) (lf 864793395117523100)) (node (lf 6510338081) (lf 12013649934) (lf 6510338081) (lf 6510338081)) (node (lf 70927023808609) (lf 130851414065166) (lf 70927023808609) (lf 70927023808609)))) (node (node (node (lf 11208351879) (lf 3227941) (lf 999883785980477466) (lf 11208351879)) (node (lf 11879653543) (lf 1080959577409585198) (lf 11879653543) (lf 11879653543)) (node (lf 745551) (lf 8412499018511429255212) (lf 745551) (lf 745551)) (node (lf 132507057823917) (lf 122057803939920) (lf 132507057823917) (lf 132507057823917))) (node (node (lf 46732801187861) (lf 3342673) (lf 8707854084876131860516) (lf 46732801187861)) (node (lf 3288703017) (lf 1008922874092453972) (lf 3288703017) (lf 3288703017)) (node (lf 6241820693) (lf 8265096210403906191418) (lf 6241820693) (lf 6241820693)) (node (lf 2056437) (lf 90164517175308) (lf 2056437) (lf 2056437))) (node (node (lf 51129505521677) (lf 878294296514854936) (lf 14898937936) (lf 51129505521677)) (node (lf 1515577) (lf 7896161310237346398232) (lf 1515577) (lf 1515577)) (node (lf 68725987057741) (lf 9298240000213807661152) (lf 68725987057741) (lf 68725987057741)) (node (lf 9372081034554964132026) (lf 8117261024846317568014) (lf 9372081034554964132026) (lf 9372081034554964132026))) (node (node (lf 123705863954585) (lf 1116999920575774750) (lf 123705863954585) (lf 123705863954585)) (node (lf 12953575611) (lf 9298167905236374257692) (lf 12953575611) (lf 12953575611)) (node (lf 141302345490593) (lf 1062947928283119636) (lf 141302345490593) (lf 141302345490593)) (node (lf 141304359002353) (lf 87970862596116) (lf 141304359002353) (lf 141304359002353)))) (node (node (node (lf 1171595) (lf 3440943) (lf 792721499911225376) (lf 1171595)) (node (lf 3288703013) (lf 1035935128759353396) (lf 3288703013) (lf 3288703013)) (node (lf 1794187) (lf 8412616112101741101100) (lf 1794187) (lf 1794187)) (node (lf 69826572574767) (lf 693632409685573644) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 7822230220957885309060) (lf 3391845) (lf 8781541988576371720240) (lf 7822230220957885309060)) (node (lf 132504104607917) (lf 1117010368419266646) (lf 132504104607917) (lf 132504104607917)) (node (lf 122609976533143) (lf 8855446067257749012544) (lf 122609976533143) (lf 122609976533143)) (node (lf 8389599349) (lf 1071953475719790604) (lf 8389599349) (lf 8389599349))) (node (node (lf 990879889489084564) (lf 711654512359882780) (lf 990879889489084564) (lf 990879889489084564)) (node (lf 16711688377) (lf 7822176177757792567324) (lf 16711688377) (lf 16711688377)) (node (lf 9298154428528259072156) (lf 135800423710732) (lf 9298154428528259072156) (lf 9298154428528259072156)) (node (lf 141304224653533) (lf 738668408778031118) (lf 141304224653533) (lf 141304224653533))) (node (node (lf 15235080355) (lf 963877533915988008) (lf 15235080355) (lf 15235080355)) (node (lf 96718788228421268019740704) (lf 9297942726354516951070) (lf 96718788228421268019740704) (lf 96718788228421268019740704)) (node (lf 13134604257418382426180) (lf 98417028661280) (lf 13134604257418382426180) (lf 13134604257418382426180)) (node (lf 141303956250817) (lf 96766955749396) (lf 141303956250817) (lf 141303956250817))))) (node (node (node (node (lf 1335431) (lf 3260685) (lf 130851816718356) (lf 1335431)) (node (lf 8412490009117514285188) (lf 954857688331354156) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 1630403) (lf 9297942731852075089960) (lf 1630403) (lf 1630403)) (node (lf 1925227) (lf 135801497747504) (lf 1925227) (lf 1925227))) (node (node (lf 2214715405) (lf 3408193) (lf 8191345248612301635616) (lf 2214715405)) (node (lf 3154436111) (lf 1144021520219095098) (lf 3154436111) (lf 3154436111)) (node (lf 6375989319) (lf 9298239971626505338924) (lf 6375989319) (lf 6375989319)) (node (lf 9372022478413690945710) (lf 999880487445102604) (lf 9372022478413690945710) (lf 9372022478413690945710))) (node (node (lf 10805780631) (lf 3457393) (lf 13288128580) (lf 10805780631)) (node (lf 12416622741) (lf 1117018065000661092) (lf 12416622741) (lf 12416622741)) (node (lf 8120868889) (lf 9150666034429723279432) (lf 8120868889) (lf 8120868889)) (node (lf 9298276040562678857908) (lf 140746078945292) (lf 9298276040562678857908) (lf 9298276040562678857908))) (node (node (lf 105014032031887) (lf 1080971123422527516) (lf 105014032031887) (lf 105014032031887)) (node (lf 16980074669) (lf 8855220867485170778140) (lf 16980074669) (lf 16980074669)) (node (lf 8265145767599913156766) (lf 135805658841100) (lf 8265145767599913156766) (lf 8265145767599913156766)) (node (lf 140203773386943) (lf 108861181181966) (lf 140203773386943) (lf 140203773386943)))) (node (node (node (lf 1220741) (lf 3244315) (lf 8781388854094412939290) (lf 1220741)) (node (lf 15503581351) (lf 837765197531136046) (lf 15503581351) (lf 15503581351)) (node (lf 7896134315035445444742) (lf 9371900844932887904296) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 68726792429613) (lf 122057803939908) (lf 68726792429613) (lf 68726792429613))) (node (node (lf 10134659219) (lf 3342663) (lf 990882084149559332) (lf 10134659219)) (node (lf 1071961176664227982) (lf 1144021520621748288) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 7583965257) (lf 9150593962542034059310) (lf 7583965257) (lf 7583965257)) (node (lf 141303419363505) (lf 738678302235164684) (lf 141303419363505) (lf 141303419363505))) (node (node (lf 8043618172539944263818) (lf 3473789) (lf 999907975236288582) (lf 8043618172539944263818)) (node (lf 1515671) (lf 1135043458626453624) (lf 1515671) (lf 1515671)) (node (lf 14967070931) (lf 9372026969911710318676) (lf 14967070931) (lf 14967070931)) (node (lf 2056315) (lf 6051198666989325418510) (lf 2056315) (lf 2056315))) (node (node (lf 2214830105) (lf 900827138461597726) (lf 2214830105) (lf 2214830105)) (node (lf 1135009372759752860) (lf 9150485866255372320796) (lf 1135009372759752860) (lf 1135009372759752860)) (node (lf 6510321745) (lf 806234503185203220) (lf 6510321745) (lf 6510321745)) (node (lf 70927023611969) (lf 6493947549655459119124) (lf 70927023611969) (lf 70927023611969)))) (node (node (node (lf 11342651527) (lf 3424553) (lf 8191345245313766752282) (lf 11342651527)) (node (lf 12416589993) (lf 1135002772938129454) (lf 12416589993) (lf 12416589993)) (node (lf 1695949) (lf 7822257251347178405932) (lf 1695949) (lf 1695949)) (node (lf 139104127590573) (lf 974928) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 83418980840616371454885892) (lf 3178845) (lf 130852890460196) (lf 83418980840616371454885892)) (node (lf 7583703085) (lf 1035944471856726100) (lf 7583703085) (lf 7583703085)) (node (lf 134705007206549) (lf 9298113878533520130106) (lf 134705007206549) (lf 134705007206549)) (node (lf 2056439) (lf 999889283538255884) (lf 2056439) (lf 2056439))) (node (node (lf 10478164982626875817996) (lf 878304192119652376) (lf 15972810832) (lf 10478164982626875817996)) (node (lf 8120639541) (lf 9150548914451132366872) (lf 8120639541) (lf 8120639541)) (node (lf 105180088500219139439820828) (lf 9372081019704308629600) (lf 105180088500219139439820828) (lf 105180088500219139439820828)) (node (lf 14020102025499227619436) (lf 9445426598155821203470) (lf 14020102025499227619436) (lf 14020102025499227619436))) (node (node (lf 123708011454621) (lf 1144021518340046878) (lf 123708011454621) (lf 123708011454621)) (node (lf 12819325103) (lf 9298194926834138529820) (lf 12819325103) (lf 12819325103)) (node (lf 1153045214564941984) (lf 806241100657721370) (lf 1153045214564941984) (lf 1153045214564941984)) (node (lf 141304358969569) (lf 738671708118220820) (lf 141304358969569) (lf 141304358969569)))) (node (node (node (lf 3020136461) (lf 3473717) (lf 96767761055776) (lf 3020136461)) (node (lf 7315234853) (lf 1135014320561684532) (lf 7315234853) (lf 7315234853)) (node (lf 5436448837) (lf 8486457131592242069548) (lf 5436448837) (lf 5436448837)) (node (lf 69826438094895) (lf 78069889089548) (lf 69826438094895) (lf 69826438094895))) (node (node (lf 5838725143) (lf 3424615) (lf 1062946276331094064) (lf 5838725143)) (node (lf 1080961229026328744) (lf 1026943869671735392) (lf 1080961229026328744) (lf 1080961229026328744)) (node (lf 1108007568553853078) (lf 9150666030031676768320) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 8389566565) (lf 120952453627916) (lf 8389566565) (lf 8389566565))) (node (node (lf 52229017165839) (lf 774704907143184412) (lf 52229017165839) (lf 52229017165839)) (node (lf 9150449853405299277976) (lf 9150341751067296202780) (lf 9150449853405299277976) (lf 9150449853405299277976)) (node (lf 53332690001951) (lf 135801497583628) (lf 53332690001951) (lf 53332690001951)) (node (lf 16980549869) (lf 8707601871202370748430) (lf 16980549869) (lf 16980549869))) (node (node (lf 55528357437477) (lf 1026927928699289640) (lf 55528357437477) (lf 55528357437477)) (node (lf 17248559295) (lf 8855392005370522796062) (lf 17248559295) (lf 17248559295)) (node (lf 134706081079461) (lf 1112511164489383968) (lf 134706081079461) (lf 134706081079461)) (node (lf 9482770506747171700928) (lf 990873288056537108) (lf 9482770506747171700928) (lf 9482770506747171700928)))))) (node (node (node (node (node (lf 155655) (lf 3162371) (lf 999880487445594132) (lf 155655)) (node (lf 88255274414894044026257412) (lf 1116999921246863400) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 12953526433) (lf 9298239963929923944478) (lf 12953526433) (lf 12953526433)) (node (lf 1099008066820260004) (lf 806241101328810020) (lf 1099008066820260004) (lf 1099008066820260004))) (node (node (lf 2080497671) (lf 3424567) (lf 990879885126303776) (lf 2080497671)) (node (lf 59926403915789) (lf 963877535123947578) (lf 59926403915789) (lf 59926403915789)) (node (lf 7315497029) (lf 8265105209906579554348) (lf 7315497029) (lf 7315497029)) (node (lf 140203907735787) (lf 9529573388) (lf 140203907735787) (lf 140203907735787))) (node (node (lf 10671546515) (lf 3244397) (lf 8707854091473201627184) (lf 10671546515)) (node (lf 483379) (lf 1117015862219309152) (lf 483379) (lf 483379)) (node (lf 5839167513) (lf 9372081002112122585152) (lf 5839167513) (lf 5839167513)) (node (lf 7852433461) (lf 140746078846988) (lf 7852433461) (lf 7852433461))) (node (node (lf 86441664369572614550765582) (lf 878304192388087836) (lf 86441664369572614550765582) (lf 86441664369572614550765582)) (node (lf 16845889723) (lf 7379472334386467536924) (lf 16845889723) (lf 16845889723)) (node (lf 105784551419033653416149022) (lf 16576544780) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (node (lf 70927023726687) (lf 96766553096206) (lf 70927023726687) (lf 70927023726687)))) (node (node (node (lf 1335443) (lf 3457297) (lf 6493974574551758274586) (lf 1335443)) (node (lf 3154452519) (lf 1026927928967725100) (lf 3154452519) (lf 3154452519)) (node (lf 97926090784102505085681668) (lf 8265006128515753967656) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 15906726115) (lf 999897535378866224) (lf 15906726115) (lf 15906726115))) (node (node (lf 5436219407) (lf 3547567) (lf 9445732852826087604256) (lf 5436219407)) (node (lf 131403519221927) (lf 1008913531800387648) (lf 131403519221927) (lf 131403519221927)) (node (lf 7449731087) (lf 9150422825756193669166) (lf 7449731087) (lf 7449731087)) (node (lf 70926084202577) (lf 720660604922314764) (lf 70926084202577) (lf 70926084202577))) (node (node (lf 1269787) (lf 3408249) (lf 129749620490308) (lf 1269787)) (node (lf 16443154581) (lf 1080990367493259366) (lf 16443154581) (lf 16443154581)) (node (lf 12691900401952093700120) (lf 9150548947436481200212) (lf 12691900401952093700120) (lf 12691900401952093700120)) (node (lf 2040055) (lf 1153042459476590604) (lf 2040055) (lf 2040055))) (node (node (lf 8191075032088930599054) (lf 1144021518205829148) (lf 8191075032088930599054) (lf 8191075032088930599054)) (node (lf 12953428125) (lf 8855274910680699322396) (lf 12953428125) (lf 12953428125)) (node (lf 1843297) (lf 806241099852414990) (lf 1843297) (lf 1843297)) (node (lf 9408965512754617893054) (lf 1071934784022380558) (lf 9408965512754617893054) (lf 9408965512754617893054)))) (node (node (node (lf 2617368583) (lf 3490077) (lf 8191147086930162090010) (lf 2617368583)) (node (lf 10920724719606218145828) (lf 954870335063883822) (lf 10920724719606218145828) (lf 10920724719606218145828)) (node (lf 44535120453701) (lf 9298167911833444024360) (lf 44535120453701) (lf 44535120453701)) (node (lf 110016824868412175078228012) (lf 135805524607044) (lf 110016824868412175078228012) (lf 110016824868412175078228012))) (node (node (lf 14161240211) (lf 3293515) (lf 990882084149657636) (lf 14161240211)) (node (lf 62125695688749) (lf 1026930679290298440) (lf 62125695688749) (lf 62125695688749)) (node (lf 14295916691) (lf 9298276001523035996206) (lf 14295916691) (lf 14295916691)) (node (lf 1153054011731837104) (lf 990879885126008844) (lf 1153054011731837104) (lf 1153054011731837104))) (node (node (lf 18143888236557) (lf 3441023) (lf 129755660517446) (lf 18143888236557)) (node (lf 1564839) (lf 7379472332187444281368) (lf 1564839) (lf 1564839)) (node (lf 9224371956933029675162) (lf 9298167937122211463254) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 17114833147) (lf 81373390077966) (lf 17114833147) (lf 17114833147))) (node (node (lf 6509830169) (lf 1008913529518686238) (lf 6509830169) (lf 6509830169)) (node (lf 4362592287) (lf 9150539909450900865052) (lf 4362592287) (lf 4362592287)) (node (lf 70925010313249) (lf 135799618699284) (lf 70925010313249) (lf 70925010313249)) (node (lf 70926889525313) (lf 8707556838504631844884) (lf 70926889525313) (lf 70926889525313)))) (node (node (node (lf 13490266265) (lf 3244331) (lf 9445795899922336022554) (lf 13490266265)) (node (lf 7181131823) (lf 900827139937992756) (lf 7181131823) (lf 7181131823)) (node (lf 1695939) (lf 8855301941074556616748) (lf 1695939) (lf 1695939)) (node (lf 9298226494919463764140) (lf 1112519964609069148) (lf 9298226494919463764140) (lf 9298226494919463764140))) (node (node (lf 117110136316053) (lf 3342685) (lf 999895880608284720) (lf 117110136316053)) (node (lf 106114751783085) (lf 1135023667417153620) (lf 106114751783085) (lf 106114751783085)) (node (lf 1098999269653364884) (lf 9298276008120105762874) (lf 1098999269653364884) (lf 1098999269653364884)) (node (lf 2056403) (lf 96761587040268) (lf 2056403) (lf 2056403))) (node (node (lf 10537361557) (lf 1026904287253135384) (lf 8781713149551467921500) (lf 10537361557)) (node (lf 8120639513) (lf 8855148809891132719132) (lf 8120639513) (lf 8120639513)) (node (lf 123709890928797) (lf 9372081032898448162936) (lf 123709890928797) (lf 123709890928797)) (node (lf 141304224768221) (lf 720654011073822734) (lf 141304224768221) (lf 141304224768221))) (node (node (lf 1008911880453079192) (lf 878300894658461736) (lf 1008911880453079192) (lf 1008911880453079192)) (node (lf 17114325151) (lf 9372062967922403770396) (lf 17114325151) (lf 17114325151)) (node (lf 15504023779) (lf 84670381948954) (lf 15504023779) (lf 15504023779)) (node (lf 141304224751857) (lf 8781388850795878055956) (lf 141304224751857) (lf 141304224751857))))) (node (node (node (node (lf 1106053) (lf 3326211) (lf 1153002877057892372) (lf 1106053)) (node (lf 99517413531813) (lf 878297596391964716) (lf 99517413531813) (lf 99517413531813)) (node (lf 17248559265) (lf 9150359772062875484200) (lf 17248559265) (lf 17248559265)) (node (lf 131407143526599) (lf 135800692539428) (lf 131407143526599) (lf 131407143526599))) (node (node (lf 9961593105864873598982) (lf 3359035) (lf 1071944679626932256) (lf 9961593105864873598982)) (node (lf 15906250925) (lf 1026927929907249210) (lf 15906250925) (lf 15906250925)) (node (lf 7315496973) (lf 9150593961442522431532) (lf 7315496973) (lf 7315496973)) (node (lf 140203907735727) (lf 693635708220506124) (lf 140203907735727) (lf 140203907735727))) (node (node (lf 14429642887) (lf 3162479) (lf 8781650074967428808752) (lf 14429642887)) (node (lf 1466515) (lf 1144037459983581280) (lf 1466515) (lf 1466515)) (node (lf 8120885321) (lf 9371900862525073948744) (lf 8120885321) (lf 8120885321)) (node (lf 16712114357) (lf 13288128524) (lf 16712114357) (lf 16712114357))) (node (node (lf 122606352326811) (lf 954870333855924252) (lf 122606352326811) (lf 122606352326811)) (node (lf 12953542829) (lf 8486276978811053899804) (lf 12953542829) (lf 12953542829)) (node (lf 140202833862871) (lf 417804) (lf 140202833862871) (lf 140202833862871)) (node (lf 115457101795695841518534718) (lf 891790796243107854) (lf 115457101795695841518534718) (lf 115457101795695841518534718)))) (node (node (node (lf 1089541) (lf 3277077) (lf 8707583863400931000346) (lf 1089541)) (node (lf 11342766243) (lf 1080971124496269356) (lf 11342766243) (lf 11342766243)) (node (lf 1630279) (lf 7822320299542938452008) (lf 1630279) (lf 1630279)) (node (lf 68727060930667) (lf 1112518862144634928) (lf 68727060930667) (lf 68727060930667))) (node (node (lf 5436219425) (lf 3260741) (lf 792723698934480932) (lf 5436219425)) (node (lf 131403384938639) (lf 1080969473014235200) (lf 131403384938639) (lf 131403384938639)) (node (lf 16040845519) (lf 9371810776238875213870) (lf 16040845519) (lf 16040845519)) (node (lf 70926084186161) (lf 84667764260876) (lf 70926084186161) (lf 70926084186161))) (node (node (lf 50031738740763) (lf 3539321) (lf 1153042459476590660) (lf 50031738740763)) (node (lf 466967) (lf 1117024658312331376) (lf 466967) (lf 466967)) (node (lf 8255152219) (lf 9150593983432754987092) (lf 8255152219) (lf 8255152219)) (node (lf 2039929) (lf 15838576652) (lf 2039929) (lf 2039929))) (node (node (lf 8191210140077751713934) (lf 878297595452440606) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 16980025517) (lf 8265006121918684200988) (lf 16980025517) (lf 16980025517)) (node (lf 53332690051105) (lf 135799216144398) (lf 53332690051105) (lf 53332690051105)) (node (lf 70927023841377) (lf 9445723835731228196878) (lf 70927023841377) (lf 70927023841377)))) (node (node (node (lf 1368199) (lf 3277089) (lf 990876586591420442) (lf 1368199)) (node (lf 1333096279248805924) (lf 1026916381881040942) (lf 1333096279248805924) (lf 1333096279248805924)) (node (lf 1646790) (lf 9372080988917983051816) (lf 1646790) (lf 1646790)) (node (lf 139104127639781) (lf 16577511494) (lf 139104127639781) (lf 139104127639781))) (node (node (lf 29139004497941) (lf 3244369) (lf 1071946878650286116) (lf 29139004497941)) (node (lf 4362477615) (lf 1135017070347386952) (lf 4362477615) (lf 4362477615)) (node (lf 8043744303020015894674) (lf 7822320309438543102010) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 1007715) (lf 1071944679626637324) (lf 1007715) (lf 1007715))) (node (node (lf 51129237069837) (lf 878287699444989976) (lf 1062970465587003472) (lf 51129237069837)) (node (lf 2023591) (lf 9150395792063801491480) (lf 2023591) (lf 2023591)) (node (lf 68725718605853) (lf 9372081014206750490710) (lf 68725718605853) (lf 68725718605853)) (node (lf 17114816731) (lf 6493947546356924235790) (lf 17114816731) (lf 17114816731))) (node (node (lf 106113677910173) (lf 1080950781316562974) (lf 106113677910173) (lf 106113677910173)) (node (lf 8523341883) (lf 8412724189696705167388) (lf 8523341883) (lf 8523341883)) (node (lf 70925010214945) (lf 1112510064172433428) (lf 70925010214945) (lf 70925010214945)) (node (lf 70926620958785) (lf 720657308803399700) (lf 70926620958785) (lf 70926620958785)))) (node (node (node (lf 900812294652477572) (lf 3457325) (lf 8117306070738196004896) (lf 900812294652477572)) (node (lf 1342130966965354530) (lf 1008913530995081268) (lf 1342130966965354530) (lf 1342130966965354530)) (node (lf 1794243) (lf 7822320301741961707564) (lf 1794243) (lf 1794243)) (node (lf 69826572574827) (lf 15973376110) (lf 69826572574827) (lf 69826572574827))) (node (node (lf 7822230220957885309074) (lf 3277151) (lf 891809488611885104) (lf 7822230220957885309074)) (node (lf 132504104607919) (lf 1026938372113596502) (lf 132504104607919) (lf 132504104607919)) (node (lf 52232641470535) (lf 8412616123096857378880) (lf 52232641470535) (lf 52232641470535)) (node (lf 1728691) (lf 999895880608120844) (lf 1728691) (lf 1728691))) (node (node (lf 121506840682645) (lf 1134990678310223896) (lf 140753461313646) (lf 121506840682645)) (node (lf 16711622837) (lf 6420223628153316507676) (lf 16711622837) (lf 16711622837)) (node (lf 8265136760400524181660) (lf 135799618306060) (lf 8265136760400524181660) (lf 8265136760400524181660)) (node (lf 16980599005) (lf 8707583856803861233678) (lf 16980599005) (lf 16980599005))) (node (node (lf 319523) (lf 900827139132686376) (lf 319523) (lf 319523)) (node (lf 11806492703664705568816) (lf 7895981169550786134046) (lf 11806492703664705568816) (lf 11806492703664705568816)) (node (lf 8634112179769926238370) (lf 16577151002) (lf 8634112179769926238370) (lf 8634112179769926238370)) (node (lf 141304224686273) (lf 792714903646765076) (lf 141304224686273) (lf 141304224686273))))) (node (node (node (node (lf 1597573) (lf 3178765) (lf 9445723839029763080212) (lf 1597573)) (node (lf 125906229436549) (lf 864785695783780396) (lf 125906229436549) (lf 125906229436549)) (node (lf 9445602264933327044768) (lf 8264925063722461151272) (lf 9445602264933327044768) (lf 9445602264933327044768)) (node (lf 1108012517094375590) (lf 16577232932) (lf 1108012517094375590) (lf 1108012517094375590))) (node (node (lf 927837190347636870) (lf 3522875) (lf 999887084515360800) (lf 927837190347636870)) (node (lf 3288719375) (lf 1116999922454822970) (lf 3288719375) (lf 3288719375)) (node (lf 6376005711) (lf 9150611975841031946284) (lf 6376005711) (lf 6376005711)) (node (lf 8855513644349823500462) (lf 81368424022028) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 2214797333) (lf 3309935) (lf 140749300564016) (lf 2214797333)) (node (lf 93091568007182266614972436) (lf 1080989264223535204) (lf 93091568007182266614972436) (lf 93091568007182266614972436)) (node (lf 8120967253) (lf 8412724213885960978504) (lf 8120967253) (lf 8120967253)) (node (lf 16443547861) (lf 655372) (lf 16443547861) (lf 16443547861))) (node (node (lf 122606352326799) (lf 1026906486276390940) (lf 122606352326799) (lf 122606352326799)) (node (lf 12550840477) (lf 9371720694350722990108) (lf 12550840477) (lf 12550840477)) (node (lf 122610245099679) (lf 129754385448972) (lf 122610245099679) (lf 122610245099679)) (node (lf 141304358887615) (lf 1062927584633323534) (lf 141304358887615) (lf 141304358887615)))) (node (node (node (lf 2483200005) (lf 3490073) (lf 8191093043734633545754) (lf 2483200005)) (node (lf 11745419427) (lf 1135014320024813612) (lf 11745419427) (lf 11745419427)) (node (lf 98531217785703672605851654) (lf 8855392010868080934952) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 68727060930661) (lf 12013142084) (lf 68727060930661) (lf 68727060930661))) (node (node (lf 1204243) (lf 3211591) (lf 96768029491236) (lf 1204243)) (node (lf 1071953480082833550) (lf 1135012668542779456) (lf 1071953480082833550) (lf 1071953480082833550)) (node (lf 6510223437) (lf 9150539919346505515054) (lf 6510223437) (lf 6510223437)) (node (lf 13577380161132323012656) (lf 1062934181702746124) (lf 13577380161132323012656) (lf 13577380161132323012656))) (node (node (lf 102814874558611) (lf 3391869) (lf 15972810820) (lf 102814874558611)) (node (lf 1515699) (lf 1144046255204073539) (lf 1515699) (lf 1515699)) (node (lf 14832853203) (lf 9298194957620464107604) (lf 14832853203) (lf 14832853203)) (node (lf 1153058410315284664) (lf 1153051255569743884) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 35736342749213) (lf 878304192522305566) (lf 35736342749213) (lf 35736342749213)) (node (lf 1135012671697354924) (lf 8265042150715703230492) (lf 1135012671697354924) (lf 1135012671697354924)) (node (lf 70925010329681) (lf 16577052686) (lf 70925010329681) (lf 70925010329681)) (node (lf 70927023808577) (lf 140747018862606) (lf 70927023808577) (lf 70927023808577)))) (node (node (node (lf 13355835527) (lf 3260709) (lf 10335420442) (lf 13355835527)) (node (lf 101716705222821) (lf 1080971124630487086) (lf 101716705222821) (lf 101716705222821)) (node (lf 876623) (lf 8855220876281263800364) (lf 876623) (lf 876623)) (node (lf 139104396091597) (lf 135804584968272) (lf 139104396091597) (lf 139104396091597))) (node (node (lf 83417800140907063963435012) (lf 3211609) (lf 8781641061171104284708) (lf 83417800140907063963435012)) (node (lf 62125695672361) (lf 1008922877850550356) (lf 62125695672361) (lf 62125695672361)) (node (lf 5704818709) (lf 8412670162993851039802) (lf 5704818709) (lf 5704818709)) (node (lf 2007267) (lf 891802890870751244) (lf 2007267) (lf 2007267))) (node (node (lf 51129237020685) (lf 878296495538143256) (lf 1071978764487606352) (lf 51129237020685)) (node (lf 4362543157) (lf 8265096191712208519192) (lf 4362543157) (lf 4362543157)) (node (lf 68725987057693) (lf 9372026976508780085344) (lf 68725987057693) (lf 68725987057693)) (node (lf 2072701) (lf 84671925010446) (lf 2072701) (lf 2072701))) (node (node (lf 123708011454623) (lf 1134993976845107230) (lf 123708011454623) (lf 123708011454623)) (node (lf 12953575599) (lf 9371954881531346681884) (lf 12953575599) (lf 12953575599)) (node (lf 141302345474209) (lf 1112518860265586708) (lf 141302345474209) (lf 141302345474209)) (node (lf 141304359002337) (lf 8707583860102396117012) (lf 141304359002337) (lf 141304359002337)))) (node (node (node (lf 1269899) (lf 3375413) (lf 792721500716531744) (lf 1269899)) (node (lf 3288702989) (lf 1080971125033140276) (lf 3288702989) (lf 3288702989)) (node (lf 1925259) (lf 9150485875051465343020) (lf 1925259) (lf 1925259)) (node (lf 69826438324327) (lf 720654007852449804) (lf 69826438324327) (lf 69826438324327))) (node (node (lf 1237015) (lf 3457381) (lf 990888681219424304) (lf 1237015)) (node (lf 132504104607913) (lf 1135024766928781398) (lf 132504104607913) (lf 132504104607913)) (node (lf 1108007568553951430) (lf 9150593972437638709312) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 8121131109) (lf 1153018270220419084) (lf 8121131109) (lf 8121131109))) (node (node (lf 1302559) (lf 878288799225069596) (lf 1302559) (lf 1302559)) (node (lf 12416524441) (lf 8264898035527627112476) (lf 12416524441) (lf 12416524441)) (node (lf 9298167940976408625308) (lf 98417296834572) (lf 9298167940976408625308) (lf 9298167940976408625308)) (node (lf 17249050861) (lf 738668409583337486) (lf 17249050861) (lf 17249050861))) (node (node (lf 1017911383462019235) (lf 1008898684836642856) (lf 1017911383462019235) (lf 1017911383462019235)) (node (lf 11806492703664302850080) (lf 8855337962174994251806) (lf 11806492703664302850080) (lf 11806492703664302850080)) (node (lf 13134604257418382426148) (lf 135800424005664) (lf 13134604257418382426148) (lf 13134604257418382426148)) (node (lf 141303956119745) (lf 8781442893991406600212) (lf 141303956119745) (lf 141303956119745))))) (node (node (node (node (lf 1597575) (lf 3293453) (lf 140747421515796) (lf 1597575)) (node (lf 8412526037914533249156) (lf 954870334929666092) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 1728707) (lf 9371729708147047514152) (lf 1728707) (lf 1728707)) (node (lf 7449976939) (lf 98418102501424) (lf 7449976939) (lf 7449976939))) (node (node (lf 3288457229) (lf 3440961) (lf 120957017227296) (lf 3288457229)) (node (lf 7449468943) (lf 900827140743299136) (lf 7449468943) (lf 7449468943)) (node (lf 7449731143) (lf 9372026947921477763116) (lf 7449731143) (lf 7449731143)) (node (lf 1974385) (lf 9932275724) (lf 1974385) (lf 1974385))) (node (node (lf 10805780629) (lf 3482023) (lf 1153030364848504900) (lf 10805780629)) (node (lf 16443187381) (lf 1135032459752079460) (lf 16443187381) (lf 16443187381)) (node (lf 8120967241) (lf 9298239987019668127816) (lf 8120967241) (lf 8120967241)) (node (lf 991351) (lf 999920069864292364) (lf 991351) (lf 991351))) (node (node (lf 122606218076303) (lf 1116978478823964700) (lf 122606218076303) (lf 122606218076303)) (node (lf 16980074653) (lf 9150368772665060474908) (lf 16980074653) (lf 16980074653)) (node (lf 9371954918371161194654) (lf 140754065293324) (lf 9371954918371161194654) (lf 9371954918371161194654)) (node (lf 9445881521099734106334) (lf 990869989521752078) (lf 9445881521099734106334) (lf 9445881521099734106334)))) (node (node (node (lf 1351813) (lf 3277083) (lf 792718201376342042) (lf 1351813)) (node (lf 15503515783) (lf 878304193596047406) (lf 15503515783) (lf 15503515783)) (node (lf 8486430125394151096454) (lf 8265105207707556298792) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 110016824881924623630630988) (lf 135804584968260) (lf 110016824881924623630630988) (lf 110016824881924623630630988))) (node (node (lf 10403094675) (lf 3162443) (lf 11006410788) (lf 10403094675)) (node (lf 1450033) (lf 954873085252239432) (lf 1450033) (lf 1450033)) (node (lf 7584096337) (lf 9298167915131978907694) (lf 7584096337) (lf 7584096337)) (node (lf 141303419347121) (lf 792721498568917004) (lf 141303419347121) (lf 141303419347121))) (node (node (lf 8043618171440365453450) (lf 3539325) (lf 13288210502) (lf 8043618171440365453450)) (node (lf 2023609) (lf 1144050654123114616) (lf 2023609) (lf 2023609)) (node (lf 16846151899) (lf 9298276022413756923988) (lf 16846151899) (lf 16846151899)) (node (lf 8523849851) (lf 6493920524759159963662) (lf 8523849851) (lf 8523849851))) (node (node (lf 35736342732825) (lf 954870333990141982) (lf 35736342732825) (lf 35736342732825)) (node (lf 1135012671294636188) (lf 9298059818845317169180) (lf 1135012671294636188) (lf 1135012671294636188)) (node (lf 8657838173) (lf 1112479277846396948) (lf 8657838173) (lf 8657838173)) (node (lf 70926889590897) (lf 693635711039127572) (lf 70926889590897) (lf 70926889590897)))) (node (node (node (lf 13490135175) (lf 3457321) (lf 120956614574106) (lf 13490135175)) (node (lf 828759099802173604) (lf 1135014320159031342) (lf 828759099802173604) (lf 828759099802173604)) (node (lf 1679555) (lf 9297996777246626889772) (lf 1679555) (lf 1679555)) (node (lf 9298240007368016167116) (lf 2023504) (lf 9298240007368016167116) (lf 9298240007368016167116))) (node (node (lf 99516071190675) (lf 3195229) (lf 140748495257636) (lf 99516071190675)) (node (lf 4362477609) (lf 1035944475614822484) (lf 4362477609) (lf 4362477609)) (node (lf 134155184283858) (lf 8855446063959214129210) (lf 134155184283858) (lf 134155184283858)) (node (lf 2023651) (lf 11006148620) (lf 2023651) (lf 2023651))) (node (node (lf 10478164982626875768844) (lf 878307490654584856) (lf 17180917840) (lf 10478164982626875768844)) (node (lf 4362543145) (lf 9150593950447406153752) (lf 4362543145) (lf 4362543145)) (node (lf 105181121531399715726917660) (lf 9298276032309361573990) (lf 105181121531399715726917660) (lf 105181121531399715726917660)) (node (lf 14020102025499227619420) (lf 6051252710184853962766) (lf 14020102025499227619420) (lf 14020102025499227619420))) (node (node (lf 123708011454617) (lf 774711504212951080) (lf 123708011454617) (lf 123708011454617)) (node (lf 12819325087) (lf 9150666010240467468316) (lf 12819325087) (lf 12819325087)) (node (lf 1153045214564941984) (lf 1112485875318915098) (lf 1153045214564941984) (lf 1153045214564941984)) (node (lf 141304358969537) (lf 8117306064141126238228) (lf 141304358969537) (lf 141304358969537)))) (node (node (node (lf 5167620109) (lf 3506485) (lf 8707655924293503942688) (lf 5167620109)) (node (lf 7315234829) (lf 1144021519816441908) (lf 7315234829) (lf 7315234829)) (node (lf 6241787981) (lf 8855392013067104190508) (lf 6241787981) (lf 6241787981)) (node (lf 110621361578709332567834702) (lf 891790796242665484) (lf 110621361578709332567834702) (lf 110621361578709332567834702))) (node (node (lf 10268893331) (lf 3457383) (lf 1071953475720052784) (lf 10268893331)) (node (lf 1080969475564880044) (lf 1026943873429831776) (lf 1080969475564880044) (lf 1080969475564880044)) (node (lf 9076798001593970114710) (lf 9298239982621621616704) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 8389566549) (lf 122052099473420) (lf 8389566549) (lf 8389566549))) (node (node (lf 52228882915351) (lf 878296495806578716) (lf 52228882915351) (lf 52228882915351)) (node (lf 1531963) (lf 9297915703657241051164) (lf 1531963) (lf 1531963)) (node (lf 69825498701855) (lf 12013043724) (lf 69825498701855) (lf 69825498701855)) (node (lf 16980549853) (lf 792711604306575374) (lf 16980549853) (lf 16980549853))) (node (node (lf 55528894308389) (lf 1035935127954047016) (lf 55528894308389) (lf 55528894308389)) (node (lf 106115691323553) (lf 9298113863140357341214) (lf 106115691323553) (lf 106115691323553)) (node (lf 134156258156770) (lf 12013797408) (lf 134156258156770) (lf 134156258156770)) (node (lf 9482770506747171569856) (lf 9932668948) (lf 9482770506747171569856) (lf 9482770506747171569856)))))) (node (node (node (node (node (lf 286727) (lf 3227907) (lf 9932767252) (lf 286727)) (node (lf 99517145063587) (lf 1135014319756378152) (lf 99517145063587) (lf 99517145063587)) (node (lf 17248559289) (lf 9372080983420424912926) (lf 17248559289) (lf 17248559289)) (node (lf 134156258156708) (lf 98417297096740) (lf 134156258156708) (lf 134156258156708))) (node (node (lf 3154239495) (lf 3473719) (lf 999887084515262496) (lf 3154239495)) (node (lf 11068532859376786243596) (lf 1008908580441292858) (lf 11068532859376786243596) (lf 11068532859376786243596)) (node (lf 5167947789) (lf 8412679162496524402732) (lf 5167947789) (lf 5167947789)) (node (lf 140203907735783) (lf 1062927584632881164) (lf 140203907735783) (lf 140203907735783))) (node (node (lf 14429642899) (lf 3260781) (lf 8781641067768174051376) (lf 14429642899)) (node (lf 1482931) (lf 1117015865977405536) (lf 1482931) (lf 1482931)) (node (lf 6510272585) (lf 8412670170690432434248) (lf 6510272585) (lf 6510272585)) (node (lf 16980582645) (lf 108857020432396) (lf 16980582645) (lf 16980582645))) (node (node (lf 88521357615255) (lf 864776899690758172) (lf 88521357615255) (lf 88521357615255)) (node (lf 16845856923) (lf 7822194192156302082076) (lf 16845856923) (lf 16845856923)) (node (lf 105785658228184424664121374) (lf 120958292295692) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (node (lf 115457138711704186634747966) (lf 8707655914397899292686) (lf 115457138711704186634747966) (lf 115457138711704186634747966)))) (node (node (node (lf 1597587) (lf 3490065) (lf 720660607338283034) (lf 1597587)) (node (lf 6912548903) (lf 1035935128222482476) (lf 6912548903) (lf 6912548903)) (node (lf 97926681079912863791333380) (lf 8855301938875533361192) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 16846266603) (lf 1112511165563125808) (lf 16846266603) (lf 16846266603))) (node (node (lf 3288604685) (lf 3178821) (lf 129753110380576) (lf 3288604685)) (node (lf 105015240155279) (lf 1026926277485690944) (lf 105015240155279) (lf 105015240155279)) (node (lf 14966972615) (lf 9297996778346138517550) (lf 14966972615) (lf 14966972615)) (node (lf 70926084202545) (lf 738675003700232204) (lf 70926084202545) (lf 70926084202545))) (node (node (lf 32437673631771) (lf 3424633) (lf 130849266335812) (lf 32437673631771)) (node (lf 9002839869819446395028) (lf 1117019164512288870) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 12691900407449651839000) (lf 9371909876321398472788) (lf 12691900407449651839000) (lf 12691900407449651839000)) (node (lf 2089207) (lf 14898937868) (lf 2089207) (lf 2089207))) (node (node (lf 8191210140627843104918) (lf 774706006654812190) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 16980123821) (lf 9150422815860589019164) (lf 16980123821) (lf 16980123821)) (node (lf 6510338141) (lf 1112485874513608718) (lf 6510338141) (lf 6510338141)) (node (lf 2105473) (lf 1152999578523009038) (lf 2105473) (lf 2105473)))) (node (node (node (lf 4764852231) (lf 3359007) (lf 96767358402586) (lf 4764852231)) (node (lf 1333091880732508196) (lf 963877534318641198) (lf 1333091880732508196) (lf 1333091880732508196)) (node (lf 4899528773) (lf 9298194933431208296488) (lf 4899528773) (lf 4899528773)) (node (lf 110016824881924623227781164) (lf 135805658841156) (lf 110016824881924623227781164) (lf 110016824881924623227781164))) (node (node (lf 7748434236364146507923) (lf 3342667) (lf 999889283538616356) (lf 7748434236364146507923)) (node (lf 35737416622121) (lf 1035937878545055816) (lf 35737416622121) (lf 35737416622121)) (node (lf 14698602707) (lf 9372080992216517935150) (lf 14698602707) (lf 14698602707)) (node (lf 140753663541424) (lf 999887084514967564) (lf 140753663541424) (lf 140753663541424))) (node (node (lf 51129505521691) (lf 3473791) (lf 130855172161606) (lf 51129505521691)) (node (lf 1564823) (lf 8264916047727113371672) (lf 1564823) (lf 1564823)) (node (lf 1810525) (lf 9150621006130030886998) (lf 1810525) (lf 1810525)) (node (lf 16980599019) (lf 8707529813608332689422) (lf 16980599019) (lf 16980599019))) (node (node (lf 6510092321) (lf 1026907585788018718) (lf 6510092321) (lf 6510092321)) (node (lf 8523358271) (lf 9298113862040845713436) (lf 8523358271) (lf 8523358271)) (node (lf 8657838161) (lf 98416223453204) (lf 8657838161) (lf 8657838161)) (node (lf 70926889394241) (lf 9445426601454356086804) (lf 70926889394241) (lf 70926889394241)))) (node (node (node (lf 92369178378372) (lf 3260715) (lf 6493992592248802672672) (lf 92369178378372)) (node (lf 7181131811) (lf 954870335466537012) (lf 7181131811) (lf 7181131811)) (node (lf 1794255) (lf 9150449846254446313516) (lf 1794255) (lf 1794255)) (node (lf 9298240007367613317292) (lf 14899634270) (lf 9298240007367613317292) (lf 9298240007367613317292))) (node (node (lf 117110136348821) (lf 3162463) (lf 11811717168) (lf 117110136348821)) (node (lf 132503030849709) (lf 1144030866671910996) (lf 132503030849709) (lf 132503030849709)) (node (lf 134155184283796) (lf 9372080998813587701818) (lf 134155184283796) (lf 134155184283796)) (node (lf 2056371) (lf 891809487940616204) (lf 2056371) (lf 2056371))) (node (node (lf 121506572230805) (lf 1026927927625547800) (lf 8781713150650979549278) (lf 121506572230805)) (node (lf 12953526453) (lf 9150296715071022415900) (lf 12953526453) (lf 12953526453)) (node (lf 139103322218653) (lf 98415820259340) (lf 139103322218653) (lf 139103322218653)) (node (lf 17249050875) (lf 8117288046444081840142) (lf 17249050875) (lf 17249050875))) (node (node (lf 1008911880453062808) (lf 878304193193394216) (lf 1008911880453062808) (lf 1008911880453062808)) (node (lf 1581121) (lf 9372080982320913285148) (lf 1581121) (lf 1581121)) (node (lf 15369789603) (lf 135800021450778) (lf 15369789603) (lf 15369789603)) (node (lf 141304224751841) (lf 9445471637450629873684) (lf 141304224751841) (lf 141304224751841))))) (node (node (node (node (lf 1138821) (lf 3514795) (lf 8191345242015231868948) (lf 1138821)) (node (lf 125905692598437) (lf 810742500255236140) (lf 125905692598437) (lf 125905692598437)) (node (lf 106115288670369) (lf 9297933724652820332584) (lf 106115288670369) (lf 106115288670369)) (node (lf 131407143297191) (lf 990890335318802468) (lf 131407143297191) (lf 131407143297191))) (node (node (lf 113811198828687) (lf 3391803) (lf 1153009474127560736) (lf 113811198828687)) (node (lf 15906218149) (lf 1035935129162006586) (lf 15906218149) (lf 15906218149)) (node (lf 15906611405) (lf 9298167914032467279916) (lf 15906611405) (lf 15906611405)) (node (lf 140203773452463) (lf 720657306387382284) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 7895918115861830975622) (lf 3211631) (lf 9445732861622180626480) (lf 7895918115861830975622)) (node (lf 1482805) (lf 1144037463741677664) (lf 1482805) (lf 1482805)) (node (lf 5839069209) (lf 8486466154184659615816) (lf 5839069209) (lf 5839069209)) (node (lf 16980549861) (lf 1071965570347876364) (lf 16980549861) (lf 16980549861))) (node (node (lf 88521357582479) (lf 963877533110681628) (lf 88521357582479) (lf 88521357582479)) (node (lf 12953542813) (lf 8855211860285916020764) (lf 12953542813) (lf 12953542813)) (node (lf 123710025162911) (lf 1466380) (lf 123710025162911) (lf 123710025162911)) (node (lf 141304358985967) (lf 78070694838286) (lf 141304358985967) (lf 141304358985967)))) (node (node (node (lf 1409392645) (lf 3375385) (lf 9445453626350655242266) (lf 1409392645)) (node (lf 11745435815) (lf 1116987274916986924) (lf 11745435815) (lf 11745435815)) (node (lf 56630687899719) (lf 7896161319033439420456) (lf 56630687899719) (lf 56630687899719)) (node (lf 68726792478821) (lf 1071955129416925232) (lf 68726792478821) (lf 68726792478821))) (node (node (lf 1225005489071439884) (lf 3293509) (lf 792723699739787300) (lf 1225005489071439884)) (node (lf 131404458745999) (lf 1080971125838446656) (lf 131404458745999) (lf 131404458745999)) (node (lf 14966972559) (lf 8265042160611307880494) (lf 14966972559) (lf 14966972559)) (node (lf 62129722499121) (lf 990876586591076364) (lf 62129722499121) (lf 62129722499121))) (node (node (lf 10404368998033204142098) (lf 3187075) (lf 14898937924) (lf 10404368998033204142098)) (node (lf 516119) (lf 1117024662070427760) (lf 516119) (lf 516119)) (node (lf 6241869851) (lf 9298167936022699835476) (lf 6241869851) (lf 6241869851)) (node (lf 13872528070710259515448) (lf 15972810764) (lf 13872528070710259515448) (lf 13872528070710259515448))) (node (node (lf 1318945) (lf 810734803673841694) (lf 1318945) (lf 1318945)) (node (lf 16980025501) (lf 8855301932278463594524) (lf 16980025501) (lf 16980025501)) (node (lf 6510338129) (lf 990890333842407438) (lf 6510338129) (lf 6510338129)) (node (lf 70927023841345) (lf 122055320911886) (lf 70927023841345) (lf 70927023841345)))) (node (node (node (lf 1630343) (lf 3178789) (lf 10335322138) (lf 1630343)) (node (lf 97318121824421) (lf 1026927929101942830) (lf 97318121824421) (lf 97318121824421)) (node (lf 745549) (lf 7084333445201925619756) (lf 745549) (lf 745549)) (node (lf 139104396091621) (lf 120958292295760) (lf 139104396091621) (lf 139104396091621))) (node (node (lf 46731190542357) (lf 3260753) (lf 1153011673150914596) (lf 46731190542357)) (node (lf 7583703087) (lf 1144024269602144328) (lf 7583703087) (lf 7583703087)) (node (lf 1744981) (lf 9298059835337991585850) (lf 1744981) (lf 1744981)) (node (lf 111830139851395718072385586) (lf 1153009474127265804) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 18143888187405) (lf 711652313336627224) (lf 1071977664975962192) (lf 18143888187405)) (node (lf 2023575) (lf 8265006119719660945432) (lf 2023575) (lf 2023575)) (node (lf 68725987057749) (lf 9298185957018279116896) (lf 68725987057749) (lf 68725987057749)) (node (lf 17114816699) (lf 693632412504244238) (lf 17114816699) (lf 17114816699))) (node (node (lf 123705863954589) (lf 1080971123556745246) (lf 123705863954589) (lf 123705863954589)) (node (lf 4228243487) (lf 8855446047466539712540) (lf 4228243487) (lf 4228243487)) (node (lf 141302345490653) (lf 12013699092) (lf 141302345490653) (lf 141302345490653)) (node (lf 70926084087873) (lf 720657309608706068) (lf 70926084087873) (lf 70926084087873)))) (node (node (node (lf 109962438312070) (lf 3506477) (lf 90170691190816) (lf 109962438312070)) (node (lf 1342130966965370914) (lf 1026919680415924276) (lf 1342130966965370914) (lf 1342130966965370914)) (node (lf 1925315) (lf 7896107278036934131756) (lf 1925315) (lf 1925315)) (node (lf 69826572574823) (lf 16577839214) (lf 69826572574823) (lf 69826572574823))) (node (node (lf 7822230218758660702340) (lf 3318163) (lf 8191246178216592326704) (lf 7822230218758660702340)) (node (lf 106114751766697) (lf 1026938375871692886) (lf 106114751766697) (lf 106114751766697)) (node (lf 122609976631495) (lf 8855337980866691924032) (lf 122609976631495) (lf 122609976631495)) (node (lf 9224480056518695862450) (lf 11811553292) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 14832378013) (lf 1135014318682636312) (lf 14832378013) (lf 14832378013)) (node (lf 12953526441) (lf 6862945485923151052828) (lf 12953526441) (lf 12953526441)) (node (lf 9298167940976811344028) (lf 135800021008396) (lf 9298167940976811344028) (lf 9298167940976811344028)) (node (lf 141304224719069) (lf 9445453619753585475598) (lf 141304224719069) (lf 141304224719069))) (node (node (lf 11208532131) (lf 954855489308098600) (lf 11208532131) (lf 11208532131)) (node (lf 11806492703664705568800) (lf 8264916051025648255006) (lf 11806492703664705568800) (lf 11806492703664705568800)) (node (lf 1876069) (lf 806241101060374560) (lf 1876069) (lf 1876069)) (node (lf 141304224555201) (lf 8117360107336654782484) (lf 141304224555201) (lf 141304224555201))))) (node (node (node (node (lf 1138823) (lf 3195149) (lf 9445732846229017837588) (lf 1138823)) (node (lf 6641602578041397330052) (lf 878307491996762156) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 565315) (lf 8412499016312405999656) (lf 565315) (lf 565315)) (node (lf 1108016365720617126) (lf 1062947929356861476) (lf 1108016365720617126) (lf 1108016365720617126))) (node (node (lf 927837191354310794) (lf 3350935) (lf 10738073632) (lf 927837191354310794)) (node (lf 7449485359) (lf 1135009370007896122) (lf 7449485359) (lf 7449485359)) (node (lf 7449747535) (lf 9298194935630231552044) (lf 7449747535) (lf 7449747535)) (node (lf 9372026984762365821102) (lf 81369229328396) (lf 9372026984762365821102) (lf 9372026984762365821102))) (node (node (lf 10330428900450345598996) (lf 3342703) (lf 8781713125362212110384) (lf 10330428900450345598996)) (node (lf 11363716796102272647188) (lf 1080989267981631588) (lf 11363716796102272647188) (lf 11363716796102272647188)) (node (lf 6510256153) (lf 9150593976835685220424) (lf 6510256153) (lf 6510256153)) (node (lf 16443547829) (lf 129749620490252) (lf 16443547829) (lf 16443547829))) (node (node (lf 122608365609119) (lf 1026927927893983260) (lf 122608365609119) (lf 122608365609119)) (node (lf 16980074677) (lf 7822203199355556839452) (lf 16980074677) (lf 16980074677)) (node (lf 140202699579551) (lf 135805524606988) (lf 140202699579551) (lf 140202699579551)) (node (lf 140204578824415) (lf 1071934784022282254) (lf 140204578824415) (lf 140204578824415)))) (node (node (node (lf 4630683653) (lf 3162395) (lf 90170288537626) (lf 4630683653)) (node (lf 15503515811) (lf 1144021519279570988) (lf 15503515811) (lf 15503515811)) (node (lf 127008023060679) (lf 9150539916047970631720) (lf 127008023060679) (lf 127008023060679)) (node (lf 62129722662957) (lf 16576544836) (lf 62129722662957) (lf 62129722662957))) (node (node (lf 1812111379) (lf 3227975) (lf 8707655926492527198244) (lf 1812111379)) (node (lf 1071961176731410574) (lf 1135014321366990912) (lf 1071961176731410574) (lf 1071961176731410574)) (node (lf 7583965261) (lf 9298113871936450363438) (lf 7583965261) (lf 7583965261)) (node (lf 141303419363565) (lf 1071941381091704844) (lf 141303419363565) (lf 141303419363565))) (node (node (lf 6862900449933387776138) (lf 3416479) (lf 17180917828) (lf 6862900449933387776138)) (node (lf 1564857) (lf 1144046259834699888) (lf 1564857) (lf 1564857)) (node (lf 16846135515) (lf 9150666041026793046100) (lf 16846135515) (lf 16846135515)) (node (lf 136905708437688) (lf 5682263785514463297550) (lf 136905708437688) (lf 136905708437688))) (node (node (lf 35736342749209) (lf 864777999202385950) (lf 35736342749209) (lf 35736342749209)) (node (lf 1135012671697354908) (lf 8412616103305648078876) (lf 1135012671697354908) (lf 1135012671697354908)) (node (lf 53332689952801) (lf 1062947927880466446) (lf 53332689952801) (lf 53332689952801)) (node (lf 70927023743073) (lf 8781713106670514438158) (lf 70927023743073) (lf 70927023743073)))) (node (node (node (lf 13355901063) (lf 3309861) (lf 1062934181703188506) (lf 13355901063)) (node (lf 11879653541) (lf 1116988374428614702) (lf 11879653541) (lf 11879653541)) (node (lf 876635) (lf 9150368781461153497132) (lf 876635) (lf 876635)) (node (lf 139104396091565) (lf 655411) (lf 139104396091565) (lf 139104396091565))) (node (node (lf 83418980732527781374738436) (lf 3227993) (lf 122056797306916) (lf 83418980732527781374738436)) (node (lf 4362477613) (lf 1026937272601968724) (lf 4362477613) (lf 4362477613)) (node (lf 51132995510293) (lf 8855392020763685584954) (lf 51132995510293) (lf 51132995510293)) (node (lf 2007251) (lf 90165322481676) (lf 2007251) (lf 2007251))) (node (node (lf 10477894764999764770828) (lf 878297595049787416) (lf 1153043558988234832) (lf 10477894764999764770828)) (node (lf 3825639465) (lf 9150539907251877609496) (lf 3825639465) (lf 3825639465)) (node (lf 68725718556701) (lf 9298276029010826690656) (lf 68725718556701) (lf 68725718556701)) (node (lf 70926889607277) (lf 8707556835206096961550) (lf 70926889607277) (lf 70926889607277))) (node (node (lf 106113677893785) (lf 1135014319085289502) (lf 106113677893785) (lf 106113677893785)) (node (lf 12953575583) (lf 9298185919634883772444) (lf 12953575583) (lf 12953575583)) (node (lf 140752589668572) (lf 806234503587856410) (lf 140752589668572) (lf 140752589668572)) (node (lf 141304359002305) (lf 6493992585651732906004) (lf 141304359002305) (lf 141304359002305)))) (node (node (node (lf 1946263557) (lf 3391797) (lf 8117360113933724549152) (lf 1946263557)) (node (lf 7315267629) (lf 1116999922052169780) (lf 7315267629) (lf 7315267629)) (node (lf 8634058124478226382986) (lf 8265096202707324796972) (lf 8634058124478226382986) (lf 8634058124478226382986)) (node (lf 69826438324271) (lf 738668406630367244) (lf 69826438324271) (lf 69826438324271))) (node (node (lf 2080579607) (lf 3539301) (lf 999895880608383024) (lf 2080579607)) (node (lf 864788446912544936) (lf 1144031962425442390) (lf 864788446912544936) (lf 864788446912544936)) (node (lf 1108007568553951382) (lf 9298167925027583557696) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 8121131093) (lf 108856349327372) (lf 8121131093) (lf 8121131093))) (node (node (lf 18144022454287) (lf 756690508633669660) (lf 18144022454287) (lf 18144022454287)) (node (lf 16711622825) (lf 8486258964412544385052) (lf 16711622825) (lf 16711622825)) (node (lf 1826911) (lf 135800692178956) (lf 1826911) (lf 1826911)) (node (lf 17249050845) (lf 8117306060842591354894) (lf 17249050845) (lf 17249050845))) (node (node (lf 1351717) (lf 1008913530189774888) (lf 1351717) (lf 1351717)) (node (lf 12953575601) (lf 8265096195010743402526) (lf 12953575601) (lf 12953575601)) (node (lf 13134604253569890156580) (lf 98417028759584) (lf 13134604253569890156580) (lf 13134604253569890156580)) (node (lf 141303419248833) (lf 891794094777991188) (lf 141303419248833) (lf 141303419248833))))) (node (node (node (node (lf 1204363) (lf 3326221) (lf 8781713109969049321492) (lf 1204363)) (node (lf 8412526040113556504708) (lf 1008900883859898412) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 1859779) (lf 7822257249148155150376) (lf 1859779) (lf 1859779)) (node (lf 893035) (lf 135801497845808) (lf 893035) (lf 893035))) (node (node (lf 5435940877) (lf 3473729) (lf 8707854082677108604960) (lf 5435940877)) (node (lf 61026049777679) (lf 954870336271843392) (lf 61026049777679) (lf 61026049777679)) (node (lf 5302181903) (lf 9298276000423524368428) (lf 5302181903) (lf 5302181903)) (node (lf 70926084202605) (lf 1062930883167813644) (lf 70926084202605) (lf 70926084202605))) (node (node (lf 12416393365) (lf 3391859) (lf 120952453726276) (lf 12416393365)) (node (lf 101716973625493) (lf 1135032463510175844) (lf 101716973625493) (lf 101716973625493)) (node (lf 8120967193) (lf 9372026963314640552008) (lf 8120967193) (lf 8120967193)) (node (lf 1040503) (lf 14764703756) (lf 1040503) (lf 1040503))) (node (node (lf 122606218043535) (lf 1116999920441557020) (lf 122606218043535) (lf 122606218043535)) (node (lf 12953493677) (lf 9297942725255005323292) (lf 12953493677) (lf 12953493677)) (node (lf 9371954918371161129118) (lf 806225706689396750) (lf 9371954918371161129118) (lf 9371954918371161129118)) (node (lf 9445881521099734106302) (lf 999877188910710798) (lf 9445881521099734106302) (lf 9445881521099734106302)))) (node (node (node (lf 11074183301) (lf 3293467) (lf 7305703371390492999706) (lf 11074183301)) (node (lf 8486285992611741450374) (lf 864786795295408174) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 8486466154191170060422) (lf 9150548923247225389096) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 110016824881924623630630956) (lf 1466436) (lf 110016824881924623630630956) (lf 110016824881924623630630956))) (node (node (lf 14161191059) (lf 3195211) (lf 1062939679261229092) (lf 14161191059)) (node (lf 26941189365801) (lf 963880284506996808) (lf 26941189365801) (lf 26941189365801)) (node (lf 101553901350691461298487368) (lf 9298194936729743179822) (lf 101553901350691461298487368) (lf 101553901350691461298487368)) (node (lf 140753663541484) (lf 87965493886988) (lf 140753663541484) (lf 140753663541484))) (node (node (lf 8043618172539877081226) (lf 3359103) (lf 1062958370958999622) (lf 8043618172539877081226)) (node (lf 1564851) (lf 1144050657881211000) (lf 1564851) (lf 1564851)) (node (lf 14967070875) (lf 9372062998708729348180) (lf 14967070875) (lf 14967070875)) (node (lf 8389615675) (lf 666610814739972110) (lf 8389615675) (lf 8389615675))) (node (node (lf 4362346525) (lf 963857191004717086) (lf 4362346525) (lf 4362346525)) (node (lf 1564735) (lf 8265096193911231774748) (lf 1564735) (lf 1564735)) (node (lf 6510321697) (lf 806241100255068180) (lf 6510321697) (lf 6510321697)) (node (lf 70926889590881) (lf 693635711844433940) (lf 70926889590881) (lf 70926889590881)))) (node (node (node (lf 11342651525) (lf 3522857) (lf 8781650062872800903194) (lf 11342651525)) (node (lf 3959808045) (lf 1144021519413788718) (lf 3959808045) (lf 3959808045)) (node (lf 1794253) (lf 7379562415175108132908) (lf 1794253) (lf 1794253)) (node (lf 9298240007368016167084) (lf 129754385449040) (lf 9298240007368016167084) (lf 9298240007368016167084))) (node (node (lf 99516339658901) (lf 3244381) (lf 891809487940780080) (lf 99516339658901)) (node (lf 7583703081) (lf 1080980471888609364) (lf 7583703081) (lf 7583703081)) (node (lf 120960574963860) (lf 9298167921729048674362) (lf 120960574963860) (lf 120960574963860)) (node (lf 2023635) (lf 1062939679260966924) (lf 2023635) (lf 2023635))) (node (node (lf 88521223397525) (lf 954870333587488792) (lf 1071986461069115472) (lf 88521223397525)) (node (lf 4362543129) (lf 7895918118056491204636) (lf 4362543129) (lf 4362543129)) (node (lf 105181121517887267174711324) (lf 9298276037806919712880) (lf 105181121517887267174711324) (lf 105181121517887267174711324)) (node (lf 14020102025499227553884) (lf 6493974567954688507918) (lf 14020102025499227553884) (lf 14020102025499227553884))) (node (node (lf 864779649745649816) (lf 878296496611885096) (lf 864779649745649816) (lf 864779649745649816)) (node (lf 17114325179) (lf 9298239962830412316700) (lf 17114325179) (lf 17114325179)) (node (lf 140752589668512) (lf 98416626008090) (lf 140752589668512) (lf 140752589668512)) (node (lf 141304358904033) (lf 8191093040436098662420) (lf 141304358904033) (lf 141304358904033)))) (node (node (node (lf 5167751181) (lf 3522869) (lf 8781442900588476366880) (lf 5167751181)) (node (lf 26941055082509) (lf 864793392365174842) (lf 26941055082509) (lf 26941055082509)) (node (lf 7315529805) (lf 9150539918246993887276) (lf 7315529805) (lf 7315529805)) (node (lf 110621361578709332567638062) (lf 78070694395916) (lf 110621361578709332567638062) (lf 110621361578709332567638062))) (node (node (lf 10671562903) (lf 3539303) (lf 1153018270220681264) (lf 10671562903)) (node (lf 1080969475564880040) (lf 1035951072684589152) (lf 1080969475564880040) (lf 1080969475564880040)) (node (lf 6510272597) (lf 9372026958916594040896) (lf 6510272597) (lf 6510272597)) (node (lf 8389566517) (lf 557068) (lf 8389566517) (lf 8389566517))) (node (node (lf 52228882915343) (lf 783712106397941788) (lf 52228882915343) (lf 52228882915343)) (node (lf 4228341787) (lf 9371702679952213475356) (lf 4228341787) (lf 4228341787)) (node (lf 69825364418591) (lf 16576446476) (lf 69825364418591) (lf 69825364418591)) (node (lf 16980484317) (lf 7305703364793423233038) (lf 16980484317) (lf 16980484317))) (node (node (lf 55528894341157) (lf 1080956278874701864) (lf 55528894341157) (lf 55528894341157)) (node (lf 141300197744817) (lf 8855446048566051340318) (lf 141300197744817) (lf 141300197744817)) (node (lf 1099008066820260004) (lf 16577200160) (lf 1099008066820260004) (lf 1099008066820260004)) (node (lf 9482770506746634698944) (lf 1062930883168206868) (lf 9482770506746634698944) (lf 9482770506746634698944)))))) (node (node (node (node (node (lf 286739) (lf 3293443) (lf 1062930883168305172) (lf 286739)) (node (lf 125905424130211) (lf 1144021519011135528) (lf 125905424130211) (lf 125905424130211)) (node (lf 12953460897) (lf 7822194198753371848744) (lf 12953460897) (lf 12953460897)) (node (lf 1892455) (lf 135800692441124) (lf 1892455) (lf 1892455))) (node (node (lf 3154370575) (lf 3506487) (lf 10737975328) (lf 3154370575)) (node (lf 11879686309) (lf 1008913531397734458) (lf 11879686309) (lf 11879686309)) (node (lf 7315628109) (lf 9371909854331165917228) (lf 7315628109) (lf 7315628109)) (node (lf 132507192058031) (lf 1071934784021839884) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 10671546503) (lf 3309933) (lf 9445723854422925869104) (lf 10671546503)) (node (lf 1532083) (lf 1135030260728823904) (lf 1532083) (lf 1532083)) (node (lf 8120967255) (lf 8486457146985404858440) (lf 8120967255) (lf 8120967255)) (node (lf 16712114405) (lf 990900775847247884) (lf 16712114405) (lf 16712114405))) (node (node (lf 88521357615247) (lf 878307490923020316) (lf 88521357615247) (lf 88521357615247)) (node (lf 1126004372998078618) (lf 8264916049926136627228) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 105785658228184424395685918) (lf 135804450734092) (lf 105785658228184424395685918) (lf 105785658228184424395685918)) (node (lf 115457138711704186634616894) (lf 8781442890692871716878) (lf 115457138711704186634616894) (lf 115457138711704186634616894)))) (node (node (node (lf 1597603) (lf 3178773) (lf 8117288053041151606810) (lf 1597603)) (node (lf 6912598055) (lf 1080958477897957420) (lf 6912598055) (lf 6912598055)) (node (lf 97926681115941660810297348) (lf 9150449844055423057960) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 16846282987) (lf 16577331248) (lf 16846282987) (lf 16846282987))) (node (node (lf 5436088333) (lf 3195205) (lf 130852622024736) (lf 5436088333)) (node (lf 131404458762415) (lf 1026927930309902400) (lf 131404458762415) (lf 131404458762415)) (node (lf 16040714439) (lf 8855301942174068244526) (lf 16040714439) (lf 16040714439)) (node (lf 62129856716849) (lf 792718200033984524) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 50031738724379) (lf 3449251) (lf 140746078945348) (lf 50031738724379)) (node (lf 516153) (lf 1135033563021803622) (lf 516153) (lf 516153)) (node (lf 1794139) (lf 8412724220483030745172) (lf 1794139) (lf 1794139)) (node (lf 2023655) (lf 1071978764487606284) (lf 2023655) (lf 2023655))) (node (node (lf 8191210140627843104910) (lf 878296495940796446) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 16980123805) (lf 9297996768450533867548) (lf 16980123805) (lf 16980123805)) (node (lf 53332690051153) (lf 98415820701710) (lf 53332690051153) (lf 53332690051153)) (node (lf 70927023841401) (lf 8191345238716696985614) (lf 70927023841401) (lf 70927023841401)))) (node (node (node (lf 1171591) (lf 3440927) (lf 8781442897289941483546) (lf 1171591)) (node (lf 1333096278779019300) (lf 1008901983371526190) (lf 1333096278779019300) (lf 1333096278779019300)) (node (lf 5436416071) (lf 9298239969427482083368) (lf 5436416071) (lf 5436416071)) (node (lf 132507057873125) (lf 108863664291910) (lf 132507057873125) (lf 132507057873125))) (node (node (lf 1220629) (lf 3178833) (lf 11006509092) (lf 1220629)) (node (lf 3288719401) (lf 1080973874818842696) (lf 3288719401) (lf 3288719401)) (node (lf 14430134419) (lf 8265006135112823734324) (lf 14430134419) (lf 14430134419)) (node (lf 140753663525040) (lf 10737680396) (lf 140753663525040) (lf 140753663525040))) (node (node (lf 15944730714125) (lf 3539327) (lf 999920069864292432) (lf 15944730714125)) (node (lf 2023615) (lf 8412490000317058220056) (lf 2023615) (lf 2023615)) (node (lf 68725987057755) (lf 9371981935014948159574) (lf 68725987057755) (lf 68725987057755)) (node (lf 16980598971) (lf 9445399576558056931342) (lf 16980598971) (lf 16980598971))) (node (node (lf 87046201075363972919820312) (lf 1026927928028200990) (lf 87046201075363972919820312) (lf 87046201075363972919820312)) (node (lf 4228341807) (lf 8265105201110486532124) (lf 4228341807) (lf 4228341807)) (node (lf 6510223393) (lf 135799618797588) (lf 6510223393) (lf 6510223393)) (node (lf 70926621089889) (lf 6051252713483388846100) (lf 70926621089889) (lf 70926621089889)))) (node (node (node (lf 109961364422788) (lf 3309867) (lf 738678304382681120) (lf 109961364422788)) (node (lf 1342130966160048162) (lf 963877534721294388) (lf 1342130966160048162) (lf 1342130966160048162)) (node (lf 1925327) (lf 9298023798844391161900) (lf 1925327) (lf 1925327)) (node (lf 1957999) (lf 16577708126) (lf 1957999) (lf 1957999))) (node (node (lf 6641530511650192507012) (lf 3211615) (lf 1062946276330995760) (lf 6641530511650192507012)) (node (lf 106114751783081) (lf 1008923973604081750) (lf 106114751783081) (lf 106114751783081)) (node (lf 1761367) (lf 7822320312737077985344) (lf 1761367) (lf 1761367)) (node (lf 1859795) (lf 96762392346636) (lf 1859795) (lf 1859795))) (node (node (lf 14832345243) (lf 1080971123154092056) (lf 9445795937305731367006) (lf 14832345243)) (node (lf 12416622761) (lf 9371657643955939688476) (lf 12416622761) (lf 12416622761)) (node (lf 139103053717661) (lf 135799215603724) (lf 139103053717661) (lf 139103053717661)) (node (lf 139105067180253) (lf 8191075022739054264334) (lf 139105067180253) (lf 139105067180253))) (node (node (lf 1335331) (lf 864783496760524840) (lf 1335331) (lf 1335331)) (node (lf 70922862469153) (lf 6420223629252828135454) (lf 70922862469153) (lf 70922862469153)) (node (lf 15772475619) (lf 1112511164086730778) (lf 15772475619) (lf 15772475619)) (node (lf 141304224751809) (lf 792714902841458708) (lf 141304224751809) (lf 141304224751809))))) (node (node (node (node (lf 1204357) (lf 3547567) (lf 120956211920916) (lf 1204357)) (node (lf 125906229469349) (lf 878300894926897196) (lf 125906229469349) (lf 125906229469349)) (node (lf 141300197695649) (lf 6862972514117985091624) (lf 141300197695649) (lf 141300197695649)) (node (lf 1108016365720846534) (lf 1112511164757819428) (lf 1108016365720846534) (lf 1108016365720846534))) (node (node (lf 783713206178758790) (lf 3440955) (lf 108862389141536) (lf 783713206178758790)) (node (lf 129754184655012) (lf 1080971125435793466) (lf 129754184655012) (lf 129754184655012)) (node (lf 1695823) (lf 9371954890327439704108) (lf 1695823) (lf 1695823)) (node (lf 9372026984762366017742) (lf 738671705165299724) (lf 9372026984762366017742) (lf 9372026984762366017742))) (node (node (lf 1253401) (lf 3260783) (lf 129754184122416) (lf 1253401)) (node (lf 11363716797751741530148) (lf 1035953267949748324) (lf 11363716797751741530148) (lf 11363716797751741530148)) (node (lf 8120885273) (lf 8855401035659521736776) (lf 8120885273) (lf 8120885273)) (node (lf 16980549845) (lf 120952453726220) (lf 16980549845) (lf 16980549845))) (node (node (lf 122606352326807) (lf 1008892087766876188) (lf 122606352326807) (lf 122606352326807)) (node (lf 16980123835) (lf 9150359765465805717532) (lf 16980123835) (lf 16980123835)) (node (lf 140202833862815) (lf 974860) (lf 140202833862815) (lf 140202833862815)) (node (lf 141304358985951) (lf 990869989521653774) (lf 141304358985951) (lf 141304358985951)))) (node (node (node (lf 2483134469) (lf 3408153) (lf 6493992588950267789338) (lf 2483134469)) (node (lf 11342766215) (lf 1116999921515298860) (lf 11342766215) (lf 11342766215)) (node (lf 98531217821735768226848834) (lf 8265096200508301541416) (lf 98531217821735768226848834) (lf 98531217821735768226848834)) (node (lf 59930565189677) (lf 1112519961656279088) (lf 59930565189677) (lf 59930565189677))) (node (node (lf 1225023082331373582) (lf 3342661) (lf 8117360116132747804708) (lf 1225023082331373582)) (node (lf 855780697969049742) (lf 1116998270033264704) (lf 855780697969049742) (lf 855780697969049742)) (node (lf 16040714383) (lf 8265096203806836424750) (lf 16040714383) (lf 16040714383)) (node (lf 70926083956785) (lf 999883785980035084) (lf 70926083956785) (lf 70926083956785))) (node (node (lf 10404369013426366930962) (lf 3219847) (lf 1153043558988234820) (lf 10404369013426366930962)) (node (lf 319511) (lf 1135039056821846128) (lf 319511) (lf 319511)) (node (lf 6376087579) (lf 9298185950421209350228) (lf 6376087579) (lf 6376087579)) (node (lf 140754200477940) (lf 17180917772) (lf 140754200477940) (lf 140754200477940))) (node (node (lf 18144022470681) (lf 878300893987373086) (lf 18144022470681) (lf 18144022470681)) (node (lf 16979959965) (lf 7822320292945868685340) (lf 16979959965) (lf 16979959965)) (node (lf 8657838175) (lf 1112511163281424398) (lf 8657838175) (lf 8657838175)) (node (lf 70927023808625) (lf 129751902421006) (lf 70927023808625) (lf 70927023808625)))) (node (node (node (lf 10134610055) (lf 3195173) (lf 990876586591518746) (lf 10134610055)) (node (lf 11342766245) (lf 1035935128356700206) (lf 11342766245) (lf 11342766245)) (node (lf 876621) (lf 8264925065921484406828) (lf 876621) (lf 876621)) (node (lf 132507057823949) (lf 135804450734160) (lf 132507057823949) (lf 132507057823949))) (node (node (lf 46732801155093) (lf 3293521) (lf 120957285662756) (lf 46732801155093)) (node (lf 35737416605737) (lf 963886881576763476) (lf 35737416605737) (lf 35737416605737)) (node (lf 6241820741) (lf 7896161328929044070458) (lf 6241820741) (lf 6241820741)) (node (lf 2023669) (lf 792723697592205324) (lf 2023669) (lf 2023669))) (node (node (lf 51129505521685) (lf 878288798956634136) (lf 1153042459476590672) (lf 51129505521685)) (node (lf 9076653869361316282518) (lf 8412580072309605793816) (lf 9076653869361316282518) (lf 9076653869361316282518)) (node (lf 53332555767837) (lf 9150666047623862812768) (lf 53332555767837) (lf 53332555767837)) (node (lf 16846119099) (lf 693632413309550606) (lf 16846119099) (lf 16846119099))) (node (node (lf 106113677910169) (lf 1116979578335592478) (lf 106113677910169) (lf 106113677910169)) (node (lf 8523341871) (lf 9150593952646429409308) (lf 8523341871) (lf 8523341871)) (node (lf 123710025212065) (lf 16577101844) (lf 123710025212065) (lf 123710025212065)) (node (lf 141304359002361) (lf 8117288049742616723476) (lf 141304359002361) (lf 141304359002361)))) (node (node (node (lf 109962438312068) (lf 3359023) (lf 8707601881097975398432) (lf 109962438312068)) (node (lf 1417261) (lf 1026927929504596020) (lf 1417261) (lf 1417261)) (node (lf 1925339) (lf 8265042159511796252716) (lf 1925339) (lf 1925339)) (node (lf 62129856897071) (lf 666610811518697484) (lf 62129856897071) (lf 62129856897071))) (node (node (lf 7822230220957683957892) (lf 3514795) (lf 108863462883376) (lf 7822230220957683957892)) (node (lf 132503030833321) (lf 1080981571400237142) (lf 132503030833321) (lf 132503030833321)) (node (lf 118211661586583) (lf 8265096213702441074752) (lf 118211661586583) (lf 118211661586583)) (node (lf 2007157) (lf 1062946276330831884) (lf 2007157) (lf 2007157))) (node (node (lf 14832345237) (lf 1144021517937393688) (lf 14832345237) (lf 14832345237)) (node (lf 12953526425) (lf 7379454319987958022172) (lf 12953526425) (lf 12953526425)) (node (lf 9298167940976811278492) (lf 98417028366348) (lf 9298167940976811278492) (lf 9298167940976811278492)) (node (lf 17249050869) (lf 6493992582353198022670) (lf 17249050869) (lf 17249050869))) (node (node (lf 15235063971) (lf 954870334661230632) (lf 15235063971) (lf 15235063971)) (node (lf 11806492703664705503264) (lf 9371720695450234617886) (lf 11806492703664705503264) (lf 11806492703664705503264)) (node (lf 59930162274341) (lf 1112485875721568288) (lf 59930162274341) (lf 59930162274341)) (node (lf 141303956250849) (lf 8191147083631627206676) (lf 141303956250849) (lf 141303956250849))))) (node (node (node (node (lf 1204359) (lf 3244301) (lf 129752305074196) (lf 1204359)) (node (lf 8412526040113757855906) (lf 900827139401121836) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 581699) (lf 9150368779262130241576) (lf 581699) (lf 581699)) (node (lf 9076870067985174806694) (lf 98418102403120) (lf 9076870067985174806694) (lf 9076870067985174806694))) (node (node (lf 7600842271574514024582) (lf 3375425) (lf 1153009474127659040) (lf 7600842271574514024582)) (node (lf 26941189316623) (lf 1135014320964337722) (lf 26941189316623) (lf 26941189316623)) (node (lf 5436465167) (lf 9150666019036560490540) (lf 5436465167) (lf 5436465167)) (node (lf 9372026984762097385646) (lf 990873288056143884) (lf 9372026984762097385646) (lf 9372026984762097385646))) (node (node (lf 10268893333) (lf 3441009) (lf 108857020432452) (lf 10268893333)) (node (lf 12416622757) (lf 1117018061242564708) (lf 12416622757) (lf 12416622757)) (node (lf 8120868937) (lf 8855464086054305038408) (lf 8120868937) (lf 8120868937)) (node (lf 16443416757) (lf 130849266335756) (lf 16443416757) (lf 16443416757))) (node (node (lf 87421577519247) (lf 1035935127148740636) (lf 87421577519247) (lf 87421577519247)) (node (lf 12550774941) (lf 8264925057125391384604) (lf 12550774941) (lf 12550774941)) (node (lf 9371954918371161194702) (lf 130853897093132) (lf 9371954918371161194702) (lf 9371954918371161194702)) (node (lf 140204578693311) (lf 891790796914212878) (lf 140204578693311) (lf 140204578693311)))) (node (node (node (lf 4630814725) (lf 3195163) (lf 8707601877799440515098) (lf 4630814725)) (node (lf 11745419399) (lf 878300895061114926) (lf 11745419399) (lf 11745419399)) (node (lf 8486466157489772093634) (lf 9298113868637915480104) (lf 8486466157489772093634) (lf 8486466157489772093634)) (node (lf 68727060930605) (lf 120958292295748) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 1812127763) (lf 3260743) (lf 90165322743844) (lf 1812127763)) (node (lf 8781505959783715618958) (lf 1144019867797536832) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 6510223433) (lf 8855446057362144362542) (lf 6510223433) (lf 6510223433)) (node (lf 132507192107185) (lf 1153006175592333324) (lf 132507192107185) (lf 132507192107185))) (node (node (lf 8043492070650799079562) (lf 3441021) (lf 1071986461069115460) (lf 8043492070650799079562)) (node (lf 1515687) (lf 1135043454868357240) (lf 1515687) (lf 1515687)) (node (lf 14832853147) (lf 9298239993616737894484) (lf 14832853147) (lf 14832853147)) (node (lf 140754200477880) (lf 5903624714399380570126) (lf 140754200477880) (lf 140754200477880))) (node (node (lf 4362346527) (lf 878307491057238046) (lf 4362346527) (lf 4362346527)) (node (lf 1135012671697289372) (lf 8855337961075482624028) (lf 1135012671697289372) (lf 1135012671697289372)) (node (lf 70925010329633) (lf 1112477078823108628) (lf 70925010329633) (lf 70925010329633)) (node (lf 70927023743041) (lf 5903651739295679725588) (lf 70927023743041) (lf 70927023743041)))) (node (node (node (lf 13356032135) (lf 3375401) (lf 1153006175592775706) (lf 13356032135)) (node (lf 12416524453) (lf 1116999921649516590) (lf 12416524453) (lf 12416524453)) (node (lf 12175328519692063703106) (lf 9297942734051098345516) (lf 12175328519692063703106) (lf 12175328519692063703106)) (node (lf 139104127590605) (lf 1466448) (lf 139104127590605) (lf 139104127590605))) (node (node (lf 83418980840614172431630340) (lf 3277145) (lf 129753378816036) (lf 83418980840614172431630340)) (node (lf 62126769446957) (lf 1026937276360065108) (lf 62126769446957) (lf 62126769446957)) (node (lf 121510330785941) (lf 9150539925943575281722) (lf 121510330785941) (lf 121510330785941)) (node (lf 2007219) (lf 990882084149297164) (lf 2007219) (lf 2007219))) (node (node (lf 10478164982626875818004) (lf 878300893584719896) (lf 15838576720) (lf 10478164982626875818004)) (node (lf 3825639449) (lf 8265105198911463276568) (lf 3825639449) (lf 3825639449)) (node (lf 105181121531399715726983244) (lf 9372063005305799114848) (lf 105181121531399715726983244) (lf 105181121531399715726983244)) (node (lf 70926889492573) (lf 8781343811501069385742) (lf 70926889492573) (lf 70926889492573))) (node (node (lf 123705863938201) (lf 1144001176099864606) (lf 123705863938201) (lf 123705863938201)) (node (lf 17114341567) (lf 9150620974244193681436) (lf 17114341567) (lf 17114341567)) (node (lf 123709958095008) (lf 1112479278249050138) (lf 123709958095008) (lf 123709958095008)) (node (lf 141304358969585) (lf 738671707312914452) (lf 141304358969585) (lf 141304358969585)))) (node (node (node (lf 3020005381) (lf 3424565) (lf 8191147090228696973344) (lf 3020005381)) (node (lf 3020201997) (lf 1135006071473012788) (lf 3020201997) (lf 3020201997)) (node (lf 1679437) (lf 8412670155297269645356) (lf 1679437) (lf 1679437)) (node (lf 69826438291503) (lf 792711602964119564) (lf 69826438291503) (lf 69826438291503))) (node (node (lf 5838675991) (lf 3408231) (lf 11811815472) (lf 5838675991)) (node (lf 8855301943827497320616) (lf 1144031966183538774) (lf 8855301943827497320616) (lf 8855301943827497320616)) (node (lf 1108003719927611542) (lf 9371954901322555981888) (lf 1108003719927611542) (lf 1108003719927611542)) (node (lf 8121131061) (lf 5369266188) (lf 8121131061) (lf 8121131061))) (node (node (lf 52229017165851) (lf 878294296783290396) (lf 52229017165851) (lf 52229017165851)) (node (lf 16711622809) (lf 8855193845887406506012) (lf 16711622809) (lf 16711622809)) (node (lf 69825498701911) (lf 98418102239244) (lf 69825498701911) (lf 69825498701911)) (node (lf 139104664527069) (lf 90169483231246) (lf 139104664527069) (lf 139104664527069))) (node (node (lf 29140078370853) (lf 1026913083346157608) (lf 29140078370853) (lf 29140078370853)) (node (lf 12953575585) (lf 8412670147600688250910) (lf 12953575585) (lf 12953575585)) (node (lf 130307497681061) (lf 1112510064977739808) (lf 130307497681061) (lf 130307497681061)) (node (lf 9482770506747171700960) (lf 81369229721620) (lf 9482770506747171700960) (lf 9482770506747171700960))))) (node (node (node (node (lf 1335435) (lf 3162383) (lf 9445795896623801139220) (lf 1335435)) (node (lf 8412526040113757855876) (lf 1008913530458210348) (lf 8412526040113757855876) (lf 8412526040113757855876)) (node (lf 55531042054213) (lf 8264979106917989695528) (lf 55531042054213) (lf 55531042054213)) (node (lf 909419) (lf 990890336124108848) (lf 909419) (lf 909419))) (node (node (lf 3288604687) (lf 3506497) (lf 9445723845626832846880) (lf 3288604687)) (node (lf 91277957943850287122137102) (lf 963877535526600768) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 7449862223) (lf 9372062976718496792620) (lf 7449862223) (lf 7449862223)) (node (lf 62129856946257) (lf 1071938082556772364) (lf 62129856946257) (lf 62129856946257))) (node (node (lf 12416458905) (lf 3252619) (lf 122052099571780) (lf 12416458905)) (node (lf 12148056213) (lf 1144039659006836836) (lf 12148056213) (lf 12148056213)) (node (lf 8120770585) (lf 8265105231896812109908) (lf 8120770585) (lf 8120770585)) (node (lf 974951) (lf 1062970465587003404) (lf 974951) (lf 974951))) (node (node (lf 122608365592719) (lf 1134992877333479452) (lf 122608365592719) (lf 122608365592719)) (node (lf 12953493661) (lf 7379535384781250838556) (lf 12953493661) (lf 12953493661)) (node (lf 9371954918370892693662) (lf 806232303759261710) (lf 9371954918370892693662) (lf 9371954918370892693662)) (node (lf 9445881521099733975230) (lf 9530114062) (lf 9445881521099733975230) (lf 9445881521099733975230)))) (node (node (node (lf 1105927) (lf 3326235) (lf 792718202181648410) (lf 1105927)) (node (lf 1384489) (lf 878307492130979886) (lf 1384489) (lf 1384489)) (node (lf 8486466157489704943750) (lf 8855446054063609479208) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 110016382146554406048989228) (lf 2023492) (lf 110016382146554406048989228) (lf 110016382146554406048989228))) (node (node (lf 10403111059) (lf 3244363) (lf 891802891542118436) (lf 10403111059)) (node (lf 35737416622125) (lf 1008916280780783688) (lf 35737416622125) (lf 35737416622125)) (node (lf 14430150867) (lf 9298239972726016966702) (lf 14430150867) (lf 14430150867)) (node (lf 1153054011731837104) (lf 891800691847462924) (lf 1153054011731837104) (lf 1153054011731837104))) (node (node (lf 1286173) (lf 3383707) (lf 1071965570347958342) (lf 1286173)) (node (lf 1466535) (lf 1144052853146370172) (lf 1466535) (lf 1466535)) (node (lf 14698569883) (lf 9372081013107238862932) (lf 14698569883) (lf 14698569883)) (node (lf 8523833403) (lf 666610815545278478) (lf 8523833403) (lf 8523833403))) (node (node (lf 6509830173) (lf 963877533244899358) (lf 6509830173) (lf 6509830173)) (node (lf 4362592315) (lf 8412670146501176623132) (lf 4362592315) (lf 4362592315)) (node (lf 70925010313297) (lf 1112485874916261908) (lf 70925010313297) (lf 70925010313297)) (node (lf 70926889590849) (lf 8117261028144852451348) (lf 70926889590849) (lf 70926889590849)))) (node (node (node (lf 13490135173) (lf 3162411) (lf 129752707727386) (lf 13490135173)) (node (lf 3959791651) (lf 878304193998700596) (lf 3959791651) (lf 3959791651)) (node (lf 1925325) (lf 8265006130714777223212) (lf 1925325) (lf 1925325)) (node (lf 8855504637150434525356) (lf 135805658841168) (lf 8855504637150434525356) (lf 8855504637150434525356))) (node (node (lf 117108525703317) (lf 3277149) (lf 96762392510512) (lf 117108525703317)) (node (lf 7583834161) (lf 1117009268907638868) (lf 7583834161) (lf 7583834161)) (node (lf 1098999269653364884) (lf 9298194943326812946490) (lf 1098999269653364884) (lf 1098999269653364884)) (node (lf 2023603) (lf 1071946878649925644) (lf 2023603) (lf 2023603))) (node (node (lf 10805813403) (lf 1008889888743620632) (lf 9445732885811436437596) (lf 10805813403)) (node (lf 8120705081) (lf 8264852999531353325596) (lf 8120705081) (lf 8120705081)) (node (lf 105181121531399715324264476) (lf 9372063014101892137072) (lf 105181121531399715324264476) (lf 105181121531399715324264476)) (node (lf 14020088513050675347548) (lf 720654010268516366) (lf 14020088513050675347548) (lf 14020088513050675347548))) (node (node (lf 1008894837821505688) (lf 783718703467708456) (lf 1008894837821505688) (lf 1008894837821505688)) (node (lf 12819226783) (lf 9372026939125384740892) (lf 12819226783) (lf 12819226783)) (node (lf 140752589652128) (lf 135800021352474) (lf 140752589652128) (lf 140752589652128)) (node (lf 141304358904001) (lf 90169885884436) (lf 141304358904001) (lf 141304358904001)))) (node (node (node (lf 9887797121271134789636) (lf 3359031) (lf 891800691847757856) (lf 9887797121271134789636)) (node (lf 59926672416805) (lf 878307492936286266) (lf 59926672416805) (lf 59926672416805)) (node (lf 5436448781) (lf 9298113870836938735660) (lf 5436448781) (lf 5436448781)) (node (lf 110621361578709332299202606) (lf 990869989521211404) (lf 110621361578709332299202606) (lf 110621361578709332299202606))) (node (node (lf 10268893319) (lf 3178861) (lf 8191345257408394657840) (lf 10268893319)) (node (lf 1080969475564863656) (lf 1080987065200279648) (lf 1080969475564863656) (lf 1080969475564863656)) (node (lf 5839167561) (lf 9298276011418640646208) (lf 5839167561) (lf 5839167561)) (node (lf 7852564565) (lf 129749620391948) (lf 7852564565) (lf 7852564565))) (node (node (lf 86440483642843358226989070) (lf 878297595318222876) (lf 86440483642843358226989070) (lf 86440483642843358226989070)) (node (lf 11585104751532957909018) (lf 6420241642551826022428) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 69825364353055) (lf 135802974158860) (lf 69825364353055) (lf 69825364353055)) (node (lf 9445872513900345131228) (lf 792711605111881742) (lf 9445872513900345131228) (lf 9445872513900345131228))) (node (node (lf 88253503491431971867082756) (lf 1080971124227833896) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 141300197744801) (lf 9298167906335885885470) (lf 141300197744801) (lf 141300197744801)) (node (lf 129757741858980) (lf 1062937480976498720) (lf 129757741858980) (lf 129757741858980)) (node (lf 9482770504547611443392) (lf 891794095449096212) (lf 9482770504547611443392) (lf 9482770504547611443392)))))))
set_option maxRecDepth 524288 in
private def p36062 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x3ba494ec09d21e53d2e03980710f7a48744e0887d24c62a145238125010e3d2a94dc3a304ba28b2913d22713354a6603980711e963e040a585bb131d470e39191c2a52f0acc4d4529580e239dc0398ea708e211a44e9817d010e3bac52c921b0b391cde391873692fb102c947497192e2021c4be529380e601c47a58ea7013a40fa948c2af04721a3a947d27100e24a367ae8ebb013a41ca945c00d002a4a261b7836d00c94a1e4d2825d13614a1623884690b3a4a042cb4901925e2402932c07300e24992941d1fd0621466e1bb919aa50301cc03883d50212068293fc3d70fbe104a1bfc303024a0dfa93ec30306fd49ee039807106720cd40d04925a4ee1e943ec89cf0e360d7c37883eb1136249c492872ca4f308341475277877e0f144d8887d13ad49d644b9273927e24f2938c07124df49bc73b80a71efd49be04c80a11dcd2abe9068aae8e631c8c1ba8730a4db0d1420950fd948e097450e4f89816a04b2453c92f114d3bce0388f8921fa3bca935c12d230a204a934c4bf09ed499e40e8895115d49961ef82af0692068287ec09d21f9498e0389214a4c32284451893aa4bf249c43b525d819e0c42445c93f1115496e11682af066a096a92cc3df055d495e0388f3b9e763fac04e8e90a4ab3d7c929c09d2101494603980711d8a3a8c0be8e72a49f052c7dd524d9dfa492e7c8809d2241492687b90ef08864392923c2310c25491644c83e8a48701e40928e8aa47b0f4c91e52419f963a4c0a18fbaa47f0ebc32f523d845a0b9c157523b8e461cc291ccf1504ee432291bc723233548d6386864d0efd48ce1f0868b045a0ae290bc72306ea466a8f9c3e10d252aae8f98aff16561f2c55551f3a3e6485c3e38aa0a42f1f243e58afe8b23485c2c8522387820fa290bd2172445489e4c787bd133d21f61ee9226901f203c43e431186020c42918c7250e861e6a901c0c700e6480c039814d0282053c756522f819626b2916d2130491216e48d885aa45701c41729214a45301cc038858f0345489e0399225860e1d341c35223956e1f2c58552219136487e4938924a43b487458587a7160d48763de87b1167d486e03882eb24292cbe90d8aff0f7a2cba90dc7bb0f8e2c1a90cc08710e1485e3d887b31541485634582b2a427216c48d8928a42329a43de8a76a41f21d4491520da41a2c1c3df8aa0a41b1ef43e58ab2a41728743de8a30834f03f41ea81a08347068c1a281a6a407480c0a9920982923a8a903c70d0c9a17ec370877ea3db0f8c8f65205901e2282901c0731d863f3c0a39026a403416c78e8143213520c64938830a3db01cc038810923d923ee48d88faa3ff1c8c385836b0e614636198918d07d147f644c8875926a21d243fc74d0f3d2046408887f066147ee44d8859924e216248cc91b12313ede0a88fb6a3f31b941a751f78e2a47a28fac72507c21e7c3d086e505460d3a8f9caaf0f9a2c0a8f8d1f10f861ea455b51f195661edc59f51ef821a0d3a419c14b02863f3a406c80d106547b62ca81aaa3d70c1c392874d0dd9283650681f903ee29b2506ca2103f628328f4c3050649479e00f800d04360eac10c51e5a1ce1d5c87050b5a16a478e13b82791ddd478659b8b3b0f5a2aba85ad0b504f63b3a8efc7c5166d47761ce821a856b1d0c3ce42b385660d0c15a51db82d607928ecc1ed0479475e455882b922220aa8eac4bf09c1474e29b8136a3a31ca408084bf09e9473e391870716a9280639191ce93db27cc500851313d946368c68896985b1c8c61646058e4e08d42f486108bff17fc36986049853133c2698f40984f30a461187b1184d473e1ba87090e69473667b8d530f92355a8e5ccf91aba1eb46af51c98e2617ea8e3c7e107ae1e7a8e2c9031153247c45451c386e21cda469c8a7125e234a438c29f066221c449388828877106421d51c18e461a0e1ba87368b232cec58187b9155d1396394868308ea13142c8874b09ea0d143cf44dd89ba1b542724b5b8da21b8c26d4b598616040c8bf4615846218525aac3750e692d4e5a98b5516b213f45ad4c3d81c6138261dc3770e6d30b61bb873496af2d5c61e8c4109fa30d25abcb57187614046174b578a0e144c6164b5396a22d5c2808b5296a3141c2898b50a37f01c404951bd8472178c30851bb8e0e1cba8dcc1090b2a0f8c27a86e30f3d46de0388091012601a4033810907be0dcc8bf51b5925a217a8d9c4151026229421184cd00fe04fc2b851b18ab646be40c91ad9222237a8d5c4150bde1092433c415090617bc01b84249013202443351a98c4211d28d3c11b01cd469601b8415084a080c8d1c8ad10ab23b442a51a18a721bb2430c92f10c1467e29e8474a33b187c14a8266a3371c14399519986e6096a8cbc36f082522c649688b0a32b00640088068a3271a8431f51918c3a18fa8c7c33110e6463649f887ea3170954034518990be24b4409518187c61d0c8c0481f925a207a8c3c119069d4616496883490a3241c476881a865b247c428432b86560cb41f651838a9a1bec3ad51818e4a163c3e9879ea2ff1c9c118834e8f1319c43db8788a2fb12bc04b4211840e0844014517b8e4a1a348bcc2390c2d45de1188610a2eb17842f9517386a60c040fe830ea2e3040427a4d458e3e1c846a24ca3877e0f04651516f86a60faa8b6c5e10c112d2e1a9835d1695) (ReplayFast.packedGroup 6 0x25e03880968f371c943cd4b4b86be2d2a1c3c307070d1e8e39287a28f3b1c943ce413780e604da265c41b09951cd639187348e5f1c8c39747a18e4a1e82062c30b0189184e3938612a2ef1c9c8bc46178e4e185a307c7270c1d45ce3809172a2e31c9c8bb46118e4e184221ec419087910e620c84388bd710742f541f3861207ca048c07101212a56394917089e71ca427944fb8e5213ea27ac72909e913e639484f8812712bc04946df8dbe2a5295bc7e3242d49de1e192769a8b1c6c6a2490f8cfa161448788eb922223aa935c147016a49ac03f52b58c1a08f2959c4a708e94a7629a929ca5631e0c5e452af82364a64954c25904a2253495481dc956f01c455b48b389d2115c21888bd125e22ca956c45908ca15aa489c2a1069d23b64768912927b187413d893ca5571e0c33e52a9929a01c41fd82e7069e013c04752a7881a4a8e02492a2a54b0fec15382fca547012c1a7421f8c3619f2037d1c50c7d01b6036800b00dd085e10f8011042d024e03880510556024a950c36506de039a94fc197069d4a7629986eca27344e424c849b22a520f6404883c91130cc44518888906f24bc41b4815925e205294dc41b08e948be5518ab90f622ac246fc8df122222aa55bc187156d312e3a5879e9893312462187b11895217e917885ea533011c94bc03900c930ee3918c3a89ef1ca427b48f9924e23e294ac36f00c9247614882668d9b2474366529381fa0f7c0d0528d80320862943c019042921264778848a4e3029478b526981fa25f292bc22d056120a648f8828906b20d4917c92d1149489e02391be92e314c44b8521d8e5249a204ac0710129484618e834ea273450489f849f2271450624a849322814836782809b1f2d47860128474a3bf1e642ce517d8076047c12b806ea1fb1e4434a4f4b883a1bb259dd1b511fd2cde08e834e965f046c033481d912a2072425c9111095236e49788da965701cc55bc0bb23a52ace038804701212abe39487250b2d2a5619f86e90c212a4612b806a950b05b40f2483b922220ea3b2c7650ede1bb253ec03b00c929de14382f493a70ffc207834e939f116c23089cb86160c24014485190a21902483c8ed120e19024dac94d22f926c62dc8f1a935b1e443fb49a5934a26b42d685b922bd26b64d2914f0b4a45524d2c5af0b8a16ec8a3497d80d2019c1b98120929b06340c8834e927b122c016807f10a218fa2cfc8ed120d166e2cf84650b35249608284f490ff1c941ee887e8f3f1c943cf48a18e761c743d486710f091cce006801d027e253439988778632047407347338d0649c4038897d0e661e9443b89a5136a274c93b89cf07de225c49f893d11421fbc49289cb13ae1c7439d87850cce19c494b48a18d0625f49389293027e11c423088a0934b1ccc4be9293027e1a0c938847108c228c4450c56f03c228e243bc73312fa4a4c341872b134a21dc4da81251462228453e49a58e6625f4949868313a604945188a95114321f43fd48778e661e94938835f07e62284451893b1136249c43b872b12fa253406392930d061bc418889b110fa1fec51889ad13ae0c7c1c8873b134a1d6431490b4946349c40388a311eba28e40be85cd20ed28c603885d10ba628c40a58f8102fa43fa518c0711cee05f477549b18e661e944be894d252604fc341927100e20edc1da831f051e18a43b087590a8a052c2a9873d147239dc54289b102fa1744775473392fa4a4c3418ef30e6628c40928a5510fa29f454a87bf152129568f08a5515661e9c55b4733929a04fc006801d0e461ccc191870901dd29563d987bf167d25f64be8eed2526052c52a4a59955e48348ef8b0294ab01c494e8f8094733aec0a5907492fb04fc938847108c201c42b7897d0b9e4a324bec46108e204fc4a6856f00e6003400a801d00e2068c0e880e7063e28e40d5834312f928e60068015069225f612d8064929b4a4c09f868324e211c42308073001a0054038897d1d7635dc6bc8e771d220524774856f0ae2173c2e98eeb1de605f44a68a3103a2019451c832507b60e1c37186d109c10c961db83b504161c5c1924a3980e601c419c83350355253603980710e121ccc19c833506d606ac1bb894c946326d44e987bf139d25f6949814724ad25c62e7856e918b231422b496b914e2322468c81d112a2342341d28f001a005434181db00ca25ac0388f8292d7257c0ec81d312e2076c039800d003a25ac753897d01ce495c0a48ee90b9e3bac0be894da45e25324bec389073a25f40438125147125f694389a892d7074c0ed81d900e6003400e809d00f240fc0a3814b24ae43cc07385cf073a43d40be89a492bf01c491e4683a51625f4779928f08e211844af872312d615bc341811b24ae1ccc3848a5514624a62341c723001a00543414a559dce3ba477185bf09aa2b42518c073013a40fc87990df028e13544c4496b92be1c8c4be928f001a00540ea86838d0601924afc97d1de64a3c238846114aa4874597887d24c6257c54a8a5904ba28c41d1839d0ade25ac0e789d3252a021c94c496b94ee267c006801d12d6039c595495f92fa3bcc52a921d165e498c43e928f001a00743de8a8521fa0e8c1ce922724223d2c0e780e712be2cae065925694ab25f4779847108c201c459b8b030f561f0459d8b2b10fa498c5488a55253615bc91385531f02)) (q (ReplayFast.packedGroup 6 0x1bec1ae925ca783420c3ab9088a77f1f441f0868b05694ef63d683c507d94eee36886d50b1613d41a2879ea7731a143d053b78d9e1b7427053b58c4219829d9c7430f3d4ec629884ab08e94ebe2d384bc8c7716fc35184bc8a8f12f42a3863aa6f3132c993516fa6f245ba9d6c46f0cbd4ba625592e8a757115c8d68556a64b05740c5916e8e8b199432f874526494ea614482fea74f09dc0f4807f100a205a9d2c4ad032602429d1c7710ba615bc237865aa743104417f539f910a231a9cec7710ad108060f48200a73722d446553998a5a22ea978c19325e12a4608e8a90a72f14f40d451ab890646aa9cac6210d294e4e2668520a7234c7c2c151a3a346080298ec49b26394e3e489819d833a0242969c61d04ea4b4c31f538d8bca08cc0f9538b806e17bc21453898c3a22ea9c3c61d04cd1a26254804d0d114e1624084d52606237c977538386b21cb2413c0b5006a4d048eb8827089a461409653818906108a136c61f04d94dfe2b7856b0e1e1d143765351816a4d429bec74d26f70f743ce537987b604ea981c03526054dde4728758a6eb46b422b530d906e4c32934d26900cd4dce36084e91a1d4dbe0238913126a4dba9b8c34f26df047494c536d821213e28c9c61b23254dae295927c91a7108c4698520a6d314bc9b3c49f11091a2621c8689087523a60a1852f02ee160c47388e9106e22d409680030861244e0488913237d475e269934123ae108a9b2d32900fd0aae15582ad069d4d8e26b9326a6c3011c8d9419f833a067c1a7491387be244a9afc03b008e462a9aec17301214bbe2d592eea6b7059405d813aa6b302f49abc4ed09954d561048028a6a72184135535182ee14bc096534f8c3e099a9a6c4af01214a7e0cc929ea697047495153498032086a9a3c4ef09954cee20c933aa683134c9a0534580ae0d3a9a1c0b501a94d0608980d4a67f12343bb84d90ae1467e3108073233d4c6e98d86eca67b0f6415b533b8c424aca99cc17d124d4cde1b6825aa66b0814014533381ce1c5c0745331832612b4559532f895e024c4a68ab2a65b24cc225532b8ba615ba154c4af05514ca69338424a64f1894992c6230dd94c8e2748430a58309dc30f81e925814c8694e86ed0c4a11d298fc8bb11cd4c7630f88baa63702f426540f180460862075c0f1001e03aa98cc7670dd94c5e0c38096a62b133496b53138a7e1bb294dc7770ece4a7494d86eca623061c962530f828e3e2297ac62105124bd2981c48126054c364738582a61712a48df530989a6108a983c047039206440c69305926a0192981c4d5084530f61448c3ca60320043ff87430f454bfe1ee874d0f454bf622c84670cbd4bee048804f069d4be625f84f4a5ef188497ac6b70cbd20ee41d8456a5e717b432f52f1895a167261ec03b0d6e095417c92a505fe0a8c8c38c3ca5df14a42ac5187823e461a976c4f102194b5e29492d6a5d722c445252dfa5be4b92974c7910b2d4b9e32188078b3e201a972c0b5029204b2971c103020e00a2970c4e10ae118c6316855c8c5f135401a84870c6218bc2ae88df254d4b7e41a92a6a5bb005c03352db83d2099a96cc8a50a5a221296bc5a50ab1467e255919ea5ab013401448c580122312969c88511fd4b4629492cba596099a967c88511b21562966d2a300c94b2e43488c4a59311bc34752c788220772962c15d22dd4b0e2208068a5830a6c13352bf83da00a295ec4110d720bf2449c893128d4aee0a9802d00fd24fe0ae893ea3b318348ec52a789aa10a294bc7910ff949ae08c8934a3c748141f7412f8a5a02d409751df809a46ce01d91b2a36f095417f51b384aa01928b7c0bb026d45b61fd92a6a283046c94b42a9855246fa89cc52f124d30f6953806496a3129c21c4ab78c3a09a24dac4a900a6025a49fc0bb01d124d61288259069d24ce2548053012124be24291b2925b01c44da4689808e46da272c68909c9249e016926a8f130f143c4491f8956477a48dc27123c520ce0a3883292231c5c61e490b8a3a2d42479c71f22d9182638f8608884710542114427882a109a214c4150851108620a8420884b1054212472d8e361cb23c3c71d0f0d1e2e38e878a8f0b1c743c2442f882e10ba219c41708650c561808314861f0c04187431386020c4a218c417086123be1df916e9147057455b4895a27212448a048939146224a42ec8a310b922064938880801322540044869912a21a241fc895107d208644a8820917724bc45d484f925e213a421c8ef10852096477882491e3246c479486b923621aa411c91b10451b3649a86cc91cb24d449948d7926a23c2446c9351119210649a884090df24fc4374845927e211246ac91111ad201648f88049187247c46a48b5923e22d2442c92d1109200e4968802918324b448548bf925a239222bc8c108ad22f645f8456917722f422b48879186115a442c8bb08ad0cc6443833091072214198488191060cc2405c881066100264058008900f201c0044805900a0022401c80300114ae603980710345466e391919aa48f1fc48e148a1879e22828e9c727248d24962638924856b1c9415a51c78e4a471a8dec07323a546e639291b8a3771c8c8dd4b558e462d528bcc727237918563938614827301cc09c413580e604d209dc073027504f6039813c887f106421f4437883210da047c071011d) (q (ReplayFast.packedGroup 6 0xc3c5258873078e222c93e8125052627140e98af90ade1ef42a98faa92bf0b3416f82dd12bd52e61ec8694a3cf0a3c00f800d0436479c1d48733132552de8ff91c1043552d616082d505a2257e5258aa512be27daa59c897296349cc3c249a982fa26a2a57c947240a0fc286ad0d500c92b461ce83a115a152b63ba856ea9571cfc3c354378d6e50daa54c3670e2a083c8f454a78e165292020c04100862202a52c36b0e69482e0b885450eb52b469058a2c933f003400a8064918b267c583855515a1098635d87730cc1097e12f82611189528e3be8660a94309eca4fc48b00fd267e4cf854f0aa62b824cfc9890a9a267a428c61d10a126f62bb857b1379527620c841b28891f3e3e79236a4d30f7c0338069020e49a408e822d069d526e3848c2ca9330dcc1a75497a382525661d8064a927112c033549180760c5c12b8214a91f07a48ce548d8ef61bb2a45c5390b2d04b605b80f5025952260298028a90f30b40f2548588da1a629e6c61f27992a4601d8a908cff02ac844467b80a6233c33f88ed08aa19ea2b9c47b0ae5520e23d85b9097952062368028a73f4e7c25e52c581764b1429f91bd251b4ccc26d80e88017002c946491591da19f2434c869122951fe026843aa8fb178c307547b821e168c0f15479808e0964128894d011d51de2038a84a8eb02fc0c28136a8e70c7c10a547182d2102c1dd546f849e07b410a546d8172045c076544d8c3e5132a35c5f90bee1bb2487c091237e05cc148890e8cff12a446788c711da22fc2c2858102e6139c04b843f0522181c33f5469839a24caa33c40b080e1b129d6c45d2759519624a8479260625ac31d546386060f2444451e180e615041c291e0a8c3086410b81ef06421bb28d5c037235622b4404859f0bde120c0f482790c3a46949f38643061a0dec3a983b8a8bf121401884228c93123423786490ae1517621188df0aad516e1e982b0a8b3042427a54578a7a13b406184caa8ab2374a29c8a9084151463b9865ca89f100412982fea73b14c42e6939ca68b01549a2544d8f0619eaa25c0fd0b31512624d8430a88f008c00880eca56710649595445820213da46bc8d7124547868f0813aa693002c9a4483b893a20eaa21c77d0ef617eaa20c5610e1e1dfaa1fc58f07c61e82a1ecf771f2217bc7d7543b8e360d8c07a8880a87313d4485543785124ed2a1ac48308f23c52a19c48508fe38caa18c4f5087d5096183830528494fbe9f78ee4a85f05b41db542d81fa06aaa08c0e328211916113887081f703fc07d80288c7b18f42278644a85750ac6b380a31b0550ae04d80a91b5550a60b694278eea15b2a12c16d08161dd41da4da3a836368aa11c5ef1df950862699016a83f1ad49da541d9d3a02747a24da39c36368c04e8d76a837506c04d80a91b51506e6c080a31ac9506677b80a31cf1505e42a881b00fd50560828028a827182c21f54118e2e47a287cce6f01463a527c2cf851dde3a140518f149f0b504487c809d1f095046054809b1f41503e0818028a81b3b6c2f78f2aa817028c776540981523e0aa03d4071e2611e477e5407890a11fc89053d587820b1411193d4a80b124c2d684bca80700d49f453838dee4e0a3b0c6fd06221d84a00c80f12754ffe90f8916a7fb1bf43ac53f5911624c26a0c7270e4a1a3a691c05508752d4e01e80e692172d4c4858d230a12140c6954d239a4614546a0490b8a32242c2878d1ea7df13a477553eb8c36125444253e382e6139c2c3532d829614b409652b18a5a156a2b9c529092622ea219c045086515b62b6845d0ae5041e08380fd00cd46660338069045a466222bc45727de41b2954c8bf1149115e22b90c690a3122c428807ea3eb101c17d50d5832a063c49a50cf82c246f27efc4e9107701142184457a7fa3b6c05490b3013a3ddc9f190d90c3e4cc486a883b219e14a424a847f27ea3f7c9f58457206b46b4471483b9db602a485993e321b2125404e8f772662435423f93f51fbe384c708816d0c3e4ff48fa92a900da4cb40b98187206a14bc41d930ea3eb05b476d809d1eee4cc486a80a921664f8c86c804727d6384c7088119023e244c2d684a9218213e42748bc703a2174c04790db23ea4ac29fec41521754fee24f861f25554b9629692e491c7134496b455d91be157241fc83f11c54fe62508582a7eb3b6c9fa90c6a7ef204c03f53f5a7ea029c0b4906ca7eb384c70890c70152027405390b31eee4abc83653f38846237c2ac53eba7d63b6a9f8d38911914fae9f7906d27d604fc7098e11218e02a404e90b3255e3dda982c18510ee4a8c98253ef9db6029c86353eb9db63f7c09f8153028e0534867903520da4fac9f781871eee027486353ef880e14dc7098e11237a04e40ee80170702431c04e8f7727db023c1509186a7d742cc05490c6a7d311e421153e78c3a09aa318c63108514f96033806901fa24d29eac35b27a94f8e04e8f7727c3011c15453dfa3fe0852332c7a10f360cd4368923a8cbb197422f8664a7bb1a1c11c8610a38f1d0c2c591c6a7b708b412d53d98a7a04e29ebc58b238e1b8c54a42338052272c119834ea7ab09248fd83f0a7a70f3c3c253d18016006410e53cf855a064404a53cd852a09a23fec7ff0ffa1c145aa53cb8e861f4c3bf53c98e7e49f29e3c6fb0aaa1d6a985c05326154f1639d8784a787) (ReplayFast.packedGroup 6 0x78c1e083e9112e49cca658b1b256e147458b432f9daa09e478a4325801a0054a628ac100ce1444a088ad484c7007c006825f84aa086203dca21296a007c0068071216a3e1410e821904f63b9ca6284b7158101de00f800d00ee2884a5a8407216a1a0c1d0821c80ef01d4006801500ee27140e7807a80ef05cc203801f001a01c41478da3073a0e941fb83a304361a0c0ef824f2856461a03ac00d002a01dc03a81db00f70194176828f08160e948e0868329762c5a03ac1ad00ee2a9403a808914960f04165825f13ee09bc006801500ca01a40e881d7023611044e28993010e01ec536826323fe2c5c19287bf07562c6a192c07300e23d6474481471e8d098e0d687a527a901ee111835b05960f0434d85a307d2225c44e889910de208c472829f015a02bc33384950c3e01ec35e84bd0f4a1fbc3f487dd11922c5c58d8b1f12021bdc39d863f0eb1097e177828f041629b4a6186c106a61e943f487dd0cce0fc458d825f163d0226552807105ca48ac14782b3163e199c1e282290416022453686c7075e0d4c3d28b1b277a097e93a93c4845327dc16d91e681130b941478071045a082c15786c707b21fa41da4075954a01dc0d6807316260b7c03a808903a2075c4e29277132608a452582e1051e082c03194c3158228c425c903e84532a9416f807300e2021c03e8a89024a3d3c03184b9158101f6552887d073201f48f891e3128d0226552896306ba01d458982df00ee06b4038808914960b84116828f05664964157820b0cce49dc0ee83e129860fa41d78b1f0f4a225c58d8129a4e64f12044caa512c60d7416f81ad12920f041f4889b112e227444c925f1062222c93988451046239403e8a8901062c7c0448b1b0f861cf4094927d027e07341d48263138a29b407a808702564f0c37e80ad015e060c3ad847f09624dd496b412996362a944b1835d035a264c0ee83b5278e47b4182836715aa2bac19280f7018e0452044c3af23020772041c6710f6e1cfc9e9407d90fa0e6458f88a1163501d65528b1305be01dc006801513ee479c17e806505222a9403b81d103ae271493b8993050e2a941ad82df035a0fa444d889711322164939884511ca022403a807d024a052c544887d07320e4458f8b1b23e229b439d86fd0eb501f60bf832f049101d603a826f129201cc041809d00fa4154818811b03d23ef49c38863065a2014064820281130d6c16f83e91132210444e8823112e49cc056807d02aa0564063854509a2137456a407d824a05f4544887d07322c7c33c8b1a80ef007c0068a21296a19d403b8219133e42d40ed82fe80ef2884a5a807d080e2884a5a867500fa01dc17d407d80e21e1a03bc67529922a9493b89c516262884a5a81ad00e208b403b8b1f0f6e01f458780890572199c39c835306be0d745368b1712c61c2c6164089a96a06b40068015068a0f6454483ef112e222c93993c9295604942ba857d13262bac0eb84f9086a019a03ecb13163e1edc239846900e2181c336868f05720f64544873f29660fba03bcaa500e20f8415c868d161e01dc1a9835f14da2c5c3ec91fe80ef2884552887d151249dc4e28675162652d42d181ad129201cc1f488971132222c420807712c6075c4c98079024a05540ac8eb31d5649f4268861d090e18dc258852b275501de0d68aa510fa2a2493b94b507d2226c38f8303138a252408780f503ba220411480770c6e2c6c2b293cb0e0a1c3c44f8b1680ef22744358897108a04a403b807d035a01cc038816d02d212d47d0914b200e4154044852d016a097a25ac07700fa01c404e84b1283a05fc0c180b50a5e097a094c07300e23a1475982851e2a05a40448129025612d474e803304bd53265898a21296a06b403881d303a20734552896313260d7403c8eed05f608b41ef82b90cce1ce458f887d23020eda39cc073078a1edc1f8889724e61e1439c873f070e2a2233aca21296a01c433a87879f0a09ec7764675944252d40d6801f001a5324552867513ee08644cf82f506b607440eb89c524ee264c03c83e9112e222c93987870aea1744a688b1f0cf22c6c8cd8b170f66534e79982791dc1534643e93bf15122c6c09294cf8e7a49f23c3c787163e1f7434592cf87c21e823c3c78715121cfc1bf478780e60f641c386e30e8e2a5458d8aeb0afa19e233ad4c9144201c41748a4b0cea07440eb89c51326021c03c8e8504f2095473a4675954a0f04a5a81ad12c60d7433a89c507d2225c9398787259e2c6ca65d4cb163e21f4a66c25d1511532e1e080730f5a4f1412e86670cee2a2458783db070e08c43708610a59f1fa495b85d5162e158444fc51915a91e1e2ba858f0b1a2c7c575867916364adc2878b168cf31eb439d87868ceb2a944b1835d078252d40d6817301ea021c0ee813f0cea05b42ea85750306212444f83e88ceb03d41ae83c10b4625243d287ef0fd21f741f88b1716362c7c44b88990de21cec939884511ca14649e9878702fe1d6c3ac86790cea14bc24392cea9930bcc51094b5003e003410c84072169531e1ec8386a98b531458b870b16a9531628e806312c5530ea6081f514da0d4ca5f83e923fa0c3aa60d0b5051e2882a5fc6ef0dee1cc458b54bd80e20aec16582b3149552ee0fa847108c2007c006807107460e741d2838b132629b410d8b1b15121bf41ac923d0e7a)))) (q (q (ReplayFast.packedGroup 6 0x3b1c041848b005e2c7c05889c5010e3d241008125282d02c60398071016102de0db81c1038a06f44e2896315f2264c95c927b01fa1634090806315d6037c56084ff15a9021603880851d0a3b240508f14810b0f0411f894900e601c401782291bfe3dac81583e9040207a404282991136213444080b7100508a603880a701323e8206ec07b003e003406e8a21043a115c0d3c27904ee3caa06ec07b00e248f4525836d14da0bb41d2838b07460a3c58d86831512264c0fa873d12be0f1c589927f163e0374439888b24e649f414a81250f1627142ba92b881bb2c6c37e899308e21184187831506b2480c58b8a010ae101ee03d8aa507122a24038923d14960e7412e8a2080f70d9c03d80dd1326069c510820b07560e441478b1b15120aec17082ef077e1cf45258b130f860fbc44b8899111649cc472927d11424f1c0928b1f15aa27148f6941124522bac4b1850915f1069e06e899306ce01eca5a80791d76032412a8eb881bb0d9c03d83a907260eb45108a89163652d40d3832301ba03944b18ad50a32529458b41a78e7a0efc09f807302e215140d3896306ba0fa444c88e504ba292c1148b1305d23aec83d893d1f9108a631b87c30eb9069e039817106ce0484031810115822bac28284ff15f2158c56a407b836e07040de89c512c6264c07e80dd024101de02089f700ee01ec55282db06b6069c4e29277036e08a41d58b1b07220ea41f48a891326225c39e8125111649f2114c04100ee01ec55281a7138a06dc93b89f706b60b6c536899f07d2226c44b889924be222c472822904c62c7c14f83110dee1bf458b8b1b06ee1f3a14fca6d154a06dc14f87a5065e2c6c3df8c3b162d0cbe3d283af2336264c58b80d124061f2c56a856115f10a7e0638a8900e60a7c1d78993024a480c3ba902c853f2a24536807316360ed437e873d2415098e1148a8900e61cfc9e4812513260ebc58d86fd0f5a0c443ad80c70a8a05c2114c87d07320e5c58f8b1b13261bf439d87ad06221d6c2a29202834f01040398071034e2a241ed81a101fa267a0d3c04100ee01ec55281a714da4ae42ba927b13ee0d6c16d807300e20efc4cf80fd034204841f180c7163e08a447787a50f661eb458b919b163508a644d889724be49cc18894ab0dee1e9439b8b16834f4ae42ba89f706b60b6c039807107560e441d48b1b1512264c1df81bd07d2225c9398679163e02c691491ed07c62be457581a10a1203f44b1407b93ee007c00691dd00e601c414782e3073a0e2c1fa83a3149629b4544899304460f1c03d89c5010e06c40928f4880f70d54180807300e24a040d08aeb01e603f4390881112c620b40dc80cb022901de4fb8073003e00340388219133e01ec03b81a7138901de510807300e202c403b8eb91cea05d475240b19442283413b80c903620e7c4c9407b944252d4006801f043242d44cf8aa505ea01ec05889c5036e09dc064c2791d9102c60398071252501ee510800d003e086403880771d7239d4050832e80ef01c403a809904f63de203ac27b20dd010603a8af900ee2a9403d8041045202be0588ac100c6258c28e8515015d02c628d8511015f2c5c5008ad4808301ec14382bb00f601dc552807515f206b402080af07520ebc1cb8a6d16362a243e286fd0e7a23bc44e88991046239405885b90eb502be020807b00ee2a9403a8af9035a11c423080731326079408f811b015e3a5475581491e1e15bc3ba92371e321f2c58b40af93260aec1378af9129212ec2598b1305de0b944fb8a4b06b60f0411183e91136227444c88591046210412080ad010a02bc2dc815b016a00cc14d80c91e621ae42e28f32819318740f488070c7d02be2dc8158808301ec15d826f00ee2a9403a8af9035a25240068015008211fc25d809d16260bbc17289f700ca292c1ad811b0782088c1f4889b112e2164445886f04820a7c017861f03d214ac4c980af0c7e23fc8da93eb27ce1d04093927c815f01cc0388f45028e3d52020c07b057601dc552807515f2098c0178041015e0ebc0b68b1b2296154429584b0815f01cc82a899303ca051c08d9006808300bc15d826f154a2be40d6894900e6122c258811b0a56264c33a875307320eac5448a6d077e0d4c1f4889b113a497c41180af00820c447de86f702962c5c800877523350106181848b005e01cc0a380c91bc618740f4804125cd19d64c98af908e211840398b1b0ade154c8278147200114ae087826f035a04fc1d483af072e072403f8a6d16362a2493b881706a61f1437e873d07d220a444d88971132497c44588e5062249f48c19342896300bc137800d002a0794032813f047e01fc40d832590aa0802131c26f15f201cc81890c90916098c0f281e328ee05a40b990c31fb214b4493426380e640c4087811b1fb2051c05a802d132652841d7816d102e2c6c86188290a9a035203dc07515f2288403d826309620c9425ac27b24710c9651084b100f2264c03a8af900f6098c03b80710976027419289f7133e047c08d84b5141a3ce449e8f78896b2be4038941102da16e456a8c291f1d12c603a8af900f6098c5108077065e0c944fb899f023e046c258941123d22b543858513162d12c657c847108c228342e285b91dc23b5c0b694ac864b2be425b8ac109762c4ca5a8aa5035a09641928a6d06a60ba40318a4b12c6) (ReplayFast.packedGroup 6 0x3f62969c493258b14bc44252bf8a52187c9b352bb84a648aa955c52d0a524142953c4ad008e4e3a949c305060e0ee2948c30b060e04ea80cc49520314086835814b2041457e2da85cb22bd4a3e048819712254a2e25692818336024293dc161030e46f400b8090a4ef095c03252758a824c4a935c0471045499622e926388de198a930c013004e085292dc5d503c1494627b85a0a47312b404b522b862e085a914c45908ce198a90dc3b302be0e1a908c6d10dc21802907c0531266482e8f8843ea407253497d51f38c4618428f8c72902120d3a8f6c3b302620eea8f3c7732765478e246877d02da25c28eec8c1118d475e24f92aaa347011c038893500c2503a8c5c70d0c01460e20082fea297134ca0150c9822e4a6282ac0fd024140b618f8216938b04144e24551806e1542815c15d25893f7e01793a69f4300d496f4f79806a475a474c49911d10cbe918832e85331be414c407b8f7e01ea7adc49f28993d6629793389eab11f49f54f4b891a4e8a31dc4950c753d2601a9340904f0504413462f88aa18ba3f7c4830fdd1d76240875c8a130d6428448c5827e2312057c7bb015d3d1e24e8fde90ef00e443b405580aa4bb27a2c035254d3ce601c946c81130d640444f33807651ba219c49d08653cc61e594aa9de7129ca094dff890a50d26f1c5d328512cbe241938a96570f2c9e44b1f895e4f3a58dc489257504be0a4812e962f120c037842496271f948cd4b0f86d2504257cc10124392496394892495d71c1c3984ad588ce1982560c90d0cf909ae30f826a954b1234a514a89880e0bfa536c41908e9292e1e982b694631df444e4a21830a0772506c5290b0527de13b92ca938b0404277928c933f133c222945e93271c542fd493f8072046c49f4963a3e61a3a12fc03b04bd257e0c483fb03c125262f19170924f00f4a39489f82ca2caa44ec53702ce15c2437c96b097921ae0a7938490b3057c1c0818902692136426806724d601a2426c04b0092461c49a806c8a7b062c29e883182be04da416d30f09a620e4454945e904700e45974807823646ca402c03b23151fbe269938a8f9f0f7c158478986ee48ea3c3d475069d1d8623280908ebb133c96b475b81b600a23a0c105087d1ce625892108e67106c7a5469782824d42348c7090e5d19e620b85290932221233ac58f0f3d15fe29e93248aa3468c212452b897e13ca288c69708ce1a42284c089241e4e0a259c0bb026912c620c8057257d11a624c932287230404090432f8f4221fc1eb83b6862b1c04188429f844e19bc47942998c721d62131c6f304530d8439641a788e611a40389291056504ae08481aa816f222c43940b187b20aba057c6f10e5901f637e831080f70d7c378873d07da49843ac404180f60104239846100fa02bc58b80b1016e2c4c32d895f074a3bcc3e48aa4816f02c414680710caa2c6c05b8aa50f7e3bcc16582db1496496c4fb40b78caa2c6c378862907160e8c1ce8a8914da1cf41ac928b016e1d6449b80dda43e1cb205bca6d132601cc006801d00e21e9c3de8b1f15f2486c93f81d31496076c4e2896301ce021c09280cb1e6902c6314847308e211843d287730cb62c6c35a80b1154a0e8c3fa839d0816264c2b78af914da480c2a983590ec102c603882b314962c6c378835f297a0f041f587331132264c47283970eb21cf454440af80fa01ec020862908e6118405787a50ee6196c58d87f10fde1ad43eb8aa515f22c7ca5e81c5078a1cec39983ef132622641d488e527fa29b2057d1c1001a0054a4a407d808211cc230800d002a197c331877300fa2c5c95b919b00c901f651094b500f6010423984610cc61dcc779865f00fa2a941d38993010b01e4776407d8f662c7c43e926315120974525407b808211cc230801f001a0aec03d89f700fa197c33182190d761df43bc872f162e0d840428aa505ea4efc58f83c50f660fac44d889724be49cc0578395151252ac2ba85d5134a2be2057c36114da2834044c6f7061d0216510840707420e9c2ef8a0d13262be403c81bf1d71020e3f38371246d01ee020828b08c211cc020865f05e62a9433192b7162e0d7c1748a4b07821aec51092f7010601ec15d877d0ed20fa444d8897113a497c9398823015e2be42ea8575010a29b4a5f830f011206544e2808704ee02b2044c073056a0e1c58f8a890f6652aa042c3952999020e020847308c201f432f86630d761df42ef80af15f101f6145804080f7010414581ad008211cc230865f0cc61aec1798aa5038a06f457c899300ef15942ef4041808201dc06e8aa5016e020c15d807d008201dc03d8a6d01ba2a941a9808505c20bbc0448a4b162627141e092b9016215d458f871d0f6e52bc3c44085803e003410e80851d71022603882e11496021c1438f5a810b007c0068a21043a01d2041c04100ee0374552894900e601c4947895f059652f45898a4b0d1608b493282af163e27141ec81b71512020c928809b1ed63d247b3848b025615fc9694083808201dc06e8aa5251e0b2c525895f162652f43459265138a06dc03d808308e211a4044859c8107007c0068a21043a52d485a407d808201dc06e8aa503ea01f414794c105aa288203ec2bb008201dc03d8a6d01ba2a941a98301047e01cc03881a714420b841778a4b16260f0404280b700fa0fa4544889724e6)) (q (ReplayFast.packedGroup 6 0x54cc24280312a32046c08c852301ae12bc5598187200a4c24457881d00fe4dce0a390528a47011c93b803b266210649e790272a39035ea99913b2a964cc4a8c811b021e17bc4379533090a00c4aa6945f114a22ac458882b11aa4dcc8049153000713a423488d30a46000c2d7850901ad4dcea99954b2662546408c84f90d42112c9b99150aa9b552ca8c811b2a66134c8025545a662011c01d92772a32046472d8e572a3a44ea956c45908ca12b495695450ae1552ea99886f014a4252aa4c37b26b5551e0239277265d55163ba85dca84f05bca135543895e53848df554182d615b2a9fc1610a6e4f22962c499258954f618280ecaa7717bc8635539a9a23f6282fc70d0c05405e80b814720bd54de1b2834eaa6b388c6ec91391b7954ce054886eaa6311148754fa18a5a3e82a97c053095210ec98582390f9d54b618c80ea90df21bc789552b895e54a60c38ab2a9fb53f49b35309806a4c22a93c0bd09b554962e78531123d064e0c98e531ca22532972c047011d20fea37883f25c953c634f94f0aa47125424890f0aa430ed4a8fcb5b070d237e98188df28dd545e0b98932a9d3535485854cba5a62292a64c61d162d51be29684d5029215629f8c96b27d14ebe998910897e74fc45f950cf8896208a6bfc7290e4a166a68ec093163e12bc1828365240521be224886e917722ec486486f90de3bb2316c4cf0b7211e420a9405119218b42b94bf389264eba15ac7d505692cee0c390ce90df51bc9988f2b16762fcc356886e97e751bca8c811b17e52ceea378b3b02d64d9c08d80392a3235fc68e830b060a039a6bfc33b0696096a68ed46f1676046ca8c804710464d9ca37816b08964c2c499822d129a0c641b680eb03ca158414783ba96773cac356946f2662011c23c8d1d1afe12bc8df8291299222a4465940516763b626bfc6ad08f253a4a6594049a1f17147944bf3a8de4cc4a8c810f1a1e36345f94d1da8de4cc4a8c810f1a1e046402392771e561ab45f986eb0dae509481384f509c21cd43638aef15ba14045964d0f88f24f3c6bf8d6b29e636225f9d46f2a320464023927700763cac3569331265e1b04a8e84f90896545c0348d0f049e538c4a6808f17e60f842be8d1caa3b01c420c84a9261624cc0c8894d046608e4a8dc925087d546602392770076524c032841909524f3c499824f204e064490152778076047c93b486f88f23b6c78e8f2510ce169c249886ea9d33b64a748f26aa2f4cc47925515890610948e28642aa2702e4014551180462d4aa87c61b09362212a86c3d70f41059601e8164aa171a7c30d85ef04f22c5aa84cfef258a3ee2a83c4cf215d541640494e12615044e27481128cf3187433c55038a5e1612a80c60d087d18b622a88a711b610843168556a97f1e543a850cb890652fc86554ff8832112aa7ec23f090609d486381e90aa1536608e94d8a96b14bc98f94b48227044c4694f79816a05047bc54fb8752086aa7cc177104d53a630d94e8a9ef137448554f38b5a53ca2a8c5ef0aa153d62f7906ca9e713a446954f18bde5332a77c1e7270d53b60239492a9d702fc0145213a4261cb2a74c0370bde09fc58b54e7860a0c2410d50b38bde42ca469c03509a6234aa72c039022e02e407454e384ae093c1a754e185225342a6fc1630275537616782bf1825536e07e834ea9b30c745a954d7822e02e408654d590ce22b440494d18c3a09e496d54bf90ce00dc2f794bf1159533630d8b16a997232445394c9a296219c74754c58d3e4442a60d4c12809530e2668420a9832324453914a913f124c2da84bc8e730f6415842ad855a26d20b2c07102ca227c05d80ef032e066439c53cf89524f3aa5fc27f0b3e1874a5f8275232144f6222913c9f1305047c454bf9012215410082c925b5391e2228e46a97b0a5433e54bb81fa02fc8de5281895a011c9404b3b84fe187459d54a5817e04f259dd4a516764b6aa5ac1770a5e160a977c14f25dd52be05d816316a54bbe26a92eea95714dc09c53918a5216ac9c854a58bde09fc31f47cf92661f3c98554a385224c2aa50cf1328e7110c785546f9e263b1c0558eeca6b714dc9ad546d89a63f62a26c4d32011409e03880470076272a7dbc3d505f520ce4198fb7029a054c8134fb790663edc7df535584264d52078c00f01e150d61828309043950a6038841900a624cc985847522f2164c21f419d809e0672a0ed0c310d64312a0bc52d0296156aa09d0c3264a4532a08c31f281f05a49fec40707754fae22e846f0cc14f560298933031a244a9e7c7270e52014c21f53c9830e04e2324c48d0cba192433153c7897e136a9e1c4950d46171425e53bd8c3e218445d812704d54eae26993a780fe499c21150c184ee43029d1c2a50322023a9c5c06100d94e16981883525c94d9e08d9298a6a30a2c3be865ca69f4c0c9338b1aa147169c2df90a2a137426c0a98fd0a347018498582a5054224cc2548419008e01c401c90c92532272c08e936f23e21a26393843e80c34c2c152893309524f8402382590d12018421d84390dbe04248bf468984b24c2c15282a1126612a420c93e1008e01c44e5868923e210fc393860523454d0e02380392683112c034533985162a92992c1e9269d4c86246932095ab116456a532384ee41b297dd15920a64bb630f9368a5cf09dc86352df84ee) (q (ReplayFast.packedGroup 6 0x17b412a91b704be0bd400586bd03da0a9ca77543d850e101c31486bd236d4b1e8c380192365464e01d825504be08541828321258e00ec12a9192a5b34b6498153d1a68a13c421f510d807a046c12a9287236543c672a827b0062121421288ad1012215420384570c3a44fc34d8b169cb318c48ac4e558bde115a630c6a91f65257e18f895e98a30c1418383b092bf544449348d190ee4a8a43ec07f11a212f2318c69d2999152e143902c8223101c878406f90fa01bc1418110853b0134402411188822cbc02688050892431a037c87d27a2152c35c84110f4a1a6c22084850222046c597804d100a532c04e90c722b2401430d806f0fdd044622081ad057618a4036825505de0ba42ff94cb18a231845a383c106ba0fc404e889b1caa39648ac9425053a01344408823022240122a5d43d0062121420a86310236532c2a58411287a18c408d8119006212147a9809d218e395c80287ef115e207403f910d126a04fc0a3895f20a54436863811b200a1fbc456880908224432318c631165f1124a124631888250f4a658031090a1054026882329fa152e2e885d3013a431c802915122922cbc26984a11636054c318854aa9fb11040268823082200c424281e5027e01fc40b88a90892431c3f79004a9971124a9d543d888200ec12a8069009a0274a12c44522754f4643e84491f3d4e06220803b04aa01a402693ae9ea71c8c39287fe9b57272c8c3487d9b561a6c43e8f5304f600c404e953b29913d4e43e8f5305063dda982cb0f27f93d4e018862910fa50f46d5869b299121f66d586b90d363d4c13d887ca58f1b6c2fd487d8062027412a803b0822456430d8b170bda0a1c17a821710fa0c7c95ed149269e40127a9c27b1ea521f620885d323b65094a3b816d1bc61dd408c811f03c24edc9fe83b7294e24441ef87fb0836130c951887d0465464ea4891c49ea736ac7cf86b90d3600c47d893290bda3d4c9a78f4302360c7c14393d123653d4e2088031090a3ea42e991db1e86464c09f814703c24e047a988a90316232ca028faca3273ea4018848500fe205c45493809b57464c6d5827b013a54ec0188485084a22bc40e807f0822105495e85d10ba645448a484a10c3a152a95ec13f03ca046c802934f299645226d5c27b006212143149193287a1094457881d082201fc09f92bd1b5236aca7e85d31f364d3c0a58f3f1e9e046c01c80bb10b24c1496354fd827e079408d8f3f269e532c7cd52bd80621214314943d084a22b4404885526523ddc95e8fb0a9df461c8d954e9809a112aa70cf43269e3ea2a65c7752995476615191d8a99715b4a4d8800a7034e042668de2965f2cbc26787ef2001190e8a6934f2011152e45688a5115e167c442881d0c86152c03f52bd8c3a4b6c1008291047e4af2a57c61b0d3e18fa9fbd27502794ebe22484451f2d4e9e2f694ef0435476e08d91daa38b461c966519388220a1c8db513fa9c20bf411f8200a21b538417e50f1850e0bfa318c455103246b440b88a9090618c2817c0310ad215bc266813f274d32162678fce956f14dc0b3856e90df0c7ca57400390de000c887486f800621bc89f8c8521e209ec9fb8449090a00c40239331156e12bc55991bf030e0a44a74910d229622b44578809103a01fc0a394d1205d443620a8fd51f72219c30e94ca956f4fdc998804708921214018919322964d3c45688af1152202440e88cb00fe04fc0a3910d220a411c0c385372792023c1bd8291156d443624a910ca3273f54a788ff2a1e321bc13d91c5190a000c437919321e24e26499818d0a45464e257848526622acc0b98187275e54d4aa38ddb227236fa878d13f0006548c4378c85238a11242428031266254640879389115e22a440e88cb00fe464c09f8147221a43c4a79910aa21b1a7c9e19405097a443482185a30816061c0f053898c3a112424284152296517c7f99193099a133c34f88c9118e3fb448093892a121904293927b02c21d4c22c8570a3273fcc7f7869f28093216437827b190942ce451902e990b21bc001913f232653f42248485006201c402380392662046c9b3951d08324f3c499930b139608b42ff90b3129a10941b38375115e207403f813f01ce24941478b47190a324aa8ec86f000644fc8c98fff29f932162878c84a9fb4fdc14180a720c94fde22480470062029c83285ef10ce22b440493292a8641f2994c69f2999464e8c991c5a27e21bc053800320f1464e08d9518a27f000c87b50cb80fe17b49944003aa66000c8ab44bfa9ae13cc25f88d582d2539206bc14726d24fda001c86f0502552c99880472a66121406b88d5095e2acc0b981870006110441190bfa00a414c89c91508007552c023886f2a66035c46a84af237e0a44559818700060a3c14084850062109445688af1012207403f813f217e54e40a391ab206142fe06b886f2a9654cc00194fc9fff011c86748d580060a04023848511aa110422288232a5e42fc89f8fff232647143f748d580060a042428031084a22b42cf91932195000e1409331090a00c4a8c810f0236046429188d5084a000c45784af103a2acc03f8187200a051c6f08de52a8d23562229544800707d414084850062109445688a51156167c458882b11aa464ca26900922a6000c89f40d7aa9654cc2f780d7088a551486340d7aa6654ec43782812a96) (ReplayFast.packedGroup 6 0xbd4003829104d925c698188ab235a20ac26a9385016a51bc0b9947b01a9128e98188a509462d2404e826f090a105497392bf0c3e09540789151110a14f4296905291833d0c7d48f9f1f6251947d9425f9eee2d240ff94cd10aa3ddc04e94cd091a1214018869b0d6e1aec5a4915922b6128c12f88c10bda193421288ad115e23b440e807f027e25c48a887830536187c33e48c1813a2d2414d861f091a00c4145877d02da4ab44b8846f22a224bc46091d684bf533435d8f77013a456c35b915916921a6c24684850062097c2f6864d084a22b4476829b0c3e475c0b6897122a1097e13792e704aa097c0f6877d080e242415c83d9285d3dde7bb913f1ed13dde7cf81ff299a1214018848d05161df40b689711f5a124c42a869b0d763ecc40f88c9114e192621284230bda1334324485582da101c145877d07764d44a548a888aff027404c8fcc840308cc11b834e83ff07fc5a48031090a4434a6681ff0afe17b421288ad10aa4eac11f82550402115a2bfc57f169302747bb457fa6362d2404e94e90afd4c6e9a88b498d6e1aec04e8b491eef026484a4b49813a2d242bfd1490236121401884cf084622bc40e807f027e052c203905303ca15fc2ea4b498236456c8ac816b2756101c12c82ef23b6077439b85cf287e45443c18b49193e31a43df8519194215846404db38a3214546454db185163ef2427d19b010607922a4c48d267e15c43b3931a83ff3e7c0538f69299a0a2c0ff8db31b6200e408d8169080e4eaca7781dd04aa152417d83df126a02e4a72818f2666136c2ea86e70c0253a22a4c11b29de168c88694cd1f3e07fc7d48485006210549a586b71192231c7d88815114e125430f807f0a92108a0ffd10d299a3e7c242803103fe029c7b441ff8efa05bc1458f9f02364eaca3b9411281e08fc2d18f7729960c349a581e91192213c0ff54f586960ae2a77c169080e0792a74c28b28a1535632d94d188de15c2a66d4cd016e02748ab54cd816e3ebaa65c77d26a24ce49f58623267e180286bc27721ad532613b8f76a87b14e42d053e7a35a1d72886d10d01324f9aa12c27721a140de13b9036a7cf443404e90952756095497353ab823600e403694e900c94e2e08b92cca70f09dc837510da27e09bc7b482771eee0c7c886534b8d361adc25e84951f614d0e059932ca58f01948b682fea55b1df42468662a1e309dc86150cd8dba136a7dec77d0c9133ae01c8069269601b25a7d1ff24761c1c10d4b4787ae1a522a5c2a321e106e6185953c816f18a403780b7050e4d0c13d82550a964b1a05bc031090a01bc13d93431f7a425431485ff2a761094457881d00fe04fc0a68143037206f45a380b723260bb46758063169d2d1ea9d86290bfe31c45a38063232643327dec0a726864f8413d806f006253d499490a694ef3ef453b9002816f02dc7ec50cda3563f62865c4cd02de4ab22a5c287090a00c4866854b027e432a8d2c14d275502de21288ad10122154a6a861d03d20804a8a91a527ce1bf41aa83110e7a0f1c05b927ca7031b5c91d5343a686026489f534380de425404e8f68a603102417f52c7a6be499e2259245a6c224cc98580fd054a0484a48831708024aec2f285fb0da21c348f691bd870e0eca8c9d1a3268546461828309042944fe0538f9ea1e30a9c1a750dba46e48ec3848570a1b30c14a9b50cd807a0c7c2a58927004607bc8e480ee9cb30a1c0b380f1237939262f6896a9c8f059c8de4d1785224c9214ec7e523fd01be037829d16ab110421d8b2e962f391c2218e48853b01bc023829d261643c4318c25500764d0214ec06f18c201bc13d93e1052200c42428631053a109445688091a2d21f60af81dc8f4704fc43e469da6021ff45aa86d10f4518c630d86310062121434e84111caa109458b88ad0d362154404913f08ad1a7630d869d26524b1c58b482d8a5e20b268bd4d121b118c603786311a2e1104a12843b808e4e8c9f084a9279e4c2c9c5843b05421b7c8c34d1784f618c403793e118c200c4a9d8e588c631aa43d2806f0c521124318827b27c21af4866844b26be17fc14e8d16a19b01bc9f086a9006224cc0c68523053a5322318c06f0c6231869af9519089604642914631806209ec72a863094ef14bc965496b850e4aea484c40714ed240e9e1896b2611207e2d984bc8a931524442469d8bde436a196c4851636499c7a2432590ea491214ec5ef21b101be9c0829d270254ec8638c6108825094026882304f600c4037869b200a1fbc45688551012101c89f406f80de08fc6308441284a0134411827b006240143f78325115901be0378c61284a129c220804d08761834393882304f600c4242806d00d2046408f800f065a01fc40d859f23210cb672b9005069e051c42c905284d305b41da406f84d201bc14ecc6108820a74a124269a32601be9c09159082a1214018806f04f64e04a1e82690c3618a435e92c70c7e23fc4818407236a0cb489f42698c363dcc86684a30d3a0a6c31f88ff1212207c8da88c1110a20749c3826923ae01fc002837b024e431409f808b206205cc9ec543daa764e062248c60a58f1a748ad519398c202749c0443d809a10f2630cc6121e201bc314943d050e101c12a82f505460a9c04e91931cb6395c9634c618c3a36cc6d890f1050e101c13d806f0c5200c47cf8c61162e))))) (q (q (q (ReplayFast.packedGroup 6 0x1fca02814720664c9482e48e980be36aa25ac4110ba6079221dc647096a10ec008828724cd12d632384b48dd343249b844b5887623a41488b55016e4f8425a4647a3461ba221dc8e9054a0a840088c5d04de10ec12a91930bcf095401d919126c2112c3238d108877004463685e7008e12b4048819b18ba10ec5aa8485014e4b7c7bc82772061179e00885e718db468c22545e798ba10ec5aa85e718da401c96f4c6d814e10ea2f3cc5d04de23a400882a505424f8422580610bce2d0c2ee4c5d8022317412a919318da0a243234c6d98ba095401d88e926c200441449191054a0a846db4c5d98da10ec474829100222d549f0844b2346321462e4c6d851610ec47482a505420a440088b5527c2112c03091a3168631b462ec0a7090a00c489f807f1036205c40488a92182108a21dc011087609bc62e82552326373c323c4ad033a4d849f0844b02424aeca2786470c9e50a26e7cc5d087609bc4748255007646449b082a5054200446dbc44b1a234f3c49980fd034a36dc1a74c5da64610ea2f3c9330952123455b81a506720d0490791790c22179c956443b802210ec030844a97d3118c97e8ad50e1a180436d85e52a260d3a21dc01116aa011c5f4936100760a248c88d11232610ec62e844b095224cc9478db7a5760c5ca27836f0c9a47b2688cbe9051200ec8c8936111d20a94150801116aa4f84038848d23262d0c2258c6d279e12a4499819d0a62067c688944e98db112c2ee8c6c9a23112c090841906d211d4323821698bb1374419817118ba2e12642c047095a024447482a100222d5424293e100e21234298877d205e16342258419087e47cc23a4be991d22d549f09193052212145f44c6d926612a4242848d0efa2adc81781a508de0ce41a092ad22f2483a5a1c28b168531762698c84976309dc86248e9a6161ba62258010887736dc9a78df680232d54474801117621ba4174825104b209bc21d804727464cc49af80b71a2231b4033800f18ba24d44a69203021a13cc36a86e70c024bf486b46e996aa23a40088bb1008e208c998935f016e46fc047845908ce05cc0c386e928f209dc6dd8dd7105a383a374c26f0dae1ba430082771c2a3754331877d1c1a4e146dc4bb184de011c9d1935f00da2ec41508c6d9a22461c62ec2771c212ec6023808f039e0bd2008c8e90022317417382e105d2096421d804710464e8c9988b55016e1214018841500e231b45d8809103ba04fc03f88171152109421185ed25fa50825d8c18d176137360c3809108ca20c2636ca1700ba04644e584f9126a31b472584e91ccd31760238823090a00c420a8047011e061c99893e118ba3734a3c401191d2011c4118485006210540368069001e004402393a30232047c150933127c22ec40488465106231746e74bb1a662011c9f08187011a31746e68912802323a4998843b00da011c034801110464e8c5aa93e1011e061c0e781d103922ec417a4de98c3e413c06b91469763046427c84850062105462e8bb11b9f461c6e6ce671bd639b49a58dce976302dc11e860f0da630b45d8828b202d31766f48dcd1cd64d2c73248e9a6be23a462e93229a2309dc7094c5d814e4b9a5a1c6bb260123a647482a505224d7c5aa8485008e4f845a18c5d014e37f46fd8be9126a00e4686c11700cd31765a188e92326029c148935f16aa12149f08be9a14e41b442f8fd0968723a4148935f16aa1214018804727c201c468682e105ce425450b8c5d036e07040de8be9168601fc02e881b139649a44048e0b264a397a686d3e1090a4d7c47482910062464c86348e9a6be23a468680a726453436474935f25cd23a647480a7008e023c0b991bf095a123c985935f16aa121420a93e11fa609641288615214e418c09190610072041c27c81a507c6423c850906d0a5e13a430f81e92596343433b8d10a0c342844168fd091d3011c8df84ad08c6023c9858b5527c201c484a8fd304b2094483080391396396c89d915109d24a7c2d888e920a53f4e7e98047011e464c03680fd02420dbc14582f49fa72d5405b8fd3214941be1ed8386a0c737f46fd929f2051418684a9005090a00c420a814d00fe204c72d8e5722a24a7c97d500784ee507255bc77d156d3f4e053915697734184481906297632ec45dc8507176512d67e99007014e12d2803d06f014e401a837c485006246927e9c48520de3f4c854938710bf4c9442f9308a72f01fc053814d1b894d2e30f80d696ab2d54220935f090a00c49f08b2f2616468c1488449218f401484a90c722b24b9c0a6931b80fe4624992476b8ed6523295ec38f0275457e2e0915ea3f3170c8a3513f829a0544800510d8db247e27e6c0471f994306a26932528d93f3604782fd01fa0dbc0904fb1a5ce110c8604fa982d20c7c1d844d789ae02f40744f778e26136c37386009e873f849a790d09183472437384e089474e5c09d426d875203b212fc4d3099e4042129c2771fc10936129824d069d07fe0ff825f1182128c4608b4904da230404e826f080e46dc97348c19f3e029c7b4840703fe097ca70826f04da46dca64426d84be53340ff86b70d76230413684a3813a4af2136c1ff04be533435b86bb11821214018826f013a2d2403c9149200a4564251864d200a4c0c455882b115a202426a840712e2414c0af93fd076e0c34a54837b01b2) (ReplayFast.packedGroup 6 0x236023843b0122044c0cd817300224f8404685b51d95023621d9227096a1a6c008808d054a044c02380910336119c0b993e1092a113225ac43b02260674046826f0022011c9f082ff096a36646cb8401122512d6008808d0876489c1528113008e02440cd846702e64f8424a8b55089b25f425a88a9089a232c2e584bc88cf07d413786bb16860b9c41b4113822611e423341138226119e0088f1282274f84008843b244e0a4440e806128e6119c17482e7054a044a41bd4e90ee652a490891bc822751cc34e85a31d8e3a6c78581131e49207621d9227052200449f08b430892119e4168f2d16aa119a36fc83711ce16122dac81d1d69113675088271d6d10ee008843b2326113412a8eda889b10ec8c9825104b2011c03884630072272c5dc84ad091e0234137801127c207d4226869b0d760ba404794071e2605cc36f88c7117e3b1c6c88f2d1e4a3cbc2da929f0f06540c758444da326094412c804700e2118c01c89cb17d20a947db808e8877004421d844d08f2179c76a444d802212a4a5084ad11c610ec00884a9294212b42f38e8f1da6113475c443ba80e004425494a1095a10ec47144678dbe233c4768f2527f63cba21dc011011a09bc25484ad2942123c4be88a9119610ec34d86bb0dbd10ee2338aa51d3610ec792489f808e36346c88912811b023444f9227054a011c0488039234600448c9844b020e29da44fc08d11d2227a5dcd1a300225282474c04700e20a8415291930072118c4e5825504b20b841748be8913f011c047808d0072468c00893e12326112c0838f2d280e12b42478011082a29dc0cc8f251d8e3c4c7858eb10b6a187c43ec4e9296921ae4548428811b023442fc0110a471124789408d8bce023221dcf1d10d63b1a046c011011a29b402393e1113e489c04882910876148c0cd88e8887705cc536803710be066c5dc88ad101221f421d4bb988464c245d8c4cf1d2d217e5368bb110be125424f8f1097633b2c74f8f2110d63c9a42fc41510be3a5c74c81e90c3e4b4244fc011011a29b4256889f11d129b623c84811e1d23a675c8e8f1dae21ac76c489fa7c2004425484ad11c6227c4be88ad1012345c00884ad0952238c4748646902b0484032408d811a179e144935f08964c2c15082a50bcd0236a038011011a3b6a226c8151db102362268537091a004402393e100e2023491380910522066c5364b558d463cba536c97d115a202499292db1e2e227c30c8a6c92fb00dc21184d31d35227e44f8eca811b004425484ad089a011c22588e311d2023400780bf12f902360468e4691d30044023808f0332065c53b88e891c7238c7604a779b1a364449a48e9889600449f0806d1f9a1aec74d8f2d12063cba25acecb096a3a32471ce951e0a3c442d88112913f3a7c79388151e1912d64818ecc889b004402384b5012205cc2268eb91d4a209c747444d808e02440b992270522004444f844d089e11e47558ec11d2a3e2441ec83d25b5227e008864690fb4c9440e8eca905b12542498f26903b209c74f48158b8e044a36fc4bd0dbe227c2e58f288dbf3b3440f8ec4896b12b400884b508f2191e7588e9b1ef23b1a291ceb91d4a3de474744b59d563b0474a94f91e2110ee9928eb48637198432e86230c01097e0a8902084a70eec8f681708023191c18d843b00222d5405b84b504be112c4998173031a061c2919037284a4e14129425f896a0c6c21d801116aa02dc242803127c2097c21188ad10121b7c2258933261606341488523264a3d0a36fd01d269e458a25ac43b080e0c6c00893e102da1b7c1378c5108964f3c254806127aa0bfc08f84b50d791b7e21d816d080e0c6c02393a3266200445aa80b7090a4f8422593cf095224cc985927b02e6063415085230dbe455c8c384b5103a205480e882d22c9205624a80b7090a00c420a81e5096a07742d1881d02e6205446484bd0d46407c4169166902b205403f81471fc207a49de481d97723f0a18dc01118da0c6a3d1c18710f90c6e023843b27464cc40088b55090a4f84038844b08324f3c2548933261601840c681870542148c47486df27aa10343d1826f05fe1aec40e92df17624c2418d88ab28ee07948d690f1027e238a40ec43b0022112c9e784a927c2011c9988933031a1b7c9ea840d00c21e8c13782ff0d7601c49d1841926160a844748523030e2d542428415103a0c6ca3b82771fc609dc7f28fdb1fba4f0c95f88c6903b10ec008844b279e12a49f08047266224cc0c686df27aa103403087a304de0bfc35d869b00e24e8c20c930b054223a4291818716aa1214018831b28ee079409f881d04ee434c4b89038903b1254242914b1152232c4d284bc8f4710ec008844b12660634291930b0522061c9988485082a4f843d1881d1fb2402480181e90c3e127c53b481d8f464f84023843b2662004422584a91266063436f806100e24e8c20c93cf26160a84474818716aa12140188415269e2d0c18d94771bd2190a3d1c43b0022112c9e784a927c2011c9988933031a1b7c9ea840d00e24e8c20c930b054223a42918291030e01845aa848500620a2c5448b430d36207480c87a306370a2c9e784a927aa103420c807128d217543be942f27fa0e1c18d86e30dc24c823d1d47703ca26943d146df8dd61b7ca18481d890a00c498488ad115e22a4404881d1196)) (q (ReplayFast.packedGroup 6 0x217e0b38826907b37b40538d76904f14dc948481d8072272a40bc489090a44723bbc48d0e8a1ddc32e47ef81760e14a6f46e9a5f215c236fc7150dd916ae8a785ab22a918ee0a78ef88c631c4c8ea443b890610ea30ac5ed2985179e30a947d0c0a08622e3c143209516c623285708b0f12145364549807e10c224dc86b102d0bf6256938e84cf123455b424388f618ea10fc0b51fbd06660bb86970a5e1b7a015c0bb29bd00461b08242800b1fbc0cc800500224f8484580a71e0100160158047000a4f3c3184005800a0666630802a800b209c00287ef08fe00ac9af844104aa00ec9b0801104ce41fc499930b2346415414885e706de0da41bb908904f6066410f82e5248906664808861274e52ba002c7ef00220bf4002802b04aa004413390892326179c01540058fde00ac00880470d3e0014133908525164a9c0cc90251f96051c724893c84cf029c3f740058fde1a7c30d841708fe00ac9af84410022029c13d8267280a231c45892c508d24094002889e84cf1fbc053801104f611fc30d84171f9600b406b90250d3e00ac9af844126c2011c2d6940500c2099c464908300fe240409f94af297617b44b5812084cf187c40d881304ce2024458817308d2023c002891c84cf187c274849b1036204c40488b1117e11a42178587000a19dc133452186f654fa015c02b002238fa25fc277263500ae015801127c244ca25ac52f261a4c3a0cbc52f22724c3c227883c80c3054c58d9035103100ae008804700e2018470281971c62106498591a313960a440158d7b04ee4c94404881b1b822c6c71b830b28664e5c03f8df1028e2cec6ee4197802201c402381970072272c23192271af60a44702802f04ee4c94404881b00720c141858e33286601fc053813f234e37c20cbc0111c0a37046bd80111c66011ca1981971c724e9417ec0a71be1065e20b83070616004402381971bba029c6f8819d830e0244232813c832f00cc30f827701ad0186030819d032e468c0088ef500c206740cb8061033a468c008907f234600440539116833b066401c91a3008e4e8c9b392af126a4c1c25f4199895a0674953833526dd065e413940700c2011c42f91bf095a126c0cb861f0022171c00884b5082e420482485b110f9065e008881d008e018442f91bf08c600e403880bb0052023c0cc8197126a1ba40f882352532043c9f2844103ce468c256936d02e6119424d841700224f84017861f04ee171c17e82672596218c40485291186206c03f813f0a42227c053869f0976422484184e927261522290d081223a16c427490cb0a41171e2e3911e85fb219444f869b0ce219bc17e88b508121e8245ac4e91a8d227e30f8417014e501446488610ae609acaa4908290cb187c24d8417210216c42749391223a4d6c1bd826b10c6219445a88eb085e19dc2c3485f8072468c02382a1054a1ba449a844b1a1913e613b91388877122c23e8ef680c300440308efd0022448423f90bb09f24cc421d8ffb225a4464826893304ee05cc89c406180c2115a41bc61f03d227da334c42f0cd25012030c4170856011c27c93a3266200440308efd280e3fec896844b109a003c30f827701ae3734826482780223bf240ed067014e42da3f7c01122411e8e13c827b1da113e600884f92241171e053908489f33bf425ac0a7210d119e50781fb1445087e34f847d092a232448684bd2786087c2d185c70f021ffc846444d820213e221dc407008e4e8c0c393ed0f4509462ee8d52811b0a2c8c1406180c23a4c0198ed080c300bc0168fd6802301840088c6d26bd00469f080111e5a00447898011096a3b6c0308bb908cd0186128808d00c24f840088f2c811b11049af8011089901860468c61011a09440088e8f1daa4cc40088ed900c23b74241869f298102360088f1300223a6c023801100c237fc25a843b0d3e12548a588a911960232323d159088645122dad13d0886450a291c4ad033909469f080111e5a094425a801108ce3c4a25ac06100223caa247c03729e1119e01b950a88774a2c323425180c200442248e951e2a1fbc22288ad2a0a3c12046d405097a171c762406180c202340088c611db50186023808d00c2468c867406180224f84796808d03ea10ec128940700c109461288259008e4e8c0c38091011e0b8417484b525fa2b5418580bf0e1a0d3c083c6db0c01018621d80610022011c04693a326624f84a50897d1152232c45591ad114a225420a8f130c3e119c0838b5525a6343c25e44678d76104434e85a30ba63c7474d946f1d6110ee00893e11e5a217c046848f1566061c9988011280e10544be88a508763c449768eaa887725f4452841508ce187c9b48b4308763a6225ac4650969123e254808d266200449f094a1089601b4087848f1d3e3c5c7938f0d08f253ca247c4a9008e02349a0800f08ca501c24784b5830e20c2247c011095252844be88a5011a123c99884150c3e2214758852f1e49119e5a18106887710548a58903114a4da479441079d6e240c745408d811a468c21d846704b2112c01c804701220044083889e88cf464c046444d88923b52089c03b2321023604680110bce3b6a046c43b0022044c0ce8523011a096444f408d811a11e4023843b0122044c0cd817300223b0474a88271d550236023843b0122044c0cd8011011a3b0474a8f791d55) (q (ReplayFast.packedGroup 6 0x3bf25b7cb6f176a07e45c14605926a33aa21ec43d0872129c3024bb38e461c943fb4baf97ba2f843d78be48c232ebc5dd854d176512c62588610a03b19849f59378a0330f547f050178ae2177a804c4cb0ea21bb2803c64d0bf53f9639283d721b13f8e1e98727047243627f0c13503413f7e1b481209fbb02649294fdb813a3d7a742cf15094702847424135894604d25e4c23517913f4e2aa855315a52f2611d875a96cf3a0c7638b5f81423c4a5aecb2f1c7d15ee03c8bea8af32d742bc8bc70afa2f4a2bcc57b0af22f225aecb5f16ba15dc5b34fcda1f23a427e1cee9014639fa6ebcdd71e813ede7db8d9d9b3a50627dbcee321be02747bd4fa19f4243a434f90de9f431ab435091248917121c2458ef89f132e1c5c8854d17091d6e070875a845708bc1154f798e7a0f2c9e2894104ea4dda7a2c73f24e60a549e94f438892240a016c5290b4e00b2786c68b05613c0631384749db7181c21e402d82a611fc016844309aa4fca769c48508493ad625780470126019c0348b1701fe5262115c22b00511bce379872c8e931d243cd449b8bde126a74fc41509024afa643c22d056d320e03884af2351040e43f83e3034606a462581030275301637b938326ee248a5f8c5ef22512fbe2f281f28abf133ca2a855e94a31b445284bed98062fc43388c048da71b9c36984da95eb03f4573c58f034929463708602944f19c43c286b3128b24644a249fd83f6115a25ac17d0969109e97584268aa311147a3449b8506126a241c4830aa1245e47c891687e71cf43ac93f524f90fbe1828367069d0c9e1f9832707dd275e3eb8dd893830fac9109382937b26f45858ae70afa27024dec9bd15ea15e44eb42c98592289c4ef82c313f9289e16982bd14a10b2651389db059228225f5cbeb19062fb42be8c8e97d7321c5f5857717dd321e2bc857b190d36ae67d91cb1b5633f241fc481107d33ee3c08cfa9b431ecc6d0449b890a126a6b2c48d1ac921ae23c886a80c312240304c4f8892313a735c48128dd237e24088de9ccb1ab4a6245c18b82428a72fc287289d22d69e788b480f70efc03d4e5d882e4c72724c4811f41391e138948e83df17dc0f74e39817645ba189c7030625238e20488e29c6f14e49ac481788fe205a718c6bb29d138b60ca95249c470124a6b4e1f8892452a057c361015d38562408f449c1b04247064df5907a37d2709c0d71cb9243e24f890e8cf7127c33d4e11a9ce5182707c46f26fd283624c8a0c8ec3011c0c387612621348e30384e70f224ba425592c88bd7105ca8741ef83de182c2f54437886e348c97c4e0d8b1a4be2705c00f25b9381618283671299380e08d816903b937fe0a991b1163537ee89890e50d5644d26fbc09b1e7937c68ff80e69bdb08b490182ae9bd7134c2678fed1762026c6144de9a9f608626ecc68b07c21e726ebc09b1fd937567c7809b1df1373e13e828121a1373658b82b09b7b2ec477c84d11d252ec62698bb09b6f0ba492b4db59b56472c6d6cdab1b5933ee6da91cb1b5633ea6dac7af0f6e1ea467f4dad8f86358a6d5c7c90f6636aa67dc7af0f4e33ea6d5c7bf1ac1369e3d58cf29b431e9c3d88cf4893700c424d807e9b3f0a0c14090aa9b3b026c7c84d9785d24f6a6c9c48125dd283627485a5133e4aa450647ef8a821fba6b7d39b1e8d35963b8932a9a8f174494b4d178ee6507a688c489282d343e246939c9a1b011c91c45e9846a17a43094c85800a07fa630c7f3247531463df85088723076c1b7839086270d5c06783128daf137405d94d900e6304c36b8b5b00764a8c62880e3022e0d3ca7181ed043600a4389873298a321bc26e4c138d9e4332604cc09182633cc3db8d56989f11e4a604c138f6a1f346804c098f921f1c3d78cf697d300f418f821c81ff03f407f80908c47188c60482c11825188e16382d1189d17ae31185ea962f46fc1ef8090956f2adc84d8ec6956f2adc78e814d201d2ade0a781511d3529b601d821906ce538c95194ea916b12a49ea4105898e0414062481d8e1248ea0cec0d7107a01bc62e40d7907a31846c6809d01ae36d46d188b51b4220740ce8c511b3920762248c60833b09dc9a78a6d1b59035e6308d8d006202a423c8415107a00140239331033a388c6ec8ab7162e27dc716804700e20cfc19e82b10c3e46fc06b8463103a36f258bc047067e0cf481382b108c646fa55bc0051b1a02a441e8047033a37649988e230a5e38a4630803108f212bc5598173190a27dc03c803b17d20c2458b8e1f0b4e4e149f98dbd099a2ada642c305061654d4636c11b007205a40734c5182d23142630cc611c2e02a46bd4c61800a35ec62ec09d1b4d31461838305080e0a2c1d84a6d851629b25f4c28d14d90c26038830906161064a444bb98c4212349d84b558236138255bc11b037129de002800291c70c1c182828b11c50bd615c82f494db0c1c182877d02da0ee20cec307061606724fbc27304ee380a4bec8fb10f125ae1398d92927b017402c8028923b14c42b8483d907a02ac0548d6e92271964301483d907a244c050809d1add20f6002883c9227367c0538d649203110c0ff48e9889207fa44fc16f113d238e3b983b2916b0a24089c2550225227e3be929290fb123499d486b88923de2432c3090616106496a486388320c24185803925a91b5e36b86eb09b5) (ReplayFast.packedGroup 6 0x349c2d88eec889b0e841ce82c906d2048418f839f01c20c8c06d8391012a0e2401580d3089a009c82d85cd0b6242d45bf8b91128a2e222d8c4570df609cc2d8444d89fa00a2164c683034e0b2211ac32301b603841ce838907420c143938fe321b208d4226875b0ea21ccc5e48b6f85921a0a3adc47329011136238846b005106861ea844d034117361e982328b133b540508e748193032475c453184ea42d21c8cde703b60da48178390889b0014209439186d20e841cf8de703b636bc5bc85310e5252741c880e10b12173422685dd009a0fe4119930b1a5d17360ed85cd0b1a104c1e98d0d1a5d16c613f8f2a8b130da41d0839f1bce076c6d78b790a621ca4a4e8391063e03847e0838926b60c8c9eb839d203e0254182840907ea00142ee90090b121d443768e3708962dbc22b453187420e7c6f381db1b5e16c41c4875b0e4a14c422e90bb000a33ac63085a0a177379c0ed905a8a630e846f381db1b5e0e7c3ad85710a6233ac82dce271bfa02946c84ceb83b610242ee475b9bce076c3ad83d7073e0da43f08413060a24d47f283a11b5e2de42d88cea96df416c5b7909b965e4484223911896df2dbc0ff908702864132675c369060a4a8c0908ceb089610645e4843e8eb7379c0ed83690eb60c8c0905025a9423bf27ded087029a3fea3adc3a1073e379c0ed8daf16f216c480f839d07120da41828fbd0eb647a4070900907aa0fe481285310bb9423613990b4a0b73cac77e94a12355402620e830521b24a8c0f880289f8308ac86c83f504b52de62308fc08eb71b8420e86e7007638445bc875b1f8311c42b84fbda53a40226f3c39f074215b4587839d0076379c6fcc24f2069379e1cf83a10ada038c1828de707ee4edc8c34de7873e0e846d7856c96f3116c230875b8076016499a422fa21209cc37d41f3863e07cc3ad40d3a4022de475881512051025618283a1073e0e740698fe5045e197404a87f51b5e3ef42ef4daf86d2038c0904d67863e04824cdc99b013602947b44b7996f24802693cfc1133741e404c8f82812b0e7c182836907420e740698fe5045e266c1ea83d307ea48a404a8d2e801700ec005806893370e7c7f283a1073a4994914865d07124364557899b035200140238413237e1ad4158499b8e5204e44cd8d271ace15e47128df90156394a6b3c72900f22fac6f381431bf1349e6b88d790156360a4cdc729000a349c2bc8beb00f235c46b380a11b0508be91481db080e073c1fb9187156616741178d891c4a026c6d7422f8e5215e45f58079285635e2069c36901a6101c11780e1024108be0698407045e0d0c1a58369060a001495180690882266a2e3c5c7210540867618f0f014239fa7e0c27d0df52de60a2814b1d8d014602890ba96cb04941f940d3845e0e740698b0f03da00ec10c40d387420e7432e9021073e0da41a1909b045e0e24087830d1f7a423404986b50c42104c33181cf0236117409c8fb701a62d9482d8fc102a63ac25b2cb65219e416a5b2cb7917c22e3c5e18bcf05a2153482040d38cba1ad486580d3179e26945b2868b0b39034e8658fb701a6433e7c484cf177a2f145b887bd05a2444a069d0cb219a00d405a80d3105622ac70f9148a197432c866814720d9433674b900101523fb2865c14b02923f32864d0c90296052475050c99e46051c80950c788c211cc33150bb86860d2c85d5059a1323c6c0a19058a11b0e741a1836906960c141d0865d045e519c8468ceb024142361a1836906960c14951805f2119350e0528d42a183116c2368662a11b0e741b483a10cba519c1cf8343069648a41c481210896036c20c908d18c242ee0388233237d4236914908d1a5d3d7605380a9013a3d726a1c0a721e5347e6178d430aaa31d468f82d100f24fba846c05101211676914906324c61672117c05d07420e7432e82f3245208b411791bf211a34ba853c0a5013e39fa846c24f07420e741cf83690712073c08d91e90daa429c22e908d02720312853c65d0cc61884a3350a381524472850c40b1a5d426e0ed87f508253ec67d894a099bb33742a9854f19b231fc12e8cb499bb33746688c75211f09746574cdd8aaa3374646825d19752f565ea8bbf0a9a2f2a846c46108b608aa1bfc3c906fd01064ca804100512d965e18be117362d945bc854d058e3e02845c463290942265de86f5179d421633893d29e8b15d42268578928b2e4c5c68671114218cc4a286b08df72e445c28b9317022dfc5c78b690df61e9c7a289210451353637a86fb17c1091e1b08223048d2d965b28087173534be6978d4d013e028c84a4d4d9f3e02ac7b44d2fa4de41e2693cb491f5916c622c85b097ff2ffc2a785531a5d2ffe69385551a992fd60d881bf17ea15545ff507fa122028c7b2506d9f863c3a6a1cd2d1aaa14046a14c2f985e1554621506388b211742ce5019855e4d341584c85839e0f540d2423787a608dc86c4c61839e40624cdcb4920c126264c4899a80af015c2539500975f44d46428f2e96bf2ebc3dd87a717bd26264c48513131d13f64c5949d131a140427e899d18c22642304c8f90c112d2681c8b4916bd41860028e8320bb32147c850399ed22d2476350159e5240549a7912ea06f3a1c0508ecaa06b07b410c503388b611ac2b5502f81b60482812c5a10bb940863f891fea03f117ca684bb5a81a)))) (q (q (ReplayFast.packedGroup 6 0x80e2e680a9014a42420e3c1db06d20c7c06d80e107f210246d785a300be1c542f6839f07120e841f2810f061a0c143418ee9215e41d471081e9005e40241018c2f10a64104425814309fa071c11985b102e64b922e3c5c71dae09c477445c784e609dc857425f84ee097a2c4c575046e2faa2a6cb890b923b5a11bc3d70f3d08ce1e982370465137e20e845b203a180a259c3d70fb6104a0a6c14d1d7a18ec749444d906615347568e9702823b0a1c8c74b23410a0e7548ef902923a4a0bad3a50565017e1ce805f161e0254071871707220a0c0ba90d88507017c071836907ee04820bac6dd09bd025601d8df880bf017c226831f0506025418285c702ea12cc3088a771d0a17bc2c446119dee02ac77183f50c09171e308844d063e0a0c04a85c702e9184608d844c8b8f3b2475e85ef1d7112ce6ca8d750bde35f20bac3a1073e184437f81db089a038402f831f01b60a0c1c483690b8e318425981751d7a3a8c2678bbf17ee0494669417596e2133c7548e79028a05d45b04b71977e06c45fb4611889a0a0c1c880951df2046c3084051896600ac630929f08ca11ac028461194ee4082226c369089a04822a6c54d24123a322a6c14f028a3a2a226c44d05060e741cf83a103b6101c308854c8dab052475346118df609d4776454d880e113414183910a9a09d4774454d8816076c141805f07220e7477c91ff17621844635444d85060e4404a839d073e0e847ef81db089a1bec78f444d87ee101c1cf83a11b2a3c7c77f8e9d1dde436426a82d105821534116844d1729053636a8ff9029a420a36ac15102a63f2a141c28303b60da436a812096cb0f541e992e48dab0a0c0ed805f07220da407080db063e171c2ef84091335171e0388005008e01a48cc825b237e118c11545b18b8e16c483a45c7813202947c04283873a0a0ca53805f0b8e31c463b85171925171e1ce8283294e017c2e38c6f18d6144c63945c7873e0e741d082830df6529c1c88611083e171c2039083014e44722e3c3910b8d184663a851b18f9171e85190e08507529c02f8095073e0e8414186ff00f218442e3841f00f2184437f91310c722f4428d8be08b8f2ef428d8bc28b7b02a4891428380be0e4404a85bd03ea0a0a2dec391012a0e7418286d50b7a2dc405285c70502427400583f729c516f62de90ae8dab0e441ce8407000a1b5483580991ee91b5612a800a80bf529c02f45c984f23c7a2e3ce610502361a226c44d1976153c65a444d8aaa154c657408f80063e1203ad07921ee029c776405f80be11341c8839d073e0e8404780750df5023e02d805f0daa11342208391012a0e741b485c70b922d940ed808e96cb440c710910700b60da404790f30b8a02743548f8119123474361408f882641d41ea83d30132023c7c045c988821b542e38391080e00140ff8fdd1f1d171e1ce839f072202541b48ee91e3e101c090831f1dae46ac77c405f8daa11341c8809507420da45b2805f00c6171c5e48f231dd23c7c203863902423b0c18f85c91dae07e46214bc9872202541b48b71080e048418f8b8997120a0e1419424971309ec8684b7184f6440a2e3c44d0daa2d9402f8391012a171c881827b1dd1171e1c8844d0daa2d9402f8407000a40841b4839f0722113436a8b6500be101c1fa812101b60e240028135088207fc2e3912b223a17145e545c783fe171a5b2c39100eb076c2ef405f888202541cf838907420da402f812101b60c7c031854d216a001463086ff03f201d4a698eb91dba1d5c2e18bf517a101d600281ff00ea251604c8f708dff2ffc5ea405f880e0254031805f216a0fdc203839d206a4364715827b1af11bee7c486fb128a323237dc5550aa631d236acb6507ee073c0ed82bb089a0e441ce839f07120e84031805f00b61b5481a90191fca023c5c482c105a21bfc5f383c9181d1b561ce8b650236016c02f806307ee073c0ed844d072202541cf838907420da48f486cf0daa1b446058fe30df616f4168854d981a2f242a9854d16e1303661b8c430a9e2dea37dc11b00b6017c03182bb0882303437d8f89018a04e49ec8465152a312c5f5843f202a347c60b8944981b0aec6068ef9000641b2606c2bb013602a47cd80032239302e0478c1b17121e7c9ec80c50df6188c60a8c0b0f7a3032605cc0b058e315260dc5bd05820b443118b6b0aa630625c4cb890c46305460b8c0d981a0b1c62b4c178f7a1eac64f4c159f56026c7914b65857611341c8839d073e0e241d083690826018c02d83bd07aa0f5c1e9808f0dfe33aa2decdcf0b791bfe16082d1183630445f38b6b183230546078c170dfe1e9c31c8b6499d733ac2ef8b899f122e243114ceba14e41fa2d8c09b1ec911361c8809506d2102c09080e101b6018c02d844d0b6116f678f827f1dad16c61ce839f06460c7c1fc840908160e241d0830520b616c42de908d1f121bec4628151029640248118c2f80561fbc98945bd8b7a1bec61782751db916f675d85bd216a3e2463a8555191930be37d82d104fe3b242de8bc9985e2dca37dcf89118a1bec5c4c553128b153c63f46fb8c46287c11945b18b623ba42e6cec301563c3a2d8cd4320ea02a4848444d873a0e7c1b4840b0242038418f80db07f210243d28391012a0e241d087e10fea0b24226846508d616c482d82328b63115c8df813501a6) (ReplayFast.packedGroup 6 0xe7c0028135074215b41ce83050db61b84804854b0f3a11844c492850cc203244d28a1c80570fd48fb830500560d2c302402b8e2a0e741cf838907423f9486c87291afe00ac2bc8e6680bb104c1e98b6f00ba011c697405d8686071a02cc05f0e2a0e741d08369041e52a405780db00b20c6c2ff405980b20174230845b0052179430041c7868e137c5f78028815f0bcc209834304b5004600881db1b5e017c1cf83a103e6071c05741f383b60da40f9812080571b6c01585fc83e70e741d0839f00be076c6d7831f03e600442ef41f3a03e2a942ff40c98a9a097c06481451d4a09e475941c78bbe1774327891c81a7116c330860280574fac01580d302f7407c552414f9f4a3a240538f6c82530f4c1758412815f076c02f836902420c7c2ff401183b636bca53839d07121e9420487f50fc2071c0bd823b002215540f982030e4e053c6038c8118fa316463c80af079619b40948920829f15541ce8389074218dc1198def1c5608d40a793eb1bb600ac6df420383e6071c0bd80110aaa08ec3f083f908121e940ed8daf294e0e741c490d9044208ac31b8233046a080c60e8cd7015e0d84916420385861bc469e8203165634c44468fe31282228465942c38e7a1d641f989370796487c69e80af187108d60a2814b1d7508ce16982c3186a30e460e8c110de23f8c7bc866d186108ae6038c8118fa316405783610e761bc41e589211252248c939885b11ca1e1412486a10eb107ce02f94a901b603841b483f9060a45fc0e3817b0022155411d840903b636bc1ce81f315b22b6c63c822b05b201e46bc90d883e70e7c02f94a901b603841b48063060a071c0bd8011047615143f087a503b636bca53838903e6014406941f38aaa1ca40f982330406333c665850b19ad08ce69e8d250a16342a101c3cb0cda2cac44993c483e705140a58d7080230fe40ed8daf00be0e840088ae115c6080c61b94a901c2036c11590d90db601640f942038742076c6d787a502f600441c48cd90fc234fc1018857294e34ec1ce8c7f04760fe416983610492088411290d90e4e34ca008c23b0fc21e94a53839d07120e841198c5b19c6339411a8011184108d61d083890466529c67180630a2e3332119c7e107f2076ca5383a1046a358c11990d90e5214046a5423386d204841a583a1167e2d041ce8ca106d2038406d823304ba331211ac23b02f6071c3f087f507f210243d281db07961cfc27e89210b621e144a0888d165605140a582351ae24364164822d0a210b261d0839d0fea1f841fc84090592076c1b4834b02420c7c06d80e10fc21fd40ed8daf00be1c541ce83a106d20c1426f82330a23144476542358fc21fd41fc840903b60da4182872722fe08d22d8d4a7074219c433685c90b62330c7f18d5a8b930e741d083690b9232f4622822d21b2325416c80791af117261828fe322fe306227ec88b24e6172211dc17b038e1f843fa87a503b636bca538389074213f411d8921111649cc2e685551ac2172467045cd9a72335439f8b2b1e620dfc0918575190a2fe227ecd5d0aaa34d211dc17b038e1fd41fc81db1b5e0e741c483a1047613f42e685551866018c1168d0921b21ca42858d208b9b1fd469b8c4700c6145c68d44fd89fa155464c8cbf04ba338227ecc7b1962097466a423b8742076c6d787f504761e94114423b8dea1bc469b417b873e1e9420483f90fea0e841c4839d294e076c6d787e10b9a08ec5ed8b8d17be2f7439e817b12421bc45e0822916ee018c28b8bb682f70f2c38d8303111649cc12e8b2b1e621e145cc81230aea199c64282b116c60884116817b16ee0d84408423b87420e241cf839d294e076c6d787a50fea1f842e6823b171e2e145c88b930de21cf41e584fd124249cc3c288a10cda2dfc7f18b8a89fb2e3c1148b6900c6145c5c1423b84760e841c4839f073a529c0ed8daf0f4a1fd43f085cd09fa2f845e28be50c22248431d8b7b00c6145c5dd46118e7e0f2c939825d0f0a2e743368fe317b113f639e86370eb235343788bc284770e841c4839f073a529c0ed8daf0f4a1fd43f085cd126e24e490f8919047613f431d80af04ba2e6c7f186108c771e940ed8daf294e0e7c1d08be10b622f12308c2d3015e18dc5eb8be30cda1ac227ecb8f015e2e4211dc93124e60c141b483a107120e7c1ce94a703b636bc3d283f90fea1f842e684fd04762e4c5b483cb278a45fc3368b8a89fb2dec5f2917f07961cfc3c2866d17b108ee498927307420e241cf839d294e076c6d787a50fea1f842e684fd16fa08ec1e593c51fc619b45ba44fd86d20e841cf81db1b5e102402f8715041e52a407080db09fa0b64341822b17de24f22e6cb8117462e9c5d48ba1174a18dc39d8d4d0eb224dc90f80af16da018c28b8b9e847709745b54235a1b208ec11a812080230b4c1b085b11252216c48c8011194a3f8c66f822504910046169867104461ac413c80108b930e841e5873f06fe2cac7988785024615d46428bed18063f8c3368c008b631bd411442038e7e222c939837f16563cc42d88bfa838f071c20481db06d2048418f82030b8d16c609185751909071e0ed83690242071c101c31f0fea0fe40ed8daf00be1c541ce839f0742407c55282030db6180a101c3a1073e2de418f80db01c2017c38a8369201217f20e3c1c703b6080a26fd49d09bd)) (q (ReplayFast.packedGroup 6 0xb9c209442f861e10bc8ba4ad9a63e1612568c20d0bfd28b60de832694331c0418749ed83fa142248bc3c107d51ace337829f122e1aca4decaeb0cb9055ea678157108622424b5d345087d24f67df882f1d5905660ab882f02b10606092818092730d5c03e49378aaa3efa490c0d1019a255a48ed241105e3af40a08ea892371c7c1138084923303d4a3148eb8d1e08e434a48dd9d8e233605580051dd917a62f48613083a00a2462c29321c914c6298908d12363b723adc6772221135e3ad84d6916f1dcc18f828d28e12286116851088df0a3432e417b8efa2a94237817a9127353c6a887bf19e121de2e994ac90af1c24a43482fa6e6051c42b809d000a20ba42ec40b1a8d215e0a380a92089214e0a98147209e02a48208005013a3d42425c90d23ad20d66ab8d590f7e33da419c6b7276920be4748f4c8f131b8c368874f25c10c46068831080ef075c03b464b8c96195c23a4131866a0ce40e6813103491d6e3ad8c670f4e31923adc7b30f5a327226bcca118d21efc64f41b983724a7424684d7263215c2385c77d02f509b613680e88dff16fc46f46fb8cd6198231fc61d04f218fa373c013003601a2370c28d17d119ce38784da8cd71da43bc87328b27164ca2c4181879249f40c08849112119a61ea81a88c370e1c1da45478c36151a31dc4d5082a156446c88dd110a22a430c92f31c29184617291be8c0b1cf41bf45fd81463daa2f2c12f106a38522f1c4c7087d17362e68be30f722f3a2e6c7b30f962f4a237c46f267e4d8a2c1c49109d216b42c140fb81f604822a3c4950d3e151c7aa45c98c421adc99c45b18b7211fc41e8449099e517c45288ab235a16242d880a920ee37bc81192d71eba04fc0a980471f9202ec43b8e9f20fa12bc049929f0121171e0018f5c8b6311fc2dc8449099e1624054902325023d722c4c031029614b49f9457f8ed21bb22bdc6210bae177c25586b521f915b61b8923a8a9b0dc43f9881c8a230f7ca6d44fd8dfa0c3a26fc7090f11114e29d859686570d74417889906560452227c70b06d647a2085c10b282910be478887887f31d24918866087e713a422a844f08a6111c2d683f311d616043358673280a4e6c21743f3888e13a42278453116e2334334431b892e125474342d38822351a164c0d71c65097e2b084da848f180497e4235846a097c6bd4235858608d441e8d81034208d441e8005048d08d611a81a08587035c72b425f8342001462e8e32848f37d404c8da8847718a414741f399f636d4681419383a60242089c193047609cc12381130c5207ca123c23b0226064c123827b1c51091e11d8193050225aa11dc23b1c26044c0c982751aed08ee31480d71b01044e0c98113047618a406b8e0904ee360211dc1131c26064c11d827b1ae508ee0c982791c25044e0c9826f0225067613d8d7a8327064c0028e5701ae20f40c9819d046b01bc6c6419d833a35ea119cc2718921eb43df87c51aad08be37882470f4e08a642e892b045108ae3d387ab1971080e1d781e48343368c70d80d70c5206820c9c1931cae035c31486c083e7035c70d4193832604d6709813503e6368c1018da91b0202646fa806f1c65080e0ce8d8c83e700140d04135a83604d405481f283270cfc1998305061618a435b80d71b46360470d84af008e50cc05280911bea05cca9481931bc244e46368dc483e729dc71941a18006385a09aca771af5041e1498da881c316541f181090f3e1b8c27d4085879a03d4408405f8d261e72015d08f19a10046008805f073e0e841b4830500560fdc08d91f7010a15b407093b7254503862b6871509c2106c29984c30ade11849aa40858056046c26e830506d20e241cf802b039e0fdc08d805f23ee082410994a70022101c205839d01c204d41d081a1020e444c0428ee91fda07cc0e385c521e507ce0a3904127b204e4625857b21fd021688986fb0b7602140e3cbbd178e14045e741a1860a0da41c4839f0056073c1fb811b00be47dc1048213294e0044203840b01c204d4a548b56826b1ca4a4e92a3005224949ec8104820f0da4015839d0816101c008839f07420c1416e82d10df604d47918d8720da3c3c99785c5020d04d61cf839d00220e84015840b05ba0b4437d8369080e0c1404d80a91c9e3e6c998932f134a041e3628c8881c352a41cf83a10d0613744c489ed118a01c41688ad1182900ae1b48d670055032613a827b1dc500ae01583f908120044a53805f0e2a0e741cf83a106d20c148fb8b0f284e036c07080c9020e4a8a070c989118a171c50c8a1d0a2628b206dc41d0c0103261b4805f23ee036c07080290bca1c5430040af814239da015c3691ace00aa02ec05d16d20b045b5405d858e0b445bf405b8836116c2b784e280b300145b2841280a30144746857f1e6d01460288e6f01423a52028c57f014e3cfa015c05f0e2a18041c4839d00be0da40158129073e47dc06d80e1161e016400894a707420c1436d86e7083a1b842f185e500a2068402e83d707ea02bc02694450b36016c7a2822f1e49016e2b6805b19ba171a057c39f074200442b694a7005226244629285152a26f482c405d860a4364951823c80b715b437d858920b100ae1c4839f06d2017c8fb80db060a0e841ce8715294e004402c8b0f01c201740028c610056016c17c938d0e2a1d6c300838907ea) (q (ReplayFast.packedGroup 6 0x15dc00d8463237e3eda5cecac915961e9c5664b9b8aee1b125ccc369147d2e565708a04972746fc5c14b91883a009c00993df0e0e18025c7c02700262e125c6caeb04292e2e12e8a5697132c943d78b28970744cc14d8f908e8b116c20e841b24c218043a24a9188da116c91b923b0e0e196a50bc333270115de71f801b08c615dc5488a1705d22e068df924c956f2adc5934b678832492c8124a178026006c961828b08da116c2bb81130cd6198c20e86010e2a10642258a1694c7448477e809d20c1285e50b89eb14c607dc22b4ae193d21efc5014ab7964a1efc5544a918832112c00d880491bb2a6c56487bf159515de15d82350aed22768c3806490d71d0c3cb478f8f1e2cc459687bf15590b8e00d846305c646fa419c833160a2c243dd8b00907326844cc87bb133920ce4198b310f8e2ce2419c7c10f7a2cb2415c7430f2e2cd43d98b2c905328d451587af145d170e2e18aa28f2f1e5c3db87c91679200e3d78a5c8f2f2ae43d78ab08f1f1d9c55a87bb15611d9e3e487c316711d463e48b048e970db457045058e96146c2828af08e972b242838abc8df7116c20e841b0ed62272371c46b08c652742d042318462185a34bc7110435184600d84630c21053e34b814f000a444c05580a91d991a5e04e80a11d9917962b180df09b911a64a9897b0196283a210d15b08d210845d791128aef11b422d828b0df515761b08b628a831c5c27044ad81463a22234c4190892111c88d442981363e92210cf2f0152456a1bec6a722d507ae569819b15bd06e6009801b292d066e20d84190a3a141c4ae9445159d0506009841b004a046c946412d8aee268a081c4ad00e214ec78040d9867249b206acd6f280902ce7558e9502923c3a021c0730a6e21f2007c5cf23b500062f685f90bee363477e8d9100023a6c007946b00863c940598f1d1c2a14a445288ab117e46b46c98ec709ba1d742d2813f02923ac4185853f026e132c0b9818709ce4fe474140b39b2236342f685f90bee00040078733051a123494e944301663cb44198c83170102ce2fb94431b2217e46c6929d091a010c79280011d36035475880b51dfa02cc2b7813f02da11a476340b39dfa02cc2e986e281ab000474d826701aa3cbc2e98b8281ab3bf4a038f431e2502cea038f131e863cba021c0431d6236442f685f90bee0004007830b0a7a2e0a021c04306f6000474d8efd0bda040c2f28ec723c63c72021c5751dfa000474d8035082a363c6c581f50bda02cc75880b502063b1c8f18f1d09aa38542f28e490a5a052445288ab06fa15748c2882b01aa036409683570dfa0c3c43988451022060c02181eb1005040e0008e9b0d2e3bf2059cd911b1a17b42fc85f70002003c185842103364fda007c28d1dfa3a6c01a8d911b1a18943b4876702063c7426a8e15114a22ac41591ad02823c9429d87510f1e1e5c79781b91d62108455b819b27ee529400780230166036418694e30429066e0cd8b668843057c0c593d8837310847354141917e189474f8f2d02821d4422e8541283e3ac479785a91cd505066c98ec70a52135424087810e961e3479785a91cd61564758813f279204e4741817309421612081c7670ed218941468e9b1b223634246929d154a06e43a884291e4a0504758826702ce1f74a5591e1065e12bc08144298f0206e47638625051a2a9434d8efd1d3600d426987951e5a187ca038f130852125445688ed0cfa0a6c4668e828ecf3a6c77e837b0e9e0e1475885e51e3a06e4371cec70d2f21ac78941419d8e050405a8efd08d31a5c41c88291e9106e60b681b8884316fc78941b9891a1b8c3b392e082cb03aca9380e6800300f46c88efd1b1a17dc2fc85ed280e3c4c22480011d06125c0b28f1d099e16e421088a9119612f45a480a30d36046c776828904aa4b1a0b2c449007a36446c6929d01423b1c0b58d651e5e059445488cb27863cb4a058d911b1a30f20b2c16b1b221084266811b037100060408efd1e261124a0390611dda23740238efd1e26112404090611b2217dc2fc8d8d0bda2e2478e929d091a01c4a0384151192231c45388b1084a108400084cd17163cb42348f0b083212a40b2932108ea3ac471b861926d23c92234ceed1e263cb435384cd1dfa11242fc842b08d251242258f250a022a4468787350d8a34625c5c047091a01c477e8f13089221f46418f0b0896124454884310e6a14045644b8981023bf47898449280e133c21088a91196418477688dd91ba36446c6954726623cb479286a728092e1657593de97073b1c78988cd16cd2e06741940b1e250c2e18580c328d5207e249881e96ff404c2d9900c90a7214c9278ff896fb1204a2e455d8902157470a4b7b8a7251aa5bcc53b28d52dc6269900096df2dbc5b88c8f0f5e322a5bbc2931f292dd682e8f8296e31ed43e38c9e96df325c64d87b119112db6139832c96d70d0c309896296d3180414485fa91430dcc45046d590a61b547744a27879e0b34513492386b21bca365c0cf127117ce1b682f324fd0a6618881b30649098e0fc86390df2098c494892311e223942f986cb0531245e15f835322e647f448b4b658e0e17ea460c71311810da652d87bf14ad01b612b803b00da46541b4821496c7484c12548bda8a622f25b0c36f07a614441a781010b412d5e4068114967f4a0c1934ae187a6) (ReplayFast.packedGroup 6 0xc343e287b91342268c38287430efd0c36020899d061a47fc4c0430d932201044ce8c1b00be261c2bb842108da116c009841b08c600941868c1d1296039c61789a10e0a138c3bf93cb131647843a389a3019e0ec43db8ffd1ff23eec13784870a5a156c470861d120d30be1868041133a306c02f89870aee108420e841b0ea61eb44d183b5226247ac3ab87091ff2033c4c54c1d808230ec4ce40419836017c4c38577084211ac01380130036118c012835f0f7e1f2c3d987c9134226444d1899927964efc8c08743226248d43878711012e25fc09b8973008203bc4c08c1d184f06dc0438f68983b0f040d6848b0596021c1f48e791e9a3e3c79e889b0a5a497c8b98dfe9837017c4c38421083a106c60d8c1d133a1ecc3e489a313321c946104c1d80be261c60d8421083a106c3918c1d13221f344cc8c2182261daa60ec05f130e306c589894b0ac2262c235845b0836106486d833909ee140c4c64c1b884211ac22d8013083600944d085710f7e267426f91ff0e12306607384e0982f2cb459a87a7166130463d88b2c80b711ac384805a981f37043b540c98192439c1398efe981b1084009802501ce03bc0ed84df10651a5e01380130e1a1a5a605c7a31815301e2368463168f0f4c5a34bff8dc617725c0c1fd217924763198a228d8728bc3dd8a2a828b1a2c361405f8aee017c363801b08c60bac5c0405f8aee11ac20e841b004a38fc608805f071e0e9c09d891d1456266403c8d7b1dfe3aa43b580c91df2101c0a28ebc923b017c1d38c110aee37ec20391311dfa303c13d897a80bf15dc2108c0708da304448e839f238615dc210841d0036118c20c8b31165a30345ff87a70bf6214c0488b350da2474c91e83d700bd2ffe48e839f0842470c4198c110aee10745988b2d181a1e9c2fd8b350da22ffa48ec421238620cc23580251072247409b81d3181d30562c7887e923b10848e18839106630442bb841d0026009448e8c15071203bc8e48c07181b30345154c158842470c41c8c110aee0ee418f8c15145601e43d18efe982b15dc60384209823470c210846b002600941ce83a307160e9409d88331072247407381db181f050c77e491d923a101c0c98fb6981b2cc458a80270026087431c8c0b9dfe09dc85e4bc1883a10645e045bd8b7a3bfa603d1310d524482601ca05163a27f453c4c01962a18e45984853883a009c00985ff0fdf17ec19082148507214c1414143a10e38f471f8fbd0286054482691290fde1bec26c873297ff163c11b4bfb97f62ffc58687a716112ffe3d887bd16812fee59c8b3d0f562c120c9c01b08c6064a5fcc36f00d52fde1e9901897eb1ebc58c4bef94e629d43d78a7a97db2b7c56e87af15c915de2bb8beb847e2f9e009801b08324d02194c2d11429092e20e84190d0e45da122c24b06520912233c46703ee07e45374be581523af25f1cbe316821ee45844be38f8a1eb45864be187ba48925eec7c50f962ce25eccb9b16721f2c5844bd78a022ba25eac9f50f9a1ee44ff93bf140d2f2612f8adc978f02040c1425f8e1e097a5e2cb3d0f5a2ce25e1c42117361efc3d6943f16792e462108ab515621e9c3de8ab9287e2a8a5bbca3f05be294a496c0871ef523164ff87af0be3020c5014577884223142bb892d16ee0f941b8836d0be22f145024b7788421e3c5d489ff13d21f0c502492d9c7a38fc33545f193fe0db455645779c7a38fc335892d0be243042bb89fb95d62e422bbc4210aee439446289fb2182107420d8b9506ce2ddc55887a70f7a2ae455183b310fe47ac2c58713153e2ebe2808a9c96ef1efc16a8a2e93f72ad416a8a328be324b4462835106722f0c3148421083219444fd837506ce0dcc55b8b7716722c7453c896d0dee17842f888f5101e4974571850f243a2bca5cfc7bd15452e6e3df87c516092dde210892d118a19444fd837506e62ddc5c9c9690f7e256a5bbc421125a2f0c462865113f60dd455b83670aee43943148efd01363e445bb8aa70bc2298455883510672106437e85f111ea203c92e8a9d0a1e487454f4b778aee108400d84630f7e1eb459e91bf0d161b124fdc8c506a22f0c314842113f62e5450289f923fe0ddc2f086f913c625442f8869111ea27bc407925c925b2314009801b2511231671e8e3f0cd62f0c2bb90e5084211b422d88c51522198432d88330f1e24b41a18baf16ed24b62bb90e50036118c20981d301223672462cb9b173e23145cd9121178615dc8728e3d1c7e422c6cb892d2a8e275e0559086925b43940518f90918b2f0c2bb84210036118c5028bc7125a2e544f4923b17761b444eb89e1118a2e4a496cbc7178615dc210801b08c62e6c462868b140e1eac4fa81d301223eda462ce3d1c7e009c00d89e1047a24b44628f9096ef27ec00d846307a60f5c1ea89e1140e422c04b867716ed2f1e5e1857721ca108400d8463210e0f9c4f4841324fe04a41ea908b13c2025c5c14bc58f76280a5e1c41d0832474c309823913c215dc00d8463118a46fc7c84bc18d0a183a5dfc36d004e004c1d0821d1b2d2ef620e84191652474c5034bbb940a1eb45034bb78b1613ca5b5c46d083a118c20c8b6a975f083412d4ba986ea2a425d3c7250e861cca27ec35309f92e9623684630be60db409486989747033c7eb4ba19dc6386486f8fb7014e4cbc8384b9f8d16)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x47242f6814508321efc3d987ef15c62d04137863d165623fc45891191f22145c280883a843718e40a280270026087402083af028a004c31c80270436156c10e805f0aee10843c782ef0d8d18e60a280410aee009c00986391bd2214e20e89928c7315dc210855b008206741d69131028a083c10587ef0f7e2c6431c8a2e8f9b009c0098de88bb310745b2456590a61f343db8b0c8ab723840a2444f804e004c5c6821c828b09b402081450ab605bc227455b828a067402085770842156c3df83ad075217622adc145008215dc1d481f9981628ba0a2c19d04da010402f8577084207e42ad85650f1e2f648988145167229d45e28639145e2cac0b685f515c207ec83389451da105162ad81f90bda1594020826d084206745ec85630e32017c3c78577083a106c3df87b3168247ac1d985f5028915962ad819d04da01042108565120a1d464b28751160125963e687cb16592416210819d0ab60104136856510d623d6392841d08363082435c86b161a1ecc582486b8f961ee459e47a393ea1f2c501455b8f46156a429cb350f722c023d1c72304da107420d876b066648da380c41d08361daa2adc1f90bda156c8e08c028ab72fac2ad4641847e1b9a2adc19d08421f141368041238227d45dd856329fe122c4f789eb09fe27c20fcc19d04da01042bb8421083a004c01284190ab607e43808641163a29bc4fc87c50f5a2bec59091d30ac653fc2458b1118762b5c5618aed12ca03b44d047018bfe2c743df8b188ab710742b2855b20be184657d87cb1631156e20e841b0e46190457d87cd18422c520fcc1f929fe2b0c11f83978026006c96141f98aee17fa0cec577072e17fc136804100be108420e841b154e067408981f9156a1594551855b13d24adc55887b115721c943b5455b80be2a9c0fc8ab50aee06748988113072e09b4020841d08360ebc2ad876b08ce381a0fcc577033a44c41cb826d0082017c31c8a150c2207e44f44611872e15dc2fac2ef051d07e68988639142a05b43d190671da202647b88611014a42aa0cec39704da010402f857708422ab40ce8ab50f1e18cc85e91c103f1067620e841b0aca2a8c3da8ab90e4a1dac1d78e41033a28521cbc041004e0e5c0098de900be2a9c2bb91310ab62984380808923822ac22adc3ad07522ad431c8a1481132a9c0fa841d004e004c20c8a61043602248e98879155223c42f085f4872f15dc1cb82870d8e017c2bb8dfb15590e5e020826d02ce017c2bb841d072e156c19085fa8ab72ad4210802700260ecc10a8aeb15621e9c5f08ab8872f1074a21426d8082017c2bb8421004e004c1368397156a0eb41d7855b042a0874386920715d61dfc4358aac8ab7017c1cb8ab50aee0ebc6058a1483f327a40fd81f90ab520ae2458a9e8f4718e40fd855b942a0ea45304397884215dc8988757225109b6020826d03720e5c21085770f7e1d4c02f8b9b0f1e44c43ab855b23ca18441728f8f06d23be4043809913a207349e0455b884215dc3a9805f0f1e44c43ab87bf178a2e6c5958dd48917106c20c8bb6890f004c00d9494872f10842bb8397090e1904898875721722fc413c8a22890f10843df8577145e44c43ab827921710e5e2bb802700260e5c4298de8872f009c009839715d61e8a1cbc4210f7e1d4c02f85770f1e28bc5e2892d06d20afc12a91e484db010402f85770842009c009826d072e0eb41d78487043a1c34903882b0efd121e2bb83af0842006c2318c0b145e1f2c3d987c9143e28d4515918127964efc4d380970e1e282c50d851912a6075c613439784da010402f857708421d9c5ee8b392262121c3f788f5050e281413781f5004e004c1d483971bd229e454b848b0bda02241df863d10e6241444591ad05b64384771855b1a224daa47ac1f516720d7c20e8419041608348e98a79163a2adc37b85e10bea23d4407830e8fdf15dc51987ef04aa0322496c3e10d1636da3f7c577083a009c00987ef0431121e2bb84870bb3302c519448788422ce43d98b4117ba2c2402f878f0036118c0a282ef090e0f84345822d287e024415b44878842017c3c7814505de2ce43d98b4117ba2c2400d846306d2121c0e691bf13aa0b2c49644879656309c4ea858f0bb105162108b390f662d045ee8b0900be1e3c2bb848712da075c595814506d2309c4ea83e301fa163c0d4414585ca0512595c01b08c602448df868b287d121e087830d8026006c032426d80820c3424383a911c2470413649a1819e10b47fa426d94f215dc3208b1d140a07ec61d841b04da241e38484da84db25b4009802515c609b45d14641883a1902470c577083a2d940138013296d121e0138013090e2e3c3d1d1ff043919063838602890f0c34519857718150c3602085770842009c00987050efe1d1c1d683af0f46238410e830d090e302c5114487875a0ebc01380130e0a238410e84871816283a243c7b7075a0ebc01380130e0a238410e83530e0244c46058a2b14224adc4ee846721720c3c243861d10e619044458905165646b4958430d808215dc1d683af004e004c38288e1043a1dfc3a18a3514f60c3459086351701238620e85fa861b1c142bb877f0e8601041d78a35004e004c18647a38e0a15dc3bf8027075e1d0c21080130f9a1ee451a830d966a44c495b93df0f45010602f85770842261c60d8041133a) (ReplayFast.packedGroup 6 0x107420d8419028615142b78571028e1e3c4d08a7513e20c041a986fd01962e4c57c8af109c21c8436887131bb22c645cc83c1028a2e548e98373156e089c0aa8811111221cc49888fd09fa17bc3af88f30e7a199c9bd8a9282ab03cc07c812103a227420a2c3c10e420d4c18081fb04460b1427e887310ea204444c80f301f20fa44e881ad07c62b9a0a1c421028613740a2414d94d603445694145987602220a1c7bf14ea034426e8ade8113248453280cb12b9017e56e80d114e501062108577008204fc0448145028605340ce81472262017c5a087571ff2137431c405f8aee0224210819d00be1764020813f029a051c0a1846b004a1eb41e28a79163a0d4c136896d0376032c7e5831510f621d4421889905060fa40918137030e37dc0aa426d8aee02242108145033a017c2ec8b1d028629e40a68041004e004c1bb84df15c647045a780d1177607ec7eb405f808204fc044819d029a051c0a1805f0aee108455a8a6122621d5c7fc80cb01a2256c26f8a9c84372f8c55c8ab50f562a8a0fcc56515721ed4556419d833a02243918041027e11ac22d841d0836436c199876a833b0224382814d008204fc2bb846d08b6118c3bf91e1050505360a18089008204fc009802501de137c0734145828a0224020813f0aee11ac22d87050e862e9c3bf833321b505160448041027e11ac22d8013004a050c0a684df0ae203bc0a2414d808204fc0448143002600940738145028f11ac22d841b0ae21c2427041458ece01020a1d1ff0113010409f805f0aee10842358025011204ec0a3821b02862a4c18183bf028a1e3c5ec8b3922622f043ab8ab70e3e05344c980c7165606f40ab812513a20f8ca1f858f285a06ac3458b9301e62e641ae8227059646320a6c13f0769051610d80410112050c5498147004a04fc235813b084205148c089d1024a37745d3814d0e2206720a1c21b028e050c0fc827b060a1c445d34143843610843df821b0082022454b842100be1e3c5ec8113028e1c94012813f08d604ec2bb8013209a3bf40928143105e0edc1da89d503a23fec1f18319063e17d4966421b828e0094020813f08d6022409d805f0aee108420e8419156229fc38d830304361e3c55a913117821bc43aa87570f7a2adc5518a05136e2e441f180e10b1e199c3458a9f0f3e2e6436882270bf62a9c2f088f3223244b447b84eb0d99086e02f8ab1028e15dc21087ef174e1c4447041f9928a23820a3c025008204fc23580890276017c21081f915622ae43d38ab5028e086c48282828437017c0fc814714c22ac42108ab90f4e2ad44358041027e004c012856101de18f20a3c42100be07e45588ab90f4e2ad44a2814683f3108402f8797134207e43d98b350226086c20e841b1c7e1daa10dc21b120a09ea10dc025008204fc23580890276251414141f98842268402f886b0f2e0094020813f08d6022409d8577165a044c0a6819d03f20a0a0cec41b0ce606720a6c041027e1074009841b004a0da42b0876b14ea03bc56f80d11b850226020813f00be15dc2108013004a05343cb886b011226843a38395288203bc13d8adf14ea2cb4068855b04d90226210805f029a21ac3cb8041027e15dc009802515622ab455c87a7156a1d1c1ca944114c203bc54e86f70c7a034491a839901122a9c10d8a1490d721ac917414d80be108420e841b23d621fc56b814d17b22ac45cf8ab4829b010409f846b08b6004c01283950e1e03bc2b582830a7a053256bc041027e27c45f04a0594fe04fc235845b083604941bf904b11220ed42b8884302b206bc488895a8647107420d832323d527c623580250276305409b49a1978a1efc3d98b40932704fc235845b08360a0c2a0c5410ae1051e0128041027e11ac1ca813b028e0a0a4a2c57700be10841d5831f128a302c3d98a14928b0c143888ba707560c7c6058a3491c3010409f805f0842004c012841911c203bc073870f15f224142b089450f961f244358b010e671c943a181130e65251654f850715452416020813f0026009407788ff8e1e106c26d48e180be09ec530863d09ba2a7428c850112b6527454f463d884215dc02f80410fde18f455c87b11546158454e80d10ab51fbe0898e41155a1c0635582348c7b1c94380427b8842106c3d987c904f61c3c270427b808218f413d86390ecf0534020813f08d60094141813b0a7a21fa13dc041050615dc7fe8041027e11ac012813b07020e640a68e930a7a09ec9d98a348c7b0104235845b027e15ac20e841b004a1dec2ad86390e4a46048f5876b026e044c6ee89cd024a2a3a31ccae501a229ea2adc41d0836370c6074369808204fc2bb846b004a0e5409d81f9028f0c1420e841b0ed6377c6e181471af907e61d5831f03f1067609f8013004a03bc0ce426d95be15dc020813f004e004c012877f246a1c4458c8a7501de03440ce8399043a28bc10dc1fd1fad067609f846b004a04ec1414145827e11ac22d8013004a21ac58287250e86259408987330e1e1c442b580ef15be29d42a780d11ff1010631c855b028a07d40ce826d0082017c2bb8421083a086c2fd86d10e1a1e3c31e8a7516722f141a984fd1782376443c8ab706d2216c3b38b95041a28bc12e8a9307ba059c1c34767844e0b14120463d8aee10842ad805f043610742fd870d0f1e44c40ce8bd90ece)) (q (ReplayFast.packedGroup 6 0x1a2c0ba92ce82af038c2038ab081ef038c558840701c62ac453a82230dfa03dc0ab896906ae24e492e830f018e032c56f81f5133a11b422d841b074605b451784e30a621c4c3314157960a038c5588085167a06b4235845b004a073c0ea89d1026e26742b78553022a2a4c1e48125127a031c0ab411587ae489207bc0e31562021459e83d708d60094439888b01ee25a40e781d513a204dc4ce8605244a2a4a07bc085167a106408a80f501ee27440708af0822b21ec4068a7506ae06b408a80c7019e032c56f899d02da1372042c0e308421e0410d8bfb05ca305c14b87a71562060453a8085044706b40e981db03b227444b4899d01ea0d5c04bc0cb00fa2d5c43d408588421e9c53a82230e76025c04242238dfa0aec17882eb05e628bc52b8a0304460d540fb830f10f2216c120409787a229d437e802700260094209838b071a0db41b78a2f133a280c10a896901ce0d0c0fb80cb101e3f547e38e8f12760544140875e810b10843d38a750e761c74235841d0036118c012841915260f2c19883510746267409d808514060db48e98ba50252104c5928a5707aa19dc4e88097024a411c1498f56810b036437e830108320d541258a570446021420983d513a20dfc092888f2052497c44081af062203e44b48adf15f22bc2042c301066a0dbc4b480cb00fa21cc042836b1021092e1aa830107a6092c0948b2506de08944b480cb00fa21cc445881106fe0dae07b89d115e216340d2435188421e9c549833101b229d41e586fd06021cec38e841b083228bc1b58a5707a6092c0948b25066e0d441b6836f06860ac4501896910e6199c11292730f1620442ba80f709f62bc21b5c4210f4e0da6517835d84ba2a4a1a1c35106da0c3c0fb8a0286630bc41758b8b145d060610d80e308420a5c3d38ab10f020b9460b8bfb06ca0604094838908421e9c5498a57073a0974517418188421e9c0d681d303b607644e88969133a03d40c083891525060639d841b083206042ba857d09e62bc218ac41b12210a5e210821b0f02106418a8ae31672004c00d94ff173a0a5c033432388962b2a18ac42104361e0420c844b173a086c28b8b3885cb1ebc3d48b388437470c3c080e30082108455a821b0f5206ec5568a9d024609eea7f8aa7083e2a6a071c3e50372038ca7f8b390842237420c827b0a2e2b8c14bcaf90a162bca13dcb390842237428f896c8377004c20d802509be1c2440e81bb06d63062136cacd1642107c572412384da27ea071c0e3024647040718487024509b632885d88377106c2b18906836b293420f8a4282ab271c20f89ba8287107420c8ac523a627aa091c4210f7e0f9400d8463133a1e3c4d0812313a2050c549874d1bb2025c1f28b9913420f743a6838702be309a0a1c123084226841f2878f0f7e050c5c9815506b60d4c5ca8a75075228bc49681b384ba2e620aac421036a0c0c1f289d10f1e06cc0aa8a2f05ca006c23180910565055621089a117b24b3c2c58af101f20f9420c841d22f62adc0aa83c30f1e24b45ca8225059e220444d81b707d106ce5ec81d713a20f9400d8463036506d65ec81d713a226841f2878f0036118c34581b39732025c613414386060f9421087bf17b226840aa812313a20f0c3c7835d01ea050c44081a983061a143458ab7044e2e620c1c22108421e3c20e84190c2e2adc113822517322e541f08db682ab10843c7841d08321c7c3908ab715e21a1430b858b06861e820a1c4210f7e048c4e880f5036a0d741e189a107ca1e3c423889b07d20aec0a1868b259e0acc2ba8bc682870f941658b98824710844d08bd907ca1e3c3df841907c607345e18c150b1e03849dc868b15262bc455b8d451732328c1818227028625a41ae80f71102223ca678123028f2cac0d1414388420f943c78bd91342163c1f180fd165606a2071c4210f7e0f940098025027e050c063827b0f1e2f644d080e301ce25a499980e9064606ec54983bf02aa27441f1858f2772051a0aac41b024a055c2a284da81c704fc210827b17b226844f883e50f1e031c3df841902aa27440d983150786038c57c8a7504da2bc4180835300fa2a4c39080f910e621d43a6887f1022211444c8dd90aea060c1f4829717310c560d980c7027e004c01280ef15be0c8c2aa8a93077e04940ab427b827e004c012827b09be47fc077427b827e004c0128df0828f2adc0a3871f027e10845ec89a113e20f943c780c70f7e107420d854509b247ac5498303077e09b4071896906ba06ec0ab812513a22f0c706868b15e22e6407b822716ae0cc2136c0c7027e004c0128a7501ce0d4c03e8873111618144e8815587c6074457a41478e3e10844d08bd907ca1e3c3df841b09b62d6c38b93bb1bb229d45788b9906020d4c03e83c1044e21cc40880f913a205161f18674828704fc21087bf08d6116c0a181b9028a15c456f8555201d051621087bf09ba05140a38a74828b04fc2108bd9134227c41f2878f0f7e107420d841906020d4c03e887304da2e4c57c8af109c21c8436887131bb22c645cc83c1028a2e548e98373156e0554113881084db0d4c03e887b101a10843df8bd91342106c0dd84e127762bc407b81148287050c8ff84210f7e01040a3826d09a62b7a136c41b033b1c5c2714147827e11ac22d841b0a81050e09f84210f7e0f94020846b08b6) (q (ReplayFast.packedGroup 6 0x1084235841b08c61064373836d05e617cc06c8413167a2e741ea925109f6142c57b40e188ce27e44f181fd13b9032e12e8a48812f470c03ec1b90842038c02d8ab10f7a2a8c2ee80e308422ac43de8aa300fa29841ac8301010a2ae42c5858f153e26dc0658a7f012e0452065c0f901c62ac438d84210f1e021455c841d08361d348f5937d1bb2199c3428b99156e0f34113888311f623cc2808aa70e262a7204bc0e3010a2ae42108ab10f7a2a8c2c58a9f0b1e025c2f28bae812f0dec07189b7156203944c3407d810a038c55c8421083a106c8ff8ab10f7a2a8c04b8987019647ac0708a9f01e6163c4db807d035e256c18a8bae81e7038c0428ab900b647fc55884210f7a2a8c04b89f10f1e03cc0a389b681e7106c20e808501c62ae406591eb23fe2ac421087bd1546025c4c3817301cb06c403e40e18836107404280e31572032c8f591ff156210843de8aa3012e261c20c858b01c22a544db807d035e256a065c0e300b647fc55884210f7a2a8c04b846b08b61c5c80b409781c6021455c8097153a2ac4063c48b0a022a7a04bc41b01ca158c0ce405b81c6025c02d80c7154630ec4ad86910a2a2a72063c05b01c6025c0dd80851572122c54f8c3b153a140c4ad405b812e11ac22d8013004a0dc402d81bb03b2076c0c9857101d2101c0659381018d032e22d81bb08d615c404291ff15ca268c53d855501a203ca063c40707ee076401281bb03b611ac0e9813703260dc4391801b091604341a78221244a032c8ff80c6819706ec4ac8a810a062a0a063c025002603a42358137018e26bc4ab898114ca04940668936818f0c0c012801301d2032c04480f30aaa25744dd8acf06ae03d449c83c9018d03ce6eb8e9681970c0c4c58973129626341e4835701ea1b2c063c721231d016e02d9247012d016e203809700b61084065846d08b6198406385308197287c3e08a2a80b7025c235845b07460e742b78c0d00b60dc4210856d15221c1c06587c11332017c7e9900e81972c044c8814d15f63f4c3199010818f47fc2274097812e101c04b842101ee1ef438d808501c6107400d878f15722a8c063895b06c6032c53f8303027a2e440e683e30b1e0514333868b0d0a1adc15489f103561b445cc8ab70bf603cc1e38227154e220c47d88f2827b038c07b84210f7a2a8c063895b019629fc1818363010a2ae404b82bb0e3626dc07a83c9027a060c1e480f506060d8c3c782bb0e36220c42d815713d20bbc17481b31429055e1b18248827b1e3c333868b0d0a2e6455b80870c89032e04280e3157221fc2c580ca818f108407b87bd01c62a8c0428ab9035a07440eb89f117c201f204bc42101ee1ef404280e3012e2ae455180c707ba1d3443f858b153e143c4ad81d713e20e1a063c42101ee1ef407180971546021455c8419018e03840e88a9f022b143c4ad40c781c6025c21080f70f7a2a8c0d6807d03ae256c21087bd01c62a8c04280c71571032e2878a9e818f143c415407d804a11ac09e80e3136e29fc39e898706fe0494447889124be210c0ac85450aaa2a74065895b062a298426e8359018e01f2065c3c9060602140718ab908421e3c0d4943a812f108407b87bd0036118c04b80cb022a2fec41989910396024490a8a87149209741d18a1e822b1c6c042842103a607640ed8973134620e44c1894b07921b140bf830306c603d4333868512fe265c0438227123221c447e82c1058e23cc4bd8977132a194456840cb810a11ac01280cb03a6076409b81151345032e1c68990812f108407b87bd010a11ac012813f02ae025c5fd824b026e045204bc38b03b60e240e98193030210843dd81ad0196025c4ec40cb83b604fc00980250712039c0c9842102fe1b0c539896700f2032c7e6409792de0d8c07a896f012e29ea0c0c13f004a11ac09b83d107160e1c3a68a3513b22974043818082af108407b87bd0f7602140ab8a87151e2a640e981db032626cc4ac836302fe28ec04386c50d0a2a340c08a11073a297c18080cb123621cc49c418180f20b0473b417f87ae064c0ed801300361a2c15b822d00c9055e012813f08d604ec0ab830301ee1c6c0d680850842006c0c08bfb03a6076c4ec896f07920494302836301ea2244446880b109208840bf808717ee29720c0c42101ee1ef400d8463073a0604419824b0122086c90a8a48849710640e780e112c2143c574421b827e270c0ef811b04450606009813f0836009420c81d303b6064c073821b0302088c4a7850f176e26fa111c125010e39c44178f348437004c00d821a830304fc009802501ce26ac4aa8a37024a032c7458f3501363ee20abc303084203dc3de871b035a021400d8157143e28d40e981db07ae269c4a983c9024a18141b180f5111e22444408849044205fc80c80871415055e012813f08d604ec21080f70f76021411183d70302055c1dc42238026097400d8bfb14ba076c0c9821ba47a01920c0c07904ba108407b87bd04360b4411181930302049473880a31d55088e524892d13e9086e22d813f084203dc3de846b1d4e04940c0856f14923ba46ec8b5b1fa506060e98193242a26aa0abc365060a004c12e8833182e294c0ed81930e4a48f496640f7810a038c236845b15622cf407b8157073a28bc1c4839f1526267403c8175165a198431b82d91ddd05d600d825d14ae) (ReplayFast.packedGroup 6 0x2c84166829f8cde0e7204fc7a508c6006c8df829f14a6293c526840b0cda18cc7da9115013e42a214fc73b053e2c8c58882cd0ce20e763199114853f089c33b8315128623e414f88f316290a7e18a894311f219dc166829f1f0e021c4e38a2703a6028483e40d9810a1e94231846d0d2a2cc452d8b27163a2d04166866d0d663e1c050808701b241f211dc14308c611b41ab86950462088411d8b3114b60f34593423b86ae050c3fb82210f4a118c23686950462006c8df83cf14a6297452b8a4f0cda1cec205842d05b2282c1ce820d146e08ec60243cf88c611b434a8231003646fc21e8b23165a2cd411386f10e7619dc1e783151cd225044a188e5089e076c0e9896728762732227c463003646fc3ac8629085a0b0493c8a2a885b10b47c3443d84620f341668b290ce23e1c04389c903a610b683e80991de10f36166866f22210d5e0a1846d083a118c20c837306ad0dae1b58b01096e2b1a1b5c4b909762afa1b1c09f01363b021abc14306ae016c1b587e1079a294c52484bb08c6006c8df8f9f00b60d8c1eec09b1e250d8e1108362879b016c231801b237e08841e083cd07ba028c050809d08163aea1eec22108c6006c8df82951f050f36231801b237e0f2614d82951efd0f061e083c7a1f63e8c04d8f1687830e447c380ab08163da21c8c0a307210ea6231801b237e0884166837f15fa19bc87d83a39f0e0e4604e8ef086ff0b3425d90fb05363dfa118c41d083208c21b9d1d30d250dae0a1836b06e32ddc16582cd15590dae1108463003646fc87b822106cb3e0c04e8eec86af050c1108b3106ca296c59882cd08da118c065869306ae2c9a1b2c41909720c8a1b1c40b20e6026477343578cde43ea0a1d4ff02862b2c1ab8af30a1a142c27f896d1672526c57143578026006ca4e8066833707ac0cd85190a2a2c120cdc961033625a2198c22d28b5050e20c844b0285086e00d8463221a06ac11691be82870cc410d878100b60884009801b02861c8c3fd80670832389c7258e5b1c7e110c055835703a237f20a1c21b066208840a184192135050e089841d0832474c11f80130036050c54d836300ce22841ab43638f0211b4231869914820b2c3ad43578f02106c00d846301221b8c4dc8a95157a15f48a88355a212028c7d64331a9fe004c00d822100ce044c2318331247a02441a8c1cf20b62282198c22108c6006c8df90a100b50c5633b93d28437016c20c821b0fe21fd43ef8b3d161a112c28d8acc8437086c20c823f062a2ef422582210026006c20c8acd00ce52745978af7085a43747c580a3222d0c5620c844b2466016c3ee87d7083a10648e982210026006c0338331062a2c9428d8afc862b0c54558851b15450d0e59790de862b106492482cb1492527418a8a44866310645648abf0a262aec57c85048437044c110801b08c646fc11694ff0436118c00d8091237e004c20c8acd00ce2d7445041c3866207040e18aa28663256c0e28960862b12dc216913a8607373415942e5a4420fc2163cdcd237d09e658e8aa716323144537422197ce09541108be705e6038c35d86b905d2118c00d91bf08ae17fc163844114c607fc01b8f131e5a2ed4795827926510b1e20c82c7165e2d9a163cac314c607fca0640e381c6016c55a408580b602145a040db88da116c20e80db0e0e083433085fa855348141f5422188da116c154865b058e2f9c17282a904422c541708a53083210748e9846308da1a4c00d91bf06062e0a188d1330607095472a422188c611b420c841d17ce474c17282e10d260aa41818b1104422932181c419083a2f9c8e98633164e088452d42e5855211b422d865b058e0b4e1698a33123a28aa169cc010c6e18d458e42c79e56001420c9143226224048ab42a997ce11b422d841d08c6106415487a501c6016c0428ab516820bb417383d70cc2474c2fd86930da21e72154cbe70552473c59682bb083a0b4c17682e116d22ab45298715058d0b4e236845b0cc217fc42981f50a1229ca163ca7307820ade1af89c0856b2d2481c8f9f014e3a0a154c2b517ce107420c91cf05522da4377844b083210748e982b7165e12e489042b795920adc56242a988da116c33082a8856f0aec17682e1153629041af866f0e5a4ffc35842b597ce18a4154c2550bfd0a5e07e866884c319bc594424b8c664572110c01b08c61064148866f237e44cc32381ff1e59036e38380da822b0d0408a421b87c23c320fcc5a303f107663ee8b2a8337144c0cd41b990be1bea0d9c16d10ed06c63818310835f1ae416941a9851609820cec7250721060e026843c81eb1edc07a40f3889203ca0c0c0311da505fe1b884b282b313142c9415787ae0ad202dc75300b505361828a6c829305244b8414789024b620a2c031125d04f624093f2822b0ce49e840f788be383a07ac69b1b5903ce23c890281cb112431640d983a62752065c41d0832474a04bca870196287a02dd4ff00b501f60fd8b2080b7025c03e805b010a1084009801b01b203941eb80f308260db45fc40f3812e03640798b2d159201f4020842108da116c20c864114060bb436186610c6e16d2079c0d90026006c034807d0842025c3dd8ac701e6010420c82ed0d8609547d840f388421eec03e8085012e03941eb805b08260dbc28f896681cb2cf43dd8b3481b3025c03e805b010a)))) (q (q (ReplayFast.packedGroup 6 0x8a403b82f306da1e94013801305620a7c1d083a50696087412d42b18c9a1afa14fc22900ee1e9415842798f4a1b3c13c829f05630bcc089805b0cd61afa14fc2f3083a10648e9811306da118c5d2908b07ee37b213cc05b0e221c3436782f3083a10648e98113004e004c0ab93bf0cce0e9c1d2866b043a14c45128a0f141625ec5118359044e06c44be88f280ef08a402d841d083601dc50387250e860a7c4fa82b102261bb43828278856327d402d89ff0f8e17c214fc05b00ee281c1eb82290f4a1c9420e80130836006c03281db01b2177c15d80fd846a1daa03bc22900b6231411487a500b60ac44fa829f14061e0403b81db0a32254203bc05b0026006c01282d300ca01dc1c78bff07aa03f47f042d38226010402d801b08c646fc175905b0cd6000a14fc041024653fc14f89f885631ec42f8429f883e27aa13cc5131405092609a8764845310842048421081605fa110d42b1b4a35e404e8e1c82ff016c697817f0ee6000a0bfd0e513ae44820a1c361044a08a412441318a0e2a7a071cb2d0a022bba06dc327037a267206cc1db232d034e0018ee2813f00c49b2402188da004c010801b08c6009420c88eb0bd21a3a042c08513fe0b6c556408585ba0b7c4f4405b97ce0884236846302860214116809f00b6038c069813103ea05fc1e980db041a09e406587db01b109e602d87a5053e18cc58c850914dd036e09880d301c6027c0a182d301b607d402d87a504f105fe09881f501a6038c04f805b0f4a050c0bf82d301b609e613c8637053f29cc2848b2c84f3016c3d2824b941e1424517417f826202141168143044211b4231820d019608ec3478143010a027c071813102fe016c3ec83e1053e18a41168221002608ec157800329fe0dac7198eb48477006c231830283730f848c341a581363602098c14301c618a4110828f0bfe0b4a069c0e3010a08b40a1822106ce034c105825a81a711b420e82d3041e1c5406940e3810a050c04f805b047611b422d81310cb6036c3fc83e1083a200414f80e3045a088420d801b055e406492b858f0f1a069412583b523d60e1c38981b9030e175a125c41d08360c1436f41a58b1e096c0e68339034a059c2eb41318476038c125836704f204c41dd427984420a3a098c143013e016c11d824b06ea1fe440083670442006c23183b30562163c098424b810a08b411080e304b508ee0718085045a088499b40e3810a08b40a1822108da116c071820d0cc208ec1b683231f0908ee22d814308da038c1068661013e016c042822d04420a7c7c2825704f1038e0a1809f00b60c5414f824b08da116c32d81f5010a08b4110846301c60d0c105823b01960dd44b18279055d08ee02d841d08321fe48bd823a853f1c8c39287f881c707d4116834304160acc0018279226e448c14f837501c50a7e353829e8687009c009821d1f0a0d9c13c431588da050c22d865b010a08b4110836d062a292c191c0031c8609e218ac36d08da050c22d865b010a08b411084631a8248f413cce130036118c0488003129a439c33f9122849711b40a1845b0cb60214110801b08c6092c13c82b181223e1213cce1306a1092e231801b08da050c22d865b1c2602141258723114202441168221055e2dac159424b88da050c22d865b1c26027c02d8085045a088400d87f90e4a0f844509018847709e437c805b0f4a08ec5548ab114c245d446b892284771be45a5823b164a10bc53a423b8df2016c3d2872d18a224a453888f122e905fe0fa82d30416038c319827881c72ab45968c5114e5036634782b0813f050c59880850476088404f80e305be2ad4125817f01b204d431482c281b32ce4031896d08c611b46a080d90fc21474584417f86da118c2368d410fb605fc5d48421142e4cbc191424b810a050c59880e305be2ad41e9846308da027c6a0822d04422b2c25c824b06290c8e3558f848497004c00d846300ce0c8c6d18d810122029412543238026006c03384191d6a461c1b193ae862b118c2368d41062908ee042814308c611b404f822d083a106411d43159c66004c75a8fb68477184c34740e38442050c598841929fe2b2c25c834281b30f842108833091608b400d802501c61d2c1b681db03a647ba04fc14316620214110846d08b6107420c9177164e027c3368b4107c2321c06c865b04760a7e0018fa121cd08ee59882210d4e1a84001912281b308840428143166208b406c823a8497073c6fa423b8442106419184192491036616c82df14662ad41069336813f050c5988085045a088404f82df28b62ad204fc221222102160a1822108da118c1ab8695010a2cc452d8b41059a19c4888408588da050c22d809f01b6196c23183570d2a08c411080d906e2021459a8b2914ba0a7c590408582860d5c231846d0d2a08c404f80db01b20dc422d865b010a1e94110873b0476092c5918b15044e19dc18a85e10c12250a125c2210286118c23683570d2a08c404f80db08b6196c06c8371047619c488a8e6521f508ee5298a4f149a19b41ce40d988da116c32d808508c61a5400d91bf04421fcc06c823b14a629245278a4d0cda12ec125423b88c6006c8df822107522c8c33b83c081b3118c2368695166a2c341bf8a5c813f0d5c042814308c611b434a8231003646fc110845b0ff21fdc11d865b01b2027c59a8b2914ba) (ReplayFast.packedGroup 6 0x2ab205bd19b00b5022602d80890842466c010805b12ca1ccc43540978e461c94435408980b6107420d80838ee604d43b28ba708d6118c557802120b607841108187068e0d34394814114ee020c71d812d1319020e0d58a770505008604483d507a2006c2318b17067a0d1c04181f70042016c20e841b07420e943b581248113020c0fb805b08d6107420d8025071e0e9409d8089016e104c19d833301da025c3b5844d12f502de044808302fd022602d83a5071e0e8404181f70042106c00d8463081602dc04481cf01220364092c673004a11ac09d8013131626ec0778a811436088c092807914863a9c91e82d113dd0366044805b03ee11ac22d841b0ef62d542b540898816010402d83a50742020c00981f70042107420d802501ce022438784e30efa0364298860308d2288c10d85ef1ba637443b540d980b600840fb801301060e841d2802701121c3c01280e70836138c3be841d0bf60872044c0250026039c4c58a1b011201e46b58e911ad209d43358e9c816f0094235813b002603640e980b701ce262c4dd8a811436022492140ed8026009495040b78e1e004c20d802501b2158407384e2812f0e941d0833b06da19ac93085308107102415d805b046a03b43878ba703260bc4175838f010628d452e825d1531020e04b805b08421ec4041805b03260bc4175838f04b5025e02d819305e20bac1c780b7012d064e05b8421037e064c11487b50f5e2c12114cc11160106fe05b82bb046a016c076870f174e10845868b350f8e020c59e40ed816e0aec11a84210042016c56980ed15ba1ed43e38ae515be033e3828ba6816f0aec11a801303ee008402d841d083600940df80cf03b62b944c5872513e20e840778407016d076e02d81cb8836097a0dfc05b0836097c076c05b05e20bac1c780211502286c12e8a42819f1e0415d82350842004c0fb802100b611ac20e841b004a033c1d0838f074a101c09d81cb0ed606fc2a68b13131603b422641bf883606fa0e5c7af0f0211b423187270e4635045c4899d105219b403c8d98837f19cc5f640df91fe016a067c02100b601de20d8bc880bf037c028c70f0836159c271402180b60e840e584cd00b611ac009802503ee40cc077802100be014403b92bd089901de3f58981019e252c1b7812912fe0e3c1d2829e80a3017c0108013099a00940fb80ef00b61fac169805080bf017c0e58021002601dc11f841b003610640328119248e13dc5eb8b0480bf016c01087eb002613340fb81cb206601dc11f846b0836006c231841900ca073c08c84f70b322692010c013099a00940fb80ef039640cc010805b0036266402f8b01037e153c0ed8e97200243347e78dc91b9602745bf840d05fa3d020fbc3a700b5076e3f587e71602144c59641cb80b60e9c02d83a10026133401280ef00b61fb40108077047e11ac20e802708360e3c1d2813b042a050c0e581db03ee113410d805f105e044c6ba876a8437107420d8db91b761daa0fbc0770042072c1b78999130625ec094825d12fd072e11f830c828708fc0138013042a1074070870d0c06193453981f7145501f603e8312816f1dac226407d90f2216c122402180ee0b7402d81430fda08d4210808300420e8405b870d00fa29d40fd8b1880fb0e843f684210d361ebc03e91c7039607ec2808aec83971404533407d80fa2fba05bc1f50d3610745d3860117de07ec5fa8b208043016c03b823f05ba050c3f682350842072c34d805b0fda0e5c04182350842115c34b8ba7167a00840ba8b890cda4444796805b174e008473687ed008202dc0ff916905c60e843a241cb847e1ebc22b8697174e055e28c896f0a02527457b414380ee0b7402d823502ae0d8437a81cb04362d8c34d805b00ee0b7411a8157039605d410d86f5083a07d41d0918b05ba050c58881fb14e1086e3d787c71619072e11f87d5174e108438687110d2e1f1c57d89fd14d5055e0c9807705ba08d411f805b02ae2e9c38687110d2e2c644fe8a7482af064c58284bb0d36055c0bac41d083200843074157967a1a6c23684630d1e2c94336915880ef11b420e8463083208a43d2807702ea055c0e582e706e5072e603836d00b611ac00d802508260e9c1c7813b039608b491e9019274a063410d82370041072e231846d083a10641b941578f4a016c0ab823104f20bb419882b104c21e9413c82ed08c6006c14891bf0e56016c0ab81cb074a20a20e5c2c11f0e3bc4216838f010e01e412e89b30396260a176c72b00b6055c17682e710520e3c158825d151e1ebc54c42b19006294a13cc05b099a09e417682e705e60e3c158872306ba295a158c2ed05ce0aec11a82b084c30c0c1308b34860719c433b8b2285e7485c51742b188d61074009841b004a0e8420383a70ed603bc09d844d12fe0a7e4c1825d12f509e6198805b074a0e3c0c9825b86d2295a0c9c08300b505d603b82290f4a016c20e84190226474c17992b703262c940ba815705622cf435f8655145e2efc52b8677058238bc335417580b64adc179841d0832474c089836d099a004c2318025174a0e841d3838f074a0fdc53a899d01de2a4c51780d102ea01e48458d6b045a480c91e419380b601dc95b82f3083a10648e9811304521e94266841b003609e45d3825b174a422c1fb822d247a40649d28193031a073ca1c425b80b6)) (q (ReplayFast.packedGroup 6 0x2ac42b08bae804b008402d80b70106108401287e3012e2ac2012c05b004a020c21087630eda033c010841d08363d4c09a86ec812f008405b80830842016c01287630eda2a8c20e841b02261bb4394813081070084012805b083a106c04b8c21019e02dc0108aad01061c0470940cf804a1df402d40b7819e008404b802500b6107420d80b707ce03f205bc0b7019e008404b802500b6107420d876b004a05b46fa40b7819e1e94010805b016e03440898df5109e03b2068c05b004a11ac22d856b0e1e008406787a50026006c5d3808310d64adc26f8064819f009402d8775084102de0de81c51321017e05b8a7280a308b411d402597d6033c02880130036106401293410226016c5d38021083a006c231841905de0ba495b91d3237e21ac84584210d7617ec12a805f1446282c5128a350cee0c448b4405fa11610646058fb103fe50345908b11149a19dc796402580be008402d870f0e0a04b402d87110e0a1c3c02f802514ca144c53a402580be071402d87110e0a1c3438786ef019e014415d80270026009406c80ef01c20bbc10e80df08421f2c3088a2f15be26740fe807901a23a3a070c35313de25dc3d180d1167d036602d839b00b61c14386805f019e014406c89e515162a4c17782e90f96284448b8a3a81b3017c02d87050e1e0364501851313dd03661a983bf00be071402882bb07d2226c92f805b0e0a1c3436780cf0226107420d82ef0eca10843e5861122e628ba02fc0cf0042016c55180d9038606f44c8805f00b6048c3f1919a81b3033c028805b01c229ac06c870f0e0a048e0a08b0481b30084551835302260aec02d8ba7161a0f141f4889b24be049406c842110d64adc09189f515f607ec50c41258caa193450f917315f50386067811300a2008402d8711174e049435d80e0824b033c089805b0e222e9c0108aa300a20364070c42123fe21aa06cc113174e2c341e282bb083a1e943f185fb160a073c57d40cf80a20aec010805b083a106c11a808308423d4c3b240b794f6022620e8419210a1e1451b86670cda45dc53840838042016c0c980cf01d9014601080b7084201447a9805b083a106c3b9824880a302dc21080d90106016c20e841b02261f8c3e88125034203840f58089145e05a43b9876500a203247108dbf09aa2b7a044c08911fe066a044c05f011107ae0d6805b073606fc16a82cb145e28d45088a0b0e7e08b41af83ed0476225c33394b0839f0d7c17286f2837f0f141df8a9881c3016c04183ad0342016c20e8027002608540e780e10e1a06fa0e7c0b70342108402d87e3004e004c10a84210ee614c412541bf8c9a180a0d0c05b075e020a092c05b01060ebc05b842100b6107406f90070042285405b84210106016c0138013075a1dcc10e8530816f020c010805b004e004c3d280b710d61d0c1d680ed02260ebc91a8ba7043a06840928a148343016c010886b01da044c5d381a10f96049451741a180b6287c092c7790a6103b63a88aa315621f1c55640b78f4a020c010805b08da116c38280b7256e2bac0c98743247e1dfa05bc05b010602dc0e783af01d902de02d87050f4a00840d08ba70326048c05b40ed80420ca44f440b780b61c1401080970f4a03640418013003603b455180b700c903b63d280410aca07ac0d08169075e0eb4335805101c214c48578fd509aa286a06cc12501b2016c3d280ed0042044c5d381bf10d507ae09192b70f99073e16582db17aa27820dfc05b256e121a076c02100b603b45d3819383f2159455140ed834220f46fa8e4d07ce170a06cc0d90106008402d841d083610843b980ed1ea60922076c05b0d36044c3f1819301d906c616a82df145505fe333866d22ee2aa206cc1250106008402d872b01b210840bf8df5174e1ffc34d80ed827e1d4c20e841b0ee61d946f78df31ae23804139803110a10366395802100b621ac0768ba70f8e1f2c06c417f80b6020c01081c300be1cac044412580b61c14092817f0327008455881c5160905fe092805b0e1e1c1401080890385049602d87050e1e037c0928141833602260f5949d01110496010842110d6016c5588b0512ca4efc52b82cb0b7641d206fc76f00b502262898bd6810702240108083038607946fa805b20b6033620e841b0ec902260108083038607946fa805b08d6107420d80250842025c0668aa3132202240768ba70dda15943a392b7027627d481482db1471022602d870f0e0a1c4404440cd8842008404181e50386016c0098025019a037c07481410e0a1c44092886a82831ee401080971bea016c5d3817f13462b9431c814082ff11b422d841d0836118c1828ba70dda478422689a2819b008404181e50386016c47f895b130e004c01280e9153a153c0668fce8283153c7e740838042016c041870f0ede1c14388842110d60224092812d953a144c55841258026009407789650f964efc56f899d14ea295c2a780d105963fb2044c02110d6016c551899115a62c1453581bd06be1f240d88b0110ea4efc44c8a490596488a041c02100b6020c5518991037a0224210919b01db0084551805b10d62c145d387c902262c02044c0211546016c20e841b0f4a1dcc09a8765174e1c8c5868b05078a0d7c1f6889b243e1bcc2fd8afa8107016c20e841b0112020c05bc02100b6108405b886b15622e9c3e380d98226) (q (ReplayFast.packedGroup 6 0x40b207ec53b0c4e03f20ddc0031f5d06d607d806483633dc400290aa83533e4c00290e6834353941a7811d2a59066e2558d41234203f20c9c03101b5037606e8ebf01c6001404e8f6082071adc14587692769004e009810282ff004c325417580264b8a0abc0130401042e009810a81f7004c07d41558026320a0a6c013233d050e009814c8283004c5dc413d80264d5209ac013204d04c60099320825b004c4e5412580261392091c013042103f600984748053004c01440f98f22175a06fc2b90692004479940dd81be038c06e8ec681bf038c06f8ec681db170484f40e39d8e02a403a40e1818251aa06fc005120103760029254819f02a4067907481b7133c9f8948281b33af4054907081a33d7475d80a31ce5033e2d88eba819b538c96640cb8886237a063c4d50ab102de26785b90279025e46488611c8d0226264946a810f1314263933b0961021604290e109a63fb2042c4cf09a23f9a041c449097901f603e80830152026c84080031ec5020e03e90730b8e41c203ec099014e02947bf8a7721bd01de7608ebd1d76028c53b8e7280bf13a42c0405b882e14a44594051813a3df2020c09d1f05009e2058800804b00dc74740218dfa13f4a00875880370afc192917280270094010805b29fe004c00d8b1300cd0086041802100a2010421094ff00be009c13687b300ee2b7a013c05b00fa23d4013405f80be016a03ec08329fe0144020805b00fa2b7c03b805f8e1a017a03ec0830042014421087b300fa055c572407d810653fc013811300a2009402d874323024efc0ec8ba7277648d403e808300a2010420c8155010a021c9d74085810601440da804080fb2aec2808abc80ef2b2420f8b188043008402d80770e1e2a7402880410e1a09ea03bd4ff0042017c55380510082009402d8a9b083e072c54e405f804e016c20e9006804f017c02880250042016c044802714c22a9c03b81bb16262a744ad91c1010a01f44f440778042009c03b8051084200943cb8ab10106031c54e4027811201dc02f80510842009402d87c905be08d404b9181174e020c377870515be29d458c89d106020d4c0db83c309162bc439080f9016e032c59280d114ae0f8401380cd03fa28bc14c83af1339009e116802700260874170801b2031033602d8051008208d45d387051632107c231801b004a460404880cd03fe033a068c2270cde4862067cb1900b61d0c028845b07c20b843ce8a2f25ee18d476e40cd80b600948c08051008208d45d3870513a2118c00d80911ede41940438a5707c24ecc2e79506816f01dc02884210f92016c02f8089012e0b7c11a8ba70e0a2c6453a869713fa280a04bc2df00a210843db80250042016c3cb8b2114f606ec5898ae512de470403e8a06811301dc0288421004a008402d801300361c340448235174e1e5c5898aeb00c9022602d870d0042107404282df05b22854106891280ef0084556802500a2108403b8b2d0f662cd40418add0916038a041c1db004901de02f8a7300a20094010805b03762c4c56e896700ee2c548e0808513fe01f60fd807c80ef016c0128b1312ce01440dd8add0e0a1c8c02f8a730042107420d8aeb010a27fc11a807d0dda07d40a1865914a1017e0288421004a008402d83050e222e9c02f8aad166a1ecc14e8b2c80bf016c3888305174e0144210802500420a743cb405180a2020c066835f0f4a017c1e283eb112e49cc44d921f01060f14066835f012e016c01287e90f4a1cb436486f50f0a19b403b405180a2020c02d80250fd202da02fc051010603341af802500b61f4c3f487a5166a0b7c02f8089125648141f881bd075a268a044c0cd004a016c3e9808306be1e9439686f503962b9202fc05b00a2020c01287d3072a06fa028c0cd0106009402d87d30fd21e940288b3514f60b7c9c1892b240a23bc54c839b145a268a028c05b004a1fa402f8021010a0aec231846d0fa6025c303868f00a20dc202fc083078a022402f80cd01060f141af87a51381017e04180cd06be009402d87d30fd21e9452f80cf00be1b24396892b240a0fc40de839b1301033e1af8943128e487c902872d07e21bd40de81c114ca26042f289568113020c1e280cd004a016c3f487a50e7e0adc539808906be0aa44a340cd812e020c012805b0fa61f943f487a5165a2cf416f866d078a033453a80cf15261cfca5988ee819f020c012805b0fca03343e98b3d012e1fa4596866d05be118c23686070d1e0e643a3830714ea0d4c1e287a508da116c20e841b145e0fac44d889724be49cc8b9878516321b24386830f0dda07d471781a90c050336012805b0fa61f9459e80970fd22cb4336808305be1e940668395152503361e2873f0f0a251c90283ad01b5025e012805b0fa61f943f4809702ea2c9204bc02500b61f4c3f4809702ea2c8a04bc097019a1c9c02d841d083608d43b240cd85be020a05bc3ab0361025e041835f004a016c3e987a516520b7c1e282b714e2025c1f8889b243e1cb437a81cb15b5025e0de83ad132d020e02d80250fd21f4c01087a5155a2ae43f28ab101060334182830714c229fc1ac86f7012e03744a140978e7e0f2c20e8419210a1e140bf8a3e81070084012805b0fa62ae43f48aad08da118c3938d41155219b472280831cc6008402d84cf11fe2a72041c021004a016c3948a9f0fca) (ReplayFast.packedGroup 6 0x1c542018268817f00240198005017e05fc07140bf80ea00cc0028009017e05f423c81bf015212bc559817326620014876903d22723ffc7f441bf80123c2a0bec0051dea02a486e407582fa00cc055952b000a01d20bfc0ab000a029c772417d806654ac0a6c00501c504561748f8c81fb00e415840cd9686473c3fc403380660ad205fc27704e23b9205bcb2f223102d622480b681673e6c1968f3e806703f40198f130b920c12045c09b1f3d00ce07e8f9f01fa045405980fd016a129c31082bb0d6e0a2c0e58a89046a350401982a304b224d48c3808b019a02fa05ac4a70c421ad46a080b5022b0c0c78940b591c61ad41458a89016a00cc49a40fd81fa04542e494091d05045607e809d0b92502a07ec62901ae04540a680fd2811053604e8114828f015c1a74115822a0c42097c0a31d01045631480d701fb02cc25386210d6e350414581cb151200cc1518259126a461c04580cd0d6e0a2c0198a89016a02fa066c4a70c42350408a818f09e2182c34680550b42007422e93eb0ef203f205fd1c1080e1754a7781e309ba04ac48540bb835e3a2205ac6b7051600cc54481db043e3ddc46a94a88167002489d8f0b013a3e62045c40701650146028920d21d501460288e7b01463b92028c0a900a1002604580b50012425487b80a51e2502d604580090856037405580748117001400482b480670a9c1fd82fa801300cc066800900e212bc58f80052a564cc409a8ab32a8e05cc36c8e351ca637946c18e1d070e121413991391b8e046c18f816905320a3412582d307720adc0bf4009819a3e7c00485c9016a00cc00485c91b463edc110848d019a10ac3108e7d03ee022c74a803523c609243be816d1e2217b42fb85f9253a15c426682ea811700cc0668e7d001217247738293008a12746d1822101763aac8f18f1105c205f445c8821011500260668f9f006608c400480b5819a0c0a004c0330462368c7db8221019a39f4836800905c6046c18f816905320b4c07580bd0bf2136a004c0cd008a127421581f7082e4c0c01a88a5115e461445880bf1d5602d40a3812f04ca002205fc42b006603340fb883b09ce00ec7a38f11029a14f40df8017017e089a066c0330c4218a406b80cd010212bc00293311566551c0b987270e4a3504122869b044612340aa8527045202a47134229888e18a406b8491045235f46cd85b308f212f446388bf0b05088e257862901ae551c3108d41156605cc0408447266254ac00282610c9e088c0548e191c4a283471042239afa35b4111938504ea35aa066c0cd015202742238b74819b00cc1188310817705ac08d803b0a6e02eca3a8e3929b20332113d4e32681070e0518e82806700cc12384af085654ac9988047156646fc0b982911ffe070c11390ad1daa3f6485b9031218a09cc2429138844f12bc5598173266254ac1138f1304fa065c24290be832f412488f81971fed089e86f8ee7207e43d47f5848509f1070e12382270386115a113c443044e02a487241c3885600cc7ff832501523a6c194862901ae12bc5598173266254ac0498b1f1b223ac47929203230e4e142018f1d03863cbc3578c4e865302a477e4325885600cc7ff8033095e2acc0b993312a56091c13d8ff1208a0c9413b8eec864b11e47769139221109ee7718fe72076438c23f84f8848f0014019421f880e0a2c71887732422486c9fe41f7a9423bda019c033061e1adc21586212672072c0b482a7023600e415d82350896382c42680e9982603a20bac175069d052695180c1005100ce187803304f63e7a059c15f016500ce18782bb046a1adc31093390516101c0e58a8904b200cc0af80b30d9e1b6c1238d4081670a8c0fb4033829200cc059882f20090526022821f0067027474d84571dfa3ac478e80330291087e20b90051e26115ca03821f20a5027e242809e8647102c2ea43158a5613cc299857086271ad43b9885c861f0c341878311a8163a0a187c09d28110c3678983059f3e0c0e04d90f686030a3491542fd8f662f7a0a4c47b08860522179c48d0a6e0552178c0a51ded057601d811b127e057481581890dad0bbe01c938a85db026c76a42eb884e3d1a174cfdd1ded0b9e22281fe85cb026c87a8f59207d0b8e74a809b1fd50b866c08d832a8e39f478885511ded0b766e38dc50dd90b4e146829900462fa20cdc195123d03f607e819a858f16a478c42b989ae0b3c67f8da71a010ade05e80bb0a850ac603980bb0051031626480c4802705540098b7a85533c540ed8f18833b06742cd429f8d5e458214ec25512110a6618f816916a50a0e314800301522dd213dc00520c2110c7c84279808e0b1a130d5470db2098213ac1690dc20c7c08d951084db17345d54261aa8e12bc0aa93310dba54a42a1425f8efa11ba12dc48d1461092e3be816f051a0c7c1dc83bb07a20e1a124c28d2559091631086b50d1d08ee14681da84631adc12a811084533a046c49546844f10ac81242239b0e3614aa38e7e84371714791421188f211ec77c420d81e63a62100cc4f1d2107f630f94bc83f700d474c41f99cf24cc477d41f7854e0d3c8c38a2083d71ff49d041db8d6a51420ecd18723dd073e0028f74801f101c00741cb851647d20e2d1cf1001070e2e98a848323064497241c18182538a0dfc45d08b21e640ca85a081fb12ac07e41bd851a))))) (q (q (q (ReplayFast.packedGroup 6 0x11340e34303a3be00ca16fc0330bf2060c39a8621094e193c0588b47007601344e7846104f60a341558a7d0246538c49280b929ed0aae08c80111e66461a0c1c0b10066013401d8257252904ce6a781831aa102c6019803b009a273c32b864f08ba11842fc84a704f60d7439a80b10baa175c3fc88b7028e1e343c984dd004607b4a359347069d02c601985f906ba1cd401d804d139e195c3278461094e09ec146862110020c0c16f8255041e093c09183b3077604cc43f81710d2a02e415580b085bf0c0c01985f906ba1cd4327865710022694175803b009a273c23084a704f60a34310836322260d7c1b382df063e045c79983b3069e21fca5c42dfa22600ec0fa80fb04120b7c1ac4367809a29f401943638066193c9d44303806617e41ae87350c9e195c40089a505d6118402684a70c4208c488983610246249421c843f00c60c0c0f14361851a0d7c16c82df18bd0d76026803306ba49dc2eb435d8066195c01d864f0bf20d74085880086bf33c464482cf187d0d76019835d051a195c18b83b304ae0cd432784a7009a09ec01d862110fe46ec125837901a20474129893286bb00cc3278e5e86b333cc2848cc686af0e4c15143518c42350432e87790afd0d361679112817f089c3cc85a0802b129c27685390b324acc2cb8015017d004e9e78012869714e45bc421386da0c020bac3170412084c0ba43478c9e1174253862111d6418c34a92f124b1017615c805c81db03b42d59096868716dc2d49090801b003400f8b8514b10cee2e585c10b66426219ccaeb05fd0cce88e85a9223d0ade15b91268663332468a89ed18dd0cb642c87868573432475b882f1f89098e5e58b73170e2f3c1318bd08467135c14f823306520ae41678da10f7a340a194c3290b5216fc87a4329a1fe16cc87941478f1a1e4ca359345005203042638146864b2694175431d9aa635443d68cf0863305c41c693f6821730b402691cf00c90226253804d04f600ec432802901124cea062c13d018a4cea035c4a7009a09ec01d806b16a2081c08594e282cb00ec0b24311812234ba07cc80101f21fe206cc4a7009a09ec039886501b10c26277810c83071e9c6a940d980e60362049c063152a060a048c4a701222c5c0494125809a129c3428125087d0c0e1138b5885f716fc2d98f1b013a3e9a179c4a7044e0ab2175c89305d635543e48cf485d71f0c3e087bb19e50ba63d487c119ed0b8e80d91351e5e4d3c8b042e1894e09ec08981dd058e0e2415186ec85a7323464587bf18bd0b3660f8c23188201ec62142cb809a0b2a117cb7317a22f3c5e9822f172d0b2e2538685237210fa163c4a709da14e421f86850b4100865348021160d0ade2c39057229e162478c42b1a226028c0548e88854f01348a042a38a7652fa05fc4a70d0a02fa14fc8351b4235543d68cf2852724cc697427b8e521a22134cb171a5d024e08984a72616024c343920a84cb022c7894261889244d212cc25905b20b541608ca684b3096462982cb18c5096616f82cd189903461849546815f03447ae80ab015d04ae8f8812b0b2a23aa125c8eb055e1a52123c44921c9082e102820b0052118432f4245834e1a52114c4a7044e1e640df422787c60f7c34a42239e1e0b1c788421fa4ea04da108d3c7021907de23f821083e71e442e887fe83b730248e68d4f0f6633c20dfc4a70d1e10d42d0403d807a005c01180b9049a085418e834f0a964ad20d0c34f138a388a07accfb03e636ac07a87bb1a0105fe35b82a702fd065ea238f39166d05fe9ca83d705ed03b68af80ec82fb1de4376414da2261bfc82241318b8a444a071c29f2201036693a933a819f02a487740bf8b2a10fa03ac4e70b0100ce06780bf014a01d406c8032819f01d478940bf80ea038c84a80cf006601c40a082f300ea00142578ab3017e05cc6c0943313ee37844318e5122723712071c075006600140719069215a3b54861952b2662122481890c504e642dc0a580310261038e03a803301b2038c2c38f13212a09f401b952b266245248299151029604c603f93e71031038e0198075019e036477b827d210200bc9e78047095e54ac9988b1f1566024c8df911f02e638cc8248817223a0a440a5819700fe20640b491ad262a068206cc00521ed033e03a8009227502fe03882f3279e011c25780be80eb01d422b40bf963e2acc99780e3237d01d60a680a7029a00cc002807101b201d49988141019d01d60a680a901b2053401980bf00ea001483c802f279e18a406b8047000a12bc0388b1f15664cbc8df80e322124404822852f029602d2071c87d0a6a05641c380e281b300cc002813126620362098c14d015205f401980bf279e01d431480d7008e00142578071237e024458b9071174243840c6813082fb053405f8075006602a431480d7005e11fc9e78047000a12bc0498091162e41c481d918702e6052c13b827b00fe4d9c01c88131c0a05a48c2934301cd05360a688cd00650536019814d26623b1a0a6c0bf00ea00cc77e814d1d8e4f3c31480d7008e12bc0388b1f15664cbc8df818d02623c720a6c14d279e18a406b84af163e2acc997809302e6151401b847908923c94758852f0b4e4e1405a84cf1d3604fca2e81a108060c643a99520826321f429a8533070e13d4071c87d0a6612343108ef3087e04c494d93dd0cb6) (ReplayFast.packedGroup 6 0xa3401d803d1a2e008400a804d01124a54209408980660a3401e8d17007646444d285f9004215b400a85db03de0364253804d04f607d431082bb0d6e00142008103286e068c11b83a711d6068426e844d16e62f348448bd3179e1ebc2ae402180660a3401e8015004209541078207016202f404480711a5d02f63b48383076502c6019828d04aa081c68b85db094e18844d280b10ed219348f38245011102c6019828d1a2e2bac103820f04aa0ecc43f810b14aa2a8450e82d5222501ae09a8da2804300cc146803d1a2e00542538621237600840bf806b0c9a0bcc697406b894e00cc146803d002a345c0f785f9007603648dd802102fe0d144d285db009a4ed40718125046601ac06283b280d7129c019828d02fe00f468b9113134a00542ed80fa804300cc0f785f900760364010828d2322129c026827b0c4201ac3b4864d23ce51ac4758695069e03041c382ff0496069c0aa813d09820ec479c817080d700cc0f785f900760364010828d1a2e26942ed804d286e02f4071831f041206d2010c03b051a0cd418b8379017a04743b4838702e20ec200ac0330bf200f41468d170c5201ac91d8021002a0fdc05882c3094e013413d862105560d2ca7192b3031e007402a40b187ee02c200ac03304620a340f785f9007603642f684a7009a09ec314801501f202fc18386eb0dca035c11a8d81059239347d48b6d05b902fe127803b094e013413d80d10c420d2c959801d022e1da4326946b09da02fc0ec858f0495045e31084a7009a09ec1a592b3003a083c14693b507760ecc0eb81cd00aa0b1c0ba40f9851a345c310919106964acc00e801f042a249c26e935728d61da415187950726295488982b912ea25e41678984802b00cc14681ef0bf200ec06c84a7009a09ec310800d041e093c07c81130c9a00541a583b328d6066c8f5845309e2443207cc0330076129c026827b03de17e406c828d001a081c12780d10462345c31086610ed202242388aab0336444c1578258801b0a3468b862123220d2c959801f042a249c26e80f90c9a0054006946b05720a8c1c9898881f3198455583ad05722622010c033051a00f468b85f900d648ec01085d50066129c118803b009a09ec06883f7022e19341468d1701f226940a3868b024a287434182c1148d051e019828d1a2e2694103820f094e013413d83f7046200ec068811702260aac3268621028e0ee491e81690d32019c26e84351215051e0f785f9007603641468d17071a042c0b28b0716062c2c4c787a70571045e14686210cc2479c12540f987ee00cc058c03b094e013413d828d23220aac032402180660a3401e8d170baa00cc01d84a7009a09ec0688231051a00f468b8621004219840588769067a1e7c125402180660a3401e8d17134a17e4035923b03ea18a432680f9041e081c1d9887f053e042c5508b0716161cec010410ba6761d3c04440f98c9a00cc146803d1a2e26942fc806b247608c40f7803b01b201340718125053e444c07c83450216031618f80c4821726941d980fb87b2188a07cc231051a345c889803b094e013413d80d103de17e406c80bd063e03141a482af0c45038e50e8aa113e600341a640bd851a08541d9801f070e1d3c99d40b180660a3401e8d17134a17e4253806b247608c4026827b0c4219843b4946b0162081c0448aff143a2a8455582d7222502c601e862100660a3433087690ea6345c4d285f9094e01ac91d803b009a09ec06882310bda02c455581db267602249d9887f0982131410483e11f520ec421c813f08823edc12c85870abe021487980e31a5102c61b0911280d746ec05c403d806617e4253804d04f600ec310846108ba193c32b89cf007a02c405e857b0bbe1e4447580fb0e6a03e45a3840916c201ac0df819f24b103ee01e80b10066118422e864f0cae00ec02689cf017a177c2fc8405021603e205ec5f9094e013413d803b051a07bc31080bd168e0aac0e9806700ca06fc09194e30f2a038205ec4a7009a09ec01d80bd041e048c1d983bb03ae073403381bf045207048f540bd894e013413d803b00d2019411481d1230e06fc2c580568173095c18b8403023e0de2058c03d0cae193c01985f9094e188405881170e6a02e45a380bd135a104a05ec6210c9e00f401980b1022e00ec02689cf08ba0a3412a8146817300cc01d804d139e195c327845d08c217e4253827b051a07bc3108147041e048c1d980fb017a02e40bad46b0706538a0a3c4a7009a09ec01d806900ca08a409b8121069e07b4493413789e2512a08bc033007a02c401d804d139e195c2fc84a704f60a340f78337066a095ca488317252a0ecc1dd80fb032e058ca8f40fb87760ecc26e825302e2418ca2b91ea816300ec02689cf08ba1184253827b062608c40cd834723761e54a3584ed00ae16648c38175031e538c1a7840306f100f6058803d0646175a01ec0330bf2060c39a8621094e193c0588b47007601344e7865708ba118413d82df007a104c3fb81470f1a008c0f6820728d60d3c27784cb05de137201ec2df03061884253864f01622d1c019803b009a273c2fc827b051a001412a80fb063e00f44938f33069e065c08b821110de068a07dc033030602c420489a5000a0b7c2fc8735007601344e7845d08c2129c13d81ef09ba0c0c14b80fb0242008c0808319026e)) (q (ReplayFast.packedGroup 6 0x44966401b8ada0ce2009cf0b03fe4462006c00d0efa0034009814100e2123401994371a5e00348f18013806600ec00680430c52004c00d8341067a0cfc06b8235026a21947288de11b52041c0d582af1351006e006877d0026006c253804d04f600cc006848d03de188412485f9253a0554697401b8066129c026827b001a006c310802910fa007401d848d051a09240b683f70ae215bc15581d305320194318810d29c500a6019800d094e013413d85350a6651ac31082488047444c158802188523c6200fc5af0b8a43d200dc013094e013413d8033001a12340f78621051a09243be8d17154a17e494e887d02aa34bc25391bb009a05b4a1783bb0ae221fc18f820f23aa295421f91130d0e006c00f89db057e277a00fc2cf058a282200dca1313ce0af451e40138b92003601981ef094e1884146803b009a09ec006823b286a004c00d85df003e084c011825508260f5c1ea8b4700421674163817c80470a343108217037a03c41d0838909ba499415193571c21007e019823b0bbe00ec1469435094e013413d81ef003e1e6401080230dda13b4a454023851a0c843bc83b307b6167200fc0330476177c00f825704aa00ec1469435012a129c026827b069e148c697401f806600ec1469435094e01340f78301042e06f4190806502424154278819d026d006e0098033001a08ec2ed80b10036084c02c801f04aa34ba00fc21304760a3410b801f074204a432e401f842608ec14681f5042e06f407891ff07420e241cf92650cba04ec35b927f089a08ba00dc0330026129c026801b003e0954134401f80360cd41a28013001a0134019803b037a205200dc01b0066003411d80130162176c01d828d286a129c026827b03de188400f825504ae538c01184390882018c01487790ed2479c37680c106124ae401592b30996194c26684dd03b621bc0a782b6805714fc9d68091034500a6188865c80470424149401f80660034009803b051a50d404a84a7009a09ec18081bd01e20d3c26e8065020203fc00f87691c22132c22e92f51a5d007e32e86b71a5d006e019828d001a08ec00a4013806600ec146800d286a025411d84a7009a09ec0f7862104ea004c26e80150172007c0149187069e006c0c780550046030410e835107420e7c1704029894e1e640ca80210dda13b4a1e40218c421da41c182a2803700ec1469435012a129c026827b03de18848c3834f031e015401180c1043a1bb40ee876906ad00568ff91c1042d004e00d8013006600ec253804d04f60344006923d051a09d41fb823b238600cc01d84a7012a50d426e85d5009a09ec8c3890b009a129c13d8033012a00eca1a918700ce13744d285d501a208c431084350d3221fc7db80151bd600aa00dc033001a08ec2ea801a803f0c843bc8718803700cc0f784a7009a09ec0068013003e09d411d89a50035007e01d828d286a01cc0af801f0642081493a81430702062409c401f82be00ec1469435043a0eec1d880230ef20e0410f818529c5006e0358013006600ec253804d051a003411d801b0572007c10280210052041421c806329ed008686383ad131d007e019800d04760a3400d8231222601ac009803b094e013413d80d1012a07bc3108629043a007c26e807b00c6024ca3f8b51010e11dc010826100ba0aa47d282e5201501ee02684a703c6019c92c890b086a46e434c40218662344a00dc06b002600cc006823b051a006c010806303c607941d6808880430814026803b094e1884a3f8b51020a00a410586850b21006e0358013006600ec253804d04f60344118828d035a0034a1a809503de087400f80bd00c6461ca3f8b5101260ef403d84e7010e194c0ed83e100363edc12c8449004102f6019803b001a0a3410e801f004601ac0098257094e013413d80d1286a08ec0f781e309ba02243bc87690dda02f4329933b098a242a05ec621275a089c09584ca81131974165829e80f71974342829e80d700cc009800d0476470202ec2731e5d00f665487ab1955006e6898cc919d232b41a9801b18dd00867bf90f51dce40fc7f584a10969004e019803b094e013413d828d001a50d404a801307ee227200acb451b6631d2009c033001a06f401d823b134a17541468219003e085c8ff8321094e013413d80d1046250d40f786210026197c33180d9267604943b483ad0dda131421f8687002a0174889401584da188c36a8f3a802700cc006828d01e20c0401d9435012a129c026827b08ba004c0af832c802700cc006823b0baa0a3410b84a70c42004c00a8653075a089c0f04015802611dc019800d037a00ec11d89a50baa0a3410b91ff094e013413d80d1046206b4314865d007a21fc34283e128fe10fc22084e7004200540878fb70c46234c79d403d934a17548ff81ad0466444c15c826307260b3416882db18bd004e019828d001a004a010c2d305c5005626e801529ba02146968d2b00f6334200accf319de14645a64013809a00cc01d84a704f60254a1a889c801b129c026827b006600ec14681ef0bf200f468b80d9002a00848dd85df001a0954019806b002634ba006c28d0c4246441a592b3003e0854493844d001a0e7c26e898880430054019803d051a345c010808904aa095c05e841281130054010808907ea02f61ea82ad1a5d02c6076833b068647e484940898066) (q (ReplayFast.packedGroup 6 0x233c463867b11da22fc30391d7087e115403a40b180321e940048093017200a415d801b0d4616cc3c180190012354c054848d0efa05b40608ef5062a02b62748d488053006c01480ad017200dc351848d08f21df40b68449103e2324453842501624fa2060c7a512661f3c0e983370e6e03d2056c029003600643d28009017200740498ee30d4616cc3c1847f1666127c0b68bdf00f2187c0f480ad103e4e7c464852f10c240ec290826a815b1104223952f21b900a6014801b0032002405680051d9d02b635186290f0602040d687a5051a011c05687a124622b5458b40ad99360a14056882510d902fe1fc8c9a81271e849678190805311fc00d86a30b66127c00c80090126105405f8029007a187c22480f3273e3f5429790b2805302fc049841500361a8c24f8783003200a403490ae8053127c04081cf03960a4430f8028817f006c35187830f4a002414680bf091a05b41fc80c0817f0a3400d86a30f0600643d28009000a02fc0b4832f0183326c03c8bde817f1a8c2d987a50baa021426e8d288127006404081b100361a8c31480d70f0600643d28009051a02e4246803d02da097c55283f91c321c2c2fb85f90c4a2f7c01986ed1fce130c04940b980361a8c2d987830f4a00242ea8097817a354c1f292310cca0baa00dc01b00124562039c153163646bc0394093967620ba00dc01b001202a47964087806e0194790401b8012006c00e90fa809f072c15282a10516101c17f80711cbe0934901804f25fa2b54091876901c1007600280188037002400d803d2221006e00c84930012006c0028ef1220a0074034401b801200148744019810e006478880870032006c87a809b1f390066043801b01261e0c24f80970d4a00641e4802b8c3e00ac72340198f4a02e46d480191ee502e617681a50031025e04980870036437c05c848d0f4a08d400c90ad1dce121420a8f7f093e1e0c3be816d079209dc04b861f2582149c29791b510c240fc0a2890d28ea110434095310dd23b6a05cc01b010e1e9411a8019215a3b9c86f8485082a024c24f90f30a52025e1e488368127021c00d8009078d021e00d8009012602e404380a90146025c73c40bd9aa65434678409788f2112404b93c2810f006c77680090036021c049809d1ef611fc246877d02da11249e188c9114e0604a2f80b1899a17b4a6a408780360d54043801b092602c435180b9006e02f405f80a900ca39fa05fc6a3092639dc0348f80817b028c05c8087006e006c05886a3092602740328ee88173006c3d2862901ae006405c8f6f015239d205cc01b0f4a18a406b80190146027476740b18012024e1c88f87011302a474340879f6e006e004801b007b1e943be933902da0a2c20393fd0e9247fc07a402b90d219f200dc7a5057608d4004840703964b3c00d8086805315cc560401b8516006c90b8a888047007404990f680370064004801b004600aca8685d5001202c409982b3005100ae2ea83248047006400d91c30012199405880230baa0c72014c2fb01120f2465f822b1981008e05882b305f602241e48cbf0f8a00f200dc0090516101c32e92110f3603d4383801a803300a401180190efa0064015802900120acc91889a50baa021c1c78009051a2dbc05c8cb704ba336a05cc01d05b243da02ac09d1f0100ae015921700a900ae01d865915d648dc8ff802a816f30240ed80b70f961ee46af40b783b6302467e87b119f102c600e830c81271a948ac402980120a2401d8029236d02460af813880530fec12a802929ea0be2014c3fb081a00a2044d14d0b52454a043c9a50baa076a041cbdb05fa2eb203dc8170b0e07dc77b400d801a2f6a015d28724ed00a612a8090803b1abc35191108033006403d82208033020c146865d0bf2002400c848d154a05b480f83f908e64c9c348844b00560fdc014801c80570a3432e80f50002456c04e8fb2803300641fb828d010600ec20192a30556524a00cc28d00f619742fc800900321cc4107824f07664df407a933d010d0066146808300f6002432e85f900320cd4159923b0056021c07a832f02be3edc12c8f3b165e43dc0a69100805705a408d895e8033020c01d8019017200aa00cc28d007619742fc923b292200649a0408381060a3456a804d04f5020e146865d0bf24fac0048083091a2a940b6901f00660fe423993270c4a15bc261869110aa0acc044840307ee074c4189345070e04f41dc408981ea021e12c911281070a3432e85f90bee2b54004808308e64c9c044840307ee4d14043803b01230aac966408980f600240418749051a19742fc932708e617dc56a872f134a175407a9113009a0d84043d1710bc6048a041c28d0cba17dc56a80090cc21184041840307ee4d141558a7d22e2048c3a094e2810701ec146866108c219742fc85f715aa002439789a50baa0bac889804d06c245c4a8d812280f70a3420391b680e71204063406d800a09e2035c44701a901a6224819280cf11e404140658892036a019c89f006500568dd801480c71f0c174405d826a551a02cc4810c7500ce0b7817a802712242c4400d8e562d7a004c009001a00cc004800d000a02dc0094055807647fc91b934906ee0192021c02928d500ce89d80cf1e1500ae9519340805300ec12b82070292538a00ec03b00d201b4951401180760d2419b824f1e66) (ReplayFast.packedGroup 6 0x99a006c00d0036007400f8023008600ac24f8783091a0a340148ee71daa1a9404140298c3e00a2015c043093e1e0c24685b7154a18640198029893e1e0c20a85b7090a00a4015903e8047007c00d800d05e2437a00fc01d0036003400387a5001216dc01187830bba007a019cd831d5600cc0cc8e94805314bc0bb8ad8803f12343d2828b07f21df49f59351005215a46ac87130f76018c6ab840124750076006801b000e1e942ed801d001200f402187830b6e01ec00f87a50bb6010c24f87830b6e1a948798ee700620544027826f00fe3a7c409404f9dce14a40a880991efe00240278feb00a6239c2c0858509ce05cc0bb903f02c60cbc2bc405391b61d72027c1510a52364c02c88d908b222fc023935d0b09010e004927121f500f62db87a521be449435283e70f0602f2014c7a5017a354c1f29231259e0bac4de82f6803b007400d800d001201ec0148023000a16dc24f84150c3e00f47878e7d0a5205e456c403d81323e7a011c009004500a63c180239e2e02640028fa2803b001c00680050229006e003800d212900663d285dc802300dc032400d801a001c00480ab0d5e124c2d980dd00222f94054801d1d95004615d80ae801b001c006801100321e940048ef11d761e0c0114019800a004400c800d000e006a011c5dd0b661e9400f401b8f4a16cc00490370f06006a00cc00d0b66001c3d280090bb6004400c803d000a008c0148ef080470024011907c807b001477140298f06007e6a980bd0f420f8c0db8bfc803316cc3d290370f06025a008c007001a00243518011000a3bc2008c6a3206d003600380090032004400f8005001a029c011c4930b66037400ec0670952014c3c184930b66007200fc019000e00140539070803b231c03a867b117e0a4430389b527c610fa008c019000e002435180108033001c00c88e9015d006e246800905160fe41284019800e029c7ed4011800a0036053907c800f006c8a88019000e02b400d80090032001c006862901ae00f43be8efb1b123c9c77584790d460a54008801d1e12110c07993c31d3223240198861051a4c9476c401d8f4a024c79386a30f9e0cdc06087370b8a04ca008c0471b121df4038826f04e20b541688aa515aa197476c862500da2c5c0218011184900360548007001200f400d80190f4a438c8858093003e05b435184950c3e105471290430efa11fc3d2801d00664d9c935826f051a11048e0806721624e7c00688c903d2049c9a9401d81e63fba003c01b0032001c00e8f11228e00248a981870f4a00a487a82732a521194988809120060dec58d91892799007600c800700360024011801d1e363c9c02794650ec23a62027c187088624cc784402982be061c203925a80473bec0548022800f006c00c8029223e451c82892ab228e120420a8f11006200248a98f110296013c87a82730c3e01fc40d881310124614442919d112a001ca8b932c809f3c4400491531ca639440e5804f052212fc86240298036002403d801d1e363abc4168efb1e4e16fc29686a30051017e065883f2a2e3c22014c4150c3e11249cf401d81520072011c00521c5007601184950052006c00e90ff00d2438a011c01b0032002401140298036006400486a300470014885401b8f4a006c3c1849f0052008c352805f016201e42468f1300121214046828d04e602fa058c05f003202b63d280091676228ca9f80c326fa0584413877d04b64edc27087130e121ddc1c580f480f302b420a801b004600a40588eab0a5e01e2058c0ad082a017c24680230052006c015c6a5093e1e0c3d28009052a09cc03c802b017e14bc1469030815b017c00d80230d4a00a424f8783003238d40568b3b2a7e0e14046830b04bd02b60148ef70052412400d80230a5e1a9424f8783011a0a341398a2900f1023685b8083852a00aa02fc05f004600a400d807b1e1e3bdc294841500f1017e00d80230052006440b805f082a020c0c3815f0d4a127c3c187a500120a5413980790056149c29490c302720a349be8c9a8107105405880798d4a127c30f82950105017e40b8029223a0ccc01480190036008c294805f222e1a9430f82951cba212a02fc4a900a61a943c1808c804700a405b8ee7016e00a400c801b004601e486f80b9090a43ac24687830f4a00243be816d00be149c2978571207e14aca9f937d0159017e875849f0f063974473801f00bd02e62548053091a00243be816d017240fc29b953f262e51d439c86e9047210fa05cc61f0efa12a40188485082a127c29793690172221c45290ad11da0a347ad870b0c92181c2208436816f002401e807980520074773802900f20074879801b019e437a058d2ab0a5e413a041c8bb23ad01e601182350052006c3c1801900a612a403c8329010643ca046c61f121d01e625480530f061e9400488b527461e8403c82231e1e020e30f8529121d01e6206828b011a326c1ba8079016e51a404140238162002401e80228173121420a94a3106d02c601480190162001477340b1803202e405880290036001487980cfa1d63a7c063c8a5133d02e60148f130162006401480b900350316a8b883e817301ec9e78415046a127c00480232292072c0278529052220dc22b40b1a24200a605884790052006c35187830892207c46788ed093e07f203ac4a900a61a8c2d9849f0f06)))) (q (q (ReplayFast.packedGroup 6 0x4c00391e3006a004c0039331002200243d2807b00a204c402a80531dc63ba4778831b082a1a8c07980670c3e3a44464939902ba3a9a02ac051006a004c0039331002200240298ee31dd23b3c778831b006e1a8c032405380a200d400980072662004400480530d460e8a029c013006a001c9988fb70022004c01a800700a24cc4004805500d212541d14051a1ee004601a80090026001c998805100220acc2e786af014602242e28295196d00460098051006a001c998800900f6014c00880591b3a12543578415014639fc2df844901e6187c737939f02ba14b4738405981520142008c053092a1abc99885750152028c0fc8e75002239fa029d33101460222028c013006a001c99882648083125c2498e80806b00d48728027806a3bb453b8041004d00d601a8efd004e29dc0e180358152009e01390f6805f22b42cf863e805b00b45b8402787ba448453b8f9e804322c42198d231075004e013801326620ac40108eed004e004c99880410043004c0178009004e4cc405480a31f6e0c6c74386a7004243e401a806523c63f0a017c01326623e140178eed00264cc4013809d1f6e1124141402f804e004c99882b1005e009c00993310152010c7e1402f80264cc47c2802700264cc41588545005e137401386ad00264cc42e880a31f6e30a42dc8d28805f009c009933100420ac2016c4d1099e3fda013d0f7004e3c4a010c5d108160082014c18b02be0782013c0132662022a010c11b004d006e01a80648027008477680211dfa00b401080130012006c014802f00863ca2017cf2f005e3cb43538045989e3a6a014c82d008a3ca47938f1b00521a9c027c1fb00c90116416804524d600a4225837d1e464e2403280371dc101162248dbd09ba3cb43538c4f1a123a5c22580652712009200dc021005a004c004882d0036013c097844908f216b402288c9114e387c87c87710ba605acaa086151e95011625e86a70089013e010802d025e004c010802d001211240228fc308f21a9ca028e9f118d01160518e86805b3c4c010c021005a010c8894021808a008400980090152444c01490e50063442412385ad0062061c880904511be3fc2018c47f048e00c404293e9092622ac8d688a5082a24cc88085290eba054c4428ff307e63fa2022c021008200b6054802180260024182802d2226437c87d90f50042010c8794021899e169401084412a6249ac2548feb2a52031481f402da2a200b4021915a80671104a978b2e805f174c3b88bb3008e01c401c811b24d64a640b591db025a112c6b28f4b03be0ffc20784a902b225244b5402da242004c182915b001200a4016938908962cbc01982d505b2102c676402d806609f422b4029808e01c401c811b24d64a64096844b279e12a49858933162e08b40c683ef13a61a74a3480eb00521b4c8b8843e8043517c74f88a4803712b478c40138026443c0098021003600b406980ae805b01f400dc01b0042004c8898eed008611f4016802f008a000c4999389030e3f9c0b98d9f227240ea022c09d08fa124c7db8f811e76105429485a702a6135403985590c5e4dd2017c04d10461104017803f80064392017c09d16e900b604e802f005a000c8708fe701920182016c09d1f6e01447c0802d1e7500be2058e0302e63ffc7db8051141a3e02013c16903c9008600990f6803f116423281b28027007c2de8021003e004c05580a900ee010c7814021803e006c009912700423e34013807d1ded009e21d8ef705023bdc2e9816d0816476c0f08ff702e6061c89c9048804302047db801f811e007c00180af003e006c0098003056205b40d686ad092615142e98de30816009c266872b015216b42248067189e2f3467888cb02b6230c420832b0a49007e00e80030042010c009c013003e44c2011c0ab0bf9007e00f8013014606ea00fc01322ad00760018d2e8027004c356801d0876006c00f80a91df23bd420b85290926111c5f9401f80261ab400d80030152014a009c01d0876006c00f8003002639f47878f0509420114222861d00b5004e00f8003003a006c028807d01363e6c01780c7013612644588023275e1524009402f8006026c7cd80510502013c063803f0932000c4588023275e10c200fc01d0876006c77b911d224e445c14085291f6e01f400f90b7005e19e44098b1b293e3fdc0a590490816061c701401fa22e0a0471a805d224a17ac4098b1b1ffe3fda00ec01b003a1ab4054801f0006014e0728fc2803f02a405580770d5a3edc9c48ed104fe17fca11828f1921007600d804d003e007489080031a5e3c4c027c09b1ee63e6c2f780b310464504220823f0906027c0f3814b01fa3d3a00fc04d009e000c6978f1300270a0404d8f9b003e133c2d2882302ba11040098f4e809f3bdc7db938900f9010e2e9816d0816009c42b8de2807b4bfc1da4029924a00a407740278ba61dd40134033a2920184802402b83120e040484029a3a2039a011c4e91f2d007e79f80611f35007613f82811da9006e884915101463eb4001912c80332df431588bc801b006400680070036424c78880a521e9006e00c800d0036029c0558eea8037001c00c800d1d8a02a483b4019801a006c00c8f11013200147ce4019801a006c00c80a70037001c0068ec5212602740028f66803302840028e80801b0074003800d0032) (ReplayFast.packedGroup 6 0x3478e8efd0822006c76f8f27006e14a405a813f003d006e77e84491e3a01ec22b8031114a006a00cc007002e1a6c021800c802f001c0048f2d1dfa008422b86a3082a000c03d84971e3a112400d8f2f0c3e229420885d1110a14b40148eb08027005c763849700323bf400e801300f6112425e88c9118e229c792801b1d3e3b5a00dc0370045006600380091e5a3bf423c849708923c9400c8f2f0f06207c467861f0536245200cc00700061aec021401780323b1c02684a504f6125c0038003004201ec77e8449080e005c5d8801b006e108c45488cb097a168c02986bb1c621dcc0e28b4280373b5c00d8e8e8047108c2678f1c8043478c00340198032037200ec0070012021c76f4019800e000c24b844b204a3bf423c91e3007213745d88d090d76014c03388c9114e387c0128422800f001c00c8a77003a0aec0018022803b0074053801d003229dc00384a2803b007400c8a7711d2001c795401d800e000c83d4019800e3bfc05480071dfe02740d44007800e006400e807d000e006453b88e8803b01bc0014019803202a40034019800e029c00c801d20e200147af401d8032000c0028f9080330274003cefd14ee013c77e8a77046a0c3c77e800714ee0ad2003c01904aa00ec003869b0d3e3cb46c892a5109a00bc22540078032095400e8efd14ee001c23e8e83006a01ac74d82a71e15006677e8a77000e0104224801d0042115c00c8f1c8043007477e8a77000e0104010869b008e3a0c05080431d8d0086224847d0b5a12f446488a710ce115a00ec0071e49003e0019078800f001c0138007001e02ac872400f8006421a003c0211dfa003c01e84a5009a09ec00b8bb1003a0aec11a800508fa11240038255053a04448d992770d3604642a5831b0b7212f446488a728063a6a003cefd0892003c01e84a5009a09ec00b8bb1003a1054002847d281a012445688a5115622a42cf91ad1196151c796805100a6011c25e8451092e001c2ab403d9dfa003c01e404990ce500c747403d8892101c0d682bb046a112c01c8bb109ba339c01e803b04aa0a741438111100a46540058c2b0092085419085fb009645f436d854a80970d6c01d81f50bce1af468382250f4a09048fd8326807b50342ff803c807300e408d8169002e382c074403d976200f200ec00f1e39005e15d82350072005a007c00f0096007475e80af0156034a025c00f0043001415a400f8006173c15d823500420134252827b001e38b4203947702da046408f918703c224d42a5860d00ae08f4276859503e203dc34c402f809a0aec11a803b04aa49dc8ec91c4801f000c010804d094a09ec00782bb046a173c017825524ee46cc203816d1212044414381e10d7a14446f188c1012900be001800f0b9e115c7968efd1d36112424780f304de3cbca3b816d00b10086001802104aa00ec15d82350b9e4d046c8804b22da51dc0b68909023e14440f04021835a151406e9331005e1a6c34f86a909723cb402a8ef91cfe3c1c76b8f2310ce1744010405580060154023402180422292017c45708fa2ed477e9025005d01666f187752609005e2038e0302d2046c0ca801721a9014635c8407035e07cc028876f1859015635c804280a3014420381af0ba2080a00bc01711a1014e2dc821a80a31ae420887910ba207aa023c6a91e5d00662948018803f0a2c00f87730d760334718404580120a2c17a40198b72133c23c8415006e17bc00c8064807f187c14d8052805f00bc433403d89ba3412018ce9f1e49003634d800d1e5d007e97f832f0ee60eda009c5ad136100461218f2e800f1d4c3ab80ba8007000c872803f0012007c9988003000e1a6c0088013271200f402880310089004e008803f0012007c9988003089649ac00980311dd9004e0038013007e002400f8055007901161008eea807f000c01f801f8022000c1b24011a1ee000e0038011003e000c02280471afa017400980550d81011e0548003224101166ce800380220114001848d0012007c9c480470076001c08980132682174c3b8824f089653b4935806d08ca35942b481d503924edc50087fb03724b92022c059008a070a02ccf13008b004400f804500060024003801300ab12343b885d302260a348f19467036650bc97f85350a6649943fd872328d5014e8eb91dd103d007e008801f1b3a00f600380130eea102c6f1816d0ba6044c99891db03ca4edc08f949b161e4cbc01e87fa803f00440038013003e013e02281c31e25007e3ba840b1bc6007c0b685d3008e000ca948b1703ca359458785350c350116054808a806b313c79240339e52313c7504011802200d477e401180664cc400880070d36000c004804f00a60144022405380664cc4008804f000e1a6c02980458152011478d40539ffe00ca027c033000600249988011000e1a6c01a882d009e4e24254952900a2014c74c89b100be3aba029cc4f004a0192028c04709522c5c985925726cd013e0199331000600240088035105a001c34d844b24d60114027403581520042019c011014602a4741402da3122c6a009c6c700121b12008d12104ca3c4c1398033000600449c4844b24d61374016828d18d5004601980030012004c016864328be22b440482951c8e0044a09403380060024019401380060024935936708964c2c11687ce80234d3c7ec4007806a)) (q (ReplayFast.packedGroup 4 0x6c001899a80370aec11a801b003a096c9db80130516096c3be81670a6e101ca3a802b27fa24d438b8045066e47a200ec007002e004a00dc4570036004c145877d091a101c0b693fd076e1e2483781dd023e2c3c8fb8db08037001c00b90871fa24294269882f0935005e00a806f002d000600091588033000480240178002455a00ac0012241004e00090948023000489d400f80023e7a006c00121ed002e0009148800f3c4c000c0010152000405580010576000c7634001800e029c776800d0002002a006c005000e00040538e78800f003c0008007001711248304007800a3e44000c09d0002001c0048f2c8003028404e8081061e004c0008efd1d8e001c224828904aa002c9d580111192229c9818e9a8003020418780130002005402680170036006476380070026013400b800d089211e44038033007e083200dcec31e46201c0798e96803300847634017802646cc003828904aa020400486bb05f20bfc1fe80de802b004c000804d000e028c01d862901ae002475e8d7d1dc63be4403927704aa0a248d9848d0232008477d85ad00160054781829d080e05b43be92cf076e295414f878907b20744a63815706163962005c6bb27410006009800701020c3c12a8289089600040054013814202740098ec7002e006400380030012) (q (ReplayFast.packedGroup 2 0x1c00b800b8022004a000c00b0001004604c80068017001c04c8013010206b4003800b002a000c008804d100a11040ff40118022000a005c0130006001c00e800a8023004417380148017006c00384570016006413b802d2581006e009801b0006001c00ec01d0882208c026909a803b07fc00a401b800e) (ReplayFast.packedGroup 1 0x80070025000600180050001001e0038001000a02940064001801e0004004800b0006)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok36062 : (runProg 6 (evenMask 217) (s36062,get4 s36062 0) p36062).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012556.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H3_R1_H1_R1_H2_R1_H2_R1_H4_R1_H1_R1.H1 := by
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
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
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
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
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
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z259 := (m.upC 5 0 [7, 1, 21] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z306 := (m.upC 6 0 [7, 2, 22] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z355 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z361 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z362 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z367 := (m.upC 7 0 [5, 15, 23] (by decide))
  have Z368 := (m.upC 7 0 [5, 15, 39] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z373 := (m.upC 7 0 [15, 23, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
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
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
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
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z578 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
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
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z726 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z728 := (m.upC 14 0 [15, 12, 46] (by decide))
  have Z733 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z737 := (m.upC 14 0 [12, 10, 46] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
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
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z842 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z859 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z878 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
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
  have Z956 := (m.upC 18 0 [26, 2, 50] (by decide))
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
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1012 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1032 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1047 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1051 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1057 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1060 := (m.upC 20 0 [16, 28, 52] (by decide))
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
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1132 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1136 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1152 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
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
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1202 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1204 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1205 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1207 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1208 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1211 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1213 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1214 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1217 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1220 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1221 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1231 := (m.upC 23 1 [22, 21, 55] (by decide))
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
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1331 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1332 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1346 := (m.upC 25 1 [27, 29, 57] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1352 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1360 := (m.pinC 26 0 (by decide))
  have Z1361 := (m.pinC 26 1 (by decide))
  have Z1363 := (m.upC 26 0 [27, 30] (by decide))
  have Z1364 := (m.upC 26 0 [27, 18] (by decide))
  have Z1365 := (m.upC 26 0 [27, 10] (by decide))
  have Z1372 := (m.upC 26 0 [30, 10] (by decide))
  have Z1374 := (m.upC 26 0 [18, 10] (by decide))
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
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1477 := (m.upC 28 1 [29, 30, 60] (by decide))
  have Z1483 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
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
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1570 := (m.upC 30 0 [26, 22, 14] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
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
  have Z1626 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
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
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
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
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1829 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1875 := (m.upC 36 0 [37, 44] (by decide))
  have Z1876 := (m.upC 36 0 [37, 52] (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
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
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1914 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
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
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2027 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2032 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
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
  have Z2175 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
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
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2245 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2247 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2249 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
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
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2350 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2355 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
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
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2402 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2403 := (m.lowC 46 0 [47, 44, 42, 38, 62] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2407 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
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
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2585 := (m.upC 49 1 [53, 57, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2734 := (m.upC 52 1 [53, 60, 36] (by decide))
  have Z2740 := (m.upC 52 1 [54, 60, 36] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [52, 55, 49] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2827 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2831 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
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
  have Z2859 := (m.sepC 55 (by decide))
  have Z2861 := (m.upC 55 0 [54, 53, 63] (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2867 := (m.upC 55 0 [54, 63, 39] (by decide))
  have Z2868 := (m.upC 55 0 [54, 63, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2873 := (m.upC 55 0 [53, 63, 39] (by decide))
  have Z2874 := (m.upC 55 0 [53, 63, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2879 := (m.upC 55 0 [63, 39, 23] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2915 := (m.upC 56 0 [57, 60] (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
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
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3142 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3160 := (m.upC 61 0 [60, 63, 53] (by decide))
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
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
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3240 := (m.upC 62 1 [63, 60, 46] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3253 := (m.upC 62 1 [60, 46, 30] (by decide))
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
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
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
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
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
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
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
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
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
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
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
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3951 := (m.poolC true [49] [4, 32] 1 0 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4054 := (m.poolC true [11, 14] [4] 1 0 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4060 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4064 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4068 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4072 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4076 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4088 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4094 := (m.poolC true [11, 47] [4] 1 0 (by decide))
  have Z4096 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 49] [4] 1 0 (by decide))
  have Z4100 := (m.poolC true [11, 49] [32] 0 1 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4112 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4114 := (m.poolC true [11, 61] [4] 1 0 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4122 := (m.poolC true [13, 14] [4] 1 0 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 19] [4] 1 0 (by decide))
  have Z4128 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 21] [4] 1 0 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4134 := (m.poolC true [13, 22] [4] 1 0 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4140 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4144 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4146 := (m.poolC true [13, 31] [4] 1 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4154 := (m.poolC true [13, 41] [4] 1 0 (by decide))
  have Z4156 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4160 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4162 := (m.poolC true [13, 47] [4] 1 0 (by decide))
  have Z4164 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4166 := (m.poolC true [13, 49] [4] 1 0 (by decide))
  have Z4168 := (m.poolC true [13, 49] [32] 0 1 (by decide))
  have Z4172 := (m.poolC true [13, 50] [32] 0 1 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4178 := (m.poolC true [13, 59] [4] 1 0 (by decide))
  have Z4180 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4182 := (m.poolC true [13, 61] [4] 1 0 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [14, 21] [4] 1 0 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4198 := (m.poolC true [14, 22] [4] 1 0 (by decide))
  have Z4200 := (m.poolC true [14, 22] [32] 0 1 (by decide))
  have Z4202 := (m.poolC true [14, 25] [4] 1 0 (by decide))
  have Z4204 := (m.poolC true [14, 25] [32] 0 1 (by decide))
  have Z4206 := (m.poolC true [14, 28] [4] 1 0 (by decide))
  have Z4208 := (m.poolC true [14, 28] [32] 0 1 (by decide))
  have Z4210 := (m.poolC true [14, 31] [4] 1 0 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4220 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4222 := (m.poolC true [14, 42] [4] 1 0 (by decide))
  have Z4224 := (m.poolC true [14, 42] [32] 0 1 (by decide))
  have Z4226 := (m.poolC true [14, 47] [4] 1 0 (by decide))
  have Z4228 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4230 := (m.poolC true [14, 49] [4] 1 0 (by decide))
  have Z4232 := (m.poolC true [14, 49] [32] 0 1 (by decide))
  have Z4236 := (m.poolC true [14, 50] [32] 0 1 (by decide))
  have Z4238 := (m.poolC true [14, 55] [4] 1 0 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4242 := (m.poolC true [14, 59] [4] 1 0 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4246 := (m.poolC true [14, 61] [4] 1 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4250 := (m.poolC true [14, 62] [4] 1 0 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [19, 21] [4] 1 0 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4258 := (m.poolC true [19, 22] [4] 1 0 (by decide))
  have Z4260 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4264 := (m.poolC true [19, 25] [32] 0 1 (by decide))
  have Z4268 := (m.poolC true [19, 28] [32] 0 1 (by decide))
  have Z4270 := (m.poolC true [19, 31] [4] 1 0 (by decide))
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
  have Z4298 := (m.poolC true [19, 55] [4] 1 0 (by decide))
  have Z4300 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4302 := (m.poolC true [19, 59] [4] 1 0 (by decide))
  have Z4304 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4314 := (m.poolC true [21, 22] [4] 1 0 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [21, 25] [4] 1 0 (by decide))
  have Z4320 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4324 := (m.poolC true [21, 28] [32] 0 1 (by decide))
  have Z4326 := (m.poolC true [21, 31] [4] 1 0 (by decide))
  have Z4328 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4334 := (m.poolC true [21, 41] [4] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4342 := (m.poolC true [21, 47] [4] 1 0 (by decide))
  have Z4344 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4346 := (m.poolC true [21, 49] [4] 1 0 (by decide))
  have Z4348 := (m.poolC true [21, 49] [32] 0 1 (by decide))
  have Z4352 := (m.poolC true [21, 50] [32] 0 1 (by decide))
  have Z4354 := (m.poolC true [21, 55] [4] 1 0 (by decide))
  have Z4355 := (m.poolC true [21, 55] [32] 0 0 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4358 := (m.poolC true [21, 59] [4] 1 0 (by decide))
  have Z4360 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [21, 61] [4] 1 0 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4372 := (m.poolC true [22, 25] [32] 0 1 (by decide))
  have Z4374 := (m.poolC true [22, 28] [4] 1 0 (by decide))
  have Z4376 := (m.poolC true [22, 28] [32] 0 1 (by decide))
  have Z4378 := (m.poolC true [22, 31] [4] 1 0 (by decide))
  have Z4380 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4388 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4392 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4394 := (m.poolC true [22, 47] [4] 1 0 (by decide))
  have Z4396 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4398 := (m.poolC true [22, 49] [4] 1 0 (by decide))
  have Z4400 := (m.poolC true [22, 49] [32] 0 1 (by decide))
  have Z4404 := (m.poolC true [22, 50] [32] 0 1 (by decide))
  have Z4406 := (m.poolC true [22, 55] [4] 1 0 (by decide))
  have Z4408 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4410 := (m.poolC true [22, 59] [4] 1 0 (by decide))
  have Z4412 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4414 := (m.poolC true [22, 61] [4] 1 0 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4420 := (m.poolC true [22, 62] [32] 0 1 (by decide))
  have Z4424 := (m.poolC true [25, 28] [32] 0 1 (by decide))
  have Z4428 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4432 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4436 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4440 := (m.poolC true [25, 42] [32] 0 1 (by decide))
  have Z4442 := (m.poolC true [25, 47] [4] 1 0 (by decide))
  have Z4444 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4446 := (m.poolC true [25, 49] [4] 1 0 (by decide))
  have Z4448 := (m.poolC true [25, 49] [32] 0 1 (by decide))
  have Z4452 := (m.poolC true [25, 50] [32] 0 1 (by decide))
  have Z4456 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4460 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4462 := (m.poolC true [25, 61] [4] 1 0 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [28, 31] [4] 1 0 (by decide))
  have Z4472 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4480 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4484 := (m.poolC true [28, 42] [32] 0 1 (by decide))
  have Z4486 := (m.poolC true [28, 47] [4] 1 0 (by decide))
  have Z4488 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4490 := (m.poolC true [28, 49] [4] 1 0 (by decide))
  have Z4492 := (m.poolC true [28, 49] [32] 0 1 (by decide))
  have Z4496 := (m.poolC true [28, 50] [32] 0 1 (by decide))
  have Z4500 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4502 := (m.poolC true [28, 59] [4] 1 0 (by decide))
  have Z4504 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4506 := (m.poolC true [28, 61] [4] 1 0 (by decide))
  have Z4508 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [28, 62] [32] 0 1 (by decide))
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
  have Z4556 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4560 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4564 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4566 := (m.poolC true [35, 49] [4] 1 0 (by decide))
  have Z4568 := (m.poolC true [35, 49] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [35, 50] [32] 0 1 (by decide))
  have Z4576 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4580 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4594 := (m.poolC true [41, 47] [4] 1 0 (by decide))
  have Z4596 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4598 := (m.poolC true [41, 49] [4] 1 0 (by decide))
  have Z4600 := (m.poolC true [41, 49] [32] 0 1 (by decide))
  have Z4602 := (m.poolC true [41, 50] [4] 1 0 (by decide))
  have Z4604 := (m.poolC true [41, 50] [32] 0 1 (by decide))
  have Z4608 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4612 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4614 := (m.poolC true [41, 61] [4] 1 0 (by decide))
  have Z4616 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4622 := (m.poolC true [42, 47] [4] 1 0 (by decide))
  have Z4624 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4626 := (m.poolC true [42, 49] [4] 1 0 (by decide))
  have Z4628 := (m.poolC true [42, 49] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4646 := (m.poolC true [42, 62] [4] 1 0 (by decide))
  have Z4648 := (m.poolC true [42, 62] [32] 0 1 (by decide))
  have Z4650 := (m.poolC true [47, 49] [4] 1 0 (by decide))
  have Z4652 := (m.poolC true [47, 49] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [47, 50] [32] 0 1 (by decide))
  have Z4658 := (m.poolC true [47, 55] [4] 1 0 (by decide))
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
  have Z4696 := (m.poolC true [50, 55] [32] 0 1 (by decide))
  have Z4700 := (m.poolC true [50, 59] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [50, 61] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [50, 62] [32] 0 1 (by decide))
  have Z4710 := (m.poolC true [55, 59] [4] 1 0 (by decide))
  have Z4712 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4714 := (m.poolC true [55, 61] [4] 1 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4719 := (m.poolC true [55, 62] [32] 0 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4722 := (m.poolC true [59, 61] [4] 1 0 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4726 := (m.poolC true [59, 62] [4] 1 0 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4730 := (m.poolC true [61, 62] [4] 1 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4956 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 49] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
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
  have Z5095 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 49, 61] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 50, 61] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 41, 49] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 50, 61] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 28] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [19, 22, 49] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 41, 50] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 50, 61] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 49] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 50, 61] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 50, 61] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [28, 50, 61] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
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
  have Z5755 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [35, 42, 50] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [41, 49, 61] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [41, 50, 61] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 61] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 59, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z6030 := (m.poolC false [5, 6] [24] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 6] [58] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 9] [24] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 9] [58] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 12] [58] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 15] [24] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 15] [58] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [24] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [58] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 23] [24] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 23] [58] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [24] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [58] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 34] [58] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 39] [24] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 39] [58] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 45] [24] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 45] [58] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 46] [58] 0 1 (by decide))
  have Z6085 := (m.poolC false [5, 51] [24] 0 0 (by decide))
  have Z6086 := (m.poolC false [5, 51] [24] 1 0 (by decide))
  have Z6087 := (m.poolC false [5, 51] [58] 0 0 (by decide))
  have Z6088 := (m.poolC false [5, 51] [58] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 53] [24] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 53] [58] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 54] [24] 1 0 (by decide))
  have Z6096 := (m.poolC false [5, 54] [58] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 63] [58] 0 1 (by decide))
  have Z6102 := (m.poolC false [6, 9] [24] 1 0 (by decide))
  have Z6110 := (m.poolC false [6, 15] [24] 1 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [24] 1 0 (by decide))
  have Z6122 := (m.poolC false [6, 23] [24] 1 0 (by decide))
  have Z6124 := (m.poolC false [6, 23] [58] 0 1 (by decide))
  have Z6130 := (m.poolC false [6, 33] [24] 1 0 (by decide))
  have Z6138 := (m.poolC false [6, 39] [24] 1 0 (by decide))
  have Z6140 := (m.poolC false [6, 39] [58] 0 1 (by decide))
  have Z6146 := (m.poolC false [6, 45] [24] 1 0 (by decide))
  have Z6152 := (m.poolC false [6, 46] [58] 0 1 (by decide))
  have Z6154 := (m.poolC false [6, 51] [24] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 51] [58] 0 1 (by decide))
  have Z6158 := (m.poolC false [6, 53] [24] 1 0 (by decide))
  have Z6176 := (m.poolC false [9, 15] [58] 0 1 (by decide))
  have Z6178 := (m.poolC false [9, 17] [24] 1 0 (by decide))
  have Z6180 := (m.poolC false [9, 17] [58] 0 1 (by decide))
  have Z6186 := (m.poolC false [9, 23] [24] 1 0 (by decide))
  have Z6188 := (m.poolC false [9, 23] [58] 0 1 (by decide))
  have Z6194 := (m.poolC false [9, 33] [24] 1 0 (by decide))
  have Z6196 := (m.poolC false [9, 33] [58] 0 1 (by decide))
  have Z6202 := (m.poolC false [9, 39] [24] 1 0 (by decide))
  have Z6204 := (m.poolC false [9, 39] [58] 0 1 (by decide))
  have Z6210 := (m.poolC false [9, 45] [24] 1 0 (by decide))
  have Z6212 := (m.poolC false [9, 45] [58] 0 1 (by decide))
  have Z6218 := (m.poolC false [9, 51] [24] 1 0 (by decide))
  have Z6220 := (m.poolC false [9, 51] [58] 0 1 (by decide))
  have Z6222 := (m.poolC false [9, 53] [24] 1 0 (by decide))
  have Z6224 := (m.poolC false [9, 53] [58] 0 1 (by decide))
  have Z6238 := (m.poolC false [12, 17] [24] 1 0 (by decide))
  have Z6240 := (m.poolC false [12, 17] [58] 0 1 (by decide))
  have Z6246 := (m.poolC false [12, 23] [24] 1 0 (by decide))
  have Z6248 := (m.poolC false [12, 23] [58] 0 1 (by decide))
  have Z6254 := (m.poolC false [12, 33] [24] 1 0 (by decide))
  have Z6256 := (m.poolC false [12, 33] [58] 0 1 (by decide))
  have Z6262 := (m.poolC false [12, 39] [24] 1 0 (by decide))
  have Z6263 := (m.poolC false [12, 39] [58] 0 0 (by decide))
  have Z6264 := (m.poolC false [12, 39] [58] 0 1 (by decide))
  have Z6276 := (m.poolC false [12, 46] [58] 0 1 (by decide))
  have Z6278 := (m.poolC false [12, 51] [24] 1 0 (by decide))
  have Z6280 := (m.poolC false [12, 51] [58] 0 1 (by decide))
  have Z6302 := (m.poolC false [15, 23] [24] 1 0 (by decide))
  have Z6304 := (m.poolC false [15, 23] [58] 0 1 (by decide))
  have Z6310 := (m.poolC false [15, 33] [24] 1 0 (by decide))
  have Z6312 := (m.poolC false [15, 33] [58] 0 1 (by decide))
  have Z6318 := (m.poolC false [15, 39] [24] 1 0 (by decide))
  have Z6328 := (m.poolC false [15, 45] [58] 0 1 (by decide))
  have Z6332 := (m.poolC false [15, 46] [58] 0 1 (by decide))
  have Z6334 := (m.poolC false [15, 51] [24] 1 0 (by decide))
  have Z6336 := (m.poolC false [15, 51] [58] 0 1 (by decide))
  have Z6339 := (m.poolC false [15, 53] [58] 0 0 (by decide))
  have Z6340 := (m.poolC false [15, 53] [58] 0 1 (by decide))
  have Z6354 := (m.poolC false [17, 23] [24] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 33] [24] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 33] [58] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 39] [24] 1 0 (by decide))
  have Z6372 := (m.poolC false [17, 39] [58] 0 1 (by decide))
  have Z6378 := (m.poolC false [17, 45] [24] 1 0 (by decide))
  have Z6384 := (m.poolC false [17, 46] [58] 0 1 (by decide))
  have Z6386 := (m.poolC false [17, 51] [24] 1 0 (by decide))
  have Z6388 := (m.poolC false [17, 51] [58] 0 1 (by decide))
  have Z6390 := (m.poolC false [17, 53] [24] 1 0 (by decide))
  have Z6454 := (m.poolC false [23, 33] [24] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 33] [58] 0 1 (by decide))
  have Z6462 := (m.poolC false [23, 39] [24] 1 0 (by decide))
  have Z6464 := (m.poolC false [23, 39] [58] 0 1 (by decide))
  have Z6470 := (m.poolC false [23, 45] [24] 1 0 (by decide))
  have Z6472 := (m.poolC false [23, 45] [58] 0 1 (by decide))
  have Z6474 := (m.poolC false [23, 46] [24] 1 0 (by decide))
  have Z6476 := (m.poolC false [23, 46] [58] 0 1 (by decide))
  have Z6480 := (m.poolC false [23, 51] [58] 0 1 (by decide))
  have Z6482 := (m.poolC false [23, 53] [24] 1 0 (by decide))
  have Z6484 := (m.poolC false [23, 53] [58] 0 1 (by decide))
  have Z6486 := (m.poolC false [23, 54] [24] 1 0 (by decide))
  have Z6488 := (m.poolC false [23, 54] [58] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [24] 1 0 (by decide))
  have Z6538 := (m.poolC false [33, 39] [24] 1 0 (by decide))
  have Z6540 := (m.poolC false [33, 39] [58] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 45] [24] 1 0 (by decide))
  have Z6550 := (m.poolC false [33, 46] [24] 1 0 (by decide))
  have Z6552 := (m.poolC false [33, 46] [58] 0 1 (by decide))
  have Z6554 := (m.poolC false [33, 51] [24] 1 0 (by decide))
  have Z6556 := (m.poolC false [33, 51] [58] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 53] [24] 1 0 (by decide))
  have Z6560 := (m.poolC false [33, 53] [58] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 54] [58] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 39] [24] 1 0 (by decide))
  have Z6586 := (m.poolC false [34, 51] [24] 1 0 (by decide))
  have Z6588 := (m.poolC false [34, 51] [58] 0 1 (by decide))
  have Z6606 := (m.poolC false [39, 45] [24] 1 0 (by decide))
  have Z6608 := (m.poolC false [39, 45] [58] 0 1 (by decide))
  have Z6610 := (m.poolC false [39, 46] [24] 1 0 (by decide))
  have Z6612 := (m.poolC false [39, 46] [58] 0 1 (by decide))
  have Z6613 := (m.poolC false [39, 51] [24] 0 0 (by decide))
  have Z6614 := (m.poolC false [39, 51] [24] 1 0 (by decide))
  have Z6615 := (m.poolC false [39, 51] [58] 0 0 (by decide))
  have Z6616 := (m.poolC false [39, 51] [58] 0 1 (by decide))
  have Z6618 := (m.poolC false [39, 53] [24] 1 0 (by decide))
  have Z6624 := (m.poolC false [39, 54] [58] 0 1 (by decide))
  have Z6664 := (m.poolC false [45, 53] [58] 0 1 (by decide))
  have Z6668 := (m.poolC false [45, 54] [58] 0 1 (by decide))
  have Z6674 := (m.poolC false [46, 51] [24] 1 0 (by decide))
  have Z6676 := (m.poolC false [46, 51] [58] 0 1 (by decide))
  have Z6693 := (m.poolC false [51, 54] [24] 0 0 (by decide))
  have Z6694 := (m.poolC false [51, 54] [24] 1 0 (by decide))
  have Z6696 := (m.poolC false [51, 54] [58] 0 1 (by decide))
  have Z6884 := (m.poolC false [5, 6, 9] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 12] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 33] [] 0 0 (by decide))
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
  have Z6907 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 12, 53] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 63] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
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
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 46] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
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
  have Z7007 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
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
  have Z7029 := (m.poolC false [5, 46, 54] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 46, 63] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 53, 54] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [6, 9, 12] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [6, 9, 23] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [6, 9, 33] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [6, 9, 39] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [6, 9, 45] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [6, 9, 51] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [6, 9, 53] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 12, 15] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 12, 23] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 12, 39] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 12, 45] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 12, 51] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 12, 53] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 12, 54] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 12, 63] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 15, 34] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [6, 15, 46] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 15, 53] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 45] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 23, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 45] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 23, 53] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 23, 54] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 45] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 33, 53] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 39] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 39, 45] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 39, 46] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 39, 53] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 45, 46] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 45, 51] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 45, 63] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [6, 46, 51] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [6, 51, 54] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [6, 53, 54] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 12, 45] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [9, 12, 53] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 12, 63] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 15, 45] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [9, 17, 46] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [9, 17, 54] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 23, 46] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [9, 23, 54] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 45, 46] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 45, 53] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 45, 63] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [9, 46, 63] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [9, 53, 54] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 53, 63] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 53] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [12, 15, 63] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [12, 17, 39] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [12, 17, 46] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [12, 17, 51] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [12, 17, 53] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [12, 17, 54] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 23, 33] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 23, 34] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 23, 45] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 23, 46] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 23, 51] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [12, 23, 54] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 33, 39] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 33, 45] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [12, 39, 45] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [12, 39, 53] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [12, 39, 63] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 45, 46] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 45, 51] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 46, 54] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 51, 53] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [12, 53, 54] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [12, 53, 63] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 45] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 33, 45] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 33, 54] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 45, 51] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 45, 53] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 45, 63] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 46, 63] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 53, 54] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 46] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 39, 46] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 45, 54] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 46, 51] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 33, 46] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 33, 54] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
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
  have Z7683 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 45, 63] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 46, 63] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 53, 54] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 45, 46] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [39, 45, 51] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [39, 45, 53] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [39, 45, 54] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 45, 63] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 46, 54] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 46, 63] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [45, 46, 63] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [45, 51, 63] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [45, 53, 54] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [46, 53, 54] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [46, 53, 63] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [51, 54, 63] [] 0 0 (by decide))
  intro h8 h21 h30 h44 h52 h68 h70 h85 h94 h98 h104 h108 h116
  have u8 := posOk (f:=f) (i:=8) ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mpr h8)
  have u21 := posOk (f:=f) (i:=21) ((cell (p:=z) (x:=20) (s:=0) (by decide) (by decide)).mpr h21)
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u68 := posOk (f:=f) (i:=68) ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mpr h68)
  have u70 := negOk (f:=f) (i:=70) (fun eq => h70 ((cell (p:=z) (x:=5) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u98 := negOk (f:=f) (i:=98) (fun eq => h98 ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u4 := (R u68 Z141 68)
  have u72 := (R u8 Z353 8)
  have u27 := Z1360
  have u91 := Z1361
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have u5 := (R u37 (R u21 (R u1 Z213 1) 21) 37)
  have good : Claims4 f s36062 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3316,(R Z7266 u104 104),(R u1 Z3 1)⟩,⟨Z906,Z4302,Z906,Z906⟩,⟨(R u94 Z1643 94),Z5305,(R u94 Z1643 94),(R u94 Z1643 94)⟩,⟨(R (R Z2591 u98 98) u116 116),Z6340,(R (R Z2591 u98 98) u116 116),(R (R Z2591 u98 98) u116 116)⟩⟩,⟨⟨Z300,Z3574,(R (R Z7445 u98 98) u104 104),Z300⟩,⟨Z1111,Z4480,Z1111,Z1111⟩,⟨(R u37 Z1910 37),Z5480,(R u37 Z1910 37),(R u37 Z1910 37)⟩,⟨Z2832,(R Z6896 u70 70),Z2832,Z2832⟩⟩,⟨⟨(R u91 Z548 91),Z3811,(R (R Z7674 u52 52) u116 116),(R u91 Z548 91)⟩,⟨(R u57 (R u27 Z1258 27) 57),Z4660,(R u57 (R u27 Z1258 27) 57),(R u57 (R u27 Z1258 27) 57)⟩,⟨(R u44 Z2226 44),Z5751,(R u44 Z2226 44),(R u44 Z2226 44)⟩,⟨(R u57 Z2955 57),(R (R Z6999 u70 70) u98 98),(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩,⟨⟨Z747,Z4140,Z747,Z747⟩,⟨(R u94 Z1476 94),Z5090,(R u94 Z1476 94),(R u94 Z1476 94)⟩,⟨Z2403,(R (R Z6070 u70 70) u104 104),Z2403,Z2403⟩,⟨Z3211,Z7112,Z3211,Z3211⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3390,Z7293,(R u65 Z30 65)⟩,⟨Z936,Z4346,Z936,Z936⟩,⟨Z1733,Z5361,Z1733,Z1733⟩,⟨(R u101 Z2729 101),Z6472,(R u101 Z2729 101),(R u101 Z2729 101)⟩⟩,⟨⟨(R u8 Z362 8),Z3619,(R (R Z7479 u52 52) u116 116),(R u8 Z362 8)⟩,⟨Z1180,Z4526,Z1180,Z1180⟩,⟨(R u37 Z1973 37),Z5508,(R u37 Z1973 37),(R u37 Z1973 37)⟩,⟨Z2863,(R Z6916 u70 70),Z2863,Z2863⟩⟩,⟨⟨(R Z614 u108 108),Z3858,(R (R (R (R Z7744 u52 52) u98 98) u104 104) u116 116),(R Z614 u108 108)⟩,⟨(R u94 Z1351 94),Z4692,(R u94 Z1351 94),(R u94 Z1351 94)⟩,⟨(R u44 Z2245 44),Z5792,(R u44 Z2245 44),(R u44 Z2245 44)⟩,⟨(R u57 (R u27 Z3015 27) 57),(R Z7025 u70 70),(R u57 (R u27 Z3015 27) 57),(R u57 (R u27 Z3015 27) 57)⟩⟩,⟨⟨Z771,Z4184,Z771,Z771⟩,⟨(R u94 Z1539 94),Z5129,(R u94 Z1539 94),(R u94 Z1539 94)⟩,⟨Z2434,Z6114,Z2434,Z2434⟩,⟨Z3262,(R Z7149 u104 104),Z3262,Z3262⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3452,Z7337,(R u1 Z99 1)⟩,⟨(R Z1010 u4 4),Z4384,(R Z1010 u4 4),(R Z1010 u4 4)⟩,⟨Z1818,Z5400,Z1818,Z1818⟩,⟨Z2777,(R Z6558 u98 98),Z2777,Z2777⟩⟩,⟨⟨(R u65 Z447 65),Z3666,(R (R Z7535 u52 52) u116 116),(R u65 Z447 65)⟩,⟨(R u8 Z1204 8),Z4566,(R u8 Z1204 8),(R u8 Z1204 8)⟩,⟨(R u121 Z2096 121),Z5583,(R u121 Z2096 121),(R u121 Z2096 121)⟩,⟨(R (R Z2908 u104 104) u116 116),(R (R Z6938 u70 70) u104 104),(R (R Z2908 u104 104) u116 116),(R (R Z2908 u104 104) u116 116)⟩⟩,⟨⟨Z672,Z3882,Z7789,Z672⟩,⟨(R u91 Z1385 91),Z4732,(R u91 Z1385 91),(R u91 Z1385 91)⟩,⟨(R u101 Z2322 101),Z5820,(R u101 Z2322 101),(R u101 Z2322 101)⟩,⟨(R u57 Z3124 57),Z7047,(R u57 Z3124 57),(R u57 Z3124 57)⟩⟩,⟨⟨(R u8 Z794 8),Z4226,(R u8 Z794 8),(R u8 Z794 8)⟩,⟨(R u27 Z1558 27),Z5161,(R u27 Z1558 27),(R u27 Z1558 27)⟩,⟨Z2450,(R Z6194 u98 98),Z2450,Z2450⟩,⟨Z3278,(R (R Z7184 u52 52) u116 116),Z3278,Z3278⟩⟩⟩,⟨⟨⟨(R u68 Z183 68),Z3519,Z7395,(R u68 Z183 68)⟩,⟨(R u21 Z1051 21),Z4428,(R u21 Z1051 21),(R u21 Z1051 21)⟩,⟨(R u101 Z1893 101),Z5458,(R u101 Z1893 101),(R u101 Z1893 101)⟩,⟨Z2803,Z6664,Z2803,Z2803⟩⟩,⟨⟨Z499,Z3747,(R Z7646 u98 98),Z499⟩,⟨Z1228,Z4614,Z1228,Z1228⟩,⟨(R (R Z2167 u98 98) u108 108),Z5703,(R (R Z2167 u98 98) u108 108),(R (R Z2167 u98 98) u108 108)⟩,⟨(R u121 Z2939 121),(R Z6958 u70 70),(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨Z701,Z4096,(R (R Z7839 u52 52) u116 116),Z701⟩,⟨(R u27 Z1403 27),Z5067,(R u27 Z1403 27),(R u27 Z1403 27)⟩,⟨Z2367,Z5871,Z2367,Z2367⟩,⟨(R Z3184 u30 30),Z7073,(R Z3184 u30 30),(R Z3184 u30 30)⟩⟩,⟨⟨(R Z827 u72 72),Z4260,(R Z827 u72 72),(R Z827 u72 72)⟩,⟨(R u91 Z1597 91),Z5190,(R u91 Z1597 91),(R u91 Z1597 91)⟩,⟨(R u57 Z2490 57),(R Z6262 u104 104),(R u57 Z2490 57),(R u57 Z2490 57)⟩,⟨Z3300,Z7212,Z3300,Z3300⟩⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3326,(R Z7270 u104 104),(R (R u1 Z18 1) u5 5)⟩,⟨Z918,Z4314,Z918,Z918⟩,⟨(R u94 Z1647 94),Z5320,(R u94 Z1647 94),(R u94 Z1647 94)⟩,⟨(R Z2616 u52 52),(R Z6370 u104 104),(R Z2616 u52 52),(R Z2616 u52 52)⟩⟩,⟨⟨(R u8 Z309 8),Z3579,(R Z7450 u98 98),(R u8 Z309 8)⟩,⟨Z1134,Z4490,Z1134,Z1134⟩,⟨(R u37 Z1914 37),Z5490,(R u37 Z1914 37),(R u37 Z1914 37)⟩,⟨Z2840,(R Z6900 u70 70),Z2840,Z2840⟩⟩,⟨⟨(R u91 Z557 91),Z3817,(R (R Z7678 u52 52) u116 116),(R u91 Z557 91)⟩,⟨(R u121 (R u91 Z1295 91) 121),Z4668,(R u121 (R u91 Z1295 91) 121),(R u121 (R u91 Z1295 91) 121)⟩,⟨(R u44 Z2230 44),Z5757,(R u44 Z2230 44),(R u44 Z2230 44)⟩,⟨(R u121 Z2975 121),(R Z7004 u70 70),(R u121 Z2975 121),(R u121 Z2975 121)⟩⟩,⟨⟨Z753,Z4154,Z753,Z753⟩,⟨(R u94 Z1527 94),Z5096,(R u94 Z1527 94),(R u94 Z1527 94)⟩,⟨Z2409,(R Z6084 u70 70),Z2409,Z2409⟩,⟨Z3236,Z7117,Z3236,Z3236⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3415,(R (R Z7303 u52 52) u116 116),(R u65 Z34 65)⟩,⟨(R u27 Z956 27),Z4355,(R u27 Z956 27),(R u27 Z956 27)⟩,⟨Z1737,Z5372,Z1737,Z1737⟩,⟨Z2753,Z6482,Z2753,Z2753⟩⟩,⟨⟨(R u8 Z369 8),Z3635,Z7486,(R u8 Z369 8)⟩,⟨Z1184,Z4536,Z1184,Z1184⟩,⟨(R u101 Z1997 101),Z5540,(R u101 Z1997 101),(R u101 Z1997 101)⟩,⟨Z2873,(R (R Z6922 u70 70) u98 98),Z2873,Z2873⟩⟩,⟨⟨Z630,Z3862,(R (R (R Z7755 u52 52) u98 98) u116 116),Z630⟩,⟨(R u27 Z1364 27),Z4708,(R u27 Z1364 27),(R u27 Z1364 27)⟩,⟨(R u37 Z2278 37),Z5798,(R u37 Z2278 37),(R u37 Z2278 37)⟩,⟨(R u121 (R u91 Z3041 91) 121),(R Z7030 u70 70),(R u121 (R u91 Z3041 91) 121),(R u121 (R u91 Z3041 91) 121)⟩⟩,⟨⟨Z775,Z4198,Z775,Z775⟩,⟨(R u94 Z1543 94),Z5137,(R u94 Z1543 94),(R u94 Z1543 94)⟩,⟨Z2438,(R Z6138 u104 104),Z2438,Z2438⟩,⟨Z3266,(R (R Z7159 u52 52) u116 116),Z3266,Z3266⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),Z3465,(R (R Z7354 u98 98) u104 104),(R u68 (R u65 Z116 65) 68)⟩,⟨(R (R Z1014 u4 4) u52 52),Z4396,(R (R Z1014 u4 4) u52 52),(R (R Z1014 u4 4) u52 52)⟩,⟨(R u44 Z1829 44),Z5415,(R u44 Z1829 44),(R u44 Z1829 44)⟩,⟨Z2781,(R (R Z6586 u52 52) u116 116),Z2781,Z2781⟩⟩,⟨⟨Z465,Z3690,(R Z7543 u104 104),Z465⟩,⟨Z1208,Z4580,Z1208,Z1208⟩,⟨(R u121 Z2109 121),Z5610,(R u121 Z2109 121),(R u121 Z2109 121)⟩,⟨(R u57 Z2915 57),(R Z6943 u70 70),(R u57 Z2915 57),(R u57 Z2915 57)⟩⟩,⟨⟨Z678,Z3951,(R (R (R Z7804 u52 52) u104 104) u116 116),Z678⟩,⟨(R u91 Z1390 91),Z4965,(R u91 Z1390 91),(R u91 Z1390 91)⟩,⟨Z2336,Z5834,Z2336,Z2336⟩,⟨(R u121 Z3142 121),Z7053,(R u121 Z3142 121),(R u121 Z3142 121)⟩⟩,⟨⟨Z804,Z4236,Z804,Z804⟩,⟨(R u27 Z1565 27),Z5171,(R u27 Z1565 27),(R u27 Z1565 27)⟩,⟨(R u44 Z2454 44),Z6210,(R u44 Z2454 44),(R u44 Z2454 44)⟩,⟨Z3282,Z7190,Z3282,Z3282⟩⟩⟩,⟨⟨⟨(R (R u68 Z190 68) u72 72),Z3525,(R Z7403 u104 104),(R (R u68 Z190 68) u72 72)⟩,⟨(R u21 (R Z1066 u5 5) 21),Z4442,(R u21 (R Z1066 u5 5) 21),(R u21 (R Z1066 u5 5) 21)⟩,⟨(R u101 Z1897 101),Z5463,(R u101 Z1897 101),(R u101 Z1897 101)⟩,⟨Z2807,(R (R Z6693 u52 52) u116 116),Z2807,Z2807⟩⟩,⟨⟨Z507,Z3753,(R Z7650 u98 98),Z507⟩,⟨Z1234,Z4624,Z1234,Z1234⟩,⟨(R u44 Z2175 44),Z5710,(R u44 Z2175 44),(R u44 Z2175 44)⟩,⟨(R u121 Z2943 121),(R Z6976 u70 70),(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨(R u94 Z709 94),Z4112,(R (R Z7849 u52 52) u116 116),(R u94 Z709 94)⟩,⟨(R u91 Z1423 91),Z5073,(R u91 Z1423 91),(R u91 Z1423 91)⟩,⟨Z2376,(R Z6034 u70 70),Z2376,Z2376⟩,⟨(R u94 Z3193 94),(R (R Z7078 u52 52) u116 116),(R u94 Z3193 94),(R u94 Z3193 94)⟩⟩,⟨⟨(R u21 (R u1 Z836 1) 21),Z4272,(R u21 (R u1 Z836 1) 21),(R u21 (R u1 Z836 1) 21)⟩,⟨(R Z1627 u30 30),Z5212,(R Z1627 u30 30),(R Z1627 u30 30)⟩,⟨(R u121 Z2529 121),(R (R Z6278 u52 52) u116 116),(R u121 Z2529 121),(R u121 Z2529 121)⟩,⟨Z3304,Z7229,Z3304,Z3304⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3341,Z7280,(R u65 Z22 65)⟩,⟨Z925,Z4324,Z925,Z925⟩,⟨Z1652,Z5331,Z1652,Z1652⟩,⟨(R Z2642 u116 116),(R (R Z6386 u52 52) u116 116),(R Z2642 u116 116),(R Z2642 u116 116)⟩⟩,⟨⟨(R Z348 u72 72),Z3595,(R Z7462 u104 104),(R Z348 u72 72)⟩,⟨Z1148,Z4502,Z1148,Z1148⟩,⟨(R u37 Z1959 37),Z5495,(R u37 Z1959 37),(R u37 Z1959 37)⟩,⟨Z2854,(R Z6905 u70 70),Z2854,Z2854⟩⟩,⟨⟨(R u44 Z569 44),Z3823,(R (R Z7683 u52 52) u116 116),(R u44 Z569 44)⟩,⟨(R Z1330 u30 30),Z4676,(R Z1330 u30 30),(R Z1330 u30 30)⟩,⟨(R u44 Z2234 44),Z5767,(R u44 Z2234 44),(R u44 Z2234 44)⟩,⟨(R u121 Z2979 121),(R (R Z7011 u70 70) u104 104),(R u121 Z2979 121),(R u121 Z2979 121)⟩⟩,⟨⟨Z758,Z4164,Z758,Z758⟩,⟨(R u94 Z1531 94),Z5100,(R u94 Z1531 94),(R u94 Z1531 94)⟩,⟨Z2420,(R (R (R Z6088 u52 52) u70 70) u116 116),Z2420,Z2420⟩,⟨Z3245,(R (R (R Z7133 u52 52) u98 98) u116 116),Z3245,Z3245⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3434,(R Z7312 u104 104),(R u1 Z42 1)⟩,⟨(R u91 Z971 91),Z4362,(R u91 Z971 91),(R u91 Z971 91)⟩,⟨Z1787,Z5385,Z1787,Z1787⟩,⟨Z2762,(R Z6534 u98 98),Z2762,Z2762⟩⟩,⟨⟨(R u8 (R Z379 u4 4) 8),Z3642,Z7507,(R u8 (R Z379 u4 4) 8)⟩,⟨(R Z1196 u85 85),Z4544,(R Z1196 u85 85),(R Z1196 u85 85)⟩,⟨(R u8 Z2021 8),Z5555,(R u8 Z2021 8),(R u8 Z2021 8)⟩,⟨(R Z2881 u52 52),(R (R (R Z6928 u52 52) u70 70) u116 116),(R Z2881 u52 52),(R Z2881 u52 52)⟩⟩,⟨⟨Z647,Z3873,(R (R (R Z7763 u52 52) u98 98) u116 116),Z647⟩,⟨(R u27 Z1377 27),Z4716,(R u27 Z1377 27),(R u27 Z1377 27)⟩,⟨(R u101 Z2304 101),Z5808,(R u101 Z2304 101),(R u101 Z2304 101)⟩,⟨(R Z3100 u116 116),(R Z7034 u70 70),(R Z3100 u116 116),(R Z3100 u116 116)⟩⟩,⟨⟨(R u8 Z779 8),Z4206,(R u8 Z779 8),(R u8 Z779 8)⟩,⟨(R u94 Z1547 94),Z5149,(R u94 Z1547 94),(R u94 Z1547 94)⟩,⟨(R u44 Z2442 44),(R (R Z6154 u52 52) u116 116),(R u44 Z2442 44),(R u44 Z2442 44)⟩,⟨Z3270,(R (R Z7168 u52 52) u116 116),Z3270,Z3270⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3491,(R Z7372 u104 104),(R u65 Z126 65)⟩,⟨(R u68 Z1021 68),Z4406,(R u68 Z1021 68),(R u68 Z1021 68)⟩,⟨(R u37 Z1879 37),Z5425,(R u37 Z1879 37),(R u37 Z1879 37)⟩,⟨Z2792,(R Z6610 u104 104),Z2792,Z2792⟩⟩,⟨⟨Z478,Z3696,Z7554,Z478⟩,⟨(R u8 Z1213 8),Z4594,(R u8 Z1213 8),(R u8 Z1213 8)⟩,⟨(R u44 Z2130 44),Z5673,(R u44 Z2130 44),(R u44 Z2130 44)⟩,⟨(R u121 Z2931 121),(R (R Z6949 u70 70) u98 98),(R u121 Z2931 121),(R u121 Z2931 121)⟩⟩,⟨⟨Z686,Z4060,(R (R (R Z7808 u52 52) u104 104) u116 116),Z686⟩,⟨Z1394,Z5021,Z1394,Z1394⟩,⟨Z2343,Z5848,Z2343,Z2343⟩,⟨Z3155,Z7062,Z3155,Z3155⟩⟩,⟨⟨Z810,Z4244,Z810,Z810⟩,⟨(R u91 Z1580 91),Z5176,(R u91 Z1580 91),(R u91 Z1580 91)⟩,⟨Z2471,Z6222,Z2471,Z2471⟩,⟨Z3292,(R (R Z7198 u52 52) u116 116),Z3292,Z3292⟩⟩⟩,⟨⟨⟨(R u101 (R u65 Z233 65) 101),Z3539,(R Z7424 u98 98),(R u101 (R u65 Z233 65) 101)⟩,⟨(R u21 Z1096 21),Z4452,(R u21 Z1096 21),(R u21 Z1096 21)⟩,⟨(R u101 Z1902 101),Z5467,(R u101 Z1902 101),(R u101 Z1902 101)⟩,⟨Z2815,(R Z6885 u70 70),Z2815,Z2815⟩⟩,⟨⟨Z511,Z3776,Z7658,Z511⟩,⟨Z1242,Z4640,Z1242,Z1242⟩,⟨Z2214,Z5734,Z2214,Z2214⟩,⟨(R u57 Z2947 57),(R Z6980 u70 70),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R Z719 u70 70),Z4122,(R Z719 u70 70),(R Z719 u70 70)⟩,⟨(R u91 Z1427 91),Z5079,(R u91 Z1427 91),(R u91 Z1427 91)⟩,⟨Z2380,(R Z6044 u70 70),Z2380,Z2380⟩,⟨Z3198,(R Z7085 u98 98),Z3198,Z3198⟩⟩,⟨⟨(R u65 Z872 65),Z4284,(R u65 Z872 65),(R u65 Z872 65)⟩,⟨Z1631,Z5233,Z1631,Z1631⟩,⟨(R Z2562 u52 52),(R Z6310 u98 98),(R Z2562 u52 52),(R Z2562 u52 52)⟩,⟨Z3308,(R (R Z7234 u52 52) u116 116),Z3308,Z3308⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3376,(R (R Z7288 u52 52) u116 116),(R u65 Z26 65)⟩,⟨Z932,Z4334,Z932,Z932⟩,⟨(R u101 (R u65 Z1698 65) 101),Z5338,(R u101 (R u65 Z1698 65) 101),(R u101 (R u65 Z1698 65) 101)⟩,⟨Z2700,(R Z6456 u98 98),Z2700,Z2700⟩⟩,⟨⟨(R u8 Z355 8),Z3615,Z7474,(R u8 Z355 8)⟩,⟨(R u21 Z1160 21),Z4512,(R u21 Z1160 21),(R u21 Z1160 21)⟩,⟨(R u37 Z1969 37),Z5504,(R u37 Z1969 37),(R u37 Z1969 37)⟩,⟨Z2858,(R Z6912 u70 70),Z2858,Z2858⟩⟩,⟨⟨(R u68 Z596 68),Z3829,(R (R (R Z7737 u52 52) u98 98) u116 116),(R u68 Z596 68)⟩,⟨(R u94 Z1345 94),Z4684,(R u94 Z1345 94),(R u94 Z1345 94)⟩,⟨(R u44 Z2239 44),Z5783,(R u44 Z2239 44),(R u44 Z2239 44)⟩,⟨Z2998,(R (R Z7015 u70 70) u104 104),Z2998,Z2998⟩⟩,⟨⟨Z764,Z4176,Z764,Z764⟩,⟨(R u94 Z1535 94),Z5111,(R u94 Z1535 94),(R u94 Z1535 94)⟩,⟨Z2430,(R Z6096 u70 70),Z2430,Z2430⟩,⟨Z3257,(R (R Z7141 u52 52) u116 116),Z3257,Z3257⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),Z3445,Z7318,(R u68 (R u65 Z63 65) 68)⟩,⟨(R u91 Z980 91),Z4374,(R u91 Z980 91),(R u91 Z980 91)⟩,⟨Z1813,Z5389,Z1813,Z1813⟩,⟨Z2771,(R Z6550 u98 98),Z2771,Z2771⟩⟩,⟨⟨(R u65 Z434 65),Z3651,(R Z7525 u98 98),(R u65 Z434 65)⟩,⟨(R Z1200 u85 85),Z4552,(R Z1200 u85 85),(R Z1200 u85 85)⟩,⟨(R u8 Z2030 8),Z5569,(R u8 Z2030 8),(R u8 Z2030 8)⟩,⟨Z2894,(R Z6932 u70 70),Z2894,Z2894⟩⟩,⟨⟨Z668,Z3877,(R Z7771 u104 104),Z668⟩,⟨(R u91 Z1381 91),Z4724,(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨(R u101 Z2313 101),Z5813,(R u101 Z2313 101),(R u101 Z2313 101)⟩,⟨Z3105,Z7039,Z3105,Z3105⟩⟩,⟨⟨(R u8 Z788 8),Z4216,(R u8 Z788 8),(R u8 Z788 8)⟩,⟨(R u94 Z1551 94),Z5154,(R u94 Z1551 94),(R u94 Z1551 94)⟩,⟨(R u44 Z2446 44),Z6178,(R u44 Z2446 44),(R u44 Z2446 44)⟩,⟨Z3274,Z7176,Z3274,Z3274⟩⟩⟩,⟨⟨⟨(R u68 Z175 68),Z3510,Z7383,(R u68 Z175 68)⟩,⟨(R u68 Z1032 68),Z4414,(R u68 Z1032 68),(R u68 Z1032 68)⟩,⟨(R u101 Z1889 101),Z5445,(R u101 Z1889 101),(R u101 Z1889 101)⟩,⟨Z2797,(R (R (R Z6615 u52 52) u104 104) u116 116),Z2797,Z2797⟩⟩,⟨⟨Z484,Z3742,(R (R Z7562 u52 52) u116 116),Z484⟩,⟨(R u8 Z1217 8),Z4602,(R u8 Z1217 8),(R u8 Z1217 8)⟩,⟨Z2162,Z5678,Z2162,Z2162⟩,⟨(R u121 Z2935 121),(R Z6954 u70 70),(R u121 Z2935 121),(R u121 Z2935 121)⟩⟩,⟨⟨(R Z695 u30 30),Z4076,(R (R (R Z7813 u52 52) u104 104) u116 116),(R Z695 u30 30)⟩,⟨(R u27 Z1398 27),Z5033,(R u27 Z1398 27),(R u27 Z1398 27)⟩,⟨Z2351,Z5852,Z2351,Z2351⟩,⟨(R Z3180 u30 30),Z7067,(R Z3180 u30 30),(R Z3180 u30 30)⟩⟩,⟨⟨Z819,Z4252,Z819,Z819⟩,⟨(R u91 Z1590 91),Z5185,(R u91 Z1590 91),(R u91 Z1590 91)⟩,⟨(R Z2484 u108 108),Z6246,(R Z2484 u108 108),(R Z2484 u108 108)⟩,⟨Z3296,(R Z7207 u104 104),Z3296,Z3296⟩⟩⟩,⟨⟨⟨(R u8 Z261 8),Z3568,(R (R Z7430 u52 52) u116 116),(R u8 Z261 8)⟩,⟨(R u21 Z1102 21),Z4464,(R u21 Z1102 21),(R u21 Z1102 21)⟩,⟨(R u37 Z1906 37),Z5476,(R u37 Z1906 37),(R u37 Z1906 37)⟩,⟨Z2826,(R (R Z6891 u70 70) u98 98),Z2826,Z2826⟩⟩,⟨⟨(R u27 Z531 27),Z3787,(R Z7664 u104 104),(R u27 Z531 27)⟩,⟨(R Z1250 u72 72),Z4650,(R Z1250 u72 72),(R Z1250 u72 72)⟩,⟨(R Z2221 u108 108),Z5747,(R Z2221 u108 108),(R Z2221 u108 108)⟩,⟨(R u57 Z2951 57),(R (R Z6995 u70 70) u98 98),(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨Z733,Z4130,Z733,Z733⟩,⟨Z1446,Z5085,Z1446,Z1446⟩,⟨Z2389,(R Z6056 u70 70),Z2389,Z2389⟩,⟨(R u94 Z3202 94),Z7092,(R u94 Z3202 94),(R u94 Z3202 94)⟩⟩,⟨⟨Z896,Z4292,Z896,Z896⟩,⟨(R u94 Z1636 94),Z5281,(R u94 Z1636 94),(R u94 Z1636 94)⟩,⟨Z2585,Z6332,Z2585,Z2585⟩,⟨Z3312,(R Z7251 u98 98),Z3312,Z3312⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3317,(R Z7267 u104 104),(R u1 Z9 1)⟩,⟨Z908,Z4304,Z908,Z908⟩,⟨(R u94 Z1644 94),Z5308,(R u94 Z1644 94),(R u94 Z1644 94)⟩,⟨(R Z2592 u98 98),Z6354,(R Z2592 u98 98),(R Z2592 u98 98)⟩⟩,⟨⟨(R u8 Z305 8),Z3575,(R Z7447 u98 98),(R u8 Z305 8)⟩,⟨Z1114,Z4484,Z1114,Z1114⟩,⟨(R u37 Z1911 37),Z5481,(R u37 Z1911 37),(R u37 Z1911 37)⟩,⟨Z2834,(R (R (R Z6897 u52 52) u70 70) u116 116),Z2834,Z2834⟩⟩,⟨⟨(R u91 Z550 91),Z3813,Z7675,(R u91 Z550 91)⟩,⟨(R u57 (R u27 Z1267 27) 57),Z4662,(R u57 (R u27 Z1267 27) 57),(R u57 (R u27 Z1267 27) 57)⟩,⟨(R u44 Z2227 44),Z5752,(R u44 Z2227 44),(R u44 Z2227 44)⟩,⟨(R u57 Z2956 57),(R (R Z7000 u70 70) u98 98),(R u57 Z2956 57),(R u57 Z2956 57)⟩⟩,⟨⟨Z749,Z4144,Z749,Z749⟩,⟨(R u94 Z1477 94),Z5092,(R u94 Z1477 94),(R u94 Z1477 94)⟩,⟨Z2404,(R (R Z6072 u70 70) u104 104),Z2404,Z2404⟩,⟨Z3219,(R (R Z7114 u52 52) u116 116),Z3219,Z3219⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3395,Z7295,(R u65 Z31 65)⟩,⟨(R u27 Z941 27),Z4348,(R u27 Z941 27),(R u27 Z941 27)⟩,⟨Z1734,Z5366,Z1734,Z1734⟩,⟨(R u101 Z2732 101),Z6474,(R u101 Z2732 101),(R u101 Z2732 101)⟩⟩,⟨⟨(R u8 Z363 8),Z3620,Z7482,(R u8 Z363 8)⟩,⟨Z1181,Z4528,Z1181,Z1181⟩,⟨(R u37 Z1974 37),Z5529,(R u37 Z1974 37),(R u37 Z1974 37)⟩,⟨Z2867,(R Z6917 u70 70),Z2867,Z2867⟩⟩,⟨⟨Z618,Z3859,(R (R Z7745 u98 98) u104 104),Z618⟩,⟨(R u94 Z1352 94),Z4696,(R u94 Z1352 94),(R u94 Z1352 94)⟩,⟨(R u44 Z2247 44),Z5793,(R u44 Z2247 44),(R u44 Z2247 44)⟩,⟨(R u121 (R u91 Z3029 91) 121),(R Z7026 u70 70),(R u121 (R u91 Z3029 91) 121),(R u121 (R u91 Z3029 91) 121)⟩⟩,⟨⟨Z772,Z4188,Z772,Z772⟩,⟨(R u94 Z1540 94),Z5134,(R u94 Z1540 94),(R u94 Z1540 94)⟩,⟨Z2435,Z6122,Z2435,Z2435⟩,⟨Z3263,(R Z7150 u104 104),Z3263,Z3263⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3456,Z7338,(R u1 Z100 1)⟩,⟨(R Z1011 u52 52),Z4388,(R Z1011 u52 52),(R Z1011 u52 52)⟩,⟨Z1819,Z5401,Z1819,Z1819⟩,⟨Z2778,(R Z6560 u98 98),Z2778,Z2778⟩⟩,⟨⟨(R u65 Z450 65),Z3668,(R Z7540 u104 104),(R u65 Z450 65)⟩,⟨Z1205,Z4568,Z1205,Z1205⟩,⟨(R u121 Z2100 121),Z5584,(R u121 Z2100 121),(R u121 Z2100 121)⟩,⟨(R Z2909 u104 104),(R Z6940 u70 70),(R Z2909 u104 104),(R Z2909 u104 104)⟩⟩,⟨⟨Z673,Z3883,(R (R Z7791 u52 52) u116 116),Z673⟩,⟨(R u91 Z1387 91),Z4956,(R u91 Z1387 91),(R u91 Z1387 91)⟩,⟨Z2325,Z5821,Z2325,Z2325⟩,⟨(R u121 Z3132 121),(R (R Z7049 u52 52) u116 116),(R u121 Z3132 121),(R u121 Z3132 121)⟩⟩,⟨⟨(R u8 Z795 8),Z4228,(R u8 Z795 8),(R u8 Z795 8)⟩,⟨(R u27 Z1559 27),Z5162,(R u27 Z1559 27),(R u27 Z1559 27)⟩,⟨Z2451,(R Z6196 u98 98),Z2451,Z2451⟩,⟨Z3279,Z7185,Z3279,Z3279⟩⟩⟩,⟨⟨⟨(R u68 Z187 68),Z3521,Z7396,(R u68 Z187 68)⟩,⟨(R u21 Z1057 21),Z4432,(R u21 Z1057 21),(R u21 Z1057 21)⟩,⟨(R u101 Z1894 101),Z5460,(R u101 Z1894 101),(R u101 Z1894 101)⟩,⟨Z2804,Z6668,Z2804,Z2804⟩⟩,⟨⟨Z501,Z3749,(R Z7647 u98 98),Z501⟩,⟨Z1229,Z4616,Z1229,Z1229⟩,⟨(R Z2168 u98 98),Z5705,(R Z2168 u98 98),(R Z2168 u98 98)⟩,⟨(R u121 Z2940 121),(R (R Z6972 u70 70) u98 98),(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨(R u94 Z703 94),Z4098,Z7840,(R u94 Z703 94)⟩,⟨(R u27 Z1404 27),Z5069,(R u27 Z1404 27),(R u27 Z1404 27)⟩,⟨Z2368,Z5872,Z2368,Z2368⟩,⟨Z3187,(R Z7074 u104 104),Z3187,Z3187⟩⟩,⟨⟨(R Z828 u72 72),Z4264,(R Z828 u72 72),(R Z828 u72 72)⟩,⟨(R u91 Z1598 91),Z5191,(R u91 Z1598 91),(R u91 Z1598 91)⟩,⟨(R u121 Z2516 121),(R Z6263 u104 104),(R u121 Z2516 121),(R u121 Z2516 121)⟩,⟨Z3301,Z7213,Z3301,Z3301⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3327,(R Z7271 u104 104),(R u65 Z19 65)⟩,⟨Z920,Z4316,Z920,Z920⟩,⟨(R u94 Z1648 94),Z5324,(R u94 Z1648 94),(R u94 Z1648 94)⟩,⟨Z2632,(R Z6372 u104 104),Z2632,Z2632⟩⟩,⟨⟨(R Z326 u5 5),Z3589,(R Z7451 u98 98),(R Z326 u5 5)⟩,⟨(R u94 Z1136 94),Z4492,(R u94 Z1136 94),(R u94 Z1136 94)⟩,⟨(R u37 Z1915 37),Z5491,(R u37 Z1915 37),(R u37 Z1915 37)⟩,⟨Z2841,(R Z6901 u70 70),Z2841,Z2841⟩⟩,⟨⟨(R u91 Z558 91),Z3818,Z7680,(R u91 Z558 91)⟩,⟨(R u121 (R u91 Z1296 91) 121),Z4670,(R u121 (R u91 Z1296 91) 121),(R u121 (R u91 Z1296 91) 121)⟩,⟨(R u44 Z2231 44),Z5760,(R u44 Z2231 44),(R u44 Z2231 44)⟩,⟨(R u121 Z2976 121),(R (R (R Z7005 u52 52) u70 70) u116 116),(R u121 Z2976 121),(R u121 Z2976 121)⟩⟩,⟨⟨Z754,Z4156,Z754,Z754⟩,⟨(R u94 Z1528 94),Z5097,(R u94 Z1528 94),(R u94 Z1528 94)⟩,⟨Z2414,(R (R (R Z6085 u52 52) u70 70) u116 116),Z2414,Z2414⟩,⟨Z3237,(R Z7128 u98 98),Z3237,Z3237⟩⟩⟩,⟨⟨⟨Z35,Z3417,Z7304,Z35⟩,⟨(R u91 Z964 91),Z4356,(R u91 Z964 91),(R u91 Z964 91)⟩,⟨Z1765,Z5373,Z1765,Z1765⟩,⟨Z2755,Z6484,Z2755,Z2755⟩⟩,⟨⟨(R u8 Z373 8),Z3637,(R Z7502 u98 98),(R u8 Z373 8)⟩,⟨Z1193,Z4538,Z1193,Z1193⟩,⟨(R u101 Z1998 101),Z5541,(R u101 Z1998 101),(R u101 Z1998 101)⟩,⟨Z2874,(R (R Z6924 u70 70) u104 104),Z2874,Z2874⟩⟩,⟨⟨Z634,Z3864,(R Z7758 u98 98),Z634⟩,⟨(R u27 Z1365 27),Z4710,(R u27 Z1365 27),(R u27 Z1365 27)⟩,⟨(R u37 Z2284 37),Z5799,(R u37 Z2284 37),(R u37 Z2284 37)⟩,⟨Z3052,(R (R (R Z7031 u52 52) u70 70) u116 116),Z3052,Z3052⟩⟩,⟨⟨Z776,Z4200,Z776,Z776⟩,⟨(R u94 Z1544 94),Z5141,(R u94 Z1544 94),(R u94 Z1544 94)⟩,⟨Z2439,(R Z6140 u104 104),Z2439,Z2439⟩,⟨Z3267,Z7162,Z3267,Z3267⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),Z3472,(R Z7356 u98 98),(R u68 (R u65 Z117 65) 68)⟩,⟨(R (R Z1015 u4 4) u52 52),Z4398,(R (R Z1015 u4 4) u52 52),(R (R Z1015 u4 4) u52 52)⟩,⟨(R (R (R (R Z1865 u98 98) u104 104) u108 108) u116 116),Z5417,(R (R (R (R Z1865 u98 98) u104 104) u108 108) u116 116),(R (R (R (R Z1865 u98 98) u104 104) u108 108) u116 116)⟩,⟨Z2784,(R (R Z6588 u52 52) u116 116),Z2784,Z2784⟩⟩,⟨⟨Z471,Z3691,(R Z7544 u104 104),Z471⟩,⟨(R u8 Z1209 8),Z4584,(R u8 Z1209 8),(R u8 Z1209 8)⟩,⟨Z2112,Z5663,Z2112,Z2112⟩,⟨(R u57 Z2923 57),(R Z6944 u70 70),(R u57 Z2923 57),(R u57 Z2923 57)⟩⟩,⟨⟨Z680,Z4052,(R Z7805 u104 104),Z680⟩,⟨(R u91 Z1391 91),Z4988,(R u91 Z1391 91),(R u91 Z1391 91)⟩,⟨Z2339,Z5837,Z2339,Z2339⟩,⟨(R u121 Z3143 121),Z7056,(R u121 Z3143 121),(R u121 Z3143 121)⟩⟩,⟨⟨Z806,Z4238,Z806,Z806⟩,⟨(R u27 Z1566 27),Z5172,(R u27 Z1566 27),(R u27 Z1566 27)⟩,⟨Z2455,Z6212,Z2455,Z2455⟩,⟨Z3283,(R Z7192 u98 98),Z3283,Z3283⟩⟩⟩,⟨⟨⟨(R u68 Z191 68),Z3531,Z7405,(R u68 Z191 68)⟩,⟨(R u21 (R Z1067 u5 5) 21),Z4444,(R u21 (R Z1067 u5 5) 21),(R u21 (R Z1067 u5 5) 21)⟩,⟨(R u101 Z1898 101),Z5464,(R u101 Z1898 101),(R u101 Z1898 101)⟩,⟨Z2808,(R (R Z6694 u52 52) u116 116),Z2808,Z2808⟩⟩,⟨⟨Z508,Z3754,(R Z7652 u104 104),Z508⟩,⟨Z1236,Z4626,Z1236,Z1236⟩,⟨Z2181,Z5711,Z2181,Z2181⟩,⟨(R u121 Z2944 121),(R Z6977 u70 70),(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨Z710,Z4114,(R (R Z7851 u52 52) u116 116),Z710⟩,⟨(R u91 Z1424 91),Z5074,(R u91 Z1424 91),(R u91 Z1424 91)⟩,⟨Z2377,(R Z6036 u70 70),Z2377,Z2377⟩,⟨(R u94 Z3194 94),Z7079,(R u94 Z3194 94),(R u94 Z3194 94)⟩⟩,⟨⟨(R u21 (R u1 Z842 1) 21),Z4276,(R u21 (R u1 Z842 1) 21),(R u21 (R u1 Z842 1) 21)⟩,⟨(R Z1628 u30 30),Z5214,(R Z1628 u30 30),(R Z1628 u30 30)⟩,⟨Z2537,(R (R Z6280 u52 52) u116 116),Z2537,Z2537⟩,⟨Z3305,(R Z7230 u104 104),Z3305,Z3305⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3372,Z7282,(R u65 Z23 65)⟩,⟨Z929,Z4326,Z929,Z929⟩,⟨Z1657,Z5333,Z1657,Z1657⟩,⟨(R Z2644 u116 116),(R (R Z6388 u52 52) u116 116),(R Z2644 u116 116),(R Z2644 u116 116)⟩⟩,⟨⟨(R Z349 u72 72),Z3596,(R Z7463 u104 104),(R Z349 u72 72)⟩,⟨(R u21 Z1151 21),Z4504,(R u21 Z1151 21),(R u21 Z1151 21)⟩,⟨(R u37 Z1960 37),Z5496,(R u37 Z1960 37),(R u37 Z1960 37)⟩,⟨Z2855,(R (R Z6907 u70 70) u98 98),Z2855,Z2855⟩⟩,⟨⟨(R u44 Z578 44),Z3824,(R (R Z7684 u52 52) u116 116),(R u44 Z578 44)⟩,⟨Z1331,Z4678,Z1331,Z1331⟩,⟨(R u44 Z2235 44),Z5768,(R u44 Z2235 44),(R u44 Z2235 44)⟩,⟨(R u121 Z2980 121),(R (R (R (R Z7012 u52 52) u70 70) u104 104) u116 116),(R u121 Z2980 121),(R u121 Z2980 121)⟩⟩,⟨⟨Z759,Z4166,Z759,Z759⟩,⟨(R u94 Z1532 94),Z5101,(R u94 Z1532 94),(R u94 Z1532 94)⟩,⟨Z2421,(R Z6090 u70 70),Z2421,Z2421⟩,⟨Z3246,(R Z7134 u98 98),Z3246,Z3246⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3437,Z7315,(R u1 Z43 1)⟩,⟨(R u91 Z973 91),Z4364,(R u91 Z973 91),(R u91 Z973 91)⟩,⟨Z1788,Z5386,Z1788,Z1788⟩,⟨Z2764,(R (R Z6538 u98 98) u104 104),Z2764,Z2764⟩⟩,⟨⟨Z406,Z3644,(R (R Z7508 u52 52) u116 116),Z406⟩,⟨(R Z1197 u85 85),Z4546,(R Z1197 u85 85),(R Z1197 u85 85)⟩,⟨(R u8 Z2026 8),Z5556,(R u8 Z2026 8),(R u8 Z2026 8)⟩,⟨(R Z2884 u52 52),(R Z6929 u70 70),(R Z2884 u52 52),(R Z2884 u52 52)⟩⟩,⟨⟨Z650,Z3874,(R (R (R Z7764 u52 52) u98 98) u116 116),Z650⟩,⟨(R u91 Z1378 91),Z4719,(R u91 Z1378 91),(R u91 Z1378 91)⟩,⟨(R u101 Z2307 101),Z5809,(R u101 Z2307 101),(R u101 Z2307 101)⟩,⟨(R Z3101 u108 108),(R Z7035 u70 70),(R Z3101 u108 108),(R Z3101 u108 108)⟩⟩,⟨⟨Z780,Z4208,Z780,Z780⟩,⟨(R u94 Z1548 94),Z5150,(R u94 Z1548 94),(R u94 Z1548 94)⟩,⟨Z2443,(R (R Z6156 u52 52) u116 116),Z2443,Z2443⟩,⟨Z3271,(R (R Z7169 u52 52) u116 116),Z3271,Z3271⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3493,(R (R (R Z7373 u52 52) u104 104) u116 116),(R u65 Z127 65)⟩,⟨Z1026,Z4408,Z1026,Z1026⟩,⟨(R u37 Z1880 37),Z5427,(R u37 Z1880 37),(R u37 Z1880 37)⟩,⟨Z2793,(R Z6612 u104 104),Z2793,Z2793⟩⟩,⟨⟨Z480,Z3726,Z7555,Z480⟩,⟨Z1214,Z4596,Z1214,Z1214⟩,⟨(R u44 Z2132 44),Z5674,(R u44 Z2132 44),(R u44 Z2132 44)⟩,⟨(R u121 Z2932 121),(R Z6950 u70 70),(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨Z689,Z4064,(R Z7810 u104 104),Z689⟩,⟨(R u27 Z1395 27),Z5022,(R u27 Z1395 27),(R u27 Z1395 27)⟩,⟨Z2345,Z5849,Z2345,Z2345⟩,⟨Z3158,(R (R Z7064 u52 52) u116 116),Z3158,Z3158⟩⟩,⟨⟨Z813,Z4246,Z813,Z813⟩,⟨(R u91 Z1584 91),Z5177,(R u91 Z1584 91),(R u91 Z1584 91)⟩,⟨Z2477,Z6224,Z2477,Z2477⟩,⟨Z3293,Z7199,Z3293,Z3293⟩⟩⟩,⟨⟨⟨(R u101 (R u65 Z238 65) 101),Z3563,(R Z7426 u104 104),(R u101 (R u65 Z238 65) 101)⟩,⟨(R u21 Z1098 21),Z4456,(R u21 Z1098 21),(R u21 Z1098 21)⟩,⟨(R u101 Z1903 101),Z5470,(R u101 Z1903 101),(R u101 Z1903 101)⟩,⟨Z2817,(R Z6886 u70 70),Z2817,Z2817⟩⟩,⟨⟨Z512,Z3780,(R Z7661 u104 104),Z512⟩,⟨Z1245,Z4644,Z1245,Z1245⟩,⟨(R Z2217 u108 108),Z5735,(R Z2217 u108 108),(R Z2217 u108 108)⟩,⟨(R u57 Z2948 57),(R Z6981 u70 70),(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨Z724,Z4124,Z724,Z724⟩,⟨(R u91 Z1428 91),Z5081,(R u91 Z1428 91),(R u91 Z1428 91)⟩,⟨Z2381,(R Z6046 u70 70),Z2381,Z2381⟩,⟨(R u94 Z3199 94),(R Z7087 u104 104),(R u94 Z3199 94),(R u94 Z3199 94)⟩⟩,⟨⟨(R Z878 u85 85),Z4286,(R Z878 u85 85),(R Z878 u85 85)⟩,⟨(R Z1632 u30 30),Z5273,(R Z1632 u30 30),(R Z1632 u30 30)⟩,⟨(R Z2563 u52 52),(R Z6312 u98 98),(R Z2563 u52 52),(R Z2563 u52 52)⟩,⟨Z3309,Z7236,Z3309,Z3309⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3378,(R (R Z7289 u52 52) u116 116),(R u65 Z27 65)⟩,⟨Z933,Z4336,Z933,Z933⟩,⟨(R u101 (R u65 Z1703 65) 101),Z5339,(R u101 (R u65 Z1703 65) 101),(R u101 (R u65 Z1703 65) 101)⟩,⟨(R u37 Z2703 37),(R Z6462 u104 104),(R u37 Z2703 37),(R u37 Z2703 37)⟩⟩,⟨⟨(R u8 Z356 8),Z3616,(R (R Z7475 u52 52) u116 116),(R u8 Z356 8)⟩,⟨(R u21 Z1164 21),Z4516,(R u21 Z1164 21),(R u21 Z1164 21)⟩,⟨(R u37 Z1970 37),Z5505,(R u37 Z1970 37),(R u37 Z1970 37)⟩,⟨Z2859,(R (R (R Z6913 u52 52) u70 70) u116 116),Z2859,Z2859⟩⟩,⟨⟨(R u68 Z602 68),Z3830,(R Z7740 u98 98),(R u68 Z602 68)⟩,⟨(R u94 Z1346 94),Z4686,(R u94 Z1346 94),(R u94 Z1346 94)⟩,⟨(R u44 Z2240 44),Z5784,(R u44 Z2240 44),(R u44 Z2240 44)⟩,⟨(R u57 (R u27 Z3003 27) 57),(R Z7022 u70 70),(R u57 (R u27 Z3003 27) 57),(R u57 (R u27 Z3003 27) 57)⟩⟩,⟨⟨Z765,Z4178,Z765,Z765⟩,⟨(R u94 Z1536 94),Z5112,(R u94 Z1536 94),(R u94 Z1536 94)⟩,⟨Z2431,(R Z6100 u70 70),Z2431,Z2431⟩,⟨Z3258,(R Z7146 u104 104),Z3258,Z3258⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),Z3446,(R Z7333 u98 98),(R u68 (R u65 Z64 65) 68)⟩,⟨(R u91 Z982 91),Z4376,(R u91 Z982 91),(R u91 Z982 91)⟩,⟨Z1814,Z5390,Z1814,Z1814⟩,⟨Z2774,(R Z6552 u98 98),Z2774,Z2774⟩⟩,⟨⟨(R u65 Z437 65),Z3661,(R (R (R Z7527 u52 52) u98 98) u116 116),(R u65 Z437 65)⟩,⟨Z1201,Z4556,Z1201,Z1201⟩,⟨(R u8 Z2031 8),Z5570,(R u8 Z2031 8),(R u8 Z2031 8)⟩,⟨Z2900,(R Z6934 u70 70),Z2900,Z2900⟩⟩,⟨⟨Z669,Z3879,(R (R (R Z7772 u52 52) u104 104) u116 116),Z669⟩,⟨(R u91 Z1382 91),Z4726,(R u91 Z1382 91),(R u91 Z1382 91)⟩,⟨(R u101 Z2316 101),Z5814,(R u101 Z2316 101),(R u101 Z2316 101)⟩,⟨(R u57 Z3106 57),Z7041,(R u57 Z3106 57),(R u57 Z3106 57)⟩⟩,⟨⟨Z789,Z4220,Z789,Z789⟩,⟨(R u94 Z1552 94),Z5155,(R u94 Z1552 94),(R u94 Z1552 94)⟩,⟨(R u44 Z2447 44),Z6180,(R u44 Z2447 44),(R u44 Z2447 44)⟩,⟨Z3275,(R Z7178 u98 98),Z3275,Z3275⟩⟩⟩,⟨⟨⟨(R u68 Z176 68),Z3512,(R (R Z7384 u52 52) u116 116),(R u68 Z176 68)⟩,⟨(R Z1037 u116 116),Z4416,(R Z1037 u116 116),(R Z1037 u116 116)⟩,⟨(R u101 Z1890 101),Z5452,(R u101 Z1890 101),(R u101 Z1890 101)⟩,⟨Z2800,(R (R (R Z6616 u52 52) u104 104) u116 116),Z2800,Z2800⟩⟩,⟨⟨Z488,Z3743,(R (R Z7563 u52 52) u116 116),Z488⟩,⟨(R u8 Z1218 8),Z4604,(R u8 Z1218 8),(R u8 Z1218 8)⟩,⟨(R (R Z2164 u98 98) u108 108),Z5689,(R (R Z2164 u98 98) u108 108),(R (R Z2164 u98 98) u108 108)⟩,⟨(R u121 Z2936 121),(R (R (R Z6955 u52 52) u70 70) u116 116),(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩,⟨⟨(R Z697 u30 30),Z4080,(R (R (R Z7814 u52 52) u104 104) u116 116),(R Z697 u30 30)⟩,⟨(R u27 Z1399 27),Z5039,(R u27 Z1399 27),(R u27 Z1399 27)⟩,⟨Z2353,Z5866,Z2353,Z2353⟩,⟨(R Z3181 u30 30),Z7068,(R Z3181 u30 30),(R Z3181 u30 30)⟩⟩,⟨⟨Z822,Z4254,Z822,Z822⟩,⟨(R u91 Z1591 91),Z5187,(R u91 Z1591 91),(R u91 Z1591 91)⟩,⟨(R Z2485 u104 104),Z6248,(R Z2485 u104 104),(R Z2485 u104 104)⟩,⟨Z3297,Z7209,Z3297,Z3297⟩⟩⟩,⟨⟨⟨(R u8 Z262 8),Z3569,Z7431,(R u8 Z262 8)⟩,⟨(R u21 Z1105 21),Z4468,(R u21 Z1105 21),(R u21 Z1105 21)⟩,⟨(R u37 Z1907 37),Z5477,(R u37 Z1907 37),(R u37 Z1907 37)⟩,⟨Z2827,(R Z6892 u70 70),Z2827,Z2827⟩⟩,⟨⟨(R u91 Z541 91),Z3789,(R Z7665 u104 104),(R u91 Z541 91)⟩,⟨(R Z1251 u72 72),Z4652,(R Z1251 u72 72),(R Z1251 u72 72)⟩,⟨Z2222,Z5748,Z2222,Z2222⟩,⟨(R u57 Z2952 57),(R (R Z6996 u70 70) u98 98),(R u57 Z2952 57),(R u57 Z2952 57)⟩⟩,⟨⟨Z737,Z4132,Z737,Z737⟩,⟨Z1447,Z5086,Z1447,Z1447⟩,⟨Z2392,(R (R Z6062 u70 70) u98 98),Z2392,Z2392⟩,⟨(R u94 Z3203 94),(R Z7108 u98 98),(R u94 Z3203 94),(R u94 Z3203 94)⟩⟩,⟨⟨Z898,Z4296,Z898,Z898⟩,⟨Z1640,Z5283,Z1640,Z1640⟩,⟨(R (R Z2588 u98 98) u116 116),(R (R Z6334 u52 52) u116 116),(R (R Z2588 u98 98) u116 116),(R (R Z2588 u98 98) u116 116)⟩,⟨Z3313,(R (R (R Z7253 u52 52) u98 98) u116 116),Z3313,Z3313⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),Z3321,(R (R (R Z7268 u52 52) u104 104) u116 116),(R u1 Z10 1)⟩,⟨Z911,Z4308,Z911,Z911⟩,⟨(R u94 Z1645 94),Z5312,(R u94 Z1645 94),(R u94 Z1645 94)⟩,⟨(R (R Z2593 u98 98) u116 116),(R Z6362 u98 98),(R (R Z2593 u98 98) u116 116),(R (R Z2593 u98 98) u116 116)⟩⟩,⟨⟨(R u8 Z306 8),Z3577,(R Z7448 u98 98),(R u8 Z306 8)⟩,⟨(R Z1121 u30 30),Z4486,(R Z1121 u30 30),(R Z1121 u30 30)⟩,⟨(R u37 Z1912 37),Z5482,(R u37 Z1912 37),(R u37 Z1912 37)⟩,⟨Z2837,(R Z6898 u70 70),Z2837,Z2837⟩⟩,⟨⟨(R u91 Z554 91),Z3814,Z7676,(R u91 Z554 91)⟩,⟨(R u121 (R u91 Z1284 91) 121),Z4664,(R u121 (R u91 Z1284 91) 121),(R u121 (R u91 Z1284 91) 121)⟩,⟨(R u44 Z2228 44),Z5755,(R u44 Z2228 44),(R u44 Z2228 44)⟩,⟨(R u121 Z2973 121),(R (R Z7001 u70 70) u104 104),(R u121 Z2973 121),(R u121 Z2973 121)⟩⟩,⟨⟨Z751,Z4146,Z751,Z751⟩,⟨(R u94 Z1483 94),Z5093,(R u94 Z1483 94),(R u94 Z1483 94)⟩,⟨Z2406,(R Z6078 u70 70),Z2406,Z2406⟩,⟨Z3233,Z7115,Z3233,Z3233⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3397,(R Z7297 u98 98),(R u65 Z32 65)⟩,⟨(R u27 Z945 27),Z4352,(R u27 Z945 27),(R u27 Z945 27)⟩,⟨Z1735,Z5369,Z1735,Z1735⟩,⟨(R u101 Z2734 101),Z6476,(R u101 Z2734 101),(R u101 Z2734 101)⟩⟩,⟨⟨(R u8 Z367 8),Z3632,(R (R Z7483 u52 52) u116 116),(R u8 Z367 8)⟩,⟨Z1182,Z4530,Z1182,Z1182⟩,⟨(R u101 Z1995 101),Z5530,(R u101 Z1995 101),(R u101 Z1995 101)⟩,⟨Z2868,(R Z6918 u70 70),Z2868,Z2868⟩⟩,⟨⟨Z621,Z3860,(R (R Z7746 u98 98) u104 104),Z621⟩,⟨Z1357,Z4700,Z1357,Z1357⟩,⟨(R u44 Z2249 44),Z5795,(R u44 Z2249 44),(R u44 Z2249 44)⟩,⟨(R u121 (R u91 Z3038 91) 121),(R (R (R Z7027 u52 52) u70 70) u116 116),(R u121 (R u91 Z3038 91) 121),(R u121 (R u91 Z3038 91) 121)⟩⟩,⟨⟨Z773,Z4194,Z773,Z773⟩,⟨(R u94 Z1541 94),Z5135,(R u94 Z1541 94),(R u94 Z1541 94)⟩,⟨(R u44 Z2436 44),Z6124,(R u44 Z2436 44),(R u44 Z2436 44)⟩,⟨Z3264,(R Z7151 u104 104),Z3264,Z3264⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3460,(R (R Z7339 u52 52) u116 116),(R u1 Z101 1)⟩,⟨(R (R Z1012 u4 4) u52 52),Z4392,(R (R Z1012 u4 4) u52 52),(R (R Z1012 u4 4) u52 52)⟩,⟨(R u44 Z1820 44),Z5410,(R u44 Z1820 44),(R u44 Z1820 44)⟩,⟨Z2779,(R Z6564 u98 98),Z2779,Z2779⟩⟩,⟨⟨Z455,Z3670,(R Z7541 u104 104),Z455⟩,⟨Z1206,Z4572,Z1206,Z1206⟩,⟨(R u121 Z2102 121),Z5586,(R u121 Z2102 121),(R u121 Z2102 121)⟩,⟨(R (R Z2910 u104 104) u116 116),(R Z6941 u70 70),(R (R Z2910 u104 104) u116 116),(R (R Z2910 u104 104) u116 116)⟩⟩,⟨⟨Z675,Z3884,(R (R Z7792 u52 52) u116 116),Z675⟩,⟨(R u91 Z1388 91),Z4959,(R u91 Z1388 91),(R u91 Z1388 91)⟩,⟨Z2329,Z5829,Z2329,Z2329⟩,⟨(R u121 Z3136 121),Z7050,(R u121 Z3136 121),(R u121 Z3136 121)⟩⟩,⟨⟨(R u8 Z797 8),Z4230,(R u8 Z797 8),(R u8 Z797 8)⟩,⟨(R u27 Z1560 27),Z5163,(R u27 Z1560 27),(R u27 Z1560 27)⟩,⟨(R u44 Z2452 44),(R Z6202 u104 104),(R u44 Z2452 44),(R u44 Z2452 44)⟩,⟨Z3280,Z7187,Z3280,Z3280⟩⟩⟩,⟨⟨⟨(R (R u68 Z188 68) u72 72),Z3522,Z7399,(R (R u68 Z188 68) u72 72)⟩,⟨(R u21 Z1060 21),Z4436,(R u21 Z1060 21),(R u21 Z1060 21)⟩,⟨(R u101 Z1895 101),Z5461,(R u101 Z1895 101),(R u101 Z1895 101)⟩,⟨Z2805,(R (R Z6674 u52 52) u116 116),Z2805,Z2805⟩⟩,⟨⟨Z504,Z3750,(R (R (R Z7648 u52 52) u98 98) u116 116),Z504⟩,⟨Z1231,Z4620,Z1231,Z1231⟩,⟨(R (R Z2169 u98 98) u108 108),Z5707,(R (R Z2169 u98 98) u108 108),(R (R Z2169 u98 98) u108 108)⟩,⟨(R u121 Z2941 121),(R Z6973 u70 70),(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩,⟨⟨Z704,Z4100,Z7846,Z704⟩,⟨(R u91 Z1421 91),Z5070,(R u91 Z1421 91),(R u91 Z1421 91)⟩,⟨Z2371,(R Z6030 u70 70),Z2371,Z2371⟩,⟨(R u94 Z3188 94),Z7076,(R u94 Z3188 94),(R u94 Z3188 94)⟩⟩,⟨⟨(R Z829 u72 72),Z4268,(R Z829 u72 72),(R Z829 u72 72)⟩,⟨Z1606,Z5192,Z1606,Z1606⟩,⟨(R u121 Z2523 121),(R Z6264 u104 104),(R u121 Z2523 121),(R u121 Z2523 121)⟩,⟨Z3302,Z7214,Z3302,Z3302⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3337,Z7278,(R u65 Z20 65)⟩,⟨Z922,Z4318,Z922,Z922⟩,⟨Z1649,Z5325,Z1649,Z1649⟩,⟨Z2639,Z6378,Z2639,Z2639⟩⟩,⟨⟨Z346,Z3591,(R Z7452 u98 98),Z346⟩,⟨(R u94 Z1139 94),Z4496,(R u94 Z1139 94),(R u94 Z1139 94)⟩,⟨(R u101 Z1939 101),Z5492,(R u101 Z1939 101),(R u101 Z1939 101)⟩,⟨Z2850,(R Z6902 u70 70),Z2850,Z2850⟩⟩,⟨⟨Z560,Z3820,Z7681,Z560⟩,⟨Z1307,Z4672,Z1307,Z1307⟩,⟨(R u44 Z2232 44),Z5763,(R u44 Z2232 44),(R u44 Z2232 44)⟩,⟨(R u121 Z2977 121),(R Z7007 u70 70),(R u121 Z2977 121),(R u121 Z2977 121)⟩⟩,⟨⟨Z755,Z4160,Z755,Z755⟩,⟨(R u94 Z1529 94),Z5098,(R u94 Z1529 94),(R u94 Z1529 94)⟩,⟨Z2415,(R (R (R Z6086 u52 52) u70 70) u116 116),Z2415,Z2415⟩,⟨Z3239,(R (R Z7129 u98 98) u104 104),Z3239,Z3239⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3432,Z7306,(R u1 Z40 1)⟩,⟨(R u91 Z967 91),Z4358,(R u91 Z967 91),(R u91 Z967 91)⟩,⟨Z1773,Z5382,Z1773,Z1773⟩,⟨Z2758,Z6486,Z2758,Z2758⟩⟩,⟨⟨(R u8 (R Z374 u4 4) 8),Z3639,(R Z7504 u104 104),(R u8 (R Z374 u4 4) 8)⟩,⟨Z1194,Z4540,Z1194,Z1194⟩,⟨(R u101 Z1999 101),Z5544,(R u101 Z1999 101),(R u101 Z1999 101)⟩,⟨Z2875,(R Z6926 u70 70),Z2875,Z2875⟩⟩,⟨⟨(R Z640 u5 5),Z3866,(R (R (R Z7759 u52 52) u98 98) u116 116),(R Z640 u5 5)⟩,⟨(R u27 Z1372 27),Z4712,(R u27 Z1372 27),(R u27 Z1372 27)⟩,⟨(R u37 Z2285 37),Z5800,(R u37 Z2285 37),(R u37 Z2285 37)⟩,⟨(R Z3074 u52 52),(R (R (R Z7032 u52 52) u70 70) u116 116),(R Z3074 u52 52),(R Z3074 u52 52)⟩⟩,⟨⟨Z777,Z4202,Z777,Z777⟩,⟨(R u94 Z1545 94),Z5144,(R u94 Z1545 94),(R u94 Z1545 94)⟩,⟨(R u44 Z2440 44),Z6146,(R u44 Z2440 44),(R u44 Z2440 44)⟩,⟨Z3268,(R (R Z7163 u52 52) u116 116),Z3268,Z3268⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),Z3488,(R (R (R Z7358 u52 52) u98 98) u116 116),(R u68 (R u65 Z118 65) 68)⟩,⟨Z1016,Z4400,Z1016,Z1016⟩,⟨(R u37 Z1875 37),Z5420,(R u37 Z1875 37),(R u37 Z1875 37)⟩,⟨Z2790,(R Z6606 u104 104),Z2790,Z2790⟩⟩,⟨⟨Z472,Z3692,(R Z7545 u104 104),Z472⟩,⟨(R u8 Z1211 8),Z4588,(R u8 Z1211 8),(R u8 Z1211 8)⟩,⟨Z2117,Z5670,Z2117,Z2117⟩,⟨(R u57 Z2929 57),(R Z6945 u70 70),(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨Z682,Z4054,(R Z7806 u104 104),Z682⟩,⟨(R u91 Z1392 91),Z5005,(R u91 Z1392 91),(R u91 Z1392 91)⟩,⟨Z2341,Z5841,Z2341,Z2341⟩,⟨(R u121 Z3144 121),(R Z7058 u98 98),(R u121 Z3144 121),(R u121 Z3144 121)⟩⟩,⟨⟨Z807,Z4240,Z807,Z807⟩,⟨(R u27 Z1570 27),Z5174,(R u27 Z1570 27),(R u27 Z1570 27)⟩,⟨Z2464,(R (R Z6218 u52 52) u116 116),Z2464,Z2464⟩,⟨Z3284,(R Z7194 u104 104),Z3284,Z3284⟩⟩⟩,⟨⟨⟨(R (R u68 Z192 68) u72 72),Z3533,(R (R Z7407 u52 52) u116 116),(R (R u68 Z192 68) u72 72)⟩,⟨(R u21 (R Z1068 u5 5) 21),Z4446,(R u21 (R Z1068 u5 5) 21),(R u21 (R Z1068 u5 5) 21)⟩,⟨(R u101 Z1899 101),Z5465,(R u101 Z1899 101),(R u101 Z1899 101)⟩,⟨Z2811,(R (R Z6696 u52 52) u116 116),Z2811,Z2811⟩⟩,⟨⟨Z509,Z3756,Z7655,Z509⟩,⟨Z1238,Z4628,Z1238,Z1238⟩,⟨Z2207,Z5713,Z2207,Z2207⟩,⟨(R u121 Z2945 121),(R (R (R Z6978 u52 52) u70 70) u116 116),(R u121 Z2945 121),(R u121 Z2945 121)⟩⟩,⟨⟨(R u94 Z713 94),Z4116,(R u94 Z713 94),(R u94 Z713 94)⟩,⟨(R u91 Z1425 91),Z5076,(R u91 Z1425 91),(R u91 Z1425 91)⟩,⟨Z2378,(R Z6040 u70 70),Z2378,Z2378⟩,⟨Z3196,Z7081,Z3196,Z3196⟩⟩,⟨⟨(R u65 Z859 65),Z4278,(R u65 Z859 65),(R u65 Z859 65)⟩,⟨(R Z1629 u30 30),Z5215,(R Z1629 u30 30),(R Z1629 u30 30)⟩,⟨Z2541,Z6302,Z2541,Z2541⟩,⟨Z3306,Z7232,Z3306,Z3306⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3373,Z7286,(R u65 Z24 65)⟩,⟨Z930,Z4328,Z930,Z930⟩,⟨(R u37 (R u1 Z1666 1) 37),Z5334,(R u37 (R u1 Z1666 1) 37),(R u37 (R u1 Z1666 1) 37)⟩,⟨(R Z2645 u116 116),Z6390,(R Z2645 u116 116),(R Z2645 u116 116)⟩⟩,⟨⟨(R Z350 u72 72),Z3613,(R (R (R Z7464 u52 52) u104 104) u116 116),(R Z350 u72 72)⟩,⟨(R u21 Z1152 21),Z4506,(R u21 Z1152 21),(R u21 Z1152 21)⟩,⟨(R u37 Z1961 37),Z5501,(R u37 Z1961 37),(R u37 Z1961 37)⟩,⟨Z2856,(R (R Z6909 u70 70) u104 104),Z2856,Z2856⟩⟩,⟨⟨(R Z586 u4 4),Z3825,Z7685,(R Z586 u4 4)⟩,⟨(R Z1332 u30 30),Z4680,(R Z1332 u30 30),(R Z1332 u30 30)⟩,⟨(R u44 Z2236 44),Z5771,(R u44 Z2236 44),(R u44 Z2236 44)⟩,⟨(R u121 Z2981 121),(R (R Z7013 u70 70) u104 104),(R u121 Z2981 121),(R u121 Z2981 121)⟩⟩,⟨⟨Z760,Z4168,Z760,Z760⟩,⟨(R u94 Z1533 94),Z5106,(R u94 Z1533 94),(R u94 Z1533 94)⟩,⟨Z2427,(R Z6092 u70 70),Z2427,Z2427⟩,⟨Z3251,(R Z7135 u98 98),Z3251,Z3251⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3441,(R (R Z7316 u52 52) u116 116),(R u1 Z44 1)⟩,⟨(R u91 Z977 91),Z4368,(R u91 Z977 91),(R u91 Z977 91)⟩,⟨Z1799,Z5387,Z1799,Z1799⟩,⟨Z2766,(R (R Z6540 u98 98) u104 104),Z2766,Z2766⟩⟩,⟨⟨(R u1 Z411 1),Z3645,Z7509,(R u1 Z411 1)⟩,⟨(R Z1198 u85 85),Z4548,(R Z1198 u85 85),(R Z1198 u85 85)⟩,⟨(R u8 Z2027 8),Z5557,(R u8 Z2027 8),(R u8 Z2027 8)⟩,⟨Z2887,(R Z6930 u70 70),Z2887,Z2887⟩⟩,⟨⟨Z665,Z3875,(R (R (R Z7765 u52 52) u98 98) u116 116),Z665⟩,⟨(R u91 Z1379 91),Z4720,(R u91 Z1379 91),(R u91 Z1379 91)⟩,⟨(R u101 Z2310 101),Z5811,(R u101 Z2310 101),(R u101 Z2310 101)⟩,⟨(R (R Z3102 u108 108) u116 116),Z7037,(R (R Z3102 u108 108) u116 116),(R (R Z3102 u108 108) u116 116)⟩⟩,⟨⟨Z783,Z4210,Z783,Z783⟩,⟨(R u94 Z1549 94),Z5151,(R u94 Z1549 94),(R u94 Z1549 94)⟩,⟨Z2444,Z6158,Z2444,Z2444⟩,⟨Z3272,Z7170,Z3272,Z3272⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3495,(R Z7374 u104 104),(R u65 Z129 65)⟩,⟨(R u68 Z1027 68),Z4410,(R u68 Z1027 68),(R u68 Z1027 68)⟩,⟨(R u37 Z1885 37),Z5428,(R u37 Z1885 37),(R u37 Z1885 37)⟩,⟨Z2794,(R (R (R Z6613 u52 52) u104 104) u116 116),Z2794,Z2794⟩⟩,⟨⟨Z481,Z3727,(R (R Z7557 u52 52) u116 116),Z481⟩,⟨(R u8 Z1215 8),Z4598,(R u8 Z1215 8),(R u8 Z1215 8)⟩,⟨Z2135,Z5676,Z2135,Z2135⟩,⟨(R u121 Z2933 121),(R (R Z6951 u70 70) u104 104),(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨(R Z692 u30 30),Z4068,(R Z7811 u104 104),(R Z692 u30 30)⟩,⟨(R u27 Z1396 27),Z5026,(R u27 Z1396 27),(R u27 Z1396 27)⟩,⟨Z2348,Z5850,Z2348,Z2348⟩,⟨Z3160,Z7065,Z3160,Z3160⟩⟩,⟨⟨Z815,Z4248,Z815,Z815⟩,⟨(R u91 Z1585 91),Z5181,(R u91 Z1585 91),(R u91 Z1585 91)⟩,⟨(R (R Z2482 u104 104) u108 108),Z6238,(R (R Z2482 u104 104) u108 108),(R (R Z2482 u104 104) u108 108)⟩,⟨Z3294,Z7203,Z3294,Z3294⟩⟩⟩,⟨⟨⟨(R u8 Z258 8),Z3564,Z7428,(R u8 Z258 8)⟩,⟨(R u21 Z1099 21),Z4460,(R u21 Z1099 21),(R u21 Z1099 21)⟩,⟨(R u101 Z1904 101),Z5474,(R u101 Z1904 101),(R u101 Z1904 101)⟩,⟨Z2821,(R Z6887 u70 70),Z2821,Z2821⟩⟩,⟨⟨(R u27 Z518 27),Z3783,(R Z7662 u104 104),(R u27 Z518 27)⟩,⟨(R Z1248 u72 72),Z4646,(R Z1248 u72 72),(R Z1248 u72 72)⟩,⟨(R Z2219 u108 108),Z5736,(R Z2219 u108 108),(R Z2219 u108 108)⟩,⟨(R u57 Z2949 57),(R (R Z6992 u70 70) u98 98),(R u57 Z2949 57),(R u57 Z2949 57)⟩⟩,⟨⟨Z726,Z4126,Z726,Z726⟩,⟨(R u91 Z1429 91),Z5083,(R u91 Z1429 91),(R u91 Z1429 91)⟩,⟨Z2382,(R Z6048 u70 70),Z2382,Z2382⟩,⟨(R u94 Z3200 94),Z7089,(R u94 Z3200 94),(R u94 Z3200 94)⟩⟩,⟨⟨Z883,Z4288,Z883,Z883⟩,⟨(R u94 Z1634 94),Z5278,(R u94 Z1634 94),(R u94 Z1634 94)⟩,⟨(R Z2565 u52 52),(R Z6318 u104 104),(R Z2565 u52 52),(R Z2565 u52 52)⟩,⟨Z3310,(R Z7248 u98 98),Z3310,Z3310⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3380,Z7290,(R u65 Z28 65)⟩,⟨Z934,Z4342,Z934,Z934⟩,⟨(R u101 (R u65 Z1704 65) 101),Z5354,(R u101 (R u65 Z1704 65) 101),(R u101 (R u65 Z1704 65) 101)⟩,⟨(R u37 (R u21 Z2710 21) 37),(R Z6464 u104 104),(R u37 (R u21 Z2710 21) 37),(R u37 (R u21 Z2710 21) 37)⟩⟩,⟨⟨(R u8 Z357 8),Z3617,Z7476,(R u8 Z357 8)⟩,⟨Z1167,Z4520,Z1167,Z1167⟩,⟨(R u37 Z1971 37),Z5506,(R u37 Z1971 37),(R u37 Z1971 37)⟩,⟨Z2861,(R Z6914 u70 70),Z2861,Z2861⟩⟩,⟨⟨(R u68 Z605 68),Z3835,(R (R Z7742 u98 98) u104 104),(R u68 Z605 68)⟩,⟨Z1347,Z4688,Z1347,Z1347⟩,⟨(R u44 Z2242 44),Z5785,(R u44 Z2242 44),(R u44 Z2242 44)⟩,⟨(R u57 (R u27 Z3012 27) 57),(R (R (R Z7023 u52 52) u70 70) u116 116),(R u57 (R u27 Z3012 27) 57),(R u57 (R u27 Z3012 27) 57)⟩⟩,⟨⟨Z768,Z4180,Z768,Z768⟩,⟨(R u94 Z1537 94),Z5113,(R u94 Z1537 94),(R u94 Z1537 94)⟩,⟨Z2432,Z6102,Z2432,Z2432⟩,⟨Z3259,(R Z7147 u104 104),Z3259,Z3259⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3447,Z7334,(R u65 Z69 65)⟩,⟨Z985,Z4378,Z985,Z985⟩,⟨Z1815,Z5394,Z1815,Z1815⟩,⟨Z2775,(R (R (R Z6554 u52 52) u98 98) u116 116),Z2775,Z2775⟩⟩,⟨⟨(R u65 Z441 65),Z3663,(R Z7528 u98 98),(R u65 Z441 65)⟩,⟨Z1202,Z4560,Z1202,Z1202⟩,⟨Z2032,Z5579,Z2032,Z2032⟩,⟨(R (R Z2906 u104 104) u116 116),(R (R Z6936 u70 70) u98 98),(R (R Z2906 u104 104) u116 116),(R (R Z2906 u104 104) u116 116)⟩⟩,⟨⟨Z670,Z3880,(R Z7773 u104 104),Z670⟩,⟨(R u91 Z1383 91),Z4728,(R u91 Z1383 91),(R u91 Z1383 91)⟩,⟨(R u101 Z2317 101),Z5815,(R u101 Z2317 101),(R u101 Z2317 101)⟩,⟨(R u57 Z3112 57),(R Z7043 u98 98),(R u57 Z3112 57),(R u57 Z3112 57)⟩⟩,⟨⟨(R u8 Z791 8),Z4222,(R u8 Z791 8),(R u8 Z791 8)⟩,⟨Z1553,Z5158,Z1553,Z1553⟩,⟨(R u44 Z2448 44),Z6186,(R u44 Z2448 44),(R u44 Z2448 44)⟩,⟨Z3276,(R Z7180 u104 104),Z3276,Z3276⟩⟩⟩,⟨⟨⟨(R u68 Z181 68),Z3515,Z7390,(R u68 Z181 68)⟩,⟨(R u21 Z1044 21),Z4420,(R u21 Z1044 21),(R u21 Z1044 21)⟩,⟨(R u101 Z1891 101),Z5454,(R u101 Z1891 101),(R u101 Z1891 101)⟩,⟨Z2801,(R Z6618 u104 104),Z2801,Z2801⟩⟩,⟨⟨Z497,Z3745,(R Z7643 u98 98),Z497⟩,⟨(R u8 Z1220 8),Z4608,(R u8 Z1220 8),(R u8 Z1220 8)⟩,⟨(R (R Z2165 u98 98) u108 108),Z5691,(R (R Z2165 u98 98) u108 108),(R (R Z2165 u98 98) u108 108)⟩,⟨(R u121 Z2937 121),(R Z6956 u70 70),(R u121 Z2937 121),(R u121 Z2937 121)⟩⟩,⟨⟨Z698,Z4088,(R Z7815 u104 104),Z698⟩,⟨(R u27 Z1400 27),Z5065,(R u27 Z1400 27),(R u27 Z1400 27)⟩,⟨Z2354,Z5869,Z2354,Z2354⟩,⟨(R Z3182 u30 30),Z7070,(R Z3182 u30 30),(R Z3182 u30 30)⟩⟩,⟨⟨(R Z824 u72 72),Z4256,(R Z824 u72 72),(R Z824 u72 72)⟩,⟨(R u91 Z1592 91),Z5188,(R u91 Z1592 91),(R u91 Z1592 91)⟩,⟨(R (R Z2486 u104 104) u108 108),(R Z6254 u98 98),(R (R Z2486 u104 104) u108 108),(R (R Z2486 u104 104) u108 108)⟩,⟨Z3298,Z7210,Z3298,Z3298⟩⟩⟩,⟨⟨⟨(R u8 Z263 8),Z3570,Z7432,(R u8 Z263 8)⟩,⟨Z1107,Z4470,Z1107,Z1107⟩,⟨(R u37 Z1908 37),Z5478,(R u37 Z1908 37),(R u37 Z1908 37)⟩,⟨Z2830,(R (R Z6893 u70 70) u104 104),Z2830,Z2830⟩⟩,⟨⟨(R u91 Z544 91),Z3792,(R Z7666 u104 104),(R u91 Z544 91)⟩,⟨(R Z1252 u72 72),Z4656,(R Z1252 u72 72),(R Z1252 u72 72)⟩,⟨(R u44 Z2224 44),Z5749,(R u44 Z2224 44),(R u44 Z2224 44)⟩,⟨(R u57 Z2953 57),(R (R (R (R Z6997 u52 52) u70 70) u98 98) u116 116),(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨Z739,Z4134,Z739,Z739⟩,⟨(R u21 Z1461 21),Z5087,(R u21 Z1461 21),(R u21 Z1461 21)⟩,⟨Z2401,(R (R Z6064 u70 70) u98 98),Z2401,Z2401⟩,⟨(R u94 Z3204 94),Z7109,(R u94 Z3204 94),(R u94 Z3204 94)⟩⟩,⟨⟨Z901,Z4298,Z901,Z901⟩,⟨Z1641,Z5294,Z1641,Z1641⟩,⟨(R Z2589 u116 116),(R (R Z6336 u52 52) u116 116),(R Z2589 u116 116),(R Z2589 u116 116)⟩,⟨Z3314,(R Z7254 u98 98),Z3314,Z3314⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z3325,(R Z7269 u104 104),(R u1 Z15 1)⟩,⟨Z913,Z4312,Z913,Z913⟩,⟨(R u94 Z1646 94),Z5318,(R u94 Z1646 94),(R u94 Z1646 94)⟩,⟨Z2594,(R Z6364 u98 98),Z2594,Z2594⟩⟩,⟨⟨(R u8 Z308 8),Z3578,(R (R (R Z7449 u52 52) u98 98) u116 116),(R u8 Z308 8)⟩,⟨(R u94 Z1132 94),Z4488,(R u94 Z1132 94),(R u94 Z1132 94)⟩,⟨(R u37 Z1913 37),Z5487,(R u37 Z1913 37),(R u37 Z1913 37)⟩,⟨Z2839,(R Z6899 u70 70),Z2839,Z2839⟩⟩,⟨⟨(R u91 Z555 91),Z3816,Z7677,(R u91 Z555 91)⟩,⟨(R u121 (R u91 Z1293 91) 121),Z4666,(R u121 (R u91 Z1293 91) 121),(R u121 (R u91 Z1293 91) 121)⟩,⟨(R u44 Z2229 44),Z5756,(R u44 Z2229 44),(R u44 Z2229 44)⟩,⟨(R u121 Z2974 121),(R Z7003 u70 70),(R u121 Z2974 121),(R u121 Z2974 121)⟩⟩,⟨⟨Z752,Z4148,Z752,Z752⟩,⟨(R Z1499 u85 85),Z5095,(R Z1499 u85 85),(R Z1499 u85 85)⟩,⟨Z2407,(R Z6080 u70 70),Z2407,Z2407⟩,⟨Z3234,Z7116,Z3234,Z3234⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3412,Z7301,(R u65 Z33 65)⟩,⟨(R u27 Z954 27),Z4354,(R u27 Z954 27),(R u27 Z954 27)⟩,⟨Z1736,Z5370,Z1736,Z1736⟩,⟨(R u101 Z2740 101),(R (R Z6480 u52 52) u116 116),(R u101 Z2740 101),(R u101 Z2740 101)⟩⟩,⟨⟨(R u8 Z368 8),Z3633,(R (R Z7484 u52 52) u116 116),(R u8 Z368 8)⟩,⟨Z1183,Z4532,Z1183,Z1183⟩,⟨(R u101 Z1996 101),Z5538,(R u101 Z1996 101),(R u101 Z1996 101)⟩,⟨Z2869,(R Z6920 u70 70),Z2869,Z2869⟩⟩,⟨⟨Z628,Z3861,(R (R Z7747 u98 98) u104 104),Z628⟩,⟨(R u27 Z1363 27),Z4704,(R u27 Z1363 27),(R u27 Z1363 27)⟩,⟨Z2276,Z5796,Z2276,Z2276⟩,⟨(R u121 (R u91 Z3040 91) 121),(R Z7029 u70 70),(R u121 (R u91 Z3040 91) 121),(R u121 (R u91 Z3040 91) 121)⟩⟩,⟨⟨Z774,Z4196,Z774,Z774⟩,⟨(R u94 Z1542 94),Z5136,(R u94 Z1542 94),(R u94 Z1542 94)⟩,⟨Z2437,(R Z6130 u98 98),Z2437,Z2437⟩,⟨Z3265,Z7158,Z3265,Z3265⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),Z3463,Z7341,(R u68 (R u65 Z115 65) 68)⟩,⟨(R (R Z1013 u4 4) u52 52),Z4394,(R (R Z1013 u4 4) u52 52),(R (R Z1013 u4 4) u52 52)⟩,⟨(R u44 Z1823 44),Z5413,(R u44 Z1823 44),(R u44 Z1823 44)⟩,⟨Z2780,(R Z6570 u104 104),Z2780,Z2780⟩⟩,⟨⟨Z459,Z3689,(R (R (R Z7542 u52 52) u104 104) u116 116),Z459⟩,⟨(R u8 Z1207 8),Z4576,(R u8 Z1207 8),(R u8 Z1207 8)⟩,⟨(R u121 Z2106 121),Z5601,(R u121 Z2106 121),(R u121 Z2106 121)⟩,⟨(R (R Z2911 u104 104) u116 116),(R (R (R Z6942 u52 52) u70 70) u116 116),(R (R Z2911 u104 104) u116 116),(R (R Z2911 u104 104) u116 116)⟩⟩,⟨⟨Z676,Z3886,(R Z7803 u104 104),Z676⟩,⟨(R u91 Z1389 91),Z4960,(R u91 Z1389 91),(R u91 Z1389 91)⟩,⟨Z2332,Z5831,Z2332,Z2332⟩,⟨(R u121 Z3138 121),Z7052,(R u121 Z3138 121),(R u121 Z3138 121)⟩⟩,⟨⟨Z800,Z4232,Z800,Z800⟩,⟨(R u27 Z1564 27),Z5165,(R u27 Z1564 27),(R u27 Z1564 27)⟩,⟨(R u44 Z2453 44),(R Z6204 u104 104),(R u44 Z2453 44),(R u44 Z2453 44)⟩,⟨Z3281,Z7188,Z3281,Z3281⟩⟩⟩,⟨⟨⟨(R (R u68 Z189 68) u72 72),Z3524,(R Z7401 u98 98),(R (R u68 Z189 68) u72 72)⟩,⟨(R u21 (R Z1065 u5 5) 21),Z4440,(R u21 (R Z1065 u5 5) 21),(R u21 (R Z1065 u5 5) 21)⟩,⟨(R u101 Z1896 101),Z5462,(R u101 Z1896 101),(R u101 Z1896 101)⟩,⟨Z2806,(R (R Z6676 u52 52) u116 116),Z2806,Z2806⟩⟩,⟨⟨Z506,Z3752,(R Z7649 u98 98),Z506⟩,⟨Z1232,Z4622,Z1232,Z1232⟩,⟨Z2170,Z5708,Z2170,Z2170⟩,⟨(R u121 Z2942 121),(R (R Z6974 u70 70) u104 104),(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨(R u94 Z707 94),Z4108,Z7847,(R u94 Z707 94)⟩,⟨(R u91 Z1422 91),Z5072,(R u91 Z1422 91),(R u91 Z1422 91)⟩,⟨Z2374,(R Z6032 u70 70),Z2374,Z2374⟩,⟨Z3192,Z7077,Z3192,Z3192⟩⟩,⟨⟨Z830,Z4270,Z830,Z830⟩,⟨Z1626,Z5194,Z1626,Z1626⟩,⟨(R u121 Z2525 121),Z6276,(R u121 Z2525 121),(R u121 Z2525 121)⟩,⟨Z3303,(R Z7228 u98 98),Z3303,Z3303⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3339,(R (R Z7279 u52 52) u116 116),(R u65 Z21 65)⟩,⟨Z924,Z4320,Z924,Z924⟩,⟨Z1651,Z5328,Z1651,Z1651⟩,⟨(R Z2641 u116 116),Z6384,(R Z2641 u116 116),(R Z2641 u116 116)⟩⟩,⟨⟨(R Z347 u72 72),Z3593,(R (R Z7457 u52 52) u116 116),(R Z347 u72 72)⟩,⟨(R (R Z1144 u70 70) u85 85),Z4500,(R (R Z1144 u70 70) u85 85),(R (R Z1144 u70 70) u85 85)⟩,⟨Z1958,Z5493,Z1958,Z1958⟩,⟨Z2853,(R Z6903 u70 70),Z2853,Z2853⟩⟩,⟨⟨Z565,Z3822,(R (R Z7682 u52 52) u116 116),Z565⟩,⟨(R Z1329 u30 30),Z4674,(R Z1329 u30 30),(R Z1329 u30 30)⟩,⟨(R u44 Z2233 44),Z5764,(R u44 Z2233 44),(R u44 Z2233 44)⟩,⟨(R u121 Z2978 121),(R (R Z7010 u70 70) u104 104),(R u121 Z2978 121),(R u121 Z2978 121)⟩⟩,⟨⟨Z757,Z4162,Z757,Z757⟩,⟨(R u94 Z1530 94),Z5099,(R u94 Z1530 94),(R u94 Z1530 94)⟩,⟨Z2418,(R (R (R Z6087 u52 52) u70 70) u116 116),Z2418,Z2418⟩,⟨Z3240,(R Z7131 u98 98),Z3240,Z3240⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3433,Z7308,(R u1 Z41 1)⟩,⟨(R u91 Z970 91),Z4360,(R u91 Z970 91),(R u91 Z970 91)⟩,⟨Z1786,Z5383,Z1786,Z1786⟩,⟨Z2760,Z6488,Z2760,Z2760⟩⟩,⟨⟨(R u8 (R Z378 u4 4) 8),Z3641,Z7506,(R u8 (R Z378 u4 4) 8)⟩,⟨(R Z1195 u85 85),Z4542,(R Z1195 u85 85),(R Z1195 u85 85)⟩,⟨(R u101 Z2000 101),Z5552,(R u101 Z2000 101),(R u101 Z2000 101)⟩,⟨Z2879,(R Z6927 u70 70),Z2879,Z2879⟩⟩,⟨⟨(R Z643 u5 5),Z3868,(R Z7762 u98 98),(R Z643 u5 5)⟩,⟨(R u27 Z1374 27),Z4714,(R u27 Z1374 27),(R u27 Z1374 27)⟩,⟨(R u37 Z2291 37),Z5805,(R u37 Z2291 37),(R u37 Z2291 37)⟩,⟨(R (R Z3099 u108 108) u116 116),(R (R (R Z7033 u52 52) u70 70) u116 116),(R (R Z3099 u108 108) u116 116),(R (R Z3099 u108 108) u116 116)⟩⟩,⟨⟨Z778,Z4204,Z778,Z778⟩,⟨(R u94 Z1546 94),Z5148,(R u94 Z1546 94),(R u94 Z1546 94)⟩,⟨(R u44 Z2441 44),Z6152,(R u44 Z2441 44),(R u44 Z2441 44)⟩,⟨Z3269,(R (R Z7167 u52 52) u116 116),Z3269,Z3269⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3489,(R Z7371 u104 104),(R u65 Z125 65)⟩,⟨(R u68 Z1018 68),Z4404,(R u68 Z1018 68),(R u68 Z1018 68)⟩,⟨(R u37 Z1876 37),Z5424,(R u37 Z1876 37),(R u37 Z1876 37)⟩,⟨Z2791,(R Z6608 u104 104),Z2791,Z2791⟩⟩,⟨⟨Z475,Z3694,(R (R Z7553 u52 52) u116 116),Z475⟩,⟨Z1212,Z4592,Z1212,Z1212⟩,⟨(R u44 Z2128 44),Z5672,(R u44 Z2128 44),(R u44 Z2128 44)⟩,⟨(R u121 Z2930 121),(R Z6947 u70 70),(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨Z684,Z4056,(R Z7807 u104 104),Z684⟩,⟨(R u91 Z1393 91),Z5006,(R u91 Z1393 91),(R u91 Z1393 91)⟩,⟨Z2342,Z5847,Z2342,Z2342⟩,⟨(R u121 Z3150 121),(R Z7060 u104 104),(R u121 Z3150 121),(R u121 Z3150 121)⟩⟩,⟨⟨Z809,Z4242,Z809,Z809⟩,⟨(R u27 Z1571 27),Z5175,(R u27 Z1571 27),(R u27 Z1571 27)⟩,⟨Z2465,(R (R Z6220 u52 52) u116 116),Z2465,Z2465⟩,⟨Z3291,Z7196,Z3291,Z3291⟩⟩⟩,⟨⟨⟨(R (R u68 Z193 68) u72 72),Z3536,Z7408,(R (R u68 Z193 68) u72 72)⟩,⟨Z1095,Z4448,Z1095,Z1095⟩,⟨(R u101 Z1901 101),Z5466,(R u101 Z1901 101),(R u101 Z1901 101)⟩,⟨Z2813,(R Z6884 u70 70),Z2813,Z2813⟩⟩,⟨⟨Z510,Z3763,(R (R Z7656 u52 52) u116 116),Z510⟩,⟨Z1240,Z4636,Z1240,Z1240⟩,⟨Z2211,Z5718,Z2211,Z2211⟩,⟨Z2946,(R Z6979 u70 70),Z2946,Z2946⟩⟩,⟨⟨(R u94 Z716 94),Z4120,(R u94 Z716 94),(R u94 Z716 94)⟩,⟨(R u91 Z1426 91),Z5078,(R u91 Z1426 91),(R u91 Z1426 91)⟩,⟨Z2379,(R Z6042 u70 70),Z2379,Z2379⟩,⟨(R u94 Z3197 94),Z7083,(R u94 Z3197 94),(R u94 Z3197 94)⟩⟩,⟨⟨(R u65 Z866 65),Z4280,(R u65 Z866 65),(R u65 Z866 65)⟩,⟨(R Z1630 u30 30),Z5221,(R Z1630 u30 30),(R Z1630 u30 30)⟩,⟨Z2560,Z6304,Z2560,Z2560⟩,⟨Z3307,Z7233,Z3307,Z3307⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3375,(R (R Z7287 u52 52) u116 116),(R u65 Z25 65)⟩,⟨Z931,Z4332,Z931,Z931⟩,⟨(R u37 (R u1 Z1672 1) 37),Z5337,(R u37 (R u1 Z1672 1) 37),(R u37 (R u1 Z1672 1) 37)⟩,⟨Z2646,(R Z6454 u98 98),Z2646,Z2646⟩⟩,⟨⟨Z352,Z3614,(R Z7467 u104 104),Z352⟩,⟨Z1154,Z4508,Z1154,Z1154⟩,⟨(R u37 Z1962 37),Z5503,(R u37 Z1962 37),(R u37 Z1962 37)⟩,⟨Z2857,(R Z6911 u70 70),Z2857,Z2857⟩⟩,⟨⟨(R u68 Z593 68),Z3828,(R (R Z7733 u98 98) u104 104),(R u68 Z593 68)⟩,⟨(R u94 Z1344 94),Z4682,(R u94 Z1344 94),(R u94 Z1344 94)⟩,⟨(R u44 Z2237 44),Z5775,(R u44 Z2237 44),(R u44 Z2237 44)⟩,⟨(R u121 Z2982 121),(R (R Z7014 u70 70) u104 104),(R u121 Z2982 121),(R u121 Z2982 121)⟩⟩,⟨⟨Z761,Z4172,Z761,Z761⟩,⟨(R u94 Z1534 94),Z5108,(R u94 Z1534 94),(R u94 Z1534 94)⟩,⟨Z2429,(R Z6094 u70 70),Z2429,Z2429⟩,⟨Z3253,(R Z7137 u104 104),Z3253,Z3253⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3443,Z7317,(R u1 Z45 1)⟩,⟨(R u91 Z979 91),Z4372,(R u91 Z979 91),(R u91 Z979 91)⟩,⟨Z1812,Z5388,Z1812,Z1812⟩,⟨Z2768,(R Z6546 u98 98),Z2768,Z2768⟩⟩,⟨⟨(R u1 Z417 1),Z3647,(R (R Z7523 u98 98) u104 104),(R u1 Z417 1)⟩,⟨Z1199,Z4550,Z1199,Z1199⟩,⟨(R u8 Z2029 8),Z5568,(R u8 Z2029 8),(R u8 Z2029 8)⟩,⟨Z2889,(R Z6931 u70 70),Z2889,Z2889⟩⟩,⟨⟨Z666,Z3876,(R Z7766 u98 98),Z666⟩,⟨(R u91 Z1380 91),Z4722,(R u91 Z1380 91),(R u91 Z1380 91)⟩,⟨(R u101 Z2311 101),Z5812,(R u101 Z2311 101),(R u101 Z2311 101)⟩,⟨(R (R Z3103 u108 108) u116 116),Z7038,(R (R Z3103 u108 108) u116 116),(R (R Z3103 u108 108) u116 116)⟩⟩,⟨⟨(R u8 Z785 8),Z4212,(R u8 Z785 8),(R u8 Z785 8)⟩,⟨(R u94 Z1550 94),Z5153,(R u94 Z1550 94),(R u94 Z1550 94)⟩,⟨Z2445,Z6176,Z2445,Z2445⟩,⟨Z3273,Z7173,Z3273,Z3273⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3508,(R Z7376 u104 104),(R u65 Z130 65)⟩,⟨(R u68 Z1029 68),Z4412,(R u68 Z1029 68),(R u68 Z1029 68)⟩,⟨(R u37 (R Z1888 u5 5) 37),Z5429,(R u37 (R Z1888 u5 5) 37),(R u37 (R Z1888 u5 5) 37)⟩,⟨Z2796,(R (R (R Z6614 u52 52) u104 104) u116 116),Z2796,Z2796⟩⟩,⟨⟨Z483,Z3729,(R (R Z7561 u52 52) u116 116),Z483⟩,⟨Z1216,Z4600,Z1216,Z1216⟩,⟨Z2150,Z5677,Z2150,Z2150⟩,⟨(R u121 Z2934 121),(R Z6953 u70 70),(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨(R Z694 u30 30),Z4072,(R (R (R Z7812 u52 52) u104 104) u116 116),(R Z694 u30 30)⟩,⟨(R u27 Z1397 27),Z5029,(R u27 Z1397 27),(R u27 Z1397 27)⟩,⟨Z2350,Z5851,Z2350,Z2350⟩,⟨Z3172,Z7066,Z3172,Z3172⟩⟩,⟨⟨Z816,Z4250,Z816,Z816⟩,⟨(R u91 Z1586 91),Z5184,(R u91 Z1586 91),(R u91 Z1586 91)⟩,⟨(R (R Z2483 u104 104) u108 108),Z6240,(R (R Z2483 u104 104) u108 108),(R (R Z2483 u104 104) u108 108)⟩,⟨Z3295,(R Z7205 u98 98),Z3295,Z3295⟩⟩⟩,⟨⟨⟨(R u8 Z259 8),Z3566,Z7429,(R u8 Z259 8)⟩,⟨(R u21 Z1101 21),Z4462,(R u21 Z1101 21),(R u21 Z1101 21)⟩,⟨Z1905,Z5475,Z1905,Z1905⟩,⟨Z2824,(R Z6889 u70 70),Z2824,Z2824⟩⟩,⟨⟨(R u27 Z522 27),Z3786,(R (R (R Z7663 u52 52) u104 104) u116 116),(R u27 Z522 27)⟩,⟨Z1249,Z4648,Z1249,Z1249⟩,⟨(R Z2220 u108 108),Z5737,(R Z2220 u108 108),(R Z2220 u108 108)⟩,⟨(R u57 Z2950 57),(R (R (R Z6993 u70 70) u98 98) u104 104),(R u57 Z2950 57),(R u57 Z2950 57)⟩⟩,⟨⟨Z728,Z4128,Z728,Z728⟩,⟨(R u91 Z1430 91),Z5084,(R u91 Z1430 91),(R u91 Z1430 91)⟩,⟨Z2388,(R Z6054 u70 70),Z2388,Z2388⟩,⟨Z3201,(R (R Z7091 u52 52) u116 116),Z3201,Z3201⟩⟩,⟨⟨Z894,Z4290,Z894,Z894⟩,⟨(R u94 Z1635 94),Z5279,(R u94 Z1635 94),(R u94 Z1635 94)⟩,⟨Z2574,Z6328,Z2574,Z2574⟩,⟨Z3311,(R (R Z7249 u98 98) u104 104),Z3311,Z3311⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3382,Z7291,(R u65 Z29 65)⟩,⟨Z935,Z4344,Z935,Z935⟩,⟨Z1726,Z5356,Z1726,Z1726⟩,⟨(R u37 (R u21 Z2716 21) 37),Z6470,(R u37 (R u21 Z2716 21) 37),(R u37 (R u21 Z2716 21) 37)⟩⟩,⟨⟨(R u8 Z361 8),Z3618,Z7478,(R u8 Z361 8)⟩,⟨Z1173,Z4524,Z1173,Z1173⟩,⟨(R u37 Z1972 37),Z5507,(R u37 Z1972 37),(R u37 Z1972 37)⟩,⟨Z2862,(R Z6915 u70 70),Z2862,Z2862⟩⟩,⟨⟨(R u68 Z608 68),Z3854,(R (R Z7743 u98 98) u104 104),(R u68 Z608 68)⟩,⟨(R u94 Z1350 94),Z4690,(R u94 Z1350 94),(R u94 Z1350 94)⟩,⟨(R u44 Z2243 44),Z5789,(R u44 Z2243 44),(R u44 Z2243 44)⟩,⟨(R u57 (R u27 Z3014 27) 57),(R Z7024 u70 70),(R u57 (R u27 Z3014 27) 57),(R u57 (R u27 Z3014 27) 57)⟩⟩,⟨⟨Z770,Z4182,Z770,Z770⟩,⟨(R u94 Z1538 94),Z5128,(R u94 Z1538 94),(R u94 Z1538 94)⟩,⟨Z2433,Z6110,Z2433,Z2433⟩,⟨Z3260,(R (R (R Z7148 u52 52) u104 104) u116 116),Z3260,Z3260⟩⟩⟩,⟨⟨⟨Z88,Z3449,(R Z7335 u104 104),Z88⟩,⟨Z989,Z4380,Z989,Z989⟩,⟨Z1817,Z5399,Z1817,Z1817⟩,⟨Z2776,(R (R (R Z6556 u52 52) u98 98) u116 116),Z2776,Z2776⟩⟩,⟨⟨(R u65 Z443 65),Z3665,(R Z7531 u104 104),(R u65 Z443 65)⟩,⟨Z1203,Z4564,Z1203,Z1203⟩,⟨(R u121 Z2093 121),Z5582,(R u121 Z2093 121),(R u121 Z2093 121)⟩,⟨(R Z2907 u116 116),(R Z6937 u70 70),(R Z2907 u116 116),(R Z2907 u116 116)⟩⟩,⟨⟨Z671,Z3881,(R Z7774 u104 104),Z671⟩,⟨(R u91 Z1384 91),Z4730,(R u91 Z1384 91),(R u91 Z1384 91)⟩,⟨(R u101 Z2320 101),Z5816,(R u101 Z2320 101),(R u101 Z2320 101)⟩,⟨(R u57 Z3118 57),(R Z7045 u104 104),(R u57 Z3118 57),(R u57 Z3118 57)⟩⟩,⟨⟨(R u8 Z792 8),Z4224,(R u8 Z792 8),(R u8 Z792 8)⟩,⟨(R u27 Z1554 27),Z5159,(R u27 Z1554 27),(R u27 Z1554 27)⟩,⟨Z2449,Z6188,Z2449,Z2449⟩,⟨Z3277,Z7182,Z3277,Z3277⟩⟩⟩,⟨⟨⟨(R u68 Z182 68),Z3517,(R (R Z7392 u52 52) u116 116),(R u68 Z182 68)⟩,⟨(R u21 Z1047 21),Z4424,(R u21 Z1047 21),(R u21 Z1047 21)⟩,⟨(R u101 Z1892 101),Z5457,(R u101 Z1892 101),(R u101 Z1892 101)⟩,⟨Z2802,(R Z6624 u104 104),Z2802,Z2802⟩⟩,⟨⟨Z498,Z3746,(R (R Z7644 u98 98) u104 104),Z498⟩,⟨(R u8 Z1221 8),Z4612,(R u8 Z1221 8),(R u8 Z1221 8)⟩,⟨(R Z2166 u108 108),Z5700,(R Z2166 u108 108),(R Z2166 u108 108)⟩,⟨(R u121 Z2938 121),(R Z6957 u70 70),(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩,⟨⟨(R u94 Z700 94),Z4094,Z7836,(R u94 Z700 94)⟩,⟨(R u27 Z1401 27),Z5066,(R u27 Z1401 27),(R u27 Z1401 27)⟩,⟨Z2355,Z5870,Z2355,Z2355⟩,⟨(R Z3183 u30 30),(R Z7072 u98 98),(R Z3183 u30 30),(R Z3183 u30 30)⟩⟩,⟨⟨(R Z825 u72 72),Z4258,(R Z825 u72 72),(R Z825 u72 72)⟩,⟨(R u91 Z1596 91),Z5189,(R u91 Z1596 91),(R u91 Z1596 91)⟩,⟨(R (R Z2487 u104 104) u108 108),(R Z6256 u98 98),(R (R Z2487 u104 104) u108 108),(R (R Z2487 u104 104) u108 108)⟩,⟨Z3299,(R (R Z7211 u52 52) u116 116),Z3299,Z3299⟩⟩⟩,⟨⟨⟨(R Z272 u5 5),Z3572,(R Z7444 u98 98),(R Z272 u5 5)⟩,⟨Z1108,Z4472,Z1108,Z1108⟩,⟨(R u37 Z1909 37),Z5479,(R u37 Z1909 37),(R u37 Z1909 37)⟩,⟨Z2831,(R Z6895 u70 70),Z2831,Z2831⟩⟩,⟨⟨(R u91 Z546 91),Z3810,Z7673,(R u91 Z546 91)⟩,⟨(R Z1253 u72 72),Z4658,(R Z1253 u72 72),(R Z1253 u72 72)⟩,⟨(R u44 Z2225 44),Z5750,(R u44 Z2225 44),(R u44 Z2225 44)⟩,⟨(R u57 Z2954 57),(R (R Z6998 u70 70) u98 98),(R u57 Z2954 57),(R u57 Z2954 57)⟩⟩,⟨⟨Z745,Z4136,Z745,Z745⟩,⟨(R Z1470 u30 30),Z5088,(R Z1470 u30 30),(R Z1470 u30 30)⟩,⟨Z2402,(R Z6068 u70 70),Z2402,Z2402⟩,⟨Z3205,(R Z7110 u104 104),Z3205,Z3205⟩⟩,⟨⟨Z904,Z4300,Z904,Z904⟩,⟨Z1642,Z5296,Z1642,Z1642⟩,⟨(R (R Z2590 u98 98) u116 116),Z6339,(R (R Z2590 u98 98) u116 116),(R (R Z2590 u98 98) u116 116)⟩,⟨Z3315,(R Z7257 u104 104),Z3315,Z3315⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p36062 ok36062)
