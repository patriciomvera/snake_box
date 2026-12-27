import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H3_R1_H3_R1_H2_R1_H2_R1_H1_R1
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
private def s22968 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3383707) (lf 57349) (lf 57349)) (node (lf 11745419427) (lf 9372026958916594040896) (lf 11745419427) (lf 11745419427)) (node (lf 125358554284164) (lf 96767761055776) (lf 125358554284164) (lf 125358554284164)) (lf 1135039063399366828)) (node (node (lf 9887652997285959254020) (lf 138551888052348) (lf 9887652997285959254020) (lf 9887652997285959254020)) (node (lf 130303739076749) (lf 1112479278651703328) (lf 130303739076749) (lf 130303739076749)) (node (lf 14832804051) (lf 8707854091473201627184) (lf 14832804051) (lf 14832804051)) (lf 17114816699)) (node (node (lf 270361) (lf 9150548914451132366872) (lf 270361) (lf 270361)) (node (lf 1466519) (lf 8707583853505326350344) (lf 1466519) (lf 1466519)) (lf 1826911) (lf 141304359002361)) (node (node (lf 122606352326811) (lf 7822284270745919422504) (lf 122606352326811) (lf 122606352326811)) (node (lf 139100906021021) (lf 7674638245168773726220) (lf 139100906021021) (lf 139100906021021)) (lf 16443613413) (lf 3391803))) (node (node (node (lf 872488965) (lf 810731505474502680) (lf 872488965) (lf 872488965)) (node (lf 101716168319113) (lf 9150593983432754987092) (lf 101716168319113) (lf 101716168319113)) (node (lf 14027399305) (lf 120957017227296) (lf 14027399305) (lf 14027399305)) (lf 2056437)) (node (node (lf 113261375897744) (lf 900805697581842456) (lf 113261375897744) (lf 113261375897744)) (node (lf 62125695688745) (lf 16577232932) (lf 62125695688745) (lf 62125695688745)) (node (lf 8120967255) (lf 140750105870396) (lf 8120967255) (lf 8120967255)) (lf 139105067180253)) (node (node (lf 120409073901723) (lf 8855193845887406506012) (lf 120409073901723) (lf 120409073901723)) (node (lf 12416622745) (lf 7674737322161552801800) (lf 12416622745) (lf 12416622745)) (lf 9371950412022486253726) (lf 9482770506747171700960)) (node (node (lf 10625756967207516225564) (lf 9372062974519473537064) (lf 10625756967207516225564) (lf 10625756967207516225564)) (node (lf 1564735) (lf 114358605185036) (lf 1564735) (lf 1564735)) (lf 15504023753) (lf 3260743))) (node (node (node (lf 1122439) (lf 1116978479159509020) (lf 1122439) (lf 1122439)) (node (lf 128654538801314) (lf 9372081032898448162936) (lf 128654538801314) (lf 128654538801314)) (node (lf 14027448519) (lf 103365099356196) (lf 14027448519) (lf 14027448519)) (lf 8389566517)) (node (node (lf 114909770817673) (lf 6641602569237720039448) (lf 114909770817673) (lf 114909770817673)) (node (lf 132504104607917) (lf 1062958375723958342) (lf 132504104607917) (lf 132504104607917)) (node (lf 6376087579) (lf 8707854109065387671632) (lf 6376087579) (lf 6376087579)) (lf 9335178535360133824700)) (node (node (lf 51131384569883) (lf 8412580074508629049372) (lf 51131384569883) (lf 51131384569883)) (node (lf 16845873339) (lf 122054918258696) (lf 16845873339) (lf 16845873339)) (lf 53332555735073) (lf 3260685)) (node (node (lf 123708011454621) (lf 9150539918246993887276) (lf 123708011454621) (lf 123708011454621)) (node (lf 17114325167) (lf 90170288537626) (lf 17114325167) (lf 17114325167)) (lf 1117024664420122792) (lf 3277149))) (node (node (node (lf 92919001325703) (lf 109963243552820) (lf 92919001325703) (lf 92919001325703)) (node (lf 12685025453) (lf 806241099718197260) (lf 12685025453) (lf 12685025453)) (node (lf 132506252353681) (lf 8707863092075386617892) (lf 132506252353681) (lf 132506252353681)) (lf 2023639)) (node (node (lf 10182981059645553180676) (lf 7822284261949826400280) (lf 10182981059645553180676) (lf 10182981059645553180676)) (node (lf 93091568025198314593337380) (lf 15839158380) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (lf 12839492372788973043740) (lf 70927023841345)) (node (node (lf 121508719730843) (lf 8855301933377975222302) (lf 121508719730843) (lf 121508719730843)) (node (lf 35738221977629) (lf 7674566187574735667212) (lf 35738221977629) (lf 35738221977629)) (lf 1153045214564942032) (lf 3326241)) (node (node (lf 55528894341157) (lf 8855446060660679245876) (lf 55528894341157) (lf 55528894341157)) (node (lf 141300197728417) (lf 9445669799132769419290) (lf 141300197728417) (lf 141300197728417)) (lf 68726792478765) (lf 3482023)))) (node (node (node (node (lf 155655) (lf 864783491727163403) (lf 155655) (lf 155655)) (node (lf 22542605918217) (lf 1080980472224153684) (lf 22542605918217) (lf 22542605918217)) (node (lf 12027736546106338197510) (lf 8117459193125526880288) (lf 12027736546106338197510) (lf 12027736546106338197510)) (lf 62129722499121)) (node (node (lf 94567664820356) (lf 1080987065535823968) (lf 94567664820356) (lf 94567664820356)) (node (lf 1360121175547961382) (lf 936847139521822752) (lf 1360121175547961382) (lf 1360121175547961382)) (node (lf 6376054855) (lf 129754184122416) (lf 6376054855) (lf 6376054855)) (lf 2072701)) (node (node (lf 101715631349897) (lf 8855446045267516456984) (lf 101715631349897) (lf 101715631349897)) (node (lf 2023591) (lf 7674584199774221926408) (lf 2023591) (lf 2023591)) (lf 69825364418591) (lf 141304358969585)) (node (node (lf 122608365609119) (lf 9298023796645367906344) (lf 122608365609119) (lf 122608365609119)) (node (lf 139101174472877) (lf 96766418878476) (lf 139101174472877) (lf 139101174472877)) (lf 16443547813) (lf 3195197))) (node (node (node (lf 2483134469) (lf 954846693550620696) (lf 2483134469) (lf 2483134469)) (node (lf 12416589993) (lf 9371954913417183887446) (lf 12416589993) (lf 12416589993)) (node (lf 647179) (lf 129753110380576) (lf 647179) (lf 647179)) (lf 2023651)) (node (node (lf 11879456909) (lf 8855139800492854706200) (lf 11879456909) (lf 11879456909)) (node (lf 62126769446957) (lf 1112503468981616688) (lf 62126769446957) (lf 62126769446957)) (node (lf 6510256153) (lf 114362497499206) (lf 6510256153) (lf 6510256153)) (lf 141304224719037)) (node (node (lf 981886983818403986) (lf 6862963500321660567580) (lf 981886983818403986) (lf 981886983818403986)) (node (lf 16711688377) (lf 108860778528776) (lf 16711688377) (lf 16711688377)) (lf 70925010329693) (lf 9482761497348356702400)) (node (node (lf 106113677910173) (lf 900818893063749676) (lf 106113677910173) (lf 106113677910173)) (node (lf 4228341807) (lf 120955675049996) (lf 4228341807) (lf 4228341807)) (lf 16175128745) (lf 3260747))) (node (node (node (lf 1237127) (lf 810740301567524904) (lf 1237127) (lf 1237127)) (node (lf 1417261) (lf 1112485874110955528) (lf 1417261) (lf 1417261)) (node (lf 1695943) (lf 8707755005684329529380) (lf 1695943) (lf 1695943)) (lf 16980549845)) (node (node (lf 1812127763) (lf 7822194189957278826520) (lf 1812127763) (lf 1812127763)) (node (lf 8855234388183685070992) (lf 1112511167710609488) (lf 8855234388183685070992) (lf 8855234388183685070992)) (node (lf 14832853147) (lf 122059750096976) (lf 14832853147) (lf 14832853147)) (lf 115457138711704186634616894)) (node (node (lf 33537319477261) (lf 1135017067730141212) (lf 33537319477261) (lf 33537319477261)) (node (lf 1548349) (lf 5903651734897633214476) (lf 1548349) (lf 1548349)) (lf 8657838113) (lf 3227925)) (node (node (lf 123708011454609) (lf 9150593961442522431532) (lf 123708011454609) (lf 123708011454609)) (node (lf 70922862567473) (lf 96767358402586) (lf 70922862567473) (lf 70922862567473)) (lf 1117024664285675688) (lf 3211615))) (node (node (node (lf 6198790635083801870468) (lf 1135009370343440442) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 11611185293) (lf 1112503466565697548) (lf 11611185293) (lf 11611185293)) (node (lf 1080987069898670224) (lf 140748495257636) (lf 1080987069898670224) (lf 1080987069898670224)) (lf 17249018041)) (node (node (lf 10671562903) (lf 9371810764144247308312) (lf 10671562903) (lf 10671562903)) (node (lf 9002857885867424759972) (lf 6936606350433440595976) (lf 9002857885867424759972) (lf 9002857885867424759972)) (lf 123709890977949) (lf 70927023743073)) (node (node (lf 121508719730829) (lf 900814494748737576) (lf 121508719730829) (lf 121508719730829)) (node (lf 68723839311901) (lf 87970325725196) (lf 68723839311901) (lf 68723839311901)) (lf 1153045214564843680) (lf 3375401)) (node (node (lf 88255274414894044227608580) (lf 9298023806540972556346) (lf 88255274414894044227608580) (lf 88255274414894044227608580)) (node (lf 141300197630113) (lf 9445795899922336022554) (lf 141300197630113) (lf 141300197630113)) (lf 13429788193594314408036) (lf 3375481)))) (node (node (node (node (lf 1106053) (lf 1008923970718318603) (lf 1106053) (lf 1106053)) (node (lf 10920724719606218145800) (lf 1080987069293920352) (lf 10920724719606218145800) (lf 10920724719606218145800)) (node (lf 1035941177416278150) (lf 9445624766435030515744) (lf 1035941177416278150) (lf 1035941177416278150)) (lf 16175177905)) (node (node (lf 11745239175) (lf 1135043455203901560) (lf 11745239175) (lf 11745239175)) (node (lf 1450159) (lf 16577200160) (lf 1450159) (lf 1450159)) (node (lf 122609976533143) (lf 8191246184813662093372) (lf 122609976533143) (lf 122609976533143)) (lf 70926889361469)) (node (node (lf 101165338640520) (lf 9372080980121890029592) (lf 101165338640520) (lf 101165338640520)) (node (lf 3825639465) (lf 7674638242969750470664) (lf 3825639465) (lf 3825639465)) (lf 123710025162911) (lf 141304224751841)) (node (node (lf 14966579351) (lf 1117002670025932840) (lf 14966579351) (lf 14966579351)) (node (lf 139100905971869) (lf 7674737324360576057356) (lf 139100905971869) (lf 139100905971869)) (lf 16443547813) (lf 3350935))) (node (node (node (lf 1122437) (lf 1080947483117223960) (lf 1122437) (lf 1122437)) (node (lf 11745468579) (lf 9150666047623862812768) (lf 11745468579) (lf 11745468579)) (node (lf 1794255) (lf 7674638258362913259556) (lf 1794255) (lf 1794255)) (lf 2056371)) (node (node (lf 14026940553) (lf 6641584554839210524696) (lf 14026940553) (lf 14026940553)) (node (lf 11216124826914795126824) (lf 12013928496) (lf 11216124826914795126824) (lf 11216124826914795126824)) (node (lf 12691900407449786155032) (lf 120959567364166) (lf 12691900407449786155032) (lf 12691900407449786155032)) (lf 139104664527069)) (node (node (lf 18143888236557) (lf 7084333436405832597532) (lf 18143888236557) (lf 18143888236557)) (node (lf 1531963) (lf 8707800026287440527368) (lf 1531963) (lf 1531963)) (lf 6510338081) (lf 3178761)) (node (node (lf 123705863954585) (lf 8265006130714777223212) (lf 123705863954585) (lf 123705863954585)) (node (lf 12953575611) (lf 9445732841830971326476) (lf 12953575611) (lf 12953575611)) (lf 16175112361) (lf 3260753))) (node (node (node (lf 1122313) (lf 810742500590780460) (lf 1122313) (lf 1122313)) (node (lf 33538393350157) (lf 1112503466297262088) (lf 33538393350157) (lf 33538393350157)) (node (lf 184724396580942) (lf 8191291207615796346916) (lf 184724396580942) (lf 184724396580942)) (lf 16443416757)) (node (node (lf 3557007385) (lf 9297933715856727310360) (lf 3557007385) (lf 3557007385)) (node (lf 483379) (lf 1112518864292118608) (lf 483379) (lf 483379)) (node (lf 14698569883) (lf 8707863122861712195676) (lf 14698569883) (lf 14698569883)) (lf 1153061709118619838)) (node (node (lf 6241361933) (lf 8855446047466539712540) (lf 6241361933) (lf 6241361933)) (node (lf 68723839311931) (lf 8191048000041778364428) (lf 68723839311931) (lf 68723839311931)) (lf 123710025212065) (lf 3162395)) (node (node (lf 6644080675) (lf 7084387492795500675124) (lf 6644080675) (lf 6644080675)) (node (lf 96718788228421268288241696) (lf 7674737332057157451802) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (lf 16846266603) (lf 3514795))) (node (node (node (lf 7379454317793767399558) (lf 1116998270368809024) (lf 7379454317793767399558) (lf 7379454317793767399558)) (node (lf 15906218125) (lf 12013633548) (lf 15906218125) (lf 15906218125)) (node (lf 14698602707) (lf 8191246178216592326704) (lf 14698602707) (lf 14698602707)) (lf 8389615675)) (node (node (lf 14429642899) (lf 1080973871933161496) (lf 14429642899) (lf 14429642899)) (node (lf 93696104730989123072213014) (lf 9445363544462503018504) (lf 93696104730989123072213014) (lf 93696104730989123072213014)) (lf 123709890928797) (lf 70926889590881)) (node (node (lf 8117414157133615939724) (lf 9150395800859894513704) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 68723570745373) (lf 7674584201973245181964) (lf 68723570745373) (lf 68723570745373)) (lf 15772475619) (lf 3244337)) (node (node (lf 8412526037914533249156) (lf 1080973874617516096) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 9445602264933327044768) (lf 8117306070738196004896) (lf 9445602264933327044768) (lf 9445602264933327044768)) (lf 13429788193594314358828) (lf 3473785)))) (node (node (node (node (lf 1335431) (lf 711652313672171544) (lf 1335431) (lf 1335431)) (node (lf 11879653543) (lf 1144046260170244208) (lf 11879653543) (lf 11879653543)) (node (lf 1646791) (lf 114359947362336) (lf 1646791) (lf 1646791)) (lf 16174948529)) (node (node (lf 13892968607) (lf 6420169582758764707864) (lf 13892968607) (lf 13892968607)) (node (lf 1564847) (lf 936847139790258212) (lf 1564847) (lf 1564847)) (node (lf 1108007568553853078) (lf 114361826410556) (lf 1108007568553853078) (lf 1108007568553853078)) (lf 114852675792889672658288700)) (node (node (lf 85232590957988797898440714) (lf 6420223628153316507676) (lf 85232590957988797898440714) (lf 85232590957988797898440714)) (node (lf 3825541145) (lf 7305757404690416893960) (lf 3825541145) (lf 3825541145)) (lf 8265145767599913156766) (lf 141303956250849)) (node (node (lf 53328528793629) (lf 9150593959243499175976) (lf 53328528793629) (lf 53328528793629)) (node (lf 9298023808194401697948) (lf 9445624755439914237964) (lf 9298023808194401697948) (lf 9298023808194401697948)) (lf 15503777959) (lf 3547567))) (node (node (node (lf 1105927) (lf 810733704497758236) (lf 1105927) (lf 1105927)) (node (lf 15772000419) (lf 9372081019704308629600) (lf 15772000419) (lf 15772000419)) (node (lf 1695823) (lf 96768029491236) (lf 1695823) (lf 1695823)) (lf 9224480056518695862450)) (node (node (lf 88520417976457) (lf 7895963151853741735960) (lf 88520417976457) (lf 88520417976457)) (node (lf 106114751783057) (lf 12617932860) (lf 106114751783057) (lf 106114751783057)) (node (lf 6376104027) (lf 9445732873716808532038) (lf 6376104027) (lf 6376104027)) (lf 9445872513900345131228)) (node (node (lf 4093878299) (lf 900818891990007836) (lf 4093878299) (lf 4093878299)) (node (lf 12819341499) (lf 8707854069482969071624) (lf 12819341499) (lf 12819341499)) (lf 6510321745) (lf 3326217)) (node (node (lf 106113677893785) (lf 9371810775139363586092) (lf 106113677893785) (lf 106113677893785)) (node (lf 12819325103) (lf 8117288053041151606810) (lf 12819325103) (lf 12819325103)) (lf 16712081609) (lf 3277145))) (node (node (node (lf 1188972292462395396) (lf 810743600102408238) (lf 1188972292462395396) (lf 1188972292462395396)) (node (lf 59927477723173) (lf 16577003528) (lf 59927477723173) (lf 59927477723173)) (node (lf 184725470445649) (lf 8191345250811324891172) (lf 184725470445649) (lf 184725470445649)) (lf 974935)) (node (node (lf 10182836931263069306884) (lf 900818891721572376) (lf 10182836931263069306884) (lf 10182836931263069306884)) (node (lf 1466515) (lf 1153035865829670992) (lf 1466515) (lf 1466515)) (node (lf 68725987057693) (lf 129757271130206) (lf 68725987057693) (lf 68725987057693)) (lf 2105473)) (node (node (lf 103914654638235) (lf 9298275991627431346204) (lf 103914654638235) (lf 103914654638235)) (node (lf 33539064438813) (lf 6051252709085342334988) (lf 33539064438813) (lf 33539064438813)) (lf 141302345474257) (lf 3178785)) (node (node (lf 1351717) (lf 9298023803242437673012) (lf 1351717) (lf 1351717)) (node (lf 106115557171377) (lf 8117504225823265783834) (lf 106115557171377) (lf 106115557171377)) (lf 1941613) (lf 3244397))) (node (node (node (lf 1155085) (lf 123158725263456) (lf 1155085) (lf 1155085)) (node (lf 130304812916909) (lf 1112497969947000858) (lf 130304812916909) (lf 130304812916909)) (node (lf 1744981) (lf 8191291214212866113584) (lf 1744981) (lf 1744981)) (lf 16980599003)) (node (node (lf 1253401) (lf 8265096191712208519192) (lf 1253401) (lf 1253401)) (node (lf 1515671) (lf 8117261021547782684680) (lf 1515671) (lf 1515671)) (lf 1008927827197329564) (lf 70926621089889)) (node (node (lf 52229017165851) (lf 8264979106917989695528) (lf 52229017165851) (lf 52229017165851)) (node (lf 106115557187757) (lf 90169349013516) (lf 106115557187757) (lf 106115557187757)) (lf 15906676963) (lf 3522869)) (node (node (lf 6912548903) (lf 9298167925027583557696) (lf 6912548903) (lf 6912548903)) (node (lf 15369674953) (lf 7674638256163890004000) (lf 15369674953) (lf 15369674953)) (lf 1135039063399416036) (lf 3391869))))) (node (node (node (node (node (lf 90117) (lf 3408255) (lf 90117) (lf 90117)) (node (lf 11745419399) (lf 9298276011418640646208) (lf 11745419399) (lf 11745419399)) (node (lf 15302557828) (lf 7305757417884556427296) (lf 15302557828) (lf 15302557828)) (lf 1974385)) (node (node (lf 95118293082253) (lf 139651399680126) (lf 95118293082253) (lf 95118293082253)) (node (lf 130304812884109) (lf 1112485875721568288) (lf 130304812884109) (lf 130304812884109)) (node (lf 16443482325) (lf 120958090969136) (lf 16443482325) (lf 16443482325)) (lf 16846250171)) (node (node (lf 204809) (lf 9371909843336049639448) (lf 204809) (lf 204809)) (node (lf 1564839) (lf 87970057289736) (lf 1564839) (lf 1564839)) (lf 69825498701911) (lf 141304359002353)) (node (node (lf 10805829783) (lf 7896071247040891846696) (lf 10805829783) (lf 10805829783)) (node (lf 106115557138589) (lf 8117360102938608271372) (lf 106115557138589) (lf 106115557138589)) (lf 1941733) (lf 3440955))) (node (node (node (lf 73733) (lf 837753103238774808) (lf 73733) (lf 73733)) (node (lf 12416524453) (lf 8412724221582542372950) (lf 12416524453) (lf 12416524453)) (node (lf 1646729) (lf 8707863089876363362336) (lf 1646729) (lf 1646729)) (lf 2007267)) (node (node (lf 113261375897734) (lf 7822122132363240767512) (lf 113261375897734) (lf 113261375897734)) (node (lf 62126769446959) (lf 1153019921904435236) (lf 62126769446959) (lf 62126769446959)) (node (lf 6510272537) (lf 8117504250012521594950) (lf 6510272537) (lf 6510272537)) (lf 139105067180221)) (node (node (lf 837756402579759250) (lf 9150341751067296202780) (lf 837756402579759250) (lf 837756402579759250)) (node (lf 16711622837) (lf 8117459179931387346952) (lf 16711622837) (lf 16711622837)) (lf 1843297) (lf 9482770506747171700928)) (node (node (lf 10625756967207516209176) (lf 9372080988917983051816) (lf 10625756967207516209176) (lf 10625756967207516209176)) (node (lf 4362592315) (lf 9445669791436188024844) (lf 4362592315) (lf 4362592315)) (lf 15504023721) (lf 3342663))) (node (node (node (lf 10134560903) (lf 1134992877669023772) (lf 10134560903) (lf 10134560903)) (node (lf 128655344124076) (lf 806221308240166920) (lf 128655344124076) (lf 128655344124076)) (node (lf 14966989007) (lf 7674737337554715590692) (lf 14966989007) (lf 14966989007)) (lf 16980582645)) (node (node (lf 7674638256168252833928) (lf 6862963498122637312024) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 106114751733905) (lf 1112518863621029958) (lf 106114751733905) (lf 106114751733905)) (node (lf 14967087323) (lf 120960238452816) (lf 14967087323) (lf 14967087323)) (lf 9445872510601273245884)) (node (node (lf 2214830093) (lf 8855301932278463594524) (lf 2214830093) (lf 2214830093)) (node (lf 12819325083) (lf 9445732839631948070920) (lf 12819325083) (lf 12819325083)) (lf 70925010313249) (lf 3293453)) (node (node (lf 106113677861009) (lf 8855401020266358947884) (lf 106113677861009) (lf 106113677861009)) (node (lf 17114325151) (lf 7305703371390492999706) (lf 17114325151) (lf 17114325151)) (lf 1080990369708572840) (lf 3293533))) (node (node (node (lf 92918464454789) (lf 1135006071808557108) (lf 92918464454789) (lf 92918464454789)) (node (lf 11879686285) (lf 846775145632071692) (lf 11879686285) (lf 11879686285)) (node (lf 1080987069898670280) (lf 122056797306916) (lf 1080987069898670280) (lf 1080987069898670280)) (lf 2039929)) (node (node (lf 1237015) (lf 8265006119719660945432) (lf 1237015) (lf 1237015)) (node (lf 103916265447589) (lf 17181335680) (lf 103916265447589) (lf 103916265447589)) (lf 12839492374438441811996) (lf 70927023808625)) (node (node (lf 103914654638221) (lf 6641602578033813061672) (lf 103914654638221) (lf 103914654638221)) (node (lf 68723839311925) (lf 8117288045344570212364) (lf 68723839311925) (lf 68723839311925)) (lf 1013431976714698912) (lf 3195173)) (node (node (lf 88253503491431971867082756) (lf 9150593965840568942644) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 106115288670369) (lf 120956614574106) (lf 106115288670369) (lf 106115288670369)) (lf 68727060930661) (lf 3391859)))) (node (node (node (node (lf 286727) (lf 864783491928686632) (lf 286727) (lf 286727)) (node (lf 26940786663433) (lf 1008923977697722454) (lf 26940786663433) (lf 26940786663433)) (node (lf 127008023044231) (lf 8191246169420499304480) (lf 127008023044231) (lf 127008023044231)) (lf 70926083956785)) (node (node (lf 94568470151309) (lf 1117024658647875696) (lf 94568470151309) (lf 94568470151309)) (node (lf 166030416928806) (lf 1112503467907874848) (lf 166030416928806) (lf 166030416928806)) (node (lf 5839052823) (lf 140749300564016) (lf 5839052823) (lf 5839052823)) (lf 68727732019293)) (node (node (lf 828750302635278472) (lf 9150593950447406153752) (lf 828750302635278472) (lf 828750302635278472)) (node (lf 2023575) (lf 8191093033839028895752) (lf 2023575) (lf 2023575)) (lf 105784551419033653416149022) (lf 141304358969537)) (node (node (lf 10671579287) (lf 9371810772940340330536) (lf 10671579287) (lf 10671579287)) (node (lf 139101174472861) (lf 7305757406889440149516) (lf 139101174472861) (lf 139101174472861)) (lf 1876133) (lf 3277117))) (node (node (node (lf 303109) (lf 963853892805378072) (lf 303109) (lf 303109)) (node (lf 11879653513) (lf 9298239994716249522262) (lf 11879653513) (lf 11879653513)) (node (lf 745539) (lf 140748226822176) (lf 745539) (lf 745539)) (lf 2023635)) (node (node (lf 14026940557) (lf 9150287705672744402968) (lf 14026940557) (lf 14026940557)) (node (lf 62126769446953) (lf 999895880608145456) (lf 62126769446953) (lf 62126769446953)) (node (lf 8120868889) (lf 9445669823322025230406) (lf 8120868889) (lf 8120868889)) (lf 141304224653533)) (node (node (lf 981886983952621714) (lf 7084324429206577840156) (lf 981886983952621714) (lf 981886983952621714)) (node (lf 12416524441) (lf 9445624753240890982408) (lf 12416524441) (lf 12416524441)) (lf 53332690051105) (lf 3162371)) (node (node (lf 123705863954589) (lf 9297969755648862617644) (lf 123705863954589) (lf 123705863954589)) (node (lf 4228341791) (lf 9445723834631716569100) (lf 4228341791) (lf 4228341791)) (lf 15503794345) (lf 3178833))) (node (node (node (lf 1368199) (lf 864783497096069160) (lf 1368199) (lf 1368199)) (node (lf 33538393350181) (lf 846775145363636232) (lf 33538393350181) (lf 33538393350181)) (node (lf 1827023) (lf 108862657576996) (lf 1827023) (lf 1827023)) (lf 16980549813)) (node (node (lf 10403111059) (lf 7895981166252251250712) (lf 10403111059) (lf 10403111059)) (node (lf 8855301943827497320592) (lf 1062963868517138483) (lf 8855301943827497320592) (lf 8855301943827497320592)) (node (lf 14967070931) (lf 9445732879214366670928) (lf 14967070931) (lf 14967070931)) (lf 141304358985951)) (node (node (lf 51129505521677) (lf 8265096193911231774748) (lf 51129505521677) (lf 51129505521677)) (node (lf 35738222026805) (lf 6936669403027247153164) (lf 35738222026805) (lf 35738222026805)) (lf 70925010214945) (lf 3277077)) (node (node (lf 8265006124671624773784) (lf 9298276000423524368428) (lf 8265006124671624773784) (lf 8265006124671624773784)) (node (lf 70922862567457) (lf 7305757414586021543962) (lf 70922862567457) (lf 70922862567457)) (lf 1925227) (lf 3244383))) (node (node (node (lf 7379382255801213173892) (lf 1008911879311720512) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 15906218149) (lf 990890333708189708) (lf 15906218149) (lf 15906218149)) (node (lf 14430150867) (lf 8707709976285125509168) (lf 14430150867) (lf 14430150867)) (lf 1153058410315284664)) (node (node (lf 10268893319) (lf 954873082366558232) (lf 10268893319) (lf 10268893319)) (node (lf 1098981675520925874) (lf 7305541231908302716936) (lf 1098981675520925874) (lf 1098981675520925874)) (lf 121510733455517) (lf 70927023743041)) (node (node (lf 846764701413228684) (lf 6862999535715749363752) (lf 846764701413228684) (lf 846764701413228684)) (node (lf 33538661785629) (lf 6493992581253686394892) (lf 33538661785629) (lf 33538661785629)) (lf 1153045214430625952) (lf 3440943)) (node (node (lf 6641602578041397330052) (lf 1080973874214862906) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 7121298999747529801888) (lf 6493992592248802672672) (lf 7121298999747529801888) (lf 7121298999747529801888)) (lf 13429734148749317144620) (lf 3408249)))) (node (node (node (node (lf 1204357) (lf 1080987063388209163) (lf 1204357) (lf 1204357)) (node (lf 97318121824421) (lf 1117015866312949856) (lf 97318121824421) (lf 97318121824421)) (node (lf 1035945575462789254) (lf 8117504229121800667168) (lf 1035945575462789254) (lf 1035945575462789254)) (lf 141303419347121)) (node (node (lf 11745353873) (lf 1144050654458658936) (lf 11745353873) (lf 11745353873)) (node (lf 11879702695) (lf 806241101328810020) (lf 11879702695) (lf 11879702695)) (node (lf 1108007568553951430) (lf 8707755018878469062716) (lf 1108007568553951430) (lf 1108007568553951430)) (lf 68727329366109)) (node (node (lf 101165808427144) (lf 7895918118056491204636) (lf 101165808427144) (lf 101165808427144)) (node (lf 8120639541) (lf 8117360100739585015816) (lf 8120639541) (lf 8120639541)) (lf 140202699612375) (lf 141304224751809)) (node (node (lf 14966841503) (lf 1135017068535447592) (lf 14966841503) (lf 14966841503)) (node (lf 139100905906333) (lf 8191246158425383026700) (lf 139100905906333) (lf 139100905906333)) (lf 1892455) (lf 3375425))) (node (node (node (lf 11074117765) (lf 1116976280136253464) (lf 11074117765) (lf 11074117765)) (node (lf 12550791341) (lf 9372026976508780085344) (lf 12550791341) (lf 12550791341)) (node (lf 1925327) (lf 8117360116132747804708) (lf 1925327) (lf 1925327)) (lf 1859795)) (node (node (lf 11879587985) (lf 6862945483724127797272) (lf 11879587985) (lf 11879587985)) (node (lf 11216124835161333678124) (lf 16577331248) (lf 11216124835161333678124) (lf 11216124835161333678124)) (node (lf 1549304248956272664) (lf 9445723866517553774662) (lf 1549304248956272664) (lf 1549304248956272664)) (lf 139104664527037)) (node (node (lf 33537319477275) (lf 8855220867485170778140) (lf 33537319477275) (lf 33537319477275)) (node (lf 11585104751533025091634) (lf 114358336749576) (lf 11585104751533025091634) (lf 11585104751533025091634)) (lf 70925010329681) (lf 3211529)) (node (node (lf 123705863954577) (lf 8855301941074556616748) (lf 123705863954577) (lf 123705863954577)) (node (lf 12953575599) (lf 129751768203276) (lf 12953575599) (lf 12953575599)) (lf 16711983305) (lf 3293521))) (node (node (node (lf 22541666164743) (lf 837764098355052588) (lf 22541666164743) (lf 22541666164743)) (node (lf 59927477755949) (lf 990890333439754248) (lf 59927477755949) (lf 59927477755949)) (node (lf 184725470322766) (lf 8707800041680603316260) (lf 184725470322766) (lf 184725470322766)) (lf 991351)) (node (node (lf 5704491033) (lf 900815593186639896) (lf 5704491033) (lf 5704491033)) (node (lf 1482931) (lf 13960110160) (lf 1482931) (lf 1482931)) (node (lf 16846119067) (lf 122060555403356) (lf 16846119067) (lf 16846119067)) (lf 9445881521099733975230)) (node (node (lf 6241624093) (lf 9150593952646429409308) (lf 6241624093) (lf 6241624093)) (node (lf 33539064504365) (lf 8707556834106585333772) (lf 33539064504365) (lf 33539064504365)) (lf 141302345490641) (lf 3195163)) (node (node (lf 1351843) (lf 900822192135553076) (lf 1351843) (lf 1351843)) (node (lf 106115691323553) (lf 8191246166121964421146) (lf 106115691323553) (lf 106115691323553)) (lf 1941739) (lf 3457383))) (node (node (node (lf 7379454317793767399556) (lf 1135012668878323776) (lf 7379454317793767399556) (lf 7379454317793767399556)) (node (lf 103915728511141) (lf 9396215820) (lf 103915728511141) (lf 103915728511141)) (node (lf 14430134419) (lf 8707755012281399296048) (lf 14430134419) (lf 14430134419)) (lf 8523833403)) (node (node (lf 14429708439) (lf 1117002668952191000) (lf 14429708439) (lf 14429708439)) (node (lf 1515699) (lf 6051225685288554807304) (lf 1515699) (lf 1515699)) (lf 139103322218653) (lf 70926889590849)) (node (node (lf 990895282651873420) (lf 9297969753449839362088) (lf 990895282651873420) (lf 990895282651873420)) (node (lf 95509714830349899919622172) (lf 8117306059743079727116) (lf 95509714830349899919622172) (lf 95509714830349899919622172)) (lf 15772442787) (lf 3309873)) (node (node (lf 8412526040113556504708) (lf 8265105220901695832128) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 9445602263833815416992) (lf 8191093047033168429088) (lf 9445602263833815416992) (lf 9445602263833815416992)) (lf 139104396091627) (lf 3187075)))) (node (node (node (node (lf 1335443) (lf 756688309945958424) (lf 1335443) (lf 1335443)) (node (lf 11342766217) (lf 8265105231896812109908) (lf 11342766217) (lf 11342766217)) (node (lf 13490512009) (lf 9445669802431304302624) (lf 13490512009) (lf 13490512009)) (lf 1153054011597390000)) (node (node (lf 95668115996806) (lf 6641530511643681980440) (lf 95668115996806) (lf 95668115996806)) (node (lf 1450033) (lf 1112510065246175268) (lf 1450033) (lf 1450033)) (node (lf 6510272597) (lf 120958896275516) (lf 6510272597) (lf 6510272597)) (lf 114852565098911132447113276)) (node (node (lf 102815008792731) (lf 6641584557038233780252) (lf 102815008792731) (lf 102815008792731)) (node (lf 8120639529) (lf 8117414143935113560072) (lf 8120639529) (lf 8120639529)) (lf 9371954918371161194654) (lf 141303956250817)) (node (node (lf 10625612834976808796184) (lf 9298167911833444024360) (lf 10625612834976808796184) (lf 10625612834976808796184)) (node (lf 9298023808194401632412) (lf 8117504218126684389388) (lf 9298023808194401632412) (lf 9298023808194401632412)) (lf 1108012517094375590) (lf 3162439))) (node (node (node (lf 1543577607) (lf 837755302262030364) (lf 1543577607) (lf 1543577607)) (node (lf 15772115117) (lf 9298276037806919712880) (lf 15772115117) (lf 15772115117)) (node (lf 5436465223) (lf 7305757420083579682852) (lf 5436465223) (lf 5436465223)) (lf 8389599349)) (node (node (lf 97316510998665) (lf 8264898033328603856920) (lf 97316510998665) (lf 97316510998665)) (node (lf 132503030849681) (lf 1112503470458011718) (lf 132503030849681) (lf 132503030849681)) (node (lf 6241869907) (lf 129755660517446) (lf 6241869907) (lf 6241869907)) (lf 9445872513900345131196)) (node (node (lf 6241361947) (lf 7084387479601361141788) (lf 6241361947) (lf 6241361947)) (node (lf 105016045559963) (lf 120955406614536) (lf 105016045559963) (lf 105016045559963)) (lf 8657838173) (lf 3178765)) (node (node (lf 123705863938201) (lf 1080973873275338796) (lf 123705863938201) (lf 123705863938201)) (node (lf 12819325087) (lf 87971265249306) (lf 12819325087) (lf 12819325087)) (lf 16712081577) (lf 3178845))) (node (node (node (lf 9740061028098481635332) (lf 837765197866680366) (lf 9740061028098481635332) (lf 9740061028098481635332)) (node (lf 59926403915789) (lf 1153019920025387016) (lf 59926403915789) (lf 59926403915789)) (node (lf 132506252353737) (lf 8707854084876131860516) (lf 132506252353737) (lf 132506252353737)) (lf 2040055)) (node (node (lf 10182981046451145162756) (lf 7896017195049270280216) (lf 10182981046451145162756) (lf 10182981046451145162756)) (node (lf 1482805) (lf 1153035862407045200) (lf 1482805) (lf 1482805)) (node (lf 12839492374438441861204) (lf 140752387571806) (lf 12839492374438441861204) (lf 12839492374438441861204)) (lf 70927023841401)) (node (node (lf 121506840682651) (lf 9372062967922403770396) (lf 121506840682651) (lf 121506840682651)) (node (lf 68723570860077) (lf 6493974566855176880140) (lf 68723570860077) (lf 68723570860077)) (lf 123709890896033) (lf 3211553)) (node (node (lf 55528088969251) (lf 1080973873812209716) (lf 55528088969251) (lf 55528088969251)) (node (lf 141300197728441) (lf 8191291202118238208026) (lf 141300197728441) (lf 141300197728441)) (lf 62129722712165) (lf 3260781))) (node (node (node (lf 1206980094170578948) (lf 126457260146790) (lf 1206980094170578948) (lf 1206980094170578948)) (node (lf 130304007577741) (lf 1112518860668239898) (lf 130304007577741) (lf 130304007577741)) (node (lf 6241820755) (lf 8707800048277673082928) (lf 6241820755) (lf 6241820755)) (lf 16980598971)) (node (node (lf 204823) (lf 9150539907251877609496) (lf 204823) (lf 204823)) (node (lf 2023609) (lf 8707556831907562078216) (lf 2023609) (lf 2023609)) (lf 1135030266232520860) (lf 70926621089857)) (node (node (lf 52231030448159) (lf 9150422822457658785832) (lf 52231030448159) (lf 52231030448159)) (node (lf 139100906021045) (lf 9445471633052583362572) (lf 139100906021045) (lf 139100906021045)) (lf 1876195) (lf 3359031)) (node (node (lf 6912598055) (lf 9371954901322555981888) (lf 6912598055) (lf 6912598055)) (node (lf 15302557896) (lf 8117360113933724549152) (lf 15302557896) (lf 15302557896)) (lf 1080994218402152620) (lf 3416479))))) (node (node (node (node (node (lf 155653) (lf 3539327) (lf 155653) (lf 155653)) (node (lf 15503581351) (lf 9372062987713613070400) (lf 15503581351) (lf 15503581351)) (node (lf 1630279) (lf 103364830920736) (lf 1630279) (lf 1630279)) (lf 70926084186193)) (node (node (lf 95118293049477) (lf 1117009265485086804) (lf 95118293049477) (lf 95118293049477)) (node (lf 8707709976289488437388) (lf 846775146974248992) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 134155184283858) (lf 8707863098672456384560) (lf 134155184283858) (lf 134155184283858)) (lf 16846119099)) (node (node (lf 2214797321) (lf 8412724187497681911832) (lf 2214797321) (lf 2214797321)) (node (lf 1564823) (lf 9445453616455050592264) (lf 1564823) (lf 1564823)) (lf 53332690001951) (lf 141304359002337)) (node (node (lf 12819112095) (lf 8265006128515753967656) (lf 12819112095) (lf 12819112095)) (node (lf 139101174472885) (lf 8191147079233580695564) (lf 139101174472885) (lf 139101174472885)) (lf 15906676901) (lf 3506491))) (node (node (node (lf 2483101701) (lf 864774701003046936) (lf 2483101701) (lf 2483101701)) (node (lf 11342749833) (lf 8855446079352376918102) (lf 11342749833) (lf 11342749833)) (node (lf 745551) (lf 122056528871456) (lf 745551) (lf 745551)) (lf 2007251)) (node (node (lf 9731940489) (lf 7895909108658213191704) (lf 9731940489) (lf 9731940489)) (node (lf 35737416605737) (lf 891811144321777712) (lf 35737416605737) (lf 35737416605737)) (node (lf 8120885273) (lf 8191291226307494019142) (lf 8120885273) (lf 8120885273)) (lf 139105067049149)) (node (node (lf 981871590655615122) (lf 9297915703657241051164) (lf 981871590655615122) (lf 981871590655615122)) (node (lf 12953526441) (lf 8191246156226359771144) (lf 12953526441) (lf 12953526441)) (lf 6510338141) (lf 9482770506746634698944)) (node (node (lf 88521357631641) (lf 6862999537914772619308) (lf 88521357631641) (lf 88521357631641)) (node (lf 4362592287) (lf 8191345237617185357836) (lf 4362592287) (lf 4362592287)) (lf 16712081639) (lf 3162443))) (node (node (node (lf 11208302727) (lf 1144000076923781148) (lf 11208302727) (lf 11208302727)) (node (lf 128655344107682) (lf 806234502379896840) (lf 128655344107682) (lf 128655344107682)) (node (lf 1712335) (lf 8117459195324550135844) (lf 1712335) (lf 1712335)) (lf 16712114389)) (node (node (lf 1204243) (lf 7084324427007554584600) (lf 1204243) (lf 1204243)) (node (lf 7084346957107568115856) (lf 13289021510) (lf 7084346957107568115856) (lf 7084346957107568115856)) (node (lf 14832853203) (lf 9445723872015111913552) (lf 14832853203) (lf 14832853203)) (lf 2089087)) (node (node (lf 4093911069) (lf 9298023790048298139676) (lf 4093911069) (lf 4093911069)) (node (lf 16845856923) (lf 129751499767816) (lf 16845856923) (lf 16845856923)) (lf 8657838161) (lf 3326221)) (node (node (lf 123705863905425) (lf 9150548925446248644652) (lf 123705863905425) (lf 123705863905425)) (node (lf 1581121) (lf 7674638252865355120666) (lf 1581121) (lf 1581121)) (lf 1117019166727536808) (lf 3342685))) (node (node (node (lf 110510650499205) (lf 864793392700719162) (lf 110510650499205) (lf 110510650499205)) (node (lf 15906250925) (lf 936847138179645452) (lf 15906250925) (lf 15906250925)) (node (lf 1008921229322158224) (lf 9445732855025110859812) (lf 1008921229322158224) (lf 1008921229322158224)) (lf 13872528070710259515448)) (node (node (lf 2080563219) (lf 8855301930079440338968) (lf 2080563219) (lf 2080563219)) (node (lf 134702591025317) (lf 6051162634893771505672) (lf 134702591025317) (lf 134702591025317)) (lf 123709890978005) (lf 70927023808609)) (node (node (lf 121506840682637) (lf 6862963506918730334248) (lf 121506840682637) (lf 121506840682637)) (node (lf 35738221912093) (lf 8191075021639542636556) (lf 35738221912093) (lf 35738221912093)) (lf 1153045214564941984) (lf 3227941)) (node (node (lf 88255274378863047984037892) (lf 9371954894725486215220) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 141300197695665) (lf 8707863086577828479002) (lf 141300197695665) (lf 141300197695665)) (lf 62129722662957) (lf 3424627)))) (node (node (node (node (lf 286739) (lf 1116985074618007563) (lf 286739) (lf 286739)) (node (lf 26940786647049) (lf 1080981571735781462) (lf 26940786647049) (lf 26940786647049)) (node (lf 1035945575865450695) (lf 8707755003485306273824) (lf 1035945575865450695) (lf 1035945575865450695)) (lf 17248952557)) (node (node (lf 94568470126724) (lf 1135039057157390448) (lf 94568470126724) (lf 94568470126724)) (node (lf 11879702695) (lf 1062947929088426016) (lf 11879702695) (lf 11879702695)) (node (lf 122609976631495) (lf 7674737350748855124028) (lf 122609976631495) (lf 122609976631495)) (lf 70926889492573)) (node (node (lf 87971199107208) (lf 9298167903037351002136) (lf 87971199107208) (lf 87971199107208)) (node (lf 9076653869361316282518) (lf 90169080578056) (lf 9076653869361316282518) (lf 9076653869361316282518)) (lf 123710025195735) (lf 141304358904001)) (node (node (lf 12819095707) (lf 963880282695057448) (lf 12819095707) (lf 12819095707)) (node (lf 103915996946589) (lf 8117414146134136815628) (lf 103915996946589) (lf 103915996946589)) (lf 16443613413) (lf 3309885))) (node (node (node (lf 9463472261) (lf 1008889889079164952) (lf 9463472261) (lf 9463472261)) (node (lf 12416524425) (lf 8855464099248444571744) (lf 12416524425) (lf 12416524425)) (node (lf 876635) (lf 6936768495413189017636) (lf 876635) (lf 876635)) (lf 2056419)) (node (node (lf 10805715081) (lf 9297861658262689251352) (lf 10805715081) (lf 10805715081)) (node (lf 11215908654132681343016) (lf 999895882286219312) (lf 11215908654132681343016) (lf 11215908654132681343016)) (node (lf 8120967193) (lf 8191345269503022563398) (lf 8120967193) (lf 8120967193)) (lf 141304224653501)) (node (node (lf 1286173) (lf 900814493943431196) (lf 1286173) (lf 1286173)) (node (lf 16711622825) (lf 8117504215927661133832) (lf 16711622825) (lf 16711622825)) (lf 6510338129) (lf 3547567)) (node (node (lf 88521357598865) (lf 7084387488397454164012) (lf 88521357598865) (lf 88521357598865)) (node (lf 8523341883) (lf 8707863078881247084556) (lf 8523341883) (lf 8523341883)) (lf 16712081637) (lf 3211601))) (node (node (node (lf 1630343) (lf 109962438246440) (lf 1630343) (lf 1630343)) (node (lf 26941055082509) (lf 891811141637423112) (lf 26941055082509) (lf 26941055082509)) (node (lf 1712209) (lf 9445624768634053771300) (lf 1712209) (lf 1712209)) (lf 16443547861)) (node (node (lf 14161240211) (lf 8264916047727113371672) (lf 14161240211) (lf 14161240211)) (node (lf 8855301943827363070096) (lf 1062963873282097232) (lf 8855301943827363070096) (lf 8855301943827363070096)) (node (lf 16846151899) (lf 129756331606096) (lf 16846151899) (lf 16846151899)) (lf 141304358756543)) (node (node (lf 51131384602653) (lf 8265105201110486532124) (lf 51131384602653) (lf 51131384602653)) (node (lf 35738222026797) (lf 7674539165976971395084) (lf 35738222026797) (lf 35738222026797)) (lf 123710025212113) (lf 3293461)) (node (node (lf 8265006124671624773776) (lf 9372062976718496792620) (lf 8265006124671624773776) (lf 8265006124671624773776)) (node (lf 70922862469153) (lf 8117414153830718210074) (lf 70922862469153) (lf 70922862469153)) (lf 8255283307) (lf 3277151))) (node (node (node (lf 7379454313395251101828) (lf 1026926277821235264) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 12684992653) (lf 1062947927746248716) (lf 12684992653) (lf 12684992653)) (node (lf 14698586323) (lf 103365904662576) (lf 14698586323) (lf 14698586323)) (lf 2056315)) (node (node (lf 14429659287) (lf 963880281621315608) (lf 14429659287) (lf 14429659287)) (node (lf 1098979476296319140) (lf 7674476113383164837896) (lf 1098979476296319140) (lf 1098979476296319140)) (lf 139103053766813) (lf 70927023611969)) (node (node (lf 990879889489084556) (lf 7084360464600666636328) (lf 990879889489084556) (lf 990879889489084556)) (node (lf 68723570810925) (lf 6936714439023520940044) (lf 68723570810925) (lf 68723570810925)) (lf 15504023779) (lf 3178801)) (node (node (lf 8412526040113757855906) (lf 1135017069743407162) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 9445602264933595545776) (lf 6936714450018637217824) (lf 9445602264933595545776) (lf 9445602264933595545776)) (lf 13429788193594314407980) (lf 3424633)))) (node (node (node (node (lf 1335429) (lf 1080987063388209219) (lf 1335429) (lf 1335429)) (node (lf 11342766245) (lf 1117024662405972080) (lf 11342766245) (lf 11342766245)) (node (lf 1035945575865442438) (lf 8191291205416773091360) (lf 1035945575865442438) (lf 1035945575865442438)) (lf 17248952529)) (node (node (lf 13892968593) (lf 6198808653873847435288) (lf 13892968593) (lf 13892968593)) (node (lf 12819243183) (lf 846775147242684452) (lf 12819243183) (lf 12819243183)) (node (lf 1108007568553951382) (lf 108864268189756) (lf 1108007568553951382) (lf 1108007568553951382)) (lf 68726792364093)) (node (node (lf 85232590831888008332066826) (lf 8264852999531353325596) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 4362543129) (lf 8707655911099364409352) (lf 4362543129) (lf 4362543129)) (lf 122610245099679) (lf 141304224686305)) (node (node (lf 8191210140627843104918) (lf 1144024267790204968) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 7084401006900703232156) (lf 8707754992490189996044) (lf 7084401006900703232156) (lf 7084401006900703232156)) (lf 1612353544697462822) (lf 3408193))) (node (node (node (lf 1155205) (lf 1134990678645768216) (lf 1155205) (lf 1155205)) (node (lf 15772016813) (lf 9298276029010826690656) (lf 15772016813) (lf 15772016813)) (node (lf 1925339) (lf 8191147092427720228900) (lf 1925339) (lf 1925339)) (lf 1859763)) (node (node (lf 14027071633) (lf 7084306412609045069848) (lf 14027071633) (lf 14027071633)) (node (lf 11216124835161333661736) (lf 990895284127760444) (lf 11216124835161333661736) (lf 11216124835161333661736)) (node (lf 1549304248956256280) (lf 8707863110767084290118) (lf 1549304248956256280) (lf 1549304248956256280)) (lf 139104664395965)) (node (node (lf 51129505521691) (lf 6862999529118679597084) (lf 51129505521691) (lf 51129505521691)) (node (lf 94905178124558541550665754) (lf 9445669789237164769288) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (lf 53332689952801) (lf 3227913)) (node (node (lf 123708011454623) (lf 9150449846254446313516) (lf 123708011454623) (lf 123708011454623)) (node (lf 12953575583) (lf 140746884644876) (lf 12953575583) (lf 12953575583)) (lf 16711983273) (lf 3342673))) (node (node (node (lf 9740061028098481635332) (lf 864785696119324716) (lf 9740061028098481635332) (lf 9740061028098481635332)) (node (lf 59926672416781) (lf 1062947927477813256) (lf 59926672416781) (lf 59926672416781)) (node (lf 1513271053890756686) (lf 114360215797796) (lf 1513271053890756686) (lf 1513271053890756686)) (lf 1040503)) (node (node (lf 5704687641) (lf 8264925054926368129048) (lf 5704687641) (lf 5704687641)) (node (lf 1532083) (lf 16577593424) (lf 1532083) (lf 1532083)) (node (lf 9224371956933029675162) (lf 9445732885811436437596) (lf 9224371956933029675162) (lf 9224371956933029675162)) (lf 1153061708849987774)) (node (node (lf 51131384569869) (lf 9298167905236374257692) (lf 51131384569869) (lf 51131384569869)) (node (lf 33539064504349) (lf 84671790792716) (lf 33539064504349) (lf 33539064504349)) (lf 123710025113761) (lf 3277083)) (node (node (lf 15235063971) (lf 9297996781644673400884) (lf 15235063971) (lf 15235063971)) (node (lf 141300197744817) (lf 8707755000186771390490) (lf 141300197744817) (lf 141300197744817)) (lf 1925347) (lf 3178861))) (node (node (node (lf 106507) (lf 1144019868133081152) (lf 106507) (lf 106507)) (node (lf 97318390243469) (lf 16577036300) (lf 97318390243469) (lf 97318390243469)) (node (lf 14698569875) (lf 108863462883376) (lf 14698569875) (lf 14698569875)) (lf 17114833147)) (node (node (lf 14429642887) (lf 1144024266716463128) (lf 14429642887) (lf 14429642887)) (node (lf 1564857) (lf 7305604282303086018568) (lf 1564857) (lf 1564857)) (lf 139103053717661) (lf 70926889525313)) (node (node (lf 990895282853224588) (lf 9371756729744811786280) (lf 990895282853224588) (lf 990895282853224588)) (node (lf 95509714816837451367415836) (lf 8191093036038052151308) (lf 95509714816837451367415836) (lf 95509714816837451367415836)) (lf 1053968771944571042) (lf 3391797)) (node (node (lf 8412526040113757855876) (lf 8855446067257749012544) (lf 8412526040113757855876) (lf 8412526040113757855876)) (node (lf 581699) (lf 90170691190816) (lf 581699) (lf 581699)) (lf 139104396091565) (lf 3219847)))) (node (node (node (node (lf 89070240841860) (lf 774702708455473176) (lf 89070240841860) (lf 89070240841860)) (node (lf 101716705222821) (lf 9150548947436481200212) (lf 101716705222821) (lf 101716705222821)) (node (lf 14027399367) (lf 8191345248612301635616) (lf 14027399367) (lf 14027399367)) (lf 111830139851395718072385586)) (node (node (lf 113260302041222) (lf 6862891440528599253016) (lf 113260302041222) (lf 113260302041222)) (node (lf 62125695688749) (lf 1062947929356861476) (lf 62125695688749) (lf 62125695688749)) (node (lf 8120885333) (lf 122058407919676) (lf 8120885333) (lf 8120885333)) (lf 141304224768221)) (node (node (lf 120407194837147) (lf 6862945485923151052828) (lf 120407194837147) (lf 120407194837147)) (node (lf 12953526453) (lf 8707709954294892953608) (lf 12953526453) (lf 12953526453)) (lf 9371954918371161129118) (lf 141303956119745)) (node (node (lf 10625756950164884652056) (lf 9371954888128416448552) (lf 10625756950164884652056) (lf 10625756950164884652056)) (node (lf 9298010295745849426076) (lf 8191291194421656813580) (lf 9298010295745849426076) (lf 9298010295745849426076)) (lf 16175128805) (lf 3211591))) (node (node (node (lf 2617319431) (lf 864776900026302492) (lf 2617319431) (lf 2617319431)) (node (lf 15772115119) (lf 9372063014101892137072) (lf 15772115119) (lf 15772115119)) (node (lf 6376005711) (lf 8117414159328276348964) (lf 6376005711) (lf 6376005711)) (lf 8121131093)) (node (node (lf 97317584773261) (lf 9297915701458217795608) (lf 97317584773261) (lf 97317584773261)) (node (lf 106114751766697) (lf 999907980940656710) (lf 106114751766697) (lf 106114751766697)) (node (lf 8255152219) (lf 140750776959046) (lf 8255152219) (lf 8255152219)) (lf 9445872513900345000124)) (node (node (lf 33537051025421) (lf 900822190524940316) (lf 33537051025421) (lf 33537051025421)) (node (lf 138001528627387) (lf 9445723832432693313544) (lf 138001528627387) (lf 138001528627387)) (lf 6510321697) (lf 3195149)) (node (node (lf 106113677893777) (lf 7896161321232462676012) (lf 106113677893777) (lf 106113677893777)) (node (lf 17114325179) (lf 7674584209669826576410) (lf 17114325179) (lf 17114325179)) (lf 16174882985) (lf 3195229))) (node (node (node (lf 1188972293469052932) (lf 837768496401563700) (lf 1188972293469052932) (lf 1188972293469052932)) (node (lf 59927477723149) (lf 806229005090111500) (lf 59927477723149) (lf 59927477723149)) (node (lf 123709085524113) (lf 120957285662756) (lf 123709085524113) (lf 123709085524113)) (lf 2089207)) (node (node (lf 10182981059645553180690) (lf 8264952076524132401176) (lf 10182981059645553180690) (lf 10182981059645553180690)) (node (lf 4094107701) (lf 14765416540) (lf 4094107701) (lf 4094107701)) (node (lf 12839366271999406669852) (lf 140753327095916) (lf 12839366271999406669852) (lf 12839366271999406669852)) (lf 70927023841393)) (node (node (lf 103914386186381) (lf 9372080982320913285148) (lf 103914386186381) (lf 103914386186381)) (node (lf 68723570860061) (lf 6936696424625011425292) (lf 68723570860061) (lf 68723570860061)) (lf 141302345474209) (lf 3244321)) (node (node (lf 55528357437477) (lf 1135017069340753972) (lf 55528357437477) (lf 55528357437477)) (node (lf 106115557105825) (lf 8707800036183045177370) (lf 106115557105825) (lf 106115557105825)) (lf 68727060930667) (lf 3309933))) (node (node (node (lf 1206988890263601156) (lf 131954818285680) (lf 1206988890263601156) (lf 1206988890263601156)) (node (lf 103915460010125) (lf 12013748250) (lf 103915460010125) (lf 103915460010125)) (node (lf 7852499029) (lf 114361021104176) (lf 7852499029) (lf 7852499029)) (lf 17114816747)) (node (node (lf 18143619768329) (lf 8265105198911463276568) (lf 18143619768329) (lf 18143619768329)) (node (lf 1564851) (lf 84671522357256) (lf 1564851) (lf 1564851)) (lf 1135028616763703452) (lf 70926620958785)) (node (node (lf 10551960982613844549654) (lf 9297996775047603634216) (lf 10551960982613844549654) (lf 10551960982613844549654)) (node (lf 103916399599773) (lf 6936768482219049484300) (lf 103916399599773) (lf 103916399599773)) (lf 15906676963) (lf 3424567)) (node (node (lf 11745435815) (lf 9150666030031676768320) (lf 11745435815) (lf 11745435815)) (node (lf 14228717700) (lf 8191147090228696973344) (lf 14228717700) (lf 14228717700)) (lf 1135039063399415980) (lf 3539325))))) (node (node (node (node (node (lf 548869) (lf 94567664214060) (lf 548869) (lf 548869)) (node (lf 1384489) (lf 9372081002112122585152) (lf 1384489) (lf 1384489)) (node (lf 12027664488512300269574) (lf 7674737335355692335136) (lf 12027664488512300269574) (lf 12027664488512300269574)) (lf 70926084186161)) (node (node (lf 85771571798148) (lf 1080981567977685078) (lf 85771571798148) (lf 85771571798148)) (node (lf 1433647) (lf 891811143248035872) (lf 1433647) (lf 1433647)) (node (lf 1761367) (lf 122057602613296) (lf 1761367) (lf 1761367)) (lf 9372081034554964132026)) (node (node (lf 88520954929289) (lf 8486511163792654336024) (lf 88520954929289) (lf 88520954929289)) (node (lf 1368215) (lf 7305649318299359805448) (lf 1368215) (lf 1368215)) (lf 69825498701855) (lf 141304359002305)) (node (node (lf 14966595743) (lf 9150449844055423057960) (lf 14966595743) (lf 14966595743)) (node (lf 106115557073053) (lf 8707655913298387664908) (lf 106115557073053) (lf 106115557073053)) (lf 2007269) (lf 3522875))) (node (node (node (lf 106501) (lf 109961364504600) (lf 106501) (lf 106501)) (node (lf 101716705222793) (lf 9150593984532266614870) (lf 101716705222793) (lf 101716705222793)) (node (lf 876623) (lf 9445732852826087604256) (lf 876623) (lf 876623)) (lf 2007219)) (node (node (lf 10805715085) (lf 8264843990133075312664) (lf 10805715085) (lf 10805715085)) (node (lf 62125695672361) (lf 936847140595564592) (lf 62125695672361) (lf 62125695672361)) (node (lf 8120967253) (lf 8707800060372300988486) (lf 8120967253) (lf 8120967253)) (lf 141304224719069)) (node (node (lf 981886983952629915) (lf 6641602571436743295004) (lf 981886983952629915) (lf 981886983952629915)) (node (lf 12953526425) (lf 8707754990291166740488) (lf 12953526425) (lf 12953526425)) (lf 53332690051153) (lf 9482770504547611443392)) (node (node (lf 88521357631633) (lf 7084360466799689891884) (lf 88521357631633) (lf 88521357631633)) (node (lf 8523358271) (lf 8707854071681992327180) (lf 8523358271) (lf 8523358271)) (lf 16175128777) (lf 3195211))) (node (node (node (lf 13355786375) (lf 1080950781652107294) (lf 13355786375) (lf 13355786375)) (node (lf 128655344124066) (lf 1112479277041090568) (lf 128655344124066) (lf 128655344124066)) (node (lf 14966972615) (lf 8191246171619522560036) (lf 14966972615) (lf 14966972615)) (lf 16712114357)) (node (node (lf 221203) (lf 900814493674995736) (lf 221203) (lf 221203)) (node (lf 8855301943827497320616) (lf 16577511494) (lf 8855301943827497320616) (lf 8855301943827497320616)) (node (lf 16846135515) (lf 8707863116264642429008) (lf 16846135515) (lf 16846135515)) (lf 14093889002893577470014)) (node (node (lf 6241394717) (lf 1080973872201596956) (lf 6241394717) (lf 6241394717)) (node (lf 9224227824150620029082) (lf 140746616209416) (lf 9224227824150620029082) (lf 9224227824150620029082)) (lf 6510223393) (lf 3195157)) (node (node (lf 123708011454617) (lf 8855446056262632734764) (lf 123708011454617) (lf 123708011454617)) (node (lf 35738221944865) (lf 8117360110635189665818) (lf 35738221944865) (lf 35738221944865)) (lf 1117024664419893416) (lf 3162463))) (node (node (node (lf 92919001325701) (lf 1080966174814896186) (lf 92919001325701) (lf 92919001325701)) (node (lf 12684992677) (lf 936825696293617676) (lf 12684992677) (lf 12684992677)) (node (lf 1080978823360086160) (lf 129753378816036) (lf 1080978823360086160) (lf 1080978823360086160)) (lf 17249018101)) (node (node (lf 10268893331) (lf 9298023787849274884120) (lf 10268893331) (lf 10268893331)) (node (lf 846777897163571364) (lf 6493884492663606050824) (lf 846777897163571364) (lf 846777897163571364)) (lf 139103322218715) (lf 70927023808577)) (node (node (lf 121508719763613) (lf 7084324435803647606824) (lf 121508719763613) (lf 121508719763613)) (node (lf 68723839311917) (lf 8707583855704349605900) (lf 68723839311917) (lf 68723839311917)) (lf 9445746397716005126304) (lf 3309861)) (node (node (lf 88255274414894044026257412) (lf 9150666023434607001652) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 141300197695649) (lf 129752707727386) (lf 141300197695649) (lf 141300197695649)) (lf 68727060930605) (lf 3252619)))) (node (node (node (node (lf 77978150488493595035746308) (lf 1116985074618228776) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 31338833158153) (lf 1117010368754810966) (lf 31338833158153) (lf 31338833158153)) (node (lf 963883583378350214) (lf 108862389141536) (lf 963883583378350214) (lf 963883583378350214)) (lf 16175177937)) (node (node (lf 10671497351) (lf 1144046256412147824) (lf 10671497351) (lf 10671497351)) (node (lf 12819243183) (lf 12013797408) (lf 12819243183) (lf 12819243183)) (node (lf 118211661586583) (lf 8117459208518689669180) (lf 118211661586583) (lf 118211661586583)) (lf 70926889492541)) (node (node (lf 101165808427158) (lf 9371954879332323426328) (lf 101165808427158) (lf 101165808427158)) (node (lf 4362543157) (lf 7305703361494888349704) (lf 4362543157) (lf 4362543157)) (lf 140202833862871) (lf 141304224751857)) (node (node (lf 14966579355) (lf 1008916278968844328) (lf 14966579355) (lf 14966579355)) (node (lf 139100905971885) (lf 103363488743436) (lf 139100905971885) (lf 139100905971885)) (lf 15906676901) (lf 3326269))) (node (node (node (lf 11074084997) (lf 1026904287588679704) (lf 11074084997) (lf 11074084997)) (node (lf 6789194545579406164104) (lf 8855473106447699329120) (lf 6789194545579406164104) (lf 6789194545579406164104)) (node (lf 12175328519692063621130) (lf 7305703376888051138596) (lf 12175328519692063621130) (lf 12175328519692063621130)) (lf 2056403)) (node (node (lf 11879456905) (lf 8264852997332330070040) (lf 11879456905) (lf 11879456905)) (node (lf 91882494649641645491191848) (lf 1062947930162167856) (lf 91882494649641645491191848) (lf 91882494649641645491191848)) (node (lf 1549291054145634328) (lf 8707854103567829532742) (lf 1549291054145634328) (lf 1549291054145634328)) (lf 141304224522429)) (node (node (lf 2214830107) (lf 9297933718055750565916) (lf 2214830107) (lf 2214830107)) (node (lf 16711622809) (lf 8191291192222633558024) (lf 16711622809) (lf 16711622809)) (lf 8657838175) (lf 3383707)) (node (node (lf 106113677910169) (lf 9297996777246626889772) (lf 106113677910169) (lf 106113677910169)) (node (lf 8523341871) (lf 122055186694156) (lf 8523341871) (lf 8523341871)) (lf 16175112393) (lf 3244369))) (node (node (node (lf 13355901063) (lf 1008898685172187176) (lf 13355901063) (lf 13355901063)) (node (lf 59926672416805) (lf 936847137911209992) (lf 59926672416805) (lf 59926672416805)) (node (lf 1513271053890756686) (lf 8117504231320823922724) (lf 1513271053890756686) (lf 1513271053890756686)) (lf 16443547829)) (node (node (lf 945853788618670227) (lf 9150359763266782461976) (lf 945853788618670227) (lf 945853788618670227)) (node (lf 434227) (lf 1062963869255565392) (lf 434227) (lf 434227)) (node (lf 14967070875) (lf 140751448047696) (lf 14967070875) (lf 14967070875)) (lf 1153061709118619870)) (node (node (lf 4093878285) (lf 9371909845535072895004) (lf 4093878285) (lf 4093878285)) (node (lf 35738222026781) (lf 8117261023746805940236) (lf 35738222026781) (lf 35738222026781)) (lf 141302345490653) (lf 3326229)) (node (node (lf 8265006124671624741008) (lf 9372080991117006307372) (lf 8265006124671624741008) (lf 8265006124671624741008)) (node (lf 96718788228421268288241712) (lf 103364428267546) (lf 96718788228421268288241712) (lf 96718788228421268288241712)) (lf 15906726115) (lf 3318163))) (node (node (node (lf 7379454317793297612932) (lf 1080969473349779520) (lf 7379454317793297612932) (lf 7379454317793297612932)) (node (lf 15906349229) (lf 9395658764) (lf 15906349229) (lf 15906349229)) (node (lf 14295916691) (lf 8117459201921619902512) (lf 14295916691) (lf 14295916691)) (lf 8523849851)) (node (node (lf 10671546515) (lf 1008916277895102488) (lf 10671546515) (lf 10671546515)) (node (lf 1098981675319574692) (lf 76974940848136) (lf 1098981675319574692) (lf 1098981675319574692)) (lf 139103322218709) (lf 70926889590897)) (node (node (lf 990895282853224602) (lf 8264952085320225423400) (lf 990895282853224602) (lf 990895282853224602)) (node (lf 68723570810909) (lf 7305649320498383061004) (lf 68723570810909) (lf 68723570810909)) (lf 15369789603) (lf 3211569)) (node (node (lf 8412490009117514285188) (lf 8855446063959214129210) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 9445602264933595480224) (lf 7674584212968361459744) (lf 9445602264933595480224) (lf 9445602264933595480224)) (lf 13429788191944845590572) (lf 3449251)))) (node (node (node (node (lf 1204359) (lf 702645114417414168) (lf 1204359) (lf 1204359)) (node (lf 97318121824393) (lf 1135039060915486832) (lf 97318121824393) (lf 97318121824393)) (node (lf 14027399367) (lf 8707800039481580060704) (lf 14027399367) (lf 14027399367)) (lf 17248952497)) (node (node (lf 11745353863) (lf 6346382606463792283672) (lf 11745353863) (lf 11745353863)) (node (lf 1433767) (lf 891811143516471332) (lf 1433767) (lf 1433767)) (node (lf 1108003719927611542) (lf 9445624781828193304636) (lf 1108003719927611542) (lf 1108003719927611542)) (lf 114852675792889672658419772)) (node (node (lf 85232590957989897477251082) (lf 9371657643955939688476) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 8120705081) (lf 96766150443016) (lf 8120705081) (lf 8120705081)) (lf 9371954918371161194702) (lf 141304224686273)) (node (node (lf 1318945) (lf 8855446054063609479208) (lf 1318945) (lf 1318945)) (node (lf 9298023808194401697964) (lf 108861046964236) (lf 9298023808194401697964) (lf 9298023808194401697964)) (lf 15504007367) (lf 3440961))) (node (node (node (lf 1351813) (lf 774704907478728732) (lf 1351813) (lf 1351813)) (node (lf 12550774947) (lf 9372063005305799114848) (lf 12550774947) (lf 12550774947)) (node (lf 15705260238) (lf 8707655926492527198244) (lf 15705260238) (lf 15705260238)) (lf 1728691)) (node (node (lf 14027202705) (lf 900812294651707416) (lf 14027202705) (lf 14027202705)) (node (lf 97318524526737) (lf 1062952878165819452) (lf 97318524526737) (lf 97318524526737)) (node (lf 1794139) (lf 122059079008326) (lf 1794139) (lf 1794139)) (lf 139104127525053)) (node (node (lf 1946378253) (lf 7084360458003596869660) (lf 1946378253) (lf 1946378253)) (node (lf 11585104750433446281242) (lf 8191345235418162102280) (lf 11585104750433446281242) (lf 11585104750433446281242)) (lf 70925010329633) (lf 3260681)) (node (node (lf 88521223381137) (lf 9298023798844391161900) (lf 88521223381137) (lf 88521223381137)) (node (lf 17114341567) (lf 7305631313796454940698) (lf 17114341567) (lf 17114341567)) (lf 15369576617) (lf 3227993))) (node (node (node (lf 1188963496369373188) (lf 1080958478233501740) (lf 1188963496369373188) (lf 1188963496369373188)) (node (lf 33538124849165) (lf 12013600776) (lf 33538124849165) (lf 33538124849165)) (node (lf 1513271053890756686) (lf 9445669804630327558180) (lf 1513271053890756686) (lf 1513271053890756686)) (lf 974951)) (node (node (lf 5704687645) (lf 7084360455804573614104) (lf 5704687645) (lf 5704687645)) (node (lf 1466531) (lf 1153035862406725683) (lf 1466531) (lf 1466531)) (node (lf 1810525) (lf 129757136912476) (lf 1810525) (lf 1810525)) (lf 1148555360443547838)) (node (node (lf 88521223397517) (lf 9371954881531346681884) (lf 88521223397517) (lf 88521223397517)) (node (lf 68723570860085) (lf 9445426597056309575692) (lf 68723570860085) (lf 68723570860085)) (lf 141302345490593) (lf 3490079)) (node (node (lf 1859747) (lf 7822284277342989189172) (lf 1859747) (lf 1859747)) (node (lf 141300197744801) (lf 108861986488346) (lf 141300197744801) (lf 141300197744801)) (lf 2056427) (lf 3195245))) (node (node (node (lf 221195) (lf 117661167124566) (lf 221195) (lf 221195)) (node (lf 130304007577765) (lf 891811142845382682) (lf 130304007577765) (lf 130304007577765)) (node (lf 981902380739747986) (lf 8117504237917893689392) (lf 981902380739747986) (lf 981902380739747986)) (lf 16980599019)) (node (node (lf 7895918115861830975622) (lf 7896161310237346398232) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 1515687) (lf 7674539163777948139528) (lf 1515687) (lf 1515687)) (lf 1135030266232520916) (lf 70926889394241)) (node (node (lf 1302559) (lf 7084387486198430908456) (lf 1302559) (lf 1302559)) (node (lf 95509714830349899516968988) (lf 8707601870102859120652) (lf 95509714830349899516968988) (lf 95509714830349899516968988)) (lf 1876069) (lf 3424565)) (node (node (lf 3154452519) (lf 9150593972437638709312) (lf 3154452519) (lf 3154452519)) (node (lf 811075) (lf 9445471644047699640352) (lf 811075) (lf 811075)) (lf 139104127590573) (lf 3375485)))) (node (node (node (node (lf 1089541) (lf 783709907710230552) (lf 1089541) (lf 1089541)) (node (lf 11879653541) (lf 8855446078252865290324) (lf 11879653541) (lf 11879653541)) (node (lf 1712329) (lf 8707854082677108604960) (lf 1712329) (lf 1712329)) (lf 2023669)) (node (node (lf 113261375783046) (lf 7084252369413516525592) (lf 113261375783046) (lf 113261375783046)) (node (lf 35737416622121) (lf 12013830180) (lf 35737416622121) (lf 35737416622121)) (node (lf 5839167513) (lf 129754989428796) (lf 5839167513) (lf 5839167513)) (lf 141304224768189)) (node (node (lf 102815008776339) (lf 7084306414808068325404) (lf 102815008776339) (lf 102815008776339)) (node (lf 12416622761) (lf 103363220307976) (lf 12416622761) (lf 12416622761)) (lf 9371954918370892693662) (lf 141303419248833)) (node (node (lf 87046201075363972919820312) (lf 9298275998224501112872) (lf 87046201075363972919820312) (lf 87046201075363972919820312)) (node (lf 9298023808193998979228) (lf 8707800028486463782924) (lf 9298023808193998979228) (lf 9298023808193998979228)) (lf 16711999717) (lf 3227975))) (node (node (node (lf 4764803079) (lf 954848892573876252) (lf 4764803079) (lf 4764803079)) (node (lf 102266259734690) (lf 9372081028500401651824) (lf 102266259734690) (lf 102266259734690)) (node (lf 6375989319) (lf 8707709969688055742500) (lf 6375989319) (lf 6375989319)) (lf 8121131061)) (node (node (lf 97317584773257) (lf 9371702677753190219800) (lf 97317584773257) (lf 97317584773257)) (node (lf 97318390276241) (lf 1112511167039520838) (lf 97318390276241) (lf 97318390276241)) (node (lf 6241869851) (lf 8191345275000580702288) (lf 6241869851) (lf 6241869851)) (lf 9445872513899808129212)) (node (node (lf 51129237069837) (lf 7822284264148849655836) (lf 51129237069837) (lf 51129237069837)) (node (lf 12685107355) (lf 8707863076682223829000) (lf 12685107355) (lf 12685107355)) (lf 70925010313297) (lf 3244301)) (node (node (lf 123705863938193) (lf 8265096202707324796972) (lf 123705863938193) (lf 123705863938193)) (node (lf 12819226783) (lf 8707601877799440515098) (lf 12819226783) (lf 12819226783)) (lf 1117024664420122824) (lf 3244381))) (node (node (node (lf 110510650499207) (lf 864790094165835828) (lf 110510650499207) (lf 110510650499207)) (node (lf 11879686309) (lf 806234502648332300) (lf 11879686309) (lf 11879686309)) (node (lf 132505178546321) (lf 9445723847825856102436) (lf 132505178546321) (lf 132505178546321)) (lf 2023655)) (node (node (lf 10182981059645553131524) (lf 8264979098121896673304) (lf 10182981059645553131524) (lf 10182981059645553131524)) (node (lf 4094074917) (lf 14899634270) (lf 4094074917) (lf 4094074917)) (lf 12839492374438441861148) (lf 70927023841377)) (node (node (lf 121506572230797) (lf 9297915704756752678942) (lf 121506572230797) (lf 121506572230797)) (node (lf 35738221977645) (lf 7305631306099873546252) (lf 35738221977645) (lf 35738221977645)) (lf 141302345375905) (lf 3277089)) (node (node (lf 55528894308389) (lf 8855401024664405458996) (lf 55528894308389) (lf 55528894308389)) (node (lf 141300197728433) (lf 114359544709146) (lf 141300197728433) (lf 141300197728433)) (lf 68726792478821) (lf 3285391))) (node (node (node (lf 1206988891270258698) (lf 136352864796792) (lf 1206988891270258698) (lf 1206988891270258698)) (node (lf 130304812884133) (lf 16577151002) (lf 130304812884133) (lf 130304812884133)) (node (lf 761941) (lf 8191345257408394657840) (lf 761941) (lf 761941)) (lf 17114816731)) (node (node (lf 2214797321) (lf 8855401009271242670104) (lf 2214797321) (lf 2214797321)) (node (lf 1466535) (lf 7674566185375712411656) (lf 1466535) (lf 1466535)) (lf 1135030266232471708) (lf 70926084087873)) (node (node (lf 10805829787) (lf 9371783751342576058408) (lf 10805829787) (lf 10805829787)) (node (lf 139100906021037) (lf 7305703363693911605260) (lf 139100906021037) (lf 139100906021037)) (lf 15369789605) (lf 3359035)) (node (node (lf 15503532199) (lf 9298239982621621616704) (lf 15503532199) (lf 15503532199)) (node (lf 15302459524) (lf 8707655924293503942688) (lf 15302459524) (lf 15302459524)) (lf 1135037413930598572) (lf 3359103))))))
set_option maxRecDepth 524288 in
private def p22968 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x17b43eb87f50eb61dbc0cd82b3050e04146f08aea9bc7377c67583c7192210a4213807f0e861cf43e787f50fba1dcc3ad85ed0566066c6538287020a2c9c6f0c0410162339a6d0cda11bbf094c1288b949b4310e421484271b421fd43b78ceb078e0acc14380a30082377c5758d79164d377e21c8da10fea1dbc15982870146006400882b5040e109c1068de1172a2dbc2f687db0fbe1e2c6ef4de19b421fd43b782b5041a10e41598287014600640088207085236c403f8c490e861f3c3c68ddf86ee0b6c6eec58b03e133ae2148da519d62d7a6e0c7910e8936ce0bb8dc09b5b10a46d64c919b6610f46488187196d368e00c809e992336cc0bb8dbb087a368c6488c931806063c5e584270bda1f543f98751025e373e21484251a89368e6dd843d087210a46e78c0b1b460f1c3eb87dd0fea1f3c3b7874305660a1c6ee8b250082027c0528dad172537766e7843d1816368c1e38dbb0fae1fd43b782b50eb632d46d981771b6208345c98c47006637440968ddb84d202326e7cdb302ee36ec0c78dce9bb31f7c3af4af58872109c5ea8af50bda010405287d7013e375e3fa82871bab1dbc1594dd38fe61db23dec7f50f79374607f819a9b9f109c65d8c0f17ae17b41e381330fae1fd43ad8dc18a8e06826d9cc95087237046da8db31651373602484969b6710f46d98dcd196d36ce6dd8db3197937366dd8dc10872155c6e380a7013a02840258049050e10a42138425158e32ec56283d70bda073c0e687d50fae1f6407c812d02ae1fcc3fa87e717ae1d443b78749018e008c06c82b3069604626e3ccbb1b622e5a6d3c0a71b4e004404e4dc19b7610e46e08db91b8e2ca26e5c54708b137263ed8d0b09bd371e6078dbb1b8210e41e38427197617b43eb87db0fea1f7c3b7878b05660ad41438207041a028c62580110032371416d814506ed371613481ea9b87130c28e4dc1889a0a6c21c8c0f078e36843fa876f05660a1c6dfc0a1014601040614da1884e1f5c2f68da09b7b130c2a7851c9b7732541298cba9b730104052809c9b6f053426f4db5808202b404e4db3884e32ec2f687d70fea1eb46d74db1804236626d7c54508b136865ca843908521cf46d0807f0082052404e80ad181936b60a4807e9b57133c0924da98e8a1e443da84589b47109c65a8da31921369e0538165010d36962138c0d1806368e12985ec9b431cf43eb84270bda2c9c5ca8d9f804201f26cec459056a366e6b787b29b33109c6be4d978cc219742904d958cc2197428b4d9383260f040514d9184aa09746364d8f83a600726c6c115001201626c5c02100b1362619f8126976f061c0c78bb69b0f04c46b580c71a811d563ef87549b0b00c403746a98d3e1aa431c4d83808e106c2084d8184ce35fe0e981ee9a871f543ee87f30f9e1d443a18d429afb35d403e4d7b8d2a09740aa8d798bda33ae675807e87af0f5c1f3830c9aef0b6416b801c9aeb33ac2f64d738a72151c60e4d718a722e926b7c7cf0ee535b60c3851899ab1ed43e28451084a1372662cd6d198a14b429c8cd4998b35b46628525199535b629785450a7632fa6b5c075004e050c03d4d6980da01ac195810e9acf060c0c2830c9acb00c41ff4d638a8211626b0c027010233ac2f54d5f8f9e1f7228fc0370801146e28f84310a35357621984350a31356e07884948da71974369437f86fe19ec35d4d5985a60c841754d578aa213ea6aac07d1aa711446a8c7450f221ed26a7c3b707d935363f387349a6711e427b47ff9a661ffa6a5c7f50fad33fe32d8cfe9a930cbc67f433585a20cd2400c8010ffd351e18283f09a8b031c08a4d4380f6001408a4d41822a34fe676873a9a7b11ac24b47778fde1dda3bfc8010efd34ee3058607199934e631786bc8ef3054c5a7472d8e5a1de269bc65d0cea1b3a69ac2d3070a0c7432582ea9a6720043f44d318f2e1fb63f787ec85df0b4c17747758eea1faa3f0c13b16911f4e0ce873d0fea1d6a3bdc7e10fa51dd63fd87748e5f1cbc3bd82f09a5f193c1764d2d8cba0f0436a42e985a60ba2176c2d305d934ae338833385a20cca694c6750da1349e2e98d2583a60902691c8cf094e23222f2c8cd1212179448246c38fbe1d2a35fc4c902490b9e16982e68c431b0c31086be9a43247c4b6835512ed33d618b831312d9260e33080ed08d612524c0c2f119ea1e4a1f9c987130612744c041138c4218bc242410d82260be408643ef87e60bd41f74d1f9316261437289869a3b27ec51986fb146d28ee4fe8a3b0dc228f268dc16507cb00d404343d587ca0f541864d198066022268bc30307d9345601a83fe92171dac3f7877c920300d4044427584ea022247dcd1511f6240424d890a9a2b23dc47e849d11f123de25084a711ed344e014824d00fa34461588d0f8e7a1fd43b74ce5813a027c036806b01e60efc1958ce49a1b1d04685c7df0f8134262e984369a0f09c42fd47678f9e1d9a682c44508cd33a60148ce900fb01d403e4d03841a340601f805899ff190c3354cfd84e2022267dc263011133e6148809e99ef08ac036479b8fe61e6a67ac8010ef533ce07f819c99e300541ff4cef820e0c32676c7f30ea133ae3ee87cf0e8533a60f287658e7e1f9c3b24ce7888a027a672c65f03fe0c32671c3bd0d020d1a670c2050b350afe15f80830509337e11482190619) (q (ReplayFast.packedGroup 6 0x377c561874b0d122f5460783c71c0a13242148425172e32dc5eb81791b0d381627d812d08522e5c65b807f0a620404701c7411bb2068a700c03708052f563478cbd087202d45ea45739b2e146424b80f10ae537fe08080da8ae7365c28c851d092e1b2c18080f50c7210dc2b9801c9bfb1f9c3a44dfb818e0462561c4390e96153456180ab1bf3107c2324dcd82060176011805c958710e43a5813d0d12153426184f71586130c2a68187016a36966cb85191b9a0272561cddf027a1a243a5854d098613dc27d812d087210a46d28c0d172a0f1c03f87430f9e1dcc15982871b1a2b0c261854d0a32028c6e6c46b1b99369609e86890e96153426184fb1b1a36926fac1d303e137ce2ea84369b4b04f43478ddf0e96153434484c309f613dc21c85191be637dc6d24ded8bae37b26d2c46b0872130c6cb8479025a05ac6d283c70852109c14382b30ede1dc43fa87e70fae1cf43a387350bd601fc2bb8df515d537de02080b1013937d607f802301b60384062800905b60b7c095805516de081c0e9823303d937ce21c854d09861464235851d1b2e2a1c60886cb090637be21b8ded8baa18e26f5c61508c537a607f8dcf0336379e3a88de38fe61d626ddc041014a027a3a5c13d0e96325e65d869519611d2e64b813d0d121d2c0b28dd11aaf130c6ab474b8e9637426bcc041005a0294036476d8f6a1d863c887608e9736ec64b874b02ee063c3b64d3d8cc234f23b6cc0f17ae0f1c0998dcf0ea21fcc3b68759056a066c10380f901fe2ca4020802d014a01a23a5c13d0d12325c6dd874b0d1e32ea3a5c4391b722ca42618cbd181e153c1e384fb09ee04b40af847917ae03fc063802301b61d243a587e70fbe1dc439b82b3050e028c01c8056992f35e464b4db3878e06826bcc13d1af2374434484c30aa213ec27b812d02b611e46ef8439030e36d42148b97165201fc010873b0e7e1fcc3f387510e9210a42128bd7018e04641ab80de9b4b37340514d79995236946bc8ddf0872303c5cb83c71b5a1d0c39e87cf0fea1dcc3ad82b3050e36cc0504da59bbe0a6c0618041181e2e5c1e38d79087236946d64ddb8566068414381770145375e21e8cb49ba332a46e3c43d196d36963a1873d0f9e1fd43b9875b05660a1c6d980a29b1b063c0b54d458ab611926a1c4cf024d34660eb824699d700cc6ed4cb383a608fa649c531020a068a648c157010d32364be834b12e5300e19383ea8fb314a426f413d827a32523c4c5ed0fb61f7c3e08b8a827b1e2409e80a708721f640968087002202740bf813917ad1f66648813d1bda109c64687890fb205dc0bf87d50fe61d446e78bd68fb3324409e8ded0f12029c21c84271b72369c04e80a100720a1c3ec8c8d084a1f5c3ed87f50fbe1dbc3e082b30792300c291855f09be32ca601c7d70fea1dbc15983c5039e03e421287d70fb61fd43ef87330f822bd45918b8b88fe138257ac02300ad1f6621c8da71b7237b40538429084e10946538c031642328c2f683c50faa1f643ed87f30fce1f7c3a887490f82137c29181cd039e055c07c8bd1018e008c08c834b01b104f609e8c93171609540138d98827b1e246758af502fe2e5c09e8bd699d7377c3c48af502ee05fc2148427084a32ec5cb8bd71a8617b257ac7891bbe2bd264bc429084e32ec5cb8d7b19612bd621c8db51b8e2ca23c4cc950f1205146074789992233ac6f68af5084e303c1e3878902ee34646a28c971b19368600981289b1b02ac3ad876f03360684159828719ce004402080871b1a14ac5eb815f1961363607f8b249a8b33ac648878902ee37b42138def191934661e38ded084e329465385ed0fae1fd43ad853103411e2660783c7192233ac6f68788992f1fd43eb8c8d8bda32ea601cded1bae10e42138ca71bce17b25dbc435048d2bd6648843919d62bd40968bb7180632340558087002204bc04e818f17952ede57a8c97027205145db4c9795ea05146f14af599d6324457a8c93191a02ac64b8249049e346461d4c9799d6324457a8c8d015610e464b8bcb031e37a264bc42715ea324c2f687d70fea1dbc3ea87f30ea233ac6488c8d0156300c21c8429084a363464b83cd05660a1c05081771a89363605584391b412f5630a846895eb33ac64884271bda37ac0bb818f1b4a0f1c6c68af517aa17b43eb87f50eb637426c6c3c7192237b42148427084a37bc2f68ca7015637c46248d8d164e01040168ce701120a1c11882b30ede1fd43a98115018a00726c6c429084a009410682b50ede1dc43fa87e70ea61cd46c64df184d234626f7c429084a37ba6d2cdeb02ee10a42128da5176e37be3ea87f30ea235126f5cc9119d637b46f183c71bd537b6124824b04a6312465380ab1a3137ae64887898f12375a6f4c4cf013a028400b8011025608cc0444dd7887236e42138b21164e02ac2f680a11bae1f5a3c4c439084e379c2f68ca7015602740508011050e0224159876f0fea1e241bb826905be31226f3c7d70fb61fd43ef876f0f160acc15a8373050e083419880a1014602ac00c8c431bcb09a411f4de399d6324421c8c07181a369405582530fae02843fa82870ede0acc1e48c111b4318542a9846899d733ac6bc8c0302862e2a6bcc14f028a2d7a675c429084e33ac6498b8b04aa35e2675cc91084e377c67583c71b4205dc6f18b91172a) (ReplayFast.packedGroup 6 0x1e443da84529b9f056c35f4dc98e7a1fd43998dc58206015a039c22b00e301c400880729b7f1a5426f4db9807e362a6d8c1050a7a068a6d6c03f063107d6111830c83db07d400a81ec9b1b11b426a4d7b83160c3268cc4c50c713406005805499c7374c6e84be1845a0c323a9c7f50ea51d7e705875e97170c941f54af58baa346256dc30d00960a5c0514ad78eb6068a567c6670e511f46267818f0fa12b2e5c78c9b02963012533c73313671fd439e4961820a0434418490b804634023f1c03f0fbb008c18c47db806e0ffa3ebc2d519c51f4609287c1802e02723c5c67f0da51e2634a85ec8ee7267c4cd86e513451d5e14c830c8ea31ccc02b47498cc2012424c434785aa0eec1a34199884e109434a81988ae7150c26f449785aa0d1a214c661092d0dce11a84368633041402b413d8bae18e2064c13d0876032464c41f783a60912064c0c9027a10fc21d8373087204f421d80c903ee029c6d38319013a00446488cc302822f7a18cc0c9027a10fc21d831906e7061c6644319819207dc09e843b0872369c2138425199a330c12986950f1107de06481f702790b6e0a78153173507de21d8ba1029e109c21d8ccd04a62e8421c843f1992061c6da8b33004201f43a187cf0fba17ac2bb873f0fce1d2439d87f30ea21dcc6d8868f199e10a46bd8cc31b7a1b2c36684c30aa214643448ad515a607dc15982b5050e081c10680a318aa004400c804b009207c418682e509ee37cc145c46b0c7107de21f843b199215442148425078a0d441b18dfb17be056c35f81cb018a03e406c40c9827a10ec0648c98833719a418641999b9217b208bc7e30c39032609e843f0876332409e843b199a045c064813d0332066c21d818f03ee04cc0a68bd883ef066c0c7817704a610ec2138cc30d2a17b43ea87f30ea20a2a0cdc1450335068605180170255066e21d84391b720f1c129842719862ccc34a85ed0fae1f6c3fa87df0ede1e2c15982b506e60a1c10683310146315400c8de48333094c064813d0876109c60986950bda1f6c3ef87c1027a10ec0648c1302a604f421d80c9182610945c54117819204f421f843b0852109c08b8cbf173a35ec6634117827a10ec0648199078e0a6c21c8117027a10ec064819a833f1f443ab419b8852109c6618d7b174106662148427182e304c6bd8b60819303240d08569027a03240cc85231c220f1c0fb8145087610e40cd8b311b7205dc0c7819f17b907de09e8e11028a04f406481a105360fbc70883c7087607da0d0c13d019210ec21f854f1991067e6e781010ea2378c0cf419b807e04140d1875f0fbe1cdc57a41998a4606842a7843b053610e40cd83c705b62e7c1288149033236b216dc43b0a4606842a7819b078e0a6c1f7814503ef333c30d868f128613cc4ff41a1887e10ec14d8439173a331c60a825502920f1c70781998e861cf43e787f50ee61d6c15981a1050e05dc6df40c9827a066421d8ccd01920a6c1f782531c2205140fb428b8876373c5ef41f7878e0a6c30d886f1c2626ca064c0c9087e10ec2138b9d1996331c12a868f1aea383a064c43b053610e40cd83c70192045e5658acf173e09446d687430f9e1dcc15982871b7e05dc0c7811717b903261e3843b084e094c16d8177031e0c6434785ed0faa1f5c3ed87dd0fe61fd43ef87cf0ea21dbc3c587431b5a0ad41598a67169a04cc0fb8429084a0dcc1bb82d106220ea408a80c905150c665d18adb15ae045c5f042db84a60f1c14d843b0872109c6df8287199e1a3c2f687d70fea37520cdc427182e306c5b082530d1e17b43ee87cf0e86053c214807e833304f421d81991999045e09983c7085210941288dad0e861cec39e87cf0fe61fd43b987510eb60acc15a8115022e066c0fb83a901920c64145c2f112160a2a0ccc13d1b1a383421382530bda1f6c3ef878b0fae1fd43b7875b087e10ec0cc8c15028a0f1c21c837705b615cc0bb82b303360a1c6dd8105165d15ce1e38db9165e0acc15a8287040e08340518c51002200646e24199884e094c2f687d70fea1dbc21d85731c220f1c21c82b3050e36ec599819902ee063c5ef81331bd106666de80a10e061c1c4fa896113660664709c0831285384621d8c189c1f10fc21d8b9d1b5a3052706c13d04a6109c6c685ed0fba1f3c3a1843b183236b45d04d8d9b1a1a2409e85731c19374e21f8cc88ae7094c21d84c309f613dc60c812d02be0f1c5ef84c3087610e46e98b331bd205dc01a8483090215ca6e9c4391b7236ec0bb82871b9e0acc6e987509b1b04f4344825308763634706c43f087633226c6c4c309f62e8414d843918320f1c6d687430f9e1dcc15982871b1a36fa705c7df0e6d382623f84dc81d303a46b44e07820a0172702c1791bf314c46794ddf8202008c06d4d63879a152408081a29973137464bc7bd0f59324e2bb8479080530463a287910f6a358a09ec13d19291d2e19383eb060a044209ec13d0e96325a5eac7330e8f1fd43a347358fce1cd402e4b2b883e37aa561c30507d51d2e561874b027a0a6c0558b2b0ab615641f78cbb0ab2156c3478c1102020f1c01a808709e20ff422d8421021a2392595cac30e9602ac21c8df8958732ec6ef8ac30e9604f421c84290d1e2f54291855b0ab230445cc8cb9078e052403f873d0fea1d6c0d08c9302ee37dc5954bd5827a))) (q (ReplayFast.packedGroup 6 0x1eb44d98ee9804e054403d4ee7807e101a33cc33f0251080600e8d7704020c3233bc6770cf210da247c633060e123c2cd43358ce60cd2772c3b1092d349e0268449013d19ee38183c11a510ee6325867b092e0bd41dc8d2705d13b8e1d383d09dc3182436446758cea1b4a76fc60f08c51f6625c87d88ea300dc0e9858b0ea13b76014825b00f93b6e21385ea9bab19946ea4ed987861b5a13ac03304e93b5e2198d5d0a2e0f0c36843d382b60f4a76ac4c31d653b4e7678ed19aa23aea6e0cdc119a93b3e0108ecd829601ea765ceb908a13b262648128885f10bc68584da9cc318042fd86771cc1126e0138137018e01ec39d873f0f3637f4203849b0946036a763c44b030e0272762c0370b16100a75fc9b31d7e1eb42284ec38ba2173c760c483090218e275fc03f0e761cfc3cd8d4d080e128c02b4ebd8206036a75dc54108a13ae639c87b49d6f1aac27b4eb58f3e1eba64bcc9709c53ace22585189d631b24757cd5100f915be2b7856d003a104c20884471ab53ab60128e8a8323064404e4eab8012015274ec4cd1d3939962118e648fbf112402384110fbe103a754c68d0a86138a753c3130ca53a8e75180da9d4b13ec27c86490cee18e2751c00900ad1a060638e80877b1a041de86d09d431ea43d0498193020f3a74fc46b09091d7e3af819c99f700d467d4e9d8bae10da074c0e900d536ee6dd84c306e5126e24d840699f702a467d426382be00d4131808c817700d405d8cfa9d3703cc24c4be184362f8274cc4c31a113a5e3a787c48eaf0a5c3ab4e958322064c1864e9388e610a2712c52b1c493a4600480da9d1f009c03d4e879d0e36b2746c04d1b1d3a2e6d6803f1c1f10fc7074e89898613da743c7331366338a742c48d08ed39e60108e791b591f460bc84c10fa13a0e17a81949d0305e426081149c8b391418c4e7f8092012c1864d7b831a35ea6f3cde7033939f600c81f09bff11fc6ff4e7b818e036a73cc7331cef26cc6b54e759a9a0c62739c0a707c939c601a808c9cdf00b405c80869cdb0a04019808c9cd71b0c3a04e69849a01f2733c1d70ae939663238e589ccb160c6b24073817e01ca1a3c67b068d36d60c3844b1b69398e2e88e618b9e18e2327c64f05dd397e30986ab0bf939763cf87be9cb7346431c85d1086d3966191866a9caf163c3ed4e43849a08347218db89cab0c8c1754e4d849a08347264e53849a0834533cd9f14ce362a6e4cdc91b3d39462e982650481393e0058ce89c9b367c725c73f1a9a3732724c17f0145134626886389c8f299c03e473d807e1cf235ec60d0d791cf6010815102061cf403d4e4594ce01ea721ca671b3d387e2e982651c3d39062e985fa9c7f09ac2fd4e3d9366020271dc6ab0bf138e60538271120109ee18f865105d502f605e827b120138de01b858f080538d639487271c6719d436b4e31813e069c0514e2f877a1a0436b4e2d813a01241864e2b88d61252714c249006e163c2e981d30b1a07cc0f78e27863e0baa712c4b909b933be0848cee9c2b12e470a4e239b8201ea710c3b9092d1f3628587cd0f4116362c685ff0c92100a398c79b0e61387e30885830bf538762ff84f50805386e063813b0229386634283469c2f1a3430385f09c2b149426e41e9805607a464980de9c27011c00e4e118d1a181c2f648db8912236a707c4890e621e6c2034e0d814e346a705c0bd04c624026fdc3d10f021e526e3c4311b4b0a4405048058f0e201230ec5ed0b2310b426f457f8afe164431c447b88f618726c3c00d03c9358608382169a83054403f4ce588fe138a671c02100f51f1e26087c691ef09546cf47fb84aa1fba3fcc43304811fd6224804d01451fce4d987ef804e01f2113c489080d085e10b822706191f9e224804d01390f8e02383e28fcb112c6d247df808233923e8c0771b0d1f3e03a8d608f8f009c6a046c98876114a332c25f1bf5195e25688f68b2b195c2ca46538ca61992363c6550d910cde32a86c685a30b4419b411980ee0462204c3f50811045603b811485c30b3c170440787ea101a03dc07500f501fe03a807e810301d404047b98f22338a3ccc44b0fa11e4621d8dc68f0f1e643c3461d8fde1872178c7ef05e11e3e3c8878e8e9f1e443a7477d8fea1df23b1c7f50ec5045e3fd81168f6f1fec3fc47818ff61e023c6c7cf0f191ea63ef87b88f4f1f9c3db479f8fce1e7a395c7f30e55003e3f9800e8f4b1fcc3e3461d8fca1872217c7a9085d1df63d3842e8e571e9421742f18efa0bc2007c72b001d352632d8d489ab711cc6ad4d298cba34a267ac31b19e91b3e32e86ce8daf197436b46d18cba1b4236ac65d0da9033e16c80ce8cd7196c33542eb85a60baa670c65f19c1166e32f859a8927198424944958cc2125224cc661093137de2228df69a4f09ac6934dfb81660a440bf80a10866349267cc0b3009a112467c47cd8fbe1f326a0c075026e031c6a080809be7006c11b81289bd3097c6924751843e07ba39ec73d0fea1d426f2c037090616442014d19898e34621f1c02f1b1d0f4e059817f0d7e073400b80cb07a60f8c04d82930619378e2bd85870c71375612f829103a608fc69284330bae0d1c0504d6d8896130c2a88d6c8ed702e46ea428985e21df43f7876b051137160118dc49bab05946e9c02d010d1ce63c887389ba300ac06d47458e8a) (q (ReplayFast.packedGroup 6 0x847a64a1384aa284a648c0b31ba903060608df68d8f029c64843a7874e1b1a7a2c3ad1f551d461338f4489ff157427f43b984be1d421bdc37b07710cd61d683349b27112c6c94f558ba63d52806c03507f9399e2ea8e6696fb0c845be500b81da34f26adc6611ab5402621985fca00f13240ad84faa00b0f341595003863a0fc2800c4b90a153ffe0bb812a9ddb0cfc77681229ffb130c2a884f89ff714fc22a4ff98d1217c228fc58b0a3d3fde07f80d89b9300846e44ff5883635927f9c4211ac91c463888d489ac313240b084fc842f085c0358d6100d9085e022804319de085c0384fef83023fba7f8c26106720a3c11f4fef899e05640924fed850602227f5c52b09723c1a7f4c54d08d13f9e197866a9fcb09547f1cf811aa23e6a67bc031084633da3aacfbd0eaa1a027f0c447086d3f7e092843101393f7621e852708a13ef621e8fbc9fb712e426f4fd9899210da340c12f0d01236606b88d89faf0a042ff4fd599aa1ce43a78ea29cf704bc73d4fd38f7a352c26e842d0bd5079602a800b03c93f4620f87da9f9f10ec0108ebf00f91f6e2c587da9f9b1e8c39c8dc49f9715dc1fd4fc99a9a1ebc77f4fc7807e089a7e2cf850e7d3f0e20f858307fd3f0601f873b0f36089a4ebcd0b13ad3ae675c8dcc9b8314e46e04fbf81663cd26e0cee902a211fc6e04e198062106c1fe4121824238627dec53508a13eee23584929bef01046fb803108423bec0d8806a9f7301b42d88f48866f0eb43398333100a0cda3bacfb90eea2882113c43f044d356633886988ca719446ac431b8636194a7d4c3ad1f513ee631f82e09f6f1c4c1948cfe9f6b059c7d64fb38c821a62363c6e10cde1b1a7d8c1131e1d3ebe34c87b70fd51d963b281e6839715440e54fad8d5e13ea7d5c6730d8d3ea633985070d8d3e9e0108e3c85d30c8c32382e89f4b0f543914fa39a9a01526a7c6b70bf91c2e194870b1a9d3e860a180809f3f0c9c08741898d9a062428e4f9d870e0fba7cdc14b00fd088601782e3044207aa7ccc26d1e013e5e0b4827c9f2b057c0464e69805239a233cc4c90cf11ad635a86389f13130c2218f889b1313240b08d889a8b02d46a24f9384ce07b27c8c30d0eae0ce411f4f8f867e048a7c6c20d0561272601d89c89f17013400e4f898a9a14727c3c0b51df53e166a68dc49f0709b4045427d806609f27c0c54108a909f613e808c9eff00946d64f71807e3dc27bec449009a1f9c2078177090e142a7b8cf710d913dee22581871b4d3de619082e69c0f35347034f77820206727bac0411ba6069404d4e779cee1eb202dc05b17aa03627b9c23f003604a27b8ceb900b13dbe3648eb91b713db63648f6b8f5e35343ee4d119a2201fa7b4c15f1ba53d9e18f82e69a4b099c6924f659a1a01fa7b1c27f0ba63d127b0c44b01393d7e7778ee89ebb028c0d9809e9eb7149c22b4401806210027acc33f04853d5e30784669eab09ac0fb47f981520a440448011002a1fe404f4f538506022a7a8c0b1008203a46fb47cd807e12243e684069e9f053429584b91b7d3d360a480809e9715142284f49884635927a3c41707f53d160e9833f048917ce21a85f309f9102601f84089e8715342324f4184aa01f279fce9d0c71073e04e81cf0092012c1eb4f3d88d63cee07984949e7316143004e23882e0ff23e2c4df08ef388c3e240cd819a11da79bc64909093c862a381051e42116279ac1870fcd34fe69f807a9e670f641634f318fce144443c4f2f82963c16782807e9e5b14444774f2b831e04aa794c4c3088e145a793c0350805272601e872e937f272425589be9e3315240d149d78f621142470cf1911c2034c4eb4d539aa601ea4ebc0d113ad2386470889e9e4b03fc791c2df1135238646b80d711c13c8675c805c86ef0134224840e83bb07740ef83769e3f3b2c02b4f1d8876151c2284f1b869a217a41fc8171072035441f4f19913e24dc06a893e8e6b1cd439f4f1784d2022278ac14f1e27095c0404f11888a0272787c4ef0c921ae2780c16901190d661b2836b06b22742494c929185a249c1a5892a985b24a41a78355134d26b621e8f00934b031c0138c2d023124a649489a506c226b2786c2d505a63c32567ca0f170d26be3538ace81d703ac4db89ab069626ba075c0eb135a0d5c4d340eb86a20d8c4d240e781d6039c00e44ff82ce1abc27f4f0d82ce0f8435783988eab1d543d845798af23462753c0f1003931ae24984a2987f03444ed4c37807e3712616c7550e8202025bec65105d923ee47d8b7c9427097412d8c2c941f283c6358257186d283e128824d187d23ce1258b768947283c25188ef094223ca251c4a50946284a507ca0b11da12b450749ed86de0d544f64b6d8a5a115e21e845696d70954127825316d9288631f8ea68e5b1cb43fe4a1d8efe1fda50dc435011a005412248fb84b22daa32bc8fb0cae286c251849f1441286e50e84a9144d195e2558657094a286a785c47f1e0d3c2630484549e0f05447748f059a1a1372781cd531ad51df625c843d0ef93c0629684509dff14e42284efd8262095403f4efb888a11926bacd7501013be614883dd05953bde26781810a311f7e018841b0fbd386e25f8e1a9deb09c4779c5d304891e3e23f8e148bb71e3c3e2442f8bc6176c2174ef182fe0272777cd5108a93bb600d82449dd7) (ReplayFast.packedGroup 6 0x4b40af81770a6a10f45298a4301fe06746ec87b11f79294e0138d5287232ac4057839114d602a452985350a021134179830101fe042c2b1882c872302bc5298535087a0b5c01084510f5a26cc03d814907222ad2709c2d705b2384a7b5c43b007e3dac75d47c1899e1f024a2c94506ae24ea6acc161202501967c287ae80bf017c0328d76907719046ac483985aa0b4c41d8839069620f2865c2830119404e2649012a173020c4604e61808241724d7ce610d62180230bc617092212342cb8599135d1d7e3af805ca143053485c42b7856e1fd2392c18f21351b3639487250cd21b3418642bb85761f9a4d7c3d50a9e26bc31c86cb214141e620c87da85770aec3fa4f2d88923cb483c4f738e823d366ec819d02ee426a2c4c1611931160614882611ee50b96172858903d915e62c085788efb1df47a64f6d807e3db2864c039080d431e0c780a29d67133c0c78eb2a18b1a2427150c3804241423cfc79f1f8d241675f807c91db122447643918522098419f823e83c32334482839103c223727acc44b1d31368e19f8f59047e10cc6d150c1866204aa85fc58307f541462a390509c8f133c0c78124924f00947234897912e3de449350bd867e05d285dc15321731a542714f73899205847b947cd89721f32723cdad04b6391a162c25f0589398e73190a4a16f1abc6b04fa1804e3e8285ac9b30f5a26b2210ccfb16d103060608420a16735ac4d987ad1e3942c60a88d41215f34343c7505d806235da80ac26520293c4e0148f129ea31ec47ad4e5f8866397a210c03108423d423cfc79f20b942b631786baa15700ac0a28f0385be03623e5c0ed093102be057804119ed1f261ee8d3883cf0b7c0f347658a8e3c0a101c14f05be1d940404115891205e46d084c102661f243e587530f3e080c08a419188960642728c2911ca142a62a0852716c9421e21e8bae96932d240a28b4a9a730a4484346b58c4a34e2352c6a50d6909061308240925f0d8c4974fef818a3fba69ac2771a69080e004822684030804101830c80a7078c004805301b13ce6355855d203d34d6308821f0b0a34d479c4f73867e3dca58ec33f02550b360a78b1c8593184430085fb059a0b242e78fb719c21702853c2650bf93afe21d8ebe8d231a4427150a58d6e17fa13cc6110ba609e2851c997133a1bac4c245f38d6e17ca850c69d0e49171e32f865b0b8d19e60b086788ae315c421b509f99fe19ac32284fca13b10742208466a1370a443fa4e779cee3ef284cc5471605425e0bf812aa12b0b5416b82469bd3172c1488de8a12702cc848c2911bed0b160598c9107ba0a441624a7f94fa29fc1864e679a161382146c5971ccd084e109828d0589423e0a78c98a11b12e426d508b85a60b541ca5089885a136a843c26105894216347888ca0f70f7483d50838cb6197439350818302056483fc33f1a8541f6268812aa0f709cc1665079809a103a2b9c14b0d1a15ca6f5c8f1104e11844774af58ab237aa09ec24715ea04f2744c54d1d1141de3028daea0eb083439a8e689fb714ac7ed5073850e344a813c15b0992409a6bac1510d1a35d280cc43f203135ee6bd87f4a0e303bc00e4d3f826234fc740506f879a068a836c1d5003940163039004a0d713240954e8182623a02834c24d18912bee09b8afb024f05fc09350678e8a1fba7efc43d19b11b1e7ef86c6a0cb040c09d80da8ea3112c0c380a2824f1d4419f8159086a049a800c48702ee40027efc0110026029c0bf81571fbd418e5b68eb59d6a089a830c6610cba146a82fc2530d2a17c2038cbe119de01c20a0c6950282137a383c7071a51373e0bf8dcea0bb1ebc5b6505b87660fb282cc79b1f8d415e1e48c1aa0ab051406d5053820240d2828cecb1b59413e3d78d4d01fe35fc02e46a78d4e13da6bfc2070fe300cc1348d7e8c3b094c34a814d0c391dee3bd87f085c7074c13382e303e541361da838707d5412e1b18312a093032c00e5047879a0c4a822c54118fd410e01680a51e2d4106229903f9b360ac281ec60b200940ee1818194823f027c219844b003a091c04d80ef81de047a6d9c179026636ca814c44920511e2612987888f83112c0c787c1025540e63b381e59a9a0792047c00d01bd021e00b815f0d7e023c043503383a640ca0fac21503e940de065812aa06b05140d15033867e099c11f4da182f213042854a1b84da0cfc0ae8a1b1b42023280cc077203140c6752843687770584093411f8776047c0ca502f852a02841da82ca977304dc0a18151177134d60f68d35059940b60a48155182506460248190a05710d42fe50298cbe19840268414a04f05fc0935025979e04fc64d45f38c0217cc2ff5023980a05546105021887a334a757ceaf08a5309e293853f184d09e613c8d4ea03f17e421a84f6a03b2bdc3408b2ea03710f480cc4c10e553ce63088f38a02f12fc25c8bdaa02b174c1488242a0270b6416a8128a023174c2fc44d382b605fc3e086be89a3134c2684e21848a3884120437b83e60dec2ff44578a6a115a776c5d31dd9403e2e985fe9f5710d42ff4f4d8f5a3d6a716ceef00f537de22581870141359e6b38e2c985b1984079830c934b0e5c08d839e8c531adc0b38d56842f02fc10b456f8c5215ba3f2c7e70fc91f3621f87cc86b30d646164775826e2692189c3130ee906262ab81889bab)))) (q (q (ReplayFast.packedGroup 6 0x3a9621a8ea4a1d7131c874c67d086d439e69680a09f4708340108e6919d21cfc0058fa29d231cfc6a68dfd1d220152872c53d1e09438e23f8e091d2e4192704c5391c1143860968e7ca1bf26cc3d68efea1bb05fc05987e699ef02fc67b50518876414286dc43f007e3ad62968eb49bcf1a0429a812f01fe379a77ec6091b523bf222ac45508f232e286cc58b1fe9435e6bc90d58b6221f26ffc1471bfd434e01a87f2a19b059467550c38b161fc2857c20d1e41048613885d3011210dc00a8121048941be10690c29e3f10ec78f4e7d804614e40818e7ca0d30f3465046238c66188c2424f19879a041478c404f809e032c20780f30d7d417622280b509a5412e12a906883ef099c0fb503d82aa3c4a509c3c10da1283e5098a0ea057093412a8c5a9fc318dc2144fd5947e28ec4ffca3f1fa91b7636e8a3b147e27fa36ec6e30dd61b745014fd58dea290251fc6fb0dce28fa4ffc6e30db627fa51fc6f3147d27e636d86e513f13f36180863709293dde2988f769f173ba40a890ae9f0700fc7e68fc69f0312e42968f0a9ed304dc5294eb59d6a11427a9c1430fa635aa7a1c0a51ed1055e0ab8e6e9e6b15dc7934f2da05613ea765c5471d960c6277ac4cf088610da6a1c1751a853b4e2678fe09cfb11fc7ea4d9b9d8610da6bbc26d120134fe0b18f8286e70dcc0504b4b88863d0a403c18f0a391cae403872a8c3b15043048f810f5a1ef46a5861c8ae709547cd87430e82357c6858e11085a15ca5a4c0b51e692b0629e8f0a956f04fc671493b8042020249bc07f0e861d046af8d0b0b2316442f749358c8a3a7a494c6f320950d664948359127624d41a6893692770d7c1a9893a954b2a9455b89f70dd628da55bc6e90dfe2812552c6fb0df21b8c4fd4a97971a04ec5a54a8d8b9e15d21dfc09f077e0272543c02f1cfa01ba531c673066529562c7803703dd293609f807a948710ec76949c98a8641ba239c47301e2033a234c44508d119ae322866a928b00dc10f87b092830134224841090db00e414387509093058c7a94839841a344a1c8c2d705b23e2a0f8c15b2025042e4e4879280b320e4085805907220b5c16c801d009a00e4730885f21a2299c10381f11f9e212242fce6114ad21265268aa483e30b5c169858f03e10e4677a839105aa3d5452f439185ae0b6400e884901220e42424c2f31cc20bfc0ec822f05a63bd45218a61041a212416f90cf14c5016608582d705b2007401c8e6100be0bfc17982d314aa2abc42f8a9d045e009410680590e6626cc7348a6d014e0f94424816305be2ada42fc10b05ae0b6400e804d1582398452a885f04923f3c1348a6c90bf0b5c16980669073206457047f38b0610641ff40538016014a1c8c5d32129042e0188a57006a042c53890d1006e007c03e881907223afc5528e4d152d0e4620c84490c6e0c041bb84950c4e18dc6a98e990909042e01a801f00be29b40858aaf19f22b0448281dd85ae0b5408ec249052208fa085c03514da00dc7268a9c80bf113417f82f306020e4414d8f2d00be07745468e610186295408e8d77006e2a74117810b041a433208ec05f03ba398452a8a8d023a013455a8ac083bb39841c8811d04aa07743f987ac83bb3cb41c8829b089a030c08e86090d9207746e58a8683bb09540268d271aee0a1c00f807d0e8635bc15880371f0905c601b81f280cf162c0f9405fa19e017a030c06700c20072099cd9b2079017e02f8ab880c7160c2fc405f951e05141c88a8f078e0b5c2e982d5048e0a6c17e82f307d63cb4226805f20d6030c048905c80bf018c1c88a8f078e0b5c2e982d5048e0a1c7798f5505360bf417983eb21a218d417f86890bee17d42cd811d00fe1d0c6b7878d055a081c7c28a9f03ba170c02f886c823b3cb4538406387222a3c1e382d70ba60b54123829b05fa0bcc1f58f2d023a024c031813302e205ac69f817482e30b541698945126d04ce16a82d9025a0524099812314b9018e79683910536113417e82f307d6174c7798a8f078e047406182d705aa091c049804d1aee018c2248f5505b217dc21b90d3024605c40a48133169105c616a82d3126e34844a081df153d047622482d505a641ac42f88650fce0d5421b883909da04740b850d389da05d2868c2491de5433e1378ef385ae0b5477950cd820a206a7a6c36112d53cb67a68f2ca18718247b84f4d84da3d32835c2d505a63ef642f886506ae21ca796c391151e0a6c17e82f307d6377455c804107220f1c14d82ff05e63d341248269045e3cb47c2ca57041a2a7a526ca4d041a2a5a7a6cddd05ae0b544808091047d3bd616b82d51de93cb616a82d312ce3484041884a94fb00d41408a7c9bbb00d46bb4d3f85aa0b648354bb7976e04aa0f3c02b03cd29f616b82d30b1e07ca3d8c2d705a637721c8ca8f156202bc1c887b114fa34fc5218e45828635ac3a0854702023d326a9c419217d34fe56f80af06020bcc53e810b0832151c0828f2d213529f65628a7d14e22ad621d90c294fb02bc52190b31499206616b8e508f6333ec558439195620bf418085010722065455a80a90f6205e453e47b18f6202bc1798301021603fc40c4ab594d61ec453880211a7e04c40048e4494d70bfc17e82f3060229fa3d8c0af14ad0e4655887b107223f743d687bd028e1e3a3d8c0af05aa0b6426490130256) (q (ReplayFast.packedGroup 6 0xe4404b80a1046a10dc16883eb07da1b1c2af81650e1a1354214851a85a30c5c17f82af15623984179822f01560d3c1d482d110950ea615780ab20d50d3e18b82ff055e2ac473082f3045e02ac55c83c915b2185452d820d15450c5e318862709da1b0204bc2af156202ac6f88ddd05fe3984179822f0c62189c04b8fe90c2a1aec1a7831715b2328454281ab074f107c7c3431785aa0b4c14f831705a10d3e1a7906b05a10d3e16a82d312ee25b44c4835715710cd652b80211afa01f43478743157235bc1338f8505690c5e42c834b10b50abe17f82af05e616c42de8f490fb608ba157ce6115620abc3d88f8485a32a541068a4a855f2ac42fa86030c62189c1698ad300be01642ec82af05a20d2418b81d9066a0a140b286c115b20d3c646871b0e3e06e416f897112de12b4458434f95b224943f48988866b0b54169896512c60d2c1ab8967124a1fa218bc7b1153d0b46096805900be0b4455c8163062e0b4c5388a9f0f9e15dc7c9431780be2ae40ac81631e1a04b417f82fd05e60c045388add14fe39a425f87411a163822168c05f05ae0b542e58ab902c607dc1238a7120e62a7a157c60305ae0b5416882af0b962ae40fb8247048a2a7c143826d1a2629c2168c2d505a60d3c690871b0fd20b441ab835d12350b4616a82d312d60dbc48e42af8db20b541698317055e25dc4b5891d0e1a1c6c38b871f12fe25ec4be89790cde18fc51084d91f5d0abe18b80590db2180c1d383d1066a19cc38483a907560eb4157876f1a961d4c2f682d1130e1c344d042d18ce228843f587b705a2386c41d43358db2180c34487170e061c3c2f6880b1012262c4c387d5066a288480d87fe8e130c5c1d383d10e1234ac4c447098e1a298c69589a28ce71b6438d87090e32262c4c2867310021fda1e8c6d90f061e1c3f687fd144219cc4c3871707a119ce36c871b0e3224944c2853910750f4636c89871246267c38f883b09b226621d3c6d905a625b448d870d0e361c5c38f897512e225cc4b78673075a18ec26c8333143a1a6218bc05f032e1b6416a82d3078a1dfc4b583a3062e25cc33883330f02200c3ca83d119ea25c4384871912ea25bc29683a6862f0e8c36c87150e061c3c4b7897512e20c5c1e88793100320042968f448eff0f1402f819700b21b64301830f12be0e8c1e887970f261fb43bf88011442266c34487030e1e17b4406880f13421f5419a901b1e89266e16a82d31335257e1e2805f032e0b54169895f13370e6455c495f861e1b64381870f12fe25ec4ea8ee2869f0b54169895f069e3d324afc2d505a6246c1a5891c924b1c6c38789888fd30d2436c82fd05e60b54169870d0e2e1c7c1f589a312fa25cc4cf899b06aa288449287e9035220047d4895e991b0b54169896d06ae25da56cc2d505a6323416a82d306a20d8c4b545f58c36176402c8ad9154e0bf417982d505a6433c77983ed193217d41e4896d12ee0d5c4c44a8587920f345424b4f882e345252dca5b169e292a812c43b20cd3b6e6af8eda977310f4757486980423aba431c863069621a25a7c3c920d525765fe895d17f51f865dc87e1169e04bc5b14e6b8c5612123f0c1470fc1211601388449ae70ed41d98842996740ac5d3824f16e521160a88ee91cd60382421c0410135210642188450db6210254bc6f10dbe256a4cec01b048d2576295852717f1255626484f68fff1ffc7a2494f8a5a35ca4a6c3b50329245e372895c922b254c4aa86db12ad1de63bc90250ef22a5a12fc25f1965141628d850519391de60a781390ef1244e36d899c8a0f097434a89368a0b244c282894d0a12255a282c5070a0a253a489c9151226140c48b4f1180963c42832c0a50fbd3dde011847f20c91d6667687591eed0f0621a85211aba0f042a986d09d27154c59547e589363da233dc54d098602d40c38e931bee3e243f2867b1d11380e767814b1c053e361278f8ca1ff00b40528088a1fb3a6c6ad849308e204aa87dc67d0d9d325e2a08c971d751d263f387490139427e194909ea1f3174c12150f7804a015208ac43f022916463de8d4b0b2143d62228436a1e7110421b440b9ab60074205874885eb0c0c17a822e86d702ac67e4369888615540c380b5032202841b4836b085143c64d987ad21df14e422c4e05826a3812778c0b51de1438e0108e8aa0ab3f1c72e878e9e3f031c25f802321c52c760bb8b1c9cb709b40b74d879b0e036a719c02320a126ae0a38e7c91b300fc78f40d58a9a110c23140d381aa034c46c40d59142035449c4929820239ea1fbc3f703a2003a1b8c46f08da04a21b5c62f0996284c28e43698a32146c2668a1286cb0d941b4837106d627621b4c365136e0dbc4d3436586ca0da41b089aa83bf077c49449d1878238ca1b6c3ab1a550d6e1b6835b13a134c62228462947f03fc82a49d59a6228821a6c34d06ce0d7c4ea4a3b8d8a28ec51f8a008afb15f472d4dd3814a374a876c1050ebd41360268d270ea2030a681c0251a05379e018841b008e01ba36ec1791bcd1b1636286dc93f31b9c4fc483b86ae20ea7bac0a51ee9084e12f8212a0330fd480c4fe983524132776c26f1dd9309e2a08c268f6300dc3d84a63875a298a172c22305c93a4e2218fe88fbf39843ef40878022021a078c0f11d252a2602f8a88959b0164566405b8046016a751c0231d45) (ReplayFast.packedGroup 6 0x1fb630587ec8f03059c40045f3850617ca1b3c54f0f010b5e53e82d686b70d9c1ad497f8dd625fa09dc13b1e3d1f562218e928e1f09fc3874707888a3bc2238c4710fa91b361db870680a7420c36640018002014a101c2570405261e0138d74930b3cc41bb497f8c0627fa1e9c0231fed07c60f883d292fb116c2b5497b84da1f5a160c2c107dd25e617b8d1687e30c3c1f8497783fe166a4bac65105dd24be17c8d4692573a842574897969a04ec5cd47ed8c0a32221b2c7ed19420d94495892f112d25ce2618483090220324b8c625215925be25f813b1c1125b60ac817f1dd904562988114895b12b40a28aca92d705441d64967933a04a23d8c2910f6125966a587bd0a7e1a348448e10876b0ed40d483ea8443074c1338220895b408c565815316c512a669184a9095a27024b1cbfb0a722fe2403c1471705010e02190488e3b133c225880682231c747f340618656039c030811087db0fb4132837e837306e460142bd864a0af41f5421183f20842492c4c309f51d163a2807e924743a4368485b9cfe028a2fdc58f0bf5203e0148f14901b3a746f746918a861a423fbc251193d1fb63fb87ec88d302d4234456f84fe398a09bc80d026e15bc57e48018aba3eb22b7c56f026e203c5ef433d867a0e622b7c0af10b639944008143026e2eec013814f025a248c2b785230aa2108c7a487db0aee24945f48be5177e182c21e895f9dde39a2492c60904aa3d0442f8edb0e8515be2b7892492471574491892580b2327c53d883a924715742b7c60904aa3d043a18d5f1d6215bc7a484c70aee3fe427d456f979629dc53c883a898f386424084831fea011c20d80310862131c4248e130ade18e248ec43d0a66217a48dc60904aa3aba42fcf411aa23c2242dc137179120ee01884231e920ff42bd85870902346435284fa901f054441d880e90b3174c1378d4e9097346481848498cc2197c206483b828604dc1d38bba901b20044068143026e2eec5ef83a78ab60e9a407c13717c520361bd8800901313142638de307f6120c404480b849a3e8a404c431086a34642cb857500321042401ca3714721bcc4fd437b826e053c1bd8803179e2f2413c8be704b60ee45e04803804e01f475f813702862eec1bd8bc919f22f5a1bdc0271c9a2f041bd807d1d7e41e45eb437b849209541bd8be6900304dc0a88be28fff1ab430686008fef1fdc4db86db13691fde37386e113951fb64e789b90de62732360c26903a61b043f847e98b6201b22f4c42d0bd10bd617a8b8a8c9709c42e985ff006639b47aa81d30fe20e0432547d9814e21222f9c1690be51f5628a8f3a8f0b106424083fa833f067c3c247b18166373c0bf801701351e4e1be900e8f03130c7da477f804a41420eec61903b91d4e23c8fca8e33099472f8d088e2b093c63647099d8638ea1a1c0ad0fbd0a3e1a1828f176d1c0e6e68bd51eed0d060b08ec883af09540eb8c2883ef175c1a081f683af075c126858f17e9075e12485d30bfe1c54126824904a21c0c3848bf10d5a2fdc7798a810d661a242e9802702a21c645dd833f048a006c0eb907d00f61d0468587d9031e2fca38cc151004e12fc29d87c48e2b092412682510e121c3e7b1837a8e131c245f6464b83e60c7c32582ea8e13174c0e98e5714aa16f42fd47038ba617fc85286b117da00dc0e98a550d83389c0f9437b8ba63d540e9858f006e0dea339c3bf032915f6240857c8cdf3f1c72e8e148c8f32e4227463f84e243fa31bc6091d6118c6073810e8c4f108c3ed45f5829e294a2aac3df0e4513b620f83fe89b341b431c43f18c820d8c17043d18c8a3f9a17fc6471ca903d607a8ea684eb02a413a42d79cda163c71b8ec309ea3f5a168c4791e69086e14181690d6e3cb2038c21b008a010c038421b80d601b410d8cee823b2ac4057811d05a22ac2169c4bf1e150b4604281dd883e077208ecab105ae0b5408e8ab105a2251417f8ad300be02cc16b82d505a629ac03e873b0522091c67c8df70b962b1480c8ade85b30b5416c84cf1e550eb625c85270f890ea6010834f949a1cfc19acdfd062f031c7bb42ff804200a452242d3816605fc6e382d505b2425a168ccfb14e1077605b8d0482e3111405a846681171b147ea8a06810b02140ee82d305a22abc17f81711526096c12c8a61011631b217fc1dd05a60bfc0b88a9285ff0b4c0ee8aa700be0b4455780850492096c12c8a6118da058c84583e10c350b4e04282491de60bfc0b8808504920c5c127825314be2a540458a9900be058c738408b83ba021412486310c4e0bf417982d505a61854045431785fe05c40ee8085049218c431382fd05e60b541698acd153a29b430a824b193e022e055808b02d2058c35c83f1072d0bfe0b8808504aa09348688a9c82e3021412482d705a61ec42d8817085a3434404241dd83ba0212157c44b0aa2061c6e1408590be0abc569805f010a180c1688a711b3e26cc3d686c919f22b12168ccfb01090abe30c8085855e183c04240979a3e1dcc37086f30dee28da042cae1010a18541574085812e021455882af0c062b8c54782d705aa0f347d087431ade40141438de1212a08fc2e58334812f0abc04280970aaa156c56e90b115bd025e1d382ae810b29c415780ab1aee0abc0558901055e02ac1f282af05e602ac6f884450c620bf431b8301010a))) (q (ReplayFast.packedGroup 6 0x17f2189c31304430b448504043805e074c110903300861d5a325cbb31cca2bba13ac06d0ca6078413a864a8eff0cfc3e0464b8b1600dc7b5864b15dd194e0f082751751192e2118041044a17f6200806f0bd336043298df4896b133c68442758c9609d403643138d2a17a44d8427583b210ec2c590431c0211e42a384510f5a1ebc3da87470f4e1d843bf82750a8e10ec22887ad0f7a42843d787a7028e040475483130bf909d62a38e0108f209d40ec8b130202180425a8b1b04fa04b40d1904700091dfe21d8547209e1142189c3130969192e3bf858b2086192c5a2477f9c6601b2257cd7f1e4107862b581e100da10ec2a384510f5e1e9c02f8b790efe2bbc018842307fa11e408084af09122ebc53a89a08fc715e4684461d8ba609bc852456b83c21874036856b00be1dfc3f180e7805a029407390fe8fc71ffc21d854708a21eb46a5803514b2182412787e31682282c2e585eb0aee268479347e38c12040421d854708a21eb43a39063001242ac7cc8b1e8ad710ec0368547006a11443d78d4d0fc615ac52d8b0c94ab0094837461d8c3a0782529ce651619209e08688268c3b01b41e5861d14a6297c52a476d878e11643b6905294bf2d140168a5b814a039e21180e694ab43fc3fc810d162a040451b80351e02327c17782df04962302529c77f00d9187663383cb84e2174c30e42d785ae322c1e58c6c904f04044134a0b8986112c21b461d806a160c70e8e708ad743fc58642bd9ae60af218ec6091711078652a81e10ad60c740578b88863b29540368a53063a07842b58a5b00da150421d861d0846113452f8563171e2ebc19f848921fa282a52fc06d0a823c243d687470c3a2de40c784cf171e0cfc09580c5005637fa52dc54108763c243d687bd12de2d5252ac06d03c215ac577877f16f1294e0f0856b17510c760f0856b17650b9e18e82e68e9f03146ff469184da43fa2b5c6910ad6113403685410e9d21e63df8dfd1bfd1d3e211802d014a010443c8563032235a2348c56b19ae1d3c7a484230c121a424ffc00d03cd1d3e0578c828d23029486b45fd8a8211fc0808cd50e9e00122b5c06d0ad63dac2fe86910ffd26c634a8db68fff33ec58b4691887601b42a08f090f5a1ef421d861d163e286c4b78afc8bfb01b42b58f6b168915ae036856b18b9147628e8c2d0a2d15ae3bf8b3a83c3387c03681e10bfa39940f0844d0186150421d89b10efe160c2e9847f0d222ba4137810d0ffe04042b5882c8d233aec3d687bd029a1a4464b8af10d12183403149b19c662b924bec2df000917f6036843b1d761eb43de85fc8c030f1c82945fd8a82160c2e989fe83c32ea4732844d006a160c79383ff08f2151c2fe828321961ffc0ae810d0ad631744be84590c062cec300810503c125f63d687af0e8e35347bf8af9005624a22fecc5d0bfa1a862e98d068bfb151c301860d12fa11641f787af1a9a17f47bf8b128bfb340c58d83c7049609c44d842d7878e41a213bc6ad0c1a17f2036c06d181d075613b8e370b1e120476185ff0d4207520f6c52d1aa901b603682d703d90ce632f865b0b8901b6600833914a601b219cc2d716063994614424386720a6412148d985be2362036c06d16d1294e30481d72049293621d8efe947f0bbc4304a378906161c79349fb9376020c4a3406d99f601b2074c0351f3101b651f804113f62404134826d006a01b451b40e7808201ac6b480e901ce08c4421406d980230145fa860905be01b2525c4b90a4e137a522c4b90a4e137c6858f50947f0b5c5814a39a1fe112c6dd406d88463d24035806d1ef216c44ed4a3793f600d467e8c28943b1d1c3b181e893f70b5c0528b0293ab3b0c4e7c60d1c7526a63df8dfd0009236617789a885af275416b89cf181e009446c8b6885af0b5c70f8c2893ab33ec16b49cf85ae0ee45fa49b99d2a216a46ccebf1db90336262848101990b5e60089cf05ae26e2032c0651dc11c266f28f97006a162c36042d798020b5c6078e4316d2303c16b820d004a23647b886030c16017c2c187091e4d0b5e46c8c0f00be27545f58a8305ae2d6c010858f1c6e3794240856f1d7e31b40a78ce285af2a0c16b8bea93ab303c46c805f13aa180c3058bf50b1e38dc384ca910e1230aa4e7c9d5181d23666008c0f11b200fc4e789b98c1230a2482cdc116b5236660789b9120a008c29c88d8920b2d8c5fd802103ae24124dccc0f137227ec61048d9820623624ffc2711e4e11e473885ff025a43124fdc43b18023f2468149b993722fd48708e6c93ab00fc4e7c0650d9126e64dc8bf0939b05546df49cb82ee063c70d8bba9373163c32541ed815e2c0a0eac1ef03da07543288638936f3e0c5c849b58ba6091a18fc0ad10850bb6328831f05d9023e6fe808e8517193414549a3814e34fa389cf5f084a3c1a070cf9918d9037627884ef073d0016070800501b90fb638983290c860ec41f6478b890213e2380c7011a510b0e16182f48da71e2c87486d29343112c4b9499d804e26724cfd0f11cd1267609b8080875f0ebc144499b88360dda1f8c36307e11c5612c87148e5b052412e807e8d2f0be456143f18c820fc439686969317057486542c18e2e0b021d1c3a31bf60cca479cc9f141e23cc567465d8cb6197439143338ce20e8c1a883329313008c51f42038056080a400c4351dad) (q (ReplayFast.packedGroup 6 0x180c21d858f1c6e0dec5248ec31e9608b21bdc21700ca26cc3d680270c6d0d1e10b8b3b0876437c0f642c59c520b12164c1ed13661eb4364821705920b363048b168593011410b870f168907b603281ed059236443f742c9859201940228405045107b610b806503da3a3c166804500ca07b471487ee83db042410b8065008a0b240f68afa858b1fdc58a410980ca10140844241824e04da10ec5850c39084e1ee81d305223fc41628213048208742198d66863b01947758a4c86233b4439642c99d1e019213acd250fad08b671d8c8a817702ec114c143026e049c0364217808200bc02241ed8e1e011205dc14f193d019605d822900ca10ec11681ec8177019405d831d045201143138f6d15dd07561e68bb48177011401b82750452065c02f8065017629d45d9821f03a902ee13a8229032e017c0228065017629d45d98b890b1e38dc3058ec3139e2ed205dc275008a3794114819700be019453a8bb31712163c10b856f01762e3a13ac4050452065c13a4279894a21fa135c527211908ae8498bae84530114114821f080a01b4162804484530844202806d00ca2ecc18e843b08a61ebc6a687e9186e2bba0a0c4bf0281085e2408e36842307bc02241f98ba2194a0f7ce57006e16140e9826b0ba607bc2de85fa83e3133c21b41ed815e2bba0f0c7ad13661fea084cd6b00d901ae063813901bd0116022806b080a07b484981e0817f15844444045808a00fc0f6806513622eba039c265068d01160f6804500ca2bba022c423080a07b40f0806b00e6042405f822b109a0a6c08e8065006233dc6b283fd008a15ec697900b0b36218443b887b059e0c4432c848b03f208443b4872f074229d410b41eda16601ac14d811d080a01b40f681f104f20dec0108fcf1d7e0924671822901660b240aa876c85932a6c62d8c590c22160c2258191205e337c164422984920974849822886f702bc0599091161509e6202837b00d907c6202837b015e07c40108fcf1d7e338c096874501661cc46308279029e32723a2c12d0492101412e80b304521cc626185511ada064469e84f883e310ec5238b0b0166154476381f100721f94579437b86f6436c586437b99ee00e44d84229993a02cc3a241ed86f601ac114873103da3f3c12482570edb1014521806d016600fc21d8eff0f5e35346c582070eda160c164476d8166327c3a2c3dd052234e416582070c063dba398c1ed1c3e101455a90db00da424c66842299b82296a10cc44b043208a44dc434781664054728829100320b2c04f809b07ba40240bf834686f70dec202876c8c531f8c720449b8a8a2d1a1d1c2df029e00121bdc06b1c3e01ac1bd83a30c0602cc7e7824904b6095c77c8c9e874702cc014843b1d5e3dc412d8257040e1f2464f437b815e2d1405980af005210ec12d8d5514b2148c29681f116822bf40c38f610072126a0f6c25b1f9d01ae03581ed00ca2e220f6c06b03da370464141ed80d630e4014840503da2c5c55a8fcf21b601b412d8257190e0dec3148c6c83db30e401480650876101473284231e9232242c3825b0eca35540f6806d0a8a321c645836718da0a1446c437b80ca2c546428fcf1d7e23cc03d908106f50c7e1a883a280d701ac18f8e6913661eb41268e430052019421d84050e6218dc73284231aca161c53081ed1e961d9466c8cdd00da0d9c14288d9193d18de21d840514ae296431b8b450b063ac47a587650c062d1c03689d51e711cc61268e43005210ec48d8d550a722cec7328cd6863f01ac202874518ce294c0108ab521b63f3c75f806d18c609446718c41210204da035c06b14f2101418f81e08c97174c4e7431f80ca0c7c3258731090e12246b68bae863f01943048a550fd22bba035ca79080a07840328ba9087614e422887af1a9a340c032840515de00c421180411b6a02b45d7806b09121f2c43b41858062108c05680710532061418f4a7980ca2de23f4c0310082108c0568d650fd221f20f6c43b03d91cc621d8d030e623b9a53bc6f5034529b63058ffa94d710ec010891a94c3096c01486368edb42cc03647458c12095481246bda17a04aa350c4cb1bc63d222b5c2550c121d120f4c027123501962b5806502be33ac2b58e0d03d118ae7078d028ad7019403c84050d8e09d2116c03f00463b2a0f4c079080a15aa0b1c1691ba502ee2a3876c80cb01943848405017601e42b540bb9c1a019603c840504ea019405c890104d208b462e8065017239bc0b1822d03b202ec3158bcc8177019405c8e6f02c607a405d81d918da18ae16f862a83d3031c3508065017239bc0b1812d045a10ec30484530f5a1eac3a387630f36326c015803505be07a406f80d9040e03e424f90c900d10196705822d0d422cec641803f00c91a8671c822d19ad09c601a82710ba616342c184030d4217fc08986bc94bf054c73e427d82c609f251fc54100d9275e14190fe83d3092c16f81e88c573d242118a3e845b01e42028275045a041c05383e5025a39f457e422d8876275a083c0411cc202e401a8f490846161c8068d7900d6121411681071eea18ac3ab49d78a72275c4b74a1d943a1cca51fc587147d1e4e0538df087030e043c94a5b815e2cea4d8c43b1d692596127824b193d1ffe6a58e17192625923c4c69521121e22329c4cd086d17f622590c6805f00bc2c582250846) (ReplayFast.packedGroup 6 0x10641c88d15201a0ddc2c7c57b0b1d102e6568b2502762f4a1dfccd919920efc2058bae84ff00dc13f440b8c12334c5a090f111ed0efe0fa8343199207d40228185957a2afc0c241f5990e07d466483bf00be28dc073840b2052112420c86c1201a10dc2fbc4811bd9102e0368045196a18245928f21040e08348618c46877f33240fa83bf00be011420585f71969102e02f840b0bef112420c900d1a2a0134208859706ee163e089828a881701140368cad0a822c943048563020a043448443bf814a41940368563008a32d465686090a8222220facc8719b607d466c435b84aa30447cd41f5999207d4304805f06b6030c0228cb720f240a42248d270d8210dc11a8857049e09545ba435b80be189c1c5804506b50e2e211803107fa12047a48587098e40a422483899bda10da1adc79100da311c5c9854712bd07d6664835b008a030c304805f071210648148449009a0ddc4a087e7077e16640798c2d0cd20e2c631858b03ea17221c5c1d9049e215c14283db0ac638d21c4c6090f2201b46568fe517250d6e664835b21b2318c664803106b6108c4cd90d90c12093c19bc9410ac6253c20589c7046208dc14287f513de0d2407984950c5e3b6419b8a3286b718240368045195a2e4c51f82551b523e6a152c03f1b910a0606f8e9709c109fe0e9840a8437009c49441bf84fe1b6437a85831cca06fc5698ad5166614bc08182a50d6e1ac464c8e4104360a0471b8ba108f213d41ad421b99320bbc10d42a58b06018c761901e84ff1b6466286f91c3e1b6437a8e65037e31f459982a504fe326435a83c9070a124c6548489145228944f986e31f6e289a13fc6d904fe0e2462a862b041a33fc19690a2854b160c720421b8db22ccc62a810305be23744f289e11a921b8c4f141bf808a1b6437c821b037e1bfc70f843d0a660a942778e371aa60e2a152c6d90ac2086e37f86d90df214cc2c18e650d12387c0228889054a030c8698f2700da11e410d826b19610a9629986ff11121b6437c8d371c3e10f415286b7014e01142ec805905ae159c5cb85f51929159e3608d530892366a152c0450b061a2415290d31e4e163c65842a58a661bec44480450d121b6415286b5070a2e5c64a862919610e1679b8d52854b1b641c28fb719fe0cb413782a48717312c5cb895f18e906fe1c585f7120239c40df8566871700d420184ef0ac10e16315838b070a070c4a889e101a2242237fce1f0db2182c37a86fb8a661be437f8c6d0d12399458b80450df631d464190d31aa62e2423c84ef09ea040c1adc14f06b51bfe34486b719061bee0228c7521a61fcc5c4801f12d51be62e980628deb43ec69b806289d313a4684435b8db225441ad894b07a2229a375c0ff16410ade15b87e685af40a4563421b84360b5a33fd0fb0d9e19fc21b46e981fe40d216bc3ef05ae27d2314c155148911ee106847a84cb099431444a989521baa315caa50c561ba437e86ed14791ba63158aa514021b944fe46e793e228543738a1886b70d6c37c86e912b51bbe8148d7a8d431334350454b830e272a24bc6d90a950a2e330828a87db132c742437986f20fb2160c38905810d961cf836487030e0424b46c188322022019c0330d810f0621983c086d32d241b4456789e6159a339c06d180d07263398880837b06f40e484fa8dd726fc46642a593ea271c1528996898b131437586f50df62242375c8710dde21ca369c6ff0df221c22a5c54b184e14cc60e46c98a4e2ec2362c95d0a6a41121acc3591931194e32986c50df61bac44942db85b63262362c88b0dce223a262c88d11161bcc437434d869a32821afc6971f3d0d761af84c485471b144f689d306ba277214fc2a31286248414f893285471b2415182a1123d1b2648c82ab12611b164a4893d06ae24e2359c773122626621e1c3c30da519d648a8a97122e2562339c87f0db6220a32cc80313f228d437089f686bf0d7c1a98f1a86bf21741af88648ca721bc43886e310e90d467de886306a20d8c42e463789a20492315caa51a3a28c437389f486b7254c3718956869b053c0a98baa81d70d34075835b13b20d4c4f4408b8d8a022c51d897f0dde28121a6c3c5069a03aa2fdc6b30c71176e106898e8ba331c43aa8bc28b1f11e4135c26b1fb915be1e18674898b2144429834b10a9122e0268d271c92030a23ecc3504a2327223dc3c90a66367223ace4f14cd10ee12690b0879b19cc04e42178a82182c10b4133826629b21d0c24d1aa90dee12687c6868f0b8c619825118790b8e12b82e2863b149c25c8cb91eb50b8e1268c6c84d71eb43de826a840711f423d408f85be203c101808f0e7d0b367dd8493098a13f2164c03f0c5503d607a8498858b176c1ba4229818e1c0a10bc14b1f361d0c3a08d6f1bb208461e68dda8213052c87240cf99320b5c82b8bf88177007423a80ce80cb3e0c5c24045808a0ee405d80450b1600dc108840300ca0424535811d1566436c4d08c868423019408480bb14d60c7402283b9190502ee03281090042011420282111d7e02ec67141ed85c61d5c692410983da085c21d84050212114478e852d00da424c5a0410983da01143d689b30212324420280450f5a26cc0328027045201ea116c25d0fdd07b610b81ed13661eb436482cd042e2d141a3804500ca085c16482c500b207b44d987ad0d92))))) (q (q (q (ReplayFast.packedGroup 6 0x3c9a0c1c1e1006a060c088c419146e044480641838c52078205dc04d089200d405386c71202349c3f38235030608c405d843683d3417c168878883c300340f085e3001a17a402f81e9071607a44cd863b0c62106c2f48031001a182465983368c77003426b863103d2106c0f085e9006218244cd863b066d07862f4800d02ca10f40f0800d0bd2017c0f4838b03d2106c4cd800d0bd21a74304825500620cda34ec00d0bd2059421e863103c301b429a81e08c6343640f445e982ca00340f483430bd107a600686090c62030c02281e90d3a01b44b08aea8d3b030c304841910f907a60b281e9001918c600681650c6207a457780450c121a745b78b6d041a3ae234ec4190c1214b45b687b310fa28446b781b30fea0a1c336cf8d16f1198e1bb90010fe918ee1278b788c6300340b281090bd307a42f1c045172d16d674d874883c3078478441e9887a07a226dc72913a21c9a1dfcfc70f461ce448543958c02009c71e875a801b003466643899c9624ea1acc2df189d0b260aa82c885ff02e43ef42c99eca273213ec4e5094506e66b981b8811f0e541ac400d811e003408ac4191a2a161c80680350c520446240902908920e44037c6c107110036047800d02ca0b2403790cd0b16380423c806f16660444651827d19320bfc3df8dfd1a9a040c0a98ea28223162c700847900de2ccc13e8c991f8e1e743de82ff022101be2c5806f006728dc7cb803280df04547008fbb0ac601bc65186730a4a0414339810d077d01be7008479091201ba17fc4b90a4a1a5426d406f887e0fd4088810d05fe041425c852500de24221dfc82d077e179208ace011f7611e45908aff07ea10fc24485b51f2e32640868145022a040457b815f114916d657f85310ac62cb451284b900dd0b26006816505922cca217c3171d2e1e3a164c42f059232a22c4c1451e4510be7c18c42877f020c0a388a681af00940a380ff1c4a1f0c3df87671bfa361a047c08f20f2035a084c41906ee09fc4a040f98972042206bcba101ae023c0b280f9077e23dc39f8dfd0042106481483771f9a356c3608dcf199e31545ef8781020604dc0638f0319310efe0e183be81f3003459940d7811e00340b28ba10186106407c80271e821cec3a08ced1bb210bc08680d7183215dc298810502860fec41684f1102d10be0868aff203a14c408081430c02162440b40f98b6a11fc66140d781f23062047c00d02ca2ccc4db8165001a023c2178b330b1600dc47b873f1a9a37f42f1840308f2035c65581031d4604dc0a784c90f0232622f1c165001a2ccc47b873b04aa178c8588ca28bc71e6c7e381648b9b0954858442f801a059459989b711ee1cfc6a680d718860c7e1068dcc859b16fc4bb85c8820f0c7c433408f801a05940618107011e043421785630a620b32217c58b006e100c7dd8531085e0414418882d105e13bc2f18834885f2c8424481011055023e0b2800d020e030c047852b09ae158c08682cd820220b2083caff16c219cc06bcfc111ed023e0e1800d01860594086811105fe0404418881d050a023c7dd882b01ae178c41a84f50d5e205c0a18ba281af0bfc2448106811f070c00680c3021a059417f8101103a0a14418842f011e20a441785e3106a0e3c1c9882101ae20fa047c16505fe04340e180c30aee16dc2d9808f020220a4418881d1066206c142849d05561abc4158825070e0b32217c82705ff2bfc7c186728223328c7c18b2c820f2e445908c430dd6202a047cba318362cd40478c5681f32ccc5d08c55011f03fc405400d801a023c3b58106811f039c006406f94462044217400d85fe2e840b281c3001a00c42118c55199e2b5456980292162330c6b2855d07fa15dc2bd858708f2120468c86390f021a7464c9007026e023a006c1650222070c03780f91832315400685311cd20aac3a08dd90286068a037c1c30062108c020806f040e00360188423183231540148e690e7e37f46b283fd0aee11e40a1810101b6003467445b598323fac66142ff8846162c2008225006217a4211858b044a17240188a871b020bfa1dfd0b1198507d65c88489006207d4506432f88fe2e6a0facfbb07f904460888423015a21f2088c627084600c40fa83fd02ca39841c58fbb084600c41fe804106f2070c73084811aca161c2bd857709ae044450a832f0fd61edc4dd828506920efc5c88ba314d21224357863913be28ac3368fb2877f009c7a087431abe17ac2f885cd077e1a62197ca2113b50446211803107fa01041bc81c31cc2120423c8d650b0e15ec32d86630b6a18e403780f9065e0f44318869d0c762d845c88531091228944e184f102220a1411b83988c77009c7a0873f0f4e30646548531091212c21dfc6410c76279a1bccb7d05da01ba0fac1f51826108c0b2828b8ac614c450841f582ca14942b184231421070e127825516e106164c1840082cb321c66c8cc9008a0efc0fa8609030a059451b8d1b1ce2092465b84191a2a40344fd8cdb0af641e420c855d0816327417789db06de0d541b08a1713d627c434e82d506f2070c14584a288173c343c083e121061b020c2ccc903ea0efc0c28045196e1064814907906ee3f34360840b176231947268b42881718242054185808a0612205c781050a2dac4dd4185868606121dfc3bf03ea332436381070c5201142054629806a) (q (ReplayFast.packedGroup 6 0xa44050809b0862005c0958125066204b416f82c5149509ce059829104c2368a05eccf904d601145cb80bd197509ae13582bd19f201140598277008a008403a80b3087a149c25c8225192a09cc3328bd7027e2adc1d68e2d0e76179c2ee872a857b09ac67c8045016634d465d426b84d633e402280b318963b744d987ad135a09de8488cb684d733e40228e1f1975089612e82c883eb051c4d490a083d311fc47541c385ca18e20dcc685086d02b613785d304ed01a602082bd037201a2038c03100e202b402084231f7107062238e9c835f094412a8c9e81b311ac27b40bf85be053c06c40b98a7e1b22038ce65068601c40e0834304d61b6405c80bf0ed609ac0d7860b00e202b40e18b9518921514444895f0aa2375a0e1c045035d02fe13581af0c161b640568db50a8a02fa0d7c071199902e621180b880e309ac03884230db202e6112858b0a3e172472c83d1150d01c613586d900e202e43b58d3f0c4206bc302831d04d601c405c876b0db234fc31081af05fe1dac2a28605017234fc064890104921b643108031089e1eb43ff8605008a0c6a0d7cc7d04d602e469f8c990d1e181c2118a1680e301c45c48343035e01c40f4826b035e01c430280451dba26cc3d68b6d1b6a31c20d7c07118f903463468edd0e82342c0a88ce480e30d0c06885e300e10346038826b006206bc06881b11c26131c7fa8e190c9a1204013891d18c62a84223880c8363011462540d184d601c40d78c5d0362106c068826a836309ac0388607035e01141568c44835f39a44d987ad0c0e36ba068c255062501c6211832f038609ac303803113760a140d78a6514d22e6c1fe80d116fa01c2068c9bb050a059c4a3803107fa0c7c478868901a2355c4ed8b9d05da379c0fa41af8c0e00c436c8cc302ce0ff44a381370cf213248408d89002e0de44ed80d111e20f440d881af0dce15bc27d41c5998a1584508407182ce00c41fe84811aca15ec41d8de30d4a07140e3833d00e10cbe211826b0d1a135c0e186070db20c4c197853b142e28247d88a10863f23c44dd831f142d0c4e30383131a8211e43a184011abe15dc70b431f87260e3c61f8946863b4214636431b911a1a3c647431382a21a346a089870e8210b4733426b9b6a09aa168c4cb08510ab623f85390e250a2e0228cb084d7399407041e78102343c15640e181c2001c644416582ca001c0708c7b087a2e1c0f3876517fd079e0708007191605940f381c118f614b45c3843d04d617d463641e781c2001c63d81651902149c25c8f0b170d070663d804518e503860e080350516001c0b282d118fa044464583130a5a011421e803506362c3c22887ad0f5e1d1c3b18d4d0ba237140af84c91f2a002c004824901c211e479384fd0aee162c3578c2f03ce31b2070c98901c10c6e0228f430ba10c4e01a811100d90b460e0828b000e05941688c010c52011421e8c6f01ce2c3c77f87ad0f6a1ef43b08f4f1c0a31b450d8bc285a30704145800702ca2fe463b852b0ac6039c5fc8b11020a04340a3847f105a23bc45388f907f2020c2f2428b800e070405d8c7d0483011463a41e9808a30ba0e0c007171207040b281e9000e39dc6004003829614d421e8fe31c5a29142f080028383001c5c4828b0382001c645824104d71574205424184d607a40b281c1000e10f47c08b13004214b44d68d550f5a096c4d98c330482338a145c1e9000e0a2c0b281e9087a07040038c8b05a21abc2ae9007008a2f0c2968f6885a301147c08c6e84d705940e08007191609ac5c4428b808a2dfa135c11d04d60f84357865d02ce157441d426b9f16320a0f4c00718f90706003816518fa07045c441e18cbe104a0e0c43d18da14b42fa41bb878e1ba2083c5310c01003639483b70e41001e0838007001a011465d4107820e00d40888629020d055e08181011601041e0038acd02ae0e2c08341838a4e14d460f4157820e001c0b28bb321b2319c21d8cd6820f0034003810702ca10f45d98b45021200841d08c66820f00342968164800f00340b28183000e078408380e90ed601b430484570f6a1d8402285351e8632546d98bd6820f060c003800d0c1205942118107051601b2083c18303c2001c211900d02ca00347dd86091cde055c05c89010a5a065c4438889035607040dd8561108e21bc4188509062a223c382897b020e2232019c61f1cd5001e0f08035001a18240b28183000e3834036853508ae01143da876100663e643008b18806701b430484570f6a1d840228535006a00cc2c581e88463180461d403380da182422b87b50ec2011429a8035006607a6790820d0c023e6461d400783060784006860902ca09ac0f4806d008a001c591820ba15e3112003c06d0c12115c3d68d4b0f7a011429a8313000e08c41058b071632158c127826d138d08c623c81470639082e0228609201a16cc2db85a10ac628c44cb8a2f143e18f418d820b0ef61652003cf2708f2158c00341e982ca00340f0818304d610f4022852d1e121ebc6a681e916460c7c62241e98c1210f478487ad1a961ef40f484b9008a268c61d824f046215dc1684231846204b47394007902a204c0038a2c84d7162c79384790c12011429687930ac620544098a2d000e2c8c0368609095d001e13585df0ef9000e00180070ef90b4602285f119621a5464a423188aa) (ReplayFast.packedGroup 6 0x26022800900b232ea064c44d019206ba004c009079600540228059172e011472681ef1895002602280591962002409fc09b00ef01144d18a5f192900260f7844d002a011402c80090f7232dc6588c4b172e149c01283a080130054022805919622e5c0228c4b133e174c022844b1a1212dc2678bd7027e39a43a08d0b004a0114301860b00c632f434486ad03ce002464a405980ee2d14869807700b22d148148567089234242e9804d002a0a6c22684190b06354c1bb8113126a11ac79b847100c63eac05186030c1a284c137824104fe0994162427f9da614343bc81730ce9090657882ad167907de3f0816d102d070621e90871c9a318a05cc015053611340618563129e213a03bc07700b202e401a82d6817318a403bc059017207045d9841912820ddc00a807704fe0b947ef8869049a319a03bc4191282165c2cc83772052016400a829b089a41342468491050e1d5c03b81f71072319a0fbc0590c06182c66e86a900a70f6c33480530a1e1c8a0e0c5d304de070420c87f30b06354c008828d0c3a17fc0f082a2838309bc2e984470832160c21b8849051a07042ff84cb0bf50486106824d08e902e600a812101723f7c172829b035e41e420c88f3050a2ddc4a089bb041a16a44b440b9817201640f8d0290acd048605c8059057902e60f880b9002a0b947ef81af174e005417281af175a149c22987ab0f4a10643318287021206bc14d88f302422dda0d7c021035e3aba05cc1f100b2174c0f784190fe6160c6a98011051a078405c86030546018a05cc01503ee421c20c87f3002207846a984790b0600542248377054610dc235893500c617fc30682490cfe02e45c68bab16e611ec5d240b9896e0ddc22480150536113405c86470ef20d34162848a83ef10643f9801103c2354c1208d9f13661eb415180630c061834229845903ee14fc81042a38c9211241bb84370cee11ac26884d484830a6c12683471f0211f20f8c1f119ae37045d941f18ba6111c0f885d3088e0c4c3068d0908321fcc2c18d53099600440b9877904821454289850d0fea12143288f370c8a17fc33a823305463282189c5d3088e34246a9806309963cda17fc32306190bb64d988f685cb0a6c22686030c16001a0f3ca3f09bd048610690408233112405381208013394c436825119c61cec67687430ece083472981e7001600240f1834b0231099629c8264848310542d3840e824304843f341f7887a336a0e1c00907a501de0e981f704ce070c7c840158482005403b804518ea00d408e82d684d71d1c6a68ea284830054120907900ee0054120902904d604742b38c8884d7011463a811d05ca0b5c00f85d904d62e2461c8c8704b62ee216bc41908920ffc1fe8587090201be20c884900dd0b2e0b38ffc80ef005403b8c8284ef3f144074015802a09dc12c42138166084c648427799f6005467c8aef1c8a2c0a132c52d166d005667d801484c30b7c46041598c2209920a0c6ab0c26050200ac11d002a178c0ac8e1f00da0ee40228021089a32ec6258547020a3b7412d873f0e8235546a68dd908721ee414883190072028c0bb818f033a04c45eb41599c3e02cc0228021089a424c3dc8cbb196e0b5c2968d5504b609746258213192902f67e3803b891224aa00ac077023a0b2c00a803a807b0c1c81d403b857a00ec814856719f2426c0bb815902063d4c614403ba052159c67c8bad017a2d9c84390290ace03fc83c8b77004a14d484d858102ee327c0a282df033a1d6c3a3826107a50056165811d05ca00ec67c844920521b0421b85cb083225042cc837720f2113484d85d701e63b6424a84810f0a0ff42bb859f0b46167400a803d1b3e1d0c6af85ef0d1213dc7d28568807b0a441248277058e0f647c8403b85ca33e40869087023a33e422490290d8210dc20c8377128241e4148909b0bae03cc76c849509021e141fe85a3003e29bc5398b790842041476588b711ea234c01e803b041e0eba172c11d05790b2e1658e1f19ad0b2e5d482e519a60b2c62e90b51db90b967df8c21020a3efc6108547213605dc7a942cb806e0134148909b19f2074c838825e859336544b941a58aa2130c22389731d3a20347fe84f7091a059c35d85191e5206240d287010cad0af622384191092106422389731d3a0ff41fd801307da378a13bc25b04ba31020f0c66103c105662968547184504e6063813900b70b7c02d413b8a5a35c203bc077162e01dc0ac8277008a0af409d8bc2857b1b1c04d4277808a37045bf426180123b2a0acc07709ae18a422681590832030c15e82611309056613b841906ee05fc52f8c6d02b242046ad8f8e858b12542b082f920b61962130c4d7089a098215ec44d0186135c3628563021a20b4082890484ef04ec5e4426b889a180c30280e084c315044b1421f9ebe059622686030fda059203bc077043e09660228b28843f33ec03b821f0a722bbc1698afc843f01dc392821e8457063c3a78daa843f2bbc7c58b4083733e2c59f41418ba6429a092c683037102f65a98b670dba2eb203bc0771b8226ac210409b935601b203bc26b017a33e403b8cfb045501de67d8b97013632446f483f5016619945aa80770efa180c10f907a8137149c04d8b55024a2e3c0a090590f75049605983dd0522098416586030f3d026e5bc80b302fe09cc5c7869504b2))) (q (ReplayFast.packedGroup 6 0x4e60018c30826b000c62b413380062c22087c00317dd03260018c4e8173000c5b8409b80063152036c0031701017e081813880b3111c2088617081d011e23f90ba808b0b7c25f80c70501010e5b588fa802b20147a2400988fe0b7c08081f48007002473280090c4e02e400a8045089a0024038805f00063d242bb838b089a0024038806d18ea32ec013904b0c12151c0a1885f084e1f3a00ac0b9089a0024038804501ce113400480b900e2017c001838b172d000e001828b001239940228003089a0024057807100da31d465d801501ce2e5a00ac60906b5000e064810f00123994023804300f2026c05c80150006308c7ef816503063d7a023c0091cca15040218079013602e400a80031fbe087a021c0091cca026c001800920ca2eca00ac09b0006032466b80c90136000c614809b000602e4004844700be005420d8047081e1244064813300b232242a08d8303c211342cc8be1061a361419382ad08fe3c1c3018d3b097e33740218be68267032404d800900be00540018bb2821f026c0018cd68193399400440b9815e002204dc009089a014e05780708087106c0238d8503c21a84223840f091a124408786690b92161c6f18ded068a1b2c34387270d3e14446a140038086176400480af20ca014c0b28b89190e320c0018c0080a7002405790650086014c2128b89190630042a38f0a80a70024057841b20ca017c4cd8043008e07845c48c8318020c44636805304b6066461c4053801202bc8328b89062231b44cd848d0922106c4a0804703c23f8c3018605191616642cb86a900b2014c186404380860a6c2ec8009008e113422490650136038405c843d210e40846128255042d02e622680430bb20a6c04d80e1092e3c243d689b30ff6010c004906501722ea204dc009083625044cd80470b52026a05cc0090836266c243906500be011c0f090a91e121eac3d280b9049e094c0d28baf16f22e3c6d0813a8173113414d8009083641948548f090f561e943d98d6f1282266c30485d9008e2da45d78663050e04cc15880e1040e026e2ce81851b09010e02f80090836011c0f08447081e0054021824f04aa094c5bc8199171d010e004841b088e182405c8427008e103c24380431b8230842a380c917c617f40a18287004e1fec08087cf1a2236643a1873f0aee35bc6fe87a708020acc23c809b000903262a38efc80b3064c14c87f48087002402f80150c12106c05c8425008e078402c8b69175203245c78135099e063c021833f16f204ac0a38e090056031443c41358012106c0238447081e2d5409a847312de11fc063810107c61efc5bc8dfd1ba102e6004841b088e017c00a8047081e17640f080b904aa094c09f8cb303322e320d2c41b008e07845ac8b5d03330f8c0218472827f002402f80150172095402c8f090f5a1ef4129824f0012106c02381e1171e25bc5bc813b80862d5205cc00900be005405c80590ad604b43f0818f20fe12b202cc53900b102e678487ad13661fbc004805f002a2ea45b48f090f5e1e9c3d98d6f0f5a1d1c3de80090836011c223840f090e18244b78b550bfa0a1c0a3847f0202001415882b31fa6138c04dc1df096101662a38b62802b106c0238447081e12346c181e11a2a40342b6864d1e7d002602c82590136005429180590012176452c8a57093614b429c8b411676069426184830d4d026e05c8015802a026c00482550fde005400486091b51026e04d805904b104264808e5b07c902e602c90988137016408a8aee80ef1254238878a80b3016404d8045172e02e403b81088173026c20c8941089201dc02c8015053600242ec844d017204ec5d7853301c202142ce83fb0f0a120c037413b813602e420c89410b2e0ddc24390290892016403b9087002a0024304829b089a3c243d987ab1ade1e945d7866d050e349c3fa848b018605dc0d981a70a1612dc260843709f229742408ea48173026c03b80590276026c20c894103320a1c0d780150536113400485d900ee04fc36c80e10b5211240268059210e02e47ae81b08333026c02c81988363002400a8059013601dc20c8941089a176414d86d901c216a42ed8b788173002400a8f090f561e9404d841900ee016414d844d018602e47be820d09722dca0d7c09b00ee01645d7413f80ee002400a860905361764226861b0389026e04d8045089a00d40888e0d0ce61c247cc8015008a00243048dcb0a8e3c843da820d0ec208c204dc629008a04fc6584077813641e403b409b80ee026c02c8015053611348268287033229c415e4199802a00243048b791752093c106903f21dd026e03b809b022300d408840c9829a066204dc62900ef01640228b9700ee3dec00a8045089a19cc00486090e1242bc0d84077808a026c03b8cb08137005402280090c121134339805f0192026c10540c9806a162c0e982690fe238040f98223042a194413d8485006611bc7c8804900390166064801500120954010807d13661eb403c80590c121e4422940c980f200540048255004201f44d987ad00b20114304844d0192372c33940c9802a002447b89b30f5a011430485d921de41dc0648cb106ce32f202cc05902120164004801504aa18240e0886880b3002400a88f713661eb4304829b089a4134143883920f200540048609153e43bc15e8c5c8013011400480591651) (q (ReplayFast.packedGroup 6 0x30c08688170202040c0b240ad8a7a180202fc25900be02b44d1834681773e0c14540ad815a017c0388265017602fc0938472817f02ec09380bf0e7a11c205fc0bf11ee1cfc6fe80bb006e013423f8151023102fe0108214817702ec09c82d704b611fc0a890b11a8208c439f8dfd062e0f2c7f781c4817700841b3809b11ee0834081847f02a23a42056c05f015a1c3c3ec806d00e20cc405c820d0fb225b41148326815b017c387805f0176117405f815108fe12fc18b8dfd0f7e137429d80ad191502fe4b681c48177017c1a48071032e009c05d8133049a11fc0a88d4121621cec39f874119da37f46858181097e031c3ba8e1b09c2036c1d5836d01f6067c0be40bb875225b413781f5049a42c439e81f308e202ec2258d088177160c6a98fab08da0e1202fc05f017602fc12c4119879603146c740bf817e1e4c1a340bf869601c413282c506ce23dc01b873f1bfa11fc39e84130382031474640bb869601c405f80bb04ca026c1a3836700461b1c34a8153008a082a05dc071055a0a8c23d82bd030a03241ac86c7014e02ec01a83e5041a079c0d2812d1216031c50e40bf869601c403c8a0f004e0b6c05f80df013502fe01382bd030a03241ac8081041a040c3a1873f0ece35346fe800100a901ae013807901be0c4a02fc1ef00d6017c71c80b880bf02fc1a5807102320ab415e8185034a1b1c106803f00be079a08cc0bf00e204641388330823338e403681a7041a040c23f890b17aa0fd205fc0bf023202e205fc0bf02320ab205fc071017e046419840bf804a0d2c08c806d04960834081847f05be0fd43a686c30ece1cdc68081e280d702fc038806b019204cc39e81ae80d70d2c038806b030a069401f827680d700a41a5825700e240f439f8dfd02aa11fc16f90b100d609ec0f083db889612d20aac475069502fe1a580710ba602fc064813902660554128807f0e7e37f420890b107b502fe2e9834b00e2095c1f680bf030a078476990b108b50fb6014834b00e202fc0c2903d08fe0fb205fc34b0206106405f4491869605d41e3883d0e96205a246c68d0a8624da245c25504b630ba021c04311e511f61a5871504a604e223dc2bd049e032213cc27910ed0ee601a8b4f1c46161c74f83b888ef31d47c18c8688eb11fc08182df1089011623f8044885b180c30380e0869f004c21680f0842b0d3c10a447387520712238c3a903bd117e23c83ca88bb01c409f445b80e209ea22cd03d1a1a273222bc25b133911560818b0488a714f423f81470e661cdc3de87471bb2138c00283631b6111460a2889e8863050c0a38ba884431ef434a82210b2110862a4842087e311fc0a3853d02023c2c4228ee9086212f43a081d91bb2342c4e481a307e2138a210c6070841011e0a38027008e1fea135c75b04d61d72146c563105a14c429e828c808f1cfc0238740850314c42a48280880f1224203444f94ee17ba226c7d300fd101e20387a10f5212ca218c4d70861111e26b853d02ea06741be8ffe887b135c0a58806887721042308674886310c4189443989a243ca218c02905463b343a08dd90e7e37f429e814b00f2040423f8dff1e1606741fa80c5096e2c72023cdfd1bb2342c29e8101008e37fc0ce834b018a2c72216c4171c46163c1ff44278c9e0bbc3288f2688431084478890908ba20c2210c6031bd6116c22f882c883b2d442a98b56883711dc70a44159bfa0f2a003c6031a76001a209c1530795104618b81f4881f16142e98e3e80d30e1c03443cb80463af21dcc41d0771056640c815884e30f2c1384213928a084a003c29b000d06fe28081be8593130c164440d8cee1ae2112c4b90a4a0892205cfbb11d910061b8833f09590dd62af8b2a80773f1c23f81030a4a00ea0c0c27b2102078206fc47f02a20d2c200825705be1d0c39f90b10f1a37f41fa806b01be040c0f080c5063209ec2678695030243041ba440185b63c4c1a543f585b625f41a540bf84ae203c3a1873f0ece37f41d1875313fe00a405f43ed85be1cfc6fe806a87c7097404043dd820216221edced302750986080826087b32e647458bb087a7107c85f43d18c32107c06a43b9888242742ce840c876f0834087408fa01a13c41f2406595ce01945bf40038006023a1acc00306b10b6e00182da819f000c06743af8006405a1d6c003112d0e86001908e871f000c816438b800640721bcc003149d0d9e0018ccc86b7000c528434d80062b421a5c00319310d1e0018ba08687000c5cf433d8006306219bc00315a50cc60018aec865f000c5b0432780062d32191c00317450c7e0018ad4863b000c564431b80062a2a18cc00316610c4e0018c528623000c653430d8006331a172c003182d0b5e0018c7a858b000c63e42bd800631da159c00315510ab60018b9a8547000c660428d800632fa145c00317390a060018cca84ff000c60a427b80062cba134c003199109960018b3284b3000c66142418006333a118c00318f1088e0018bf8843f000c60d42178006304a10ac00317b9082e0018bde83eb000c5de41f380062f6a0f3c00317b107860018af683bf000c5e841c580062f120e0c003195106ce0018ca48363000c59041af8006310a0d3c003172106960018ca28333000c55d4193800632aa0c2c0031659060e0018b3482cb000c57f413f80062c4209dc00318a1) (ReplayFast.packedGroup 6 0xb22078c46b01e234f4180804909b1058e0c385571daa058c76380b5008d058e2ab81870896146428d81630032132c2668d5d1daa3bdc830816504ea091a0b2c049003200440488165048a388416a857f03d90596133804708d21c340b981cc82c700440538f168293190c35c41458352253209fc051020a1152029c183000a014c10f4139888a10d41e080950a4103160bc80c48267044c6c64127888a02d40694119888a3422088c4451a89041e3e083bd0e3903be20f8d3081d3233446584a1119d036e222818f0f823bd411e80a081a7107c7ab40c9888a02ac23340bf8d124042054c3b704450296052834904e1029601a80a505063c047f680ab008d029601a836b069501e622581f880e700ac10680ff1d56377a036d0d5109901a633b8f0e80831924206402f805e0f1c0028051021a04141a48145113e0fbc17a889505ce226c02083eb07620ecc44e889906ae0a84456871711510106017800500a204340a2810506920f1c44f82f5112a083417380470d2e0fbc01186691156010408c80050902044421481af114a3a2c250813b0a9e229a020c47f01a6129c24e80c90832229c452854f093100be0028051021a0d2409c8145084e3c92016c00500a204341a48f67058600b41e383dd027100b6002810508a1009e1a489750bb20294054847d004e05140a9831b02ca2a2410b89a104fe3e0c0888672804f029408680a906920b7c01381650446083408188b111360afc460402785be001408290b91e490016017814300da00bc03c8047008201a401681270906120423c80050696040401380730e7e37f405f80da80e700141a587fb069a01ca03cc02d024e011c241848100d20104057800506960acc039d01309920cfc6c48ded12ce02647ec4041805a065c017807901ce0104036ce65005901a6016802f025a00141a5804702c23994020c0af024e11e41b382c504aa01fc39f8dfd0436082a017c02d000a0d2c0238163068d00b60398029827e01040c18029063200b41988255005e01fc3a08dd91ac501060cb802f021a0404002834b008e1abc09f8029063200b41988255032e030c40b807f02c21cec39f81e119da37f4013838b1cf6130c2a78d32805f00b40a18330805b011c00280e9069500a61ad8379008e00141a586b7005200b40b485f30af213f2016c047000a0d2c35b80291ac20784039813f06623d6413d8179005a0dec099402d800a1c3c1a54029800a0d2c023861d032e00a40d8802d089609ec1fc8101021a102a016c04706b60de4326857c805319341ad8379008e11242be400584ca0014020802f013500768148198800b011c0cb8265024e02bc0028dd3005a029427a808900d228e41a481d9024e25d40cb8351008200741198842803b03bc11b801c800b02bc0be800500da052436187411f4100160ec80af069200a41428f59024e05f423c814505be00ac08080050d8637f43a0875d0102041c1454029869207640938975015e05f401481808293049c23c8184805300a40a4847901021cfc6fe818582020e8a0c0c17d0692065c03682df04c20f1c1af89a682fb0d24171824b00d905764618ee5118905562ec842c82a315243038210829b09442988394825f04bc46589c5095626f2097c12f119212944e0412f893e127446741278062108c1fe40fb8a6209a2073c0e7026e0cba073c12f026e0c9a06fc0df110a129441440df893e127441940c58eb21a02004c53d001102fe062867880d73b3c3a08dd900d502b621b88010a2e025626690e880e316b42d28cf10ae9017e0388264808f09640238cfb008e017c1a38095067a01cc0108ecf0e7e35346d681c0812b011c056853d029601cc0808094815b011c02f833c812b3dcc7674073815e0992035c53d19e5017e039805f04e6424c057806b06620c9c1d6842f051501ae057806b06320d6c13d82132162096c099406b82a233e4134847f0f1e19bc3df833503bd017e039805f21ba424c16d80af00d60cc41459055034d01ae1a580af00d60c64112827a80d702bc6488021069601ac12e90b101be04ea02fc0732126017c1a340738c2201ca02fc3af069632441b382690136149422c404784b20b1402f80ad01ce03ec023815d1ba5011e02f80fb012a0cf405f8347158212dc02340fb815a039c348833d0a7a0d1c169820a81cf02b4086833d0202039c50d80ad021a0cf408080e70c5209940e0820b0046049c18b40e7818605343bf80fa817f0fc41a14095858a02b405f809513ae0d1a04ac0e7015a040408685d304de02542258d09099e132c0a680350b1a12142c18f26829b030c0fb409581f6160c1378e711aee286c2e982430bfe1a8c7938d8d0702342404a90f881f7030c14640bf9cca039c0a58079021a040406180bf051a0f6c0b640e7815a039c1978283006a43fc4c5816517760c5c36187370c5230dc33940e783ae3504858873b04fe33b42a58e6500f2059406182a50fce19ca056c2c501f602b419e834701ce0d2c080814d0632008c2298dad0c520c420a6c3c7029a14f4129822115ad03ee07d80ad04e201b2093c6c30e6e36b207dc0ad01f618fc1a3411991460d7c49f40fb867a0d2c0a6810104e2030c24840ad80f205d40568223004e14f46b58f8b1e161cfc11884bf1bfa08ac0e240ad869609441c7807f0e823764056833c817f)))) (q (q (ReplayFast.packedGroup 6 0x2c624185f6800302cc0ee833d03ba00640598cfb000209a429880af001204141a3810d01dd00060ee80d919f613240598019025a05841a580bf0162046c04980db1c563adc07180af00120cbc01082e504ba0f8c3a1873f0ece37f412f810f05be000413b40db83ba006405984c919f604b40b0834b017e02c40bb80db01cb10641bb40e383ba006407d81dd015e002408280b1023605dc0b0834b016604340968cfb033a237c3ad875d13661d1c6a683471baa1f741a981c281b702bc086800909320cf413481050a6237e447e875b091226cc0d3822d0e320d9a058c0bf03ba02bc059810d01b2132400c800901b604ac6ad80b1067a09a4082853111fa12240e040b18536047415d87f5052a0a4c15c80b081b738bc84d80af0012126419e8269020a14c4457890f0a1223f205fc1dd02c20d2c05780b3021a132400c80090536038c17c80490316032c07b80bf1c5e426c19e8269092604142988625091e22bc487890705d605ec32a88dd05220b3c46a81fb05ba0a2206cc0b300320774057810d015e002419e8269020a14c441640b383ba02cc0bf83e9008e056c2ae81cc819b0be4182818b10b502fe0c59036816f303461187cd183d00ee5b78b7300762dd2058c4db2106066a053cb6316ca00ec5af4091807e10fc244840711fe1b8c48140878042020439d87410f3637647e38df9181101fe7d3879c80eb243c48686e111c500ae02180ab07ca000c02180ab005635dc0b7404f90622094155881a808b129c4194043800601140218103009d0116060810c8087010c001802b03ed010e001802b02da1f840588009021a040c022402b8006063c16c84cf008600ac030c0ab01b5013e060800880570d3c015404b85520aac39a893a808b107c4504043899e43d40c7844b1d66148409c8553077a0682015c6bd1c8d006600c80470896063c015401980320a442fe401987a202bc004844b099e063c6cb82d90006005c00880190072012c02480871c8e04ac0968161008602445058125067a04147ac89a1051e08ec20183fd043216bc6f182c7019a0f141ea80610a46068c1a3875d004239d2021c18f08963692015c0b71b4900a65078042801f008476687411bb21cfc6a687430ece052c12d80290016015410783cf0f2e1e54178853d033a0394007868b097a1f12007c0751d9a1cec1fb814b04b6003c1018f2e801f096c03a842b0976003c0e881db022e1a4c49b400b801600ac107830f03c500ae08583ce80530c5407e898080130024577802b005202fc59d812701b100ae0158029167202fc01581b8805300a400480a701da2bba014c02b168a0994222804f00fe41747ec8b030b9600a40a180450f9e15dc20f83fa808b011458b82650c0e2d1c2ac8b2a80ff00a457e80c7133a1cec676826500fe3a041d38b02809f099420f804e80ff02fc5a0404f817e2d04053815101b2013c3018607168e1564698404f817e013c20281511f7604442448b03021a0404298882b11fe118447e404f965209940278b03082e04440a8404f817e2d0406c80290882054405f802b0902105c03f83770286031424a814d15fa327c0b0804e80ff054422084171092120424180d9005211e405f825506ee3f346f68fd900fd054e27590f482a300245778b3b01b202fc0158b45024f17345a040f185f60c2411785c681df050c453407f826e2bf403f873f1bfa086a05fc029014e02fc076c25501b3011458b40bf80062c0c002841f00062c0c00287d501da01145a38b1700062c0c00280850c06029c2218573167615342618a0b015a02fc2e580d90e861d046af8d6f1bb217b43448e89124a34f4096804d02a103b60018b03000a035459d8b47014e000c58180450ae62c5a06cc7fb014d02fe17c8305060e248c28e40a780562d12022c1dd04c900ae132802b0c1e01141e9858309de4042022c0290056049c58185230c1e3f0c1e98583003e050c23c8b3b1d9a1d0468580bf09c500ae30780ee80532bbc004ccfb162e002414d80ab014e00a2004cdf1161a00ac0048e0d011e2c0c77d80048057002414d8e0d083e00a60148b0280132cec004890107ca011c01580a503b209b464f842702de0b7c06d8b3f008e11140ab810d077216d446d8b26801335dc58f802b00122c0a015c02b1a7e2c7a015cb3b014a2d1434a86c702a600ac0228afc80c325c406c400380c2000c1b4406180c2000c2258047098615446b684370cfa1b441828d93002201342148d3d080613dc165858312e101861578046800703c419b8061030e155c830844b01e2058c02384c31b4e062484981671d320a140b2800305d203b44ba84a881db03b41908ada800705a403080f10896061c0238da72126059c74c8165050a0d2c26181890aae370c00187d71b9e005c3a8823d086d000e023800306b905a6078844b030e011c26181890aae370c83083e70d9a2b6c0de81908007000c07581b70e0213d42544167830e03c4023816300c2059c35783e109fe072c5be900b073e0e6411987f482cb11f4479416381e2061c2ab8ed5008d03c62ab861508d101860c3855720c2112c0b180f1169202d478881911fc2073c1eb81cd05a2062405a8ec70032004400b8df7032219ec10080611be20c840f5823304ce1f040b940f182c63b140c3855720c2112c01b80471b86379436580f10722) (q (ReplayFast.packedGroup 6 0x62019c41f1df6111423386150032023c014c56500c2042200cc0c100122da400ac011088a005400c8003016a107c7e885870b060dd47c38171022216b405f840d0a46180c2ce89410b6a09e4036887710fe0724106849d19b602f46264019802a00442bb8fd102422fd200ac019016a005200cc0011802006400fc0010022160c64440198002111420f8fd106ea11940888c391916148c0688c82802b00046004011800201a405a80ab1fe60024222841f1fa213b41fd8011003e11e400c80a302ee00543ea8b2b15ea185479e85230c460ddc16686670cd2121401985c3040e08bc01e803b008243b401481d701021cfc6a68db91816106c604403b8012040c05384310ebd00ce242846d1e7a0ddc311817708f2164c2cd803d1a1201040008009006604140ce875b0eba26cc3a38d4d1b5a010c01d807300c9010e000893b00d6122c6574033814e02dc014825500fa1cec3cd8032808304b420040338066021c60e40339e0a106c2128409181500a60008bfb08362ff200ac41f07f613b400884450032028c0218f3d1fe601a405580b51fa200540148483090200cc0868cf100820b54058827d21e9010600089b5047e04f4142830105fa35640ca4033861201ba014c65b0cd60bcc06680b11fb1005622280430cfe13b40088019014601a405a8ff3083e0fec23c8fd10156188c01985651dbe34c40208085009a39642dd866b0c8a24d419480cd090a037421b801506e20cfc11d8029095a24b200ac565021a00240ba811b069226941248015020601d403889110dee23a2038c6df0dda239a00ac565027e01ec00a404d883e010c03480b50aca11141fd84ed002200640518ff3021a02ac049804d00e205b2049c5650fc201c60c580599c56128a026c445083e0fec0218069016a159476f80411a6219fc7f9810d001210ec09f88a0808701a40558043083e0fec2408483015a03545058661010a37b200cc41f00d21114049801915ea01347c4809514250136222841f00322bd41fd8069009a0164038846109ca15c404e4071809a016403480b51fe6043420f83fb1f7634c42ea807109450166222841f00322bd41fd806919c20274042846100b20bdc0fe866b0b89016620f801907f63f447f9805900df000417d822f067101662418481088a038c425404d883e0fec00c8483090211141bb8fcd00dd0066000841f07f63f4403480b51fe6188c069801908c215940268ce1040a0ddc06d893505f208bc2e4404d8002170c2df81fd0cd208ba00cc0d309da107c1fd80330c46044c0348093003e004c7e880b501563fcc2228b2b1dbe34c46968085003239643358645126a052419480dd086e08f411a907d01d60e5c0b687e10a090066301810d00b20134096817509460004696828708f20024715846b05f20c1c4978f37090a08bc04b833f0ca2336c1cb82490031013600080851a5a00cc3118093021a002431b81230ca219242518e2b125e01341198097005204fc1b24059821a05b43f08133086e0a6411a823d094611ac79b8059005224b2069c0690156010a04ec5c30b7e0cb43354069883e34540348b4b008501a622280ed01a6107c1fd84670c2a01a4276801119ce02140098d151fa202742b284f109ca10dc058823d061604a41e6409d99ce111404e855b0e0e06d40d58133086e08f411a839b00521de441b40ef87ca13c448080030d8e06ac099837281db107c77d40e38162054a00ac8bf117622e44598503002a298a014c001005103762368d190909036e20b8f471c560dda05fc3c321cd02be419882d094220aa04bc659012e1bc437286fd140d025e04b86ed0dee290204bca030dbe281200cc01900f602bc32c40198002025c6458019056102be2948537184101ee0008c8b19b608345fb8c5f01f22dea02cc0010736400c1ce404d81263e3a00cc76f136602045da40019c3e00040ee8019000609a200cc0bf03ba036c00e800101de09a40e0829103ba011c02680af0012041400c8021026201ec3a08dd9053604743fa8177033a1524120841900b1036e0ee80db03ba03b419e400181ba077400080f7038100060ee801901c600040578009007e089c3ce831f1366084c22b809a81ef33e406e40e59ab6039206ec1dd01de037419e40ef8002077410540ed815e002400c802102623a1a056c4450a9a130c05640e383ba0d9a06ec7d10031036e000820a819b0be474140b3a1d61b5a00cccfb03ba0d1a000c1dd008e1ec400081dd067a02bc004801904d233ec05990e3068d000600080e4819714c410f40018196000400c80cd0c220aec0c584951c56189431780db0b021aea066c2910199036e00081dd003215a44aa40cd8032356c00081dd0ad2112418f80cb0536047406687f5092a38ac0c68cdf01ba166437780e301b62552071c0cb03ba112418f815881b718bc31280010d76036c79940dd8832250206dc62f0c4a1aec1bf83408197077402340b383ba0702000c1dd008e050413181dd015e02cc08080010992006414d811d00120d1c13490e3028600740e080db07be058435790b701c60eec3fa82bb056e1afc717833b0526037406582ff0aa9038e23c817704d637e206dc0db0a460d2c057800919f60d1c1348dd50742438c3a08dd9033a05dc84d81c081b70d2c12487f901b30d1c12e8366816702cc05fc1dd0679) (ReplayFast.packedGroup 6 0x14bc10f400d8012183c002801900060214018801d001a373c81380130036160c1ff84030b4e2a341a28ec0801b002430780a5001a008409b805903be01342c180c70102014c39f847908290166052800d026e0024307803f1f0637140f987330b06031c3a3845f00a5007600e8f830639014e052800d1c6e18741a5825100d208340d78f83027500c60188008800b002c002404d803202940068251049a0d2c10e81ae809702ec0d34031810a07c2006c00b068d002642c86f900160d2c052800d0d5600246a48e591eb2103c0258053064600c409a8103029e13d4791404b837e09a2006c6ab09ce13bc7ac800d023200c666d80531f06354c0c9400d89ce046435886ab09ce13cc277801906960f2471b82ef00121c4484f88e0800b001402f833c80133d64004800d0b0600c41ff400d801200342c185c8801b002472b858307f640442df84ef03fe007c17c832b00b10026026800b014a0d2c006804b0006002405280190b0610642e0820700c60944034c14f0711018e14583bf034d012e0048347007a01a4015886f069600641d08251127620f43a0816b1bb2012c43581070da6032c66d404b8032148c27984c50376087a006c00b014a0064006855d0a9e01dc0048075020620c41a383a10096205c41284f100c6019406f8449093220aa03bc03d0011018e274800d8d56003439080631eb202ca031c6ab0866018a026c00b0b42192c03b85ab0832166c02683030da201e436a404d814a0064670859b009a0904045862b09e60a7c1d0834680ef168432f85930c6618d42e78597135e282c71d824900161ee4052834b00ee0c8c029807f032501de2e78a0b0b4238ec31686cf0cbe16ac31986350b2e17e44d782490016029403b833d06961ee400c859307920024249807d010e0a2c0d9807f829e01fc2044087837e14bc0e381c10206024203ec0190c5613bc70083f300f7083404d4077832e0014015803d0ca60c8c73c819280db00641e3882480a3063c001844b0696011c081803d00ea02843e08f590466036440e4041800600ac194804100c201b201ec051007901d6028810c803f014400f400988460022018c031001100ee1a4803a80e703cc03b407188960b2200ac015003100460088018800f001c00c406d889636f2022c071003100ee041815f09ea2344460835706c60572017c82b1a7a403479388290b66011200cc00b007500560eb832e802301b44b28312801f0bb4399400b8182002400885770032002c0078015020a202c0108ecd0e8237640a58f191fa200bc63487d518c500be00c8f8b001d0006000802e80e300040aa406f800202a2016c001005901b6000847c80bf000402f406b80020382034c001019d0196000869680c300041da404d800225e2021c0011f390106000870a807b0004061403b80020b12019c0010c3500ae00083ee804b0004142401f800208ba00cc00f09ae004420f8015032e1114019801912821674231802b0ac9006600784d7005600442c38445001e135c2c18033081a005429e800b0182002400f820d004a006420f81970aca0f6469885ad0b6219fc3594033807a107c00f803312821f542228b2b0db2003c00a80c100120414005820d09ae006400885830b0e065c2bb810d00761214756846d08de2eb41148e07049e051c20e875d118e111c450403d883e00540608009020a003c0cb810d03d100ee1068b951726093c23f80d6806700442d1841f01820024005820d002a03040048105032e043445b401f80323f445bc400f8016006400885831fa2107c00a819701820024222800f003e2ddc5b9810515ea04342108b7a803f007c0078019175200540608009020a111420f8af50016093c00c80330c0e2ed2019c445083e2bd4008857701820024005820d0052006400a81d5056900a6012876f0ee21d8c0f2401f801e006400885831765003e00780110b063f4463380c10022160c00a819702ae0024010800b0aee08341268d9f0e8640e439f400f8016030400488f70e82376400885771fa2107c00a84450206202c62e814315ea3c64634400b8002006400885870af63f4420f8015018200242228ab10052322c57a861516561f540788523003e040c0058b83186631fc019825b028603141bb844d178e356c0bb843920fa08f43fa400b8002002408180f1087a00ec005800108ed002e0008e0300423b343a08dd9033a0e940bb8d0b078a15dc2838c8b1562161c2bd894106ee167c6ad800b1fb605e434487231c5e41f45e4400b80020084766873f1a9a1d0c3b38c3515562ab412d800b001e082487b403b80022e22019c001170630cc4938c6e805300040088583191200a400c80111fa200542bb800118722e24641825b02961232014c00100323f4420f801501820024008801f005203542ce894118722e244938c748053000400f8ab1003200442c3857b1fa2005406080090aee111461c8b891566321c12d8edd1a3214dc0a180ff0e861d0421b8d5f1bb2172c22785ea803300540cb80ab07ca107c06486151df640342788028802b111400c80b5002a107c7c380ef2019005601984450032000c05a841f1f0e157c05f801102e216b408880c1001200547e885870b62167420689410b6a00ec0008b79041a2e2201dcb97132226544c9898d0db6122466d40338b06004200cc0330156))) (q (ReplayFast.packedGroup 5 0xc9414b801e801b207400c803703a6003441882a9104a0e0c033400d806e162c3ed85bd1b01001e00180090032001403a8103000200f40068011006e099c0e9816b00a2001c41890791d8a1f6c07a84f10b7202ba008c0050012135c012834907260e1c1be838d106a209441188210c8219c418783330f061e1c3bb87fd05c21a6434d820d0c0e1bcc40d88310b7620ca006c0050002000c01e8103001201d440b80e70992003401286791be636240098017023e08d404c8436801b000c0028001007a040c03a8249001a205c073879900ba1ccc4d98011028641e4031401180320014004832f11ee0b92006c003000a01d40818001007a205c006800f065e0a9483c8672801f0014001800100ea040c01e8817001a039c3cc814320f2012a006c019041a02e40a1806e80030014001810300ea00d47cc834b0e12109c007800d00360044000806e8037000c004800d07ca1c2401a8f99069600b4172810f004e40342db8f2680230d2c00488b1112a0d841b78355116a22f4459802b058208ec36c8a0b00d5003e01a808d001b04540af812d0006002401a8f990e120044213834b000a01d400c800d090e040c00e83c70036019401584991a7a153c02084a9010600bc416400d8e12000c0028075001a282c0af812d001200d47cc8011084e0d2c00c8005020600741e3801b000e003c019871b0e3e02bc04180e8803b040c5dd867300de043c063803f00b5006e46288d7010601b416f810e801f0d2c00c806b0db20f2401588e4801b000c0028075001a00d411c8083046a047c0248433014200140818f990696006451b800f090213c400d806d015e0ca4030401b95120c6c6f6400f8106057c8068f270b5e16cc2db804f0cae05142a78042801b000c00280090206175c01a8f990e120044213834b00ea022401d900d1e4e16cc0974003800641e400640039c1a0064001800b000a002401181030096006c01f8f8300ae003c186401b80160702006c00b000a006403d80050016000c0068e0d0032006c224806304aa0a940e0401b801638341a3801d0036001408180230016000c00680450032095447b87430e7e35bc6a682b100aa0a1c01c80a31eba392471881ad026e01cc25188950b7622a200ec01b000a040c011800b000600340228e0d0032134c00e825511ee04dc39f8d111a9a0a1c02a8039013d00760058003008a006405c8063049e0ddc3f38d271e7a0a1c1fd82b10aee00a200dc00d001638340028019003602e4001820d0832018a00dc1030016095483a82a5083206ba006c00900160d9a004c00b000a029400680750012040c01e860d1eb215a4416828104fe) (q (ReplayFast.packedGroup 2 0xd2c0068817001e039c3cc867901ca050c031400d800200240028003007a040c03a8007103a03641a58019001a004440d820d017209541894011800a0004001803d020601d400c8007103a002406c834b001a004441880850b7a16c42dd85a912820fec24084f100e231aa008c2a705520a7440d8825103e) (ReplayFast.packedGroup 0 0xb008e002c0018005001201d40818001007a001c40e80d9002a))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok22968 : (runProg 6 (evenMask 217) (s22968,get4 s22968 0) p22968).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012556.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H3_R1_H3_R1_H2_R1_H2_R1_H1_R1.H4 := by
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
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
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
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z397 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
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
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z570 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z578 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z583 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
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
  have Z675 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z684 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z685 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z686 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z687 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z699 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z728 := (m.upC 14 0 [15, 12, 46] (by decide))
  have Z734 := (m.upC 14 0 [15, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z754 := (m.upC 14 1 [15, 12, 46] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z759 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z760 := (m.upC 14 1 [15, 30, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z770 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z798 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z799 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z800 := (m.lowC 15 0 [14, 13, 11, 31, 47] (by decide))
  have Z801 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z803 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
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
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z862 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z887 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z909 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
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
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1003 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1032 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1033 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1069 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1072 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1073 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1075 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1089 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1092 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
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
  have Z1136 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1141 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1174 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1176 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1182 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1188 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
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
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1230 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1235 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1237 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1239 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1244 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1248 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1249 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1258 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1284 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1295 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1296 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1319 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1324 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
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
  have Z1390 := (m.upC 26 1 [18, 10] (by decide))
  have Z1391 := (m.upC 26 1 [18, 58] (by decide))
  have Z1392 := (m.upC 26 1 [10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [27, 24, 30, 18, 10, 58] (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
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
  have Z1447 := (m.sepC 28 (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1477 := (m.upC 28 1 [29, 30, 60] (by decide))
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
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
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
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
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
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1621 := (m.upC 31 0 [29, 23, 63] (by decide))
  have Z1622 := (m.upC 31 0 [29, 15, 63] (by decide))
  have Z1626 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
  have Z1881 := (m.upC 36 0 [38, 4] (by decide))
  have Z1882 := (m.upC 36 0 [32, 44] (by decide))
  have Z1885 := (m.upC 36 0 [44, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1896 := (m.upC 36 1 [38, 52] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1960 := (m.upC 38 0 [39, 36, 46] (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1986 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2032 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2036 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2037 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2129 := (m.upC 41 0 [43, 45, 57] (by decide))
  have Z2130 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2175 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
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
  have Z2245 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2246 := (m.lowC 43 0 [42, 41, 47, 59, 11] (by decide))
  have Z2248 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2249 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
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
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2350 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2355 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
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
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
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
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2578 := (m.upC 49 1 [51, 53, 57] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2581 := (m.upC 49 1 [51, 57, 33] (by decide))
  have Z2582 := (m.upC 49 1 [51, 57, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2584 := (m.upC 49 1 [53, 57, 33] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2587 := (m.upC 49 1 [57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2708 := (m.upC 52 0 [53, 60, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2734 := (m.upC 52 1 [53, 60, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2746 := (m.upC 52 1 [60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2873 := (m.upC 55 0 [53, 63, 39] (by decide))
  have Z2874 := (m.upC 55 0 [53, 63, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2879 := (m.upC 55 0 [63, 39, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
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
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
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
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3240 := (m.upC 62 1 [63, 60, 46] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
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
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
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
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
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
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3991 := (m.poolC true [7, 21] [32] 0 0 (by decide))
  have Z4269 := (m.poolC true [19, 31] [4] 0 0 (by decide))
  have Z4271 := (m.poolC true [19, 31] [32] 0 0 (by decide))
  have Z4301 := (m.poolC true [19, 59] [4] 0 0 (by decide))
  have Z4303 := (m.poolC true [19, 59] [32] 0 0 (by decide))
  have Z4621 := (m.poolC true [42, 47] [4] 0 0 (by decide))
  have Z4657 := (m.poolC true [47, 55] [4] 0 0 (by decide))
  have Z4659 := (m.poolC true [47, 55] [32] 0 0 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 49] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 28] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 28, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 49] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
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
  have Z5484 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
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
  have Z5757 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [24] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [24] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [58] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 23] [58] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 29] [24] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 34] [24] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 39] [24] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 39] [58] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 45] [24] 1 0 (by decide))
  have Z6018 := (m.poolC false [3, 53] [24] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 54] [24] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 54] [58] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 63] [24] 1 0 (by decide))
  have Z6038 := (m.poolC false [5, 12] [24] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [24] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 23] [24] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 29] [24] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 39] [24] 1 0 (by decide))
  have Z6071 := (m.poolC false [5, 39] [58] 0 0 (by decide))
  have Z6072 := (m.poolC false [5, 39] [58] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 45] [24] 1 0 (by decide))
  have Z6090 := (m.poolC false [5, 53] [24] 1 0 (by decide))
  have Z6093 := (m.poolC false [5, 54] [24] 0 0 (by decide))
  have Z6094 := (m.poolC false [5, 54] [24] 1 0 (by decide))
  have Z6095 := (m.poolC false [5, 54] [58] 0 0 (by decide))
  have Z6096 := (m.poolC false [5, 54] [58] 0 1 (by decide))
  have Z6258 := (m.poolC false [12, 34] [24] 1 0 (by decide))
  have Z6260 := (m.poolC false [12, 34] [58] 0 1 (by decide))
  have Z6284 := (m.poolC false [12, 53] [58] 0 1 (by decide))
  have Z6286 := (m.poolC false [12, 54] [24] 1 0 (by decide))
  have Z6288 := (m.poolC false [12, 54] [58] 0 1 (by decide))
  have Z6296 := (m.poolC false [15, 17] [58] 0 1 (by decide))
  have Z6304 := (m.poolC false [15, 23] [58] 0 1 (by decide))
  have Z6306 := (m.poolC false [15, 29] [24] 1 0 (by decide))
  have Z6314 := (m.poolC false [15, 34] [24] 1 0 (by decide))
  have Z6318 := (m.poolC false [15, 39] [24] 1 0 (by decide))
  have Z6320 := (m.poolC false [15, 39] [58] 0 1 (by decide))
  have Z6338 := (m.poolC false [15, 53] [24] 1 0 (by decide))
  have Z6342 := (m.poolC false [15, 54] [24] 1 0 (by decide))
  have Z6344 := (m.poolC false [15, 54] [58] 0 1 (by decide))
  have Z6354 := (m.poolC false [17, 23] [24] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 29] [24] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [24] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 39] [24] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 45] [58] 0 1 (by decide))
  have Z6390 := (m.poolC false [17, 53] [24] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 54] [24] 1 0 (by decide))
  have Z6396 := (m.poolC false [17, 54] [58] 0 1 (by decide))
  have Z6398 := (m.poolC false [17, 63] [24] 1 0 (by decide))
  have Z6458 := (m.poolC false [23, 34] [24] 1 0 (by decide))
  have Z6462 := (m.poolC false [23, 39] [24] 1 0 (by decide))
  have Z6464 := (m.poolC false [23, 39] [58] 0 1 (by decide))
  have Z6473 := (m.poolC false [23, 46] [24] 0 0 (by decide))
  have Z6475 := (m.poolC false [23, 46] [58] 0 0 (by decide))
  have Z6482 := (m.poolC false [23, 53] [24] 1 0 (by decide))
  have Z6486 := (m.poolC false [23, 54] [24] 1 0 (by decide))
  have Z6488 := (m.poolC false [23, 54] [58] 0 1 (by decide))
  have Z6510 := (m.poolC false [29, 45] [24] 1 0 (by decide))
  have Z6522 := (m.poolC false [29, 53] [24] 1 0 (by decide))
  have Z6526 := (m.poolC false [29, 54] [24] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 39] [58] 0 1 (by decide))
  have Z6582 := (m.poolC false [34, 46] [24] 1 0 (by decide))
  have Z6584 := (m.poolC false [34, 46] [58] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 53] [24] 1 0 (by decide))
  have Z6592 := (m.poolC false [34, 53] [58] 0 1 (by decide))
  have Z6594 := (m.poolC false [34, 54] [24] 1 0 (by decide))
  have Z6596 := (m.poolC false [34, 54] [58] 0 1 (by decide))
  have Z6612 := (m.poolC false [39, 46] [58] 0 1 (by decide))
  have Z6617 := (m.poolC false [39, 53] [24] 0 0 (by decide))
  have Z6618 := (m.poolC false [39, 53] [24] 1 0 (by decide))
  have Z6619 := (m.poolC false [39, 53] [58] 0 0 (by decide))
  have Z6620 := (m.poolC false [39, 53] [58] 0 1 (by decide))
  have Z6622 := (m.poolC false [39, 54] [24] 1 0 (by decide))
  have Z6624 := (m.poolC false [39, 54] [58] 0 1 (by decide))
  have Z6625 := (m.poolC false [39, 63] [24] 0 0 (by decide))
  have Z6626 := (m.poolC false [39, 63] [24] 1 0 (by decide))
  have Z6627 := (m.poolC false [39, 63] [58] 0 0 (by decide))
  have Z6666 := (m.poolC false [45, 54] [24] 1 0 (by decide))
  have Z6682 := (m.poolC false [46, 54] [24] 1 0 (by decide))
  have Z6702 := (m.poolC false [53, 54] [24] 1 0 (by decide))
  have Z6710 := (m.poolC false [54, 63] [24] 1 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 45] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 12, 53] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 54] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 45] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 54] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 45] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 45] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 45, 46] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 45, 53] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 45, 54] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 45, 63] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 46, 53] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 46, 54] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 46, 63] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 29] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 12, 53] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 63] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 46] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 29, 34] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 54] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 45, 46] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 45, 54] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 45, 63] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 46, 53] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 46, 54] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 46, 63] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 53, 54] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 54, 63] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 54] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [12, 17, 39] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [12, 17, 53] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [12, 17, 54] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 23, 34] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 23, 45] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [12, 23, 54] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [12, 29, 34] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 29, 45] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [12, 29, 54] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [12, 34, 46] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 34, 53] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [12, 34, 54] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [12, 39, 45] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [12, 39, 53] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 39, 54] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [12, 39, 63] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [12, 45, 54] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [12, 46, 53] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [12, 53, 54] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [12, 53, 63] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 45] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 46] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 54] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 29, 34] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 29, 54] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 34, 45] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 34, 53] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 34, 54] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 45, 53] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 45, 54] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 46, 53] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 46, 54] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 46, 63] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 53, 54] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 54, 63] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 46] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 29, 34] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 29, 54] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 45] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 46] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 63] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 39, 46] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 45, 46] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 45, 54] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 45, 63] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 46, 53] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 46, 54] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 46, 63] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 53, 54] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 54, 63] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 29, 54] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 45] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 45, 46] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 45, 53] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 45, 54] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 46, 53] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 46, 54] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [29, 34, 39] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [29, 34, 46] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 53] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [29, 34, 54] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [29, 34, 63] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [29, 39, 54] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [29, 45, 54] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [29, 46, 54] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 53, 54] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [29, 54, 63] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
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
  have Z7794 := (m.poolC false [34, 53, 54] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 54, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 45, 46] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [39, 45, 53] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [39, 45, 54] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 45, 63] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [39, 46, 53] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 46, 54] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 46, 63] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [45, 46, 53] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [45, 46, 54] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [45, 46, 63] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [45, 53, 54] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [46, 53, 54] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [46, 54, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  intro h8 h10 h36 h38 h44 h55 h71 h74 h85 h98 h102 h108 h116 h119
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u10 := posOk (f:=f) (i:=10) ((cell (p:=z) (x:=9) (s:=0) (by decide) (by decide)).mpr h10)
  have u36 := negOk (f:=f) (i:=36) (fun eq => h36 ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u71 := posOk (f:=f) (i:=71) ((cell (p:=z) (x:=6) (s:=1) (by decide) (by decide)).mpr h71)
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := posOk (f:=f) (i:=85) ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mpr h85)
  have u98 := posOk (f:=f) (i:=98) ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mpr h98)
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u119 := negOk (f:=f) (i:=119) (fun eq => h119 ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := (R u71 Z300 71)
  have u21 := (R u85 Z1042 85)
  have u27 := Z1360
  have u91 := Z1361
  have u37 := Z1871
  have u101 := Z1872
  have u52 := (R u116 Z2647 116)
  have u57 := Z2912
  have u121 := Z2913
  have u69 := (R u101 (R u71 (R u65 Z233 65) 71) 101)
  have u97 := (R u101 (R u98 (R u65 Z1692 65) 98) 101)
  have good : Claims4 f s22968 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3881,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R u91 Z973 91),Z5749,(R u91 Z973 91),(R u91 Z973 91)⟩,⟨(R u98 (R Z1762 u97 97) 98),(R (R Z7432 u55 55) u119 119),(R u98 (R Z1762 u97 97) 98),(R u98 (R Z1762 u97 97) 98)⟩,(R Z2805 u102 102)⟩,⟨⟨(R Z272 u38 38),(R (R Z4866 u8 8) u36 36),(R Z272 u38 38),(R Z272 u38 38)⟩,⟨Z1140,Z6296,Z1140,Z1140⟩,⟨(R u98 Z2148 98),Z7675,(R u98 Z2148 98),(R u98 Z2148 98)⟩,(R u121 Z3144 121)⟩,⟨⟨(R u44 (R u10 Z578 10) 44),Z5033,(R u44 (R u10 Z578 10) 44),(R u44 (R u10 Z578 10) 44)⟩,⟨(R u91 Z1385 91),Z6790,(R u91 Z1385 91),(R u91 Z1385 91)⟩,Z2382,Z3291⟩,⟨⟨Z754,Z5364,Z754,Z754⟩,⟨Z1536,Z6974,Z1536,Z1536⟩,(R u116 Z2578 116),Z3591⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z4738 u8 8),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1029,Z5799,Z1029,Z1029⟩,⟨(R u98 Z1857 98),(R (R Z7477 u55 55) u119 119),(R u98 Z1857 98),(R u98 Z1857 98)⟩,(R u121 Z2931 121)⟩,⟨⟨(R u71 (R Z350 u69 69) 71),(R Z4911 u36 36),(R u71 (R Z350 u69 69) 71),(R u71 (R Z350 u69 69) 71)⟩,⟨Z1208,(R (R Z6396 u55 55) u119 119),Z1208,Z1208⟩,⟨(R u44 Z2229 44),(R (R Z7732 u55 55) u119 119),(R u44 Z2229 44),(R u44 Z2229 44)⟩,Z3192⟩,⟨⟨Z660,Z5084,Z660,Z660⟩,⟨(R u91 Z1423 91),Z6848,(R u91 Z1423 91),(R u91 Z1423 91)⟩,Z2434,Z3311⟩,⟨⟨(R Z801 u8 8),Z5416,(R Z801 u8 8),(R Z801 u8 8)⟩,⟨Z1553,(R (R Z7014 u55 55) u119 119),Z1553,Z1553⟩,(R u116 Z2676 116),Z3647⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R Z4765 u8 8),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R u85 (R Z1091 u69 69) 85),Z5872,(R u85 (R Z1091 u69 69) 85),(R u85 (R Z1091 u69 69) 85)⟩,⟨(R u101 Z1985 101),(R (R Z7520 u55 55) u119 119),(R u101 Z1985 101),(R u101 Z1985 101)⟩,(R u57 Z2953 57)⟩,⟨⟨Z397,Z4953,Z397,Z397⟩,⟨Z1242,Z6590,Z1242,Z1242⟩,⟨(R u37 Z2291 37),Z7805,(R u37 Z2291 37),(R u37 Z2291 37)⟩,Z3209⟩,⟨⟨Z681,Z5142,Z681,Z681⟩,⟨(R u85 Z1482 85),(R (R Z6876 u55 55) u119 119),(R u85 Z1482 85),(R u85 Z1482 85)⟩,Z2450,Z3376⟩,⟨⟨Z819,Z5478,Z819,Z819⟩,⟨(R u91 Z1597 91),(R (R Z7318 u55 55) u119 119),(R u91 Z1597 91),(R u91 Z1597 91)⟩,(R u116 Z2695 116),Z3746⟩⟩,⟨⟨⟨Z175,(R (R Z4828 u8 8) u36 36),Z175,Z175⟩,⟨(R u85 Z1123 85),Z6054,(R u85 Z1123 85),(R u85 Z1123 85)⟩,⟨Z2057,Z7558,Z2057,Z2057⟩,(R u121 (R u91 Z3041 91) 121)⟩,⟨⟨(R u10 Z485 10),Z5003,(R u10 Z485 10),(R u10 Z485 10)⟩,⟨Z1329,(R (R Z6702 u55 55) u119 119),Z1329,Z1329⟩,(R Z2354 u38 38),Z3268⟩,⟨⟨Z707,Z5264,Z707,Z707⟩,⟨Z1512,Z6938,Z1512,Z1512⟩,(R Z2482 u108 108),Z3475⟩,⟨⟨Z901,Z5634,Z901,Z901⟩,⟨Z1648,Z7376,Z1648,Z1648⟩,Z2762,Z3830⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z4269,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z992,(R Z5757 u36 36),Z992,Z992⟩,⟨(R Z1788 u36 36),Z7455,(R Z1788 u36 36),(R Z1788 u36 36)⟩,Z2875⟩,⟨⟨(R (R Z296 u69 69) u102 102),(R Z4885 u8 8),(R (R Z296 u69 69) u102 102),(R (R Z296 u69 69) u102 102)⟩,⟨(R (R Z1170 u21 21) u55 55),Z6318,(R (R Z1170 u21 21) u55 55),(R (R Z1170 u21 21) u55 55)⟩,⟨(R u44 Z2175 44),(R (R Z7685 u55 55) u119 119),(R u44 Z2175 44),(R u44 Z2175 44)⟩,Z3158⟩,⟨⟨Z608,Z5038,Z608,Z608⟩,⟨(R u91 Z1391 91),Z6798,(R u91 Z1391 91),(R u91 Z1391 91)⟩,Z2401,Z3295⟩,⟨⟨Z760,Z5371,Z760,Z760⟩,⟨Z1541,(R (R Z6980 u55 55) u119 119),Z1541,Z1541⟩,(R u116 Z2582 116),Z3599⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z4742 u8 8),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u116 Z1033 116),Z5822,(R u116 Z1033 116),(R u116 Z1033 116)⟩,⟨(R u37 Z1881 37),(R (R Z7486 u55 55) u119 119),(R u37 Z1881 37),(R u37 Z1881 37)⟩,(R u121 Z2936 121)⟩,⟨⟨(R u71 Z382 71),Z4917,(R u71 Z382 71),(R u71 Z382 71)⟩,⟨Z1216,Z6464,Z1216,Z1216⟩,⟨(R u44 Z2236 44),(R (R Z7774 u55 55) u119 119),(R u44 Z2236 44),(R u44 Z2236 44)⟩,Z3197⟩,⟨⟨(R Z669 u69 69),Z5090,(R Z669 u69 69),(R Z669 u69 69)⟩,⟨(R u91 Z1427 91),(R (R Z6854 u55 55) u119 119),(R u91 Z1427 91),(R u91 Z1427 91)⟩,Z2438,Z3316⟩,⟨⟨Z806,(R Z5433 u36 36),Z806,Z806⟩,⟨(R u27 Z1564 27),(R (R Z7025 u55 55) u119 119),(R u27 Z1564 27),(R u27 Z1564 27)⟩,(R u116 Z2680 116),Z3666⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R Z4786 u8 8),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z1095,Z5984,Z1095,Z1095⟩,⟨(R u101 (R u71 Z1997 71) 101),Z7536,(R u101 (R u71 Z1997 71) 101),(R u101 (R u71 Z1997 71) 101)⟩,(R u121 Z2978 121)⟩,⟨⟨(R u1 Z417 1),Z4957,(R u1 Z417 1),(R u1 Z417 1)⟩,⟨Z1250,Z6612,Z1250,Z1250⟩,⟨(R u101 Z2311 101),(R (R Z7810 u55 55) u119 119),(R u101 Z2311 101),(R u101 Z2311 101)⟩,Z3234⟩,⟨⟨Z685,(R Z5155 u36 36),Z685,Z685⟩,⟨Z1500,Z6917,Z1500,Z1500⟩,(R u44 Z2454 44),Z3415⟩,⟨⟨Z823,Z5491,Z823,Z823⟩,⟨Z1621,(R (R Z7341 u55 55) u119 119),Z1621,Z1621⟩,(R u116 Z2699 116),Z3752⟩⟩,⟨⟨⟨Z188,(R Z4847 u8 8),Z188,Z188⟩,⟨(R u85 Z1127 85),Z6072,(R u85 Z1127 85),(R u85 Z1127 85)⟩,⟨(R Z2061 u102 102),(R (R Z7566 u55 55) u119 119),(R Z2061 u102 102),(R Z2061 u102 102)⟩,(R u116 Z3096 116)⟩,⟨⟨(R u91 Z544 91),Z5011,(R u91 Z544 91),(R u91 Z544 91)⟩,⟨Z1355,Z6720,Z1355,Z1355⟩,Z2359,Z3272⟩,⟨⟨Z717,(R Z5317 u36 36),Z717,Z717⟩,⟨Z1516,(R (R Z6944 u55 55) u119 119),Z1516,Z1516⟩,(R Z2486 u108 108),Z3508⟩,⟨⟨Z909,Z5661,Z909,Z909⟩,⟨Z1652,Z7396,Z1652,Z1652⟩,(R Z2774 u38 38),Z3858⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z4621,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R Z1014 u52 52),(R Z5770 u36 36),(R Z1014 u52 52),(R Z1014 u52 52)⟩,⟨(R Z1814 u97 97),Z7460,(R Z1814 u97 97),(R Z1814 u97 97)⟩,(R u116 Z2898 116)⟩,⟨⟨(R u71 Z332 71),(R Z4901 u8 8),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R u85 (R u71 Z1177 71) 85),(R (R Z6344 u55 55) u119 119),(R u85 (R u71 Z1177 71) 85),(R u85 (R u71 Z1177 71) 85)⟩,⟨Z2214,Z7700,Z2214,Z2214⟩,Z3174⟩,⟨⟨(R (R Z615 u74 74) u108 108),Z5056,(R (R Z615 u74 74) u108 108),(R (R Z615 u74 74) u108 108)⟩,⟨(R u27 Z1396 27),Z6821,(R u27 Z1396 27),(R u27 Z1396 27)⟩,Z2415,Z3302⟩,⟨⟨(R u71 Z768 71),(R Z5379 u36 36),(R u71 Z768 71),(R u71 Z768 71)⟩,⟨Z1545,Z7001,Z1545,Z1545⟩,(R u98 Z2587 98),Z3613⟩⟩,⟨⟨⟨(R u98 (R u65 Z65 65) 98),(R Z4747 u8 8),(R u98 (R u65 Z65 65) 98),(R u98 (R u65 Z65 65) 98)⟩,⟨(R u85 Z1069 85),Z5847,(R u85 Z1069 85),(R u85 Z1069 85)⟩,⟨(R u101 Z1895 101),Z7504,(R u101 Z1895 101),(R u101 Z1895 101)⟩,(R u121 Z2941 121)⟩,⟨⟨(R u71 Z386 71),Z4939,(R u71 Z386 71),(R u71 Z386 71)⟩,⟨(R Z1224 u8 8),(R (R Z6486 u55 55) u119 119),(R Z1224 u8 8),(R Z1224 u8 8)⟩,⟨(R u44 Z2246 44),(R (R Z7785 u55 55) u119 119),(R u44 Z2246 44),(R u44 Z2246 44)⟩,Z3201⟩,⟨⟨Z673,Z5104,Z673,Z673⟩,⟨Z1447,Z6860,Z1447,Z1447⟩,(R u44 Z2442 44),Z3351⟩,⟨⟨Z810,Z5457,Z810,Z810⟩,⟨(R u91 Z1580 91),Z7030,(R u91 Z1580 91),(R u91 Z1580 91)⟩,(R u116 Z2686 116),Z3692⟩⟩,⟨⟨⟨Z141,(R Z4800 u8 8),Z141,Z141⟩,⟨Z1109,Z6000,Z1109,Z1109⟩,⟨(R (R (R Z2033 u8 8) u36 36) u38 38),Z7541,(R (R (R Z2033 u8 8) u36 36) u38 38),(R (R (R Z2033 u8 8) u36 36) u38 38)⟩,(R u121 Z2982 121)⟩,⟨⟨(R u10 Z471 10),Z4964,(R u10 Z471 10),(R u10 Z471 10)⟩,⟨(R u57 (R u27 Z1267 27) 57),Z6620,(R u57 (R u27 Z1267 27) 57),(R u57 (R u27 Z1267 27) 57)⟩,⟨(R u101 Z2320 101),Z7834,(R u101 Z2320 101),(R u101 Z2320 101)⟩,(R Z3259 u119 119)⟩,⟨⟨(R u10 Z689 10),Z5174,(R u10 Z689 10),(R u10 Z689 10)⟩,⟨Z1504,Z6927,Z1504,Z1504⟩,Z2465,Z3441⟩,⟨⟨(R u1 Z840 1),Z5587,(R u1 Z840 1),(R u1 Z840 1)⟩,⟨Z1629,Z7362,Z1629,Z1629⟩,(R u101 Z2734 101),Z3763⟩⟩,⟨⟨⟨Z192,(R Z4856 u8 8),Z192,Z192⟩,⟨(R u85 Z1131 85),(R (R Z6094 u55 55) u119 119),(R u85 Z1131 85),(R u85 Z1131 85)⟩,⟨(R u121 Z2102 121),Z7655,(R u121 Z2102 121),(R u121 Z2102 121)⟩,(R u57 Z3112 57)⟩,⟨⟨(R u91 Z554 91),(R Z5017 u36 36),(R u91 Z554 91),(R u91 Z554 91)⟩,⟨(R u27 Z1377 27),Z6730,(R u27 Z1377 27),(R u27 Z1377 27)⟩,Z2368,Z3276⟩,⟨⟨Z721,Z5349,Z721,Z721⟩,⟨Z1520,Z6951,Z1520,Z1520⟩,(R u121 Z2525 121),Z3547⟩,⟨⟨Z933,(R Z5713 u36 36),Z933,Z933⟩,⟨Z1657,Z7405,Z1657,Z1657⟩,(R Z2779 u38 38),Z3862⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R Z4734 u8 8),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u116 Z1022 116),(R Z5785 u36 36),(R u116 Z1022 116),(R u116 Z1022 116)⟩,⟨(R u116 (R u98 Z1847 98) 116),(R (R Z7466 u55 55) u119 119),(R u116 (R u98 Z1847 98) 116),(R u116 (R u98 Z1847 98) 116)⟩,(R u116 Z2904 116)⟩,⟨⟨(R u71 Z346 71),Z4907,(R u71 Z346 71),(R u71 Z346 71)⟩,⟨(R u85 (R u71 Z1188 71) 85),Z6370,(R u85 (R u71 Z1188 71) 85),(R u85 (R u71 Z1188 71) 85)⟩,⟨(R Z2221 u108 108),(R (R Z7710 u55 55) u119 119),(R Z2221 u108 108),(R Z2221 u108 108)⟩,Z3181⟩,⟨⟨Z643,Z5074,Z643,Z643⟩,⟨(R u27 Z1402 27),Z6830,(R u27 Z1402 27),(R u27 Z1402 27)⟩,Z2430,Z3307⟩,⟨⟨Z781,Z5400,Z781,Z781⟩,⟨Z1549,Z7008,Z1549,Z1549⟩,(R u116 Z2630 116),Z3620⟩⟩,⟨⟨⟨Z88,(R Z4755 u8 8),Z88,Z88⟩,⟨(R u85 Z1075 85),Z5852,(R u85 Z1075 85),(R u85 Z1075 85)⟩,⟨Z1958,(R (R Z7510 u55 55) u119 119),Z1958,Z1958⟩,(R u121 Z2945 121)⟩,⟨⟨Z390,Z4944,Z390,Z390⟩,⟨Z1235,(R (R Z6526 u55 55) u119 119),Z1235,Z1235⟩,⟨(R u37 Z2278 37),Z7790,(R u37 Z2278 37),(R u37 Z2278 37)⟩,Z3205⟩,⟨⟨(R u10 Z677 10),(R Z5117 u36 36),(R u10 Z677 10),(R u10 Z677 10)⟩,⟨(R u85 Z1475 85),Z6871,(R u85 Z1475 85),(R u85 Z1475 85)⟩,(R u44 Z2446 44),Z3359⟩,⟨⟨Z815,Z5463,Z815,Z815⟩,⟨(R u91 Z1590 91),Z7301,(R u91 Z1590 91),(R u91 Z1590 91)⟩,(R u116 Z2690 116),Z3729⟩⟩,⟨⟨⟨(R (R Z164 u8 8) u36 36),(R Z4813 u8 8),(R (R Z164 u8 8) u36 36),(R (R Z164 u8 8) u36 36)⟩,⟨Z1113,(R (R Z6024 u55 55) u119 119),Z1113,Z1113⟩,⟨(R (R (R Z2037 u8 8) u36 36) u38 38),Z7552,(R (R (R Z2037 u8 8) u36 36) u38 38),(R (R (R Z2037 u8 8) u36 36) u38 38)⟩,(R u57 (R u27 Z3015 27) 57)⟩,⟨⟨(R u10 Z480 10),(R Z4981 u36 36),(R u10 Z480 10),(R u10 Z480 10)⟩,⟨(R u121 (R u91 Z1296 91) 121),Z6626,(R u121 (R u91 Z1296 91) 121),(R u121 (R u91 Z1296 91) 121)⟩,⟨Z2345,(R (R Z7846 u55 55) u119 119),Z2345,Z2345⟩,Z3264⟩,⟨⟨Z700,Z5190,Z700,Z700⟩,⟨Z1508,Z6932,Z1508,Z1508⟩,Z2475,Z3469⟩,⟨⟨Z883,Z5606,Z883,Z883⟩,⟨Z1643,Z7371,Z1643,Z1643⟩,Z2753,Z3813⟩⟩,⟨⟨⟨Z247,(R (R Z4861 u8 8) u36 36),Z247,Z247⟩,⟨Z1136,Z6260,Z1136,Z1136⟩,⟨Z2117,Z7662,Z2117,Z2117⟩,(R u121 Z3137 121)⟩,⟨⟨Z565,Z5022,Z565,Z565⟩,⟨(R u91 Z1381 91),Z6773,(R u91 Z1381 91),(R u91 Z1381 91)⟩,(R Z2377 u102 102),Z3281⟩,⟨⟨Z728,Z5356,Z728,Z728⟩,⟨Z1528,(R (R Z6957 u55 55) u119 119),Z1528,Z1528⟩,(R u116 Z2568 116),Z3570⟩,⟨⟨(R u27 Z945 27),Z5736,(R u27 Z945 27),(R u27 Z945 27)⟩,⟨(R u98 Z1752 98),Z7426,(R u98 Z1752 98),(R u98 Z1752 98)⟩,(R Z2800 u102 102),Z3874⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3882,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u91 Z979 91),Z5750,(R u91 Z979 91),(R u91 Z979 91)⟩,⟨(R (R u98 (R Z1763 u97 97) 98) u102 102),Z7435,(R (R u98 (R Z1763 u97 97) 98) u102 102),(R (R u98 (R Z1763 u97 97) 98) u102 102)⟩,Z2859⟩,⟨⟨Z287,(R (R Z4867 u8 8) u36 36),Z287,Z287⟩,⟨Z1141,Z6304,Z1141,Z1141⟩,⟨(R u98 Z2160 98),(R (R Z7676 u55 55) u119 119),(R u98 Z2160 98),(R u98 Z2160 98)⟩,(R u121 Z3149 121)⟩,⟨⟨(R u44 (R u10 Z580 10) 44),Z5035,(R u44 (R u10 Z580 10) 44),(R u44 (R u10 Z580 10) 44)⟩,⟨(R u91 Z1387 91),(R (R Z6791 u55 55) u119 119),(R u91 Z1387 91),(R u91 Z1387 91)⟩,Z2388,Z3292⟩,⟨⟨(R u71 Z755 71),Z5365,(R u71 Z755 71),(R u71 Z755 71)⟩,⟨Z1538,Z6976,Z1538,Z1538⟩,(R u116 (R u98 Z2579 98) 116),Z3593⟩⟩,⟨⟨⟨(R u10 (R u1 Z37 1) 10),(R Z4739 u8 8),(R u10 (R u1 Z37 1) 10),(R u10 (R u1 Z37 1) 10)⟩,⟨(R u116 Z1030 116),Z5817,(R u116 Z1030 116),(R u116 Z1030 116)⟩,⟨(R u116 (R u98 Z1860 98) 116),Z7480,(R u116 (R u98 Z1860 98) 116),(R u116 (R u98 Z1860 98) 116)⟩,(R u121 Z2932 121)⟩,⟨⟨(R u71 (R Z352 u69 69) 71),Z4912,(R u71 (R Z352 u69 69) 71),(R u71 (R Z352 u69 69) 71)⟩,⟨Z1210,Z6398,Z1210,Z1210⟩,⟨(R u44 Z2230 44),Z7770,(R u44 Z2230 44),(R u44 Z2230 44)⟩,Z3193⟩,⟨⟨(R Z665 u69 69),Z5085,(R Z665 u69 69),(R Z665 u69 69)⟩,⟨(R u91 Z1424 91),Z6850,(R u91 Z1424 91),(R u91 Z1424 91)⟩,Z2435,Z3312⟩,⟨⟨(R Z803 u8 8),Z5417,(R Z803 u8 8),(R Z803 u8 8)⟩,⟨(R u27 Z1554 27),Z7015,(R u27 Z1554 27),(R u27 Z1554 27)⟩,(R u116 Z2677 116),Z3651⟩⟩,⟨⟨⟨(R u65 Z116 65),(R Z4766 u8 8),(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R u85 (R Z1092 u69 69) 85),Z5954,(R u85 (R Z1092 u69 69) 85),(R u85 (R Z1092 u69 69) 85)⟩,⟨(R u101 Z1986 101),Z7531,(R u101 Z1986 101),(R u101 Z1986 101)⟩,(R u121 Z2973 121)⟩,⟨⟨Z405,Z4954,Z405,Z405⟩,⟨Z1244,Z6592,Z1244,Z1244⟩,⟨(R u101 Z2304 101),(R (R Z7806 u55 55) u119 119),(R u101 Z2304 101),(R u101 Z2304 101)⟩,Z3210⟩,⟨⟨(R u10 Z682 10),Z5144,(R u10 Z682 10),(R u10 Z682 10)⟩,⟨(R u85 Z1487 85),Z6877,(R u85 Z1487 85),(R u85 Z1487 85)⟩,Z2451,Z3378⟩,⟨⟨Z820,Z5484,Z820,Z820⟩,⟨(R u91 Z1598 91),Z7334,(R u91 Z1598 91),(R u91 Z1598 91)⟩,(R u116 Z2696 116),Z3747⟩⟩,⟨⟨⟨Z179,(R Z4836 u8 8),Z179,Z179⟩,⟨(R u85 Z1124 85),Z6058,(R u85 Z1124 85),(R u85 Z1124 85)⟩,⟨(R Z2058 u102 102),(R (R Z7559 u55 55) u119 119),(R Z2058 u102 102),(R Z2058 u102 102)⟩,Z3052⟩,⟨⟨Z512,Z5005,Z512,Z512⟩,⟨Z1344,(R (R Z6710 u55 55) u119 119),Z1344,Z1344⟩,(R Z2355 u38 38),Z3269⟩,⟨⟨Z711,Z5314,Z711,Z711⟩,⟨Z1513,Z6940,Z1513,Z1513⟩,(R Z2483 u108 108),Z3489⟩,⟨⟨Z904,Z5635,Z904,Z904⟩,⟨Z1649,(R (R Z7386 u55 55) u119 119),Z1649,Z1649⟩,Z2764,Z3835⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z4271,(R u1 Z10 1),(R u1 Z10 1)⟩,⟨Z995,(R Z5761 u36 36),Z995,Z995⟩,⟨Z1811,Z7456,Z1811,Z1811⟩,Z2879⟩,⟨⟨(R (R Z297 u69 69) u102 102),(R Z4898 u8 8),(R (R Z297 u69 69) u102 102),(R (R Z297 u69 69) u102 102)⟩,⟨(R (R (R Z1174 u7 7) u21 21) u55 55),Z6320,(R (R (R Z1174 u7 7) u21 21) u55 55),(R (R (R Z1174 u7 7) u21 21) u55 55)⟩,⟨(R u44 Z2179 44),(R (R Z7687 u55 55) u119 119),(R u44 Z2179 44),(R u44 Z2179 44)⟩,Z3166⟩,⟨⟨(R Z612 u74 74),Z5039,(R Z612 u74 74),(R Z612 u74 74)⟩,⟨(R u91 Z1392 91),Z6801,(R u91 Z1392 91),(R u91 Z1392 91)⟩,Z2404,Z3297⟩,⟨⟨(R u71 Z761 71),Z5372,(R u71 Z761 71),(R u71 Z761 71)⟩,⟨Z1542,Z6983,Z1542,Z1542⟩,(R u116 (R u98 Z2583 98) 116),Z3602⟩⟩,⟨⟨⟨(R u10 (R u1 Z43 1) 10),(R Z4743 u8 8),(R u10 (R u1 Z43 1) 10),(R u10 (R u1 Z43 1) 10)⟩,⟨(R u116 Z1034 116),Z5833,(R u116 Z1034 116),(R u116 Z1034 116)⟩,⟨(R u37 Z1882 37),(R (R Z7488 u55 55) u119 119),(R u37 Z1882 37),(R u37 Z1882 37)⟩,(R u121 Z2937 121)⟩,⟨⟨(R u71 Z383 71),Z4918,(R u71 Z383 71),(R u71 Z383 71)⟩,⟨Z1219,Z6473,Z1219,Z1219⟩,⟨(R u44 Z2239 44),Z7775,(R u44 Z2239 44),(R u44 Z2239 44)⟩,Z3198⟩,⟨⟨(R Z670 u69 69),Z5091,(R Z670 u69 69),(R Z670 u69 69)⟩,⟨(R u91 Z1428 91),Z6855,(R u91 Z1428 91),(R u91 Z1428 91)⟩,Z2439,Z3317⟩,⟨⟨Z807,Z5441,Z807,Z807⟩,⟨(R u27 Z1565 27),Z7026,(R u27 Z1565 27),(R u27 Z1565 27)⟩,(R u116 Z2683 116),Z3689⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R Z4788 u8 8),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z1106,Z5986,Z1106,Z1106⟩,⟨(R u101 (R u71 Z1999 71) 101),(R (R Z7537 u55 55) u119 119),(R u101 (R u71 Z1999 71) 101),(R u101 (R u71 Z1999 71) 101)⟩,(R u121 Z2979 121)⟩,⟨⟨(R u65 Z443 65),Z4958,(R u65 Z443 65),(R u65 Z443 65)⟩,⟨Z1251,Z6617,Z1251,Z1251⟩,⟨(R u101 Z2313 101),Z7811,(R u101 Z2313 101),(R u101 Z2313 101)⟩,Z3240⟩,⟨⟨Z686,Z5158,Z686,Z686⟩,⟨Z1501,Z6921,Z1501,Z1501⟩,Z2455,Z3417⟩,⟨⟨Z826,Z5506,Z826,Z826⟩,⟨Z1622,Z7344,Z1622,Z1622⟩,Z2700,Z3753⟩⟩,⟨⟨⟨Z189,(R Z4852 u8 8),Z189,Z189⟩,⟨(R u85 Z1128 85),Z6078,(R u85 Z1128 85),(R u85 Z1128 85)⟩,⟨(R u121 Z2093 121),Z7640,(R u121 Z2093 121),(R u121 Z2093 121)⟩,(R Z3101 u108 108)⟩,⟨⟨(R u91 Z546 91),(R Z5012 u36 36),(R u91 Z546 91),(R u91 Z546 91)⟩,⟨(R Z1356 u74 74),Z6722,(R Z1356 u74 74),(R Z1356 u74 74)⟩,Z2362,Z3273⟩,⟨⟨(R Z718 u74 74),Z5340,(R Z718 u74 74),(R Z718 u74 74)⟩,⟨Z1517,Z6947,Z1517,Z1517⟩,(R Z2487 u108 108),Z3539⟩,⟨⟨Z930,(R Z5668 u36 36),Z930,Z930⟩,⟨Z1653,Z7399,Z1653,Z1653⟩,(R Z2776 u38 38),Z3859⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4657,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1016,(R Z5771 u36 36),Z1016,Z1016⟩,⟨(R Z1815 u97 97),Z7462,(R Z1815 u97 97),(R Z1815 u97 97)⟩,Z2900⟩,⟨⟨(R u71 Z334 71),(R Z4902 u8 8),(R u71 Z334 71),(R u71 Z334 71)⟩,⟨(R u71 Z1180 71),Z6354,(R u71 Z1180 71),(R u71 Z1180 71)⟩,⟨(R Z2217 u108 108),Z7702,(R Z2217 u108 108),(R Z2217 u108 108)⟩,Z3175⟩,⟨⟨(R (R Z617 u74 74) u108 108),Z5065,(R (R Z617 u74 74) u108 108),(R (R Z617 u74 74) u108 108)⟩,⟨(R u27 Z1398 27),Z6823,(R u27 Z1398 27),(R u27 Z1398 27)⟩,Z2420,Z3303⟩,⟨⟨(R u71 Z770 71),(R Z5380 u36 36),(R u71 Z770 71),(R u71 Z770 71)⟩,⟨Z1546,Z7004,Z1546,Z1546⟩,Z2594,Z3614⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z4748 u8 8),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u85 Z1070 85),Z5849,(R u85 Z1070 85),(R u85 Z1070 85)⟩,⟨(R u101 Z1896 101),Z7506,(R u101 Z1896 101),(R u101 Z1896 101)⟩,(R u121 Z2942 121)⟩,⟨⟨(R u71 Z387 71),Z4940,(R u71 Z387 71),(R u71 Z387 71)⟩,⟨(R Z1225 u8 8),(R (R Z6488 u55 55) u119 119),(R Z1225 u8 8),(R Z1225 u8 8)⟩,⟨(R u44 (R Z2248 u36 36) 44),Z7786,(R u44 (R Z2248 u36 36) 44),(R u44 (R Z2248 u36 36) 44)⟩,Z3202⟩,⟨⟨Z674,Z5111,Z674,Z674⟩,⟨(R Z1469 u21 21),(R (R Z6861 u55 55) u119 119),(R Z1469 u21 21),(R Z1469 u21 21)⟩,Z2443,Z3352⟩,⟨⟨Z812,Z5460,Z812,Z812⟩,⟨(R u91 Z1584 91),(R (R Z7034 u55 55) u119 119),(R u91 Z1584 91),(R u91 Z1584 91)⟩,(R u116 Z2687 116),Z3694⟩⟩,⟨⟨⟨Z149,(R Z4801 u8 8),Z149,Z149⟩,⟨Z1110,Z6006,Z1110,Z1110⟩,⟨(R (R (R Z2034 u8 8) u36 36) u38 38),Z7543,(R (R (R Z2034 u8 8) u36 36) u38 38),(R (R (R Z2034 u8 8) u36 36) u38 38)⟩,(R u57 (R u27 Z3003 27) 57)⟩,⟨⟨(R u10 Z472 10),(R Z4969 u36 36),(R u10 Z472 10),(R u10 Z472 10)⟩,⟨(R u121 (R u91 Z1284 91) 121),(R (R Z6622 u55 55) u119 119),(R u121 (R u91 Z1284 91) 121),(R u121 (R u91 Z1284 91) 121)⟩,⟨(R u101 Z2322 101),(R (R Z7835 u55 55) u119 119),(R u101 Z2322 101),(R u101 Z2322 101)⟩,Z3260⟩,⟨⟨(R u10 Z690 10),Z5175,(R u10 Z690 10),(R u10 Z690 10)⟩,⟨Z1505,Z6929,Z1505,Z1505⟩,Z2469,Z3443⟩,⟨⟨(R u85 (R u65 Z862 65) 85),(R Z5588 u36 36),(R u85 (R u65 Z862 65) 85),(R u85 (R u65 Z862 65) 85)⟩,⟨Z1640,Z7365,Z1640,Z1640⟩,(R u101 (R u85 Z2736 85) 101),Z3789⟩⟩,⟨⟨⟨Z193,(R Z4857 u8 8),Z193,Z193⟩,⟨Z1132,(R (R Z6095 u55 55) u119 119),Z1132,Z1132⟩,⟨(R u121 Z2106 121),Z7657,(R u121 Z2106 121),(R u121 Z2106 121)⟩,(R u57 Z3118 57)⟩,⟨⟨(R u91 Z557 91),(R Z5018 u36 36),(R u91 Z557 91),(R u91 Z557 91)⟩,⟨(R u91 Z1378 91),Z6765,(R u91 Z1378 91),(R u91 Z1378 91)⟩,Z2371,Z3277⟩,⟨⟨(R Z722 u74 74),Z5350,(R Z722 u74 74),(R Z722 u74 74)⟩,⟨Z1524,Z6953,Z1524,Z1524⟩,(R u121 Z2532 121),Z3550⟩,⟨⟨Z934,Z5725,Z934,Z934⟩,⟨Z1658,Z7406,Z1658,Z1658⟩,Z2781,Z3866⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R Z4735 u8 8),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u116 Z1025 116),Z5789,(R u116 Z1025 116),(R u116 Z1025 116)⟩,⟨(R u98 Z1848 98),Z7467,(R u98 Z1848 98),(R u98 Z1848 98)⟩,(R Z2909 u119 119)⟩,⟨⟨(R u71 (R Z347 u69 69) 71),Z4908,(R u71 (R Z347 u69 69) 71),(R u71 (R Z347 u69 69) 71)⟩,⟨Z1201,Z6380,Z1201,Z1201⟩,⟨(R u44 Z2224 44),(R (R Z7721 u55 55) u119 119),(R u44 Z2224 44),(R u44 Z2224 44)⟩,Z3183⟩,⟨⟨Z647,Z5075,Z647,Z647⟩,⟨(R u27 Z1403 27),Z6833,(R u27 Z1403 27),(R u27 Z1403 27)⟩,Z2431,Z3308⟩,⟨⟨(R Z798 u8 8),Z5401,(R Z798 u8 8),(R Z798 u8 8)⟩,⟨Z1550,Z7010,Z1550,Z1550⟩,(R Z2646 u119 119),Z3642⟩⟩,⟨⟨⟨(R u1 Z90 1),(R Z4756 u8 8),(R u1 Z90 1),(R u1 Z90 1)⟩,⟨(R u85 Z1077 85),Z5869,(R u85 Z1077 85),(R u85 Z1077 85)⟩,⟨(R u37 Z1959 37),Z7513,(R u37 Z1959 37),(R u37 Z1959 37)⟩,(R u57 Z2947 57)⟩,⟨⟨Z391,Z4945,Z391,Z391⟩,⟨Z1237,Z6572,Z1237,Z1237⟩,⟨(R u37 Z2281 37),(R (R Z7794 u55 55) u119 119),(R u37 Z2281 37),(R u37 Z2281 37)⟩,Z3206⟩,⟨⟨(R u10 Z678 10),Z5127,(R u10 Z678 10),(R u10 Z678 10)⟩,⟨Z1476,(R (R Z6872 u55 55) u119 119),Z1476,Z1476⟩,(R u44 Z2447 44),Z3372⟩,⟨⟨Z816,(R Z5469 u36 36),Z816,Z816⟩,⟨(R u91 Z1591 91),(R (R Z7305 u55 55) u119 119),(R u91 Z1591 91),(R u91 Z1591 91)⟩,(R u116 Z2691 116),Z3742⟩⟩,⟨⟨⟨(R Z165 u36 36),(R Z4814 u8 8),(R Z165 u36 36),(R Z165 u36 36)⟩,⟨Z1114,Z6026,Z1114,Z1114⟩,⟨Z2054,Z7554,Z2054,Z2054⟩,(R u121 (R u91 Z3029 91) 121)⟩,⟨⟨(R u10 Z481 10),Z4983,(R u10 Z481 10),(R u10 Z481 10)⟩,⟨Z1307,Z6627,Z1307,Z1307⟩,⟨(R Z2350 u38 38),(R (R Z7848 u55 55) u119 119),(R Z2350 u38 38),(R Z2350 u38 38)⟩,Z3265⟩,⟨⟨Z701,Z5191,Z701,Z701⟩,⟨Z1509,Z6934,Z1509,Z1509⟩,Z2476,Z3470⟩,⟨⟨Z887,(R Z5613 u36 36),Z887,Z887⟩,⟨Z1645,Z7372,Z1645,Z1645⟩,Z2754,Z3814⟩⟩,⟨⟨⟨(R (R Z269 u8 8) u38 38),(R (R Z4863 u8 8) u36 36),(R (R Z269 u8 8) u38 38),(R (R Z269 u8 8) u38 38)⟩,⟨Z1137,Z6284,Z1137,Z1137⟩,⟨(R u10 Z2124 10),Z7664,(R u10 Z2124 10),(R u10 Z2124 10)⟩,(R u121 Z3138 121)⟩,⟨⟨(R u44 (R u10 Z569 10) 44),Z5026,(R u44 (R u10 Z569 10) 44),(R u44 (R u10 Z569 10) 44)⟩,⟨(R u91 Z1382 91),Z6776,(R u91 Z1382 91),(R u91 Z1382 91)⟩,(R Z2379 u102 102),Z3282⟩,⟨⟨Z734,Z5360,Z734,Z734⟩,⟨Z1533,Z6958,Z1533,Z1533⟩,(R u116 (R u98 Z2570 98) 116),Z3572⟩,⟨⟨(R u27 Z954 27),Z5737,(R u27 Z954 27),(R u27 Z954 27)⟩,⟨(R (R u98 (R Z1759 u97 97) 98) u102 102),Z7428,(R (R u98 (R Z1759 u97 97) 98) u102 102),(R (R u98 (R Z1759 u97 97) 98) u102 102)⟩,(R Z2802 u102 102),Z3875⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3886,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u91 Z980 91),Z5751,(R u91 Z980 91),(R u91 Z980 91)⟩,⟨Z1765,(R (R Z7442 u55 55) u119 119),Z1765,Z1765⟩,Z2873⟩,⟨⟨Z290,(R Z4873 u8 8),Z290,Z290⟩,⟨Z1147,Z6306,Z1147,Z1147⟩,⟨(R (R Z2166 u74 74) u108 108),Z7679,(R (R Z2166 u74 74) u108 108),(R (R Z2166 u74 74) u108 108)⟩,(R u121 Z3150 121)⟩,⟨⟨(R u44 Z583 44),Z5036,(R u44 Z583 44),(R u44 Z583 44)⟩,⟨(R u91 Z1388 91),Z6792,(R u91 Z1388 91),(R u91 Z1388 91)⟩,Z2389,Z3293⟩,⟨⟨(R u71 Z758 71),Z5366,(R u71 Z758 71),(R u71 Z758 71)⟩,⟨Z1539,Z6977,Z1539,Z1539⟩,(R u116 Z2580 116),Z3595⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z4740 u8 8),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u116 Z1031 116),Z5819,(R u116 Z1031 116),(R u116 Z1031 116)⟩,⟨(R u37 Z1879 37),(R (R Z7481 u55 55) u119 119),(R u37 Z1879 37),(R u37 Z1879 37)⟩,(R u121 Z2933 121)⟩,⟨⟨(R u71 Z380 71),Z4913,(R u71 Z380 71),(R u71 Z380 71)⟩,⟨Z1212,Z6458,Z1212,Z1212⟩,⟨(R u44 Z2233 44),Z7771,(R u44 Z2233 44),(R u44 Z2233 44)⟩,Z3194⟩,⟨⟨(R Z666 u69 69),Z5086,(R Z666 u69 69),(R Z666 u69 69)⟩,⟨(R u91 Z1425 91),Z6851,(R u91 Z1425 91),(R u91 Z1425 91)⟩,(R u44 Z2436 44),Z3314⟩,⟨⟨Z804,Z5431,Z804,Z804⟩,⟨(R u27 Z1559 27),Z7022,(R u27 Z1559 27),(R u27 Z1559 27)⟩,(R u116 Z2678 116),Z3661⟩⟩,⟨⟨⟨(R u65 Z117 65),(R Z4767 u8 8),(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R u85 (R Z1093 u69 69) 85),Z5974,(R u85 (R Z1093 u69 69) 85),(R u85 (R Z1093 u69 69) 85)⟩,⟨(R u101 (R u71 Z1988 71) 101),Z7533,(R u101 (R u71 Z1988 71) 101),(R u101 (R u71 Z1988 71) 101)⟩,(R u121 Z2975 121)⟩,⟨⟨Z406,Z4955,Z406,Z406⟩,⟨Z1248,(R (R Z6594 u55 55) u119 119),Z1248,Z1248⟩,⟨(R u101 Z2307 101),Z7807,(R u101 Z2307 101),(R u101 Z2307 101)⟩,Z3211⟩,⟨⟨(R u10 Z683 10),Z5146,(R u10 Z683 10),(R u10 Z683 10)⟩,⟨(R u85 Z1493 85),(R (R Z6881 u55 55) u119 119),(R u85 Z1493 85),(R u85 Z1493 85)⟩,(R u44 Z2452 44),Z3380⟩,⟨⟨Z821,Z5485,Z821,Z821⟩,⟨Z1606,Z7335,Z1606,Z1606⟩,(R u116 Z2697 116),Z3749⟩⟩,⟨⟨⟨Z180,(R Z4838 u8 8),Z180,Z180⟩,⟨(R u85 Z1125 85),Z6070,(R u85 Z1125 85),(R u85 Z1125 85)⟩,⟨(R Z2059 u102 102),Z7560,(R Z2059 u102 102),(R Z2059 u102 102)⟩,(R Z3074 u52 52)⟩,⟨⟨(R u27 Z524 27),Z5008,(R u27 Z524 27),(R u27 Z524 27)⟩,⟨Z1348,Z6717,Z1348,Z1348⟩,Z2356,Z3270⟩,⟨⟨Z712,Z5315,Z712,Z712⟩,⟨Z1514,Z6941,Z1514,Z1514⟩,(R Z2484 u108 108),Z3491⟩,⟨⟨Z906,Z5637,Z906,Z906⟩,⟨Z1650,Z7389,Z1650,Z1650⟩,Z2766,Z3837⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z4301,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z1001,(R Z5764 u36 36),Z1001,Z1001⟩,⟨(R Z1812 u97 97),Z7458,(R Z1812 u97 97),(R Z1812 u97 97)⟩,(R u116 Z2896 116)⟩,⟨⟨(R (R Z298 u69 69) u102 102),(R Z4899 u8 8),(R (R Z298 u69 69) u102 102),(R (R Z298 u69 69) u102 102)⟩,⟨(R u85 Z1175 85),Z6338,(R u85 Z1175 85),(R u85 Z1175 85)⟩,⟨Z2207,Z7697,Z2207,Z2207⟩,Z3172⟩,⟨⟨(R (R Z613 u74 74) u108 108),Z5040,(R (R Z613 u74 74) u108 108),(R (R Z613 u74 74) u108 108)⟩,⟨(R u91 Z1393 91),(R (R Z6804 u55 55) u119 119),(R u91 Z1393 91),(R u91 Z1393 91)⟩,Z2409,Z3299⟩,⟨⟨(R u71 Z764 71),(R Z5374 u36 36),(R u71 Z764 71),(R u71 Z764 71)⟩,⟨Z1543,Z6986,Z1543,Z1543⟩,(R u98 Z2584 98),Z3603⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z4744 u8 8),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u116 Z1035 116),Z5839,(R u116 Z1035 116),(R u116 Z1035 116)⟩,⟨(R u37 Z1885 37),Z7501,(R u37 Z1885 37),(R u37 Z1885 37)⟩,(R u121 Z2939 121)⟩,⟨⟨(R u71 Z384 71),Z4919,(R u71 Z384 71),(R u71 Z384 71)⟩,⟨(R Z1222 u8 8),Z6475,(R Z1222 u8 8),(R Z1222 u8 8)⟩,⟨(R u44 Z2242 44),Z7782,(R u44 Z2242 44),(R u44 Z2242 44)⟩,Z3199⟩,⟨⟨Z671,(R Z5092 u36 36),Z671,Z671⟩,⟨(R u91 Z1429 91),Z6857,(R u91 Z1429 91),(R u91 Z1429 91)⟩,(R u44 Z2440 44),Z3339⟩,⟨⟨Z808,Z5443,Z808,Z808⟩,⟨(R u27 Z1566 27),Z7028,(R u27 Z1566 27),(R u27 Z1566 27)⟩,(R u116 Z2684 116),Z3690⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R (R Z4789 u8 8) u36 36),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z1107,Z5994,Z1107,Z1107⟩,⟨Z2011,Z7538,Z2011,Z2011⟩,(R u121 Z2980 121)⟩,⟨⟨(R u65 Z450 65),Z4959,(R u65 Z450 65),(R u65 Z450 65)⟩,⟨Z1253,Z6618,Z1253,Z1253⟩,⟨(R u101 Z2316 101),(R (R Z7815 u55 55) u119 119),(R u101 Z2316 101),(R u101 Z2316 101)⟩,Z3247⟩,⟨⟨Z687,Z5165,Z687,Z687⟩,⟨Z1502,Z6924,Z1502,Z1502⟩,Z2463,Z3418⟩,⟨⟨Z827,Z5507,Z827,Z827⟩,⟨Z1626,Z7347,Z1626,Z1626⟩,(R u37 Z2708 37),Z3754⟩⟩,⟨⟨⟨Z190,(R Z4853 u8 8),Z190,Z190⟩,⟨(R u85 Z1129 85),Z6090,(R u85 Z1129 85),(R u85 Z1129 85)⟩,⟨(R u121 Z2096 121),(R (R Z7641 u55 55) u119 119),(R u121 Z2096 121),(R u121 Z2096 121)⟩,Z3105⟩,⟨⟨(R u91 Z548 91),(R Z5013 u36 36),(R u91 Z548 91),(R u91 Z548 91)⟩,⟨(R Z1357 u74 74),Z6723,(R Z1357 u74 74),(R Z1357 u74 74)⟩,Z2365,Z3274⟩,⟨⟨(R Z719 u74 74),Z5341,(R Z719 u74 74),(R Z719 u74 74)⟩,⟨Z1518,Z6948,Z1518,Z1518⟩,(R u121 Z2516 121),Z3545⟩,⟨⟨Z931,(R Z5670 u36 36),Z931,Z931⟩,⟨Z1654,Z7400,Z1654,Z1654⟩,(R Z2777 u38 38),Z3860⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4659,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u116 Z1019 116),(R Z5783 u36 36),(R u116 Z1019 116),(R u116 Z1019 116)⟩,⟨(R Z1817 u97 97),Z7463,(R Z1817 u97 97),(R Z1817 u97 97)⟩,(R u116 Z2902 116)⟩,⟨⟨(R u71 Z336 71),Z4905,(R u71 Z336 71),(R u71 Z336 71)⟩,⟨(R u71 Z1182 71),Z6358,(R u71 Z1182 71),(R u71 Z1182 71)⟩,⟨(R Z2219 u108 108),(R (R Z7703 u55 55) u119 119),(R Z2219 u108 108),(R Z2219 u108 108)⟩,Z3178⟩,⟨⟨Z640,Z5066,Z640,Z640⟩,⟨(R u27 Z1400 27),Z6826,(R u27 Z1400 27),(R u27 Z1400 27)⟩,Z2421,Z3304⟩,⟨⟨Z773,(R Z5381 u36 36),Z773,Z773⟩,⟨Z1547,Z7006,Z1547,Z1547⟩,(R (R Z2619 u52 52) u55 55),Z3615⟩⟩,⟨⟨⟨(R u98 (R u65 Z68 65) 98),(R Z4749 u8 8),(R u98 (R u65 Z68 65) 98),(R u98 (R u65 Z68 65) 98)⟩,⟨(R u85 Z1072 85),Z5850,(R u85 Z1072 85),(R u85 Z1072 85)⟩,⟨(R u101 Z1901 101),Z7507,(R u101 Z1901 101),(R u101 Z1901 101)⟩,(R u121 Z2943 121)⟩,⟨⟨(R u71 Z388 71),Z4941,(R u71 Z388 71),(R u71 Z388 71)⟩,⟨(R Z1227 u8 8),Z6510,(R Z1227 u8 8),(R Z1227 u8 8)⟩,⟨(R u44 (R Z2249 u36 36) 44),Z7788,(R u44 (R Z2249 u36 36) 44),(R u44 (R Z2249 u36 36) 44)⟩,Z3203⟩,⟨⟨Z675,Z5115,Z675,Z675⟩,⟨Z1470,Z6862,Z1470,Z1470⟩,Z2444,Z3353⟩,⟨⟨Z813,Z5461,Z813,Z813⟩,⟨(R u91 Z1585 91),(R (R Z7036 u55 55) u119 119),(R u91 Z1585 91),(R u91 Z1585 91)⟩,(R u116 Z2688 116),Z3696⟩⟩,⟨⟨⟨(R Z162 u8 8),(R Z4802 u8 8),(R Z162 u8 8),(R Z162 u8 8)⟩,⟨Z1111,Z6018,Z1111,Z1111⟩,⟨(R (R Z2035 u8 8) u38 38),(R (R Z7544 u55 55) u119 119),(R (R Z2035 u8 8) u38 38),(R (R Z2035 u8 8) u38 38)⟩,(R u57 (R u27 Z3012 27) 57)⟩,⟨⟨(R u10 Z475 10),Z4972,(R u10 Z475 10),(R u10 Z475 10)⟩,⟨(R u121 (R u91 Z1293 91) 121),(R (R Z6624 u55 55) u119 119),(R u121 (R u91 Z1293 91) 121),(R u121 (R u91 Z1293 91) 121)⟩,⟨Z2325,Z7836,Z2325,Z2325⟩,(R Z3262 u119 119)⟩,⟨⟨Z691,Z5176,Z691,Z691⟩,⟨Z1506,(R (R Z6930 u55 55) u119 119),Z1506,Z1506⟩,Z2470,Z3446⟩,⟨⟨(R u65 Z866 65),Z5596,(R u65 Z866 65),(R u65 Z866 65)⟩,⟨Z1641,Z7367,Z1641,Z1641⟩,(R u101 (R u85 Z2745 85) 101),Z3810⟩⟩,⟨⟨⟨(R u37 (R u1 Z201 1) 37),(R Z4858 u8 8),(R u37 (R u1 Z201 1) 37),(R u37 (R u1 Z201 1) 37)⟩,⟨Z1133,(R (R Z6096 u55 55) u119 119),Z1133,Z1133⟩,⟨(R u121 Z2109 121),(R (R Z7658 u55 55) u119 119),(R u121 Z2109 121),(R u121 Z2109 121)⟩,(R u121 Z3132 121)⟩,⟨⟨(R u91 Z558 91),(R Z5020 u36 36),(R u91 Z558 91),(R u91 Z558 91)⟩,⟨(R u91 Z1379 91),Z6770,(R u91 Z1379 91),(R u91 Z1379 91)⟩,Z2374,Z3279⟩,⟨⟨(R Z723 u74 74),Z5351,(R Z723 u74 74),(R Z723 u74 74)⟩,⟨Z1525,Z6954,Z1525,Z1525⟩,(R Z2537 u97 97),Z3564⟩,⟨⟨Z935,Z5734,Z935,Z935⟩,⟨(R u37 (R u1 Z1672 1) 37),(R (R Z7409 u55 55) u119 119),(R u37 (R u1 Z1672 1) 37),(R u37 (R u1 Z1672 1) 37)⟩,Z2794,Z3868⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u69 69) u97 97),(R Z4736 u8 8),(R (R (R u65 Z34 65) u69 69) u97 97),(R (R (R u65 Z34 65) u69 69) u97 97)⟩,⟨Z1026,Z5793,Z1026,Z1026⟩,⟨(R u116 Z1850 116),Z7474,(R u116 Z1850 116),(R u116 Z1850 116)⟩,(R u57 Z2929 57)⟩,⟨⟨(R u71 (R Z348 u69 69) 71),Z4909,(R u71 (R Z348 u69 69) 71),(R u71 (R Z348 u69 69) 71)⟩,⟨Z1205,Z6390,Z1205,Z1205⟩,⟨(R u44 Z2226 44),(R (R Z7725 u55 55) u119 119),(R u44 Z2226 44),(R u44 Z2226 44)⟩,Z3187⟩,⟨⟨Z648,Z5076,Z648,Z648⟩,⟨(R u91 Z1421 91),Z6836,(R u91 Z1421 91),(R u91 Z1421 91)⟩,Z2432,Z3309⟩,⟨⟨(R Z799 u8 8),Z5402,(R Z799 u8 8),(R Z799 u8 8)⟩,⟨Z1551,Z7011,Z1551,Z1551⟩,(R u116 Z2674 116),Z3644⟩⟩,⟨⟨⟨(R u1 Z91 1),(R Z4757 u8 8),(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R u85 Z1083 85),Z5870,(R u85 Z1083 85),(R u85 Z1083 85)⟩,⟨(R u37 Z1960 37),Z7516,(R u37 Z1960 37),(R u37 Z1960 37)⟩,(R u57 Z2949 57)⟩,⟨⟨Z393,Z4950,Z393,Z393⟩,⟨Z1238,Z6582,Z1238,Z1238⟩,⟨(R u37 Z2284 37),(R (R Z7796 u55 55) u119 119),(R u37 Z2284 37),(R u37 Z2284 37)⟩,Z3207⟩,⟨⟨Z679,(R Z5128 u36 36),Z679,Z679⟩,⟨Z1477,Z6873,Z1477,Z1477⟩,(R u44 Z2448 44),Z3373⟩,⟨⟨Z817,Z5473,Z817,Z817⟩,⟨(R u91 Z1592 91),Z7312,(R u91 Z1592 91),(R u91 Z1592 91)⟩,(R u116 Z2692 116),Z3743⟩⟩,⟨⟨⟨(R (R Z167 u8 8) u36 36),(R Z4826 u8 8),(R (R Z167 u8 8) u36 36),(R (R Z167 u8 8) u36 36)⟩,⟨Z1115,Z6038,Z1115,Z1115⟩,⟨Z2055,(R (R Z7555 u55 55) u119 119),Z2055,Z2055⟩,(R u121 (R u91 Z3038 91) 121)⟩,⟨⟨(R u10 Z482 10),Z4984,(R u10 Z482 10),(R u10 Z482 10)⟩,⟨(R u10 Z1319 10),(R (R Z6666 u55 55) u119 119),(R u10 Z1319 10),(R u10 Z1319 10)⟩,⟨(R Z2351 u38 38),(R (R Z7852 u55 55) u119 119),(R Z2351 u38 38),(R Z2351 u38 38)⟩,Z3266⟩,⟨⟨Z705,Z5192,Z705,Z705⟩,⟨Z1510,Z6935,Z1510,Z1510⟩,Z2477,Z3471⟩,⟨⟨Z896,(R Z5615 u36 36),Z896,Z896⟩,⟨Z1646,Z7374,Z1646,Z1646⟩,Z2755,Z3816⟩⟩,⟨⟨⟨(R (R Z270 u8 8) u38 38),(R (R Z4864 u8 8) u36 36),(R (R Z270 u8 8) u38 38),(R (R Z270 u8 8) u38 38)⟩,⟨Z1138,(R (R Z6286 u55 55) u119 119),Z1138,Z1138⟩,⟨(R u44 Z2129 44),(R (R Z7665 u55 55) u119 119),(R u44 Z2129 44),(R u44 Z2129 44)⟩,(R u121 Z3142 121)⟩,⟨⟨Z570,Z5029,Z570,Z570⟩,⟨(R u91 Z1383 91),(R (R Z6777 u55 55) u119 119),(R u91 Z1383 91),(R u91 Z1383 91)⟩,(R Z2380 u102 102),Z3283⟩,⟨⟨(R Z749 u7 7),Z5361,(R Z749 u7 7),(R Z749 u7 7)⟩,⟨Z1534,Z6971,Z1534,Z1534⟩,(R u98 Z2573 98),Z3575⟩,⟨⟨(R u91 Z967 91),Z5747,(R u91 Z967 91),(R u91 Z967 91)⟩,⟨(R (R u98 (R Z1760 u97 97) 98) u102 102),Z7429,(R (R u98 (R Z1760 u97 97) 98) u102 102),(R (R u98 (R Z1760 u97 97) 98) u102 102)⟩,(R Z2803 u102 102),Z3879⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R Z3991 u8 8),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z989,Z5752,Z989,Z989⟩,⟨(R Z1787 u36 36),Z7453,(R Z1787 u36 36),(R Z1787 u36 36)⟩,Z2874⟩,⟨⟨(R (R Z295 u69 69) u102 102),(R Z4879 u8 8),(R (R Z295 u69 69) u102 102),(R (R Z295 u69 69) u102 102)⟩,⟨Z1148,Z6314,Z1148,Z1148⟩,⟨Z2170,(R (R Z7680 u55 55) u119 119),Z2170,Z2170⟩,Z3155⟩,⟨⟨Z596,Z5037,Z596,Z596⟩,⟨(R u91 Z1390 91),Z6797,(R u91 Z1390 91),(R u91 Z1390 91)⟩,Z2392,Z3294⟩,⟨⟨(R u71 Z759 71),Z5370,(R u71 Z759 71),(R u71 Z759 71)⟩,⟨Z1540,Z6979,Z1540,Z1540⟩,(R u116 (R u98 Z2581 98) 116),Z3596⟩⟩,⟨⟨⟨(R u10 (R u1 Z40 1) 10),(R (R Z4741 u8 8) u36 36),(R u10 (R u1 Z40 1) 10),(R u10 (R u1 Z40 1) 10)⟩,⟨Z1032,Z5820,Z1032,Z1032⟩,⟨(R u37 Z1880 37),Z7482,(R u37 Z1880 37),(R u37 Z1880 37)⟩,(R u121 Z2934 121)⟩,⟨⟨(R u71 Z381 71),Z4914,(R u71 Z381 71),(R u71 Z381 71)⟩,⟨Z1214,Z6462,Z1214,Z1214⟩,⟨(R u44 Z2235 44),Z7773,(R u44 Z2235 44),(R u44 Z2235 44)⟩,Z3196⟩,⟨⟨(R Z668 u69 69),Z5089,(R Z668 u69 69),(R Z668 u69 69)⟩,⟨(R u91 Z1426 91),Z6853,(R u91 Z1426 91),(R u91 Z1426 91)⟩,Z2437,Z3315⟩,⟨⟨Z805,Z5432,Z805,Z805⟩,⟨(R u27 Z1560 27),Z7024,(R u27 Z1560 27),(R u27 Z1560 27)⟩,(R u116 Z2679 116),Z3663⟩⟩,⟨⟨⟨(R u65 Z118 65),(R Z4780 u8 8),(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R u85 (R Z1094 u69 69) 85),Z5976,(R u85 (R Z1094 u69 69) 85),(R u85 (R Z1094 u69 69) 85)⟩,⟨(R u101 Z1995 101),Z7534,(R u101 Z1995 101),(R u101 Z1995 101)⟩,(R u121 Z2976 121)⟩,⟨⟨(R u10 (R u1 Z411 1) 10),(R Z4956 u36 36),(R u10 (R u1 Z411 1) 10),(R u10 (R u1 Z411 1) 10)⟩,⟨Z1249,(R (R Z6596 u55 55) u119 119),Z1249,Z1249⟩,⟨(R u101 Z2310 101),Z7809,(R u101 Z2310 101),(R u101 Z2310 101)⟩,(R Z3233 u55 55)⟩,⟨⟨(R u10 Z684 10),(R Z5153 u36 36),(R u10 Z684 10),(R u10 Z684 10)⟩,⟨Z1496,(R (R Z6883 u55 55) u119 119),Z1496,Z1496⟩,(R u44 Z2453 44),Z3413⟩,⟨⟨Z822,Z5490,Z822,Z822⟩,⟨Z1620,Z7337,Z1620,Z1620⟩,(R u116 Z2698 116),Z3750⟩⟩,⟨⟨⟨Z181,(R Z4845 u8 8),Z181,Z181⟩,⟨(R u85 Z1126 85),Z6071,(R u85 Z1126 85),(R u85 Z1126 85)⟩,⟨(R Z2060 u102 102),(R (R Z7564 u55 55) u119 119),(R Z2060 u102 102),(R Z2060 u102 102)⟩,(R u116 Z3089 116)⟩,⟨⟨(R u91 Z541 91),Z5010,(R u91 Z541 91),(R u91 Z541 91)⟩,⟨(R Z1354 u74 74),Z6719,(R Z1354 u74 74),(R Z1354 u74 74)⟩,Z2358,Z3271⟩,⟨⟨Z713,Z5316,Z713,Z713⟩,⟨Z1515,Z6943,Z1515,Z1515⟩,Z2485,Z3495⟩,⟨⟨Z908,Z5647,Z908,Z908⟩,⟨Z1651,(R (R Z7395 u55 55) u119 119),Z1651,Z1651⟩,Z2768,Z3854⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z4303,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z1003,(R Z5765 u36 36),Z1003,Z1003⟩,⟨(R Z1813 u97 97),(R (R Z7459 u55 55) u119 119),(R Z1813 u97 97),(R Z1813 u97 97)⟩,(R u116 Z2897 116)⟩,⟨⟨(R u71 Z331 71),(R Z4900 u8 8),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R u85 Z1176 85),(R (R Z6342 u55 55) u119 119),(R u85 Z1176 85),(R u85 Z1176 85)⟩,⟨Z2211,Z7699,Z2211,Z2211⟩,Z3173⟩,⟨⟨(R (R Z614 u74 74) u108 108),Z5041,(R (R Z614 u74 74) u108 108),(R (R Z614 u74 74) u108 108)⟩,⟨(R u27 Z1395 27),Z6820,(R u27 Z1395 27),(R u27 Z1395 27)⟩,Z2414,Z3301⟩,⟨⟨(R u71 Z765 71),(R Z5375 u36 36),(R u71 Z765 71),(R u71 Z765 71)⟩,⟨Z1544,(R (R Z6990 u55 55) u119 119),Z1544,Z1544⟩,(R u98 Z2586 98),Z3604⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z4745 u8 8),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1036,Z5843,Z1036,Z1036⟩,⟨(R (R u37 Z1888 37) u38 38),Z7503,(R (R u37 Z1888 37) u38 38),(R (R u37 Z1888 37) u38 38)⟩,(R u121 Z2940 121)⟩,⟨⟨(R u71 Z385 71),Z4930,(R u71 Z385 71),(R u71 Z385 71)⟩,⟨Z1223,Z6482,Z1223,Z1223⟩,⟨(R u44 (R Z2245 u36 36) 44),Z7784,(R u44 (R Z2245 u36 36) 44),(R u44 (R Z2245 u36 36) 44)⟩,Z3200⟩,⟨⟨(R u10 Z672 10),Z5100,(R u10 Z672 10),(R u10 Z672 10)⟩,⟨(R u91 Z1430 91),Z6858,(R u91 Z1430 91),(R u91 Z1430 91)⟩,(R u44 Z2441 44),Z3341⟩,⟨⟨Z809,Z5452,Z809,Z809⟩,⟨(R u27 Z1571 27),(R (R Z7029 u55 55) u119 119),(R u27 Z1571 27),(R u27 Z1571 27)⟩,(R u116 Z2685 116),Z3691⟩⟩,⟨⟨⟨(R u65 Z129 65),(R Z4792 u8 8),(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z1108,Z5998,Z1108,Z1108⟩,⟨(R (R Z2032 u36 36) u38 38),Z7540,(R (R Z2032 u36 36) u38 38),(R (R Z2032 u36 36) u38 38)⟩,(R u121 Z2981 121)⟩,⟨⟨(R Z455 u74 74),Z4963,(R Z455 u74 74),(R Z455 u74 74)⟩,⟨(R u57 (R u27 Z1258 27) 57),Z6619,(R u57 (R u27 Z1258 27) 57),(R u57 (R u27 Z1258 27) 57)⟩,⟨(R u101 Z2317 101),(R (R Z7817 u55 55) u119 119),(R u101 Z2317 101),(R u101 Z2317 101)⟩,(R Z3258 u119 119)⟩,⟨⟨(R u10 Z688 10),Z5171,(R u10 Z688 10),(R u10 Z688 10)⟩,⟨Z1503,Z6926,Z1503,Z1503⟩,Z2464,Z3420⟩,⟨⟨Z828,Z5508,Z828,Z828⟩,⟨Z1628,(R (R Z7351 u55 55) u119 119),Z1628,Z1628⟩,(R u101 Z2732 101),Z3756⟩⟩,⟨⟨⟨Z191,(R Z4855 u8 8),Z191,Z191⟩,⟨(R u85 Z1130 85),(R (R Z6093 u55 55) u119 119),(R u85 Z1130 85),(R u85 Z1130 85)⟩,⟨(R u121 Z2100 121),Z7654,(R u121 Z2100 121),(R u121 Z2100 121)⟩,(R u57 Z3106 57)⟩,⟨⟨(R u91 Z550 91),(R Z5014 u36 36),(R u91 Z550 91),(R u91 Z550 91)⟩,⟨(R Z1358 u74 74),(R (R Z6729 u55 55) u119 119),(R Z1358 u74 74),(R Z1358 u74 74)⟩,Z2367,Z3275⟩,⟨⟨(R Z720 u74 74),Z5345,(R Z720 u74 74),(R Z720 u74 74)⟩,⟨Z1519,Z6950,Z1519,Z1519⟩,(R u121 Z2523 121),Z3546⟩,⟨⟨Z932,Z5689,Z932,Z932⟩,⟨Z1656,Z7403,Z1656,Z1656⟩,(R Z2778 u38 38),Z3861⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z4733 u8 8),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1021,(R Z5784 u36 36),Z1021,Z1021⟩,⟨(R u98 Z1845 98),Z7465,(R u98 Z1845 98),(R u98 Z1845 98)⟩,(R u116 Z2903 116)⟩,⟨⟨(R u71 Z343 71),Z4906,(R u71 Z343 71),(R u71 Z343 71)⟩,⟨(R u85 (R u71 Z1186 71) 85),Z6366,(R u85 (R u71 Z1186 71) 85),(R u85 (R u71 Z1186 71) 85)⟩,⟨(R Z2220 u108 108),Z7704,(R Z2220 u108 108),(R Z2220 u108 108)⟩,Z3180⟩,⟨⟨Z642,Z5072,Z642,Z642⟩,⟨(R u27 Z1401 27),(R (R Z6827 u55 55) u119 119),(R u27 Z1401 27),(R u27 Z1401 27)⟩,Z2429,Z3305⟩,⟨⟨Z777,Z5399,Z777,Z777⟩,⟨Z1548,(R (R Z7007 u55 55) u119 119),Z1548,Z1548⟩,(R u116 Z2623 116),Z3616⟩⟩,⟨⟨⟨(R u98 (R u65 Z71 65) 98),(R Z4753 u8 8),(R u98 (R u65 Z71 65) 98),(R u98 (R u65 Z71 65) 98)⟩,⟨(R u85 Z1073 85),Z5851,(R u85 Z1073 85),(R u85 Z1073 85)⟩,⟨(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u102 102),Z7509,(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u102 102),(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u102 102)⟩,(R u121 Z2944 121)⟩,⟨⟨(R u71 Z389 71),(R Z4942 u36 36),(R u71 Z389 71),(R u71 Z389 71)⟩,⟨Z1230,Z6522,Z1230,Z1230⟩,⟨Z2276,(R (R Z7789 u55 55) u119 119),Z2276,Z2276⟩,Z3204⟩,⟨⟨(R u10 Z676 10),Z5116,(R u10 Z676 10),(R u10 Z676 10)⟩,⟨(R Z1472 u21 21),Z6869,(R Z1472 u21 21),(R Z1472 u21 21)⟩,Z2445,Z3355⟩,⟨⟨Z814,Z5462,Z814,Z814⟩,⟨(R u91 Z1586 91),Z7298,(R u91 Z1586 91),(R u91 Z1586 91)⟩,(R u116 Z2689 116),Z3727⟩⟩,⟨⟨⟨(R (R Z163 u8 8) u36 36),(R Z4809 u8 8),(R (R Z163 u8 8) u36 36),(R (R Z163 u8 8) u36 36)⟩,⟨Z1112,(R (R Z6022 u55 55) u119 119),Z1112,Z1112⟩,⟨(R (R Z2036 u8 8) u36 36),Z7545,(R (R Z2036 u8 8) u36 36),(R (R Z2036 u8 8) u36 36)⟩,(R u57 (R u27 Z3014 27) 57)⟩,⟨⟨(R u10 Z478 10),Z4980,(R u10 Z478 10),(R u10 Z478 10)⟩,⟨(R u121 (R u91 Z1295 91) 121),Z6625,(R u121 (R u91 Z1295 91) 121),(R u121 (R u91 Z1295 91) 121)⟩,⟨Z2329,(R (R Z7840 u55 55) u119 119),Z2329,Z2329⟩,(R Z3263 u119 119)⟩,⟨⟨Z699,Z5177,Z699,Z699⟩,⟨Z1507,Z6931,Z1507,Z1507⟩,Z2471,Z3465⟩,⟨⟨(R u85 (R u65 Z875 65) 85),Z5599,(R u85 (R u65 Z875 65) 85),(R u85 (R u65 Z875 65) 85)⟩,⟨Z1642,(R (R Z7368 u55 55) u119 119),Z1642,Z1642⟩,(R u101 (R u85 Z2746 85) 101),Z3811⟩⟩,⟨⟨⟨(R u37 (R u1 Z212 1) 37),(R (R Z4860 u8 8) u36 36),(R u37 (R u1 Z212 1) 37),(R u37 (R u1 Z212 1) 37)⟩,⟨Z1134,Z6258,Z1134,Z1134⟩,⟨(R Z2112 u97 97),Z7661,(R Z2112 u97 97),(R Z2112 u97 97)⟩,(R u121 Z3136 121)⟩,⟨⟨Z560,Z5021,Z560,Z560⟩,⟨(R u91 Z1380 91),Z6771,(R u91 Z1380 91),(R u91 Z1380 91)⟩,(R Z2376 u102 102),Z3280⟩,⟨⟨Z724,Z5352,Z724,Z724⟩,⟨Z1526,Z6956,Z1526,Z1526⟩,Z2541,Z3566⟩,⟨⟨(R u27 Z941 27),Z5735,(R u27 Z941 27),(R u27 Z941 27)⟩,⟨(R u37 (R u1 Z1678 1) 37),Z7410,(R u37 (R u1 Z1678 1) 37),(R u37 (R u1 Z1678 1) 37)⟩,Z2797,Z3873⟩⟩⟩,⟨⟨⟨⟨Z35,(R Z4737 u8 8),Z35,Z35⟩,⟨(R u116 Z1028 116),Z5798,(R u116 Z1028 116),(R u116 Z1028 116)⟩,⟨(R u116 (R u98 Z1856 98) 116),Z7476,(R u116 (R u98 Z1856 98) 116),(R u116 (R u98 Z1856 98) 116)⟩,(R u121 Z2930 121)⟩,⟨⟨(R u71 (R Z349 u69 69) 71),Z4910,(R u71 (R Z349 u69 69) 71),(R u71 (R Z349 u69 69) 71)⟩,⟨Z1206,(R (R Z6394 u55 55) u119 119),Z1206,Z1206⟩,⟨(R u44 Z2227 44),(R (R Z7730 u55 55) u119 119),(R u44 Z2227 44),(R u44 Z2227 44)⟩,Z3188⟩,⟨⟨Z656,Z5077,Z656,Z656⟩,⟨(R u91 Z1422 91),(R (R Z6837 u55 55) u119 119),(R u91 Z1422 91),(R u91 Z1422 91)⟩,Z2433,Z3310⟩,⟨⟨Z800,Z5415,Z800,Z800⟩,⟨Z1552,Z7013,Z1552,Z1552⟩,(R u116 Z2675 116),Z3645⟩⟩,⟨⟨⟨(R u1 Z92 1),(R Z4759 u8 8),(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R u85 (R Z1089 u69 69) 85),Z5871,(R u85 (R Z1089 u69 69) 85),(R u85 (R Z1089 u69 69) 85)⟩,⟨(R u37 Z1969 37),Z7519,(R u37 Z1969 37),(R u37 Z1969 37)⟩,(R u57 Z2950 57)⟩,⟨⟨Z396,Z4951,Z396,Z396⟩,⟨Z1239,Z6584,Z1239,Z1239⟩,⟨(R u37 Z2285 37),Z7803,(R u37 Z2285 37),(R u37 Z2285 37)⟩,Z3208⟩,⟨⟨Z680,Z5139,Z680,Z680⟩,⟨(R u85 Z1481 85),Z6875,(R u85 Z1481 85),(R u85 Z1481 85)⟩,Z2449,Z3375⟩,⟨⟨Z818,Z5474,Z818,Z818⟩,⟨(R u91 Z1596 91),Z7317,(R u91 Z1596 91),(R u91 Z1596 91)⟩,(R u116 Z2694 116),Z3745⟩⟩,⟨⟨⟨Z174,(R Z4827 u8 8),Z174,Z174⟩,⟨(R u85 Z1122 85),Z6046,(R u85 Z1122 85),(R u85 Z1122 85)⟩,⟨Z2056,Z7556,Z2056,Z2056⟩,(R u121 (R u91 Z3040 91) 121)⟩,⟨⟨(R u10 Z484 10),Z4995,(R u10 Z484 10),(R u10 Z484 10)⟩,⟨(R u10 Z1324 10),(R (R Z6682 u55 55) u119 119),(R u10 Z1324 10),(R u10 Z1324 10)⟩,(R Z2353 u38 38),Z3267⟩,⟨⟨Z706,Z5206,Z706,Z706⟩,⟨Z1511,Z6937,Z1511,Z1511⟩,Z2481,Z3472⟩,⟨⟨Z898,Z5628,Z898,Z898⟩,⟨Z1647,(R (R Z7375 u55 55) u119 119),Z1647,Z1647⟩,Z2758,Z3823⟩⟩,⟨⟨⟨(R (R Z271 u8 8) u38 38),(R (R Z4865 u8 8) u36 36),(R (R Z271 u8 8) u38 38),(R (R Z271 u8 8) u38 38)⟩,⟨Z1139,(R (R Z6288 u55 55) u119 119),Z1139,Z1139⟩,⟨(R u44 (R u10 Z2130 10) 44),Z7673,(R u44 (R u10 Z2130 10) 44),(R u44 (R u10 Z2130 10) 44)⟩,(R u121 Z3143 121)⟩,⟨⟨(R u10 Z576 10),Z5032,(R u10 Z576 10),(R u10 Z576 10)⟩,⟨(R u91 Z1384 91),Z6785,(R u91 Z1384 91),(R u91 Z1384 91)⟩,(R Z2381 u102 102),Z3284⟩,⟨⟨(R u71 Z752 71),Z5362,(R u71 Z752 71),(R u71 Z752 71)⟩,⟨Z1535,Z6973,Z1535,Z1535⟩,(R u98 Z2577 98),Z3589⟩,⟨⟨(R u91 Z971 91),Z5748,(R u91 Z971 91),(R u91 Z971 91)⟩,⟨(R (R u98 (R Z1761 u97 97) 98) u102 102),Z7431,(R (R u98 (R Z1761 u97 97) 98) u102 102),(R (R u98 (R Z1761 u97 97) 98) u102 102)⟩,(R Z2804 u102 102),Z3880⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p22968 ok22968)
