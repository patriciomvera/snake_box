import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H3_R1_H1_R1_H1_R1_H3_R1_H1_R1_H2_R1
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
private def s34058 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3514795) (lf 990900775847247940) (lf 90117)) (node (lf 103915460010125) (lf 12885426204) (lf 103915460010125) (lf 103915460010125)) (node (lf 1794187) (lf 1112477078823108628) (lf 1794187) (lf 1794187)) (node (lf 110016824868412175078228012) (lf 1062927584633323534) (lf 110016824868412175078228012) (lf 110016824868412175078228012))) (node (node (lf 3288604687) (lf 117657073008668) (lf 3288604687) (lf 3288604687)) (node (lf 9002857884217955877012) (lf 1144009971319816232) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 122609976533143) (lf 990900781685899334) (lf 122609976533143) (lf 122609976533143)) (node (lf 16980549813) (lf 9445723839029763080212) (lf 16980549813) (lf 16980549813))) (node (node (lf 981871590588432522) (lf 1008913531397734458) (lf 981871590588432522) (lf 981871590588432522)) (node (lf 35738221912093) (lf 7896161325630509187124) (lf 35738221912093) (lf 35738221912093)) (node (lf 69825364418591) (lf 7305649320498383061004) (lf 69825364418591) (lf 69825364418591)) (node (lf 9445872513899808129212) (lf 8117360113933724549152) (lf 9445872513899808129212) (lf 9445872513899808129212))) (node (node (lf 106113677910169) (lf 1144050657881211000) (lf 106113677910169) (lf 106113677910169)) (node (lf 141300197728417) (lf 125358687682646) (lf 141300197728417) (lf 141300197728417)) (node (lf 130307766132901) (lf 6936642382528994508814) (lf 130307766132901) (lf 130307766132901)) (node (lf 3227925) (lf 140749300564016) (lf 3227925) (lf 3227925)))) (node (node (node (lf 1409392645) (lf 3482023) (lf 9445723866517553774662) (lf 1409392645)) (node (lf 131403519221903) (lf 1144031961552699420) (lf 131403519221903) (lf 131403519221903)) (node (lf 15906480269) (lf 1112510064575086618) (lf 15906480269) (lf 15906480269)) (node (lf 69826438291503) (lf 8781713106670514438158) (lf 69826438291503) (lf 69826438291503))) (node (node (lf 1220629) (lf 1008913529518686238) (lf 1220629) (lf 1220629)) (node (lf 1564823) (lf 15301640232) (lf 1564823) (lf 1564823)) (node (lf 5704851481) (lf 8117206980551277395980) (lf 5704851481) (lf 5704851481)) (node (lf 141303956283625) (lf 8117306067439661121562) (lf 141303956283625) (lf 141303956283625))) (node (node (lf 51129505521685) (lf 1144021520621748288) (lf 51129505521685) (lf 51129505521685)) (node (lf 139101174472877) (lf 9298167921729048674362) (lf 139101174472877) (lf 139101174472877)) (node (lf 9371950412022486253726) (lf 140746884644876) (lf 9371950412022486253726) (lf 9371950412022486253726)) (node (lf 9445881521099734106302) (lf 8117459193125526880288) (lf 9445881521099734106302) (lf 9445881521099734106302))) (node (node (lf 1351717) (lf 1008893184392282140) (lf 1351717) (lf 1351717)) (node (lf 55531042054213) (lf 139654620758136) (lf 55531042054213) (lf 55531042054213)) (node (lf 131407277777095) (lf 87970459942926) (lf 131407277777095) (lf 131407277777095)) (node (lf 3309873) (lf 120959567364166) (lf 3309873) (lf 3309873)))) (node (node (node (lf 13356032135) (lf 3359103) (lf 13356032135) (lf 13356032135)) (node (lf 4362477613) (lf 1144052852273938460) (lf 4362477613) (lf 4362477613)) (node (lf 16040845519) (lf 98417297096740) (lf 16040845519) (lf 16040845519)) (node (lf 2056437) (lf 8781370836397368541204) (lf 2056437) (lf 2056437))) (node (node (lf 116560313360530) (lf 878307491996762156) (lf 116560313360530) (lf 116560313360530)) (node (lf 12953526453) (lf 8412616112101741101100) (lf 12953526453) (lf 12953526453)) (node (lf 16846151899) (lf 8559955859918876213260) (lf 16846151899) (lf 16846151899)) (node (lf 17114816731) (lf 8707709964190497603610) (lf 17114816731) (lf 17114816731))) (node (node (lf 105014166282395) (lf 1135023663659057236) (lf 105014166282395) (lf 105014166282395)) (node (lf 8523341855) (lf 139650862661696) (lf 8523341855) (lf 8523341855)) (node (lf 1056865) (lf 990868890010025996) (lf 1056865) (lf 1056865)) (node (lf 14167680481138641207360) (lf 122056797306916) (lf 14167680481138641207360) (lf 14167680481138641207360))) (node (node (lf 125356406571173) (lf 864785690750451740) (lf 125356406571173) (lf 125356406571173)) (node (lf 1646665) (lf 1112492471449255948) (lf 1646665) (lf 1646665)) (node (lf 57731273269289) (lf 8117306060842591354894) (lf 57731273269289) (lf 57731273269289)) (node (lf 3178821) (lf 7305757426680649449520) (lf 3178821) (lf 3178821)))) (node (node (node (lf 11543879818) (lf 1008913529116033048) (lf 11543879818) (lf 11543879818)) (node (lf 1482805) (lf 9298167906335885885470) (lf 1482805) (lf 1482805)) (node (lf 6241820693) (lf 17181892736) (lf 6241820693) (lf 6241820693)) (node (lf 8389599349) (lf 8117360107336654782484) (lf 8389599349) (lf 8389599349))) (node (node (lf 88520954929301) (lf 837768496066019380) (lf 88520954929301) (lf 88520954929301)) (node (lf 1126003273486450842) (lf 136350985551916) (lf 1126003273486450842) (lf 1126003273486450842)) (node (lf 123709890978005) (lf 6051252709085342334988) (lf 123709890978005) (lf 123709890978005)) (node (lf 139105067180253) (lf 8191093047033168429088) (lf 139105067180253) (lf 139105067180253))) (node (node (lf 8191210140627843072142) (lf 1144037459983581280) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 96716463925156082222497824) (lf 8412724220483030745172) (lf 96716463925156082222497824) (lf 96716463925156082222497824)) (node (lf 15772475619) (lf 9445723834631716569100) (lf 15772475619) (lf 15772475619)) (node (lf 1157563659344150720) (lf 8117459195324550135844) (lf 1157563659344150720) (lf 1157563659344150720))) (node (node (lf 33538393350181) (lf 1135002771930857500) (lf 33538393350181) (lf 33538393350181)) (node (lf 745551) (lf 1112477078420455438) (lf 745551) (lf 745551)) (node (lf 1925227) (lf 7305703364793423233038) (lf 1925227) (lf 1925227)) (node (lf 3293521) (lf 8781650074967428808752) (lf 3293521) (lf 3293521))))) (node (node (node (node (lf 548883) (lf 3359079) (lf 1044956066809086020) (lf 548883)) (node (lf 846773498580074636) (lf 1026930672914726940) (lf 846773498580074636) (lf 846773498580074636)) (node (lf 630853) (lf 16577101844) (lf 630853) (lf 630853)) (node (lf 139104127590605) (lf 8191246159524894654478) (lf 139104127590605) (lf 139104127590605))) (node (node (lf 270349) (lf 1138716) (lf 270349) (lf 270349)) (node (lf 516135) (lf 13422362664) (lf 516135) (lf 516135)) (node (lf 1108007568553853078) (lf 1112518865097424988) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 9298276040562678857908) (lf 9445795896623801139220) (lf 9298276040562678857908) (lf 9298276040562678857908))) (node (node (lf 18143888236565) (lf 1144021520219095098) (lf 18143888236565) (lf 18143888236565)) (node (lf 68723570810925) (lf 9298167918430513791028) (lf 68723570810925) (lf 68723570810925)) (node (lf 123710025195735) (lf 8707601870102859120652) (lf 123710025195735) (lf 123710025195735)) (node (lf 70927023726687) (lf 8781442900588476366880) (lf 70927023726687) (lf 70927023726687))) (node (node (lf 105563922088088) (lf 102264782405656) (lf 105563922088088) (lf 105563922088088)) (node (lf 141300197630113) (lf 126458870415456) (lf 141300197630113) (lf 141300197630113)) (node (lf 9003074085041039229092) (lf 8191020979543525720078) (lf 9003074085041039229092) (lf 9003074085041039229092)) (node (lf 3162395) (lf 122058407919676) (lf 3162395) (lf 3162395)))) (node (node (node (lf 4630683653) (lf 3408249) (lf 8781713137456840015942) (lf 4630683653)) (node (lf 1071961176731410598) (lf 1135030259721961500) (lf 1071961176731410598) (lf 1071961176731410598)) (node (lf 778319) (lf 16577200160) (lf 778319) (lf 778319)) (node (lf 13503584176538181550126) (lf 693635711039127572) (lf 13503584176538181550126) (lf 13503584176538181550126))) (node (node (lf 46732801187861) (lf 107214463729704) (lf 46732801187861) (lf 46732801187861)) (node (lf 2023575) (lf 17046683688) (lf 2023575) (lf 2023575)) (node (lf 12691792315561036808216) (lf 8781289767206029213708) (lf 12691792315561036808216) (lf 12691792315561036808216)) (node (lf 1153058410315284664) (lf 103364428267546) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 33537050976269) (lf 1117002668079775816) (lf 33537050976269) (lf 33537050976269)) (node (lf 1135012671898730676) (lf 138550948364346) (lf 1135012671898730676) (lf 1135012671898730676)) (node (lf 70925010329693) (lf 8191147079233580695564) (lf 70925010329693) (lf 70925010329693)) (node (lf 2105473) (lf 9445624766435030515744) (lf 2105473) (lf 2105473))) (node (node (lf 55528894341157) (lf 1144001175226662940) (lf 55528894341157) (lf 55528894341157)) (node (lf 97926681115943859833552900) (lf 806225706555179020) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 131407143526567) (lf 7305631307199385174030) (lf 131407143526567) (lf 131407143526567)) (node (lf 3522869) (lf 122060555403356) (lf 3522869) (lf 3522869)))) (node (node (node (lf 1638534) (lf 3211649) (lf 1638534) (lf 1638534)) (node (lf 105564995961004) (lf 10603528222) (lf 105564995961004) (lf 105564995961004)) (node (lf 794703) (lf 16577331248) (lf 794703) (lf 794703)) (node (lf 2056439) (lf 8117306064141126238228) (lf 2056439) (lf 2056439))) (node (node (lf 10268893331) (lf 963877534184423468) (lf 10268893331) (lf 10268893331)) (node (lf 16711688377) (lf 9150539918246993887276) (lf 16711688377) (lf 16711688377)) (node (lf 1810525) (lf 5903651734897633214476) (lf 1810525) (lf 1810525)) (node (lf 9372081034554964132026) (lf 8191345245313766752282) (lf 9372081034554964132026) (lf 9372081034554964132026))) (node (node (lf 105014166282383) (lf 1008923977362178134) (lf 105014166282383) (lf 105014166282383)) (node (lf 17114341567) (lf 9150539933640156676168) (lf 17114341567) (lf 17114341567)) (node (lf 141302345490653) (lf 1071933684510654476) (lf 141302345490653) (lf 141302345490653)) (node (lf 141304358969569) (lf 140748495257636) (lf 141304358969569) (lf 141304358969569))) (node (node (lf 11745419427) (lf 1026915279751708700) (lf 11745419427) (lf 11745419427)) (node (lf 598087) (lf 1112497969007476748) (lf 598087) (lf 598087)) (node (lf 66527500509225) (lf 9445471634152094990350) (lf 66527500509225) (lf 66527500509225)) (node (lf 3293509) (lf 1044931877553078320) (lf 3293509) (lf 3293509)))) (node (node (node (lf 3154370575) (lf 1144021517937393688) (lf 3154370575) (lf 3154370575)) (node (lf 93091568007182266614972436) (lf 9298275992726942973982) (lf 93091568007182266614972436) (lf 93091568007182266614972436)) (node (lf 134705007206549) (lf 1112516663121346608) (lf 134705007206549) (lf 134705007206549)) (node (lf 8389566565) (lf 846758098370002964) (lf 8389566565) (lf 8389566565))) (node (node (lf 101715631349909) (lf 963877534721294388) (lf 101715631349909) (lf 101715631349909)) (node (lf 35738222026797) (lf 105564793733166) (lf 35738222026797) (lf 35738222026797)) (node (lf 139103322218709) (lf 720652910756888588) (lf 139103322218709) (lf 139103322218709)) (node (lf 141304224719069) (lf 9445471644047699640352) (lf 141304224719069) (lf 141304224719069))) (node (node (lf 35736342749209) (lf 1135032463510175844) (lf 35736342749209) (lf 35736342749209)) (node (lf 96718788228421268019740704) (lf 9371954912317672259668) (lf 96718788228421268019740704) (lf 96718788228421268019740704)) (node (lf 59930430971973) (lf 9445732841830971326476) (lf 59930430971973) (lf 59930430971973)) (node (lf 3383707) (lf 8781641061171104284708) (lf 3383707) (lf 3383707))) (node (node (lf 59927477755949) (lf 1008905279020367900) (lf 59927477755949) (lf 59927477755949)) (node (lf 1695949) (lf 16577052686) (lf 1695949) (lf 1695949)) (node (lf 16040960235) (lf 8707655914397899292686) (lf 16040960235) (lf 16040960235)) (node (lf 3277145) (lf 1044938474622844988) (lf 3277145) (lf 3277145))))) (node (node (node (node (lf 1597575) (lf 3195245) (lf 1153043558988234820) (lf 1597575)) (node (lf 1062952877763625100) (lf 1008922871206674460) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 6241755205) (lf 1112510064172433428) (lf 6241755205) (lf 6241755205)) (node (lf 1135037413930598604) (lf 8191345238716696985614) (lf 1135037413930598604) (lf 1135037413930598604))) (node (node (lf 1812111379) (lf 138547794247708) (lf 1812111379) (lf 1812111379)) (node (lf 1564857) (lf 1117009263874179112) (lf 1564857) (lf 1564857)) (node (lf 5839167513) (lf 5682236762817187397644) (lf 5839167513) (lf 5839167513)) (node (lf 974935) (lf 6936696432321592819738) (lf 974935) (lf 974935))) (node (node (lf 15944730714125) (lf 1008913531800387648) (lf 15944730714125) (lf 15944730714125)) (node (lf 106115557187765) (lf 139650057355316) (lf 106115557187765) (lf 106115557187765)) (node (lf 140202833862815) (lf 103363488743436) (lf 140202833862815) (lf 140202833862815)) (node (lf 141304358887647) (lf 8191201133424225517600) (lf 141304358887647) (lf 141304358887647))) (node (node (lf 1008911880453079192) (lf 8265105198911463276568) (lf 1008911880453079192) (lf 1008911880453079192)) (node (lf 9445602264933595480224) (lf 139653010145376) (lf 9445602264933595480224) (lf 9445602264933595480224)) (node (lf 1099008067021611172) (lf 6051225688587089690638) (lf 1099008067021611172) (lf 1099008067021611172)) (node (lf 3293467) (lf 140750105870396) (lf 3293467) (lf 3293467)))) (node (node (node (lf 1171591) (lf 3539321) (lf 8707908158857985982556) (lf 1171591)) (node (lf 1450033) (lf 1135032458745249820) (lf 1450033) (lf 1450033)) (node (lf 7449731143) (lf 891811143248035872) (lf 7449731143) (lf 7449731143)) (node (lf 1144045712696983726) (lf 9445426601454356086804) (lf 1144045712696983726) (lf 1144045712696983726))) (node (node (lf 83418980840616371454885892) (lf 123154631229480) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (node (lf 3825639465) (lf 9297942734051098345516) (lf 3825639465) (lf 3825639465)) (node (lf 6376104027) (lf 6051198665889813790732) (lf 6376104027) (lf 6376104027)) (node (lf 8523849851) (lf 130852219371546) (lf 8523849851) (lf 8523849851))) (node (node (lf 85837127663781805736230924) (lf 1008922874092453972) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 1564735) (lf 116561118134336) (lf 1564735) (lf 1564735)) (node (lf 8657838175) (lf 9445525676248111906828) (lf 8657838175) (lf 8657838175)) (node (lf 70927023808609) (lf 9445723845626832846880) (lf 70927023808609) (lf 70927023808609))) (node (node (lf 99517413499043) (lf 116553870016540) (lf 99517413499043) (lf 99517413499043)) (node (lf 98531217785703672605851654) (lf 806232303625043980) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 9076843046387410583718) (lf 8707583856803861233678) (lf 9076843046387410583718) (lf 9076843046387410583718)) (node (lf 3522875) (lf 140752253354076) (lf 3522875) (lf 3522875)))) (node (node (node (lf 122891) (lf 107212584484888) (lf 122891) (lf 122891)) (node (lf 12886352046) (lf 98966650126366) (lf 12886352046) (lf 12886352046)) (node (lf 14698586323) (lf 16577691740) (lf 14698586323) (lf 14698586323)) (node (lf 2056419) (lf 96766955749396) (lf 2056419) (lf 2056419))) (node (node (lf 10671546515) (lf 11543863340) (lf 10671546515) (lf 10671546515)) (node (lf 94905178124558541550665754) (lf 8412724198492798189612) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 53332555767837) (lf 6936669403027247153164) (lf 53332555767837) (lf 53332555767837)) (node (lf 70926889492541) (lf 8781713113267584204826) (lf 70926889492541) (lf 70926889492541))) (node (node (lf 105014032031887) (lf 1135024766928781398) (lf 105014032031887) (lf 105014032031887)) (node (lf 12819226783) (lf 123158724870216) (lf 12819226783) (lf 12819226783)) (node (lf 140752589668572) (lf 8560181039900245147660) (lf 140752589668572) (lf 140752589668572)) (node (lf 141304224751809) (lf 8191147092427720228900) (lf 141304224751809) (lf 141304224751809))) (node (node (lf 15503515783) (lf 1144008871808172060) (lf 15503515783) (lf 15503515783)) (node (lf 7047028805) (lf 1112511163147206668) (lf 7047028805) (lf 7047028805)) (node (lf 136904835916005) (lf 108861181181966) (lf 136904835916005) (lf 136904835916005)) (node (lf 3227975) (lf 8191246178216592326704) (lf 3227975) (lf 3227975)))) (node (node (node (lf 783713206178758790) (lf 94567328481308) (lf 783713206178758790) (lf 783713206178758790)) (node (lf 103915996881045) (lf 1135001672419213352) (lf 103915996881045) (lf 103915996881045)) (node (lf 134154714497172) (lf 1112510066856788028) (lf 134154714497172) (lf 134154714497172)) (node (lf 7852564533) (lf 990873288056537108) (lf 7852564533) (lf 7852564533))) (node (node (lf 1269787) (lf 13087703092) (lf 1269787) (lf 1269787)) (node (lf 33539064504349) (lf 139649654702126) (lf 33539064504349) (lf 33539064504349)) (node (lf 1135030266232520916) (lf 8560009903114404757516) (lf 1135030266232520916) (lf 1135030266232520916)) (node (lf 141304224522429) (lf 108862389141536) (lf 141304224522429) (lf 141304224522429))) (node (node (lf 2214830105) (lf 16644595832) (lf 2214830105) (lf 2214830105)) (node (lf 141300197744829) (lf 136353669906516) (lf 141300197744829) (lf 141300197744829)) (node (lf 59930162274341) (lf 8781713105571002810380) (lf 59930162274341) (lf 59930162274341)) (node (lf 3260685) (lf 103365904662576) (lf 3260685) (lf 3260685))) (node (node (lf 59926403915789) (lf 900822184887795740) (lf 59926403915789) (lf 59926403915789)) (node (lf 1679499) (lf 1112492471583473678) (lf 1679499) (lf 1679499)) (node (lf 16846282987) (lf 8117414147233648443406) (lf 16846282987) (lf 16846282987)) (node (lf 3277149) (lf 8191246184813662093372) (lf 3277149) (lf 3277149))))) (node (node (node (node (lf 1335443) (lf 3211631) (lf 8191345269503022563398) (lf 1335443)) (node (lf 97318524477583) (lf 1135023662652096540) (lf 97318524477583) (lf 97318524477583)) (node (lf 6241755149) (lf 16577151002) (lf 6241755149) (lf 6241755149)) (node (lf 9298226494919463764140) (lf 8707863079980758712334) (lf 9298226494919463764140) (lf 9298226494919463764140))) (node (node (lf 10403111059) (lf 864777999202385950) (lf 10403111059) (lf 10403111059)) (node (lf 1564851) (lf 1026943867054456872) (lf 1564851) (lf 1564851)) (node (lf 6510256201) (lf 6493893502061884063756) (lf 6510256201) (lf 6510256201)) (node (lf 2023639) (lf 8560009910810986151962) (lf 2023639) (lf 2023639))) (node (node (lf 51129237069837) (lf 1116999922857476160) (lf 51129237069837) (lf 51129237069837)) (node (lf 139100906021045) (lf 8412670162993851039802) (lf 139100906021045) (lf 139100906021045)) (node (lf 8265145767599913156766) (lf 122055186694156) (lf 8265145767599913156766) (lf 8265145767599913156766)) (node (lf 140204578824383) (lf 990879885126303776) (lf 140204578824383) (lf 140204578824383))) (node (node (lf 11208532131) (lf 86864103194652) (lf 11208532131) (lf 11208532131)) (node (lf 581699) (lf 136354743648356) (lf 581699) (lf 581699)) (node (lf 108203214755541699262988326) (lf 7305604285601620901902) (lf 108203214755541699262988326) (lf 108203214755541699262988326)) (node (lf 3424553) (lf 15570108484) (lf 3424553) (lf 3424553)))) (node (node (node (lf 10134610055) (lf 3391869) (lf 8781713150650979549278) (lf 10134610055)) (node (lf 3288719401) (lf 16912449564) (lf 3288719401) (lf 3288719401)) (node (lf 7449731087) (lf 1112511164489383968) (lf 7449731087) (lf 7449731087)) (node (lf 9372022478413690945710) (lf 720657308803399700) (lf 9372022478413690945710) (lf 9372022478413690945710))) (node (node (lf 117110136316053) (lf 136348770959400) (lf 117110136316053) (lf 117110136316053)) (node (lf 4362543129) (lf 8265006130714777223212) (lf 4362543129) (lf 4362543129)) (node (lf 14832853203) (lf 666609715228344332) (lf 14832853203) (lf 14832853203)) (node (lf 16980599019) (lf 8191147086930162090010) (lf 16980599019) (lf 16980599019))) (node (node (lf 52228882915351) (lf 14227767307) (lf 52228882915351) (lf 52228882915351)) (node (lf 8523358271) (lf 125357211287616) (lf 8523358271) (lf 8523358271)) (node (lf 6510321697) (lf 8560136003903971360780) (lf 6510321697) (lf 6510321697)) (node (lf 70926889590849) (lf 96768029491236) (lf 70926889590849) (lf 70926889590849))) (node (node (lf 98967590576290) (lf 138546786926620) (lf 98967590576290) (lf 98967590576290)) (node (lf 7896134315035445444742) (lf 12013633548) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 66527500755045) (lf 6493992582353198022670) (lf 66527500755045) (lf 66527500755045)) (node (lf 3408193) (lf 140753058660456) (lf 3408193) (lf 3408193)))) (node (node (node (lf 1269899) (lf 878307490654584856) (lf 1269899) (lf 1269899)) (node (lf 1482931) (lf 116558836432926) (lf 1482931) (lf 1482931)) (node (lf 14698569875) (lf 16577822828) (lf 14698569875) (lf 14698569875)) (node (lf 1859763) (lf 129752305074196) (lf 1859763) (lf 1859763))) (node (node (lf 7895918115861830975622) (lf 1144021519279570988) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 138001528610971) (lf 125355869110316) (lf 138001528610971) (lf 138001528610971)) (node (lf 105180088500219139439820828) (lf 8559982881516640485388) (lf 105180088500219139439820828) (lf 105180088500219139439820828)) (node (lf 114852675792889672658288700) (lf 6936714450018637217824) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 7010483411371519295630) (lf 1117015862219309152) (lf 7010483411371519295630) (lf 7010483411371519295630)) (node (lf 35738221944865) (lf 138551887888456) (lf 35738221944865) (lf 35738221944865)) (node (lf 140752589652128) (lf 8191345237617185357836) (lf 140752589652128) (lf 140752589652128)) (node (lf 1157564759124410560) (lf 990882084149559332) (lf 1157564759124410560) (lf 1157564759124410560))) (node (node (lf 10920940896786378440740) (lf 1008901980485435420) (lf 10920940896786378440740) (lf 10920940896786378440740)) (node (lf 647245) (lf 1071955127001006092) (lf 647245) (lf 647245)) (node (lf 136355080093924) (lf 129751902421006) (lf 136355080093924) (lf 136355080093924)) (node (lf 3178833) (lf 8707854091473201627184) (lf 3178833) (lf 3178833)))) (node (node (node (lf 7600842271574514024582) (lf 105562444922908) (lf 7600842271574514024582) (lf 7600842271574514024582)) (node (lf 6936804533563976614036) (lf 1026916379263352872) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 6376054855) (lf 135804584968260) (lf 6376054855) (lf 6376054855)) (node (lf 16712114389) (lf 8781541973183208931348) (lf 16712114389) (lf 16712114389))) (node (node (lf 85232590957988797898440714) (lf 864793392365174842) (lf 85232590957988797898440714) (lf 85232590957988797898440714)) (node (lf 68723570860061) (lf 8265006135112823734324) (lf 68723570860061) (lf 68723570860061)) (node (lf 1826911) (lf 90169349013516) (lf 1826911) (lf 1826911)) (node (lf 139104127525053) (lf 129753110380576) (lf 139104127525053) (lf 139104127525053))) (node (node (lf 4362346521) (lf 17047249022) (lf 4362346521) (lf 4362346521)) (node (lf 106115557171377) (lf 9372081013107238862932) (lf 106115557171377) (lf 106115557171377)) (node (lf 130307766132963) (lf 5903624714399380570126) (lf 130307766132963) (lf 130307766132963)) (node (lf 3211535) (lf 122057602613296) (lf 3211535) (lf 3211535))) (node (node (lf 130304007577765) (lf 12482723868) (lf 130304007577765) (lf 130304007577765)) (node (lf 1695883) (lf 1112516660839645198) (lf 1695883) (lf 1695883)) (node (lf 13429788191944845590604) (lf 891790796243107854) (lf 13429788191944845590604) (lf 13429788191944845590604)) (node (lf 3244383) (lf 9445624781828193304636) (lf 3244383) (lf 3244383)))))) (node (node (node (node (node (lf 155653) (lf 3375461) (lf 1044943972181000260) (lf 155653)) (node (lf 130304812884133) (lf 1135012667535654940) (lf 130304812884133) (lf 130304812884133)) (node (lf 1925259) (lf 806234503185203220) (lf 1925259) (lf 1925259)) (node (lf 13429788191944442740780) (lf 1071934784022282254) (lf 13429788191944442740780) (lf 13429788191944442740780))) (node (node (lf 270351) (lf 117660831105052) (lf 270351) (lf 270351)) (node (lf 516153) (lf 954865381221548072) (lf 516153) (lf 516153)) (node (lf 1108007568553951430) (lf 1112510067527876678) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 16443547861) (lf 9445732846229017837588) (lf 16443547861) (lf 16443547861))) (node (node (lf 981886983952621706) (lf 12483387450) (lf 981886983952621706) (lf 981886983952621706)) (node (lf 68723839311917) (lf 8412670159695316156468) (lf 68723839311917) (lf 68723839311917)) (node (lf 105785658228184424664186958) (lf 8117306059743079727116) (lf 105785658228184424664186958) (lf 105785658228184424664186958)) (node (lf 9335178535360133824700) (lf 8191147090228696973344) (lf 9335178535360133824700) (lf 9335178535360133824700))) (node (node (lf 123705863954585) (lf 1144052853146370172) (lf 123705863954585) (lf 123705863954585)) (node (lf 106115288670369) (lf 139652339056726) (lf 106115288670369) (lf 106115288670369)) (node (lf 134705812644005) (lf 666610814739972110) (lf 134705812644005) (lf 134705812644005)) (node (lf 3277077) (lf 12617023548) (lf 3277077) (lf 3277077)))) (node (node (node (lf 2483134469) (lf 3359091) (lf 8707863110767084290118) (lf 2483134469)) (node (lf 131403384938639) (lf 1026943867054456860) (lf 131403384938639) (lf 131403384938639)) (node (lf 129757137707148) (lf 806234503990509600) (lf 129757137707148) (lf 129757137707148)) (node (lf 13503584176538450182222) (lf 5903651739295679725588) (lf 13503584176538450182222) (lf 13503584176538450182222))) (node (node (lf 29139004497941) (lf 13087522846) (lf 29139004497941) (lf 29139004497941)) (node (lf 2023615) (lf 15435874344) (lf 2023615) (lf 2023615)) (node (lf 8120868889) (lf 8190993956846249820172) (lf 8120868889) (lf 8120868889)) (node (lf 141303956185273) (lf 8560027925209495666714) (lf 141303956185273) (lf 141303956185273))) (node (node (lf 33537319477261) (lf 1008916277022687304) (lf 33537319477261) (lf 33537319477261)) (node (lf 139100905971885) (lf 125356808634426) (lf 139100905971885) (lf 139100905971885)) (node (lf 1843297) (lf 792710504794947596) (lf 1843297) (lf 1843297)) (node (lf 9445881521099733975230) (lf 8191246169420499304480) (lf 9445881521099733975230) (lf 9445881521099733975230))) (node (node (lf 29140078370853) (lf 1026907583170199580) (lf 29140078370853) (lf 29140078370853)) (node (lf 97926681115943860034904130) (lf 139654889193596) (lf 97926681115943860034904130) (lf 97926681115943860034904130)) (node (lf 131407277777063) (lf 6493974567954688507918) (lf 131407277777063) (lf 131407277777063)) (node (lf 3375413) (lf 122059079008326) (lf 3375413) (lf 3375413)))) (node (node (node (lf 13490135175) (lf 3383707) (lf 13490135175) (lf 13490135175)) (node (lf 4362477609) (lf 783713199668396062) (lf 4362477609) (lf 4362477609)) (node (lf 14966972559) (lf 135800692441124) (lf 14966972559) (lf 14966972559)) (node (lf 2007267) (lf 90169885884436) (lf 2007267) (lf 2007267))) (node (node (lf 116560313385109) (lf 900814492802809900) (lf 116560313385109) (lf 116560313385109)) (node (lf 12416622745) (lf 9150485875051465343020) (lf 12416622745) (lf 12416622745)) (node (lf 14967070875) (lf 8707529812508821061644) (lf 14967070875) (lf 14967070875)) (node (lf 17114816699) (lf 990876586591420442) (lf 17114816699) (lf 17114816699))) (node (node (lf 122606352326811) (lf 1135023667417153620) (lf 122606352326811) (lf 122606352326811)) (node (lf 12953575611) (lf 8265096218100487585864) (lf 12953575611) (lf 12953575611)) (node (lf 794657) (lf 999876089398984716) (lf 794657) (lf 794657)) (node (lf 141304359002361) (lf 127554355527716) (lf 141304359002361) (lf 141304359002361))) (node (node (lf 1368103) (lf 900814488306286620) (lf 1368103) (lf 1368103)) (node (lf 4899528773) (lf 98415686483980) (lf 4899528773) (lf 4899528773)) (node (lf 66527500738633) (lf 8191093037137563779086) (lf 66527500738633) (lf 66527500738633)) (node (lf 3195205) (lf 891809487940780080) (lf 3195205) (lf 3195205)))) (node (node (node (lf 13691363466) (lf 13087473688) (lf 13691363466) (lf 13691363466)) (node (lf 33538661720085) (lf 136350046027806) (lf 33538661720085) (lf 33538661720085)) (node (lf 5704818709) (lf 98418102403120) (lf 5704818709) (lf 5704818709)) (node (lf 8121131109) (lf 8191147083631627206676) (lf 8121131109) (lf 8121131109))) (node (node (lf 10268893333) (lf 878304193998700596) (lf 10268893333) (lf 10268893333)) (node (lf 1126004372998078618) (lf 139649520484396) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 139103322218715) (lf 87970325725196) (lf 139103322218715) (lf 139103322218715)) (node (lf 139105067180221) (lf 8560027928508030550048) (lf 139105067180221) (lf 139105067180221))) (node (node (lf 8191210140077751713934) (lf 1144037463741677664) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 96718788228421268288241712) (lf 123159530176596) (lf 96718788228421268288241712) (lf 96718788228421268288241712)) (node (lf 15504007331) (lf 8560289126291302236172) (lf 15504007331) (lf 15504007331)) (node (lf 3318163) (lf 8707755005684329529380) (lf 3318163) (lf 3318163))) (node (node (lf 26941055082509) (lf 837768490630152220) (lf 26941055082509) (lf 26941055082509)) (node (lf 876623) (lf 806234502782550030) (lf 876623) (lf 876623)) (node (lf 7449976939) (lf 8117360104038119899150) (lf 7449976939) (lf 7449976939)) (node (lf 3342673) (lf 891816085010546748) (lf 3342673) (lf 3342673))))) (node (node (node (node (lf 1138823) (lf 3408231) (lf 1062970465587003460) (lf 1138823)) (node (lf 1062952877965025444) (lf 13422362652) (lf 1062952877965025444) (lf 1062952877965025444)) (node (lf 761933) (lf 98416223354900) (lf 761933) (lf 761933)) (node (lf 139104127590573) (lf 8707754993589701623822) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 401421) (lf 1597468) (lf 401421) (lf 401421)) (node (lf 516119) (lf 963886874261880872) (lf 516119) (lf 516119)) (node (lf 9076798001593970114710) (lf 1112516666208354398) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 991351) (lf 6051252716781923729434) (lf 991351) (lf 991351))) (node (node (lf 18143888236557) (lf 954870336271843392) (lf 18143888236557) (lf 18143888236557)) (node (lf 68723570810909) (lf 125356405981236) (lf 68723570810909) (lf 68723570810909)) (node (lf 140202833862871) (lf 8781388846397831544844) (lf 140202833862871) (lf 140202833862871)) (node (lf 115457138711704186634747966) (lf 846764695439769632) (lf 115457138711704186634747966) (lf 115457138711704186634747966))) (node (node (lf 123156108132504) (lf 7896161310237346398232) (lf 123156108132504) (lf 123156108132504)) (node (lf 7121298999747529801888) (lf 9298194964217533874272) (lf 7121298999747529801888) (lf 7121298999747529801888)) (node (lf 1062977070778040484) (lf 8707529813608332689422) (lf 1062977070778040484) (lf 1062977070778040484)) (node (lf 3195163) (lf 127555966140476) (lf 3195163) (lf 3195163)))) (node (node (node (lf 4630814725) (lf 3424633) (lf 9445795924111591833670) (lf 4630814725)) (node (lf 1071953480082833550) (lf 1144037459110920220) (lf 1071953480082833550) (lf 1071953480082833550)) (node (lf 909391) (lf 1112485875721568288) (lf 909391) (lf 909391)) (node (lf 131407411994799) (lf 7305604288900155785236) (lf 131407411994799) (lf 131407411994799))) (node (node (lf 83417800140907063963435012) (lf 109960491499560) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 9076653869361316282518) (lf 8264925065921484406828) (lf 9076653869361316282518) (lf 9076653869361316282518)) (node (lf 12691900407449786056728) (lf 9445372553860781031436) (lf 12691900407449786056728) (lf 12691900407449786056728)) (node (lf 1121531563521933496) (lf 10335322138) (lf 1121531563521933496) (lf 1121531563521933496))) (node (node (lf 51129237020685) (lf 1135017070347386952) (lf 51129237020685) (lf 51129237020685)) (node (lf 1135012671898730668) (lf 139650460008506) (lf 1135012671898730668) (lf 1135012671898730668)) (node (lf 53332690051105) (lf 8560081960708442816524) (lf 53332690051105) (lf 53332690051105)) (node (lf 70927023841401) (lf 8191345248612301635616) (lf 70927023841401) (lf 70927023841401))) (node (node (lf 88255274378863047984037892) (lf 94560953106460) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 1630279) (lf 1112470481216372748) (lf 1630279) (lf 1630279)) (node (lf 131407143297191) (lf 8117288046444081840142) (lf 131407143297191) (lf 131407143297191)) (node (lf 3359031) (lf 127558113624156) (lf 3359031) (lf 3359031)))) (node (node (node (lf 13423018118) (lf 3309953) (lf 13423018118) (lf 13423018118)) (node (lf 105564995961004) (lf 7895981169550786134046) (lf 105564995961004) (lf 105564995961004)) (node (lf 1513262256589733960) (lf 1466436) (lf 1513262256589733960) (lf 1513262256589733960)) (node (lf 2023651) (lf 8191093040436098662420) (lf 2023651) (lf 2023651))) (node (node (lf 10671562903) (lf 1008900883859898412) (lf 10671562903) (lf 10671562903)) (node (lf 16711622809) (lf 9298113870836938735660) (lf 16711622809) (lf 16711622809)) (node (lf 68725987057755) (lf 6051225687487578062860) (lf 68725987057755) (lf 68725987057755)) (node (lf 2072701) (lf 8560280126788628873242) (lf 2072701) (lf 2072701))) (node (node (lf 122606352326799) (lf 14362894422) (lf 122606352326799) (lf 122606352326799)) (node (lf 12819325103) (lf 9298113886230101524552) (lf 12819325103) (lf 12819325103)) (node (lf 123710025212065) (lf 1152998479011282956) (lf 123710025212065) (lf 123710025212065)) (node (lf 141304358969537) (lf 792723698934480932) (lf 141304358969537) (lf 141304358969537))) (node (node (lf 15503515811) (lf 11543085084) (lf 15503515811) (lf 15503515811)) (node (lf 7047028807) (lf 990890333708189708) (lf 7047028807) (lf 7047028807)) (node (lf 13282196222757368004680) (lf 96766553096206) (lf 13282196222757368004680) (lf 13282196222757368004680)) (node (lf 3342661) (lf 1062946276330995760) (lf 3342661) (lf 3342661)))) (node (node (node (lf 81605370723245044522893318) (lf 107212987154460) (lf 81605370723245044522893318) (lf 81605370723245044522893318)) (node (lf 103916265447589) (lf 1008900880973791272) (lf 103916265447589) (lf 103916265447589)) (node (lf 134155184283858) (lf 135802303053884) (lf 134155184283858) (lf 134155184283858)) (node (lf 8389566549) (lf 8117414150532183326740) (lf 8389566549) (lf 8389566549))) (node (node (lf 12416393365) (lf 1008913530995081268) (lf 12416393365) (lf 12416393365)) (node (lf 35738222026781) (lf 9298113871936450363438) (lf 35738222026781) (lf 35738222026781)) (node (lf 139103322218701) (lf 7305631306099873546252) (lf 139103322218701) (lf 139103322218701)) (node (lf 141304224719037) (lf 96767761055776) (lf 141304224719037) (lf 141304224719037))) (node (node (lf 53328528793625) (lf 15436177510) (lf 53328528793625) (lf 53328528793625)) (node (lf 96718788228420168508112928) (lf 125358553464916) (lf 96718788228420168508112928) (lf 96718788228420168508112928)) (node (lf 59930430971941) (lf 8707908114877520871436) (lf 59930430971941) (lf 59930430971941)) (node (lf 3178765) (lf 9445723847825856102436) (lf 3178765) (lf 3178765))) (node (node (lf 59926672416781) (lf 12080021532) (lf 59926672416781) (lf 59926672416781)) (node (lf 1679555) (lf 806241099852414990) (lf 1679555) (lf 1679555)) (node (lf 15906726115) (lf 8781442890692871716878) (lf 15906726115) (lf 15906726115)) (node (lf 3178845) (lf 1071960072789721148) (lf 3178845) (lf 3178845))))) (node (node (node (node (lf 1204363) (lf 3244397) (lf 1071984262045827140) (lf 1204363)) (node (lf 8707709976289488437388) (lf 1026937269984591900) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 7315497029) (lf 1112518860265586708) (lf 7315497029) (lf 7315497029)) (node (lf 1135037413930598572) (lf 8707854072781503954958) (lf 1135037413930598572) (lf 1135037413930598572))) (node (node (lf 10134659219) (lf 138551552344092) (lf 10134659219) (lf 10134659219)) (node (lf 1515687) (lf 1135023662652096552) (lf 1515687) (lf 1515687)) (node (lf 8120967255) (lf 5903597691702104670220) (lf 8120967255) (lf 8120967255)) (node (lf 2040055) (lf 720660607338283034) (lf 2040055) (lf 2040055))) (node (node (lf 33537051025429) (lf 12886040640) (lf 33537051025429) (lf 33537051025429)) (node (lf 106115557187757) (lf 8265006138411358617658) (lf 106115557187757) (lf 106115557187757)) (node (lf 122610245099679) (lf 9395798028) (lf 122610245099679) (lf 122610245099679)) (node (lf 141304358887615) (lf 8560136014899087638560) (lf 141304358887615) (lf 141304358887615))) (node (node (lf 123158188531864) (lf 9150548914451132366872) (lf 123158188531864) (lf 123158188531864)) (node (lf 9445602264933327044768) (lf 9298276029010826690656) (lf 9445602264933327044768) (lf 9445602264933327044768)) (node (lf 1892455) (lf 6493947546356924235790) (lf 1892455) (lf 1892455)) (node (lf 3326235) (lf 13288128580) (lf 3326235) (lf 3326235)))) (node (node (node (lf 1237127) (lf 3187075) (lf 9445777921807710224476) (lf 1237127)) (node (lf 26941189365801) (lf 1144039658134208540) (lf 26941189365801) (lf 26941189365801)) (node (lf 5302181903) (lf 1112497970349654048) (lf 5302181903) (lf 5302181903)) (node (lf 1076488969238724782) (lf 6051252713483388846100) (lf 1076488969238724782) (lf 1076488969238724782))) (node (node (lf 83418980840616371656237060) (lf 125357412614184) (lf 83418980840616371656237060) (lf 83418980840616371656237060)) (node (lf 3825639449) (lf 6862999537914772619308) (lf 3825639449) (lf 3825639449)) (node (lf 6241869851) (lf 81373255860236) (lf 6241869851) (lf 6241869851)) (node (lf 8389615675) (lf 792718201376342042) (lf 8389615675) (lf 8389615675))) (node (node (lf 1302559) (lf 1008922877850550356) (lf 1302559) (lf 1302559)) (node (lf 4362592315) (lf 9298113881832055013440) (lf 4362592315) (lf 4362592315)) (node (lf 6510338081) (lf 846753700323491852) (lf 6510338081) (lf 6510338081)) (node (lf 70927023808577) (lf 8781650066171335786528) (lf 70927023808577) (lf 70927023808577))) (node (node (lf 125905692565667) (lf 123151745089564) (lf 125905692565667) (lf 125905692565667)) (node (lf 127007486189767) (lf 1112477078286237708) (lf 127007486189767) (lf 127007486189767)) (node (lf 9076870068535266164902) (lf 8781370833098833657870) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 3309885) (lf 127558247841886) (lf 3309885) (lf 3309885)))) (node (node (node (lf 221195) (lf 711652313336627224) (lf 221195) (lf 221195)) (node (lf 12886352044) (lf 8264979101420431556638) (lf 12886352044) (lf 12886352044)) (node (lf 14295916691) (lf 14899634270) (lf 14295916691) (lf 14295916691)) (node (lf 2056403) (lf 103364025614356) (lf 2056403) (lf 2056403))) (node (node (lf 14429642899) (lf 13087637548) (lf 14429642899) (lf 14429642899)) (node (lf 11585104751532957909018) (lf 123156845821996) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 68725987057693) (lf 693631312992616460) (lf 68725987057693) (lf 68725987057693)) (node (lf 70926889361469) (lf 9445795899922336022554) (lf 70926889361469) (lf 70926889361469))) (node (node (lf 122606218076303) (lf 1144031966183538774) (lf 122606218076303) (lf 122606218076303)) (node (lf 17114325167) (lf 125357748158536) (lf 17114325167) (lf 17114325167)) (node (lf 123709958095008) (lf 8707754992490189996044) (lf 123709958095008) (lf 123709958095008)) (node (lf 141304224555201) (lf 8707655926492527198244) (lf 141304224555201) (lf 141304224555201))) (node (node (lf 1035923583015338118) (lf 837765192095219740) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 860233) (lf 1112516660705427468) (lf 860233) (lf 860233)) (node (lf 128108608659657) (lf 120955809267726) (lf 128108608659657) (lf 128108608659657)) (node (lf 3260743) (lf 8560181059691454447664) (lf 3260743) (lf 3260743)))) (node (node (node (lf 927828394254614662) (lf 107213926793244) (lf 927828394254614662) (lf 927828394254614662)) (node (lf 134702859460773) (lf 837765192095219752) (lf 134702859460773) (lf 134702859460773)) (node (lf 1098999269653364884) (lf 108863664209988) (lf 1098999269653364884) (lf 1098999269653364884)) (node (lf 7852433461) (lf 999880487445495828) (lf 7852433461) (lf 7852433461))) (node (node (lf 32437673631771) (lf 1116999922052169780) (lf 32437673631771) (lf 32437673631771)) (node (lf 68723570860085) (lf 7084387492795500675124) (lf 68723570860085) (lf 68723570860085)) (node (lf 1135030266232520908) (lf 8707583855704349605900) (lf 1135030266232520908) (lf 1135030266232520908)) (node (lf 139104664527069) (lf 120957017227296) (lf 139104664527069) (lf 139104664527069))) (node (node (lf 35736342732825) (lf 16912572540) (lf 35736342732825) (lf 35736342732825)) (node (lf 106115691323553) (lf 138552693194836) (lf 106115691323553) (lf 106115691323553)) (node (lf 107598678076773038304280612) (lf 9445795892225754628108) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (node (lf 3293453) (lf 11811717168) (lf 3293453) (lf 3293453))) (node (node (lf 59927477723149) (lf 954865381221548060) (lf 59927477723149) (lf 59927477723149)) (node (lf 1695939) (lf 98415820701710) (lf 1695939) (lf 1695939)) (node (lf 1941613) (lf 8191201123528620867598) (lf 1941613) (lf 1941613)) (node (lf 3293533) (lf 8560181066288524214332) (lf 3293533) (lf 3293533))))) (node (node (node (node (lf 1597587) (lf 3260783) (lf 8560280150977884684358) (lf 1597587)) (node (lf 131403519221927) (lf 1144030862041055260) (lf 131403519221927) (lf 131403519221927)) (node (lf 7315496973) (lf 1112492472388780058) (lf 7315496973) (lf 7315496973)) (node (lf 1135037413527748780) (lf 8781650056275731136526) (lf 1135037413527748780) (lf 1135037413527748780))) (node (node (lf 14161207443) (lf 878307491057238046) (lf 14161207443) (lf 14161207443)) (node (lf 1466535) (lf 15033172008) (lf 1466535) (lf 1466535)) (node (lf 8120967253) (lf 6936615359831718608908) (lf 8120967253) (lf 8120967253)) (node (lf 2039929) (lf 8707583863400931000346) (lf 2039929) (lf 2039929))) (node (node (lf 51131384569883) (lf 1135012668542779456) (lf 51131384569883) (lf 51131384569883)) (node (lf 139100906021037) (lf 116560715481146) (lf 139100906021037) (lf 139100906021037)) (node (lf 9371954918371161194654) (lf 127552744914956) (lf 9371954918371161194654) (lf 9371954918371161194654)) (node (lf 140204578693311) (lf 1044923081460056096) (lf 140204578693311) (lf 140204578693311))) (node (node (lf 15235063971) (lf 900806791724777500) (lf 15235063971) (lf 15235063971)) (node (lf 1630403) (lf 136354877866086) (lf 1630403) (lf 1630403)) (node (lf 108203214782563297027211302) (lf 8117261024846317568014) (lf 108203214782563297027211302) (lf 108203214782563297027211302)) (node (lf 3457321) (lf 15838576708) (lf 3457321) (lf 3457321)))) (node (node (node (lf 11208351879) (lf 3416479) (lf 9445795937305731367006) (lf 11208351879)) (node (lf 4362477615) (lf 17046683676) (lf 4362477615) (lf 4362477615)) (node (lf 14966972615) (lf 1112516662047604768) (lf 14966972615) (lf 14966972615)) (node (lf 958563) (lf 7305631310497920057364) (lf 958563) (lf 958563))) (node (node (lf 98966248267922) (lf 878300894926897196) (lf 98966248267922) (lf 98966248267922)) (node (lf 8120705081) (lf 105564659515436) (lf 8120705081) (lf 8120705081)) (node (lf 16846135515) (lf 7305577262904345001996) (lf 16846135515) (lf 16846135515)) (node (lf 16980599003) (lf 846761396904886298) (lf 16980599003) (lf 16980599003))) (node (node (lf 52228882915343) (lf 14228676692) (lf 52228882915343) (lf 52228882915343)) (node (lf 4228341807) (lf 9298185939426093072448) (lf 4228341807) (lf 4228341807)) (node (lf 8657838173) (lf 8707709956493916209164) (lf 8657838173) (lf 8657838173)) (node (lf 70926889394241) (lf 103365099356196) (lf 70926889394241) (lf 70926889394241))) (node (node (lf 125355869642914) (lf 783720896249823260) (lf 125355869642914) (lf 125355869642914)) (node (lf 8486430125394151096454) (lf 16577036300) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 57731273498665) (lf 6936714440123032567822) (lf 57731273498665) (lf 57731273498665)) (node (lf 3440961) (lf 130857722298476) (lf 3440961) (lf 3440961)))) (node (node (node (lf 1155085) (lf 954870333587488792) (lf 1155085) (lf 1155085)) (node (lf 1532083) (lf 9150539910550412492830) (lf 1532083) (lf 1532083)) (node (lf 8043744303020015894674) (lf 15973376110) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 1728691) (lf 130851816718356) (lf 1728691) (lf 1728691))) (node (node (lf 1253401) (lf 1008913530592428078) (lf 1253401) (lf 1253401)) (node (lf 855787295844221082) (lf 9150611975841031946284) (lf 855787295844221082) (lf 855787295844221082)) (node (lf 105181121531399715726917660) (lf 8707556834106585333772) (lf 105181121531399715726917660) (lf 105181121531399715726917660)) (node (lf 141304224768237) (lf 738678304382681120) (lf 141304224768237) (lf 141304224768237))) (node (node (lf 8191075032088930599054) (lf 1117015865977405536) (lf 8191075032088930599054) (lf 8191075032088930599054)) (node (lf 70922862567473) (lf 139651399532616) (lf 70922862567473) (lf 70922862567473)) (node (lf 6913040483) (lf 8560280119092047478796) (lf 6913040483) (lf 6913040483)) (node (lf 9482770506747171569856) (lf 1062939679261229092) (lf 9482770506747171569856) (lf 9482770506747171569856))) (node (node (lf 10920940896786848227366) (lf 1026916379263352860) (lf 10920940896786848227366) (lf 10920940896786848227366)) (node (lf 745549) (lf 1112519959240359948) (lf 745549) (lf 745549)) (node (lf 128108541542600) (lf 130851414065166) (lf 128108541542600) (lf 128108541542600)) (node (lf 3211601) (lf 8781641067768174051376) (lf 3211601) (lf 3211601)))) (node (node (node (lf 2214715405) (lf 107215269134364) (lf 2214715405) (lf 2214715405)) (node (lf 9002857885867424759972) (lf 11677319208) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 5839052823) (lf 129754385449028) (lf 5839052823) (lf 5839052823)) (node (lf 16712114357) (lf 8191345242015231868948) (lf 16712114357) (lf 16712114357))) (node (node (lf 102815008776339) (lf 878307492936286266) (lf 102815008776339) (lf 102815008776339)) (node (lf 35738221977645) (lf 8412580087702768582708) (lf 35738221977645) (lf 35738221977645)) (node (lf 69825498701911) (lf 6493992581253686394892) (lf 69825498701911) (lf 69825498701911)) (node (lf 9445872513900345131228) (lf 130852622024736) (lf 9445872513900345131228) (lf 9445872513900345131228))) (node (node (lf 6509830169) (lf 1135043454868357240) (lf 6509830169) (lf 6509830169)) (node (lf 106115557171361) (lf 123159664394326) (lf 106115557171361) (lf 106115557171361)) (node (lf 128108474425509) (lf 6051198666989325418510) (lf 128108474425509) (lf 128108474425509)) (node (lf 3326223) (lf 127555160834096) (lf 3326223) (lf 3326223))) (node (node (lf 103915728511117) (lf 1116994970222805020) (lf 103915728511117) (lf 103915728511117)) (node (lf 1794243) (lf 1062947927880466446) (lf 1794243) (lf 1794243)) (node (lf 13429788191944845590572) (lf 990869989521653774) (lf 13429788191944845590572) (lf 13429788191944845590572)) (node (lf 3277151) (lf 8560280145480326545468) (lf 3277151) (lf 3277151)))))) (node (node (node (node (node (lf 90119) (lf 3457381) (lf 1153030364848504900) (lf 90119)) (node (lf 130303739076749) (lf 954873077803057180) (lf 130303739076749) (lf 130303739076749)) (node (lf 8634058124478226382986) (lf 1112479277846396948) (lf 8634058124478226382986) (lf 8634058124478226382986)) (node (lf 139104127639781) (lf 1152999578522910734) (lf 139104127639781) (lf 139104127639781))) (node (node (lf 401423) (lf 123154631229468) (lf 401423) (lf 401423)) (node (lf 466983) (lf 12482723880) (lf 466983) (lf 466983)) (node (lf 1108007568553951382) (lf 1062958375723958342) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 16443547829) (lf 8707908119275567382548) (lf 16443547829) (lf 16443547829))) (node (node (lf 981886983751221386) (lf 13087752250) (lf 981886983751221386) (lf 981886983751221386)) (node (lf 68723839311901) (lf 116560312827956) (lf 68723839311901) (lf 68723839311901)) (node (lf 105784551419033653416149022) (lf 8191093036038052151308) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (node (lf 9445872510601273245884) (lf 8560081971703559094304) (lf 9445872510601273245884) (lf 9445872510601273245884))) (node (node (lf 123708011454623) (lf 1144052856904466556) (lf 123708011454623) (lf 123708011454623)) (node (lf 141300197695665) (lf 125359358771296) (lf 141300197695665) (lf 141300197695665)) (node (lf 134706081079461) (lf 7305577264003856629774) (lf 134706081079461) (lf 134706081079461)) (node (lf 3408153) (lf 108864268189756) (lf 3408153) (lf 3408153)))) (node (node (node (lf 4630618117) (lf 3252619) (lf 8781650087062056714310) (lf 4630618117)) (node (lf 131404458745999) (lf 15033171996) (lf 131404458745999) (lf 131404458745999)) (node (lf 1695823) (lf 1112479278651703328) (lf 1695823) (lf 1695823)) (node (lf 13503516619794991923246) (lf 6493947549655459119124) (lf 13503516619794991923246) (lf 13503516619794991923246))) (node (node (lf 46731190542357) (lf 1144021518340046878) (lf 46731190542357) (lf 46731190542357)) (node (lf 1368215) (lf 16643981352) (lf 1368215) (lf 1368215)) (node (lf 8120967241) (lf 8559928838321111941132) (lf 8120967241) (lf 8120967241)) (node (lf 1153058410315284712) (lf 8707601877799440515098) (lf 1153058410315284712) (lf 1153058410315284712))) (node (node (lf 51129505521677) (lf 13422911560) (lf 51129505521677) (lf 51129505521677)) (node (lf 864795044787683500) (lf 126456320278586) (lf 864795044787683500) (lf 864795044787683500)) (node (lf 6510338141) (lf 7305703363693911605260) (lf 6510338141) (lf 6510338141)) (node (lf 9445881518900173848766) (lf 8707755003485306273824) (lf 9445881518900173848766) (lf 9445881518900173848766))) (node (node (lf 55528357437477) (lf 10603446300) (lf 55528357437477) (lf 55528357437477)) (node (lf 97926090784102505085681668) (lf 806222408020246540) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 128108608413863) (lf 6936696425724523053070) (lf 128108608413863) (lf 128108608413863)) (node (lf 3391797) (lf 129755660517446) (lf 3391797) (lf 3391797)))) (node (node (node (lf 1245318) (lf 3441023) (lf 1245318) (lf 1245318)) (node (lf 11215908654132681343016) (lf 954849988058611742) (lf 11215908654132681343016) (lf 11215908654132681343016)) (node (lf 16040714383) (lf 1112510065246175268) (lf 16040714383) (lf 16040714383)) (node (lf 2007251) (lf 6493992585651732906004) (lf 2007251) (lf 2007251))) (node (node (lf 2080579607) (lf 954857688331354156) (lf 2080579607) (lf 2080579607)) (node (lf 16711622837) (lf 8265096202707324796972) (lf 16711622837) (lf 16711622837)) (node (lf 14698569883) (lf 8781316788803793485836) (lf 14698569883) (lf 14698569883)) (node (lf 16846250171) (lf 1044919782925172762) (lf 16846250171) (lf 16846250171))) (node (node (lf 88521357582479) (lf 1144030866671910996) (lf 88521357582479) (lf 88521357582479)) (node (lf 12953575599) (lf 8412670170690432434248) (lf 12953575599) (lf 12953575599)) (node (lf 8657838113) (lf 1044912086343778316) (lf 8657838113) (lf 8657838113)) (node (lf 141304359002337) (lf 129753378816036) (lf 141304359002337) (lf 141304359002337))) (node (node (lf 3154452519) (lf 954857684640038940) (lf 3154452519) (lf 3154452519)) (node (lf 4899528773) (lf 135799081828364) (lf 4899528773) (lf 4899528773)) (node (lf 66527500738601) (lf 8560027918612425900046) (lf 66527500738601) (lf 66527500738601)) (node (lf 3227973) (lf 990888681219326000) (lf 3227973) (lf 3227973)))) (node (node (node (lf 112161729912970) (lf 1116999920173121560) (lf 112161729912970) (lf 112161729912970)) (node (lf 93091568025198314593337380) (lf 138549069316126) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 51132995510293) (lf 135801497747504) (lf 51132995510293) (lf 51132995510293)) (node (lf 8121131093) (lf 8560081965106489327636) (lf 8121131093) (lf 8121131093))) (node (node (lf 10805780631) (lf 878307492533633076) (lf 10805780631) (lf 10805780631)) (node (lf 1548349) (lf 9372062976718496792620) (lf 1548349) (lf 1548349)) (node (lf 139103053766869) (lf 6493974566855176880140) (lf 139103053766869) (lf 139103053766869)) (node (lf 139105067049149) (lf 8707601881097975398432) (lf 139105067049149) (lf 139105067049149))) (node (node (lf 1318945) (lf 15301959780) (lf 1318945) (lf 1318945)) (node (lf 96718788228421268288241696) (lf 9150593983432754987092) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 8634112179769926238370) (lf 8707863078881247084556) (lf 8634112179769926238370) (lf 8634112179769926238370)) (node (lf 3514795) (lf 8191345250811324891172) (lf 3514795) (lf 3514795))) (node (node (lf 59926672416805) (lf 864790088797028380) (lf 59926672416805) (lf 59926672416805)) (node (lf 876635) (lf 1112479277443743758) (lf 876635) (lf 876635)) (node (lf 7315742819) (lf 8191147080333092323342) (lf 7315742819) (lf 7315742819)) (node (lf 3211609) (lf 990895278289092668) (lf 3211609) (lf 3211609))))) (node (node (node (node (lf 1204359) (lf 3309929) (lf 1153042459476590660) (lf 1204359)) (node (lf 1062946280693858444) (lf 1117002666804314140) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 893005) (lf 135799618699284) (lf 893005) (lf 893005)) (node (lf 130307497500845) (lf 8781541969884674048014) (lf 130307497500845) (lf 130307497500845))) (node (node (lf 401441) (lf 136348770959388) (lf 401441) (lf 401441)) (node (lf 93696104730989123072213014) (lf 1008922871206674472) (lf 93696104730989123072213014) (lf 93696104730989123072213014)) (node (lf 6510272597) (lf 1153057310131617900) (lf 6510272597) (lf 6510272597)) (node (lf 1040503) (lf 87971265249306) (lf 1040503) (lf 1040503))) (node (node (lf 33537319477275) (lf 963877535526600768) (lf 33537319477275) (lf 33537319477275)) (node (lf 68723570745373) (lf 9298185932829023305780) (lf 68723570745373) (lf 68723570745373)) (node (lf 123710025162911) (lf 9445471633052583362572) (lf 123710025162911) (lf 123710025162911)) (node (lf 115457138711704186634616894) (lf 7305757417884556427296) (lf 115457138711704186634616894) (lf 115457138711704186634616894))) (node (node (lf 1008911880453079192) (lf 8265096191712208519192) (lf 1008911880453079192) (lf 1008911880453079192)) (node (lf 9445602264933595545776) (lf 136354475212896) (lf 9445602264933595545776) (lf 9445602264933595545776)) (node (lf 1099005867797004452) (lf 9445399576558056931342) (lf 1099005867797004452) (lf 1099005867797004452)) (node (lf 3244315) (lf 129754989428796) (lf 3244315) (lf 3244315)))) (node (node (node (lf 1105927) (lf 3449251) (lf 8707863122861712195676) (lf 1105927)) (node (lf 1071961176731410574) (lf 15301640220) (lf 1071961176731410574) (lf 1071961176731410574)) (node (lf 647183) (lf 846775146974248992) (lf 647183) (lf 647183)) (node (lf 140203773452463) (lf 8117261028144852451348) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 83418980732527781374738436) (lf 116557561364520) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 1515577) (lf 95669054717996) (lf 1515577) (lf 1515577)) (node (lf 12691900407449651839000) (lf 5682263784414951669772) (lf 12691900407449651839000) (lf 12691900407449651839000)) (node (lf 1153058410315186360) (lf 122056126218266) (lf 1153058410315186360) (lf 1153058410315186360))) (node (node (lf 51131384569877) (lf 963886881576763476) (lf 51131384569877) (lf 51131384569877)) (node (lf 1135011022429913260) (lf 109964048269376) (lf 1135011022429913260) (lf 1135011022429913260)) (node (lf 794719) (lf 8707655913298387664908) (lf 794719) (lf 794719)) (node (lf 70927023841377) (lf 8560280130087163756576) (lf 70927023841377) (lf 70927023841377))) (node (node (lf 88255274414894044026257412) (lf 95660598951964) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 98531217821735768226848834) (lf 806229005090111500) (lf 98531217821735768226848834) (lf 98531217821735768226848834)) (node (lf 9076870068535266394310) (lf 8191075022739054264334) (lf 9076870068535266394310) (lf 9076870068535266394310)) (node (lf 3359035) (lf 129757136912476) (lf 3359035) (lf 3359035)))) (node (node (node (lf 1638552) (lf 117660831105035) (lf 1638552) (lf 1638552)) (node (lf 11879694508) (lf 8264916051025648255006) (lf 11879694508) (lf 11879694508)) (node (lf 5839167571) (lf 2023492) (lf 5839167571) (lf 5839167571)) (node (lf 2023635) (lf 8707601874500905631764) (lf 2023635) (lf 2023635))) (node (node (lf 10268893319) (lf 1008913530458210348) (lf 10268893319) (lf 10268893319)) (node (lf 1116998273120764056) (lf 8265105209906579554348) (lf 1116998273120764056) (lf 1116998273120764056)) (node (lf 51133398294557) (lf 84671790792716) (lf 51133398294557) (lf 51133398294557)) (node (lf 70926889607277) (lf 8707854079378573721626) (lf 70926889607277) (lf 70926889607277))) (node (node (lf 122608365609119) (lf 1117010364661170262) (lf 122608365609119) (lf 122608365609119)) (node (lf 12819325087) (lf 9150548940839411433544) (lf 12819325087) (lf 12819325087)) (node (lf 141302345490593) (lf 8117459182130410602508) (lf 141302345490593) (lf 141302345490593)) (node (lf 141304358772929) (lf 7305703376888051138596) (lf 141304358772929) (lf 141304358772929))) (node (node (lf 11745419399) (lf 1116987273641295900) (lf 11745419399) (lf 11745419399)) (node (lf 7047028807) (lf 1112510063635562508) (lf 7047028807) (lf 7047028807)) (node (lf 13282128667113555558440) (lf 103363622961166) (lf 13282128667113555558440) (lf 13282128667113555558440)) (node (lf 3162439) (lf 1071953475719954480) (lf 3162439) (lf 3162439)))) (node (node (node (lf 113811198697607) (lf 9328459804) (lf 113811198697607) (lf 113811198697607)) (node (lf 103916265447573) (lf 11543085096) (lf 103916265447573) (lf 103916265447573)) (node (lf 120960574963860) (lf 1112497972228702268) (lf 120960574963860) (lf 120960574963860)) (node (lf 8389566517) (lf 8560136008302017871892) (lf 8389566517) (lf 8389566517))) (node (node (lf 12416458905) (lf 1026927929504596020) (lf 12416458905) (lf 12416458905)) (node (lf 68723839311931) (lf 123156980039726) (lf 68723839311931) (lf 68723839311931)) (node (lf 9298167940976811344076) (lf 8117288045344570212364) (lf 9298167940976811344076) (lf 9298167940976811344076)) (node (lf 141304224653533) (lf 103364830920736) (lf 141304224653533) (lf 141304224653533))) (node (node (lf 6509830175) (lf 15436636262) (lf 6509830175) (lf 6509830175)) (node (lf 106115691421873) (lf 9298185950421209350228) (lf 106115691421873) (lf 106115691421873)) (node (lf 57731139018789) (lf 8781695091172493295628) (lf 57731139018789) (lf 57731139018789)) (node (lf 3195149) (lf 8707863092075386617892) (lf 3195149) (lf 3195149))) (node (node (lf 33538124849165) (lf 1135006070465789980) (lf 33538124849165) (lf 33538124849165)) (node (lf 1794253) (lf 1112485874513608718) (lf 1794253) (lf 1794253)) (node (lf 16846266603) (lf 846754799835119630) (lf 16846266603) (lf 16846266603)) (node (lf 3195229) (lf 1153024867290349628) (lf 3195229) (lf 3195229))))) (node (node (node (node (lf 1335435) (lf 3260781) (lf 1153049056546455620) (lf 1335435)) (node (lf 1433647) (lf 14227767324) (lf 1433647) (lf 1433647)) (node (lf 5167947789) (lf 806232304564568090) (lf 5167947789) (lf 5167947789)) (node (lf 1067481769849749676) (lf 9445723835731228196878) (lf 1067481769849749676) (lf 1067481769849749676))) (node (node (lf 10403094675) (lf 139651063988252) (lf 10403094675) (lf 10403094675)) (node (lf 1515671) (lf 1008923970718318632) (lf 1515671) (lf 1515671)) (node (lf 6510272537) (lf 6051171644292049518604) (lf 6510272537) (lf 6510272537)) (node (lf 2089207) (lf 7305631313796454940698) (lf 2089207) (lf 2089207))) (node (node (lf 51129237069845) (lf 13087801408) (lf 51129237069845) (lf 51129237069845)) (node (lf 139101174472891) (lf 105565599039546) (lf 139101174472891) (lf 139101174472891)) (node (lf 140202699579551) (lf 108861046964236) (lf 140202699579551) (lf 140202699579551)) (node (lf 141304358756543) (lf 8781496943784004911136) (lf 141304358756543) (lf 141304358756543))) (node (node (lf 1335331) (lf 9150593950447406153752) (lf 1335331) (lf 1335331)) (node (lf 9445602263833815416992) (lf 9372063005305799114848) (lf 9445602263833815416992) (lf 9445602263833815416992)) (node (lf 61029942616135) (lf 6936669404126758780942) (lf 61029942616135) (lf 61029942616135)) (node (lf 3391773) (lf 14764703812) (lf 3391773) (lf 3391773)))) (node (node (node (lf 1368199) (lf 3219847) (lf 8781713149551467921500) (lf 1368199)) (node (lf 3288719405) (lf 15435874332) (lf 3288719405) (lf 3288719405)) (node (lf 7449862223) (lf 990890335050367008) (lf 7449862223) (lf 7449862223)) (node (lf 1144045712696787118) (lf 87970862596116) (lf 1144045712696787118) (lf 1144045712696787118))) (node (node (lf 99516071190675) (lf 1138728) (lf 99516071190675) (lf 99516071190675)) (node (lf 8120639541) (lf 7084360466799689891884) (lf 8120639541) (lf 8120639541)) (node (lf 6376087579) (lf 6493920523659648335884) (lf 6376087579) (lf 6376087579)) (node (lf 8523833403) (lf 7305703371390492999706) (lf 8523833403) (lf 8523833403))) (node (node (lf 18144022454287) (lf 1026937269984591883) (lf 18144022454287) (lf 18144022454287)) (node (lf 4362592303) (lf 123158187999296) (lf 4362592303) (lf 4362592303)) (node (lf 794717) (lf 7305757406889440149516) (lf 794717) (lf 794717)) (node (lf 70927023611969) (lf 9445732852826087604256) (lf 70927023611969) (lf 70927023611969))) (node (node (lf 125906229436579) (lf 125351036780572) (lf 125906229436579) (lf 125906229436579)) (node (lf 127008023060679) (lf 806234502648332300) (lf 127008023060679) (lf 127008023060679)) (node (lf 9076870067985174806694) (lf 9445453619753585475598) (lf 9076870067985174806694) (lf 9076870067985174806694)) (node (lf 3350935) (lf 129757271130206) (lf 3350935) (lf 3350935)))) (node (node (node (lf 1155211) (lf 878300893584719896) (lf 1155211) (lf 1155211)) (node (lf 434227) (lf 8265096195010743402526) (lf 434227) (lf 434227)) (node (lf 14698602707) (lf 16577708126) (lf 14698602707) (lf 14698602707)) (node (lf 2056371) (lf 9932668948) (lf 2056371) (lf 2056371))) (node (node (lf 10671546503) (lf 1116987274916986924) (lf 10671546503) (lf 10671546503)) (node (lf 138001528627387) (lf 9298167914032467279916) (lf 138001528627387) (lf 138001528627387)) (node (lf 68725718556701) (lf 8117261023746805940236) (lf 68725718556701) (lf 68725718556701)) (node (lf 68726792364093) (lf 90170691190816) (lf 68726792364093) (lf 68726792364093))) (node (node (lf 122606218043535) (lf 15033524320) (lf 122606218043535) (lf 122606218043535)) (node (lf 17114325151) (lf 126457259802696) (lf 17114325151) (lf 17114325151)) (node (lf 1153045214564941984) (lf 8781541968785162420236) (lf 1153045214564941984) (lf 1153045214564941984)) (node (lf 141303956119745) (lf 8781442902787499622436) (lf 141303956119745) (lf 141303956119745))) (node (node (lf 57727649128485) (lf 900815587817930780) (lf 57727649128485) (lf 57727649128485)) (node (lf 15638012103) (lf 1062947927746248716) (lf 15638012103) (lf 15638012103)) (node (lf 136904835915977) (lf 122055320911886) (lf 136904835915977) (lf 136904835915977)) (node (lf 3162443) (lf 8191345257408394657840) (lf 3162443) (lf 3162443)))) (node (node (node (lf 927837190347636870) (lf 102263909990428) (lf 927837190347636870) (lf 927837190347636870)) (node (lf 134702859460757) (lf 954858784151683112) (lf 134702859460757) (lf 134702859460757)) (node (lf 134155184283796) (lf 135804450734148) (lf 134155184283796) (lf 134155184283796)) (node (lf 16980582645) (lf 1044916484390289428) (lf 16980582645) (lf 16980582645))) (node (node (lf 50029859676187) (lf 1135014320561684532) (lf 50029859676187) (lf 50029859676187)) (node (lf 33539064438813) (lf 8264979113515059462196) (lf 33539064438813) (lf 33539064438813)) (node (lf 1135028616763703500) (lf 8781370831999322030092) (lf 1135028616763703500) (lf 1135028616763703500)) (node (lf 139104664527037) (lf 122056528871456) (lf 139104664527037) (lf 139104664527037))) (node (node (lf 4362346525) (lf 16913031292) (lf 4362346525) (lf 4362346525)) (node (lf 141300197744817) (lf 139652204838996) (lf 141300197744817) (lf 141300197744817)) (node (lf 107598382910851810972958756) (lf 9445804899425009385484) (lf 107598382910851810972958756) (lf 107598382910851810972958756)) (node (lf 3326221) (lf 108863462883376) (lf 3326221) (lf 3326221))) (node (node (lf 103915728511141) (lf 1008908577555300380) (lf 103915728511141) (lf 103915728511141)) (node (lf 1794255) (lf 1112497969141694478) (lf 1794255) (lf 1794255)) (node (lf 68726792478821) (lf 8707709957593427836942) (lf 68726792478821) (lf 68726792478821)) (node (lf 3162463) (lf 8707755018878469062716) (lf 3162463) (lf 3162463))))) (node (node (node (node (lf 1597603) (lf 3285391) (lf 8707854103567829532742) (lf 1597603)) (node (lf 105015240155279) (lf 1008923970718318620) (lf 105015240155279) (lf 105015240155279)) (node (lf 15906611405) (lf 98416626008090) (lf 15906611405) (lf 15906611405)) (node (lf 1957999) (lf 9445732842930482954254) (lf 1957999) (lf 1957999))) (node (node (lf 14161240211) (lf 954870333990141982) (lf 14161240211) (lf 14161240211)) (node (lf 1466519) (lf 1117015860944044072) (lf 1466519) (lf 1466519)) (node (lf 6510256153) (lf 639588117464072204) (lf 6510256153) (lf 6510256153)) (node (lf 8658034793) (lf 90170288537626) (lf 8658034793) (lf 8658034793))) (node (node (lf 18143888187405) (lf 1135014321366990912) (lf 18143888187405) (lf 18143888187405)) (node (lf 106115557138605) (lf 9150539925943575281722) (lf 106115557138605) (lf 106115557138605)) (node (lf 9371954918371161129118) (lf 129751768203276) (lf 9371954918371161129118) (lf 9371954918371161129118)) (node (lf 140203773386943) (lf 1062937480237973536) (lf 140203773386943) (lf 140203773386943))) (node (node (lf 15235080355) (lf 954849988058529820) (lf 15235080355) (lf 15235080355)) (node (lf 1728707) (lf 138553901154406) (lf 1728707) (lf 1728707)) (node (lf 131407277777123) (lf 9445426598155821203470) (lf 131407277777123) (lf 131407277777123)) (node (lf 3506473) (lf 15972810820) (lf 3506473) (lf 3506473)))) (node (node (node (lf 13355835527) (lf 3441021) (lf 13355835527) (lf 13355835527)) (node (lf 35737416605737) (lf 1135043453861691420) (lf 35737416605737) (lf 35737416605737)) (node (lf 16040714439) (lf 12013830180) (lf 16040714439) (lf 16040714439)) (node (lf 111830139851395718072385586) (lf 8117288049742616723476) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 116558434312338) (lf 837764098019508268) (lf 116558434312338) (lf 116558434312338)) (node (lf 3825541145) (lf 7822320301741961707564) (lf 3825541145) (lf 3825541145)) (node (lf 14832853147) (lf 8117234002149041668108) (lf 14832853147) (lf 14832853147)) (node (lf 16980598971) (lf 8117414153830718210074) (lf 16980598971) (lf 16980598971))) (node (node (lf 88521357615255) (lf 1117009265149542484) (lf 88521357615255) (lf 88521357615255)) (node (lf 4228341791) (lf 136352327729216) (lf 4228341791) (lf 4228341791)) (node (lf 6510321697) (lf 8781496932788888633356) (lf 6510321697) (lf 6510321697)) (node (lf 70926620958785) (lf 11006410788) (lf 70926620958785) (lf 70926620958785))) (node (node (lf 125356406513826) (lf 810742494416699420) (lf 125356406513826) (lf 125356406513826)) (node (lf 8486466154191170060422) (lf 806241099718197260) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 66527500755017) (lf 738668408778031118) (lf 66527500755017) (lf 66527500755017)) (node (lf 3522881) (lf 140753461313646) (lf 3522881) (lf 3522881)))) (node (node (node (lf 3020136461) (lf 963877532842246168) (lf 3020136461) (lf 3020136461)) (node (lf 1466531) (lf 9298113863140357341214) (lf 1466531) (lf 1466531)) (node (lf 1744981) (lf 16577839214) (lf 1744981) (lf 1744981)) (node (lf 9224480056518695862450) (lf 792714902841458708) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 2214797333) (lf 11678081070) (lf 2214797333) (lf 2214797333)) (node (lf 1126004373065261234) (lf 9298185928430976794668) (lf 1126004373065261234) (lf 1126004373065261234)) (node (lf 105181121517887267174711324) (lf 8781343810401557757964) (lf 105181121517887267174711324) (lf 105181121517887267174711324)) (node (lf 141304224768221) (lf 7305649331493499338784) (lf 141304224768221) (lf 141304224768221))) (node (node (lf 8191210140627843104918) (lf 1135030260728823904) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 70922862567457) (lf 8265105231896812109908) (lf 70922862567457) (lf 70922862567457)) (node (lf 15504023779) (lf 8707854071681992327180) (lf 15504023779) (lf 15504023779)) (node (lf 1157564759124213952) (lf 1071946878650187812) (lf 1157564759124213952) (lf 1157564759124213952))) (node (node (lf 10920940896786848227364) (lf 11677319196) (lf 10920940896786848227364) (lf 10920940896786848227364)) (node (lf 876621) (lf 1153057303689166860) (lf 876621) (lf 876621)) (node (lf 136355080093896) (lf 140747018862606) (lf 136355080093896) (lf 136355080093896)) (node (lf 3244369) (lf 9445723854422925869104) (lf 3244369) (lf 3244369)))) (node (node (node (lf 3288457229) (lf 116557561364508) (lf 3288457229) (lf 3288457229)) (node (lf 9002857885867424759956) (lf 1116988373152940072) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 122609976631495) (lf 135805524607044) (lf 122609976631495) (lf 122609976631495)) (node (lf 16980549861) (lf 8560280123490093989908) (lf 16980549861) (lf 16980549861))) (node (node (lf 120409073901723) (lf 954870335869190202) (lf 120409073901723) (lf 120409073901723)) (node (lf 35738221977629) (lf 105565196386356) (lf 35738221977629) (lf 35738221977629)) (node (lf 53332690001951) (lf 6936714439023520940044) (lf 53332690001951) (lf 53332690001951)) (node (lf 9445872513900345131196) (lf 140748226822176) (lf 9445872513900345131196) (lf 9445872513900345131196))) (node (node (lf 53330676293657) (lf 1135043458626453624) (lf 53330676293657) (lf 53330676293657)) (node (lf 106115557105825) (lf 9150593984532266614870) (lf 106115557105825) (lf 106115557105825)) (node (lf 130307497681061) (lf 81373390077966) (lf 130307497681061) (lf 130307497681061)) (node (lf 3490065) (lf 129754184122416) (lf 3490065) (lf 3490065))) (node (node (lf 130304812916909) (lf 1135009369000722460) (lf 130304812916909) (lf 130304812916909)) (node (lf 1925315) (lf 1112518859862933518) (lf 1925315) (lf 1925315)) (node (lf 13429720636300764741676) (lf 999877188910612494) (lf 13429720636300764741676) (lf 13429720636300764741676)) (node (lf 3318163) (lf 8707854098070271393852) (lf 3318163) (lf 3318163)))))) (node (node (node (node (node (lf 155655) (lf 3539301) (lf 999920069864292420) (lf 155655)) (node (lf 130304812884109) (lf 1008916274136809500) (lf 130304812884109) (lf 130304812884109)) (node (lf 1679437) (lf 12013699092) (lf 1679437) (lf 1679437)) (node (lf 139104127639725) (lf 8117459183229922230286) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 3288604685) (lf 123158389325852) (lf 3288604685) (lf 3288604685)) (node (lf 466967) (lf 12885426216) (lf 466967) (lf 466967)) (node (lf 1108003719927611542) (lf 1112518863621029958) (lf 1108003719927611542) (lf 1108003719927611542)) (node (lf 16443416757) (lf 8781713109969049321492) (lf 16443416757) (lf 16443416757))) (node (node (lf 8043618172539877081226) (lf 1135009370007896122) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 33538661785629) (lf 123157382692916) (lf 33538661785629) (lf 33538661785629)) (node (lf 105785658228184424664121374) (lf 8560027917512914272268) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (node (lf 2089087) (lf 8707655924293503942688) (lf 2089087) (lf 2089087))) (node (node (lf 123708011454617) (lf 10200776728) (lf 123708011454617) (lf 123708011454617)) (node (lf 141300197695649) (lf 9298185957018279116896) (lf 141300197695649) (lf 141300197695649)) (node (lf 1099008067021611234) (lf 8117234003248553295886) (lf 1099008067021611234) (lf 1099008067021611234)) (node (lf 3490073) (lf 120958896275516) (lf 3490073) (lf 3490073)))) (node (node (node (lf 2483200005) (lf 3375481) (lf 9445777909713082318918) (lf 2483200005)) (node (lf 855780697969049742) (lf 1117015860944044060) (lf 855780697969049742) (lf 855780697969049742)) (node (lf 647239) (lf 12013797408) (lf 647239) (lf 647239)) (node (lf 13503584176538449985582) (lf 6936669407425293664276) (lf 13503584176538449985582) (lf 13503584176538449985582))) (node (node (lf 46732801155093) (lf 107213926793256) (lf 46732801155093) (lf 46732801155093)) (node (lf 2023591) (lf 16912449576) (lf 2023591) (lf 2023591)) (node (lf 8120967193) (lf 8707502790911056789516) (lf 8120967193) (lf 8120967193)) (node (lf 9445854497302812360888) (lf 96767358402586) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 51131384602653) (lf 13423370312) (lf 51131384602653) (lf 51131384602653)) (node (lf 9298023808194401697964) (lf 136351925076026) (lf 9298023808194401697964) (lf 9298023808194401697964)) (node (lf 6510338141) (lf 8117360102938608271372) (lf 6510338141) (lf 6510338141)) (node (lf 9408965512754617893054) (lf 8781541979780278698016) (lf 9408965512754617893054) (lf 9408965512754617893054))) (node (node (lf 55528894308389) (lf 1116979577059786780) (lf 55528894308389) (lf 55528894308389)) (node (lf 97926681079912863791333380) (lf 1112467182681440268) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 131407143526599) (lf 720654010268516366) (lf 131407143526599) (lf 131407143526599)) (node (lf 3473717) (lf 130855172161606) (lf 3473717) (lf 3473717)))) (node (node (node (lf 13423018118) (lf 3539327) (lf 13423018118) (lf 13423018118)) (node (lf 106114751783085) (lf 1008893184392364062) (lf 106114751783085) (lf 106114751783085)) (node (lf 1071978770998018190) (lf 12013928496) (lf 1071978770998018190) (lf 1071978770998018190)) (node (lf 2007219) (lf 738671707312914452) (lf 2007219) (lf 2007219))) (node (node (lf 5838725143) (lf 954870334929666092) (lf 5838725143) (lf 5838725143)) (node (lf 12953526425) (lf 8412670155297269645356) (lf 12953526425) (lf 12953526425)) (node (lf 16846119067) (lf 9445399575458545303564) (lf 16846119067) (lf 16846119067)) (node (lf 16846119099) (lf 1071941381092048922) (lf 16846119099) (lf 16846119099))) (node (node (lf 122606352326807) (lf 1008923970718318603) (lf 122606352326807) (lf 122606352326807)) (node (lf 12953575583) (lf 116561655005256) (lf 12953575583) (lf 12953575583)) (node (lf 8657838113) (lf 1062926485121695756) (lf 8657838113) (lf 8657838113)) (node (lf 141304359002305) (lf 130852890460196) (lf 141304359002305) (lf 141304359002305))) (node (node (lf 6912548903) (lf 1008900880973791260) (lf 6912548903) (lf 6912548903)) (node (lf 57729259987013) (lf 891811141905858572) (lf 57729259987013) (lf 57729259987013)) (node (lf 57731139051561) (lf 8707601871202370748430) (lf 57731139051561) (lf 57731139051561)) (node (lf 3260741) (lf 999895880608284720) (lf 3260741) (lf 3260741)))) (node (node (node (lf 1171471) (lf 1135014318682636312) (lf 1171471) (lf 1171471)) (node (lf 93091568025198314593337364) (lf 139648580960286) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 121510330785941) (lf 990890336124108848) (lf 121510330785941) (lf 121510330785941)) (node (lf 8121131061) (lf 8707655917696434176020) (lf 8121131061) (lf 8121131061))) (node (node (lf 10805780629) (lf 954870335466537012) (lf 10805780629) (lf 10805780629)) (node (lf 35738222026805) (lf 98967723868206) (lf 35738222026805) (lf 35738222026805)) (node (lf 123709890928845) (lf 6936696424625011425292) (lf 123709890928845) (lf 123709890928845)) (node (lf 141304224719085) (lf 8781388857392947822624) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 2214846493) (lf 15302418532) (lf 2214846493) (lf 2214846493)) (node (lf 96718788228421268288176160) (lf 9298167936022699835476) (lf 96718788228421268288176160) (lf 96718788228421268288176160)) (node (lf 1876069) (lf 8781650055176219508748) (lf 1876069) (lf 1876069)) (node (lf 3547567) (lf 8707854084876131860516) (lf 3547567) (lf 3547567))) (node (node (lf 33538393350157) (lf 954862082686615580) (lf 33538393350157) (lf 33538393350157)) (node (lf 99740291233317385855844362) (lf 12013649934) (lf 99740291233317385855844362) (lf 99740291233317385855844362)) (node (lf 8255283307) (lf 8560081961807954444302) (lf 8255283307) (lf 8255283307)) (node (lf 3227993) (lf 999902477678051388) (lf 3227993) (lf 3227993))))) (node (node (node (node (lf 1335431) (lf 3178861) (lf 1071978764487606340) (lf 1335431)) (node (lf 1062952877965025420) (lf 1135017065582231580) (lf 1062952877965025420) (lf 1062952877965025420)) (node (lf 630797) (lf 990890334245060628) (lf 630797) (lf 630797)) (node (lf 139104127393965) (lf 9445624756539425865742) (lf 139104127393965) (lf 139104127393965))) (node (node (lf 1225005489071439884) (lf 136352529055772) (lf 1225005489071439884) (lf 1225005489071439884)) (node (lf 1515699) (lf 14227767336) (lf 1515699) (lf 1515699)) (node (lf 8120885333) (lf 5460875833932270125068) (lf 8120885333) (lf 8120885333)) (node (lf 974951) (lf 6493974574551758274586) (lf 974951) (lf 974951))) (node (node (lf 51129505521691) (lf 1008911878976176192) (lf 51129505521691) (lf 51129505521691)) (node (lf 95509714830349899516968988) (lf 138550545711156) (lf 95509714830349899516968988) (lf 95509714830349899516968988)) (node (lf 123710025097375) (lf 96766418878476) (lf 123710025097375) (lf 123710025097375)) (node (lf 141304358985967) (lf 8117414157129253093408) (lf 141304358985967) (lf 141304358985967))) (node (node (lf 123158188531870) (lf 9150539907251877609496) (lf 123158188531870) (lf 123158188531870)) (node (lf 9445602264933595545760) (lf 138553498501216) (lf 9445602264933595545760) (lf 9445602264933595545760)) (node (lf 1099008066820260004) (lf 5903651735997144842254) (lf 1099008066820260004) (lf 1099008066820260004)) (node (lf 3277083) (lf 130854501072956) (lf 3277083) (lf 3277083)))) (node (node (node (lf 4764852231) (lf 3473785) (lf 9445732885811436437596) (lf 4764852231)) (node (lf 1071961176664227982) (lf 1117018059967332380) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 6375989319) (lf 1112492472791433248) (lf 6375989319) (lf 6375989319)) (node (lf 1144045712696983758) (lf 8707556838504631844884) (lf 1144045712696983758) (lf 1144045712696983758))) (node (node (lf 83418980840614172431630340) (lf 116561319460904) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 4362543157) (lf 9150368781461153497132) (lf 4362543157) (lf 4362543157)) (node (lf 1794139) (lf 5903624713299868942348) (lf 1794139) (lf 1794139)) (node (lf 2056315) (lf 129752707727386) (lf 2056315) (lf 2056315))) (node (node (lf 51131384569869) (lf 1008922871206674443) (lf 51131384569869) (lf 51131384569869)) (node (lf 1135012671898681516) (lf 8412670166292385923136) (lf 1135012671898681516) (lf 1135012671898681516)) (node (lf 8657838175) (lf 8781442889593360089100) (lf 8657838175) (lf 8657838175)) (node (lf 70927023841345) (lf 8707854082677108604960) (lf 70927023841345) (lf 70927023841345))) (node (node (lf 88255274414894044227608580) (lf 109955994943516) (lf 88255274414894044227608580) (lf 88255274414894044227608580)) (node (lf 98530627489893313900199942) (lf 1112473779751305228) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 9076870068535266394278) (lf 8560009904213916385294) (lf 9076870068535266394278) (lf 9076870068535266394278)) (node (lf 3440955) (lf 130856648556636) (lf 3440955) (lf 3440955)))) (node (node (node (lf 106507) (lf 83572212072472) (lf 106507) (lf 106507)) (node (lf 105564995961004) (lf 9371720695450234617886) (lf 105564995961004) (lf 105564995961004)) (node (lf 14430150867) (lf 14765416540) (lf 14430150867) (lf 14430150867)) (node (lf 2023603) (lf 8781388850795878055956) (lf 2023603) (lf 2023603))) (node (node (lf 14429659287) (lf 1026927928967725100) (lf 14429659287) (lf 14429659287)) (node (lf 11585104751533025091634) (lf 9371909854331165917228) (lf 11585104751533025091634) (lf 11585104751533025091634)) (node (lf 68725987057749) (lf 6493947545257412608012) (lf 68725987057749) (lf 68725987057749)) (node (lf 70926889492573) (lf 8707908122574102265882) (lf 70926889492573) (lf 70926889492573))) (node (node (lf 87421577519247) (lf 1117010368419266646) (lf 87421577519247) (lf 87421577519247)) (node (lf 17114325179) (lf 8412724213885960978504) (lf 17114325179) (lf 17114325179)) (node (lf 141302345474209) (lf 8191246158425383026700) (lf 141302345474209) (lf 141302345474209)) (node (lf 141304224751841) (lf 8117360116132747804708) (lf 141304224751841) (lf 141304224751841))) (node (node (lf 15503581351) (lf 1135001672419213340) (lf 15503581351) (lf 15503581351)) (node (lf 598085) (lf 999897532962947084) (lf 598085) (lf 598085)) (node (lf 13282196222757233557544) (lf 9530015758) (lf 13282196222757233557544) (lf 13282196222757233557544)) (node (lf 3211591) (lf 8117459201921619902512) (lf 3211591) (lf 3211591)))) (node (node (node (lf 113811198828687) (lf 13086556188) (lf 113811198828687) (lf 113811198828687)) (node (lf 101716973625493) (lf 1116987273641295912) (lf 101716973625493) (lf 101716973625493)) (node (lf 1098999269653364884) (lf 990895284127760444) (lf 1098999269653364884) (lf 1098999269653364884)) (node (lf 7852564565) (lf 891794094777991188) (lf 7852564565) (lf 7852564565))) (node (node (lf 828750302635278484) (lf 12080734260) (lf 828750302635278484) (lf 828750302635278484)) (node (lf 33539064504365) (lf 138550143057966) (lf 33539064504365) (lf 33539064504365)) (node (lf 1008927827197329612) (lf 8191075021639542636556) (lf 1008927827197329612) (lf 1008927827197329612)) (node (lf 141304224653501) (lf 10737975328) (lf 141304224653501) (lf 141304224653501))) (node (node (lf 53330676293663) (lf 16644137080) (lf 53330676293663) (lf 53330676293663)) (node (lf 106115691421857) (lf 126458065109076) (lf 106115691421857) (lf 106115691421857)) (node (lf 64328745918533) (lf 9445777877827245113356) (lf 64328745918533) (lf 64328745918533)) (node (lf 3244301) (lf 8781650068370359042084) (lf 3244301) (lf 3244301))) (node (node (lf 59927477723173) (lf 864793387331960860) (lf 59927477723173) (lf 59927477723173)) (node (lf 1925325) (lf 846775145766289422) (lf 1925325) (lf 1925325)) (node (lf 16040943843) (lf 7305757407988951777294) (lf 16040943843) (lf 16040943843)) (node (lf 3244381) (lf 8117459208518689669180) (lf 3244381) (lf 3244381))))) (node (node (node (node (lf 1597579) (lf 3309933) (lf 1153051255569743940) (lf 1597579)) (node (lf 61026184060943) (lf 1117009263874179100) (lf 61026184060943) (lf 61026184060943)) (node (lf 7315628109) (lf 1112477079225761818) (lf 7315628109) (lf 7315628109)) (node (lf 1135037413930401964) (lf 8560289127390813863950) (lf 1135037413930401964) (lf 1135037413930401964))) (node (node (lf 14161191059) (lf 878300893987373086) (lf 14161191059) (lf 14161191059)) (node (lf 2023609) (lf 1117010363385823272) (lf 2023609) (lf 2023609)) (node (lf 8120885273) (lf 78074720927756) (lf 8120885273) (lf 8120885273)) (node (lf 2023655) (lf 8117288053041151606810) (lf 2023655) (lf 2023655))) (node (node (lf 33537051025421) (lf 1116998270033264704) (lf 33537051025421) (lf 33537051025421)) (node (lf 103916399665325) (lf 8265096210403906191418) (lf 103916399665325) (lf 103916399665325)) (node (lf 9371954918371161194702) (lf 120955675049996) (lf 9371954918371161194702) (lf 9371954918371161194702)) (node (lf 140204578824415) (lf 891800691847757856) (lf 140204578824415) (lf 140204578824415))) (node (node (lf 2617548835) (lf 138548666662936) (lf 2617548835) (lf 2617548835)) (node (lf 565315) (lf 126459138850916) (lf 565315) (lf 565315)) (node (lf 61029808136231) (lf 693632412504244238) (lf 61029808136231) (lf 61029808136231)) (node (lf 3309861) (lf 14898937924) (lf 3309861) (lf 3309861)))) (node (node (node (lf 1630343) (lf 3375485) (lf 9445795936206219739228) (lf 1630343)) (node (lf 35737416622121) (lf 16643981340) (lf 35737416622121) (lf 35737416622121)) (node (lf 6375989263) (lf 1112510064977739808) (lf 6375989263) (lf 6375989263)) (node (lf 1144045712428351662) (lf 6936696429023057936404) (lf 1144045712428351662) (lf 1144045712428351662))) (node (node (lf 117110136283283) (lf 1597480) (lf 117110136283283) (lf 117110136283283)) (node (lf 4362543145) (lf 7084387488397454164012) (lf 4362543145) (lf 4362543145)) (node (lf 14967087323) (lf 6936642381429482881036) (lf 14967087323) (lf 14967087323)) (node (lf 17114833147) (lf 8117360110635189665818) (lf 17114833147) (lf 17114833147))) (node (node (lf 52229017165851) (lf 1026937276360065108) (lf 52229017165851) (lf 52229017165851)) (node (lf 4362592287) (lf 9298167925027583557696) (lf 4362592287) (lf 4362592287)) (node (lf 8657838173) (lf 8117414146134136815628) (lf 8657838173) (lf 8657838173)) (node (lf 70926889590881) (lf 8707908125872637149216) (lf 70926889590881) (lf 70926889590881))) (node (node (lf 125906229502117) (lf 327708) (lf 125906229502117) (lf 125906229502117)) (node (lf 127007083520135) (lf 1112479277309526028) (lf 127007083520135) (lf 127007083520135)) (node (lf 1908841) (lf 90169483231246) (lf 1908841) (lf 1908841)) (node (lf 3375425) (lf 130856782774366) (lf 3375425) (lf 3375425)))) (node (node (node (lf 1171595) (lf 864774700667502616) (lf 1171595) (lf 1171595)) (node (lf 483379) (lf 8412670147600688250910) (lf 483379) (lf 483379)) (node (lf 14430134419) (lf 15839158380) (lf 14430134419) (lf 14430134419)) (node (lf 1859795) (lf 120956211920916) (lf 1859795) (lf 1859795))) (node (node (lf 14429708439) (lf 1135001673426501676) (lf 14429708439) (lf 14429708439)) (node (lf 138001394393243) (lf 9371954890327439704108) (lf 138001394393243) (lf 138001394393243)) (node (lf 105181121531399715726983244) (lf 8191048000041778364428) (lf 105181121531399715726983244) (lf 105181121531399715726983244)) (node (lf 114852675792889672658419772) (lf 6493992592248802672672) (lf 114852675792889672658419772) (lf 114852675792889672658419772))) (node (node (lf 122608365592719) (lf 15033983072) (lf 122608365592719) (lf 122608365592719)) (node (lf 1581121) (lf 136352864600136) (lf 1581121) (lf 1581121)) (node (lf 140752589668512) (lf 9445624755439914237964) (lf 140752589668512) (lf 140752589668512)) (node (lf 1157564759124410592) (lf 846766894463025188) (lf 1157564759124410592) (lf 1157564759124410592))) (node (node (lf 10920940892388331929636) (lf 954858784151683100) (lf 10920940892388331929636) (lf 10920940892388331929636)) (node (lf 15570903238) (lf 1112518859728715788) (lf 15570903238) (lf 15570903238)) (node (lf 136904835899593) (lf 127552879132686) (lf 136904835899593) (lf 136904835899593)) (node (lf 3195211) (lf 8560280138883256778800) (lf 3195211) (lf 3195211)))) (node (node (node (lf 927837191354310794) (lf 107214866432028) (lf 927837191354310794) (lf 927837191354310794)) (node (lf 134702322458773) (lf 1008901980485435432) (lf 134702322458773) (lf 134702322458773)) (node (lf 1761367) (lf 122057803939908) (lf 1761367) (lf 1761367)) (node (lf 16712114405) (lf 8707754996888236507156) (lf 16712114405) (lf 16712114405))) (node (node (lf 85232590831888008332066826) (lf 1144021519816441908) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 68723570860077) (lf 102266661453876) (lf 68723570860077) (lf 68723570860077)) (node (lf 1135030266232471756) (lf 9445453618654073847820) (lf 1135030266232471756) (lf 1135030266232471756)) (node (lf 139104664395965) (lf 127554087092256) (lf 139104664395965) (lf 139104664395965))) (node (node (lf 6509830173) (lf 17046790270) (lf 6509830173) (lf 6509830173)) (node (lf 141300197744801) (lf 9298276022413756923988) (lf 141300197744801) (lf 141300197744801)) (node (lf 107598678076773038304034852) (lf 5682263785514463297550) (lf 107598678076773038304034852) (lf 107598678076773038304034852)) (node (lf 3162383) (lf 120958090969136) (lf 3162383) (lf 3162383))) (node (node (lf 97318390243469) (lf 1026922976333217820) (lf 97318390243469) (lf 97318390243469)) (node (lf 1925327) (lf 990890333842407438) (lf 1925327) (lf 1925327)) (node (lf 68726792429613) (lf 8781496933888400261134) (lf 68726792429613) (lf 68726792429613)) (node (lf 3211615) (lf 8781541995173441486908) (lf 3211615) (lf 3211615))))) (node (node (node (node (lf 873787397950750854) (lf 3309935) (lf 8781641079862801956934) (lf 873787397950750854)) (node (lf 131404458762415) (lf 1117010363385823260) (lf 131404458762415) (lf 131404458762415)) (node (lf 14832738445) (lf 135800021352474) (lf 14832738445) (lf 14832738445)) (node (lf 69826438324327) (lf 8707908115977032499214) (lf 69826438324327) (lf 69826438324327))) (node (node (lf 7748434236364146507923) (lf 1008893187278503966) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 1564839) (lf 1135030259721961512) (lf 1564839) (lf 1564839)) (node (lf 8120868937) (lf 7305550241306580729868) (lf 8120868937) (lf 8120868937)) (node (lf 113643749955258445950943288) (lf 6493992588950267789338) (lf 113643749955258445950943288) (lf 113643749955258445950943288))) (node (node (lf 33537319477269) (lf 1144019867797536832) (lf 33537319477269) (lf 33537319477269)) (node (lf 139101174472885) (lf 123157785346106) (lf 139101174472885) (lf 139101174472885)) (node (lf 9371954918370892693662) (lf 130851279847436) (lf 9371954918370892693662) (lf 9371954918370892693662)) (node (lf 9445881521099734106334) (lf 1153009474127560736) (lf 9445881521099734106334) (lf 9445881521099734106334))) (node (node (lf 1017911383462019235) (lf 963857187447488540) (lf 1017911383462019235) (lf 1017911383462019235)) (node (lf 1859779) (lf 138555109113976) (lf 1859779) (lf 1859779)) (node (lf 128108608643239) (lf 6051252710184853962766) (lf 128108608643239) (lf 128108608643239)) (node (lf 3522857) (lf 17180917828) (lf 3522857) (lf 3522857)))) (node (node (node (lf 13355901063) (lf 3539325) (lf 13355901063) (lf 13355901063)) (node (lf 3288703017) (lf 1144050653250650140) (lf 3288703017) (lf 3288703017)) (node (lf 13893165199) (lf 1112485875990003748) (lf 13893165199) (lf 13893165199)) (node (lf 2023669) (lf 8707583860102396117012) (lf 2023669) (lf 2023669))) (node (node (lf 954862087250813074) (lf 878304193461829676) (lf 954862087250813074) (lf 954862087250813074)) (node (lf 8120639529) (lf 8265042159511796252716) (lf 8120639529) (lf 8120639529)) (node (lf 14967070931) (lf 8191020978444014092300) (lf 14967070931) (lf 14967070931)) (node (lf 17114816747) (lf 8560136011600552755226) (lf 17114816747) (lf 17114816747))) (node (node (lf 88521357615247) (lf 1117009268907638868) (lf 88521357615247) (lf 88521357615247)) (node (lf 8523341883) (lf 138551351017536) (lf 8523341883) (lf 8523341883)) (node (lf 70925010313249) (lf 891789696731480076) (lf 70925010313249) (lf 70925010313249)) (node (lf 14167680482238421467232) (lf 120957285662756) (lf 14167680482238421467232) (lf 14167680482238421467232))) (node (node (lf 1026919682631049378) (lf 837764092583575580) (lf 1026919682631049378) (lf 1026919682631049378)) (node (lf 8486466157489704943750) (lf 1112485874379390988) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 66527500754985) (lf 7305649321597894688782) (lf 66527500754985) (lf 66527500754985)) (node (lf 3547567) (lf 846773491532791856) (lf 3547567) (lf 3547567)))) (node (node (node (lf 81000834017453136196747268) (lf 1008889888743620632) (lf 81000834017453136196747268) (lf 81000834017453136196747268)) (node (lf 1466515) (lf 8412724190796216795166) (lf 1466515) (lf 1466515)) (node (lf 6241820741) (lf 17181335680) (lf 6241820741) (lf 6241820741)) (node (lf 2007157) (lf 7305703368091958116372) (lf 2007157) (lf 2007157))) (node (node (lf 10330428900450345598996) (lf 13087653934) (lf 10330428900450345598996) (lf 10330428900450345598996)) (node (lf 9224227824150620029082) (lf 126455380754476) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 105181121531399715324264476) (lf 9445426597056309575692) (lf 105181121531399715324264476) (lf 105181121531399715324264476)) (node (lf 141304224768189) (lf 8117306070738196004896) (lf 141304224768189) (lf 141304224768189))) (node (node (lf 8191210140627843104910) (lf 1135030264486920288) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 70922862469153) (lf 9150548947436481200212) (lf 70922862469153) (lf 70922862469153)) (node (lf 15369789603) (lf 8781641047976964751372) (lf 15369789603) (lf 15369789603)) (node (lf 1157564758855778496) (lf 1153011673150816292) (lf 1157564758855778496) (lf 1157564758855778496))) (node (node (lf 1417261) (lf 1116988373152940060) (lf 1417261) (lf 1417261)) (node (lf 647235) (lf 806232303759261710) (lf 647235) (lf 647235)) (node (lf 136355080077512) (lf 792711604306575374) (lf 136355080077512) (lf 136355080077512)) (node (lf 3260753) (lf 8560289146082511536176) (lf 3260753) (lf 3260753)))) (node (node (node (lf 122893) (lf 116561319460892) (lf 122893) (lf 122893)) (node (lf 9002839869819446395028) (lf 1135002771930857512) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 118211661586583) (lf 135805658841156) (lf 118211661586583) (lf 118211661586583)) (node (lf 16980549845) (lf 8707854076080038838292) (lf 16980549845) (lf 16980549845))) (node (node (lf 837756402512576650) (lf 963877535123947578) (lf 837756402512576650) (lf 837756402512576650)) (node (lf 68723839311925) (lf 8412616116499787612212) (lf 68723839311925) (lf 68723839311925)) (node (lf 69825498701855) (lf 738667309266403340) (lf 69825498701855) (lf 69825498701855)) (node (lf 9445872513900345000124) (lf 792721499911225376) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 6510092321) (lf 1144050654123114616) (lf 6510092321) (lf 6510092321)) (node (lf 141300197728433) (lf 9298167937122211463254) (lf 141300197728433) (lf 141300197728433)) (node (lf 134706081112293) (lf 6493920524759159963662) (lf 134706081112293) (lf 134706081112293)) (node (lf 3178773) (lf 130853695766576) (lf 3178773) (lf 3178773))) (node (node (lf 130304007577741) (lf 1008911876090232860) (lf 130304007577741) (lf 130304007577741)) (node (lf 1925339) (lf 1153057303823384590) (lf 1925339) (lf 1925339)) (node (lf 13429788191944845393964) (lf 1044913185855406094) (lf 13429788191944845393964) (lf 13429788191944845393964)) (node (lf 3342687) (lf 8781641074365243818044) (lf 3342687) (lf 3342687)))))))
set_option maxRecDepth 524288 in
private def p34058 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x23464f8da900aa050c6cc91230236445a891c05507c20f6426d9117a0f6381a7d1c0630852445c0a58fa2a23b022c6a75117811a3bc23f6c8350fd9018e216842b1b0a10a421283e307c20f64031911d1c1a382c7048e0f1bde421c38885ff1c0e205440e87f1222e36a42a6851d0986366408d844909b5445e1f083d9222d448601c8486a22f14f488b511f902a446e83484daa22312dc28e5087896e1c442a4851c9b0b3e140f48fa480c71ca4214842b085a10941f183e107b244442ff8815103a1fc4224808b011a33ac88e8e0d1c12327c6f7911b00aa381c26d812d023636140318d9907da421a88ec425221d33ae6d4910d19d5446e2a5841f096e147427784f30e2e446633f86fca21b01548865117824e136a88ac059222702548485111885a1094705910f80ae44360188072a2173fe43888ff6a213107c02b8062a20f1a6434a8520a20b0fb41f491038d321a5428b5101853619642d745cd8b9a0e9a3c7c81d0f1d43fe388851ca1fb14d465046df8dbe1bac32e47f38bfe147c3f950fb86ee0e1c15550f987d60fc487bc25f04ba007a1b2c3650bfd43d629a85431e55260e29a8d588f431ff43d0491f8a8214b429a902e923703ac0254817828a0524155451f8ffa205a28dc51f07ea146a3d5c0d309091c8e34a834f0f550b6e34a872284f7096c18b827d04f60b6c0d88095003d245e48b898312361cac48f49838e661ce44c1497392e625ba879c6530c8211c2878c2950522058a877c54b09e543b63e187da8d531a4c35450eb8d3a379a356c6930d5922f60348dca90eb22f443a82f710e122f617c830d117943a602a805721cf372c03f8d0ea0b7089c0e7862e921f002c44fc2c7008905be20083f90a3a05bc28b485f906a204242bc69320b505f6165905a82df016402b834701ae05620b5c16b121e227c42f416b82d605bc42b416b82fa05aa106c61104190b4612b80f305a1439612b82d090870a5414881589083210c42050e381123262870c4b5027603da3bcc7790f8720d43e150df81ee1dcc3b550dd889e121a429c7750f6a1f2a3d6c8430f5905be0b78852913f05a40be889ea1b70d4411350d99afe01fc65a50d7823238a286acfd307863f22869c05d01e632b2868ce391972042c71450cf8af21972133d0b704cd429634990a4932b0d4c319495592aa25bc39e8912905b20b44ca497792aa1cc44bb50cd817213ba85ec16d00d236b2416d0bd1059432e0978e6c8f5304b466a47678ece1ea2133c25504cd432634a86b70e3d431e12c831f05821a0413e50c58b9224924b9c9730e72244a861d0bb03b51e6e410879aa183338c68b810f199942fe11382930719258605484d101e638b2416c91f0e7a2582415c82d1055226633e86fe82d705ac44c428184b20a0285ec7310e66243a855c05904b642aa85dc79b104220ba85cc259058209f2711ce23022e38da85bc7a51051057e465873711ad056e0ad82a102bd42d608a8cc89c4f389c08c8e6aa1671a0437f50b18d021adc37f47bd8ece1ef2857cecb1ab6042c79650ad8aba161a855c34305b5208e349867721520a4c35347698d2619ec16286a68c7b1da4411863ca15315742d847a590761e923d5c6c30e450a363b487ab0519429e3dd8799905a1e62404c8431011429633a86a6a147049471146558caa0aaa850c68504fd0d863db8360a13f086c15547878232042c71e47658eca1e1a84ec25b0d2a1b0c32e509b84b209ea13fc25904fd25fe7e586cf1f8925ee79c8f7d03e2343a48bc97b12fe1cbc48b42cf83e63dc2116c257059d08ae115829f0459426684a80aca12f06640e950958f8e1e0e40e8782a127113c2385091897a0402847c141027a0414382c25b05ba1924155427984b209e2380c7050c821c02170c25b0d7a0b82846c699019e113c24248b984b60b6a458c67f0e0522b645888b9093622b2545c6931515164634b81cb0ac616ba2c5c58b0c8616421cac45f08c6361a1c8c39505220e42845cb3d173e1cbc5d05089994638440978df2a10f025408050858e9a0d24391508380aa018a406c38506ea0aaa2e6c7c90b9a1d8e3b1880ca1030154102842100c941fe40987c5904a1f1283ec29f071941ee20f8062953b0b2435647e58f8620d43f243bb87360eea4cac97f12b21cd448b44758ad22e62236c46d0c8a11d24c9c6410ca611aa4c7c1f700c926364c6898f132612344ca4a97817211c254ac2cb0d592a2e16586aa9323264454b8a9d091a2a424c8c991152a123c54649918926126c545498d93162644247898c9317124c24d898aa0f3015c03a5077839e15742d750758cee1a92839c3970f820e9422e84f4a0e3104c2b485fca0df0b041c7506d89b641ae3b89069903a1fc2833c397082615c401583a6a0cb17a4202506381ce02ea0d6c02b072e0e9c0d690618f921e5e3fe8796a0bf12fc32e505d8986101282dc6750d5106ae01581d50ada06aa82cc2c707251f3641987cca0af003c0245055851a1e8c42187aaa0a70d14117504f86aa1adc827477790661dda828c0e505551dce419878886cb205c3fe8772851715ac2fe4287850e0a2c1b2504f8d2a14443a28722a09b110431b504b869e1b0c16f5049888a01e2823c6950c5a41160e785b4a0872e6c2dd8aa4a0830abc12a81a905f6099281fc0cf090940f615782e706c5) (ReplayFast.packedGroup 6 0x211e3d88846a2ff04ac010805ea2fb16ac84b484b8986212a8bdc7110eb900263b984b301ee00243ea40f98966024407c51798b2a0ec28bbc037008945d604a8100a2bb0dcc8ae517381ce01128b8c22120f11de63bc806a952f12d454b5139a2ba0112896c43d077144962bd859d0ac943fe11090e1888a44da86fc43f007a01e2847c0950179421e2d181d2a0e7006405d503d83be094a2d0c5a10775409621f803d00e5202e40587fd0db1407e20a9072990f016484745cd872e173254bc02121bd263e0f491329317111480f484b888243fa41dc445227120e6220912c906b014c870478782221e1a419c687152d209602a898e8d1f129c4c545998d1e16622cdc68f0b350e961cb83a487530e5c1d443a3872e0e8a1d3c397074d0b4e12b82d28d3f1a2c34f470d8d1a1c32385c68d0e1503e602980f8875b0e641d643b187320ec207bc05301ed099612a826484d30954134406b80a201aa1d7c399075d2086199903c80bf013c02f481d84b64492400c443190d1efe21390248f6b110484347b18f7e1ec23cfc7bf0f3d1e4e3da87928ef71ed43bd43e7906a0f9a3bec8010ef9201641088048ffb20ec41c479590761e523fac7fd10951ece3fe87b28fd320743f447e7904a1f9a3e8c8250fa11f5641987d48faf20cc3fa43e78fae0f9a3eac7d507cd454602c805702b5440620991509047420c1f6810082fb1a4c0be47ab88ae1eaa2e8c5d1104542a634b90a8a10b1a54842509180b2424283ac69320e92a763498a9ca0ef1a5c83b410380b2040a07fc05901fd041602c8104820f016408343bf87360efa038c05700e1412602b904880f3015c03c471f8d2a1c7a171c25b05c51c9e34a87268e431a54390410180b2040222dc39d08b5018602a80608d571a4c35546a78d261a9a352c6930d491c9634a8724813f097c04f427d84b209f22d8c6970b61411634b90448b6b1a5c2da45ad8d2e16b2820c671208116be34b85ae8b671a5c2d943bd87360ef21dcc39b077115961cf8564833f09740cf407380ae01ca032c05500c940fe34c903e89071a64241448b8d32122a242c6990909122634c848880eb111403a464f8c9e440240dc6270a0e206c3fdc81d0ff5437e02781110122437c02f516f8b56074a8b6c69d0b9d03a615580e922d709bc05d5169887a10128a3c4bb228d459e0768044a213015c884516587d20fd427751638432425a8b0c2190555207e3fe881ea2bf1c24313515781ce455a8aec38322b300cc8ac515b86e6087c1285159806a0aaa8abd153017945562f18626a2a700340225151874e453e83f85fca29b1b5426d407580ae00ec1118074a2970b0416380baa293053c1555147897219728a2c0db0089449e3ae91270ebd1e2e41a878aa287006405f51418bbe17742ae85b4a27f1a843b04c8780ae130c0a98c86a27744ec6738cd1021e34da89dd13b0216049475e513b9e1e0464748513383d634423b6c8350ed931be6378c71055544861ce8404a23f077c8384fed9fca1b3c7f65113a226046c0968d76a227361c0898d9aa097096c825510b92222484398891887bf00a41f083df07b2119426e83a50fe31fc440e87c6990f321c0804ec99d92356408d8cd69d93045c0978ec8a21304fc889507b8d820b6a815c6d50bfd408e1488228a04300c4022501f8e26089431a42df84b60d3416f501da03a048c086812719a9407680e812f0236332280ecced022e3a5a7fac3e307c20f6436a8ff4952b1a4c54a42dd84b60b72031c42700c5121e34c8486a033063c0c582c707193fe607580449feb447c2ff4fef8d461d62792c00f03753c8600781b8990f00340394c8580aa41ea636c5670bf901de29c84d880c701dc7fa806308523fc46428fef0d9e3fe4636854d190d361626c8ceb8fda1f6a636c077085610a47f88ff500c632147f786cf22163fe42168def00ae3fdc6368425190e052c89c80730a3612fc8904811902220d43ed4c8580ee10b46f791091909321e0468f0c990b01dc0458d3499070a841c54c818eba1d5c164838a8f0320943c047898f1220cc3e0475b81de0a4c11440779b0a018c212842d085610a467591331e4a01dc0468f2080ef407402a86cb029601dc039803b0072320436a8c87190a40a43ad902a9903052c6408c83203e40843add0fb044a1534388875b03220b2c1554f25a0321b548114f219e4a1b547904f23806241e2675c429085a361403186cb083e33ac87791091c1133ae6c2841f085210ac216805b00c61b2c212808d1e4a36a47938f2319d61b440aa913b1e5144f60188048a27712dc2a4871109da145c86ec69921b944762f885ef0cb936160318d850116447289cc14b21fd407636886d3203944de02b8076a267382c36a8e06a23b354c36a8d4c9b0b018c6c29133223a1b2c877c4b721dd44ce899911ca26b43ec15586a30ec14476214911ca2673614899808b1aa544ce21691330116327a899c0630da210ac1f684250296022c6ab90ff1aa944c60de826f055540962158429204944be00d8404a1ff153487f512d8e3a1472895c0ed009944a63888634a24f19d438151258d7a0b72891c39f0cb9445e163838a9f4714a426d4d859a2a021c778481581d60aaa3bac0e7008d11263da877480c70f8c1ec842d085236140318fa31c1638246f785ff102a20743f884490116)) (q (ReplayFast.packedGroup 6 0x7b47a252f381724bca301c0cd0192007a2fdc5fb07ba180a983c08b010a2e9a982c6f109e14c0e1c086f106512ef65d28bbca60315c42b58d448f1f1e3c3ef52ff882615a41e883a6a5fb214c02f4beb8f1203da5decbeb00fe2ef25d2c08b010a2e9297dc0851939418683081aea5f315e48a352f79922024464752f58b4e0efa979c68704fd4bc60428c8e9bd337a46968085194d37a6045807f1bd1341e68385711ad54bbe0428d2aa5db022c6f352eb8dd21a0c27852e9805e10cc03552e7885214b422552e180524aea4f4c9e913ea0bcc51445c38b864b82972c3ff07da184290ec66724394b8e2df8a3496fb1eb441b4b5f8d2e1a54317498d8baa1aaa347c98d0d1e2d7c24a849116c92d7e5af849d16f91a3e251868f092e2d7293ac0c3017a096493a45c38b862a942e38b988b8717242e18aa0a5c32a245a985c516ad4b7e23c8d28a5bb178c21587d4a5b712c421483e689ef00bc1d844f189e20fb427b52d9a0d2137a96bc47909514b56082929302014b4e3848506a5a307ec03252cf8fae1f021b2c41b06ca017a966c479075f00bc1d752cb8986050c28c40f981f202c417984dca5931b5426e51ab896646aa963c46123314b16222910ea5871dac02f52c1874a1fc426c513981ce0dcc89c52bf80e2086482852bd8842420a8d2d1a502014aee20483a4a5730f5c02652b781d609b405d52b5a3223c8a853c2b7214d495e2109256a567111479152b1806245c2957c7250e3e0a4430dc6410d51184e30983ef0c354ab62618102a557142c8428653207d4aa600f90f703920aaa853c1db214e0da235cc6b90d761012953c225029244da2d0c3d5006e1682952c6b521c9476e01e91daa54718fc3268470a54317a430b529f8d6e0b6a7d1c4b11f454a7625b844108094a6e293844aa09b1c4482652998a76112a265c44b099617e294bc45b24014a563cd87a6a4b7496c8ba5293869a2072948c3ff0c294a3e1ff84eea51b15248d6c44123594a2e0a19174a5131a4c2ec528783e23e32942c1f904a549561d79255092a02b2941c6ed0a9e13cc1ff8610a503050c0c747e38712094a3bdc77b0fc549fe3ec844a9f8310b47e04ff78fa21f727f8c4b307cd3f06213842908563c347fb8fc11bde3fc487fc14b21fd46f60a591bca4fb169415541ab805615b40d59061074d49ee21d83baa2030e5c88052798986058293bc5e90c69499e3429266a4eb024c1555273a49e032c8105271a2c249be0aa8072a4db157c0e4819ea4d7110c03943a9805615c41d4526993260b72933c1b72135499688683511e45498e221815722194986208846523a21fc48dc521d856a1a7a880c56922011dfe0488029243a42543bf83db0ee603da92fc4130749497627984ef0cfe1ae432e525b869a04128e8c02923a1496622181532219495e0ff8064a4ab126424683ae80ef117c03b524f8062493c8b05253829e0544928c2ab249f03ac810524d81ae12223f2c3a50fca12a2925c4b5086a1f5291ec031247a4082924c095003e06641558151043a01c28b0c07322c241e2923c3d722794916161827ca12b118c90e90950749480e901805ea487088c11282aaa483119c900523f82aa055c155523d80e641e407580e322c30d448b0523b88ae121a8dcc52b237148e604a8104a46f101408286c505b948d604b923388fa116a918c1b5003d48be25a80f6a45b11140395179886245e28a4c151229148ae04a917509ea48a6082815110390d3e1a786c305b9489e0759158a44b003c0de522388fe116a90bc39b242d4876231921ca443038c155521f80820aaa90ec0dd0159486e2f185fca4331074379846909e9417602c905c8b4310f42d052178bd245a290ac5a50779484e3768856a3e719ec8f9459588f21652908c049241f003c8fe520d81761a1c05e520b8296110c8875209888a01d440b910ea40f153c2795171888a45c22cac4310b2a0eb2902c60b04a5480e42983a6a40317b42f5865ca3ff02ec05e8687213547f60dc81bb0b0a09f28fdc261015d1fbe3e887eea3f311e41d751f7a28e19742f68404a3df015c22285e90b0247ba8fac3e70fed47ce16286a8a3e300640dd51efa24a479a8f6c13f00f147ae262865ca3d3205c1c18250a3cf107430891e58de644863709147224219728f1c34b1039478609991a78222469a8efc5e903f218528e8c41123a14776222910ca3b710fc83c51d988c60e921e3c3c723a5475e20e91d58dda18428e9c56d074d474623283a4a37707e48dd51cf8ec21d7c35b8726a39b0d3c3618726a19f15fc86751cb8aba16ba8e4c7430dfd471e1f483f70c29471603980390555470e2278484a3831f1c3c180b0a37f17a430a51bd888614728ddc24d22b6094c10d9051227146e625884d8a0a303b482851b7890203628ccc4b1233146d63e687c0a367160430a47d38a0a1fec3e951b18cfe1bfa8d7c1f700c146b63888516a357024408a80f685bf1b1c16f51a981a2035400f51a7812203da8d2c141020a0b7440e91a38ca619048d0c47109e9467e20f8064a33b105c3678602a337003402351998a4a136282ec44120b9465e01b801ea32b027c00f5193882e1b3c2ff519187d2420a8c7d159008946361ff862ea317084412951898e4e1d62892c19b2249461e1c48188a30b0e240c851838332007a8c0c38904a1) (ReplayFast.packedGroup 6 0xe92a1fd43f1e8d511e10e814900e151168e887892355510e8ed821d04324c8421f803d07aa0eec1dc804d0d2e40fc32d9050a0370f441e1901aa8830df41c48f90a87f07b47c7543d8706094aa1dc45f08c6303aa1cc0e7204150de0fe86f90c2550d68e8885322fd3c9e21584271e4d3cd6293853b1e6950ce8ed821d0432409421f839b0062015c9f8902121ee03ac92793fd28631a5c1df542f87ae0122a16c1fd26e547de20e91f6a7cf0fa49f3542b8856112a914c095245245d2a14c429284f12d43ea5425888600c493854238a7a14cc7d4542184b2096c196541f84be096c08240d181a2032c05d541d8a66151c817414f80e6053c8b0541b8886054c0395419827e42440068072a82f131c8f5541580621dd2a09c141230603a2a08c69d0959503e221814b226d503600e81b8a817110c03c540984d60702a03c6852135501632086510b19500e01e902527fa0efa8e2c81723895006110824ca7ff17ac2d753fd8d32035c15553fb8dde4a7a944c69725114886910918ea7f3107437c90eea2bf10d48af53f7a62e094a9fac43f07ad4fce23192e0a7e3038c81053ef819645829f6c0cb01dd4f4613881c0a66b034c9e8509583e64cd255ac029212900260298008865743241954307860e2ad296ec40d25b94a0e20e9282a7b710ac94c477f82121dfa9b5c1f927b542de15a90b691f341d447c530d8a9a4daa966c43325994c2e172930c859f07ac16751b783e64c2a1e3c02b078d00fe01f91b6a36707e48d94847868e211a27bc43309ed4dee19f937aa5eb10f497a498d8cf226329f5c54f26094b4620f92d08753104c1d452a5867e4a92953c445254d45fe20c917e9097050c425514f8826453c1d353e9883e4d6a9c8c31f27214bce3a7817ca24b0b0c97950dd819e43722f7c5ef22491eae34c87aaa7cf0fdc30b5373883a4dca9f2c37d04a54f8e87683a6a7b710742c081c123be06ec0cc819b0c261bb49f0800f27b54f861ea85b523e617629edd3db00954f7e25e84f2a7bb060c84853db82fa177a9ecc6450d514f5e37c93c8a7ab12c428253d388ba423a9e8c0cf08fe4d229e7c45f279b0f14994508f81ce423a4cac9950c5d4f2e0a08373031d4f2625e84f4a78f43b42255261824249829e2c049006a4f0e828804ca783050c9de53bf97ba01fc5ff53bd898604029ddd1a708c61e343e29328a7730d4411453b78b0206ea9dac2cb0d5101de2088076a767118426c53b18786419a9d7c0b5003d4eb62718404a2470e7489153ab8cf21a929d4c6330c620d542f8928b8a220b6a16fc4c3251503f607e82dea727113c241484783024c5a18dc31b23c518de19f86b5045a211c38546318c6e0fdc31850b7a72642dc90e53a7812a03fa8c1c39b0082460a8fcc42f23f14e9606780ee86571c94391834906554e8e35986d8a277016402a901da03a44ea9d0c687017249129cfc40107f205bc0c0851c8cc7198c2e2939d857e1a7a9cdc351045d4e6630e870aa72f0c54170505b88060fe402b905b04554e5606b8162a727199c132539185824e3e340909aa71b1d441648856a50f3cec9438d10a71701ec6db5389830201129c3c18700894e161a98724a7071ac43865381869618d247cc01523e606f2470c8f911c20bfc483415f863a0c7c0af537f8de213ca9bec2a5045d4dee35a870c92ef25dc4b753798cf64de28a8c347071d05ae0b2915102d50b16162827ca6f30b143555377858a19ec84d415f82be23529bac3bf07ad24c64a0895d09aa24c29b9c6f90c2d25069b984d109a625029b9c87d099e22429b8c39b073a4c529b7c13f1046420c00683e900e54db633c8a8aa6d71c540a6851ca6d32a540265367854a08a29b2ca9500894d8e1eb8046a6c31bdc32e535f9516064a9aec26b03714d6e1008064a6b30b0c13c4623811a3c72283c03d0fc2141c40f83e50c454d5e01b8048a5b7102c96d53558a86112a9a9cceb09b54d4610d9050a69f0ff400f534d8442476a9a5c1ed00bd131604a9175098a42449a4d20d08d602f29a3c03707754d1606d852303214d0e1be8192a68307ec030533f813204f4080533d84e206e299dc381065d4ce60cc81b8a66f024c07180be903716142be865c8c5301cc83c8133042a206a283c43f0fc21f6440f87d70a0e140c099847700f20efc10a85930c51403e2158429201d4a461f69290a66b1b542f18364a66710ac20491d121da4a622ccc55b0b314cc61908700a25f016426382d7225d4cbe2c08421040a46fa996c1bb0382066c139865ca65710841038064a29b12cc08780f68a57049c29584b1082e4532994c415004a0e921ecc3e307b207c42fe5327874a1fc426b532581ae1212991c5810c254c860a59024a63f1bbc309531d86f2094a90ac0412429487e01f921ea637032c28c5319907216d28b4c39b22d14c5e163838ea62b033c243512fa25e0412989c10502020d3416e5311817e49ee00c81bc9b8b489402243af88660eba579c51106aa1c92559cab31b7a37142b48dc695672acc2b685711c3d2ace700856b1bfd2706243927b09090c1e180830705ea2bca4decab3156a26f417389c0956b2acc17582f115694c260f99308a61f07e49504ab7890a0efa559c9bf15660bf455b530d83ce0b3c7be530384b6096498152dfa5be349289fc6e9227d4c2e0f88f3aa613))) (q (q (ReplayFast.packedGroup 6 0x251c96d4f338812419ca5687c50bc61f749738f329eab10241cb9259190a3d54a5685e31df53d567738e8b1dbe014c29a84b328f2112a633c4091dba3b849598e328eb73b847738e8b0bc60806a1387d925cd07260aa844523ba01d493281332042036c0658c27055603ac88f8153293d00260aa8409006201146338f27256a002481181c901de46440189265293a08a414d947d210507261509366801300c402b844324b2498c937875b221a3214a55813304524ce414d81df040207242b38efb1d1a3bb477985e32436046c004880e98cf00c402280db23ba032c7aa8c67293f102477a8ef11c6a4ace296884c9eab491c8ee8031008a032c222926500ea3d5461382aa9eab49648ee813325661114018804500ae03ac16182cb058e527c032841f1ea9527e0ef82011eaa107c25b949f0ace1dfc71a8eed1dfa4fcc36894a18f92147c2fd549f837a0074202862b0bb1447e6428f549dc715c42b48ee29eab3bcc74694451c69319e22291dd00ea447ca4e484d88f2494a3bfc7110a921d7a0aad021011a1024018839700ae0554a5294a129621dfc642949f18ce1f6c3ec80eb0f86419c7a88f4d29663d3c7aa80950962038c23c92b525524b74244884c98cf1024633949e8eff00c402b92b323ba032c0ae877f012a03aca5454a1a94a00c4a5b94a105420a9406594aea9435294a5b8409072e4ad481180ef190a527c3ed87d910be52ec932835107ea45d4a508f79284e3a9aa5dc03100ae52ac11494a10bc9408e14990228eff10243bf54b7881211148ee807524ca032c0ae911f0eff3214a4f94b70fb50556046902108864964931926f221a04cc0aa877f2942091479c802b0ae2453aa5cc57129251dfe01880750efe03ac63682aa8eff10242a1877f084e112c633c7db0f86419c9f98e4482ab110c791926f24c61024018805702aa1d6c64294ab04520a6c0e485672942179440987c50746117c7bb415588864434099926324b200c402b8075297232140aa8c670cb6191c87b845f08d624eaa5cc543081252e20e4c4431e46443493792630062015c3ad81c902a91d6e2218f2324de498c3ad54b9a96e1f6c22584270eff3ad43bf8e5ea96f1f0ca5ad3f31ca152cea528f511e9a3a7c2998ff908f21f643eb87f2a963464493250bba1761a7aa57c22900e10726a5581c9037952b6015857103ca453aa55c0eb016a52a684183eb2551529e12c825d0379529621384291fa1528e1008060a943178c7bf549f88963fe429e8fd4a93b49940ae910c9017202c77c548f8f9a47e2a45c7810155494e01484630fc9447e018925318db43e4841480b811a3df23d0c02b23a51e5e1f580648bcf038c04980bc8bcb066499c81bd03be31b22e7c15524a6523a2e6d3f31989166e65f9427195906be06582aa835712a423c8d18832f038c04980d882af51b41d5843f02ae520c791913d07aa065c7be83ab087e3c8c89e83d52916065e0cb8eeb08123dec2a181ab035e419a122c1df00c106ae2a18569081206ac0d7c7c90f8a147c3ee844b00c20f8c88f41ab88120e8c22f8c851e9d065e10a8409011a3bdc2b48ed520ce00ac0f285cd03aa1f243e2914f0356147c3d087970ec61f741f185e50bce178c0cb85fb048a06bc2e7844b0b361ce417f86670a6a202aa4bd0ed20cd524e2f1914ea8ef4fcc8338cb08b9b00ac0ea85cc82af51b4a418157087e3c8c1cd8e97221a49940189497292605541498199039e51dc1df838b0a1a3bac2a18b3502ea2892a49c43f221a055ca4b949324ca523aa49c39b1d2e015ca495497887e4434099949724b23bac728877f1d4d526e9739499a1da4fcaa4bc4091ca24fcca4ac7c50fba4b9c7bc54918966043c03b415782ae522e0468ef8a91343b49734157887e0e6c74b910d24ca102402b948b291232140ab8155052606648c1918f016a01840de81df0ace0234a4887c90a3e486c77d54918746117c7795489887e49648868133073644f41ea8057011a52243e4851f1dee38d474694451de6107c25b8065080a077c2f09070a91710fc886839b1d2e015ca459491292702548c19252a92310fc932910d291f4fc40ae548d8a6643d2a45c409011a52243e287dd25ce3bd2a44d3f31c69521e22e83a2a4fb0f5448d927d0775520ea418d0e82af055c1cd8e97204a01d40aa4ff9885214cc2254155806205547fc5485803206e2a41c08d19c53fe67fc82aa82af055ca40c22521bd515621f9454a05707a4815547f8062015c1cd90f6a8fb025402b83eb07da007c8ba8199229102660658099212151ee1128157209151e696e87d8a8ef080499e54758b46425aa39c26f03711fce09b84b50a0914ae29586d50fe546e609091b8a8e3025405d51b988ca46e2a37c4bd0205509e0299426a77340949dc91daa8db0f0489e546b811a34aa851c4bd24713a5e02b803121ed1e1e3c390a3023a04ac74b50a38f0e428c71654698382431c129546784b209740df546584de0702925cef51df6492c7464c15823204944008c14a8c71054012811928be5186835805ea4df00e4937545f8966046426d545d86fa0cbaa2dc3ed07fe185aa2cc03b22c1515e01e9025028a4582a2ac6970d3200f41df5453827e040aa28d451025e04ac71b54519e1e04a471e544f889e11aaa26c42b2897150422554498252214e231805f10a6) (ReplayFast.packedGroup 6 0x419c3e087d717d22f9c6e89051084e461c0c981330a4615342a78dd51ba611e49ea54e7884e0f3c20a8535278e4f3a09ecdb7079e04f2a72d417020d538e1f48518a9c320741a7875c827b01fc09e535787aa4d5aa6ec025082a4f3c09792fc827b0e2481e813d29ba153c1c4802504a253841a8818ea9c30e2412981f50a9e536c128913f045e0a4c0cc827d037a159ca6fd4931bb5537609e94dd0a9e0e24129825122b607d410d8bf117de41440c954dd8a9e0e240128415289235f4a6dc0e703255366828918e827b0e2481e8389027a37da988c1f504a537de6fb8dd2a12b04bc84a4df7804a105422f853524be1f2c3e284490fba094c02f81f5025e50ac6fb413d8712009420a825322b609440fa821b1ba650d409e805f0ede1f1422f925e827b04bc08c8d8117e22fbc6ca80e7098a025409e80e897ef11745fb839522b6039c988826f231d535e2ef85dd0aba163aa6ac1cd2551534601e83b8a99f117c71e54c384e251c2915c4bd245552d63d090ed285552561f484f4800b533c905800529860f3c20a949529a2530c1e794b4a9a7022476b54d1a872533aa14c415004a0e9c99485672851533e002808929863baa961c11129324b0aa58c03122ce482c1cd94551d2e52c2a66c3e907ea110c8b294cd09e944761ff845b223944462a59110a95300c4a5454cd8de2155a838c5e320e14b2623284b12591520e0499482a84f10bca1354cb873e066c00f54c98b8a28b2312c42b0c49531e16082aaa98b06640cd85b4a987022c00254c183c63d12a5fc03d087e0eeca5bd1db039e4ee2a59c26d0185526621a9426a3b300a48ec548b812e11aa93fc54b096e20e2187c0910226098c07b830f0f1a036ca45462d8c5a1762002d46d000918962f186249d5b0ca44c982e29913149c628d1d10fe213623c8d0670ae207bc3c844d98966119408a84d8801309bc0614005801200146288c8926de52649058409072e000429a8ead1f6e0724215927ea9334dbc642949908120e5c97387db0fb21f0c9f994b300a612d496e8faea96750e47165499990a482c7d44c89990a3222a3bd0ed2575322690584091f5a3ed45e387db0f864fcca1c8e5898a33144644543ba92e4b9a73bc8110895314673b8001190a313c642803118a252a273bd2a700ea00c49058c5518a641fa644c031190a4774099814518da3224204943b0a4e10a422587db0fb21f0c3eb93f327aa11e4a3b85a1287239daa3bc409287610a4644852708961f6c3e193f30fb21f5c9ea84790062482ca3b945522ce52c2a3bc0311cee0f5c3ba543ba4163ed2644c03100ea4a9c644907e8f671a6434a851a8f231b54a50430f822602440c5819302660d5c07b87910f1a1ecc3c0830f01621b2c22e84f0800b0f3c002529b887e0eec81285a502924f0a002c0051a1d498e36a811b09b5000622f853508120e5c97387db0f86498c95d800125b52f1e214929a8b9b04fc848459b8fba4b9a002c59b29320024905803122ce408406d80e701ca52dc23694b300920f54244800524123a5c5e7943b178e11e4496400588120e5c3df947725ce1f6c3ec87c30f9a17349f985e3197a32ec96d800523f151de2048d59197e14d48fdd3c723a1166e00494392932002490584090b3651dc2f2c7c50fba4b9c68c459ba932002490580310812408406d85e5296601241ea806323f600c490580db296e03948b38057241252fc887807107e6083c2cd905125524ce48f8868504f9166e1fa8409072e0d142cd54bf8062459c40b81832566083c99c52b3a74209f434084f08bcb002481080db241600c420494b300920f542f291fb979e2ea49598bc68bcb52cc004803100920f54905902101b652dc07291672932102402b92090f7e47ec887807107e60fd4a609051255206640e794bf0a46153c22587db10be1f0c2e685e30bca47cc2ec8567074e00a465954bfa2ca52fc341845308e15306204839706de166e1a5818f28a6148c22587db0fb21f0c9f985cd0bc6166a8fdc0092416408406d94b70062459c9049499027e060440b818323f614b454d8243166952fe0dd81bd04e60c8c2788471073a114c00f54bd8ca61c9a8fdc409197e335c6b3802927e6118c04885e30f921f1c28f878323f61792a59c0092416408406d94b701ca00c48b394b30cb6191c74b848508e21aaca5dc94b1276123c4b854b7881251545e48bab25662f42a59c009204203940189167241650bca58c057073610fc8ed90250292205c95481cf0f560efaa57c8110bf552ae1a2838ca93300249058d65081250e49739499198552a6953807520ff4144022460188260e9c83f8600a94b11743f244318bc610c41f3549f86921c920abc47902ad4b6696c87c6a93b16ac1df5483812a0572a3ed2330cb951e60cd8564a853117498841c980a607229b3c5e30bfd498e1f287c30fda17d61d185f509ad47d638b86c8a2d7159c1d1514d8c5a0efa88fc053285100260048c49011a30a2811c7030eb13d568ed92469e6700ac773c5e32201202e029880a98cf03ac8b54ab5833206f2405c4b523ea1fca0abc0dd24a5055604881091569000e001877322990026a3681572906202c0aa80091dd5072625992dc80130554204839700120724793902101b63d547998edd1dc23b9c63384790a5a4b9c2f18c8501c61f6c2a98edf0912)) (q (ReplayFast.packedGroup 6 0x11498883650712316c8e7854f18be060c828910f07e63a5a62fc63f0c921a548114c5b8d26175ca53905086cb04f4018804506ca0864a238c5f18c24142287c365027a482c9589439042a08647de8fa7071200c4a2380250a1e1a4c3518e7900de497c62d8e5b20a250d48c2854f1f5d497e0128415292615c47a0949b1c8539e688791c51ede52e461e450f9cf2473c72d854f0a1d3ef60ef81f32882094a7d3c0251e9252e47de4f6f98ba316c40b4ea1a9321f6273cc025082a10aca4985670bb2164c3128819103e217c3f0936708961b2c291876098a712d49dd43bb8062511c958843f28aa476c02683bb0432193c8284b69a04a0514a58436586ca203e09e87d5a27a133681083d701ca52c21f3c6d126cd0d961e783e7027a482c958944328721efc5b4943506ca539c73c43658d9e009420a804f072e178c9b38365101e204c3ea87c5099a497a5b4c13d0e524ac49058031288e1c941f384c9287211b42a8944303be07cc6298ea10a6e117c3848b689d43539c7d346018ae218021f3c3e70a5f0f0489e813c87cf14bc012841507ce3a841d343e787ce04f42b39021294e00c4a23928920a20864727c251030201c21f3c13d256214bc09e84152416510ca1c87bf07ce393c2b890671d431f243e2851f0fba15042fe4e4f9ede393c426950487cf04f490587bf004a1054a4985712a1a54143848025292615c42f1813d0062105402783970fb61f843ec885f0f860f9c40f949926ce497c25786270d96117410a8f2300e20fa409f84f51d4154367259507a89a213687691d88a5f04f40ef9401027a077c0f9841528864084a1c80db18a614bca838fa7109a396aa83c5e301b614bca838f85109a394aa83c37d049208548af881f0fc25132629c031288e482c7c48c5518a60df483f821904915416298844aa8931b3c9b340b38f8e1e0c059413d879e04f25f4c68524890c5e01b83bc827b04f40128415289254145f483170ad20e9c3e487cb0a3e112402f807f0ad2541c6c681291f210c5e18b807f1bad2fa69888be8aa0b01fc0f98dcd027a54146ee550ba43e12041df5505a89210540ef95050ad200941d387c90a3e35f43e3878306fa542c1f184290bf2375436586cf28ba374c130854b09e2117402e819301b602caa85c025082a15a41d395098f8a1f74a25544980fe5122a50cf2522e55126a24813d004a1054a5095050ad20e9c3e4851f1bba541e2fd86d11b99541618b8dd6a94351245f48317004a10540fa827128ba1b2c6eb856929420e9aa24c07f03e637340128415062e2fa46eb8569074e1f2428f81df06fa09c4a2e86cb0bf20f8c01284150ad20e9c3e287dd2892112aa81c5e30bf12fa603f8be8aa031b442fd50cb82523fea73ed0cb1cf953fe2b885691e852fa609e8317004a10542f98ab3074e1f143ee87c90a3e2fa42fe85411bb951260738523032517f62fe83e3089550f618c8104a853006406053e1825204bc7404df387ca135a287d4351f5d108e211850e9b3b41cc99e4d99804a1054a24431780fe0c5a643c0e700992fde2b894a120cd0c5e5fb81f303be0c5c09e8165082a4d5c9f28c8697ef04f418b8bf7082a36643e287dd1b3a16846ee944d1bb5367609e831717ee10546cc87c50fba377401284150a82112c1f18427229e15c46df4d99a0ce47646bd4bf7862e04f40b2841526ae2fdc9888c87846236047c891d90a823f049e34bf7804a1054a248d7c862f039c022831703be07c40f98db7001e4cf45f88bef0c57457412943178be6016c5fb83170c552ffe05d80bd23fe0a4416081930312152c27084e702c6111c91b431781ce011400680bb017a00cc5ff837d27ca4d0c18b82510312152c270810506a2058a5ffd1ff042250f2315c05b0be6108c5fb813d0a1f039c02280350022002c006804d017a02ec906846b04b247cc326865708a244e42c78251032606242ec93e10aa2143c315840497ef039c0228033006a00349ab813d004a10549888bf7017a117492f87cb0f8a11243ee805f02ca08c45ff8f911f82512a5ffc0e70176096408b8bff190e36642a084270895321e07380bb04de12f4643911497ff2ffc6ce80e9028244525fbc02d001a039c09e8025082a2fdc3e087c70f961f34834844900be02f422e8df71f2237cc6f84df7822e04bc6cd8e0705be47e47084bf781ce009420a83a724be50a42b3845f04b24a245fb915d1bed53f63298470a9f753e46c094351be153e6094812f1b0d37ce08c86cf0a6e135c6ca84b105be37caa7bc12900bd504e25e933f282553d60fa93d0a827016425e9175012a504a988c37d262153ce3e287dd289904f61e7813ca9e31a4c34a875ea9df43dc82854eda6864faca75d12528b9538602294eb0099537e099806a827b01fca708be929c2009420a85f3027a2acc1d387cb0892017c3e287dd0f92147c1c48dd7220217ec1f186cb0896148c269819329be374aa70c07f0712094c0fa81df027a009420a94ed29260e9c3e487cb0f8a147c22487dd00be375c88085fb07c6112c6e68ddb0a460be4182915b29c22c52a76c13d0ad2375aa75c03707ad53a6a748192a2fb086c8be54dfa9be13c284fd15b213d53a6065818ea9bf4db43b04be983e236da09ec07f079e2fa409e85710712094c0ef802529bd2fa609e838904a216848ad821b079e) (q (ReplayFast.packedGroup 6 0x182c1d384f31f7930663e5844900be388c08881291d2130260998817183230246298c54a83b00c4038818104914d8637c93dea5a71bb42794ed39da2541c76946e58dca4d8274ac2cb0aae523a71dc53d283938ae71d811d021638aa71dce95022238ea32ac6490ca944661fa83e922ca446427951b7a36e4b4aa47c17d0d5219e42765461806201c4128943d8196504616380ee96ab119c04b80bc95132d5c5aa85bf15113ff674681171dd93b067608117025e3b32760cec102323ff293cd27902094e2e72c94351f594d16231845f1cfd4c262a09410a5a74c247c65089838247c4a1e44d9a3a21f1c834878308ca511404884d902664d14056442380fe108c6eb4f49874e159c3094e5383da3d2271bceed03da3b5270cc1f91849108e03f8bff0846394c70c8415004a2ff484491d90f96112471b81df184a36a2844c415004a361c6c0845f29f214d41d287c70f9641a422484df00be36a436581df2645394e2118bff2112009420a8e530ace0e9c3e5844926d635f46d4805f244f04a46e6508997fa3862729d36b1afa50dc6d48e52800f001c8fc501fa55207341554e539b3237326f7ce5303da390a6d4cdcd03da36da612c58128d24c8a315c2930c552ffe03f84311bb1108e03f842297c3184c30a91bf04a609342f5938d208a17625efc17d271a064a315c291045d108e31584231bae4d5c5ff8def17be02246128dab29ba36a25efcdef17fe105401281fd17e20934129837f06da0de47d18567074e1f143ee8089203e2f845ef8f0ea03f02245f08bdf1b5636d49f793db1b653e8e94486130dea4e449c685d9039e3e8c235865b24413e8e2f380c104be0aaa6f7c0e7008a00b45fe8bff26ae10540128def074a37de22e91569bdf1054012805b0f821f2c3e6844900be37dc6f88def023247e46ca82df21112ffe20a802517fe38660448da09beb0a9c1174bff883a4dac9ab80e722ae011422e800d001600440168033074a1f043e68bfd17fe17a494e8dd523f237425fec1fd27c92fee20a802517df04bca3086d31f450d3620e90a3222a0d34a1b82dd103a17b43084be58dda153c3ae4be38c22139e1ff84f4884701fc21144e186860942211c62b0862387c218842317fa2fec0128089244e36c40fa917326ae37d4016915d1c165374709915729b6152c27084e709d22f92211c415004a2f8c1d287c10f9a10c49ab8e0b17fa2fec02d80891b62039c89c8045032600b48fc8e190a9615342114be5a03e523c70c4be388ba10c404491571b6118ae03f8dd725a62fbc0ef862b0b02528497e462b83da077c03f8be317ca18ac9c58d9ea7771b4c26f52d38112077c218807f244f36c45fd8bfd0c5542565af8c229e4f12fc2904f1582323a321dcc3d507712fbe03f8bee9e23039ca704f0f81c6463a786cef30a763bf25f7c08917dd2fc62c094f497df077c7868da517e22fbc315c0e70c560112786c1df27ca368276ec6f9083a186276cc64d08d510e621c84b502764b4a745c049244e013271bd4fb00bd35e6a89824d04a60d144069316886335e4044813d1d1610c476c8e371b3204f42188e3487cf0f9c408944c9c6f022420a80251c6e4fcc3e587c508921f7402f92e702223c444008e909db307cc0448eec8763164c01683b09af3022476e8ed9086204f403f8d991af13b76745813d18493b66745813d03e630960448c249c8347cc35486770379308e15593ef04a21d6e1a486348863022409e93bb25623bec3ad93bb27e2390476c8c23004a524c2b394a7027a4084075841508624b9c257cc29284a3bd2218c025212a04f420a8397009e1f6c42f87c308624d9c1d284af0d9611746148ef3292a48f276cc13d28663bc2720d02101d6036ca19803125623a2c09e8415004a0e5c6168c2f1e2a3c348b094250bc6539c1f48f111e1e14b497384790fb21f94a4c845d24563a42612c07f1b49308e04481f31d1604f4776475b81121d6ca6392b1294a3a2c09e8415004a308c83385710f96524c2248f1529ee3902611c75b294a3a2c09e8ed91b3238ca3add4c7294a022481080eb01b64fc4745813d0be6009402d875b0ae2524c630821104991d6e09e943325623c9c0188e8b082a00941cb8c23184a3b6476e9161284a53741f48ee10eb63b7c29684790fca117491553ef84364fbaa52d1b71d170224a63813d082a3a2c0fa950e9d17531c958950d027a0094745857129263bea745d4c72a1a04f4a528e33082a00949f987cb0f8a11243ee805f25ce044477088011d155296a63813d184a308c0188415004a50cc9f890211dba036c07594e7284a458476f8ee10a5a11e4a5294ccaa2f1a5c34985dcaa2b50cc923550d83be5434a63813d082a0224a87551384b209740dc550faa224ac46138c291df63bf4a87944d109a38d2a88c37f04a5543e810827127e203ac99c82ab043a0932a86c1f1027a022476a52fd81124bf2a63c08927754fbe10f82aaa77704f497ec07f1b41497e9f78072a2630414811c09d0cb93ef6a2892fc9f4f39e42ec9045073e15862b084049cf3215c354867909e900e6a53800f007244c2630c2211df5317e88a90a325264f22407c259298d1dae3e6876a8a5f2104386450f807651d21b2c74f23e504f6297880f027a00c41b28071008a06041284365827a00c4a2392b1241617cc10c850f227a) (ReplayFast.packedGroup 6 0x476ca0c8133028a08643279051180230644298e8718a640e2429c42b186102660838c2506fa2adc905913d28da10c420a802525620f5404c8e87205240e48ec84630a5a11e43e587e50892036c02f8c011812044460c409990a6041c612837d156e00c4a23946d0862105409f8c090b9a0264038825f1866086483f8c132a0e3232429d2b1020e482c89e83d50f7e30941be8ab728da10c420a8025186203946198c1918521f6c429944d1d11214e20a80250222214a619c031288e46049f593030de2153c10c92a3226930c62188415004a064c6008523183230a43ed844a98531db402f81111cb1309655b8031020e511ca3684311852408461281df2a26507410c8c2d98b241fa614cab7236e309655b946d08623e346cc8e5898333b4c7174ab7820e50e455b4c09827e062255bc107227a30241eb94550062015ca23839b23b60864a7790208c9f196c3278ab69813041ca368415256238645fe8c0903be37bca1f82532a0e0e2472994409813041c5fe8e190062511c905946d204203b40728c170432195416e8c25221e04fc60c8c08984b305c10c80e50062511c02b83f307ea43dc828864b0c9a067c00f9453013d3066a3694350062511c958920b01ca03b460b82190caa1c9c5fe84150302060c7b78d992a0e31bc6198f90982f00c47274c158d460b3414086410d024622604cc07181130061c48be18a9e064a2f0ce27022e04bc7164107820e523a2b0d3f124a1139661295130bc24082257cc17184a408410c8560820f0224257810703be48a460b8c252a26408410e8219227a13942f0c3d728aa4094065931d055513960ef8c17184a408410c8c2909ca0f5a257c1071c6e077c12983790bc213e461384ae8bc3041c71b81df04a60de49588c352452087410c946d0aae17847868be127e2309ca1e4be188da468c02e8a108bc338dc20a8025009e0e5c20e942d286e4d842f08567074e492c3e04107a45244f4a368031020e07e4a898c15182e30946008be118320f5c21f931d029d305e0fc95132042087410c951527e203ac2c0928905552f86a28846d17c1305608381f92a2648a410e8219227a4ac49b58c15186a0f5c60b9455204a4c7491f4c1787ae155c7114c15820e4dac8109229043244f40fc856187ae5154272d025019635e2083d22928da041c2728561182a545471a4c1583fa00c4221807302a649bc10e946d082a0094129837918323e8c2b383a70f961124779805f182a046460b924e983311b43c38be1a34627122b0c031088601cc0a99229043a086489e92b100ae107425b86f909e614342b083d707360efc9ff84048ac31be420e81fd07aa2f84129942d0afe0de42f682e3065a13d413f80b9204113960838031088601cc0a99229043244f4a368415004a4ac402b84e52a2a528460c841d096e0e9422e84ef0a1a0f5c1df839b0ac216ba272c107088649bc89e946d07aa1394a508c2d1862493a272d13d07aa041c914821d20423a549fb92b10886015ca36803100e6054c2728e95096e3e9a7ded3710a2d3e9e81080eb2562015c7de841d0c163e9a7dec41d006201cca368415004a015c7de83a70ace4a24308927307fa43da7dec7cb08923ff402f4e95896e10742a492d289cb12dc20e8415004a30641d383a50ace11749448be109de13d42a486070dc21bcc7d38405051e448a083d229043a086489e946d2562041ca8a84e503fa30d41eb85571c6a388e812843f083a1be49b084f302ba0ffc14a829d1dba41dca014c3583fa5442619c6ed0eb91396a36913d2452041ca8a93f529420f5c27292b128da00c403994a1083a087410c8c33097a4a440ae907701ae0efa619c39b006201cc9588057080a17ac2d783bf01ae1eac91b815c89cb44f41eb803100e610749589229043a086402b8c3307fe12f40ae8295053a035ca0190770c22138c90984e501961a3a619c39b083a10142f586070b5e0efc06b91c309e9041e914821d227a51b420a802525620f543df8e2327e24084075810703fa094c1bf85571d2a3e8c2b383a70f8a1f747de4107843a086432a803105ba525404a90a3020e30b40a78c31986e30cca6e8c2e985b30c461a94dd1859041e1fa806f020d525602b815d00e60fcc87b943d98520aaa711d46d1c4607f4129837f0aae3a5471a51a388c6533a71acef3286a38d274ac41d0df2516c2794e238062388c0398e9504a650f40224e958062388c03992b128da48a4a50841d043a015c12390210196057407784bd052e0a3c16591a30aae3a54279839f07fa182c8f351a3883a1bb43ac91a30e4d3a5620e84050c0e13ca711d2b128da48a4a50821d043244f40188e2304a64f9c37693170089388e1fa83e929420f5412394950aae01142798e231d2a1bcc2ec85b50cae11c427754a1882a0094a28805f0ede1f1477991d11c6952561fb83f507d21bb430884f50afe175c23894bd0eb1523ea36843101123be2914c08928da10c477c8e91204203ac0189079088654549f883f707ea0fa42128071227a51b420a80252562093412881fd068e0e3c914815ca8c30e9c1d2856708ba1844944845b0dce1b6c8a4819d0cb948a604a9229020a18448e685670bae0e9c3ab87c50a461f742254fbd88963cd47de4c01980250d461b4fbd9e5654147984e91806251840224e2387ea0fa420a80250ace))))) (q (q (q (ReplayFast.packedGroup 6 0x2f5c6798d53284a45842a18d6507d211e43f2845d08be3574a668d3b000e317c66d400788f204dc3f984b5021a1fdc3fc878b0fa2001c07b415582ae46bc810946d0356026401892b11752055467a80e5296250ba0aad46d03564ac404c8cc5005201bc6b88ba91ada4bfc3e287dd082600c47fc8d672836055466e4ba9a56251b40d5806f013235c42098bd917b640840188c150777511c60b905082af4ac40ab946d1e8e06ae5d491af02ae390c03781570356482c5d48c8526de2f3c1dd8f40979f39347b68ea518c23d9a5d4c1ab184a408407294b1227a00c4a23920b01324ac43df8409285e305c62d8bcf17562ea48284bcfa3b21f143ee95070896526c6b48523179e473a60bcc17204130960d58157013232c490580991a0a01bc68483bb8826526a0d5c1ab02ae0eec61991af1c8600c4612941b1daa00a42048c8925fe1f143ee8543285532260aa8ea2984b10ac6124c338356055c8d7806f1e890eee0ab91af1c860eec8d78031008a10ac0ab8c25088649bc79180ef042a0b2c163842b08124fcca8387c90f8a207c3ee915508961c1c29185430ebe3ba2612c40927e61f143ee844b25ce150c77043bba35e055c0378e4d00620114204815700de0eec221926f283603bc1638c2503ee094a612cee502aa3a921ddd35702ae01bc8d784091dca3d8c6128f6c83570264659840903560eec7484c2d858e094a1ddc215013200c495880450776110c93780ef05960b1c21593f30f921f1440f87dd22aa112c38385230a861d7c61943bb88560eea0d5c06f081202640188cc319e610ac0aa8cdb28360eea0abc06f256206ac0ab920b190a4d049b7946d185a322483387c720d2104c72d8f8f1f5e3edc758811525913226743903520723b44630c409191130b60d5815726de4d049058397185a104c83387c110a6178c0f78f8929323aa2616c1ab02ae00c4a23806f256a086462b8c2c82af00c46468e3520ce1f143ee841302ae00c49588e3f1e46318472d8e37283605547584e3f9c6a419c3e287dd0826055c95884431c6f3bec7fc8fb69c6b055c03792b11f75055e0188157191b0f040244157835632340ab4c53888649ba0abc40902ae06ac037842b1c6a314c92c8c8527e61f143ee844b291a3be2629cc531c6b3a1471f8e278a8652d2711c0cb0089055e0ab81ab191b09144294157881200c403781572836314c72c415780de39640d5935700de420c20f8fb51df23e94a11815698a73abc0aa8ef883574ac404c81ab1a3d305667a8cc5006203742a1815524a6337423b941b18a610fc1ea94d0835710241e781ab01323054713838904a6077c4294c1580de026468e4853805652e23eace2320cd06ae04c8031079e06aca0d885283570f3c0378099035632fca1d8cc287774fcca4d87c519de1f749aa41ab813217949f9406f835650e403787d5035501be03792570132386467c406f835650e403783bb0356482c92b8099081230521ddc1ab24ae02641e083bb18b130562f28c8c80df495c04c92b11a3e10240d5806f1e4608648878031288e495c04c8c15078201340768e34982b4ac40d5920b17fa01bc8878f2304320684018944724ae026471a80ed1c4e0e2460a4e35828a0c3a5d6cbaf175a0aaa60bc219182d0c3e5dd8bb9055501be01580310356482c92b809925622ff4037821900e246041288c17049a04cc09f8185009a077c1e084091c4e33146b38cdd1a7a511425a830f1abd38b63848b8280df0f3c0d58bfd07ea00ac92b809925622eec716806f198a337469e8e2f8122044c9f9846304c64702037c40900dd38b60189447027e4084828825f020101be92b8099177200c40d5944720a238b403791e89c5b06ac92b8099230e389e65995071a4112bea898bb4835712bc0d5925701324fc43f44c6f976e2ed492747e997762ee492741ab895e51b40d5803100ae0fcc87b92570132086410e8bbb0ac106ae0188057095e0fcc87b844307ee0fd41f4943324ae02640388c6f236606ac81093f1156e093412880db01d61224a41815d03fa211c00f84090fd251840158cf88fd31f1c3f48ce31a2a346468b942308be4b5a637d515095d06ae018807108860fdc1fa83e9095e50cc92b809920424fc455b942d04a2036c0ae922b108e0d3422e86ed0ace13cc29181ab08120e8a0d5c7c70fd206ac68a44afa8da12ba62cc3c307a23542614c3c31a0121361e18d1489cb03bc02244af909a38640fc913d07ae476c10c821d09ca12ba426c4091852495c04c8031256231646708d0b196231bc03981531a0a14cc426942a98df495c04c8cb119c210fc2218d01184a341262ccc2924ae02640188c6f00e6054c62c8c8d1c471f143ee8ce31ff23462646c02b074a1e842318cc098b3495c04c913d07aa3162629cc5319e931be221843f24ae026462ccce3196634646128d14986733d46198cae98a733146b38c251aa92f3e5e88bcf101a541c6b44c33aa0e33da614c409185130c621584291acd30a604c925710a530962a1815698334d640264c139a7204346784ab780620874038834704a1214e6668ce302aa32ca327c7a10ada4182083c1111d79026608394390132077c08393e518490266a36843101322adc9c54099984a041c1be903d020e30941be8ab70062511c905913d28da10c420a92b101320f5ca2a843f204a) (ReplayFast.packedGroup 6 0xc1c4f789e305d227924f7c2fb05de27ba71bc409293538d60f68f70955709c40df40cd819603340394a779a6e32dc08a8cd094d72aac535823514ed2aae11c823f155535c62f585649aa71d0c3174d3ba0f20d440394c8da44a012a644c6b5045931de20e86ed2541315e22b80d3013d30b633c86a8950f29ec11d8a8697e72f9c60a813d17e52f9e616807f17ce001c616808b188d30b661692bd18ad31be6428c6e98e7096412f906297e701fc5f94c6f8c8e196c12c825f08d60302636c441225130960fc8c2498c31be42784c5d8bd2107494e425d84ba096462dc581037930ce0038004985b0a6c14c828f053a0c3a613c203184b16040e04c15982a02346134c1785fe0bb457b4c15982a2f9c0418c26982b001c6234be5879e2ffa0fbc1f72a252f660fc951297ab1be4a104bcf883a485a5dac221088a17a43194bb18736097412f91969753191c32d846a9407280c17989ee964712f4a0f4b0b8afe47da16bc09505ae041238ac7610eba1a8c38a82aa956f1a1432e4a99824235024f5c535089522ee2b39486903315fc97c480b878610c23ffc10b1d851fe61fa84f48fe71b4c26d47d185ba04123c9c40b25b61f6c5e340b381660e92314c2c325651896863824a8a570d3c29044ab888649c220dc6cb09bd0f6e20593da877710349ed8811082e512204cc12d0daa137a037c6810501001e1ed9021000e01bc07294b1013231cc810806f24160394a588425000e026474b8c7708f2252a04cc3bb204101be0378099000e46bc689409981320f6e0038c4c835704ac8bf906b258d026604c92b1000e3e7204cc0071896026206ec40d0816402a04cc0dd03560374a1c8098843b045c0abc0232695037601880dd288e055c295804482af055c0038e5482af087406e815707b60f74206840f081610ac90580070062350c69f8d471a8210fc29694570c520e0c383870917ca352a0abc21d02ae001c20d91db1f25106e06e8007083640947c9441b8062511c10c90512416001c099813f009a0f047cb8eab25ce12d43c791a6843b037420d83ab07ae00c4a2393c481bb087404c9257000e3d6c3c9821d0132495c20d80070062162c9238f551db6391c215840d087e409410a83d30a86037422587e10fba207c3f386250b260efc23b84ab0b7216fc3e8850d15311e4e10e841b1e85087610e809924ae001c7cd421d883602643c9856b24ae001c01892b100ae162c9238f55073610fc8128219043a01149f680cb05860b1c3e8941b0fe6019420f846d0ff20efc2868e551f2a11845b085431ddd1fe62d785910cae46523f9c56b03f622e45858b3916460b9c7c147d18062011481293ed05960b1c7aa821d24ae162c00392b1190a154c5c28b391732473c3e8873d1e3d1f465c2817f16711e4e0038f988b371a745c645958f261ffa1e6c3cb0b360f342ca459b8fa2166a3f4cf3d0fab07c468944a99176069c467441b8062106c02284a9288e14ae8288219256912a620d8031008a12a40ef806507d2443461693ec8953106c92b80071f36106c9a080310836011489e83c1000e4ac402b84a9088649bca0d94251e460a4c16382cb042a10349ab908307d614ac42f921b0ace17642da86570ac64652295c40d08561f6c40c844b289a455429185430e0e1d7c78f44a980624d5c02285e3000e109425480071f2d12a6642840d0aa612a478b8fe30a564002254c52d08f22dea212c0cf0911106e0038d13084a001c254842508364ac404c920b28861efc2f1800702aa1f543f487f31ce639bc714852d07320f24750844a8fe7510c90580071f2e3aac96183991f251fa61be8031288e04fc95f8c088fab02640189447084a17cc810905104320844a0e44af8712462a254c1f11e79109600380991f36001c68983bb009a0f0421243bb80620eea212c031000e511c0aa8425043241fa212c25107062ff413c80312416001c038824d230204cc09f81df1caa103c212812900be27ac3b682630fb651347af44259fce2a5c75d4157800e344a0aac1371972009c67f4137804600847234099800e344c037c00701123bba003c0312562026409b806f02aa3174003815682ab2f6487c8824800f04dc0378155204203ac071946d006245cca19809925624584a1284a90fd210941f494f5104a34f46aa8cf51ace001c66e406f82aa44f4a1983d7026e46bc09b815528da00c48b9806f013210242578bbb0fa912be0d08bd5176212bca5385430856077c2b3844b1022486a3eac13702aa4084075923d284a109425487e929ea0e5c04c806f02aa50cc0189173081234742f1946d0faa345468c8ccd1a22001e2a180068fd3055409b902101d6038c89e80310ba62adc8b182aa8fab33bc6648ea125cd12a60aa8137247a0fcc81080eb01c600c402b9248826f04dc0abd51502a904de09b806f006231b42548155204203ac9f88157026d12a634b863f0c961a4c2c785d88357408407593f102af00c48c89160826f4ac404c8d1f026e50e40aa413782aa408407580db27e201bc204946d286602641cb842b026e34245db8bb51a02338463785e3284a150c1f483f51a0a112c23c80010fba202c68187e7199612a404a845d018213d4a66938e826f10ac0aa93f1081251b404c802b026e1fa422187d4826f055481080eb01b64fc4037840928da50cc04c803117aa)) (q (ReplayFast.packedGroup 6 0x15a42988fed171d25364a6897717fe2e5e09781291ce125de4ac8d5d0ad235024acc12d198a0eec661494da7c2331c6b08d7322f6352a49ec5670d8a4e84161800b002a01541f88401154206ec0fc824704321a5c49e827d218e190427a913b030e0dcc1c48931101e461c39089771f224f846b0493d8d2e100c20083f107f21b142db93a10586096413b80e7227613bc27a8753262e1bf414f8651184616ba362c2c3280e4ddc10c93a127221b141f8840109ea0b0ca038965213619149bb93a1154244ec0c388ad0b8a171c4ac893d125212348bf894c954322342e2886c8d8b1b149ac82c32136190c9bb94070b6e08642d8839b0b860edc83193ae8d8b4d64161940726ee426c32186c5029e08624bec12522c5232693c80fe8e0b28c44fb82f71391053e0e5814e8d8b086400e8011073616dc0e791870b5919562e288b681f70b0c1a180fb232a426a10ccaa120862e620a7c1d1275d03f609381ef0daa2e5a07dc3430586096416e864922b203f485582c306860b7432a91751fce22e407d864104fa460c32486c50ca20d3c40e8705275e074c161838b07e609f412c9317274218d42d682190eae0fcc12c82c3029e058428694ba8433175474540fd85860d0c16e86550c8209f48ba838b069e20747f380fd262e1c1485593a1048e073410c91af275e05841f983eb09ea3ef43aa850d235623244a18951091e25f2464c9711276135424788c9061a017469b51ab910621fc247888ea32f07cc36a89ce986f30dc5d98bcd024e2f0261bd19718e2048c61b5197824a04bc617517583023f9e8cb83431fce45d445c4fe787ea0fec1f68fe6a34f01745254a2186860b724d4c9a9144228742808a2a944313fc27e8a20935326844cf84fb1351468e01d821900e1465e161834304fa465632082dca323349c0428ca0a31b01f46c0518ba316022c97d518b9a46462603f8ddea30f074c84385ab285d45fe1da8486a2f71b5409684651431458e4e389cf099e27128aac2c304fa1a140dd470583321c1289ad231280d32263d68c88a13312c42939098a253039c262511ba3a21f14886c7dd178d42f62f88404a13304ac2078021078611949605091932a4a7a845c415074d3fce35290750cea1842218c4311a66202e003807f1bd910c64058ff3086234427f9c3cb07a23f8a405cfe91fe6202c69c46bf8d7e1c7a836c5a11bd5419602b844520c93db608a8f6ca0d70fbc94750318ae215ac8044f37a59a46d48334ee3a0d63c6a59bc55f033d2c2658482e7166d3b3e771906b1e6d01de767807720612e5e20990670c021f1c1f2911a8c0300ac30044e18c821382554c6570c8611aa53dc0cb0a220572524ca9b155229ec52484ff21792a865cb8aa10b722a8a5cbc5c50b7e2e5a835d06b1dca15b478e506b8ad215ac76d44e18ca2163a1a5c8b906961382831c1cb0ac6067a7f3c8b905ba02542638fe6a093217c2fd4b7d827e443a586c0e7006e0f540234ad7868e0e322cac4790b291fbe3f792c68b2b46ac2ca93d4959f0244014811121324ca2527c3c525992936112904891bb114c22881048daf1acc36b836b96fa43921b3c347030a0582141c36b05060d9a133c66704ce4872468c8d1116a08cc46e4a4b94962b34526850115ad292e5678a4b09f6293a567c4fd09fe2b3a57dcb0d21162bec5a05061824a04747354fa3a6163e8a586c70716193ac620e8eb09c6b078c71a41ab883206aa71bc3cf1c6d40f61cc9426a07310349b34c51882231425e3c40b178d3cd629e8f348b4f15f42d35035812a496a159c6730565322619f8c8881bb102406e502b897e48d209bc025026d40a60a6927e832f00cc0cb4ffd879e4fca7fcc1f92645034e069923a9fcf016491b4507886a141a7ddd4a726591fae1ff925c80ef04d4001c53908be104425980772582000c3f54ed3812a496c3e8442f885e3b4a7dbc40b0a6a4eca7dac13b096a14b421b452ba106050c26183e90a564ab27d3c4fd1f112bc62c984770e2246b4220918c94cf2bc40348a669f4b00dc93e4fa3859e3e326b8d08118652c2e09a89a08af315e458545a78336169c6b84615840a18527c7c35f1f210fde1fb86109edf1b3c36a8f909edb00a426c4f6396e62cc43978b749ebf07aca604f5781ce06227aac12b20da45fa7a2d1f301753c8e9808cfe9e3f0ac47274f17801a0122786c1e303d63d9a77dce111faa01f46ac4ee99dc235042308cb89dc3118c22f8cbc96770d141a88190961b422c5868afb8e662bea586c72b167d2bee39c8ba285f72bec59d82fb16192bee181830915f5341e68385690ada342276cc41123713b4e23c8525279e4b3c9ea42d7898e0b5a768cff725993ac637692069d5f50143084ea38bc6105c8154ea182864242748c54d22f53a2637792a09d0f1064a2f4e858062502a739c1cb0ac616c23e9c007084510de21b84790fa60eba737c0cf076a48ec2d880430396007a72dc2c90cee1d543544e59830e4c5c1c883450499394e0c382c72749393e132929503b10ace15980a704d138fe71f81e703c63d5a71fcfbf03da3d2a5d4d3e70c691f46236809518ce016460d8ba9132645643e880b901c60aac0cc81bd003e1a0c89147d188da02544c9920d298611ac22887d0983718fc76c49ef8232306a4dec117025235da183ca3b146e1cc451242e9937a) (ReplayFast.packedGroup 6 0x39c083c7a9098e17840958106898f1ea453b43bb83be51bc08193a7255a0fd41f683ff20f64d6489b90830c6a07e4263895914ce04b47c88f8d077634f2533cca11abe35646b0870914cd256665b8cbd12b2331a263c423172e2e021dbc0fb0586131c1f683b7020a27c605a80ee876f131c1f783eb07d239b44ea86c5058609644f8901d154646bc9ac940721364ddc94486430bb2053c8318c23275e0edc2da49f1898e0fac736841f083a2754161804301de4ebc0d88210898f4e8426389f12106407427a83fb098e27c473689d50d8a4e84161825909e212dc02180ef21064ebc05a8c13036244d494493770aae41dc2ec49f1a7424f242b2c2c301de03ec1618259016a420c8218c3713e2203a263c0fb05861a049c790c703f202d42b290a3020a131c381456585864e3c8d781b1204e07e40db90c70d0239b436293a104b2304c80e928909de41ac1fd86bb228e1bf42b29077829e2032813d0c71cda27540218753275e211c98b83f307f64dc41a48ebf8a42155a736c9d50d8a03ec9d082c300ae004c1fc805500b20fc42008e6d1d7e061c46b913b182613d4340938f25e61d4c0db81f9262e155c2ec86fd06921484329917e9d7f39b420083f100b201549d082c309de40741c48ebf271e07e49984ebf80b2015420083f1274213bc80e893101ce016402a87a91cd63af40888d369cdb10041f8805900aa015c4ea83c10d8a03ec9d08e6d09ea21d480e8187126234dc2118fe49cdb4e8420083f100b201548638e6d0ea63962736c4ef01ce40724eac9d5001601226bccef71a3601ec6eb49f1a74e04140c089f111ad2e667368d3902563fea5c0cfe51a6604ac73444e787de139a4eac6c501f64e844ea86810cf61a145c093591732428c6428d79146e282c24f8a1493e727144f982f7143135e627881870bbe304a4e1c9af141206944e14b9993aa2e049ac863f04b244e46bc8b8126b22754342867b0c7e1b1407d825917320dd47454b99908e4c5c9d383490bbe2a8c5cc4d7997024d644ea863f04b2061c74583750ab12e0602482c313aa18fc13b80ef06e600d44074b258c52061c07749d593aa0b0c507c0e704f92756161827d141e03ec85180b521361b149d08007235e235c75f8c131702091c7cc83cf000e27544cd87d316492e06161827d141e426c9d08ebf170240ec161909b04fa02d42c3864b299609340e68d789d7f0b0c7898ebf0bba405e552824c9e271aa49c6875509e13afea8b8259036e3a2c2ef83750d512e065c08a0e98273afc6098cd89d7f3c4c75f81231d313c4e08b810b1e252fe634986950ead2e06161909b03f2001c1268049068a073498b8c77045d283e161909b17024c5c1a28a0f17f13ee62c085de97f303ec98b82c304fa426c8d7904323e61b1480b8fb917f240540db85de9f731c047dc501781f64c5c161827d213646bc82191f3068a0d2436290170ab20c1a80bd1f3235e3e4412681df036e01242ef8037206635bca6e902697f31c045fc8fb994723cb67658fed1f193b2e36986d120152fe63808f91201a405c8cb8d4a973707cc7cd4a0f83f20932503d11d0c6928165028a0f099e281a551caa31e263afc0878ffa95472a8c74c811b1e592e661838fb897030b0c84d86c51702545c61d8007235e2fe403d8bd297030b0c12c83751d1609f2592c06919492a8e093810d1d952a268d78a888d8b16dc9bc86c49513407408288c913e30fd4a2c45c1941e27c417b89c28b7b170454485bd0b922a8a56fc5ab0bd210f449e8634950b28dc97189b6920f185ca2d929691af0d1c85548918a3626a47c4487590ea235c48382f5112129b60e880370b6125be27a855892d7116c364865c927b1a541a4880e916b0b0c13e863f04b2211c406819922a91b1649e86c5116a09340db82c3043206c44b285c312d607444b393af04fa1b1413b8645127a22d412681b70b8608649d091b7030e45fc5b58b81091a2e124b5c6970d8a16dc161880f06e6010c077894d816a532c9d7839b0b6122d64b786c501f60b0c1238345154a0864342827d016a46bc45a81cd101e25ac2df8b2515be253451a496b936e2a144a68a6c916b25ac45a88b7246125ae2df896d12d644d24b7cb99154a25bc10c4aa5868a1a5c0e7880e92df1b145cc85b705860964342827d016a2a942e0804312de25c49184aa58d2e4fbc83b45c195122e6c2e08aa497332e6412650ab91920562821c34706e64e9c80e4b99927a1b140db8b98929b017417a8bc0927b410c49e86c5215606c432a894d00864eba32ac65512e125364a691b7858603ba8d6c07f0112369a8d1cce9010632728cac083194d42ae3628567037606644a690ab108e4c5c1a285671e4a01c48d7917ba5fa45d66718083192d42ae2b38259101a1a5c10c50438ace170a81dcf2500911ea681d87a9195a046c65e47a982261ea281dc1290bc13f9e161825904fa18fc7de9050941b26bc2e28a0c9f7b06640dd494d83020dcc49e85670d8a03ec16182190d2e203c0cc81d1129a0fcc1fa814f003e040c4bbc27d0c8a027a4a6c6c50ace08641b98697101e073c12681f903be07440c091a30332170c1e093a1235e0e240c3893d0b6e0b0c073918704fa431c31486450c82190c39085ad23060ed404f92cb12ee25344d48307202240ec817917b1d0525de7c88f8d1f12))) (q (q (ReplayFast.packedGroup 6 0x31549bc8259076e0a8c87d806d256a0b0c9d080550c520d1c49e807701f6018493381b11cda010c4d786190b92171c5174c5584b20edc15190fb236d290602a8043003e06c403049af936226d44d789ad13320e840348eef011a377a2f0c3b7068e03ec2f083ff020517861db834701f617841f6810294132824042808d1b5d28367b8808d18e1282678280831bcd224678180851b5917861db834701f603fc00685e1009118665068a088bc301b407d83b7068e040c1fa80ff001a01e416193a704fa1a1433d809d26b212f486392ad0c5224f403b83c1207e1784840861903be03bc1a3818706ee22444d48efb07761b4c51e8a411451294e5138a230b8a26ca2f0c0fb076e0d1c03b82c3274e09f43429083041e1782314c3b7068e03ec1618629030e294c9d380ee94a718a40c38a5307de420c74d4a53858601dc314818707221d4c74d8a5300c2499c5518c851d052a8e210861094a718a40c38e9b00c201dc31481871d36321452982c324ce4e8407d8077127a18a40c383910ea63a6c02a8755076e0a8c0d88aa3008639b40774a538be6082a3fcc3e90ff118a61db834701f618a462a93a714a63a6e74d8ea9021a045c6714ea9999a048c7464e9b9a223aa40858eec9d073a0c7c6812702363a6a760c52d21e93a4e74984d109a62db2749cb6109aa2e1a741cf8d1e5e04347664e6d84ee02d412c93af29960fec1fe937112d5363e7368d8f1e3204347614e6d9fca3aec0878f0a9b1f049c08d8e9294a7015407d83b7068e31549d380770c520a8c036893d27420b0c642908300c20fa41f583ef24ce44dc529938f036218d46c793ae9547170c2ef8aa29b1f4e3402180370b8645045514a5394a63964638811b1b1e02147474e5982ce05dc52a84d514c1294e6d2816702ee294c53082f91cda3dc26d2cf01010a36aa638cf71010a369262ad1b70c530edc1a3806d00ee03ec073862918aa420c1f483ed226e040c635cc6b18e23964736c0851be13966042911298e33dc473081131d6d31ae63580851ee204b408d8e2498d7444c6c081151b2931563148a8901fe040c00683f523da308c62a812f025646347b84c55996604b46884c239a2e308c03e8f7102523982611cd87025237c2610cf71025e046c6674c1396ce2e4c2478b7e972f2a3426a8a9e93ab0fa41f6851c8d8b3b247c4457b9f2214c47c443b7858601dc1c5880f0c7e283a036c93d00ee03ec9d082c3068a2a941c5880f030e060434c863f0f6609f49d386c5044e08a403689d5076e15ec95e800518d631d408d8c1e93ab41ac31746c5858601dc1a2838b03021596113922d0451067e161935921364ebc321819e898f06041a3815c883f0d140e6880e80ef27540218076876f26a462a40779826308c1f783eb07e20fa416193af00ee426c0d88199127a09341a28aa50c5e001c117407798460fc41f58c13275e0654161856512ee44d44ea841f080e0fa41db83c10d8a4e8413082590c7e1a0433d916109e209dc5cb842100c2077c83184c70bb23e6403b8f42972f304c13b856512ee0b0c61189d50cf60fc41f593af226a0f0436290630bb231c24bbc2c3016a25da46bc18111ad107e610837518460fac1f882c313aa010c0c380ef016a44d41f4841f049a2e5c552869925124dd220fcc210eaa308c1f583f105862754021818701de02d489a93af032a001c2038565076e0f04362826104b2077c0d8909b0c7e20340a785d91e8631c47cc841f084201de0d68ab31d9e53fc03b4c2193aa061c1e086c50ab23214610487d90fa22324e3c2f7138d29063988a4098e33e643e98d1a8083010421e949c9847304c84189d507821b140738c21800e45d461087d31ddd3086044917490fb21f424d888498271594161827d0c8a027c342867b0c7e27549ac83b72742096402180ef06e63f9c82882470362425c8bf91ab003e21f4446848f1101159607d8565210646bc1f6923926b1159607d8565016a4e9c0c0800711ad1596161856501dd2eb60038ca5116b1f4c6ff4565858609f4342867b0c8219141db89d5078203ec0c3837303020e24a3792ad05b6178481f81df13520c1c81783bb9ad23a0ca1a9010876f03ec16183b7077615949ac827d116a1a142f04565877603ec05a93a7214604140c083ed0ac90eee1db806107752e5e161880f29aa0932592ccd91a72046c6ad43bb8d8a0eec60981871512039c6094a898c52041a53bc123022e3a4a533cca913df020c67a495985862c922f0d3a701fe47c49ac457b94ce15ec4f78c708af704bc08b8c208777275407d82c307761a14a0381b50bae160413e857b0546192434a85e112b21c0c3ab8847262e4e9c8d78a6714ee04f47604a7798d604bc63a4a67854e0a8c5e68bad02362f024acc2c30776501c0da868504fa15ec2f080b51cda27549d087a9008648c23d4c3eb07f613ba2f0c2a31cda27549d0818700864c5c8d793af0ea630dc1f583fb09e915ee16183bb0d0a09f4a03857b036a0edc73693a104b217848a3824d068a203c0e693af07d6448c27784f50dba39622f0c2c307761a1413e9407016a0edc07d82c304b209341a2880f01ce2a221ddc3b704b24a241dd85d926ee06ec8f9819910190eee80b83b7876e061c26383bb01ce18a2263d1af01ce4d621ddc0fb0d8a27541e08247076e0dcc0c083890776) (ReplayFast.packedGroup 6 0x28c450984cf144501b6161807700da0a7c1c5819f058601dc036829f07160b4c1b583b701f62c9c161807700da0a7c1c5818701f6126c58f43b786d60b0c03b806d053e0e2c0c383b7071a1ca40c084ff09aa19ac17c86b3093220f441b882b0f5a039c13e868505a2166424d8a470cc6297a2ccc077058601b414f838b0302298a168c33d05a113fe12b836b058601dc036829f071a1ca41c58181030e070c27f8b93153e257c530895d0d16199415f833d0b5e053c5c585bf273a209c4178809051a1e6c0638b7f0b32426c0d081d88b3319143428487170e0eac2cc45af857e0b0c9ac827d03421a145c385c50cc620bc3cd81d889ff0dac161807700da0a7c1c5818109fe126c53444ff876e0dac0798077058601b414f838b01ce03ec03b82c300da0a7c1c58181030e4e8427884d126b213fc54490811d86001463544ff89a203fc081800d07ea0fb4039908318450dae9d08b73058601dc036829f0716061c9d084f1076e0e34394818101f60dac5468b6514aa2c5c330833d01e60be435990e51ee21ebc3d8823f105620fc56286630932499c749436b876e0b0c03b806d053e0e34394838b030203ec9d084d306d6296c58e833d01e60be435990e51d7a1ec49d3883f04fa197c24c436b876e134c161807700da0a7c1c687290716060407d93a10cc20dac27f85c501ce09f43428b6a89ff1ca42698661273a20a43fe8b1b09330be49d1436b948a2a0c19e80f305f21acc1b593a2876f0edc161807700da0a7c1c581872742285451b849b14490ede161807700da0a7c1c582d38cf6283a0cfc0e7218d01b616985b726f20b4c314806d033e1a1424c419f8c520b4c54285b70586170c30c83b72136190c02185b10736067a1dbc62905a618642e18a850b6e0edc1a3806d127a0b0c27f827d12b2190c2d785b1087a0ed431a83ff0a4203bc0c38377123e294a27fc4ff05a616dc2f08977076e0a8c036893d01f64e8402185c68c332a844b245c784ee096473694cb003a39cc2c88e6f0766281a27fc2d30c5201b403b86810bb6126452993a100ee18a42ed887d00da0edc31485e112ee0b4c34082c3271e431c03b85db0932170c54285b7068e24f402194cb00e22534073801d0c3239bc516851b0b8a292224cc5b7150a42a42ae85af15be42b2169c2c305a61a0424c87510d51126603b82d30bb618a41db8347054601b449e8259093213fc87d82c3271e1a049d085c70cae1c0e01880708caf28249ab8a2510ea22444ea851b090e194c32b8455107213bc2da87030b0217622e3c5c721be4d5c504487582da126c4ce44ff80ee0b4c27f90c68bb7061c3a9839089ff039c1c844998c5228da169c499127a0b4c03b85db09324e8416984f10c520edc1a3806d127a01dc16180ef06ee13fa2edc0e70eae0e422e3c4f9084a26a224cc2d30586126493385c70c520edc1a382a3127a01dc07d93a104b219ec9bb827d03621aa487d937926ae176c21289a910e9176e1a382a3273e146c73693150086195c22a93190bb521d627888751e5635640438fd490eb21d47368031008628141e7918a90eb250444242d3893218a41db834700da24f403b80fb030e0e44394875513ba0b0c9d0833124ce28e443a89f7134628cc5098a2f13360b4c4da4875866228e43348a3713f2269451d89b705a71acc12b868b038a0afc9ce88270f5a2104146938302720b4a24cc5c70c5201dc24c856710ea184c51c89cb0bee3e8c696487581f601b431485c700ee126443a899f046a18a44e549999ee244cc7c648759ee2159c4e591330c263e3224cc5c70c5201b449e807701f612647b8899926ee268443a89ca93333dc49d082c3133226864ed823513912666a03870510eb44cc7c685811f151c164e789c513a226fc4e689ab0cd61cac64488272739126631483b701f64e8438289f30932061c1bb899923e6126c4d0449981f60b0ca03868504fa06d49d0862913e601dc1c888750eaa12644cc45c18bae4de224cc49926f2175c2e04875a74203ec31489f310ea0edc151893d1cda2684021849f0b8126864fd8a3d05ee27324cfc9d313c20bdc4dd499b8cca19ac51e48bd857e07140ec45c7990a18a49d082c30b8e4e3c84087010ea6289450a85c705864e3c84087010ea21d4c1db8629068e24f4161938f0d02420438186532106275445e4619934e18640b68da0917b126c246903f143d171e31483b7068e01b449e80772742171c1c8818723e613fe45e84ff147a126c51444ffa3e613fc51589d9144e1cac7c08239136513fe24d84cf134e28fc30c872d09fe3854a07902e917b28444eb8a1914361cb47c082391361171e2f089770c520edc1a382a300da01dc12c90fb0b8e4ad445e886b2742267416189a11336290484d9377141219144d39357091e4c544cf49a1893e12644d38755134122f612c83b7054643ec03692b5274218a403b92bd117a275c4f08a0d135e02140418da508be3bfa4d7c9c708be26bc6d248bd8c52178412c83b7054643ec95e807700da0d1c4bb908300c20fac45e49af811a378a45ec2c324ce4ad49d0820b148222f44d749c79c021b546fd499993ea271c51445c78b6e0b0c1db8629068e01b403b92b526f2171ca0392bd1332276c4d189b5117b08e445e49998b6e2acc30c85c5135a01a44cc4619934e01a44ef45c78b6e)) (q (ReplayFast.packedGroup 6 0xd1c1a2807b00e2378a2a2c3c10a720564314800717fe14fe03f8dfa8a7301b418e806102b2345a19ec19f04ea0564314806d063a0c7c1618539067a14fc03085b91ac2349c6ae837d0bee03bc67682710a8a340c0d28a9e8b730564314806d05863ddc1be80ef04e2167e79f856583e23eb229fc275033e14e419e81591eee01b418e815904ea067c29c833d06fa001c03085e1058601b4314815904ea067c29c833d06fa0db407780b50622001c46483c117fe14fc8068541144514fe5ff86188a730564269c1870ab10cf61e0862900da0c74188831f05860cf407780b504e201841dd897b000e235c03b81a509a634846708d090d9e14fc72c8a2889a7001c5ff8ed500f636f203bce9300ed0cf6036831d00c201b41be862912f60dbc1be831d1f7a31244074331a2c60cc44488ad4866313542698ac4833f01b4198836f0302061c118827502b20c74188831f05ca010c030819f1f7a159449e80710a7208d411f85b914860cf4539419f80da0c74198806101ce010c1b78181030e09d40ac862906220c7c161827f0c7e1914320866f154a067c16b84cf847e0eee1dd894109a6133c4d843bb95262a7c26889b8833f039c02182310782234443a9163013e040c95683f5207e41ec52583bf0776067c2cf889091a308c40458d41000a4642337c07111a214e416d92ad013e21d4535807d12ca1cdc337496594de08e455748d185ae08d411f8a6b135a134c53f45398a7229ac03e859f0cdf29c411c8ab08b3f1cdc3968ae480fb385403e8d60866308c413a815900da0c74188831f05ca0b0c1c9804306620d1c1a4834500c201c42dc859e85af3c3416b45b9846a08fc5408a75148626b453f8a7914e629f4337872b0bee16e22cfc0810ab214e68b188d114d502060408ced00fa36aa13ac1590c5201b418e831f05860e041bf837101de02d413880430b3e259434a82750a7221d40468ef28a73018441b895d05af35740f28d0284eb0c74030827504e20c4418f825921d225ec40482d712d63ddc4be853892d73c046728e8f0232458a4b2c31f0ead0b5e91c82d723d5257629c895d19f114e6672853912f6458c56284d515a9257643a823f03ca33cc29c8941972e26ca43ad163126221d4468c4d311231344565487594d6233495447b19a4e1c160468cec8b8f02240458f008b3f01b418e82c3070203bc0308271016a0dc41bf81590c520c4418f82e50e9a167c28482190f6221d41fa83fb0b8e250495445c79e8641e446485c50b8e1c14695487580da0c7c18e82c301de167c1388509043201840ac862906220b9491c85c50e0a25ec4e547059e861c147af88748f6343a482d88d08a1301b413a80b5063a0c4418f82590d2e2a9440781cb0a12158c36491230f61167e0368275016a0c74188831f04b217649448aa5101e167c0e585090ac625ac9b887b1829e1ebe46890e88ac7100c9a7450988020fec00f415980da0c4418f82c304b21ebc0c386d709ce1ffc284815907f612e425d84b7207e421444880b504ea3c4c2ef80430bb24a2400f85630f6122463d78187236d05663d7818700da0c441618159247203ba0acc06d063e1ebc0c386d709ea0fac3ff87f9058622442a480ef016a0564883895d0062256403c495d80da1ebc0c3831d233e45ea286c423235905661a3850d02b125661a292a8929b020c64a489180da0c7c3d781870dae14243ff87f909ce0b0c07785570e9a0dc4944883d80da09d405a8311063e0b0c12c88091f4a10944b545098f5e061c16189f10a11143600383928a130b0c036831f0f5e061c36b87ff107a1a649b893790a1214342128557006e0dc4954801f101e476c0e58219141114360c385490a1a0e4c1a28e851412170c10c83b507ad21d60f28d6a8a130b0c036831f0f5e061c36b87ff107a1a649b88e5304e20c44851827526f24aac18e919f09ce09641bf836d000e155c40788090a12053c364865d205608641eb88911e8520f6036831f0f5e061c36b87f9062220f434a895907da2534003887511ae14824a6c06d0f5e061c18e919f0d261a5c4a6495980da0c7c3d781870dae0c748cf883d0d261a5c27a84b710ea253610c894198d230ec0438bd290eb061c1bf8556907b01b43d78187107a0d2449e831f0dae1ffc3fc88749123346c44883cf0792400a448c9c308463c6c0858ec490eb0b0c12c915901de3a2c1eb839b029e0efa41ec06d0f5e061c161883d04ea03ba41fcc591a8920f6036831f0f5e061c36b87ff0ff2139c18882c304b21ec4404834706e23afc25b8556906f3d7c4bd4809873e09644079159033a007a3ffc3f1080213d23d8d14712d51ebe036831f09e2449418e8fbd00da0c7c27880b904b21ebc1b792a320a11ebe036831f0dae13c22e2d0af0b8a33640928e988daf0b0c05c80ee8cc709c4077465f8cbe01f40438dae8b8b171485745c78b8e197e782807b1bcd195e5d9808d177d18a6036831d063e184a30cc7ff1e31178667680831941171e0f187048b8b043c08c8cf086d700ec1b545b981e61b5a2d7cb6515922a445bb805d047e134c6934599997a022c73044ff89fe046408a8cc689ff35840888e8086d70a7c153836a876f3a2c077436b80ae4aa483c42d38112022c03f8da2833f2e5c60984d5158a2d7411f805d25bd02060438081194103ee2dc901480ef) (q (ReplayFast.packedGroup 6 0x4c14114837f067a1a142b3831d06220c7c13082590eae1a544ac836b20ae0f042c793e720f2020419883bb047e0b4c67281ad81063262040c5df139602042b28f4f081206b2114c06d063a01820b7c6cf171d01de161806d0cc601da0a7c39d07d613cc23941258d92448a03bc2c300e2428405a9125067a1a14036831d063e096419d836d029e01dc2ee9517101e134c8ac81cb003e158c1f8861705a101de0a785b700da0c4412c82c3063e0c740388685067a03c48509125016a0cec1b680071192235c1e0804300c2093403b8563024a163c116861707e2007a03bc4f1002a007429c87b3123e14345e68baf176601dc5d3414f80da0c441618071214202d412c831f063a1a1419e80f1224a0cec00388d70452010c126926d029e1a142b1858d024b0c441b6800711920c7c278831d04b2192c328880927de1c841f8887d02de185c092891f119508a61b690a104b208a41538e8a84531a1418e8311063e24f440786990d2e1ecc11489a90b7a322a19dc39305460a7c1a4834509a61ebc19d833f008600c401b90a90b7a282219fc29f067d0cee14f82a3094a010c19d44a58bba15742c784a526ae450219fc2a309a60cee59b801e81e3061c16180ef01e2061c36b80710d0a01b418e831f04e20cec021833f0ab21ffc2c7839f0abe4eba19fd45b12de10742ac42298d2e192ca8b85bd0b3e08a42c4433b80da0c7418f80710d0a0cf40c386d704e20cec07885588677139c9b982d1a9ae162a092c545024a4302116c3eb0c2e163a114d45b247217140e1c4e726e5053e995858a827332ac0448db481e304e42e0874d0e52061c36b833d00da0c4418f82e50386053c41387ad108203c426a8ba30c522ca2078cb7516361ad4952937b05a203c427c84c714b1070e5cf84d516e1053e09c85c100da061c36b831f029e2a3c26a8aa6829f01b418f81870dae053c09c85c10e9a0dc41bf8729058603bc9ce85c90b7e070c26a8b470a122dba0e1c74d00da0dc41bf8729030e1b5c18f861916e5053e332866116e504e63a6806d06e21ca40c3831105ca0b0c4fc88891476222c09c89dd0c6e188451a8697101e053c077413980da0b94394837f06e20c7c188833d0e9a27e451b8a3b14721acc09c88270cc22a944db92e3273904e619f868b04ae1eb4420822d254a4dec38589dd01e213e430e84c7045226940e18139136e0afc146422d867608b2314c06d063e0b9435a82d1254a4dec07884f9098e299230cc06d063e0b0c332939d0b9216fc5ac8b9d01de142602185088b83061c16180ef00da0c7403085c100da09c43a68371030e1b5c0388685063a0c7c273854926e61864325858e8c3301b418f87ff0ff2139c13880b500e21a1416182591012451c41e85888b8317040c3861889a74dc4269461981161c122e0c06d06fe3dda19ec0710b820cf22efcd171eee078c79f45c7879e3dca2cfd32b0b1d04960928f148acb18646a045458b3e345a16dc34905b514e61a2841f2551134e1cf83eb120e163a267c3490e960e4a252c5e91751127e24f8ce9153232e216bc787099e335465e810919d90566360905e826b334c6a08115197102e669886cf1a5901c6036831d00e244947de80b90d0e056416b8135101d11be044808b18550b5e036807101720b0c1b780ee826b19342374077821e2c2a038c071094a01b413882d70c520c7412c806109a601dc09a8539186646542b8894c8a730234691836d1d15134e29c84a500da0c74030827105ae18a426980768a73039c25244d399e633a42b88ce0826b2f5c5db8571178901de036831f09a601dc0c384a5063a018403880b505ae0c4489e88d7274e04d46748cc908be284c52b80f3163104d629c845f19a632740878135134514e6509816714ad134e252806d05ae0564314831d00c2350407384d286d74e9c91c88d722920fd41fd836a89a730cc2f044a58586129407744cf899e42d465744cf8242043c65644a5899e0b5c038862900da0c7418f818706fa12940308331207607964bd81e519f11296036837d099e0b5c0ac84a51a2e528c26944a580da0e040c382d700e2056418e80611a8247cc77084a51579133e16b81590c5201b418e831f236e061c267833100c23572267c37d063a0c7c0308d5d099e34b2269cf7703ca3cfa24fc49f1ce2047478c449f824a04ac71c43b7868e0d1438142d785ae061c1db807102b201b489e855906fe177c2e1865e85af01b418e82d7076e01c42698ac1158e127c56d44d380da0c7416b83b700e2134c55f8abd09362b0a269c06d063a0c7c16b8331076e056425283a109a60df40448f1889a7056426944a5958a129456444d381163f1216bc3b700e218a4036831f05ae01dc02e8a0509a60e8402e8a0500ee3e6c2fb8a29094a28f2269ca11094a285a16bc07102b218a42b2805b02b218a4036831d09a640ec16b8f4e89a70564036831d06fa001c81d8edf00f637021dbc071067b19ec349806d05860964354838106e20eda038c1590c5201b418e831f058601c4349867b0d520e041bf83710eaa03bc05a82710086018419e88370662171a19ec06112ba1ec213ac0051bd1067e78280891a5501c619e827502b201b418e831f00e2134c198407180860cf40cf827502b201b418e82c30a721514337818700e119be7ee85b98a822b4a038c3931e02) (ReplayFast.packedGroup 6 0xfac1cf801707e6479c2b3857f074e44843e084ed0f9a152c1d784791ad115be4d685b7135e3e044d589b5084607dc1fe801107e60e6c6558bdd1aae35cc2c181df22ce011407380e5198e00a47fe84630f821f3427b85930ade524c6ba909f0c6515be00e839d0ace15c42b78d0d037a3904419893f115e0afc43a45838b0616dc4d78f81135626d42118d73003a0e7400881bb008a34340738571198e233c4598463034624dc47689b98d0e11c22c1c9b50b6e26bc7c089ab08460e7c00885830b1e0114341867701ce331c1298463030e269a2c1c01122ce160ca06917327ca09f24dac9af1363001c7c0494187f619044a049af81160fac4d790831a9526be1f59083135e022c0089173198d26be04589ad1c6e35a49058085195526b61f5908293570e6c1e783c920091e3e3c78bc693530e6c008942e934b044c4d249a7926624b449f49a5882200a407c49a380224d92496c39d0736129c249885b262a24b22c3c67d0b0d26861ce801b01ce4d224cfc4fb1129267600891729337117c43f44438886015c26090bc9333038c01f49918362007a1dcc0370771178667685e1011a001c693497d9da24b9a4bdcb3504762bb24b7ca0305ce0bfc4fe496b9e8607c40f78d3882af04a40ab496580b212f45e7495d896604547db49598a96536a4a6c53b2775250620e86530dc2468204ec09d262524f6061948b017524c613882031b39097e2c08d1a813b097c04e881a8a5310442588529264d22f621495048d673a042988e7a82471acc86b8e7082431044993411f917a04840918127023e32f2483c7f9215218ba46bc75107752356260881a916b22d46f348d195c22b8c3988ad2919716448e581bc9193217c3f6840d0a761b3c6f99192918b210c8a848bda8a20484657812d19d922b629a8f00912351cc00c8c668243224483081211a6d2246a288ce690eb42ec0ee433788a211aa146c2c7068a06bc15580cf0a41031606283370519076615e81d9252a0aca42ac2c90d5120f6160831d071520de33c83ba901f02a405288548213434408e810919d1202633881a71c9d04260848cd28fff0b0418e838c81c3038403647fb8d2e073c15547f98c5e073c31a41218242049c65b47b99ce616c41cf801e8c7717a431744c78196131a2bbd00b20623d622bac5750c7615da10bc2171f3907960f288371a391ece4cc8fa303d2343a0f2c83703c91ec62bc90648f5f1bbc13882032675167e101861283871be49b9859f03851eb65c68b8f0e722cd23cfc54f0ec11e1e2a7937e8daf1b5c75846638cf24d7a08ec11d02223a340948705000e01fc6ca800717fa198a3c2c3811d211c16088808b1d4d1b5e40c92828d6704ac088808b1d6e001c03f8d9a8d170f148ec466f8ad617ea331cbe51b2d197e14a829102c1181630286090809196e37c81c28af312e420083f50af119661e985352855195e16081bc8c9b17e430b464b85fe23c2323c01100910ad61018aaa84cf0ad413346378cfe11aa314d3b50095187e36d86e7224517e637186f5224513763e390690f92147c09686d509ba0f942fc46198d0209f207cc091096611948e887c10f8e1dcc3c1906901f1144e28993248c070d1c0b045dd85c60ca2265c5e3099517261e891008b8b1c047b78b6c8b831d2c39045b9a1c6368a2d7c0851b61167e1ff92192481162669d815c8acb14d42b1c40b1b0a112a2afc42708f214b4282455d8daa2fda2a2c60301dd132e21584cb25b914e62f4942c8a6f022c7754509800a0b4a275c025023212cc96044d38dc61972252c5e90aa631b42ac446f936e090c500444f84aa0cdc82a83ac87bb13ac9d643bb85921a9a0d7c351035d0eb633682ff04c90ae633c93b4850f0ae43c287b9050e037a162c67b05890dae33c9092867f113c4e0433d8d7e432430b433b88f20f941ee83e3079214b419d87fb0a06187c9738ff707590cee1e483dd0fbe4b9a198c42d085632a2168c3891d2108b6274846a83ef312c5f38c15188e04f45dc8c4703ee31bc64286470cb611cc32c85f30b1e301c6278c3d08ca15c45b542298786446a0afd1b5149d03c60c280728173198445e872b0f3e20c49ce407d8342082a038c07100fa2ef414d8299051e0a745f9830e80fb001c03e4071974a022c038407d9866318a03bc3c9089501c66198bc280db03c4038806d063e0b0c12c807706de039c850807d09e202e49519158817313c43428471073a12e422984f307e248c203ec07701ce11b412c82c300da0c4403b818106de039c03890a1036a0cf4078837d07020c74030807d04520c7c116815f1f0202e46938e6105a2150415342d182223adc956810320f6469c7ea40b99f020cc429b82a700ba32d423085af16ce1a7405c85811a550a9e5088a1d091e289a116c259058601b4188807703020dbc0738071214206d419e80f106fa0e0418e806100fa2644114c69926e2456400f87ab255a315a0afc07700da0c74030838101e20c7c11f8331011616e46b0407d863e43a4236887d115a24c402b823f02be01f203bc06d0586198c03b41eb88de195a040cf7303d6344a03bc22900da01dc1bf80f1067a01c4342831d063e44949828195045a020401a893d0ead08b643e89310bbe2314465849b11a906561cf83fd0459020603882c3214202d400f855f032a4494078806d00ee)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x2a4738489392ae215639e89709017202c4b1873312b5202e39e87351301201e4bc873512ad1fa61ce839b119d1d9e06d84a88b1f0e7c2c7475b803a47cc0dc458f8cee163a338c56f07f60fac1ce801b112613d439c888f01030ae48f98679017611c203cc079010219560c384a980220112070c97112f21cac4ba40818952020403c80870ade006c4ab80e10176030411982b90cfe1bf435b865481c312a403c801101c2011232ac9790bef1cc44b844a987f612a4040808707d61c0427785758cfe0e7423844a9810215bc1fd83eb0e6e13cc1629083111625d4478830b1701053e1fd8679029d029e60586e4810301e41be808707f6006c254879711a6020418f8311020a144413880a681030df43cb8575003602ec040457580220fcc0c089b48103222c469879706fa0fec1cf839d003615d418a8105010202fc63d8c7d0dc915d6469879706fa0fec00d80a7020204fc0408de8895301e41be83fb00360c741898321020a08cc4d680a791160fec1f580bf014e13ca119c56f003602ec060818705721cda03cc9a90b6e021c03c82330aea24dc0fd84a88aeb234c2ba88d307f6007400d8311020a26b44458511267a0422119c08707d617dc119464b803a0b2472045f780f224dc4d485b7135a12a22bfc31f20dd15d64d6940d0a231fa47cd4217868a1d6a03cc3fb00360e4410b831d0626041403c8393058e222c05d89ad021101e61fe801107e601e210bc3fd00220fcc288839300f30d141a483470c6a01e410b88de8a230e44043801d26ba26b40f288d28953004402483c10a1a468a156c0811f350a161f59083041d09a62888722814f029c8c540f18cfa03c2119c065026a234a103c08b1a8d04d66898b9b1f05048e4b385f712e903c632a8966817f048c09a4087810e26c2053c01107e603c2043c28507fa0fac05386110afe21541fe83eb014e18442bf8581050a021c2b7839d0e6e081c13480bf189a433a05fc56f0e6e08cc1c8909b030e02fa134c285010e004414c9387072508ce1fe83eb0c2e0c4c18e856f0e6e0fec1ce801b0d920d241c9818701762504239897110c6128c49d420787fa0fac30b8285010e0fcc00d8297051e0b1c1609123017e081c1bd912f0176042444540bf8ade1cdc1fd83eb00360e440c281010176420c4a081071115029e04383eb014e12a405f8297051e17e432588d2817f0a149c889c7116e021c46988f10466068c46f8c41188617e4a5540a7850a4e340438285064226bc45b860b2512202c2f983fd07d60e7c00e801707e60e6c2ec80a70b6a49dc1a294ab0ffe0a3c156865723ca23c44b3839d034e19c42ba8f59100e1d9c13480a108c224ec33f8472814f22dc3059289050a0c8404383fd07d60e7c00b83f300360d2435b87ff071a270c14782c723ca46c405f896711e2218c49d81a7014d12a600e93b6850b271448a41dd81e63aea0ebc1dd050a075a0d2c4a90346069447649c987923f0a4e2c9c5138f021c7b949c5848622da4e1c01d18b526fe49d822d8cfe08b210bcdcf042e3dca4ddc9bb1f7e0d7c78549bb86b60d7477f49b580e6462a4d8c80b1f3126be149907c919f142c241480b8b6e0ff41f58ff312e21a742b7471b8d2a1adc89143ad855e0eb2053c0a71c8d192e03286299c7e34cc69181e119fd16ee2dd88b68b7f25c42df88b683ff01fc7014087935208c40438c4d03ee1932043c56f07fa0fec1f98087052e0a8c349869516be31fc4bc89710e121cc43998c7912ae24548838185071d021e04383fd07d646cc2b780110c5207fc699871b0c96091c49b88df193a01a404188a3271233a2325c975135624549bb864a8ba7174c024471b810e18a40ff8d3307fa0fac8d98cff046207dc1cf801707e64794305856f12ce1c6c48a880b12e21ccc4bc86b7069e42cc46788f090174ddc33a88f122461af4467471ba72222dc0d388f08c530fac0328d12810f202c04383fd07d646cc03f80071b79021e2b7808707e60fac11881f7073e0ff400b862923ca1c6c2ac89568e3714ec2a38f188c53021c11881f707fa0fac1ce86110afe433c38d856f002226bc4d585d70c5126be0088045058e246e98b82a101dd1c6e2b783fb073a00441f9839b12361cdc2ab89ab008a4c5498b88470e3614824d5c97512e21ce448a493780220fcc12390789237175c48d86a88e6f1cdc4ab4087846207dc1fe83eb073a021c3088937219d1cde4ba873712e124de445812f025224dc4ce8e70926f26744a0408787e60fac11881f7073e0ff400b91e5081e1b2c0f680230ade0fec00d808700be1dc48348f950a763a1c96a8eaa919f0b9c482472f92f21cbc4ba408787f6006c04392d51fca046475d408787f6006c097811725aa3b0a03dcd571e5201ec04389b11c1d04e64678139000e3e04046808b19ed233e03f808319ed160e10580648adf160c7c0856f1dfa020c0038ddc90eb02146d045838ade023477e456f9f3e26a420489ab135e07dc7c083fd07d6004400d839b0b6e26d4211856f24ae46cc6558bdd1aae3434015864d1f22160c1d287c10f8e1f343c18045259a036c07393591ad2331c13180af11ce02442368ea119bd160e4d78f8103ee15bc2db89ab136a108c92b83fd07d646cc686802b1956102422e845f0b063582326c3fd07d607f432645838736355c5ee83fd07f6) (ReplayFast.packedGroup 6 0xe3c11881f70c9a0fec1f5801d09da01e42c781f5267a19dc1fd839f073a006c84e8105135a0b5c4454079821201e2092c0a9018a0b240708979099e08c40fb83490d260ff41fd839d07e60e6c0928a9d262a1aa42ea864105b61c8428c863301964fba092c0c5059230b44ab893b093a218a054c0a9122a19540ec80e107f60e741f9839b029e0a8414c8349068e0d0c092836f12c62424452851d0cf6122c47b895305e63e9a0a7c23703b2053c3cb88d307fa0fac30b875b03c9053e11b81d905920e341fd83eb06261ffc2798233029e095c00d83fb020a255c478890504aa222a12bc0112711095649d8961114508de4d680e112f20dcc0ec82c9046e186c2e0423783b20ff41f583f3073608dc12386330ba218440ec823706fa192c1084237846e1d6c0ec423786fa03841fe83eb0c2e07649bb8255069e0fec2798233046d095646c88f706124a1a11bc3fb0036041411b9287020e21ca11bc23710e60be445f4237861a0bdc43b41dd8d86042c17141d983ba15bc32a873682d303cc0348c91023a35da070c56f0e0e05a4070412587fa0fec1518343024905a603c856f018a05a4040893b23e608dc47a8673153a396c2db89690742076449542378ade05a4040893b0cd6031403c8a9d1cb616dc084892703b317542b789750d1a1ac44788967116e25b412a82b1034e156c0e381d926e2252c226863d0f46200c13286d10ae5076647881d910c505a64ba872d12ad031e008804a818b2454054c0a912e902061ce801b010102a62b7873b0152221c06280a906be031c0b4856f073e0e6c397893b12ce1fa4823866b129625b4348844d0b76156c45b91f311e209540d383ad0f461e9c31e88050d9a15ca0b4c56f0cee4ed4397893b10c61fa4248894a818b02a41af856f018a05a4063872f00f20ff41f9839b15e6095c11b85d10c65095e1f989a30baa4ea211bc109124d05a618c856e818b15bc18c80a90189031e1ce86790ce211aa062c35f0ade0e7c1ce872f11be228c3f4833512961a44063844f12ce19dc45b93b5213a0adc0e2823710c624140b4825705da03141b0444f916e47cc15b81c511e2069c227435f8ade1ce444740a98ade0d5c05489ab00360d7c15c91f301810d7e00d8f4486470d540c18a7a82e70d5494540a9815215bc1ab89aa815302a400e835f08da47cc4d186470bae259c0de893b11e222dc0d384d51c9104264b383a1127502a605491f30ade1ce403c810902e6118c49f4173873a1a1c239410987f60fac1ce8108815315bc1ab80a906be26aa054c46d010d028e40788e70146216a043c93b015223c203cc56f00f2021c3978940814f201c48a4087810e029c33a81730d26222c1fd83eb073e0e7400d8e7921060a3c89186e50d7a041413fc27f023a34cc0898cd284ff39a471481171971021e053867502e6222c04383fd07d60fcc38086fb225e23b20b9c27f014e006c0b9407984fe029c00d807902e7030415c80ba80f301e4191817311ca2474053888b010e15bc1cf839d06be3cb4194909d0cf2242c26a88ce8647029c04383fb07d619d435b871b0df60a3c73c4173814e021c1fd83eb003609fc0b982b909ea0304191888b04fe006c0538173057203041f583fb09ea23d44a180a91ce213444af810b112d05ce0b980a704fe006c05d835f010e0c8e1918f9a86bf0fec1f5839d09ea19e423843238ade1b3c445830504fe01e40438fed11c60cbc24f8f1903f60d7c4bf4173911609fc00d80bb00f20fac43388f502e6028c17e8e691c720ca439193c121de225a18cc9750e76255a13fd1f3014d09a6405910a83bb26ac2b7410d80fe348a053c56f014e01e44d5410b87f6006c0828269020104264dc84f4814f222c043856f07f6006c4b880a704b21a0418c81050e36042c0848733101626b405f827f09d221a4251894482130964340871b00f2021c2b783eb12421cc4488810900ca0c8c380924509d22164251890a821301e42b782590d021c6c49087311222006c44583fb010e0c64082839d073602fc084827f09d2152c42c890b09061244486410b810e0c6444580790ade0fac0858701064609c44d880650a221ccc460410b84b21a0438d801b07f604141f581dd124223ec398891109d202f4085832304e223040328510821724441f590830216039c53b8ce9021a334a085cebb1a6603cc085889b03063c2a0eec2590d021c6c00d83fb020a0fac399880b121213a417580bd058626c475d81dd2136209445249b184b21a0438d83eb064609c4032851111b1029e03c856f00360e6c05380c1017643744d884e9136a1cf44ab49b5921a124c48849b1803603044c0c67f073a11aa053c0a7128301e448a40a78ade0e7439980a70cfe11c2053c88b07d6029c72a86fd11c6420c24f48e391160fec00d8897020a4f04391489787d623b2053c88b0ade0fec1f584ef014e225c734835d05fa0bac71c88f711c6152c391489787f6006c37e904f0202412c44b81dd11c602a447e41dd85d6077244bc89701522272053c3fb07d613bc1cf839d00361bdc05386fd0d2a413c84e86e50202307445180f312091bf64a280a911ed029e1cf839d181a029a13fc68104b20fac1cf839d0586491413f86e526b6307c606811117890c6634086bd06321bf2412c18313763c2c412810b1a6523b684180be919f)) (q (ReplayFast.packedGroup 6 0x255c0bb816c82e30fec1f9839b127625e444590dd02ee145c4a584fb19dd059e1188065024a1d4c0fb837f07121d1c1f59083010e0fec1f9801b073605ec4438933119a19fc02e82b302e2059c43082b711410ace1cf839d19ce2ecc17a865d0d7a24020bdc12507120fac84182b3111505b6043887f024a0dfc03287530e8e0fec1f9801b073605ec0b6885110d60ade86e851725aa131a159c17719c60174469412584ce15bc15981250bee255a159c23103ee0194159867f0e3625e2159c08712750a2633a871a845b01941ce822c850b26040324267810e0194106c39d137d082e15182990c3e0ada043c065010e431c22e801b017a071e071806c810f117400d80c1038e1ea41f5908300ca0044445808712ae05dc268820b197a166471e8c0f182201fc35983830956361a105c75112ae126c4b841c788ba019400d820b218e071c05e82a100d9082e22e801100360304105804500ca1d4c16381871235082e22e801b01820fac8418065116e0fec00e8315064204140dc81a30952061c44582d7010e0e7c1ce8c03180a1b920d1c8f10346234a0edc2b30f4e1e6c0eb41c7a18e1d4c00d857f030e02f200bc39f0736005c2d641958d7a0d0c18a82dc824b4e3403240c78c3e082a062d30717da01fc5df4079848605fc780406580ca0e7400880451066004403c9371008901e6a5d806526f201e40628729018e22dc4a5893b091a0d7c4ab412392e2123c4a5407987fa01940e3831d06220fec4d680c7024a065403c86c907d60ff430b80e103d60d9c091407980ca071c1fd8125135a0c74188801b020a0fac1fe861707f600744ba888b11a601e40f283810e9a4cf427982d6838f01940ca8065058204941c582a100da12a20cac011008a039403640e184ea3f2a063c8b700ca0eb4160812507fa0fac11f88d3063a499c308828480cb25d447880650616222a032c0e1075a04944d485b712ea01941448971135a01e439488f1216e068406388b7047e082446940c780f21ca413390b70342071c18980c7032a222c3418086838f01e41c0888b00360fec08280790e520fac90e8267105202843fe82d7099213cc36c84990e9a1ac448440e1916e01944b889a9024a019410680e112ea0a242db939d105e1e6c15f801103b6174c0e3896c81c31ca44d5873700f203841a487e912a20fbc24b886687df061c82c43e7800a348a1b8c02524050836092837107d6420c1064371803a06f41fe83eb0c220fba106c01d037a0ff41f5820c80cb019433b8011009201142eb8a8a80cb0dc4172812507fa0fac00e8611037a01941f3821307df048c0638f5287cf049400e81bd07fa0fac308837105ca160a032c01d037a0ff41f5861106e20b94092820b003a06f41fe83eb0c22019409180c70116342200bc3fd002e00441f9801b07361fe43dc862e875b22dc121891486e300441cd804907ae16dc2eb89750baa22dc4b388f112da069c33481c71e3d0d9e1cf839d04b22ada199c3331bd10d0634986950eb10cce0028c7d17ce00441f98073000a205c3118fca8647237c11d89148613269c18484a3093a256a184c861064621920e2c309038a2524253894e86132184432849310b9035e1fd839d07e60e6c241848701ae147215bc371041d0a26336866111e5071624b849512b505e60e2817902f624420e2c85902fe2182070c07901c22612091c12311a50496254897500f20adc1c4837f116e26a42db872904620fec1f9937105121a4c3aa874b0a2e07dc09283610666258c4a488a1068214049c18f89108a1e6403c875506fe08c40eb81a126ee23ac158830903b623340e2824711b50cce19988a286c3032c301433382da36840348647078214341f5894b11be13f4123806519dd0a26144937112ae252c249897085134dc415b88b712ea01e44d485b70e5208c43a6800712e225e419982bf0cc24e7435880cb104e20bc1b388410f3613e40ed82890e190cce03c8729129625c44bc88a30cc24e7435883410a0214bc41342b792ea01e44d48251116e16dc3948231073e0e6c1998759208e24544b8896d056e19849ce81c721850cce118897500f21ca44d488b706660d7e3a485b7122a25e419c86470baa25b40e390a7066b05d4445433392ea01e44d486a104a222dc2db872904620e7c1ce839b0eba411c84e896d122a255c48281c702fe0ccc853429d98e644e20d4c29d0351069609681a48647126c496431981262662186c40b0cb1056634a815882130f3c08442f9804a422a064c0c912ed088e111850e85ef19d446b425788aa144a03cc6cb00f10956a1c85ce846f53c438a4233822a1362021c04329dd07d620685fc816700a405941dd8056193a0ecc411258100ee20683e6807300ec01c41a9852a542a0d2c417259105ce1f787ea821f10647aa4003821e000a0a7c3d32611042e591941282131024a834001879e0002054cbd9237501e62b780790e6e03844bc876710c602a4062810b0646228c44581671d1a03cc0848904824b00441f982c724bd04261a481dc80f3031416480a901c201e41c7834912f101e603c80c5059202a407083fd07f60fcc00d8647134617548f986a90c8225e41a484cf02e61704319824702020b8c19640c7834a22cc45481a9114d01e609280790572031a03cc125124e02a406282c901c225e426786930692) (ReplayFast.packedGroup 6 0x17a043c03503a5020603f8de080f301fc6f3407187021d82032c2951905007614b82a30719006e1588808802f104c9b34011810e24540328011003a25c407880170ade021c399897900361c6a00ec0110b6e005c4d14011810e245400880170ade00744b8873312f201c449d87e9024501c61168010803b007447880170022021c032808125e624ec431807112ce0eb445b81a703b501c6032801125e6218c00b8081127619d4349801d11e2021c1cf839d075a22dc0fb81db0cba06840d1860b09c1007600b856f0022021c03282590d021c6c48a89790e660d944b8401780ca00443a780170b7e029c092801d05761ca403c833900e21eec4158125003a0aec03280110e521a7c332820c80f30044032874512f101c619a8368803b0044032874f12e1005e00880650e9e25c4092801100ca1d14394839f073625b44bc8017067216dc03888f10cce48744138829106221043d287bd0146007412d829b120a16d435a9398803b01944788697024a1ca41cf839d0dbe187c32e867d12ce41044698079120a03cc18d801c814704940328729010e1af448283ad104101c603280110e8a005c2db812512f20ce434b82bb0e52021c1cf839d07360964340865d0d5e1af436e89050146209c41888410f7a1c2c038861d208a0c8a051c69f0cca264c49d407182da0d8a00ec01d037a1a5c0328087073e0e741288c470dbe031a008c0110249006e1d681f6802301c4394808700ca004460a8bdf01450046032801b07f60fac277867f010e01c439480110e3609a415c804480e3006c0438065073e0e742b786f10dd21b7406b80710e3619740b38171014a536c23840a587f60fcc8818699187230bc0ba817705fa029444a417791ee13ec474417591d60bf4443417182ea05fc4434071803601943768c8500e1059e3d4801a81af019400d86dd0dd21bc41cf839d04b2197434c82970d2618640e283fb07d6433200dc3eb2106006a053c087075901f635b8675239101e615782e710420994118807c8037021c48a8079003608c40fb80a70ade021c0b3839d00ca0e7ca7886df224e1af44ab817101ae260447f848d11f905c603c801b046207dc053895702fe05b414187b712f22104296937a82db0bac445401b80ca01e411881f7073a029c2b7839f010e53c436f81670d6e22c400d816d1275006e0328079046207dc38d8681073a029c2b7839f010e53c436f81670d6e22c400d80c1031e05da0b6c06500f208c40fb871b0d020e74053856f073e021ca7886df02ce1adc458801b02da03040b88177823e222a0b8c01100ca1adc1aa872722e20e7411881f7014e15bc1cf808729e21b7c1fd801b29d24b540b1416d80ca01e411881f70e361a041ce80a70ade0e7c04394f10dbe059c35b88b10e86145400d80c102da047c0a1810682db223c2478882814f021c03280a70512028a0b3c08700ca53c430f40f3810e0194191831b1209028e449891480f3019403c80a30cfe19d418440a381e6021c03c8193182a019438d80a310a2035c24a8882814b0fec1f98699220630e427d88828147028c04380790326305403281eb073e0e7436f80a481e7028c043807903263054032839f073a221c0b68c37014b059c32e40a392ae15bc0438079032605e4032801b014a0a1405e80a30cea2152051c735010e03cc60a806510aa1c6c0b88895128a1bf4051417187fa0fac1cf839d07e60964162871b0cba44bc16b8894814b021c03c819302f201944c0885910f6006c05e890b09a2029471e40a389a238f203cc08700ca01e4051867f0dd619d42b7895710aa242c24d89188147028c4ab416d810e01941cf839d0dde01c4a7886de8147028c092c0871229028e03280a30ade05f442a40f38d261a5413440a380f201941cf839d0dde01c436f871b07f60fcc881808703d6063c062813f05460aa434c89a11866028c63c899f1105028e0b18c33017d01e603c801b00ca0fec96a407980ca01e407393711302041c441887f091a221a03cc08700ca407443d888710de090c0bf80791dfe26044cd408780ca0fac00e9083024a028c150834702da05dc0438209041e182c133818b00da06f2043c16d0022049403280870bb60112043c0a302ee0d0c1a3812507d6420c0438065073a062c079867f02e105de0b683fb01460d241a383f305220a7c14c82a3054204941f5908300ca0e741cd83910ea6082c30f851d0666122c3d98873149623340bb8ef482db028c1a3834305320a8c09283eb2106021c032839f073a0c84372823e814704941f5908300ca0fec1cf839d003605ec18a8321020a028c0c08393052e0a3c0f2816d0dca0b5c4394181814605ec09283eb210601941cf839d03d6305436f40a380ca05ec1908315063e04941f59083010e0e741c080a30952060415b823f8c6e03ce00d83fb020a21fc44e88fd118e03cc02e8ccf047e22ba15bc4a900ca0fec1f5839d0dee13bc0b8c0e708e1028e00d83fb020a0fbc0c28171017621fc44e88fd118e028c869417b824a00440bd82b3a22e01120bdc087127626740bd41e58036452a0bdc57500c905c633f839d00360fbc27480bb08e505b6190831f052e17e4a0681e482cf0fec00d86bd0dba041480e412580ca04943a983890e8e0fac84180870022059c49b804512ae05b46d0807f02e105b603281250ea6))) (q (q (ReplayFast.packedGroup 6 0xe0c2b38251074608543bc42bf8756068c20483c3057e32c467e8ffd08c61f043e387cd20d24b34682850d1096340c686812d12990afe1d581a30be62f9c15f8cb308120f0c68b8d11025a11948e885d30f8e3464834884b129a348215fd15b0756107425e849f094e4cfc2fa800d00321eac15f8bc117a22eac951847904c6118c58042bfa2ce189483f415f8c360eac04181a317fa057c03f8d1282bf0eac30d8083034601fc2f98be700ce17a48ad815f01ce45cc006800b00660afc666807f19f20eac04181a322e6039c1e1807f005e10cc0158d170c4611045af915d04a2085422f92bb0f8206243bb94de857f17a420e82bf23fe058c1c1818882bf0f0c03f815f020e11b431e807f1a2e18fe2328a148c7b32c465e8cad0c6f00ac2fe415f8c360eac04181a300fe17cc5f385e9083a187c31b862319ae057c7fe4637a2b6110415f8b5f001600548b3804501ca4144312d3ef210d188e1e1807f1f6a346230fc07f1965186e95e807f0c0b0214687460388120f0c7b681d1070214ec7c045ff984217f625981a68bf33e0442592de88d73ed469442b1812a039c847915b241a264c23582dd11b905f682b804d22b6545c07280ed20a24fbc158417582fa05d22fbc70f0ead0c2618485608beb107414086870de613d22f8c6f30dc2408c96a4283a3de0a0a2f3c76b23f1176e04a91fe873b053441c436786ce0e722e9c7ef2599173e1a792768b533a248fe40b780b2025400f40398b9e41ea004c19b00ae00e4a6581bd064202dc00441b1931611145af80570072174c0d8826f00220c8404b8093016e002432e92430b52425a2e9c1bd0ba239cc6a945d1837a39cc10c45cf853e42a44ca45c3840646fa0acc1590a3502ee13880ba8b8342e412945bf81ce4ae22dec1f9015250bc14b920e8b77001c5d683c31bfd16b673e812b21950ad615a827101ce41ca2cfc6f90b3d054688a90a302a20b7213dc27b0629168e1018edc8b3b117c2b483a28b33080c98f458fa0520e24a78817b0f6a1dfc0a386a327de4ff42d1904c8b07325c87f8d188af307e42f480a90c7e19245af87e326221bfc9f343fb883a0fea2bad2e50dce0eb22b9ccab17ba52a22b7cc97177652a228ec3ab0a39156e5e68bcb29523282061c2710176030c00c845d22d60ad22a2c4b324c514de2a08d608a5f10242058d408a3b0f2c41f4517821232fa227c54f089d029e05387b88a2732749058d428a23001c654450f9ea250046e1450da7f2127a284c13f258914062f48c77285a3e4227ec355149913ee0488113016113be29d8caa89db001c6e044e1a56e456226dc29d12b113660f68dcc89ab379418a8dea89a3117c6f144cf8676447a263d393090612e427644ab82921c0a254c5f317ce0a0a253c4bd2349127e750854b02864ab4069834f0a35126e2ff844d87ca113224cc71d0c69123e29e81a2891b47747ce4487800e35ea239d2571cfd113e3768bf90dad00260049274889b103429a845f0be90d9e22083668887080c9e8441f86aa49da208c35913fd10160078033083e06e21b3c4c10be20ae2141c445083a17a40be831d16be0a0c40c8366824732cc0918ccc87fb151c2998d6887f717a48ea435d800a387a0bcc5e902f211145af435986b23e041ae8f7087e7375c0038f7a87df36f40038f4a87d73e6c6198dd887bb371c6198f5a875b110417a839c873f179c15580eb29650d661ac8f8e873b11045af905f0571014e0298ff087370f448e94369804a09921b3c6f90c210d960fe86e325410d8e834894c802300444c8435f8022110a19cc0110c090cd600883dc866700448d4432380221512190c011275d0c760089064862b004462e40438022010a189c01124610c460088e96861700448fb4309802243da17ac0110d710afe008929c8577004482e42b98022101200fc011003d0ade38885528563456484342af845e0a94036933885373cd4798429984064c8a133c031184e01142b0826b27d9068e133853703460a2e003917a85134a4496a41c783f216046129465038e463a142c00703f21604942824d1f7a414a141c011083a41942bc8209252109ee1eb892484d307b41b842678346338a132c45f28ee071212dc1a3041908fe1698ce5010a324a116c53719c908860458f70841b14dc67141a383463bc20f5c40d0515068e0d19341190a068c8d78eef03d60f0c7798eed0daa3b54105c1ef17ed07ae0d192571df1068e0d18da103cb021477541db87923ed20e8c3c318a1068e00381a2839712c429384da8347068c2f980051ddd071620589ea83474af40d141a788be14d40ec41a398663c720c0c459103505fe258852703b105e600885e908424194222805518ba05e42bc859d1546475c848863a82fb17a42228bb516be16740bc417583f230947fc8175044218920bdc4b7251905e600885e9088a015c20e87b123cd05de36a840d0bfe3fd473b4175888a17a4612822103f218d412586b717e21d1c8594171822a03e20b6cfc7000a379206ac011012a48e4080903502c2197c06580d5241a09ec05d416782ce3f142318e6082cf117c2308e5c824b0f3c2254123883a4f5c62f40f3811601fc79c80f1800e36da06bc08b0112142477f40c799d233940428c331925029e00881cb03a2007a052c01106a6407a051c5c3215216f2010c021023a) (ReplayFast.packedGroup 6 0x333c7b8811301ee42048c580290122326401781110a3a109c1d583d71ffa3ed43e087c71a521f343c183150a964954491441b822203dc84081dd04f632648c58409083a14742f482bb12fa34a213dc0f702220eac12ec5bf0b79077607b90810be62f9c0ee80850add077607b90810af2343a0e7c4410bd231b4388863b039e2cec11341d9a316464428e84270282106c978413788ca00a40ec40f78756044413d860503ba187c222910f0266482c284932b00ce188c28980f7011632cc12e8e371a0903de9958cfb07de391474f8f51081e04dc3828603012212d454b80f71e9e077c3c686f90f8a3d22311c3c3079614740458fc88a270eac088827b00ea077430f8445221e0514099920b0a124cac9538623011632cc013825d0812144c1cd87c5199a346418787dd288a03b41bd88bd1a2e2f846904513a4164cac245ce371ac50976088827b03ba4cac1d580750c3e022c65985f317ce111488781450266482c28492a700ce334c2898d45178a02448e2905106f6189420e8be1063a352c25c848b07ae4da412e462599a612d405f8d410f1e03da311c3ab022209ec30281dd0c3e11148878133241614249958d0f1ca23dec7b98ea71ef2103c01187050736024425a8bea83bb4af4302827b0a1204441d581dd0c3f0f5ca0a41dd8c3e022c6598cf901163444045851d03c2098c68d8d1303aa10240ee461f9ee2343c30f87051e7207b47bd8f730786105230fcf711cba39147128e651bde0f0c30dc11708291816003827a8bff04bc20a45f5825e04646ca427b822217d413d433386660aaa2fac0e707564ae22e9d16704f109ee2e98bfd04f604442e992570b76325c6db83cb1b9e35f426c9227082917c62fa85f11b6d17d608e89bd1b0117c626c84151b9d09ee2e98bfd0ba6495c13d807f1a22044492b85f100fe147402c8cb3025a346c2fa8cff1a06102418a897d1a0917d6088807f0a3a344c0138d1708120e6c3e287dd00b212f418a8eb11a3222f469045f182220eac92b807f0a3a0f5c505417f881200a423291d10f8e41a44a68d0d109605fc68245e78896177e2a08d2084f7174c92b827b00fe34446668113196509ee2e9925700fe344492b807f199a495c13d861e878f23bc18a427b822201fc68d8cf90122044403f851d0756344c20489a5078e345c3e08773106a09ec68c44158ada0dc620a83708ba74af428745b987021542241d393090612e427a455b8dde1e12287c4a909ab181464b44a980fe0b1e0458dca84cf0f5c8cd425d8d3a11e45a64233840650220d7c60f05ea42ca0afc73314750446119858104ba4a2408881f91c324a14126821f038d0446119858125120974840815f07560444254844500ea47bc0189079008a01cc69d81af04aa099c163830988da047c237826182ce2852088c2330b024a2412e85ef0bd2044413081410466420412e8581251252a48c585e90bde0444130815f079e0c246479191084e106e01482648613420412e8581251252a48c585e90bde0984204808b1afe13446f18ffd0a6a04aca1a87c703be41a420d932284c3168c15841118466057c12e8581251252a4840918b0c3a04448b98443001600b479281df0ade0f3c01284150116364c7b894dd022e378c02f85e709a90446119815f04ba160494494a92102462c1e781111922323c7fe842708121f1c3e290690fba25742ad83fb195615040924111804a10540458d931afe118c8ec809102222b3c3e380db0f0601140588261244908ce1199257000e45ec119823103ee001c0af8dcf02fa0f0400392570b6e108c64b4233a57a08cc02c83ab0bd2143c2228509100201d40188b5f1a761654184825b011a02246918d27196a34a41e19260861300c41844595883a12f418e450f82be372c0af808b192d08ce95e82330756096c04680891a1d12a62dc8433811a068a119c15f08664cac25482332316111488794390266143c0458f728a1f109c6a0851319a632e42938594846717cc5f385e90466143622284efa54e01d40188b5f20fd08ce1e1843309524cac0af82331b2632646f184b3004a04640d3423382be10cc99584a90116464464a802b0786109c13241d183a2022c6c98de30c0643620e8c3c3081246446478c91005208cc0e8838109dd12a699585f317ce109c2f4841d0df212a430880c52316159c40c8409078613cc27a852308ba4f1c1d14433a57a10ca262c02b04c910ce213815f086650e4062918b078613142869191192a324464d811b0c6d1436a1c918b011600946c985ff1bc5131620485f317ce1b5c2868c95195600ac2a081250fb61f0c262450d8812022c0128d931b723dc410e876f0f8a13166fb92ba886710cc08384c50c5208244e544c58866041c0af83c3098a482c10489cb08da177c286863f0c7914360458def1c6a426428744c5898a022c8c88c8f1922269464d44c59b26378c86c89a51ee110ce0af84a9231610241e1834d191e325464892f7193600a4131811308c647048ec434d811636e486c8f71057f07b46cc42b1883a12f42f886108283039c84784c502821f420afc15f0b02097494482b103f23864942824d068a071a158c08500fe057c8408d0e82bf186c92b861b0756020c0d18bfd00fe344c0af861b010601fc20483c30756068c0178433057e039c84782b1098a176c22e834d0266)) (q (ReplayFast.packedGroup 6 0x67e046815c828b051404481450116067a039c58900e5067e106814501f2078c0cf8007045a51542f98be70062001c2228057254e443c904825704b609b41cf4257979e12ec12b82e306510e7e0038f7684db008c259811902c5096e0038ea6841b051407c808b02bb001c7b9414583c616840cf80f9000e015c0a28165041a057418a85e1079e51ac20487a10f8e41a40469491199d05760a280f903c6067c2f98be702ca5154018844500e634ec202815c841b051407c808d04b5051607c81452416338a0a2c1e30b42067c07c8d13041a05141368cf0828b51542d085f317ce00c4003844500ae4a9c8879209028a09b420a8d5a84db10241e885e50f41083610694550b4217cc5f38445254e443c9048075026613240158409079e13646b18cd9096a149ca22816308be33045929327073e0dec13686cb1d59136620487a10f8a443468c44d5a87232d220acbcf097612e4171848506532f3c25c841d0bd24bd418591e50c224a84342820906f60ca212dc0071a45078e07b80f9000e078c26a825a83c7067c07c800701ee078c20a840909b2022c222910f0266482c0038fd11d6a2a5ca1c8e5e89b303dc68a4415800e34fc0458fc2833f03e44008513082a03e42ca85f317ce136428e808d0b421424003819e8a3b00ac204839b0f8e41a404680070a3a0224693451d811251540188007088a34a476c8cb300ea34ec2b044d9882a136407c4513882a03e4003808d0112348a26cc0f709ab023400380891a49105607c8509041b001c10640f981f2105426a8da124ae02346e544d5810603e420a8491a4ae0792243c9d5069e4ab220ac0f922f5078e0f18d1488230e442ab8410878f03dc04042c787a60f3c80140f9a57a03e20d3c0851ba5058e1e781a682af3dcc09dc0851b9d03e628985a1006e03e409d815727f214e420a816325da103c8c5802501160f446dc8de529120e6a0b1cca5192a32746518cab005615b420483d127c622f20abc13b0a2603e44b285a102ae058c976918b07a2022c1a68f711b72186c6c9416382ae04ec28980f912ca168413f816307be37fa0b1c3d30be1055e09d80f90a2616846528c95193a0f442b684090f421f243b1815702c6326465581d583aa45b20abc5130b4204ec6528c95193a10241e887a10f8a1f7407c89650be62f9c16381571a4222f4651413b8a2603e42d0813b00fe14e48c583c725dd105637c93f912ca0fec2a7838125d61d743b0858d15161c4c97a939503190f1e1e785390df20f1c1fd854f07024bac0c98a8b0ec104ee28980f90276058c2d0918b00fe0f3c97783c7881210b40428cfb1f0200aca84839a82c7082463b413b8a2617cc5f380f9058e16844b2827f085a00dc03f813b02c6346a163c43d006e17a418a8013002a0b1c0728147007d0b1e8b38b5f212a4fbc8c341638a2616841e780f904fe25940ab816303b315bc6824163881200ac1cd87c50fba179a0abc3fb0a9e1bb41c481570ec20a5433b86aa82af0fec2a786ed071207643b081630cee2a2c8c2413b80fe33fc6998cb904c604ec6a185d3078d04ee669842d0a5a04ec0ab427f806e45ca0abccd3096a34cc67f8cb902aa09fc1318091245e1e343c587810fee02c405584910a0903e607c8157082a2ff4163441580fe03e2134c0410555055e07c851302ae01fc26a8269090e0d342d085f525da00941e884150a3909a620783df09b20f446e08d9b1be215b408b826889b317d401283df07a2147426c84148a3b17f46c844d581f20d8e03f8dce869b38d46dd81e71b71055e28980f902ae01fc2d0803706c60d32243c08b1bc50d36976917307a20d321b1c0370a3a0f7c1e883631b8237c415f8d8687bf0f3c3e94363806e14741e8836303be1f8c26c8dbb1b92121c3698369025e0f7a1b1d4351af617fc6c0415781f2144c8c5840f006e147426a807f1bf636f46f68d831c0a04bc0ab846106c61dc226ac0370a3a212c3f181df00fe37ec6c181ab1bf903e607c84d48acb046c259845f0ac916f60428ca283c3078468740f997fa344c2978513079e03e41f08429085a32546518c9b1942117c29a802b264e1b2c369817f85a232aa07cc03702fe45cc1e781070c7a00a407c8d370bfa334207cc3cf0c7a00a429784c51a0603e466544c5879e16f20bfc0370a3a0f3c0bf8d37098a33f20bfc3cf0b7a340c0bf8cb08b7b131468b456f9c6e32c20bfc12d02fd147607391670bb5144e07b8d1501ee01fc6e8446ba15218c20f1c1e31ee902060408c9f010a3492040c08b01010eae214842d1c1104465e4807f17e903de1d580f70222491a202c0311a760a5413dc0cd231d099e202942e81ef03dc1d581a3011a020c6e580f70756068c044925722e9076610f837504a103de2f485f317ce143407b41cfa1da22f207bc1cf01ee12a42f4942d04f503de0e780f70af212a20e8c07f1b95073e07b85e9039e080c9b980f7039e420408883ab0af207440738267017507468c591910a5e1474235808503b20742235c4270756326486c91d10c061f043e28ccf0f9a1f741d792990bf1106e0428c9683bb039c25e8095206a319c8c741cf839e03dc84080850be62f9c2b741cf81ee42040ee827b0222147420d8ccf0a264364073846b062a152c81481cf12b2243c1c6446ba10211ac64c451383ba09ec07b90810836) (q (ReplayFast.packedGroup 6 0x169c2f48277267202dca42905104b2041c1a7846f05d23dc213bc5850b4e10f42f4860d0c1603241794181810e058418440eb8366183430585f701810346236887c818310f401b856f1762007c0c09216816f17cc5f34093806e012a043c08702c210f401b85e9042e09fc1594087806e03e40088161010e06d402291730642015c0d6408781f20044068843d006e15bc2c28161010e41d449e80e701d6156405b80930c12226417a899300260302049c0f9267217a4950945b21f20ca4155834f06a220e41748092816f17a40d9860b016e0d3c80e82ec810f03e4008858502c2169c21e85e9127a2a2c07382610c161824064834f05d2021a130c761056e1d62064c43d006e15bc02c8bb10191036623f80d884b73e442bd85d3171a078e3958b90819301640f14087887a00dc2b78f710ac2022c046827719cd004621e80370ade03e404381610bd20b4c2e7861904fa011402480110c22191432080c900260fb412d826102060d440a18043207e0102169c43d006e15bc07c82dd010e05842f48045009206f493d80150332098454a827722ce010c1a88377031e15449de82d28b9f0b0c02242dd81f245dc21e85e916be021c0b094a704c2039416e90fb00da2ad216ec0f9087a17a45af8161010e45dc1308277294e169c2e786e70bc22a2c169c10705ba0b4a2e7c037294e10f42f48b5f25ca3a442e782c500221d643d58713008241422e7c5e90c220fc421e8b5f04ee173c179c107069e0bb623782ed1ee1098608f826108de0194a08426188da098205ac0b5162a2bf41798b3e8b5b2e642d68cc1025a356a2f0c5e916be1b9c36d941704b644c22e7d27b087a0404082918321b6173a2edc43d06a252021a7c34f270222e22e9c57b171d0bb64b789e313da0bb44f245c183162b5c0c940b9936628a45138a2b14a602e44ec424187a609022c4cf81010a022c65544c1898247d22b7c69928610aee24382ba8adb240c173c91305ce23ba120c3cf1fd108ee11d8241046a2ba211dcaad04762aea2b0cf71010a022c64d42d39ef602140458ca484ef51fca54423f847e2c24590423f847e0bfc1798b12847f2bd41768af8835b08fc169808d035909661a88b5f29ca0b6412d40118c22184c1f8801084ab01d48e240b5982e2c3c1738b28812715b47c44087887a17a45af80f90b4e158412c8277010e0d44a408255012a025c05a865d0e3218d41a28189012510161e78fc884ab03e42b08259087a17a45af8037010e0d44a4082770b4e14bc8b98093a03a4de42b740878ac2096407c843d0bd22d7c1378087243e45ca043c56101f20964043937904de10f42f48b5f1e1e0aac6bc85ab0431021e07c856104b209bc21e85e916be095400c80930556490c2d5808684ab015c07c856104de096421e85e916be460c12a840481a300dc0684561887a17a40b0856105220d442c480e703120dde1bb94ab069249da2c4c43d0ac200dc2c4458d887a0d4438e83b48b1317a41a88a4d01f206f4022942926da264c12d93a7203a15be16e8d7886a30d541a886348adb1d847c885310f590346049933501c6034406c45618be62f9c21e85e916be03e40de80190332158463381968ac3034463382aa8a5f505c080451d806e227a289d28501f1058607c857902c11426a2780d88a07103c2974497802a06e220fc7110a9a1d7a20acb91171a1ccc59a4319843e49dc38990b085bb26dca648a3682c305849a6823103ee03e40fc85a7087a17a480e828911720b7418c8585082a00dc236841f23fa06e44218be92172011c125888906ce0c4c1f68c57229a0ed220fc43d0bd22d7c00c801506ce0fb430491f528f910560b0901d1d82154c512431985ba0c621dac43d0c5e0ed4290431981f207e4a34861285bb058407c843d269a0a2445c901d0bd22d7c11881f703f2105426c841f05ba00dc4488319080a065c9f7801522dd0b7607c81f9046207dc21e85e916be0a2426c88432156487c15284810352032c06882dd017a0c4c4c6888d1102125c427441f82b6107a26cc00d0032024c0dc826f05564fbc8b7441f846207dc44884051d82154c442441581f210f414485e916be08c40fb81f923be51941f8921f23e2460c2028e23055510168c18196851303e40fc824e832f0aac99a819682c303e40b0843d0bd22d7c261823103ee0a2404e87170ff218d40fc8253051a45da0b0c0f90af203e42028161082a0a260fc91f1051110560fc85850b810a26144861282c310149a6843d0bd22d7c11881f701f207e42d393390372093c0e080190b0a505c080865f27fa058423680cb0aa61aac347440580b210f42f48b5f046207dc07c81f9012a460c127840504de4882202c0f90b4e08c40fb843d0bd22d7c0fc81c10b0a505c194439fa2864cdc40a4329812a3b4c060424f843e49dc1a4824e85bb10f42f48b5f05ba087c20f42dda7fa487c896429b9c760a6a136cf810d3a3f5a12dc34f27020b7212bc5e913163202116c5411f0104de0968136841b3fa4804812d1ce9072e20581ca83c7505c90b414581163f4a001c003199d046623b850281f34af40a280f901ee04640458cf8823317cc5f380071e9a33ec2d08f4303c63d2c1e8811929a6001c61f8031088a015c953910f04ae482208cc0071e96009474f8f4f023217f20f1c0070a12534a0a2d2bd0289) (ReplayFast.packedGroup 6 0xdc008843d01f217a404d80cb18ee085c10182b2819710f401b856f01f2004420e85a70bd20e442d193e90b0a451c18e81ac813710f401b856f01f200442d3809b07f616148a38eb0813703e421e80370ade021c01f809b22ce0ddc1c6409b84060dbc1904087807e026c02b8055035a00dc00880cb01f2021c04d896505c21bb400a916711f2033c06884e922ae18640de40d1a9b6255430c856d1f21033e07c8015006e182c05440cb8136015402b803f035a004406580f907f616142a78258819b14b47e340cb81f2004420e80870136015c02a8401019a032c00a8037037a01149d084f4819b00fc0d640cb81f2161404d80870022259421e85e90d4a032c0db834f12e63e4417388e0819703e400a80370153459c8b991fc813710f401b856f01f2004420e85a70bd247948b48093897612e440d861080b3150402c81170226331a043c0f9002217a41019372807f10f401b856f01f200444b2841d0b4e17a40fc92570a72001c5ec80a923be4c3c01f828918ee092c0ad85850dc2479494f85571fe619740098015105a140404393ef23fa038c06c4087802a06e4161816b11123a3408b8cf68087195c1c89029071900fe20e843d0bd207e429c91df16be085c63b8585071e169c14782c1228e125c5e740118022010c01f808701f216642ac80f90406519c21e80370b4e08cc0e0844304e6011407793ed090205641534087810e0a44150803f008600dc07c801108861392043c08701f200440218599007e041c2aa820328ce3ef421e80370ade169c11981c1088647c4155827308da4cac02280cb019e033430986e31f7614bc22d82d707da294c8ef8a08810f03e4008820300861664064403f81f20044101804328ce3ef42cc843d006e15bc2d382b5010e11b406482cd0126034482882ab028e00fc04d82b681a310f438e814d01a2197423e8f2681a317a437182d5098103263b481c0818308d40b3409384e61bd4344408781f210f401b856f0022080c02194671f7a021c1b7907e810f03e402180110b32154421e85e9010e0d440c7408781f200441018043006e03e421e856f1f7a519c83f4043887a00dc2b780f90022080c2d3858500863a240648087012641d42ac82030bd2544c1349169002a015499e82d701a1024e0088087012605841b6834729020302083c1070535058607c80110406010c7448093010e00dc0b0889f0725058607c80110406010c7449513123e161404980870aaa169c064843d006e15bc2f49257000e0de41b2815b05b61fe40cb82d71449024e07c80110406010c043843d0bd2024c12785db01834cac0d6409381f2169c2c280c90126080ca89843d006e15bc2f480c10dc64fec40d87f90c6a0aac04d82e304a6416c1898324818303e410192a08127080c148826b02c21b8c1718324810f03e42c280430022080c74480930d4e0304043836f0301021e07c8579040601842d38585019210f401b856f04063a242f4951304d245a40098015267a11b4919881b0dc61c5c48b8f81010e21b4438823d10f1030600880c106de03e40c0c43d006e15bc10195130641030607c80110406010c74485510181058610181b9064e005417186c7242d030600880430bd203e410186170dc63a2448f858501261a9c2bc82ed12aa10540608723036a0c92049d0750599010e07c8585087a00dc2b780110bd20fb430490f9008605840c184a50ab21c443fc81810d5609841bf828d01260ed491f90da830717a421e80370ade0124022858d030641441da850b00810b36135837b01da0b320b0c5e90022010c07c8161030200dc87c83ed040610f401b856f009201142c682a701de0aac0cc933c854f120498d418181f2004401b8609040609ac44f832e82c300dc87c83ed07e210f42b7855b0af20e740b090750e2e206c23e80410a3241440c0814705560dec166404380220b4c02185b90aa5010e07c858505e61aac2f4843d05a6085c01b90f90c120fb41f8856f06520a9c1c9875700861c3c00c819910360aac23f845b1e1e11b2153c32905e617a421e82d3042e03e401b90f90b0a15bc0088203000e0a9c13884d9267a4ce4155839f01c61424a61815a854f03e400882f305a60dfc48f800706521614355842107da0fc4236917706c20c8c0778019019e040416b82a6865303e400885e9087a0b4c10b803721f215bc1018321808a0c26072806d26724142179c51d05a5078e5c681e3171d0b4e07c803721f218241f683f10b0a10f42b7801105a61aac17985510aa61d643d780430e1e1c4c23680190332206c91182aa85e703e42c282d300221aac3048761123e1eb410182f305bb0b747c042f381f20044101825285db3e0410182dc84b309643b042dd966a2b4c11e8a9a85a703e400882030c1209ac19742b78bd22d7c30986f509a509de1a8871d0a4109a625f88d4830309ac0da833282c30fb421e85e90ff2275431a91bd21b5041e2a38f350a623caa075ca25146e1cf450040b7882a2894043c4ff00b3337c08e8e3080871c3c389881b243e007c04d845704d1004607c9081087a004407c8585010e00dc0b085e9016e42e410b82b322ce0e348bb81870b0a096401b80490086016408380d0808710f401b856f008603ac99c40b78022021c0b080b7030109665459176816f45dc07c8585006e459c13e843d0ade))))) (q (q (q (ReplayFast.packedGroup 6 0x1d4432e80b70716445c16081c10c1e0c7422884550d1d033e00480f90be62f9c01c81750b0201f42cc85e9088a004c10b8b5f02f24c8c05b838b107a0b24912855301a2095a05bc5e900fa17cc5f38039088a0564009407d801200e400980f90be62f9c0ba85810305004e00480390be62f9c2f4844516be05e407c8581019e004c2cc8031016e01f4068c62d20f102de00480390be62f9c2f4844516be05e4009809b0aa618ec0d8875e8027033c0048039002217cc07b8be70bd211145af817901f205d41118057265e160404d81070346155411a9277044a004c06883591572183c0d782f5037a46c41cf811f0821004e997858101d6080c221801307da422405b40cf81f2002401c84450bd217cc5f38b5f02f2088c067898b01c6098435181470555033e07c80090bd200e42228b5f044617cc5f38581019e00c4022814709fa41e415582cb0c59033e07c8009007200442f980f717ce05d499781c315f6033a0e1c0390012111431d81b18baa44f201cc01101ee00e42f4800901f210748d9932f010100e600480f9265e03dc0088039010105e60bc82828353105c2ce4197879225f20c0c3cf06d1028e2db80a2824b10240924171879e09920b5c02902e105865ea81c2819341d4064414583da0782075c5810b85036620b8544819710241cd40a7887606a204dc3112951025e21383aa810f105c26e407b8e523cb2039c3890f3d011e206944a80871064275403f9d9e3b8a01cc03901f200242c081f91ff230948e3831f0632002407c8c250b024a247fc90c70be62f9c0e34039801203e499780d88027160410191f30381002607b8011007e004c2f9801117ce011c004874700721bbc07c85e9088a262c5af89070c5e39cca548657071500fe01c80ca8013010c004803f01f2004c2f485f301ee00445f380470dde079c01c86db0dce051401882190ba239cc0dd81b1248a0112004c0430022011c00986ef01f217a43498743007e11144c587f90c5e39cc2d881bd00120b1201fc0f7002217a407c804303ce00fa021c0f9210217a400880130be603dc5f380470c12182c07c80390db61bbc0218057088a262c18e803116be207440d808708b20c4c1744043802203dc01fc081007303e484080f903f2004402380130bd2144c3a38039238e18bc73981ba8073004c28980f70022011c3a385e9120e111408880130be600445f380470e8e17a448383f90c1203e41c2837503f21b6c40d803f22b218c40538e73012e16a2009c0f9210200442f98be7008e004c04d8057062a00e407c80730302060a009c04701361be420e807305ee03e403d8315002a004c8ef804280270c542f980f700222f9c02386f901f2182c1eb82c701d6230c00980d080f703dc008809b083a03e403d91df010101ee008804701361b8403982db0df2058403d89af2152089c318407b8022011c04d80f90df2097403d409b80e617cc5f3804701f2026c02b8181044205ac0cb422181f217cc0088be7008e01cc04d81810072060e22285e9042e2d7ca5481828073182401c418183f2500204dc0f70022026c040416b8bd215f42c2860906cd026e04d844100e6004402380f90bd207e410b8b5f0af200fc2bf86331ce606e2075c5e90afa1614304836712524314455409b81ee00440408073008e03e42f481f90af201ec8e381c1042e15fa03dc0f903f201cc07b8011008e058494f857f037239cc3188111007d01ce07c908100e603dc008807b062a0f5c163892480f701cc0b580f70022011c07c807b01d6015c04d8145088208642e88e730376080c0d740eb81ee004403d808081371da485286750466070437f860f06bd01ee0b580f7002203e40fc800703760704739876904320b1c00940738a2605ac07b8011008e03e42f481e70302088402b844516be01cc03d80cf046a1fe493b862f0b620894321865100121bfc2ca8335082a03ac715809a846b4a7c1aa835321c101ee0f382030b46110c948807b0aaa422416b80ea80e7111402b80f9008e1da485286750382489414a82330c1e0bd437f859500e508862f480f902d603640f3c4210c2906062f98be70bd2143406cc51301b105ae2f485f301ee00445f380470c1203e42be858502d60d9c02b818103ce02020b5c0f9002203dc02381e70c1205ac01cc5e9088a0c7401c890683cf481402341b5a44a459a0cbc031241651ec0c1c39104660e4a0a2c1451aa1032e0658080830317a402a842106cd05ae840808082c30a7c1a4834508d5056e8ac942e82b3085c5af838704a9051e0188d3b052a0aa413d40ef8ed20f5c54a8c8c808f03e4840804681c711142f484ee808f0044923804681a303447c24047808e036600883c681a33dd40f38d14819f355c0458f808197420407c409b8a62353a043c2211a69011e00880f90bd207e49f3861316be15f4129803f0c6639cc2d88a6d03720a941eb806d008d00fe07c81f90022099a009cd510846400a008c5a10be62f9c008803f062a03e404386ed11f21be421e896505c21b8437980550026015c25b80370ade169c32e847d246613a423385190136210c462861912aa3e4417481f90359026e2f4843d007e00dc2b78011010e1b8437980f90b4e197423e84b704ee010483f4087802200fc18a8057083a03e49878055035a004420e90ef007f17cc5f38087007e) (ReplayFast.packedGroup 6 0x536c32b85c08017003c073805700160ad400e826f0aa2170200ec0e71b89002e00780110012007413890b322e61aec0058037088e0ce200ec5510012015c008860b00fa065400780d12192234403280e71261003e0078011003e1be40688057001208ac00e81950ac200e486384e9030a061ca37805900da2b9c528816915ed01b61788b271636128c4c44059930e28dc2518a148073002486480d1218e1be42b08195083a49ec25380b700b200e2032c5610a8201b200ec00f0022007c37c841d01a2015c00490c90152138c00e86190b9e002c04f401d81520074274918b0df21584004809d0c0e03ac0678afd0182111c178806501262c52075c35b05fa43642318b0481832ce41d08b30813b1be404e929305d101b658f82ef160d003e008801f0df2015c305806d0182431c0dc800f008a061c2b08541016d03063058009045608ec8c590d91c6e04247f0401f8022030400f40e380fe378a00fc0d10012432407185d926ae007c86394c50379038e06880092192247c2a8801f218e06f40e08591040608642d68a24818300440688057001208ac864860b123e15442368aed11a203045b1407d802201f4068c0d110ae47cc0da40d18b02182c852876901c5033e0548913066902de5128b1f05e22c1a049c093076651e2054c41501521cf439a8ba0815310545a087311679027e00480371e4a111c30382b8813b4a440df82e90032040417040938df20b8440e82a3056101f600490c9003d015e0fc8009250a0dcc02b8df5049901b637c86e105c2207425e82a3013901965968b570e662d6a02bc37300970e0c02b4039946e1cc451d401f923e154420a401d946e057c5004011801200442c0801f083a184435f85eb07fe4c8c102806505323fe42c4801d0072176457d89af0b6900e68f9922522ce39e200fc011264600247fc822b040a077c14c801f293e012c04085610b12247c2a8803915da08e454d40398aa2247c8c58039078a2d445768b9103c617543108b8880971604032801c807334bc7ed8bfb1fc1007e0089323040a3fe42c080090456162448f85510f5a4abc8f9922522ce45cc6168f6312f6059a00ec3d5006e0ee40258fb901da4f6481f4011a10200e420e80110012007ca4f807d00da162400e809309ea20dc1eb918b079e0342049c41d07fe024a036c011003e01f40048039135e107401b9167071a0a84022818700da13c427988cb211a0fd41df407d803e00441c1807d07ae07e482b85bf23f901f60fc801f27ce0dcc01b80450ade0c2200fd2850b1200e420e800900fa2bec4b986950e4a473435f83550e3e0cf4150861128de194c320865103660c2c2238037003e45cc04f407d8172002403e4039a102002405480cf007202dc2c48081293e188c1eb80d081c73c848b340b78ed20eec2c280b6819f02a401c838306e6033ca1793bf22b1033e01c80a903f2184c00485850776527c06780eb07ae038a075c25f00fe16ea071c3cb01a32d5c5ad872b16b1033e1b983830222015a054d0810072004405480b903f2002411581df088e462c2b0858915f625cc39286bf0e3e0a7c36085b30572183410c80cf06b62a1c11c8ae8819f3f7c7eb8bfb1a5502e683a80ee816f4894a1740a980720044004861304a602a43928355067a4e141488407231608ec00487bf285e003c01691fd01ce01340c883c10a4602042b380b700f2097a05bc44b0fb61f643e187cd05f245e469740a984a6032457d8f81001208ac11d4039a10200440048039293e2a7401b80a903f208ac05b9167123e15441c682a106860d1c0d0804522e601b405c927b01fe31aa05bc011007202a40fc803700122a74a4f857d0b0a06dc48f855104b6459c0229173071a211c151834313d231aca0b8102815300dc01c8a9d27ce15bc2a886130b0a15f4004949f002202a40228019108e0c2429783730b120c1c362853103c500e6004803900fa07e4115891f0aa21eb44bd8f8080fb41d40328769006e06f42c886a50d5a0efc3228295090901961f483f68073184c2c282530d4a247c2a887ad05b9004601c90810022031201cc06506de080c01c837b22b20c249b140658406004400486130b0a01f4148822b0d4e01941958afa80fb00e403e82cd02b501f610186130b0a1a9c9ae800f285d00e601c820327ce00dc2b740398406184c2c2945b001200e420e937309ce0cf420192010bda13cc22993ab17fa08ac03e837b06de0614080921f05c60c4c196407d95f6019611d8f8080af0c248c74039840600e41bd836f243e0c8201cc0110406184c2c286a5123e15443d682ec8023080c9f240098be617a407c80090b0217bc5f3803900ae11141118b5f002602dc00880650dce0eb43078c5305563c942e781c080cb002407c85810bde17cc5f380390026004403e81750b321114388863b0bd231b405b8b5f019e019455292250565033e38882231fde314c155407d8e22015c2f4854d029620ec4ea85748023004c0048039002217cc5f385e9088a2d7c0bc80f902ea4cbc03e80cf03460e441ac855901a240742a189fe81a3054c15d40cf8072482c009407d8bd2002401c8013016e17cc5f3844516be03e41118c5300f902de2228225093101f62c082330555004e00480390be62f9c2f4844516be03e40ba85ef0b02004c10b807d0b32033c37386db0ea6)) (q (ReplayFast.packedGroup 6 0x536c07591728247162c1098ad8823302342d740ff81fe02141f540ff82323e5408c80ff020f023477740ff81fe041ca518085019e04646e7936f16d23e4c626809b0289041e06781190246041c0468085034601946d341078a4e162c046803f020d048e0428119019e03fc0918dcf00ca3e4c9b784b107320f245e387d90fae3aac2af81c9026612320a2c52707320f245e387db0fb21fb442f81451d46072475d41238962149c21480550b16048c5d880371b9e515421f9025227a499409983c1178e1f643eb850508ee0efca5b85ab20fd048e7c983c91e7a3e642b58122828b3b1c06c8fea82470f5c5a94119823200140d3411fa92e049208ec3d11411046600080ce822306943f891d0820f154c5c24103878a3cda077c45f07521fc407740ff81fe04060458d1281ff033c002808b0002464207cc98f041e2b4a07bcbc719d6072a079c54f070201c433193ea80e3153c378807081df12c420b85250daa135a075c035006643ea067c0cf1ef1021e232808723a1033e04280cf1ba9034622f85351ffa04b496c40cf800a3e5a05dcd43000a328a03ec3cf16a101961ea913c807b039c05d40238046022403f80071b65008e67a80830a2100460428db2801f1504092400b8016003c00892bd1a31004604580071ef1003e01180650812004400787090016002401e8c850116213445e87e10fb2207c03e8435067640f431382150e0604fc666407d81160424a1c8cba807b08c42988435007a10fc83c821500fa112c1e094be80fb10fc01e8531086a1c243f087d90a0e207c3eb859322be0efc1f2811880cb002c3948009013e008c0088231001e14c4384800b0e5200245c88c8501160194699835b01d62d0469f80ef08f20a542448b8280cb321420e86f901a234fc241847917050046007800b0e52002400880cf0046019404f802b0e12321403e8f71034208240a28ae281d7476c8128a3b030a2d04180830505d62b8c5d1831b165501f620e84090df20f3c45e87db0f860e9c03e92ba81a31ca481294bf277206141ea82930d5a2bea008c00b0022001c79c40118022003c0059081000e348c08484d48023004401180090016003c39480650062459c077809f1ee21c245a08a3b05d60bf41828b2b16222e8c17086bd02a21862067c15d0015027e39293850955004600480cf013e004479c409f819e027c00784350016001c0c08f4e819f080c00787090e5200241958ae300ba28ea04fc00b00ce0fbc00785f317ce1c2400587290012080c011841d0022167c9b9833d18ca196c2be85850bda28ec0b0865d1cba114c04f4023801e14c43848729001215440118b9106ae432495787ac813f173408e400f801e002c004809f1f3a033c642808b01a1033e00492bd019d027e075809e81df0edc1c640eb81163d1c84080d0813f3d74840809e81a338dca1c8cc4819f10a404580cb805603060b88d5e813f022c6a4400f801e002a04ec0091efd0196003800a801f00240038f7e80174af4007800b00ca16f4007800b011601960328de48017002c01cc08b0835008e5c8949f1669002e0058009001e00e40118d2319321024015801d1a561024084819721b22c3404040238016002400780230072103c03f8ddf013a3dc41e78109289a43643ed876d0f86087499493d31b250276207841d0df20f3ca2687db0f860be4994807d88ba159c5f1406d80fe34ba011c00f004601b46f2808b194501b6042806580fe34a2011c023001e10a4005802b00ca01b40458171194101b62148c990302378a032c0850016008c015800f085201fc0b88d268017003c39485f317ce002c0328db901163252032c00f0e5217cc5f3800b010a016603f8cfa807300e46f5808b195100e603f80851a5d008e8c5800fa4ae008c004800f0e5208c40fb800b00b200e40328bd11ace01b428b4065801201941e7807d174e01b4049c109191d01f6298802b081222f43ed87d90f861f5c95d843908ba0424091406597b601b471b8cc4807300443948d431a922f14384803900ca01b6073829d22e609440c481cd273501966998cb904c62c44140827926ee1bcc1608afa80b30024011800f0e5208c40fb800b19fe32546858d0508121c2402c8039079e065c5ad83d51a01016668285310012342c3848cff08122edc0088cfd083a1ca40328f4307a222f40ec87e1053a1a743fa8a3b16820c1439f402380460d8c00fc5b7003d008e004800f0e5208c40fb800b00b2008c036807d012601fc70b4093804a103c1e894f3019501f603f8e1a80db01fc6e14023804a103c01180f280b3016403f8dfc80b31ca420e806503fe1c2403f805880cb1afc38f90c91d5d01666ff87290d3a2e8454e86ad0c560942008c7290df250b40fe837d28ba1afc8f98afa801f1ca411881f7001600240078c310022350c6828d5900af00ac0b84011801e1ca411881f70016002429880110e1215445c88039a93e4e1412840119a92342c6af802b17fa34f436983cf08be14a2007c00900fe003c6fe8e1b1c2200942158170801f01fc2818729046207dc0058bfd001e00940088dc10047007400fc3cf084500761e881cf01950046012842902e1003e03f8503001e14fc6f6802303da2fba007c3ef00fe33fa005d08100ae162402b8011001e039c00586e10df21bcc5aa80c50cba206c0cd915709d2) (ReplayFast.packedGroup 6 0x4fc6878013241604fc0e84141879e0f4c80941158a6a118425981150ac504fe009812fa41600e2095c395024504a623081238a6a2d8a087c54d2106050c2434059a106130c0a18059277903fe2a6908301ce31bc1f483ed220a064c9868387231d02d63ae876120964de405a40cd8a9a050c750807d01a6063c3a3851a80fb12dc0a18ea127be016606994e28027016495e8012809f00a40b840439caa015c72140138086343c03e804300b2004c2f98be7009e10740668d4b1a86153c376852d2316045c69f8479098e2dea066cd190be62f9c0668e3717561b5c66340cd88120e5c2f98be7019a0f3c97387db0fb21f0c0918589022e44246ab84cf19bd03365ed86d71ae9013e0218059002617cc5f3807d009e35246a18d41019a11b477489392316045c69f80c787920cec06340cd81ce40848c5404f808601640098c31009e35640b88029010a32fca1c8ca2809f0e5c281804300b2004c2f98be700fa0334236804f022e213477480ff1c6e24e465e8cbb06761e4a07fc52d1aea331407f8d5f1aaa00a4628838108f233743f280db1811013e02780cd81ce408420d40bf805605c48c8407d80860164009807d1f02348c6958d2f1a5201d4204852d285638dc3ed8cb50fda1f0c3d0812319f6349c0a087af08be30848cc407d80860164009807d1a96350c6a2852d07a6462c05f854f099a2d4205fcd4507a6350c2968d491862140c6a094391dd20f342588d3f0ac610fc5be80be80fb010c02c8013019a043c68c840900fa35d46b783cd16d2355a03ec54f00f9043e08784cd2829043e1e78ee908da043a091c6ed0a9e13c445d9282819b010c20d404f9c6e4bc2021c059002617cc0278be70952033408b808b00e23e040218c651f8e3f347e1833b018e1b5c7e240c787321e4a021c5f317ce113c2f98be7022e01c420781231faa3f4429a845f279e010c3e38eb920d204fc5be91291cc604aca1a80c709bd048e01285f317ce045c038852d02463f3c258845f0086058c75a812b027e44a472f41238a5a00942f98be7022e01c420784792872059c3f280db2041045e01883d528aa4a6a066c4a9081e01640098117083a022c7c080752872153c37693df024603347e48fc71f9a3974759942b079a12d43ed8fc30f16478481241238a9e3de403ec4cd00f9045e25480590026022c03a943902ce045c0668fc5201e3f1c72e84b10256158a08bc16700ea009495d87c50fba045c7f08fd5061a3f7a08bc02502ce01d495d87c50fba103c973410f899a2d1a07fccc51a7a359c6af8527096204da063c6cb03be4f9a02cc0c700b23df2067c0051ee5016606780c700b232147bb80011ee503160b38b4680eb0f4c2024071879e272202fd0d507960f447e14059818e016402f83e70359017e06b8059819e01640638f8100ea017c1c08d23000a000471b8d27196a153c9f5807101fe039c0c68469021d01d606780c71f02016402f8381081a01d4693854f27d6536c0c9845d1a4632d406d884d25be00a408b4075819e031c7c0805900be3494691852709620e0400283c3193208a486c8f57026610da02fc381081a07dc06286f10a9e4fac038805f06821d7422e867929b603cca748193031e0dac23886a301b60d541dc865305561c9c03a808123160f0c23c8025022f14b43f2410fa6f21aaca3890f0818b03145b4807f231600046f140c580fe031408780051f8a397415681aa821f01fc8c580811bc6426486c40c587023d5c0999439231602042178de280bf0fa41fa878680b3031c7c080cf00b203148c58b69231600c402f854f1f86033423c8045084a2dea085c6970779017e02f80c581ae348a02fcd23059e3dc48c48fc509621b54293810f2872397202cc005035a016400280c71ee23e04067805f1932042c66780c501fe076c04040c5999e326406281f71a56045c07590d8822f00a4089809125fe1e2441a410b800a017c08580ff01020f0c0408c99018a104c0fb92df075e040c3e78cfb0f8607748ec90d8821700147b88d2b0ad2045c040810b19f607bc091410b818a042c71b90d8822f3264209819680bf00142098f71004a0b3c03f81291b26045c02f876d0fb60f3c9734129825e00dc09483d5009104a603f80051bce0f44094412f897a4cfc1678005018a153c7b881f701020f0c244852d1b3211e486c8acd03ba084a094c07f059e00140628f7103ee379c2b4812306e2077409490d881ff153c1ea807c80b300140d68005018e033c02c8d0f1ee20b3c03f8de31b261b54293946281f301fc83688b480b300147b883cf00b101e603c8d2a80b303fc03f8059232207bc08880f919f503fe6f18c990daa04bc07b405980fe464436a811117ee016407cc14121b1031e07f80f9018e321410340c781fe321407c80ff019e0234045918b018e352c5e2854f013605149f586f1070201c4a6d818f0eba19e40a494fd0e4d05160458b691a7e0f245e2809b1a92178c1cc854f081a10a40a2820119a5051625e813f16fa514c38183e923c64f7a098c0851b4d03e60a280f9190a03fa07cc005035a033c07f80f9000a16241728165085213242a793eb070201c422e869b011614b41e781251c6e289459a87dd02621f9c3ca82870959051e876812481f3001407f80cf0b12153c29680f880fb14b403e414581fe321413a40eb8a9e))) (q (q (ReplayFast.packedGroup 6 0x3ff48768046815300dc9a38317067e459204fc08f00e1026e03b8cc4811f347c0848cb2810315c4a804079996e32fc296823e80ef38dc6b340719ad238dc663406d809a3c5c9ee4039805652b41f181708027483419b80bc801f01c401c800f0026002c905806d190a4fe42a580770e524d5c03185410b3601e203bcd0f041201fc2a0834d15a501b600792bd00e2343c009800f0016482c8c580710026003c005920b0012038c0c0842b00d901c600792bd0026003c097800a807300e400780130016482c038908121cd01c600780130016482c01c80090e5201c4642841d27f2152c8c5806d1ee2023c2a0810921b2536c8779397272202da038c00f0026002c905803900124af4038918b0102140c213806d289a1f6c3e1807700fe13449e64077817e33ea036c06d1bd500e600780130016482c03b8c850071023e2a5814328de063c80c82d9144101de00780130016482c004808b010a01dc8408503231602048c88ca9079e023c29d83db25e21f6c07382df0fda1f0c64880c30966158408d87f280ef003c95e8076811f0f0c9994077810a022c009800f0016482c004918b066202fc64a4063952a47cc83a8dc480bf10340bb8ff507ca4d4c225405d884e01da01ec42d0852328a00dc42d193d003e00d8f7d00363dcc009801b001e321406e8729186600f4a518f710e021b441168b8f0aa2017c01b935722ce01d43568b9f04da43ac394822d085a112c3ed87ed0f86017202fcc8500261ca4a518f710da208b45c785510342016c0b283cf16b20f5c2db8aa703ae1e743be8765011e10b422587db0fb21fb43e187cd00ba3f3c7fe83af1cc211ec0738997057a037a02ed4a31ee203648e88ea705be394201ecc330026006c0078c85007a36e46f1802b0a761b3c26883cf02e20f84090403d8036003c64280dd002610b403081df0b8e1ca4116844b0fb61fb442f87c320ce3d3c367849a8037006c7cd801b0026003c6428729186600f4a518f8d0e02021470986d300bd00f6619801b0026003c64280dd010a0f7470983cf0056117c0b883a5084e10ac3e48e0b1c421d8c2d0835d1566075200dc013001e3214394803d29461c0400d807b00ba482c02f405d8e52247c2a8805c8037003c64280130e5200f4a5187011866021400d805f954e08e41218aef167e0d1485f403d8026003c6428729007a0214031803702764c84032843f123e15442c58d3b170a01842bb805f02dd018e01e8c850e52373c018920b123e1544030908307d234ec887924d16f6017c5c786cf200211e4803405f8e522f7c998929f01510176394807b0e022e3a01ecc8501ba30cc0428245007a00dc1e7805d07aa1dd4236805e80bb53fc6e9919d0d9e204c5fb87c503523d0a01ec3cf007a0f8c21394ad1b7d00f601e8dbf00ae381a01ec03d1b821504049403d8a76112c3ed845f1191006e36786d11be1003e00d80e10036311c0098729001e00f46918c6500ba01fc6ef920b2042026c08b816d084a3f3404f8fc308f238b202ec0130e5201d47e4869d00c604345b48dde807b003c009840d0036311c619805d177e326421683cf008e1f6c3e18ffd196a039c8bb8d25032e34a4022803d05be003401a80331ee2333c2b28d2712b2152c074834703150176619801300fe01742a083cf081a4d5c6f0842708961f6c3e193cd0d1611748ab8d7e80bb004c03f8541079e00943948de70ad21a7497f80630f921f1401b851f0ec61f748b385cb03ea1ab42c9805d1509003e00d8f730026006c619800f193233ec1e78541085a047a007cc330026006c00785b700fe36e40f883cf0a82214c04980f90101003e03a94ff05f21f243e2851f0fba01fc6dc83d9001d024e206842707864f1c9d8401b8036081c00d827480c70f5c05c8b568037022c689801b002630cc0458063006e02b41ea85a1010a1dd40498ca8815b006c619808b00c600dc0098729010a32942a0869d22ce1ab423a8b8d015a02ec2a591910d9e117c5cf8b711552161a056ce3722e64bc2031c013109a02140408427008e1f6c3e193b11ffa325401e92f080370404619801b015a30cc009808b010a326c1e7854100760d6c3688ca90b42018c64f80470fb61f843ec885f0f861fd43e685fb1ffa1d042b38c8f0d3617641d89172803730cc00980ad011602146528c9b0a8215a434e835b0da2006c3a040ad83d2158201ec0e722a600f200dd0491091004e009801b015a482c6ee40ad803602147c0401b827e4af400d813f190a004c07f854d241611b40568dfb0252360a056c46d0256374a02fc395168d006e00d9357027e321400980ff08da1534042816700be048c7e2405f827e321400980ff010a059c00d846d2416017c7ec8fd71cc215a40148ffd16d61f1c2c587832946043c75b8c6b012202b406d917680bf04fc642801301fe059c23680598a9a048a00dc42d027e321400980ff08da03742a6805900be0314042814902ce006c7598e5d022a3f12029c7cd0289006e1cc85b7085a153402987cf0fb613dc1d78145038a3f6c75b8e610b2e00a47fe8091168e2d8c3e38493092a1e0c5b880af015a175c0898a8f00362daa029c7ed0f864b847338e611c4a113402940c5810a01c202fc46d07ae017c04280c480bf021402f41499f863f3c75a8e5f02d63db41c08f70828b13dc57883ae827f) (ReplayFast.packedGroup 6 0x33041e78853021200b40ef8d6f02de4d0a019c017001e08c40fb8046805b3d0c6b6896b10a5005e007823103ee152c642920b096e13e42068017088240a488184db01024f141e0803300fa4c4424f804b04a2085410d94d920a2459c0c8802d026600d464d806b1f2100d6689800f046207dc9e283c1014600d2025c04b046207dc1c1915d048e51d4a6c40a3801e08c40fb93c5078210341288215043653648289167032200b4099800f0b0601ae2a0806a809708c40fb804b04a500d66ab8cab198e337c21380a2802f003c0409311001e0204019854b190a482c25b8017093e00d426d86492232440a01ac093066200d46aa8d490a22331466e83cf014700bc01480918122044c06a4035811e00d2049c0f5196d00d669f8d331a9604d41e4803a802f003c2a58c8524160e248c0913f12b218ac13e80351a3e003c1c48959190a344c4268017196500d6150937c802f003c3f181df0a960e24a78823103ee00a4a498567037a066408b86cb002e204c3e28ffc806700cc6428d1a806702042db942f006a00cc2db83d700c6028a019c5b7190a50bc019803507ae44ac187800f0712152c0a6818e8103003c11881650992014a023c00f006e10ec2b784db0a9616dc2c5804706fa4d0c94080e501da063c0a6806f152a09443fd821880df4fac37890f3224a1772023c54b001e00dc21d856f09b616dc2c5809324163214198840d015e01bc1e887a10f921f1428f87dd008e07bc04090711ae902be9058c850662003c01b843b0ade136c2068389015a02bc1e887a10f921f1c3e2851f0f061f742258d11005607bc0ba907104c605da057c40d1a9205546998cb919a6178c131812307a6204c28f87810fc202aca1540ad8a964a02049cc85001e10346858cb119fe178c0148ffd08c615a408485c90f9234340ef851f0712540c36594ed0d9633f417d830305021a1c597407da2b60e248c0854d29e2107c10d86a329b1014e0d1800f03ee02cc03e8f3f019a014c9a0809302fa04841e08f9517ee419c36587c905a2147c0578f868127003c9a09009015a3fec80d8bf70da21b2c168903280a7482c6a08ca11a9a0f2404993b102be148c02987c0819b01f4007856b1a2e4d047ca802b07a24bfc3e487c50a3e1f740568bf7229e1b2c1f182d1008e02be0408fb0815b4d04090407d8882003c25b8c850a9640a488180af015a346c2c7817d078201f41be934326a2094203ec00f096e11042a5910309b6321403785710056419c3e487c70f8a147c3c187dd019a453c5fb81f507c61b2c03e80470da2046c6634047808e3e4208dc2630da202ac66f40cd83de4a1a037ccb91a66352c13186d10a822c1c0378b8e815b003c25b84410a96440c26d8c850c3a482c7a18cb119fe3254614842d015a04b2057c54b190a003c2db858b019a15ac097811b019a16dc0078c85086202bc62c8bf70d961b441688d20815f003c2db8c85086203342b584b70882152c88184db1a7e32e41e580ae825f15ac2db858b0a96321400781ef0862046e08d83d707a634842a08b4e819b16dc00784b70882152c88184db190a482c2068cb119fe3254680802918b24bfc21687c10f8a1f343ee83af089611dc0bd81528167068c00780cd025e4d040598061190e039c0ef83c11f5e056c4298c751fca0a7401d81930a9a40320adc00f2682321c1e0806103be039c6228f3b053a00ec0c9854d1ed502ce00793410166056c7ca83cf10a63eba0adc00f03be07bc3f18e6b1ffe3e440848fe48167003c9a0840d1eb23da42768f611c923cec1e1810908c63ff42368f6b0f921f041c4854d0fc6147c3e68b631662077c81c83af060a0bfc24a80b2825f003c6a08d5f1a9a340c04983c310a6057c0ef87e2819b003c25b854b019a039c26d93430c92440c6009118819b0334642920b025e05e469f815b109a214a0bcc12f190a0f2468988531a3d05de0558cdc825f003c64281df0fc6023c3ea40f59a7a04bc69940cda4163214198800f1a1632c467f8c951a020e5c014884d00a200bc0848ffd1a1a1f048c080cd0eee4b7410a8ccb25d2024407a80d482eb32e47998cc482df4fac37894ea82cf0df47ab80e7029a059c022416b86fa0b4420f816b0dd62a2a0b6d4af008d05ae1be854d032505a60cb8d1482cf00342704163834605860418dd282bf14d429b415d871202d20adce0d00fe35520acc08d0177020c6e540ab8122044c05d80aa82a715046864151a50e07bc67c414b8a6a150c67641498a8614d46d5410d8a6a04320a2cccb0aca340a09fc1fd0df251749a1912518c1035620491d90f821f1c3e287cd0f061f7492a812480ab0154841806107da035209dd4ff0bf5023e0478d20825f04247c8412d8a96342c2c78d0c8257361c0848e14825305c468b40b18a96050c95690ef032a063a013c091004e098c08988350f1a1e0405884a10155048e0f781ea824307bc7c3411b8de20b4208bc549101a08da085c699021504561fe8cef0a6233da087c52d1ac90436296902c820314b44c140ff824e046c74640f9899214f445640e98daa038e0f7866e81c3102ca1540df8daa04b406ec1ef00bd031636586cf02fd030e0f98c96817f38340048e0a817b36c40048db28177127405840b98daa14d402f406b885a01ac3bd844a816f10b402b40af84c60f5c60c8afe815b)) (q (ReplayFast.packedGroup 6 0x149c00d811f00c5014e21483d11c9238f4299811e80770f440508111190a00ea023c03f186637540418ef4807f00fc02391af26823e2c7a180ef190a3eaa023d1af1e2200fc6428e3700020f442148e490a5a047a01fcfb3235e00fa020cf410aba3ea201fc56907a24d047c48c851e2200fc72587911cf500fe0438fa8807b00f400b8c3322f500f601f801718660014206803d194a122c0cb8cc104fe354201ec03f002e0f3c2b48c33000a00f4206852d08961f6c3e183a7074600a422e9157196500fe0028d18805b08c40078432802f005c118800f020d005e0028d131ee632148d7801680371b5407b40179f32001c00b8429085a37f200bc01707a64d04206844b0fb63e5401f8f82802f14d42969006800b010404680410036005c01680050175010600d8017001e00e69ab81a2805b003c0ab8f73011a01940d14017803600b40028017006a010401c83cf011a00140078a09000a010e2b4853d081a020c26883a30f921f1428f87dd048a07d2020c017003600b40028047006900e6016801b000a143a01ac035001e21d201ac00f1e020f3c07c8da31e0a06a42168146805b00d400d80171ee602347b9802d001e33a4020803924b2528c7858d8f03d202e201cc00f026100d600d8035000a003c00b811d000a010c0028039011a02ec01cc00f00a6021401c8d9e80a7003c76b80b71b45010e0218047811a020c6f14043801e369201ac01b006901061e98f1a806b011c0078eee805b003c78c808d1f89006e00d91af0036010c9ab802d002e00d40d18041091e014c1e78007010603f49a08dcc80a70f3c02993411e75014e36a812700c2077c02f4041800e058201ac01b00864d5c016823102ca4d0401a80410056014c7e0817080a7010436a81ef079e014a020c3cf26823cec9ab8041000e36dc21685651d3901060a1804101a6208a01ac16500864d5c01a4043805a006c00b804300ba01a403094ff03be07ec79d83cf0a6a419c3e487c50a3e1f740fa406980c21b540ef8069079e2fda034cf4307a204ec40987c50351018e0938e3280bb017403081fb1f0d01761e794ff00b2419c0f787c90f8a147c3ee805d01063bca02ec007029207d202cc4ed01063b7a01dc46d05ca53fc0038163006e01149ac803a8087162c01694ff0036005c9a080431e2211b429a845f16c215342e240538c020f8c02b404380364d040b2802d002e00d47c3803722ce4d0413f858b29fe11b413c803b9cae3cfc2318263160500d61188052805b006c8d7801b006a016401d800726ae00b40d1403b80764d047c14041a68214aa01dc535000e4d5c020840d00ba036401d8eab05be010a02ed357081a41a43ef805d1f25016601a9357000e08c400b8dfb0106014a01fc6d510be038c79e403b88c2026201ac01b002e00ec02c800700c60f4c01f9341006900fe36a8535000e08c40348da71db600fc21681ef295e0712034c6d50106049c06e83ee806b00d478540639bfe020c78d405980b200dc8b99167268211b413c806307a609047a18e75041a098c23089e680c714d49a08007081a01a46c1842d0896204403140698a6a4d04206846100f601a43ed87ed01323e0a03dc007046210b46f680df07dd01a6206844a80b34d0400383d7190e14d402c83c9058d0166020846d07ae162c206844b0fb61f6442f87cd00c611845a28b4300b215343808b4b00d213dc5594069a00a3b2c7f140639cea39a40748e4680b32d145a1854d0e024da45a58b4900f603ea020c427085a37e201dc0171f29006e145803b26ae006a01dc03b2622344c1e780170076006c21d80370ade012c2368ee100fa0e5c003840d1a0e162c02c89350f921f043e387c50a3e41a43ee84cb008205ac0af844b07c210b406284d680830cc402b8d0a803701f401d8d13002e0104988801a8083012c60d915680372134003801b081a3b84020815f278e016683392e1196101062368ee100b100ee0208d13046207dc00b80810882023c01b85a10ade345c049803b22e6087c1b9814d0e3a3b8423691810e023dbc0318aeb166629745bc8b7700d21ccc2b94093802e344c040808f0b420f3c68b8007042212bc683858b0e023dbc56e806b250e10b4061408f800e023c00dc427003502066898007002e0cc4049803722e60f3c68b8081009e32da049c0070662023e689884d00fa3444040c08105be159466640818daa10340688cb280fb005c68b406b82e200a40158cfd19620b7c0a2404b846207dc0b34047811a3dca00bcc85002d00460468010802f005c023804b000a06b2025cce9035a02341f3404985420a940538591239606ea023cc85002e01060039174806b020c6f6402d8106373a00bc00f0a9608c40fb8017006e10ec2b7802d205200ec01a837d268603940769051031e4fbc2d5804103a611f428a819d02e618e201dc037046207dc8b3917d29b100d601680170b42003c2a58c852416162c25780351a0e054410885df15a100d667f8c9d1e4634cc6a28d4b03de10b436883d302d900b600b9357001e00b4988800f002e00dc0168049078201148b3843b0ade136c64280350126023c6a48d4b026a00ea01ac00f09b608c40fb8c85096e4c34a6c8d130066077c65980291a363b9c68f4033833206ec5f49338805b003c00b8037087615bc26d854b190a00cc7a18d6d1a8a) (q (ReplayFast.packedGroup 6 0x3c01b843b008a15bc07280148017001403380012102143c00280012102002c2168009050a00341e78017034633c401b845f038a011400987dd01b633dc3f3814e802f00048408009050a0f3c0fc840b09921f8c788815f1dc203843ed87dd0f861f9c8e883a31982331c2b3814f1e4a4512005c00500ce0004840850f000a0004840800b26ae003401b800903f2004c0648019002e006c09c8cf119de04542ab869d0e122e549c2949f0491006e0008005210200dc009800922e6027a00ccced1ac245cc0848cbc802f00149ab8001001207e401b843b0ade01248408ce3002b011400081f90be62f9c8b9916727f247f40198019002a41441b9814d049202948884013800a011400081f900ce0024126825306ea0aba006c001000a4204689400b800a000484080670012068c28781f9050a3c441eb912b20ae4c448fe4005810601fc006800503ca0034002800124ae33a42048ce119de068c216852d079e04943ed87c30f424d5c67840058016005c000800f24ae001400983d5190e11b477083cf168d004e2168001001e495c00580050202140c1e7844b0fb61f0c67c802b0075002e00b80370002003c92b80670be62f9c004801307aa0134643800b01ca03b400d80710dda0e248c0854f0eba0d4c393822f0ff6194c4e092148037004c00085f317ce005c007803707aa042c00d800b190e2ff492b8cff1a8634cc65c8d4b19a614b42a7802716a1004e00284090002003c92b8013005600e401e802f003a346a01ec001001e495c00486ed0712153c3ae876101e6536c8e693771c6e01e201cc001001e495c68c402f879e10246b794890f41005e000800f24ae10b40048017007200bc6a440398002003c92b80170a0600e421684c500a234fc6a080c71a85005e00780010016495c00284090072213401e86ed07120d0400b403d9aae065c6b44017801e00045fe841d24ae17cc5f386ed0712153c03980eb27be4ddc1a5801700f100e668081971a09004e000800f24ae33e2006c00d26ae004a01acce100ae33b2009c00d002600042488ce2802700dc21d856f085a000400792570026140c00283cf006a012c770803900560e943e287dd089630d40af40399a06013c6584035885a004c00283cf007200d201dc7a1074a117c6ad4039805600040079257085a04a201ac001001e495c0358d02802700040079257006e10ec2b78009083a4fe426d80b11a260f3c0098d0b1a7a331466e802b1c5d004e000800f24ae4fe420e80b11a26152c0098cb30002003c92b83cf083a02c49fc801680270004007925719fa32c40848d0d0dda0572006c0010346003c92b8005109a0034009402f800200240658d0a8027003c0008bfd24ae10b400982df098a051467e4013801e00045fe9257085a004c0358cbc802710b40148128801b00040079257000a21345fe841d001a004c6808cbb0162005a006c0e709b645cc14b800d23fd004e000841d000a003c92b80b1196600bc000800f24ae21345fe842d0026005e231802925c21f1c3c18d11199a098c27d4013805233f40488cca800b000400792571a25000600080051866004c118800f0231004e0098005186600040418dd88027005c0028c3317ca005c00991af00023472009c017002600146198001006a36c46798ee5085a4b4401581711e5d00d60028c3300024d04653842d000a0f3c20480011a1200ac0b88d5d006a04943ed87c3074a3ff422e8038806b00041be85230a82043c0c781932502536c6b9814d00dd005e000800f1e0d004e0098016805b10248fd401380023e340028c33079e14d400983e10856109c2168137017e02f413f8d8a802700141e784c900023e342b28171005200ac7728e4d1d4a039c8478095002640d401f4017800a30cc0008017194e32147094017885a00047c6800508120f3c00b8f2f1aba3d9c015802d024a1f6c3e183a508ba455c9a2402d800a0f3c20480010a4604342a0903707124a0476694db00564d1423983a504c600b43e34017800a0f3c21684090002005c0158035024a1f6c3e183a51ffa117401c8c8519e500e66429157198500d60008017006a32145eb8cf309b6043a01ac0011f1a3be42a0800500560004642810f1ae6330c1c48ffd04c602b43e38cdb005b1e0c0554017990a3422002cf9b00030004002801701ae00040028c3317c9005e09e800e800b00140458000800b00040448005002e3bfc0038da6802f001401e800e800b01fc000c01726ae00b40028001019e372a002c0830002003c01c8016800300d48d78005006a000401d803d000e4d046428dd301e203bc6e6403d800e373a01dc0071ba9000601a91af000a001c01a801726ae025c01d803d26ae3214020800100ae4d5c7d0400180023d82020c1030002321479f403d807a00ea01fd269020900f61e793411f12321401e86d504163d0201ecf6503de010201dcf9726ae3e4c2068196806b00146898c331a32325c00b9357081a05a200dc3d5009a039403680a9279616949e14017800a005c619803d0036003c01a8a09010632141e8808d0086378a01ac005002e00f400d8c33190a00d200dc03f003608c477b808307e5006e8d783d1007e011c214801b190a4d04760811f1e75006e02384290b160f4401f8c330076321402980551d82047c02c80ff0035014e21483d100a6) (ReplayFast.packedGroup 5 0x38089002e001c002800300020024701805b0016143a003c019011a003400380030002002495e8d2e8017002c2db83de8007000c044800b0022001c00780148023000c04480130022000a009c0130006007c005401181160042001c003257a0002001c019011a0034005806500360034003801d1a4e117c0018d29001e154c0a58d2525be031c4979393128d000e00c801d001a006c04680071a4e0f3c003803124d620040998002803b321400c800d011a001c687401b8032067c0064019801a005e003800f001600560d183d500020024a5f400d802a00340ac4015801a0052008c005001e368a006c001000a495c64b400b8016003400880070112003c000800901163c22008c00b000a00040048dda801b002c0068011011a001c007800100124af467a4011800e0274000400d8016001400080091952495c00780111bd5002e005808b00160234006800b0462003c2158017003600646b88ce2803310ac0058231001a005c00d800f0031006e0078001257a00d200cc005000242046494017801608c40078c8519c5005600780051b410036005808b001608c4046800f00024af4674400b80160224000801521020034687401580024af400a8409001a01d40058d2b1c4e33ea00acf73001b002c044800124ae00140038c968017002c0078eea801710ac0028001000e495c00a800b001a324c0c08daa801b000492b8007079e10ac00b81f91e221f8c006842b000a06040954017879e3c440009257000e10ac002800d0302361c6e08109057e385461a8df0801b00146478ca121fa00b2005c00b000a001c6d0400b8002005c0fc87e31e22495c0028007079e102400c802500164fe437c801b1e9253cc6c6400b800e000400b8f1103f21f8c002800b07ae00346be801b800a042471b8e1c8017002c0004019800a323c0848caa802f3c4400b800124ae001400383cf175a102400c8d7b0f421f143ee944d25ce363474a8d888033000420e8409000e00148ec8e370f961f1422487dd2856148c09f8da91b3200840588f88802f000492b8005000e0f3c5d68409192a1e843e287dd2856513497385231956328c09f83890dda326c05680b4802b001c009c0051b9d002e8959210800b01fc042800500024204009800b000a000400482851a5d004e002800121020004004800b1a5e27bc00580010012004c6af85351a9205042168f11005a3312009c00b000200240338a6700260004002800b00123524788800d0135004e000800503f2002c0048d49085a008c1eb8f112256415c66291fd005201dc9fc80c08017020c03f800a801b)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok34058 : (runProg 6 (evenMask 217) (s34058,get4 s34058 0) p34058).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012556.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H3_R1_H1_R1_H1_R1_H3_R1_H1_R1_H2_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z4 := (m.upC 0 0 [1, 4] (by decide))
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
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
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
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
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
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
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z578 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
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
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z726 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z728 := (m.upC 14 0 [15, 12, 46] (by decide))
  have Z737 := (m.upC 14 0 [12, 10, 46] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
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
  have Z779 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z788 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z830 := (m.sepC 16 (by decide))
  have Z833 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z859 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z878 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z909 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z914 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z916 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z918 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z935 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z973 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z977 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1012 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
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
  have Z1204 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1207 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1213 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1223 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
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
  have Z1363 := (m.upC 26 0 [27, 30] (by decide))
  have Z1364 := (m.upC 26 0 [27, 18] (by decide))
  have Z1365 := (m.upC 26 0 [27, 10] (by decide))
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
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1477 := (m.upC 28 1 [29, 30, 60] (by decide))
  have Z1483 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1489 := (m.upC 28 1 [30, 12, 60] (by decide))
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
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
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
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1829 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1835 := (m.upC 35 0 [39, 43, 51] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
  have Z1875 := (m.upC 36 0 [37, 44] (by decide))
  have Z1876 := (m.upC 36 0 [37, 52] (by decide))
  have Z1878 := (m.upC 36 0 [38, 32] (by decide))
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
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2032 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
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
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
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
  have Z2234 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2237 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2238 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2245 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2248 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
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
  have Z2329 := (m.sepC 45 (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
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
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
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
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2403 := (m.lowC 46 0 [47, 44, 42, 38, 62] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2417 := (m.upC 46 1 [47, 38, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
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
  have Z2443 := (m.upC 47 0 [46, 39, 63] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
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
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2558 := (m.upC 49 0 [53, 57, 33] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2564 := (m.lowC 49 0 [48, 51, 53, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2578 := (m.upC 49 1 [51, 53, 57] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2582 := (m.upC 49 1 [51, 57, 17] (by decide))
  have Z2585 := (m.upC 49 1 [53, 57, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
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
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2708 := (m.upC 52 0 [53, 60, 36] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2734 := (m.upC 52 1 [53, 60, 36] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2740 := (m.upC 52 1 [54, 60, 36] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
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
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2827 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2831 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2854 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2916 := (m.upC 56 0 [57, 48] (by decide))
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
  have Z3069 := (m.upC 59 0 [63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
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
  have Z3160 := (m.upC 61 0 [60, 63, 53] (by decide))
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3174 := (m.upC 61 0 [63, 45, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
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
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3253 := (m.upC 62 1 [60, 46, 30] (by decide))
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
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3326 := (m.conC 4 (by decide))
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
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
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
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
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
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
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
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3888 := (m.bitC 63 1 (by decide))
  have Z3891 := (m.bitC 63 4 (by decide))
  have Z3942 := (m.poolC true [42] [4, 32] 0 1 (by decide))
  have Z4050 := (m.poolC true [11, 13] [4] 1 0 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4054 := (m.poolC true [11, 14] [4] 1 0 (by decide))
  have Z4072 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4078 := (m.poolC true [11, 31] [4] 1 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4088 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4094 := (m.poolC true [11, 47] [4] 1 0 (by decide))
  have Z4096 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4112 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 19] [4] 1 0 (by decide))
  have Z4128 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 21] [4] 1 0 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 28] [4] 1 0 (by decide))
  have Z4144 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4146 := (m.poolC true [13, 31] [4] 1 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4154 := (m.poolC true [13, 41] [4] 1 0 (by decide))
  have Z4156 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4158 := (m.poolC true [13, 42] [4] 1 0 (by decide))
  have Z4160 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4162 := (m.poolC true [13, 47] [4] 1 0 (by decide))
  have Z4164 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4174 := (m.poolC true [13, 55] [4] 1 0 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4178 := (m.poolC true [13, 59] [4] 1 0 (by decide))
  have Z4180 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4182 := (m.poolC true [13, 61] [4] 1 0 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4204 := (m.poolC true [14, 25] [32] 0 1 (by decide))
  have Z4210 := (m.poolC true [14, 31] [4] 1 0 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4220 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4226 := (m.poolC true [14, 47] [4] 1 0 (by decide))
  have Z4228 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4264 := (m.poolC true [19, 25] [32] 0 1 (by decide))
  have Z4274 := (m.poolC true [19, 35] [4] 1 0 (by decide))
  have Z4278 := (m.poolC true [19, 41] [4] 1 0 (by decide))
  have Z4280 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4286 := (m.poolC true [19, 47] [4] 1 0 (by decide))
  have Z4292 := (m.poolC true [19, 49] [32] 0 1 (by decide))
  have Z4298 := (m.poolC true [19, 55] [4] 1 0 (by decide))
  have Z4300 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4302 := (m.poolC true [19, 59] [4] 1 0 (by decide))
  have Z4320 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4322 := (m.poolC true [21, 28] [4] 1 0 (by decide))
  have Z4324 := (m.poolC true [21, 28] [32] 0 1 (by decide))
  have Z4328 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4330 := (m.poolC true [21, 35] [4] 1 0 (by decide))
  have Z4334 := (m.poolC true [21, 41] [4] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4340 := (m.poolC true [21, 42] [32] 0 1 (by decide))
  have Z4342 := (m.poolC true [21, 47] [4] 1 0 (by decide))
  have Z4344 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4348 := (m.poolC true [21, 49] [32] 0 1 (by decide))
  have Z4354 := (m.poolC true [21, 55] [4] 1 0 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4358 := (m.poolC true [21, 59] [4] 1 0 (by decide))
  have Z4362 := (m.poolC true [21, 61] [4] 1 0 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4396 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4406 := (m.poolC true [22, 55] [4] 1 0 (by decide))
  have Z4408 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4422 := (m.poolC true [25, 28] [4] 1 0 (by decide))
  have Z4424 := (m.poolC true [25, 28] [32] 0 1 (by decide))
  have Z4428 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4436 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4440 := (m.poolC true [25, 42] [32] 0 1 (by decide))
  have Z4444 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4448 := (m.poolC true [25, 49] [32] 0 1 (by decide))
  have Z4454 := (m.poolC true [25, 55] [4] 1 0 (by decide))
  have Z4456 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4460 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [28, 31] [4] 1 0 (by decide))
  have Z4472 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4480 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4484 := (m.poolC true [28, 42] [32] 0 1 (by decide))
  have Z4488 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4498 := (m.poolC true [28, 55] [4] 1 0 (by decide))
  have Z4500 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4506 := (m.poolC true [28, 61] [4] 1 0 (by decide))
  have Z4512 := (m.poolC true [28, 62] [32] 0 1 (by decide))
  have Z4520 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4524 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4526 := (m.poolC true [31, 47] [4] 1 0 (by decide))
  have Z4528 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4538 := (m.poolC true [31, 55] [4] 1 0 (by decide))
  have Z4540 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4542 := (m.poolC true [31, 59] [4] 1 0 (by decide))
  have Z4544 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4546 := (m.poolC true [31, 61] [4] 1 0 (by decide))
  have Z4548 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [31, 62] [4] 1 0 (by decide))
  have Z4552 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4562 := (m.poolC true [35, 47] [4] 1 0 (by decide))
  have Z4574 := (m.poolC true [35, 55] [4] 1 0 (by decide))
  have Z4576 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4578 := (m.poolC true [35, 59] [4] 1 0 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4593 := (m.poolC true [41, 47] [4] 0 0 (by decide))
  have Z4594 := (m.poolC true [41, 47] [4] 1 0 (by decide))
  have Z4596 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4597 := (m.poolC true [41, 49] [4] 0 0 (by decide))
  have Z4600 := (m.poolC true [41, 49] [32] 0 1 (by decide))
  have Z4605 := (m.poolC true [41, 55] [4] 0 0 (by decide))
  have Z4608 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4610 := (m.poolC true [41, 59] [4] 1 0 (by decide))
  have Z4612 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4614 := (m.poolC true [41, 61] [4] 1 0 (by decide))
  have Z4616 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4621 := (m.poolC true [42, 47] [4] 0 0 (by decide))
  have Z4624 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4638 := (m.poolC true [42, 59] [4] 1 0 (by decide))
  have Z4640 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [42, 62] [32] 0 1 (by decide))
  have Z4658 := (m.poolC true [47, 55] [4] 1 0 (by decide))
  have Z4660 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4662 := (m.poolC true [47, 59] [4] 1 0 (by decide))
  have Z4664 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4666 := (m.poolC true [47, 61] [4] 1 0 (by decide))
  have Z4668 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4670 := (m.poolC true [47, 62] [4] 1 0 (by decide))
  have Z4672 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4678 := (m.poolC true [49, 55] [4] 1 0 (by decide))
  have Z4680 := (m.poolC true [49, 55] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [49, 61] [32] 0 1 (by decide))
  have Z4694 := (m.poolC true [50, 55] [4] 1 0 (by decide))
  have Z4696 := (m.poolC true [50, 55] [32] 0 1 (by decide))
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
  have Z4730 := (m.poolC true [61, 62] [4] 1 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4917 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 49] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 49] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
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
  have Z5164 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 49, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 41, 49] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 47, 49] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 28] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [19, 22, 49] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 49, 61] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [25, 49, 61] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 49, 61] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [41, 49, 61] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 61] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 61] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 55, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z6030 := (m.poolC false [5, 6] [24] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 6] [58] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 9] [24] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 9] [58] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 12] [24] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 12] [58] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 15] [24] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 15] [58] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [24] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [58] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 20] [24] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 20] [58] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 23] [24] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 23] [58] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 29] [58] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [24] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [58] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [24] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [58] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 45] [24] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 45] [58] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 46] [24] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 46] [58] 0 1 (by decide))
  have Z6088 := (m.poolC false [5, 51] [58] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 53] [24] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 53] [58] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 54] [24] 1 0 (by decide))
  have Z6096 := (m.poolC false [5, 54] [58] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 63] [58] 0 1 (by decide))
  have Z6110 := (m.poolC false [6, 15] [24] 1 0 (by decide))
  have Z6112 := (m.poolC false [6, 15] [58] 0 1 (by decide))
  have Z6114 := (m.poolC false [6, 17] [24] 1 0 (by decide))
  have Z6116 := (m.poolC false [6, 17] [58] 0 1 (by decide))
  have Z6118 := (m.poolC false [6, 20] [24] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 20] [58] 0 1 (by decide))
  have Z6122 := (m.poolC false [6, 23] [24] 1 0 (by decide))
  have Z6124 := (m.poolC false [6, 23] [58] 0 1 (by decide))
  have Z6126 := (m.poolC false [6, 29] [24] 1 0 (by decide))
  have Z6128 := (m.poolC false [6, 29] [58] 0 1 (by decide))
  have Z6130 := (m.poolC false [6, 33] [24] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 34] [58] 0 1 (by decide))
  have Z6146 := (m.poolC false [6, 45] [24] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 51] [58] 0 1 (by decide))
  have Z6158 := (m.poolC false [6, 53] [24] 1 0 (by decide))
  have Z6160 := (m.poolC false [6, 53] [58] 0 1 (by decide))
  have Z6168 := (m.poolC false [6, 63] [58] 0 1 (by decide))
  have Z6176 := (m.poolC false [9, 15] [58] 0 1 (by decide))
  have Z6178 := (m.poolC false [9, 17] [24] 1 0 (by decide))
  have Z6180 := (m.poolC false [9, 17] [58] 0 1 (by decide))
  have Z6182 := (m.poolC false [9, 20] [24] 1 0 (by decide))
  have Z6184 := (m.poolC false [9, 20] [58] 0 1 (by decide))
  have Z6194 := (m.poolC false [9, 33] [24] 1 0 (by decide))
  have Z6196 := (m.poolC false [9, 33] [58] 0 1 (by decide))
  have Z6210 := (m.poolC false [9, 45] [24] 1 0 (by decide))
  have Z6212 := (m.poolC false [9, 45] [58] 0 1 (by decide))
  have Z6224 := (m.poolC false [9, 53] [58] 0 1 (by decide))
  have Z6234 := (m.poolC false [12, 15] [24] 1 0 (by decide))
  have Z6236 := (m.poolC false [12, 15] [58] 0 1 (by decide))
  have Z6244 := (m.poolC false [12, 20] [58] 0 1 (by decide))
  have Z6252 := (m.poolC false [12, 29] [58] 0 1 (by decide))
  have Z6254 := (m.poolC false [12, 33] [24] 1 0 (by decide))
  have Z6256 := (m.poolC false [12, 33] [58] 0 1 (by decide))
  have Z6272 := (m.poolC false [12, 45] [58] 0 1 (by decide))
  have Z6294 := (m.poolC false [15, 17] [24] 1 0 (by decide))
  have Z6296 := (m.poolC false [15, 17] [58] 0 1 (by decide))
  have Z6298 := (m.poolC false [15, 20] [24] 1 0 (by decide))
  have Z6300 := (m.poolC false [15, 20] [58] 0 1 (by decide))
  have Z6304 := (m.poolC false [15, 23] [58] 0 1 (by decide))
  have Z6306 := (m.poolC false [15, 29] [24] 1 0 (by decide))
  have Z6308 := (m.poolC false [15, 29] [58] 0 1 (by decide))
  have Z6314 := (m.poolC false [15, 34] [24] 1 0 (by decide))
  have Z6316 := (m.poolC false [15, 34] [58] 0 1 (by decide))
  have Z6326 := (m.poolC false [15, 45] [24] 1 0 (by decide))
  have Z6328 := (m.poolC false [15, 45] [58] 0 1 (by decide))
  have Z6332 := (m.poolC false [15, 46] [58] 0 1 (by decide))
  have Z6336 := (m.poolC false [15, 51] [58] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 20] [24] 1 0 (by decide))
  have Z6356 := (m.poolC false [17, 23] [58] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 33] [24] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 33] [58] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 45] [58] 0 1 (by decide))
  have Z6402 := (m.poolC false [20, 23] [24] 1 0 (by decide))
  have Z6404 := (m.poolC false [20, 23] [58] 0 1 (by decide))
  have Z6410 := (m.poolC false [20, 33] [24] 1 0 (by decide))
  have Z6412 := (m.poolC false [20, 33] [58] 0 1 (by decide))
  have Z6426 := (m.poolC false [20, 45] [24] 1 0 (by decide))
  have Z6428 := (m.poolC false [20, 45] [58] 0 1 (by decide))
  have Z6430 := (m.poolC false [20, 46] [24] 1 0 (by decide))
  have Z6432 := (m.poolC false [20, 46] [58] 0 1 (by decide))
  have Z6438 := (m.poolC false [20, 53] [24] 1 0 (by decide))
  have Z6440 := (m.poolC false [20, 53] [58] 0 1 (by decide))
  have Z6442 := (m.poolC false [20, 54] [24] 1 0 (by decide))
  have Z6444 := (m.poolC false [20, 54] [58] 0 1 (by decide))
  have Z6446 := (m.poolC false [20, 63] [24] 1 0 (by decide))
  have Z6448 := (m.poolC false [20, 63] [58] 0 1 (by decide))
  have Z6454 := (m.poolC false [23, 33] [24] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 33] [58] 0 1 (by decide))
  have Z6470 := (m.poolC false [23, 45] [24] 1 0 (by decide))
  have Z6480 := (m.poolC false [23, 51] [58] 0 1 (by decide))
  have Z6496 := (m.poolC false [29, 33] [58] 0 1 (by decide))
  have Z6500 := (m.poolC false [29, 34] [58] 0 1 (by decide))
  have Z6510 := (m.poolC false [29, 45] [24] 1 0 (by decide))
  have Z6512 := (m.poolC false [29, 45] [58] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [24] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 45] [58] 0 1 (by decide))
  have Z6550 := (m.poolC false [33, 46] [24] 1 0 (by decide))
  have Z6552 := (m.poolC false [33, 46] [58] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 53] [24] 1 0 (by decide))
  have Z6560 := (m.poolC false [33, 53] [58] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 54] [58] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 45] [24] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 45] [58] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 53] [24] 1 0 (by decide))
  have Z6592 := (m.poolC false [34, 53] [58] 0 1 (by decide))
  have Z6664 := (m.poolC false [45, 53] [58] 0 1 (by decide))
  have Z6676 := (m.poolC false [46, 51] [58] 0 1 (by decide))
  have Z6708 := (m.poolC false [53, 63] [58] 0 1 (by decide))
  have Z6884 := (m.poolC false [5, 6, 9] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 12] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 6, 20] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 33] [] 0 0 (by decide))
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
  have Z6904 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 29] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 12, 53] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 63] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 46] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 20, 45] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 20, 46] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 20, 63] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 29, 34] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 54] [] 0 0 (by decide))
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
  have Z7037 := (m.poolC false [6, 9, 12] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [6, 9, 20] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [6, 9, 23] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [6, 9, 29] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [6, 9, 33] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [6, 9, 34] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [6, 9, 45] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [6, 9, 46] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [6, 9, 53] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 12, 15] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 12, 17] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 12, 23] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 12, 29] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 12, 34] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 12, 45] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 12, 63] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 15, 20] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 15, 34] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [6, 15, 46] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 15, 53] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 20] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 45] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 17, 46] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [6, 20, 23] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [6, 20, 29] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [6, 20, 33] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 20, 34] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 20, 45] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [6, 20, 46] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [6, 20, 51] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [6, 20, 53] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [6, 20, 54] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 20, 63] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 23, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 34] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 45] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 23, 46] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 23, 53] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 23, 54] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 29, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 29, 34] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 29, 45] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [6, 29, 46] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [6, 29, 53] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 29, 54] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 45] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [6, 33, 46] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 33, 53] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 45] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 34, 46] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 34, 53] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 54] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 45, 46] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 45, 53] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 45, 63] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [6, 46, 51] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [6, 46, 53] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 46, 54] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 46, 63] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [6, 53, 54] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 12, 29] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 12, 45] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [9, 12, 53] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 12, 63] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 15, 45] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [9, 17, 46] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [9, 17, 54] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [9, 20, 45] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [9, 20, 54] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 23, 46] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [9, 33, 46] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 34, 54] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 45, 46] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 45, 53] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 45, 63] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [9, 46, 63] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [9, 53, 54] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 53, 63] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 53] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 45] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [12, 17, 51] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [12, 17, 53] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [12, 20, 23] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [12, 20, 29] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 20, 33] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [12, 20, 46] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [12, 20, 53] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [12, 20, 54] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 23, 33] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 23, 34] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 23, 45] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 23, 46] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 29, 33] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 29, 45] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 29, 51] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [12, 29, 53] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 33, 45] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 33, 54] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 45, 46] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 45, 51] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 45, 53] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 51, 53] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [12, 53, 54] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [12, 53, 63] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 20] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 45] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 46] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 54] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 20, 23] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 20, 29] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 20, 33] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 20, 34] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 20, 45] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 20, 46] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 20, 51] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 20, 53] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 20, 54] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 20, 63] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 29, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 29, 34] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 29, 46] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 29, 54] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 33, 45] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 34, 45] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 34, 53] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 34, 54] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 45, 51] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 45, 53] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 45, 63] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 46, 54] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 46, 63] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 20, 45] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 20, 46] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 20, 54] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 20, 63] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 46] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 45] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 45, 46] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 45, 54] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 45, 63] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 46, 53] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 46, 54] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [20, 23, 45] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [20, 23, 46] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [20, 23, 54] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [20, 23, 63] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [20, 29, 34] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [20, 29, 45] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [20, 29, 46] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [20, 29, 54] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [20, 29, 63] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [20, 33, 45] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [20, 33, 46] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [20, 33, 54] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [20, 33, 63] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [20, 34, 45] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [20, 34, 46] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [20, 34, 53] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [20, 34, 54] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [20, 45, 46] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [20, 45, 51] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [20, 45, 53] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [20, 45, 54] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [20, 45, 63] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [20, 46, 51] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [20, 46, 53] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [20, 46, 54] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [20, 51, 63] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [20, 53, 54] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [20, 54, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 29, 34] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 33, 46] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 33, 54] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 45] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 45, 46] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 45, 51] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 45, 53] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 45, 54] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 45, 63] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 46, 51] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 46, 54] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [29, 33, 46] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 54] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [29, 34, 46] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 53] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [29, 34, 54] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [29, 34, 63] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [29, 45, 53] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [29, 45, 54] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 45, 46] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 45, 63] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 46, 54] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 46, 63] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 45, 46] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 45, 51] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 45, 53] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 45, 54] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 45, 63] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 46, 53] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 53, 54] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 53, 63] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [45, 46, 53] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [45, 46, 63] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [45, 51, 53] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [45, 51, 63] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [45, 53, 54] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [45, 53, 63] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [46, 53, 54] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [46, 53, 63] [] 0 0 (by decide))
  intro h8 h21 h40 h44 h56 h66 h68 h78 h84 h85 h98 h104 h108 h120
  have u8 := posOk (f:=f) (i:=8) ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mpr h8)
  have u21 := negOk (f:=f) (i:=21) (fun eq => h21 ((cell (p:=z) (x:=20) (s:=0) (by decide) (by decide)).mp eq))
  have u40 := posOk (f:=f) (i:=40) ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mpr h40)
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u66 := negOk (f:=f) (i:=66) (fun eq => h66 ((cell (p:=z) (x:=1) (s:=1) (by decide) (by decide)).mp eq))
  have u68 := posOk (f:=f) (i:=68) ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mpr h68)
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u98 := negOk (f:=f) (i:=98) (fun eq => h98 ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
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
  have good : Claims4 f s34058 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3763,(R Z7735 u98 98),(R u1 Z4 1)⟩,⟨Z1138,(R (R (R Z5144 u56 56) u78 78) u120 120),Z1138,Z1138⟩,⟨(R u101 Z1902 101),Z6176,(R u101 Z1902 101),(R u101 Z1902 101)⟩,⟨Z2778,(R Z7134 u98 98),Z2778,Z2778⟩⟩,⟨⟨(R u8 Z361 8),(R Z4158 u78 78),(R u8 Z361 8),(R u8 Z361 8)⟩,⟨Z1358,(R Z5339 u84 84),Z1358,Z1358⟩,⟨Z2214,Z6578,Z2214,Z2214⟩,⟨(R u121 Z2979 121),Z7282,(R u121 Z2979 121),(R u121 Z2979 121)⟩⟩,⟨⟨(R Z666 u78 78),Z4488,(R Z666 u78 78),(R Z666 u78 78)⟩,⟨Z1514,Z5617,Z1514,Z1514⟩,⟨Z2401,Z6950,Z2401,Z2401⟩,⟨Z3208,Z7428,Z3208,Z3208⟩⟩,⟨⟨Z809,Z4728,Z809,Z809⟩,⟨Z1648,(R (R Z5824 u56 56) u120 120),Z1648,Z1648⟩,⟨Z2580,Z7042,Z2580,Z2580⟩,⟨Z3415,(R (R Z7577 u21 21) u85 85),Z3415,Z3415⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3830,Z7786,(R u1 Z40 1)⟩,⟨Z1184,(R Z5171 u78 78),Z1184,Z1184⟩,⟨(R u101 Z1941 101),Z6272,(R u101 Z1941 101),(R u101 Z1941 101)⟩,⟨Z2824,Z7170,Z2824,Z2824⟩⟩,⟨⟨Z459,Z4228,Z459,Z459⟩,⟨(R u91 Z1388 91),(R (R (R Z5404 u56 56) u84 84) u120 120),(R u91 Z1388 91),(R u91 Z1388 91)⟩,⟨(R u44 Z2238 44),Z6895,(R u44 Z2238 44),(R u44 Z2238 44)⟩,⟨Z3089,Z7314,Z3089,Z3089⟩⟩,⟨⟨Z684,Z4552,Z684,Z684⟩,⟨Z1541,Z5691,Z1541,Z1541⟩,⟨Z2434,(R (R Z6970 u21 21) u85 85),Z2434,Z2434⟩,⟨Z3259,Z7455,Z3259,Z3259⟩⟩,⟨⟨Z883,(R Z5066 u78 78),Z883,Z883⟩,⟨Z1726,(R (R Z5870 u56 56) u120 120),Z1726,Z1726⟩,⟨Z2626,(R (R Z7069 u21 21) u85 85),Z2626,Z2626⟩,⟨Z3550,(R (R Z7599 u21 21) u85 85),Z3550,Z3550⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3880,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R u8 Z1215 8),(R Z5192 u78 78),(R u8 Z1215 8),(R u8 Z1215 8)⟩,⟨(R u101 Z1998 101),(R Z6362 u98 98),(R u101 Z1998 101),(R u101 Z1998 101)⟩,⟨(R u121 Z2931 121),Z7200,(R u121 Z2931 121),(R u121 Z2931 121)⟩⟩,⟨⟨(R (R Z510 u66 66) u78 78),Z4328,(R (R Z510 u66 66) u78 78),(R (R Z510 u66 66) u78 78)⟩,⟨(R u91 Z1421 91),Z5467,(R u91 Z1421 91),(R u91 Z1421 91)⟩,⟨(R u101 Z2316 101),Z6913,(R u101 Z2316 101),(R u101 Z2316 101)⟩,⟨(R u121 Z3143 121),Z7350,(R u121 Z3143 121),(R u121 Z3143 121)⟩⟩,⟨⟨Z753,Z4614,Z753,Z753⟩,⟨(R u27 Z1572 27),(R (R Z5749 u56 56) u120 120),(R u27 Z1572 27),(R u27 Z1572 27)⟩,⟨(R u44 (R u40 Z2452 40) 44),(R Z6995 u98 98),(R u44 (R u40 Z2452 40) 44),(R u44 (R u40 Z2452 40) 44)⟩,⟨(R Z3290 u56 56),(R (R Z7496 u21 21) u85 85),(R Z3290 u56 56),(R Z3290 u56 56)⟩⟩,⟨⟨(R (R Z935 u66 66) u84 84),(R Z5091 u78 78),(R (R Z935 u66 66) u84 84),(R (R Z935 u66 66) u84 84)⟩,⟨Z1818,Z6060,Z1818,Z1818⟩,⟨Z2657,Z7089,Z2657,Z2657⟩,⟨Z3632,Z7634,Z3632,Z3632⟩⟩⟩,⟨⟨⟨(R (R (R Z294 u66 66) u72 72) u78 78),Z4096,(R (R (R Z294 u66 66) u72 72) u78 78),(R (R (R Z294 u66 66) u72 72) u78 78)⟩,⟨Z1307,Z5296,Z1307,Z1307⟩,⟨(R u44 Z2130 44),(R (R Z6448 u21 21) u85 85),(R u44 Z2130 44),(R u44 Z2130 44)⟩,⟨(R u57 Z2947 57),Z7232,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨Z592,Z4422,Z592,Z592⟩,⟨(R Z1498 u85 85),(R (R Z5503 u56 56) u120 120),(R Z1498 u85 85),(R Z1498 u85 85)⟩,⟨Z2356,Z6932,Z2356,Z2356⟩,⟨Z3192,Z7406,Z3192,Z3192⟩⟩,⟨⟨Z775,Z4670,Z775,Z775⟩,⟨Z1627,Z5796,Z1627,Z1627⟩,⟨(R u121 Z2525 121),Z7026,(R u121 Z2525 121),(R u121 Z2525 121)⟩,⟨(R Z3316 u120 120),Z7533,(R Z3316 u120 120),(R Z3316 u120 120)⟩⟩,⟨⟨Z1106,(R Z5113 u78 78),Z1106,Z1106⟩,⟨(R u37 Z1879 37),Z6112,(R u37 Z1879 37),(R u37 Z1879 37)⟩,⟨Z2700,Z7109,Z2700,Z2700⟩,⟨Z3694,Z7680,Z3694,Z3694⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3784,(R Z7755 u98 98),(R u1 Z16 1)⟩,⟨(R Z1142 u85 85),(R Z5151 u78 78),(R Z1142 u85 85),(R Z1142 u85 85)⟩,⟨(R u40 (R u37 Z1906 37) 40),(R (R Z6184 u21 21) u85 85),(R u40 (R u37 Z1906 37) 40),(R u40 (R u37 Z1906 37) 40)⟩,⟨Z2796,Z7140,Z2796,Z2796⟩⟩,⟨⟨(R u40 (R u8 Z368 8) 40),(R (R (R Z4174 u56 56) u78 78) u120 120),(R u40 (R u8 Z368 8) 40),(R u40 (R u8 Z368 8) 40)⟩,⟨(R u27 Z1371 27),(R (R (R Z5378 u56 56) u84 84) u120 120),(R u27 Z1371 27),(R u27 Z1371 27)⟩,⟨(R Z2221 u108 108),Z6664,(R Z2221 u108 108),(R Z2221 u108 108)⟩,⟨Z2998,Z7291,Z2998,Z2998⟩⟩,⟨⟨Z672,Z4512,Z672,Z672⟩,⟨Z1518,Z5636,Z1518,Z1518⟩,⟨Z2409,Z6956,Z2409,Z2409⟩,⟨Z3219,Z7432,Z3219,Z3219⟩⟩,⟨⟨(R (R Z824 u72 72) u78 78),(R (R Z4998 u56 56) u120 120),(R (R Z824 u72 72) u78 78),(R (R Z824 u72 72) u78 78)⟩,⟨Z1652,(R (R Z5843 u56 56) u120 120),Z1652,Z1652⟩,⟨Z2589,Z7048,Z2589,Z2589⟩,⟨Z3441,(R (R Z7583 u21 21) u85 85),Z3441,Z3441⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3859,Z7794,(R u1 Z44 1)⟩,⟨(R Z1196 u85 85),(R Z5176 u78 78),(R Z1196 u85 85),(R Z1196 u85 85)⟩,⟨(R u40 (R u37 Z1960 37) 40),(R (R Z6300 u21 21) u85 85),(R u40 (R u37 Z1960 37) 40),(R u40 (R u37 Z1960 37) 40)⟩,⟨(R Z2831 u56 56),(R Z7178 u98 98),(R Z2831 u56 56),(R Z2831 u56 56)⟩⟩,⟨⟨Z478,(R Z4264 u84 84),Z478,Z478⟩,⟨(R u91 Z1392 91),(R (R (R Z5414 u56 56) u84 84) u120 120),(R u91 Z1392 91),(R u91 Z1392 91)⟩,⟨(R u44 Z2245 44),Z6899,(R u44 Z2245 44),(R u44 Z2245 44)⟩,⟨(R Z3101 u108 108),(R (R Z7321 u21 21) u85 85),(R Z3101 u108 108),(R Z3101 u108 108)⟩⟩,⟨⟨Z688,Z4578,Z688,Z688⟩,⟨(R Z1549 u78 78),(R (R Z5703 u56 56) u120 120),(R Z1549 u78 78),(R Z1549 u78 78)⟩,⟨Z2438,Z6977,Z2438,Z2438⟩,⟨Z3264,Z7460,Z3264,Z3264⟩⟩,⟨⟨Z901,(R Z5072 u78 78),Z901,Z901⟩,⟨Z1737,Z6034,Z1737,Z1737⟩,⟨Z2633,Z7073,Z2633,Z2633⟩,⟨Z3570,(R (R Z7618 u21 21) u85 85),Z3570,Z3570⟩⟩⟩,⟨⟨⟨(R (R (R u68 (R Z190 u66 66) 68) u72 72) u84 84),Z3888,(R (R (R u68 (R Z190 u66 66) 68) u72 72) u84 84),(R (R (R u68 (R Z190 u66 66) 68) u72 72) u84 84)⟩,⟨(R (R Z1248 u72 72) u84 84),(R (R (R Z5204 u56 56) u84 84) u120 120),(R (R Z1248 u72 72) u84 84),(R (R Z1248 u72 72) u84 84)⟩,⟨(R u40 (R u8 Z2020 8) 40),(R (R Z6404 u21 21) u85 85),(R u40 (R u8 Z2020 8) 40),(R u40 (R u8 Z2020 8) 40)⟩,⟨(R u121 Z2935 121),Z7209,(R u121 Z2935 121),(R u121 Z2935 121)⟩⟩,⟨⟨(R u91 Z541 91),Z4340,(R u91 Z541 91),(R u91 Z541 91)⟩,⟨(R u91 Z1427 91),Z5478,(R u91 Z1427 91),(R u91 Z1427 91)⟩,⟨Z2329,Z6917,Z2329,Z2329⟩,⟨Z3155,Z7383,Z3155,Z3155⟩⟩,⟨⟨Z758,Z4624,Z758,Z758⟩,⟨(R u91 Z1586 91),Z5758,(R u91 Z1586 91),(R u91 Z1586 91)⟩,⟨Z2464,(R Z6999 u98 98),Z2464,Z2464⟩,⟨Z3296,(R (R Z7500 u21 21) u85 85),Z3296,Z3296⟩⟩,⟨⟨(R u91 Z973 91),(R Z5096 u78 78),(R u91 Z973 91),(R u91 Z973 91)⟩,⟨(R u44 (R u40 Z1823 40) 44),Z6068,(R u44 (R u40 Z1823 40) 44),(R u44 (R u40 Z1823 40) 44)⟩,⟨Z2667,Z7094,Z2667,Z2667⟩,⟨Z3639,(R Z7648 u98 98),Z3639,Z3639⟩⟩⟩,⟨⟨⟨(R u8 Z308 8),Z4120,(R u8 Z308 8),(R u8 Z308 8)⟩,⟨Z1331,Z5310,Z1331,Z1331⟩,⟨Z2162,Z6480,Z2162,Z2162⟩,⟨(R u57 Z2951 57),(R Z7238 u98 98),(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨Z603,Z4440,Z603,Z603⟩,⟨Z1502,(R (R Z5538 u56 56) u120 120),Z1502,Z1502⟩,⟨Z2367,(R Z6936 u98 98),Z2367,Z2367⟩,⟨Z3196,Z7410,Z3196,Z3196⟩⟩,⟨⟨Z783,Z4688,Z783,Z783⟩,⟨Z1631,Z5801,Z1631,Z1631⟩,⟨Z2553,Z7030,Z2553,Z2553⟩,⟨Z3341,Z7555,Z3341,Z3341⟩⟩,⟨⟨Z1110,(R Z5120 u78 78),Z1110,Z1110⟩,⟨(R u101 Z1889 101),(R (R Z6120 u21 21) u85 85),(R u101 Z1889 101),(R u101 Z1889 101)⟩,⟨(R u101 Z2729 101),Z7115,(R u101 Z2729 101),(R u101 Z2729 101)⟩,⟨Z3729,(R Z7693 u98 98),Z3729,Z3729⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3811,(R Z7762 u98 98),(R u65 Z27 65)⟩,⟨(R Z1146 u85 85),(R Z5158 u78 78),(R Z1146 u85 85),(R Z1146 u85 85)⟩,⟨(R u37 Z1910 37),Z6212,(R u37 Z1910 37),(R u37 Z1910 37)⟩,⟨(R Z2800 u120 120),Z7158,(R Z2800 u120 120),(R Z2800 u120 120)⟩⟩,⟨⟨(R u1 Z411 1),(R Z4182 u78 78),(R u1 Z411 1),(R u1 Z411 1)⟩,⟨(R u91 Z1379 91),(R Z5387 u84 84),(R u91 Z1379 91),(R u91 Z1379 91)⟩,⟨(R u44 Z2227 44),Z6885,(R u44 Z2227 44),(R u44 Z2227 44)⟩,⟨(R u57 (R u27 Z3015 27) 57),Z7296,(R u57 (R u27 Z3015 27) 57),(R u57 (R u27 Z3015 27) 57)⟩⟩,⟨⟨Z676,Z4528,Z676,Z676⟩,⟨Z1527,(R (R Z5649 u56 56) u120 120),Z1527,Z1527⟩,⟨Z2418,(R (R Z6960 u21 21) u85 85),Z2418,Z2418⟩,⟨Z3245,Z7439,Z3245,Z3245⟩⟩,⟨⟨(R Z828 u72 72),Z5029,(R Z828 u72 72),(R Z828 u72 72)⟩,⟨Z1656,(R (R Z5849 u56 56) u120 120),Z1656,Z1656⟩,⟨(R Z2593 u98 98),Z7054,(R Z2593 u98 98),(R Z2593 u98 98)⟩,⟨Z3447,(R (R Z7587 u21 21) u85 85),Z3447,Z3447⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),Z3864,Z7837,(R u68 (R u65 Z115 65) 68)⟩,⟨Z1201,(R Z5181 u78 78),Z1201,Z1201⟩,⟨(R u37 Z1970 37),Z6314,(R u37 Z1970 37),(R u37 Z1970 37)⟩,⟨(R Z2854 u120 120),Z7187,(R Z2854 u120 120),(R Z2854 u120 120)⟩⟩,⟨⟨Z484,(R Z4286 u84 84),Z484,Z484⟩,⟨(R u27 Z1396 27),Z5429,(R u27 Z1396 27),(R u27 Z1396 27)⟩,⟨(R u37 Z2278 37),Z6903,(R u37 Z2278 37),(R u37 Z2278 37)⟩,⟨(R u57 Z3106 57),(R (R Z7330 u21 21) u85 85),(R u57 Z3106 57),(R u57 Z3106 57)⟩⟩,⟨⟨Z697,Z4594,Z697,Z697⟩,⟨Z1553,(R (R Z5721 u56 56) u120 120),Z1553,Z1553⟩,⟨(R u40 Z2443 40),Z6981,(R u40 Z2443 40),(R u40 Z2443 40)⟩,⟨Z3270,Z7478,Z3270,Z3270⟩⟩,⟨⟨Z914,(R (R Z5079 u78 78) u84 84),Z914,Z914⟩,⟨Z1788,Z6042,Z1788,Z1788⟩,⟨Z2644,Z7079,Z2644,Z2644⟩,⟨Z3596,(R (R Z7622 u21 21) u85 85),Z3596,Z3596⟩⟩⟩,⟨⟨⟨(R u37 (R u1 Z207 1) 37),(R Z4052 u78 78),(R u37 (R u1 Z207 1) 37),(R u37 (R u1 Z207 1) 37)⟩,⟨(R (R (R Z1252 u72 72) u84 84) u120 120),(R (R Z5243 u56 56) u120 120),(R (R (R Z1252 u72 72) u84 84) u120 120),(R (R (R Z1252 u72 72) u84 84) u120 120)⟩,⟨(R u121 Z2096 121),(R (R Z6428 u21 21) u85 85),(R u121 Z2096 121),(R u121 Z2096 121)⟩,⟨(R u121 Z2939 121),(R (R Z7215 u21 21) u85 85),(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨(R u91 Z550 91),(R (R Z4354 u56 56) u120 120),(R u91 Z550 91),(R u91 Z550 91)⟩,⟨Z1470,Z5488,Z1470,Z1470⟩,⟨Z2342,Z6921,Z2342,Z2342⟩,⟨Z3173,Z7395,Z3173,Z3173⟩⟩,⟨⟨Z764,Z4644,Z764,Z764⟩,⟨(R u91 Z1596 91),(R (R Z5770 u56 56) u120 120),(R u91 Z1596 91),(R u91 Z1596 91)⟩,⟨(R (R Z2482 u104 104) u108 108),Z7005,(R (R Z2482 u104 104) u108 108),(R (R Z2482 u104 104) u108 108)⟩,⟨Z3303,Z7507,Z3303,Z3303⟩⟩,⟨⟨(R u91 Z982 91),(R Z5101 u78 78),(R u91 Z982 91),(R u91 Z982 91)⟩,⟨(R u40 Z1830 40),Z6084,(R u40 Z1830 40),(R u40 Z1830 40)⟩,⟨Z2675,(R (R Z7098 u21 21) u85 85),Z2675,Z2675⟩,⟨Z3645,Z7655,Z3645,Z3645⟩⟩⟩,⟨⟨⟨(R Z347 u72 72),(R Z4130 u78 78),(R Z347 u72 72),(R Z347 u72 72)⟩,⟨Z1350,(R Z5325 u84 84),Z1350,Z1350⟩,⟨(R (R Z2167 u98 98) u108 108),Z6512,(R (R Z2167 u98 98) u108 108),(R (R Z2167 u98 98) u108 108)⟩,⟨(R u57 Z2955 57),(R Z7251 u98 98),(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩,⟨⟨Z618,(R (R Z4456 u56 56) u120 120),Z618,Z618⟩,⟨Z1506,(R (R Z5583 u56 56) u120 120),Z1506,Z1506⟩,⟨(R Z2378 u78 78),Z6942,(R Z2378 u78 78),(R Z2378 u78 78)⟩,⟨Z3200,(R (R Z7414 u21 21) u85 85),Z3200,Z3200⟩⟩,⟨⟨(R u8 Z788 8),(R (R Z4712 u56 56) u120 120),(R u8 Z788 8),(R u8 Z788 8)⟩,⟨Z1636,(R (R Z5811 u56 56) u120 120),Z1636,Z1636⟩,⟨Z2560,Z7034,Z2560,Z2560⟩,⟨Z3376,(R (R Z7567 u21 21) u85 85),Z3376,Z3376⟩⟩,⟨⟨Z1114,(R Z5128 u78 78),Z1114,Z1114⟩,⟨(R u101 Z1893 101),Z6128,(R u101 Z1893 101),(R u101 Z1893 101)⟩,⟨(R u101 Z2740 101),Z7122,(R u101 Z2740 101),(R u101 Z2740 101)⟩,⟨Z3746,Z7700,Z3746,Z3746⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3820,Z7782,(R u65 Z31 65)⟩,⟨Z1180,(R Z5163 u78 78),Z1180,Z1180⟩,⟨(R u37 Z1914 37),(R (R Z6244 u21 21) u85 85),(R u37 Z1914 37),(R u37 Z1914 37)⟩,⟨Z2804,Z7164,Z2804,Z2804⟩⟩,⟨⟨(R u65 Z443 65),Z4210,(R u65 Z443 65),(R u65 Z443 65)⟩,⟨(R u91 Z1383 91),(R Z5397 u84 84),(R u91 Z1383 91),(R u91 Z1383 91)⟩,⟨(R u44 Z2234 44),Z6889,(R u44 Z2234 44),(R u44 Z2234 44)⟩,⟨(R u121 (R u91 Z3041 91) 121),Z7303,(R u121 (R u91 Z3041 91) 121),(R u121 (R u91 Z3041 91) 121)⟩⟩,⟨⟨Z680,Z4544,Z680,Z680⟩,⟨Z1533,Z5674,Z1533,Z1533⟩,⟨Z2430,(R (R Z6966 u21 21) u85 85),Z2430,Z2430⟩,⟨Z3252,(R Z7447 u98 98),Z3252,Z3252⟩⟩,⟨⟨(R u65 Z859 65),(R (R Z5057 u78 78) u84 84),(R u65 Z859 65),(R u65 Z859 65)⟩,⟨(R u37 (R u1 Z1672 1) 37),(R (R Z5857 u56 56) u120 120),(R u37 (R u1 Z1672 1) 37),(R u37 (R u1 Z1672 1) 37)⟩,⟨Z2618,Z7059,Z2618,Z2618⟩,⟨Z3510,(R (R (R Z7593 u21 21) u85 85) u98 98),Z3510,Z3510⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3874,Z7846,(R u65 Z125 65)⟩,⟨(R u8 Z1207 8),(R (R (R Z5188 u56 56) u78 78) u120 120),(R u8 Z1207 8),(R u8 Z1207 8)⟩,⟨(R u37 Z1974 37),Z6332,(R u37 Z1974 37),(R u37 Z1974 37)⟩,⟨Z2858,(R Z7192 u98 98),Z2858,Z2858⟩⟩,⟨⟨Z501,(R Z4302 u84 84),Z501,Z501⟩,⟨(R u27 Z1400 27),Z5457,(R u27 Z1400 27),(R u27 Z1400 27)⟩,⟨(R u101 Z2307 101),(R Z6907 u98 98),(R u101 Z2307 101),(R u101 Z2307 101)⟩,⟨(R u121 Z3136 121),Z7338,(R u121 Z3136 121),(R u121 Z3136 121)⟩⟩,⟨⟨Z737,(R (R Z4605 u56 56) u120 120),Z737,Z737⟩,⟨(R u27 Z1560 27),(R (R Z5739 u56 56) u120 120),(R u27 Z1560 27),(R u27 Z1560 27)⟩,⟨(R u44 Z2448 44),Z6988,(R u44 Z2448 44),(R u44 Z2448 44)⟩,⟨Z3277,(R (R Z7489 u21 21) u85 85),Z3277,Z3277⟩⟩,⟨⟨(R (R Z930 u66 66) u84 84),(R (R Z5086 u78 78) u84 84),(R (R Z930 u66 66) u84 84),(R (R Z930 u66 66) u84 84)⟩,⟨Z1813,(R (R Z6050 u21 21) u85 85),Z1813,Z1813⟩,⟨Z2649,Z7083,Z2649,Z2649⟩,⟨Z3615,(R (R Z7629 u21 21) u85 85),Z3615,Z3615⟩⟩⟩,⟨⟨⟨(R u101 (R u65 Z238 65) 101),Z4080,(R u101 (R u65 Z238 65) 101),(R u101 (R u65 Z238 65) 101)⟩,⟨(R u121 (R u91 Z1284 91) 121),(R (R Z5281 u56 56) u120 120),(R u121 (R u91 Z1284 91) 121),(R u121 (R u91 Z1284 91) 121)⟩,⟨(R u121 Z2109 121),(R (R Z6440 u21 21) u85 85),(R u121 Z2109 121),(R u121 Z2109 121)⟩,⟨(R u121 Z2943 121),(R (R Z7224 u21 21) u85 85),(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨Z560,Z4368,Z560,Z560⟩,⟨Z1489,(R (R Z5495 u56 56) u120 120),Z1489,Z1489⟩,⟨Z2351,Z6928,Z2351,Z2351⟩,⟨Z3181,Z7400,Z3181,Z3181⟩⟩,⟨⟨Z771,Z4662,Z771,Z771⟩,⟨Z1620,(R (R Z5784 u56 56) u120 120),Z1620,Z1620⟩,⟨(R (R Z2487 u104 104) u108 108),Z7022,(R (R Z2487 u104 104) u108 108),(R (R Z2487 u104 104) u108 108)⟩,⟨(R Z3312 u120 120),(R Z7525 u98 98),(R Z3312 u120 120),(R Z3312 u120 120)⟩⟩,⟨⟨(R Z1013 u4 4),(R Z5108 u78 78),(R Z1013 u4 4),(R Z1013 u4 4)⟩,⟨(R u37 Z1873 37),Z6094,(R u37 Z1873 37),(R u37 Z1873 37)⟩,⟨(R (R Z2695 u84 84) u120 120),(R (R Z7104 u21 21) u85 85),(R (R Z2695 u84 84) u120 120),(R (R Z2695 u84 84) u120 120)⟩,⟨Z3689,Z7675,Z3689,Z3689⟩⟩⟩,⟨⟨⟨Z352,(R Z4146 u78 78),Z352,Z352⟩,⟨Z1354,(R Z5334 u84 84),Z1354,Z1354⟩,⟨(R u44 Z2175 44),(R Z6552 u98 98),(R u44 Z2175 44),(R u44 Z2175 44)⟩,⟨(R u121 Z2975 121),Z7263,(R u121 Z2975 121),(R u121 Z2975 121)⟩⟩,⟨⟨Z643,Z4470,Z643,Z643⟩,⟨Z1510,Z5601,Z1510,Z1510⟩,⟨Z2382,(R (R Z6946 u21 21) u85 85),Z2382,Z2382⟩,⟨Z3204,(R (R Z7420 u21 21) u85 85),Z3204,Z3204⟩⟩,⟨⟨(R u8 Z794 8),(R (R Z4720 u56 56) u120 120),(R u8 Z794 8),(R u8 Z794 8)⟩,⟨Z1643,Z5816,Z1643,Z1643⟩,⟨Z2568,Z7038,Z2568,Z2568⟩,⟨Z3384,(R (R Z7573 u21 21) u85 85),Z3384,Z3384⟩⟩,⟨⟨Z1134,(R (R (R Z5134 u56 56) u78 78) u120 120),Z1134,Z1134⟩,⟨(R u101 Z1897 101),Z6156,(R u101 Z1897 101),(R u101 Z1897 101)⟩,⟨(R Z2774 u56 56),(R Z7128 u98 98),(R Z2774 u56 56),(R Z2774 u56 56)⟩,⟨Z3753,Z7704,Z3753,Z3753⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3775,(R Z7737 u98 98),(R u1 Z5 1)⟩,⟨Z1139,(R Z5146 u78 78),Z1139,Z1139⟩,⟨(R u101 Z1903 101),Z6178,(R u101 Z1903 101),(R u101 Z1903 101)⟩,⟨(R Z2779 u56 56),(R Z7135 u98 98),(R Z2779 u56 56),(R Z2779 u56 56)⟩⟩,⟨⟨(R u40 (R u8 Z362 8) 40),(R Z4160 u78 78),(R u40 (R u8 Z362 8) 40),(R u40 (R u8 Z362 8) 40)⟩,⟨(R u27 Z1363 27),(R Z5354 u84 84),(R u27 Z1363 27),(R u27 Z1363 27)⟩,⟨(R Z2217 u108 108),Z6580,(R Z2217 u108 108),(R Z2217 u108 108)⟩,⟨(R u121 Z2980 121),Z7286,(R u121 Z2980 121),(R u121 Z2980 121)⟩⟩,⟨⟨(R Z668 u78 78),(R (R Z4498 u56 56) u120 120),(R Z668 u78 78),(R Z668 u78 78)⟩,⟨Z1515,Z5619,Z1515,Z1515⟩,⟨Z2403,Z6953,Z2403,Z2403⟩,⟨Z3209,Z7429,Z3209,Z3209⟩⟩,⟨⟨Z810,Z4730,Z810,Z810⟩,⟨Z1649,(R (R Z5834 u56 56) u120 120),Z1649,Z1649⟩,⟨Z2582,(R Z7043 u98 98),Z2582,Z2582⟩,⟨Z3417,(R (R (R Z7578 u21 21) u85 85) u98 98),Z3417,Z3417⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3833,Z7788,(R u1 Z41 1)⟩,⟨Z1193,(R Z5172 u78 78),Z1193,Z1193⟩,⟨(R (R Z1957 u98 98) u104 104),Z6294,(R (R Z1957 u98 98) u104 104),(R (R Z1957 u98 98) u104 104)⟩,⟨(R Z2827 u56 56),Z7173,(R Z2827 u56 56),(R Z2827 u56 56)⟩⟩,⟨⟨Z471,(R (R Z4240 u56 56) u120 120),Z471,Z471⟩,⟨(R u91 Z1389 91),(R (R (R Z5408 u56 56) u84 84) u120 120),(R u91 Z1389 91),(R u91 Z1389 91)⟩,⟨(R u44 Z2239 44),Z6896,(R u44 Z2239 44),(R u44 Z2239 44)⟩,⟨Z3096,Z7316,Z3096,Z3096⟩⟩,⟨⟨Z685,Z4562,Z685,Z685⟩,⟨Z1544,(R (R Z5694 u56 56) u120 120),Z1544,Z1544⟩,⟨Z2435,(R Z6972 u98 98),Z2435,Z2435⟩,⟨Z3260,Z7456,Z3260,Z3260⟩⟩,⟨⟨Z894,(R Z5067 u78 78),Z894,Z894⟩,⟨Z1733,(R (R Z5871 u56 56) u120 120),Z1733,Z1733⟩,⟨Z2627,Z7070,Z2627,Z2627⟩,⟨Z3563,(R (R Z7600 u21 21) u85 85),Z3563,Z3563⟩⟩⟩,⟨⟨⟨(R u68 Z176 68),Z3881,(R u68 Z176 68),(R u68 Z176 68)⟩,⟨(R u8 Z1218 8),(R Z5194 u84 84),(R u8 Z1218 8),(R u8 Z1218 8)⟩,⟨(R u101 Z1999 101),(R Z6364 u98 98),(R u101 Z1999 101),(R u101 Z1999 101)⟩,⟨(R u121 Z2932 121),(R (R Z7202 u21 21) u85 85),(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨(R (R Z511 u66 66) u78 78),Z4330,(R (R Z511 u66 66) u78 78),(R (R Z511 u66 66) u78 78)⟩,⟨(R u91 Z1423 91),Z5470,(R u91 Z1423 91),(R u91 Z1423 91)⟩,⟨(R u101 Z2317 101),Z6914,(R u101 Z2317 101),(R u101 Z2317 101)⟩,⟨(R u121 Z3144 121),(R Z7356 u98 98),(R u121 Z3144 121),(R u121 Z3144 121)⟩⟩,⟨⟨Z754,Z4616,Z754,Z754⟩,⟨(R u91 Z1580 91),Z5754,(R u91 Z1580 91),(R u91 Z1580 91)⟩,⟨(R u44 (R u40 Z2453 40) 44),(R Z6996 u98 98),(R u44 (R u40 Z2453 40) 44),(R u44 (R u40 Z2453 40) 44)⟩,⟨Z3291,(R (R Z7497 u21 21) u85 85),Z3291,Z3291⟩⟩,⟨⟨Z936,(R Z5092 u78 78),Z936,Z936⟩,⟨(R u40 Z1819 40),(R Z6062 u98 98),(R u40 Z1819 40),(R u40 Z1819 40)⟩,⟨Z2661,Z7090,Z2661,Z2661⟩,⟨Z3633,(R Z7643 u98 98),Z3633,Z3633⟩⟩⟩,⟨⟨⟨(R (R (R Z295 u66 66) u72 72) u78 78),(R (R Z4108 u56 56) u120 120),(R (R (R Z295 u66 66) u72 72) u78 78),(R (R (R Z295 u66 66) u72 72) u78 78)⟩,⟨Z1324,(R (R Z5307 u56 56) u120 120),Z1324,Z1324⟩,⟨(R u44 Z2132 44),(R Z6454 u98 98),(R u44 Z2132 44),(R u44 Z2132 44)⟩,⟨(R u57 Z2948 57),Z7233,(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨(R u68 Z593 68),Z4424,(R u68 Z593 68),(R u68 Z593 68)⟩,⟨(R Z1499 u85 85),(R (R Z5505 u56 56) u120 120),(R Z1499 u85 85),(R Z1499 u85 85)⟩,⟨Z2358,(R (R Z6933 u21 21) u85 85),Z2358,Z2358⟩,⟨Z3193,Z7407,Z3193,Z3193⟩⟩,⟨⟨Z776,Z4672,Z776,Z776⟩,⟨Z1628,(R (R Z5798 u56 56) u120 120),Z1628,Z1628⟩,⟨(R u121 Z2529 121),Z7027,(R u121 Z2529 121),(R u121 Z2529 121)⟩,⟨Z3326,Z7536,Z3326,Z3326⟩⟩,⟨⟨Z1107,(R Z5115 u78 78),Z1107,Z1107⟩,⟨(R u37 Z1880 37),Z6114,(R u37 Z1880 37),(R u37 Z1880 37)⟩,⟨(R u37 Z2703 37),Z7112,(R u37 Z2703 37),(R u37 Z2703 37)⟩,⟨Z3696,(R Z7688 u98 98),Z3696,Z3696⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3786,(R Z7756 u98 98),(R u65 Z24 65)⟩,⟨(R Z1143 u85 85),(R (R (R Z5153 u56 56) u78 78) u120 120),(R Z1143 u85 85),(R Z1143 u85 85)⟩,⟨(R u40 (R u37 Z1907 37) 40),(R Z6194 u98 98),(R u40 (R u37 Z1907 37) 40),(R u40 (R u37 Z1907 37) 40)⟩,⟨Z2797,Z7142,Z2797,Z2797⟩⟩,⟨⟨(R u40 (R u8 Z369 8) 40),(R (R (R Z4176 u56 56) u78 78) u120 120),(R u40 (R u8 Z369 8) 40),(R u40 (R u8 Z369 8) 40)⟩,⟨(R u27 Z1372 27),(R Z5382 u84 84),(R u27 Z1372 27),(R u27 Z1372 27)⟩,⟨Z2222,Z6676,Z2222,Z2222⟩,⟨(R u57 (R u27 Z3003 27) 57),Z7293,(R u57 (R u27 Z3003 27) 57),(R u57 (R u27 Z3003 27) 57)⟩⟩,⟨⟨Z673,Z4520,Z673,Z673⟩,⟨Z1519,(R (R Z5639 u56 56) u120 120),Z1519,Z1519⟩,⟨Z2414,Z6957,Z2414,Z2414⟩,⟨Z3233,(R Z7434 u98 98),Z3233,Z3233⟩⟩,⟨⟨(R (R Z825 u72 72) u78 78),Z5021,(R (R Z825 u72 72) u78 78),(R (R Z825 u72 72) u78 78)⟩,⟨Z1653,Z5845,Z1653,Z1653⟩,⟨(R Z2590 u98 98),Z7050,(R Z2590 u98 98),(R Z2590 u98 98)⟩,⟨Z3443,(R (R Z7584 u21 21) u85 85),Z3443,Z3443⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3860,Z7795,(R u1 Z45 1)⟩,⟨(R Z1197 u85 85),(R Z5177 u78 78),(R Z1197 u85 85),(R Z1197 u85 85)⟩,⟨(R u40 (R u37 Z1961 37) 40),Z6304,(R u40 (R u37 Z1961 37) 40),(R u40 (R u37 Z1961 37) 40)⟩,⟨Z2845,Z7179,Z2845,Z2845⟩⟩,⟨⟨Z480,(R Z4274 u84 84),Z480,Z480⟩,⟨(R u91 Z1393 91),Z5424,(R u91 Z1393 91),(R u91 Z1393 91)⟩,⟨(R u44 Z2248 44),Z6900,(R u44 Z2248 44),(R u44 Z2248 44)⟩,⟨(R Z3102 u108 108),(R (R (R Z7322 u21 21) u85 85) u98 98),(R Z3102 u108 108),(R Z3102 u108 108)⟩⟩,⟨⟨Z689,Z4584,Z689,Z689⟩,⟨(R Z1550 u78 78),(R (R Z5704 u56 56) u120 120),(R Z1550 u78 78),(R Z1550 u78 78)⟩,⟨Z2439,Z6978,Z2439,Z2439⟩,⟨Z3265,Z7474,Z3265,Z3265⟩⟩,⟨⟨Z906,(R (R Z5073 u78 78) u84 84),Z906,Z906⟩,⟨Z1765,Z6036,Z1765,Z1765⟩,⟨Z2639,Z7076,Z2639,Z2639⟩,⟨Z3572,(R (R Z7619 u21 21) u85 85),Z3572,Z3572⟩⟩⟩,⟨⟨⟨(R (R u68 (R Z191 u66 66) 68) u84 84),Z3891,(R (R u68 (R Z191 u66 66) 68) u84 84),(R (R u68 (R Z191 u66 66) 68) u84 84)⟩,⟨(R (R Z1249 u84 84) u120 120),Z5214,(R (R Z1249 u84 84) u120 120),(R (R Z1249 u84 84) u120 120)⟩,⟨(R (R u40 Z2032 40) u56 56),(R (R (R Z6410 u21 21) u85 85) u98 98),(R (R u40 Z2032 40) u56 56),(R (R u40 Z2032 40) u56 56)⟩,⟨(R u121 Z2936 121),Z7210,(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩,⟨⟨(R u91 Z544 91),Z4342,(R u91 Z544 91),(R u91 Z544 91)⟩,⟨(R u91 Z1430 91),Z5479,(R u91 Z1430 91),(R u91 Z1430 91)⟩,⟨Z2332,Z6918,Z2332,Z2332⟩,⟨Z3158,Z7384,Z3158,Z3158⟩⟩,⟨⟨Z759,(R (R Z4636 u56 56) u120 120),Z759,Z759⟩,⟨(R u91 Z1590 91),Z5759,(R u91 Z1590 91),(R u91 Z1590 91)⟩,⟨Z2465,(R Z7000 u98 98),Z2465,Z2465⟩,⟨Z3297,(R Z7502 u98 98),Z3297,Z3297⟩⟩,⟨⟨(R u91 Z977 91),(R (R (R Z5098 u56 56) u78 78) u120 120),(R u91 Z977 91),(R u91 Z977 91)⟩,⟨(R u40 Z1824 40),Z6078,(R u40 Z1824 40),(R u40 Z1824 40)⟩,⟨(R Z2668 u56 56),(R (R Z7095 u21 21) u85 85),(R Z2668 u56 56),(R Z2668 u56 56)⟩,⟨Z3641,(R Z7649 u98 98),Z3641,Z3641⟩⟩⟩,⟨⟨⟨Z326,(R Z4124 u78 78),Z326,Z326⟩,⟨Z1344,(R Z5320 u84 84),Z1344,Z1344⟩,⟨(R (R Z2164 u98 98) u108 108),(R Z6496 u98 98),(R (R Z2164 u98 98) u108 108),(R (R Z2164 u98 98) u108 108)⟩,⟨(R u57 Z2952 57),Z7242,(R u57 Z2952 57),(R u57 Z2952 57)⟩⟩,⟨⟨(R u68 Z605 68),Z4444,(R u68 Z605 68),(R u68 Z605 68)⟩,⟨Z1503,Z5557,Z1503,Z1503⟩,⟨Z2369,Z6937,Z2369,Z2369⟩,⟨Z3197,(R (R Z7411 u21 21) u85 85),Z3197,Z3197⟩⟩,⟨⟨Z784,(R (R Z4694 u56 56) u120 120),Z784,Z784⟩,⟨Z1632,(R (R Z5803 u56 56) u120 120),Z1632,Z1632⟩,⟨Z2554,Z7031,Z2554,Z2554⟩,⟨Z3372,Z7556,Z3372,Z3372⟩⟩,⟨⟨Z1111,(R (R (R Z5123 u56 56) u78 78) u120 120),Z1111,Z1111⟩,⟨(R u101 Z1890 101),Z6122,(R u101 Z1890 101),(R u101 Z1890 101)⟩,⟨(R u101 Z2732 101),Z7116,(R u101 Z2732 101),(R u101 Z2732 101)⟩,⟨Z3742,(R Z7695 u98 98),Z3742,Z3742⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3813,(R Z7764 u98 98),(R u65 Z28 65)⟩,⟨Z1147,(R Z5159 u78 78),Z1147,Z1147⟩,⟨(R u37 Z1911 37),Z6224,(R u37 Z1911 37),(R u37 Z1911 37)⟩,⟨(R Z2801 u120 120),Z7160,(R Z2801 u120 120),(R Z2801 u120 120)⟩⟩,⟨⟨(R u65 Z434 65),(R Z4184 u78 78),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R u91 Z1380 91),(R Z5388 u84 84),(R u91 Z1380 91),(R u91 Z1380 91)⟩,⟨(R u44 Z2229 44),Z6886,(R u44 Z2229 44),(R u44 Z2229 44)⟩,⟨(R u121 (R u91 Z3029 91) 121),(R Z7297 u98 98),(R u121 (R u91 Z3029 91) 121),(R u121 (R u91 Z3029 91) 121)⟩⟩,⟨⟨Z677,(R (R Z4538 u56 56) u120 120),Z677,Z677⟩,⟨Z1528,Z5656,Z1528,Z1528⟩,⟨Z2421,(R (R (R Z6961 u21 21) u85 85) u98 98),Z2421,Z2421⟩,⟨Z3246,Z7440,Z3246,Z3246⟩⟩,⟨⟨(R (R Z829 u72 72) u78 78),Z5033,(R (R Z829 u72 72) u78 78),(R (R Z829 u72 72) u78 78)⟩,⟨Z1657,Z5850,Z1657,Z1657⟩,⟨Z2594,Z7056,Z2594,Z2594⟩,⟨Z3449,(R (R (R Z7588 u21 21) u85 85) u98 98),Z3449,Z3449⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),Z3866,Z7839,(R u68 (R u65 Z116 65) 68)⟩,⟨Z1202,(R Z5182 u78 78),Z1202,Z1202⟩,⟨(R u37 Z1971 37),Z6316,(R u37 Z1971 37),(R u37 Z1971 37)⟩,⟨(R Z2855 u120 120),Z7188,(R Z2855 u120 120),(R Z2855 u120 120)⟩⟩,⟨⟨Z485,(R Z4292 u84 84),Z485,Z485⟩,⟨(R u27 Z1397 27),Z5431,(R u27 Z1397 27),(R u27 Z1397 27)⟩,⟨(R u37 Z2285 37),(R (R Z6904 u21 21) u85 85),(R u37 Z2285 37),(R u37 Z2285 37)⟩,⟨(R u57 Z3112 57),(R Z7333 u98 98),(R u57 Z3112 57),(R u57 Z3112 57)⟩⟩,⟨⟨Z724,Z4596,Z724,Z724⟩,⟨(R u27 Z1554 27),Z5723,(R u27 Z1554 27),(R u27 Z1554 27)⟩,⟨(R u40 Z2444 40),(R Z6982 u98 98),(R u40 Z2444 40),(R u40 Z2444 40)⟩,⟨Z3271,Z7481,Z3271,Z3271⟩⟩,⟨⟨Z916,(R (R Z5081 u78 78) u84 84),Z916,Z916⟩,⟨Z1797,Z6044,Z1797,Z1797⟩,⟨Z2645,Z7080,Z2645,Z2645⟩,⟨Z3603,(R (R Z7623 u21 21) u85 85),Z3603,Z3603⟩⟩⟩,⟨⟨⟨(R u37 (R u1 Z212 1) 37),Z4054,(R u37 (R u1 Z212 1) 37),(R u37 (R u1 Z212 1) 37)⟩,⟨(R (R (R Z1253 u72 72) u84 84) u120 120),Z5251,(R (R (R Z1253 u72 72) u84 84) u120 120),(R (R (R Z1253 u72 72) u84 84) u120 120)⟩,⟨(R u121 Z2100 121),(R (R Z6430 u21 21) u85 85),(R u121 Z2100 121),(R u121 Z2100 121)⟩,⟨(R u121 Z2940 121),(R (R Z7216 u21 21) u85 85),(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨(R u91 Z554 91),(R (R Z4356 u56 56) u120 120),(R u91 Z554 91),(R u91 Z554 91)⟩,⟨(R Z1473 u21 21),(R (R Z5490 u56 56) u120 120),(R Z1473 u21 21),(R Z1473 u21 21)⟩,⟨Z2345,(R Z6922 u98 98),Z2345,Z2345⟩,⟨Z3174,Z7396,Z3174,Z3174⟩⟩,⟨⟨Z765,Z4648,Z765,Z765⟩,⟨(R u91 Z1597 91),(R (R Z5775 u56 56) u120 120),(R u91 Z1597 91),(R u91 Z1597 91)⟩,⟨(R (R Z2483 u104 104) u108 108),Z7006,(R (R Z2483 u104 104) u108 108),(R (R Z2483 u104 104) u108 108)⟩,⟨Z3306,Z7509,Z3306,Z3306⟩⟩,⟨⟨(R Z985 u84 84),(R Z5103 u78 78),(R Z985 u84 84),(R Z985 u84 84)⟩,⟨(R u44 (R u40 Z1835 40) 44),Z6088,(R u44 (R u40 Z1835 40) 44),(R u44 (R u40 Z1835 40) 44)⟩,⟨Z2676,(R (R Z7101 u21 21) u85 85),Z2676,Z2676⟩,⟨Z3647,Z7656,Z3647,Z3647⟩⟩⟩,⟨⟨⟨(R Z348 u72 72),(R Z4132 u78 78),(R Z348 u72 72),(R Z348 u72 72)⟩,⟨Z1351,(R Z5328 u84 84),Z1351,Z1351⟩,⟨(R Z2168 u98 98),(R Z6534 u98 98),(R Z2168 u98 98),(R Z2168 u98 98)⟩,⟨(R u57 Z2956 57),(R Z7252 u98 98),(R u57 Z2956 57),(R u57 Z2956 57)⟩⟩,⟨⟨Z621,Z4460,Z621,Z621⟩,⟨Z1507,Z5587,Z1507,Z1507⟩,⟨(R Z2379 u78 78),Z6943,(R Z2379 u78 78),(R Z2379 u78 78)⟩,⟨Z3201,(R (R Z7417 u21 21) u85 85),Z3201,Z3201⟩⟩,⟨⟨Z789,(R (R Z4714 u56 56) u120 120),Z789,Z789⟩,⟨Z1640,(R (R Z5812 u56 56) u120 120),Z1640,Z1640⟩,⟨Z2563,Z7035,Z2563,Z2563⟩,⟨Z3378,(R (R (R Z7568 u21 21) u85 85) u98 98),Z3378,Z3378⟩⟩,⟨⟨Z1115,(R Z5129 u78 78),Z1115,Z1115⟩,⟨(R u101 Z1894 101),(R Z6130 u98 98),(R u101 Z1894 101),(R u101 Z1894 101)⟩,⟨Z2753,Z7123,Z2753,Z2753⟩,⟨Z3747,Z7701,Z3747,Z3747⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3822,Z7783,(R u65 Z32 65)⟩,⟨Z1181,(R Z5164 u78 78),Z1181,Z1181⟩,⟨(R u37 Z1915 37),Z6252,(R u37 Z1915 37),(R u37 Z1915 37)⟩,⟨(R Z2805 u120 120),Z7165,(R Z2805 u120 120),(R Z2805 u120 120)⟩⟩,⟨⟨(R u65 Z447 65),Z4212,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R u91 Z1384 91),(R (R (R Z5399 u56 56) u84 84) u120 120),(R u91 Z1384 91),(R u91 Z1384 91)⟩,⟨(R u44 Z2235 44),Z6890,(R u44 Z2235 44),(R u44 Z2235 44)⟩,⟨Z3052,Z7304,Z3052,Z3052⟩⟩,⟨⟨Z681,Z4546,Z681,Z681⟩,⟨Z1535,(R (R Z5676 u56 56) u120 120),Z1535,Z1535⟩,⟨Z2431,(R (R Z6967 u21 21) u85 85),Z2431,Z2431⟩,⟨Z3253,(R Z7449 u98 98),Z3253,Z3253⟩⟩,⟨⟨(R u65 Z866 65),(R Z5063 u78 78),(R u65 Z866 65),(R u65 Z866 65)⟩,⟨(R u101 (R u65 Z1698 65) 101),(R (R Z5863 u56 56) u120 120),(R u101 (R u65 Z1698 65) 101),(R u101 (R u65 Z1698 65) 101)⟩,⟨Z2620,Z7062,Z2620,Z2620⟩,⟨Z3512,(R (R (R Z7594 u21 21) u85 85) u98 98),Z3512,Z3512⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3875,Z7847,(R u65 Z126 65)⟩,⟨(R u8 Z1209 8),(R (R (R Z5189 u56 56) u78 78) u120 120),(R u8 Z1209 8),(R u8 Z1209 8)⟩,⟨(R u101 Z1995 101),Z6336,(R u101 Z1995 101),(R u101 Z1995 101)⟩,⟨(R u57 Z2916 57),Z7193,(R u57 Z2916 57),(R u57 Z2916 57)⟩⟩,⟨⟨(R (R Z506 u66 66) u78 78),Z4320,(R (R Z506 u66 66) u78 78),(R (R Z506 u66 66) u78 78)⟩,⟨(R u27 Z1401 27),(R (R Z5460 u56 56) u120 120),(R u27 Z1401 27),(R u27 Z1401 27)⟩,⟨(R u101 Z2310 101),Z6908,(R u101 Z2310 101),(R u101 Z2310 101)⟩,⟨(R u121 Z3137 121),(R Z7343 u98 98),(R u121 Z3137 121),(R u121 Z3137 121)⟩⟩,⟨⟨Z739,(R (R Z4608 u56 56) u120 120),Z739,Z739⟩,⟨(R u27 Z1564 27),Z5741,(R u27 Z1564 27),(R u27 Z1564 27)⟩,⟨(R u40 Z2449 40),Z6989,(R u40 Z2449 40),(R u40 Z2449 40)⟩,⟨Z3280,(R (R Z7490 u21 21) u85 85),Z3280,Z3280⟩⟩,⟨⟨(R (R Z932 u66 66) u84 84),(R Z5088 u78 78),(R (R Z932 u66 66) u84 84),(R (R Z932 u66 66) u84 84)⟩,⟨Z1814,(R (R Z6052 u21 21) u85 85),Z1814,Z1814⟩,⟨Z2651,Z7084,Z2651,Z2651⟩,⟨Z3616,(R (R Z7630 u21 21) u85 85),Z3616,Z3616⟩⟩⟩,⟨⟨⟨Z247,Z4088,Z247,Z247⟩,⟨(R u121 (R u91 Z1293 91) 121),Z5282,(R u121 (R u91 Z1293 91) 121),(R u121 (R u91 Z1293 91) 121)⟩,⟨Z2112,(R (R Z6442 u21 21) u85 85),Z2112,Z2112⟩,⟨(R u121 Z2944 121),(R (R Z7225 u21 21) u85 85),(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨Z565,Z4396,Z565,Z565⟩,⟨(R Z1494 u85 85),Z5496,(R Z1494 u85 85),(R Z1494 u85 85)⟩,⟨Z2353,Z6929,Z2353,Z2353⟩,⟨Z3186,(R Z7401 u98 98),Z3186,Z3186⟩⟩,⟨⟨Z772,Z4664,Z772,Z772⟩,⟨Z1621,(R (R Z5785 u56 56) u120 120),Z1621,Z1621⟩,⟨(R u57 Z2490 57),Z7023,(R u57 Z2490 57),(R u57 Z2490 57)⟩,⟨Z3313,(R Z7528 u98 98),Z3313,Z3313⟩⟩,⟨⟨(R Z1014 u4 4),(R Z5109 u78 78),(R Z1014 u4 4),(R Z1014 u4 4)⟩,⟨(R u37 Z1875 37),Z6096,(R u37 Z1875 37),(R u37 Z1875 37)⟩,⟨(R (R Z2696 u84 84) u120 120),(R (R Z7105 u21 21) u85 85),(R (R Z2696 u84 84) u120 120),(R (R Z2696 u84 84) u120 120)⟩,⟨Z3690,Z7676,Z3690,Z3690⟩⟩⟩,⟨⟨⟨(R u8 Z355 8),(R Z4148 u78 78),(R u8 Z355 8),(R u8 Z355 8)⟩,⟨Z1355,(R (R (R Z5336 u56 56) u84 84) u120 120),Z1355,Z1355⟩,⟨(R u44 Z2179 44),(R Z6558 u98 98),(R u44 Z2179 44),(R u44 Z2179 44)⟩,⟨(R u121 Z2976 121),Z7278,(R u121 Z2976 121),(R u121 Z2976 121)⟩⟩,⟨⟨Z656,Z4472,Z656,Z656⟩,⟨Z1511,Z5602,Z1511,Z1511⟩,⟨Z2388,Z6947,Z2388,Z2388⟩,⟨Z3205,(R (R Z7421 u21 21) u85 85),Z3205,Z3205⟩⟩,⟨⟨(R u8 Z795 8),Z4722,(R u8 Z795 8),(R u8 Z795 8)⟩,⟨Z1644,(R (R Z5819 u56 56) u120 120),Z1644,Z1644⟩,⟨Z2571,Z7039,Z2571,Z2571⟩,⟨Z3390,(R (R Z7574 u21 21) u85 85),Z3390,Z3390⟩⟩,⟨⟨Z1135,(R Z5135 u78 78),Z1135,Z1135⟩,⟨(R u101 Z1898 101),Z6158,(R u101 Z1898 101),(R u101 Z1898 101)⟩,⟨(R Z2775 u56 56),(R Z7131 u98 98),(R Z2775 u56 56),(R Z2775 u56 56)⟩,⟨Z3754,Z7719,Z3754,Z3754⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3780,(R Z7740 u98 98),(R u1 Z8 1)⟩,⟨Z1140,(R Z5148 u78 78),Z1140,Z1140⟩,⟨(R u101 Z1904 101),Z6180,(R u101 Z1904 101),(R u101 Z1904 101)⟩,⟨Z2784,(R Z7136 u98 98),Z2784,Z2784⟩⟩,⟨⟨(R u40 (R u8 Z363 8) 40),(R Z4162 u78 78),(R u40 (R u8 Z363 8) 40),(R u40 (R u8 Z363 8) 40)⟩,⟨(R u27 Z1364 27),(R (R (R Z5359 u56 56) u84 84) u120 120),(R u27 Z1364 27),(R u27 Z1364 27)⟩,⟨(R Z2219 u108 108),Z6590,(R Z2219 u108 108),(R Z2219 u108 108)⟩,⟨(R u121 Z2981 121),Z7287,(R u121 Z2981 121),(R u121 Z2981 121)⟩⟩,⟨⟨(R Z669 u78 78),(R (R Z4500 u56 56) u120 120),(R Z669 u78 78),(R Z669 u78 78)⟩,⟨Z1516,(R (R Z5621 u56 56) u120 120),Z1516,Z1516⟩,⟨Z2404,Z6954,Z2404,Z2404⟩,⟨Z3210,Z7430,Z3210,Z3210⟩⟩,⟨⟨Z813,Z4732,Z813,Z813⟩,⟨Z1650,(R (R Z5839 u56 56) u120 120),Z1650,Z1650⟩,⟨Z2585,Z7044,Z2585,Z2585⟩,⟨Z3433,(R (R Z7579 u21 21) u85 85),Z3433,Z3433⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3854,Z7789,(R u1 Z42 1)⟩,⟨Z1194,(R (R (R Z5174 u56 56) u78 78) u120 120),Z1194,Z1194⟩,⟨Z1958,Z6296,Z1958,Z1958⟩,⟨(R Z2829 u56 56),Z7176,(R Z2829 u56 56),(R Z2829 u56 56)⟩⟩,⟨⟨Z472,Z4252,Z472,Z472⟩,⟨(R u91 Z1390 91),(R (R (R Z5412 u56 56) u84 84) u120 120),(R u91 Z1390 91),(R u91 Z1390 91)⟩,⟨(R u44 Z2240 44),Z6897,(R u44 Z2240 44),(R u44 Z2240 44)⟩,⟨(R Z3099 u108 108),Z7317,(R Z3099 u108 108),(R Z3099 u108 108)⟩⟩,⟨⟨Z686,(R (R Z4574 u56 56) u120 120),Z686,Z686⟩,⟨(R Z1547 u78 78),(R (R Z5698 u56 56) u120 120),(R Z1547 u78 78),(R Z1547 u78 78)⟩,⟨(R u44 Z2436 44),Z6973,(R u44 Z2436 44),(R u44 Z2436 44)⟩,⟨Z3262,Z7458,Z3262,Z3262⟩⟩,⟨⟨Z896,(R (R (R Z5069 u56 56) u78 78) u120 120),Z896,Z896⟩,⟨Z1734,Z6030,Z1734,Z1734⟩,⟨Z2630,Z7071,Z2630,Z2630⟩,⟨Z3564,(R (R Z7602 u21 21) u85 85),Z3564,Z3564⟩⟩⟩,⟨⟨⟨(R (R (R u68 (R Z188 u66 66) 68) u72 72) u84 84),Z3883,(R (R (R u68 (R Z188 u66 66) 68) u72 72) u84 84),(R (R (R u68 (R Z188 u66 66) 68) u72 72) u84 84)⟩,⟨(R Z1223 u56 56),(R Z5199 u84 84),(R Z1223 u56 56),(R Z1223 u56 56)⟩,⟨(R u101 Z2000 101),Z6380,(R u101 Z2000 101),(R u101 Z2000 101)⟩,⟨(R u121 Z2933 121),Z7203,(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨(R u27 Z518 27),Z4334,(R u27 Z518 27),(R u27 Z518 27)⟩,⟨(R u91 Z1424 91),Z5474,(R u91 Z1424 91),(R u91 Z1424 91)⟩,⟨(R u101 Z2320 101),Z6915,(R u101 Z2320 101),(R u101 Z2320 101)⟩,⟨(R u121 Z3149 121),(R Z7358 u98 98),(R u121 Z3149 121),(R u121 Z3149 121)⟩⟩,⟨⟨Z755,Z4620,Z755,Z755⟩,⟨(R u91 Z1584 91),Z5755,(R u91 Z1584 91),(R u91 Z1584 91)⟩,⟨(R u44 Z2454 44),(R Z6997 u98 98),(R u44 Z2454 44),(R u44 Z2454 44)⟩,⟨Z3293,(R (R Z7498 u21 21) u85 85),Z3293,Z3293⟩⟩,⟨⟨(R u27 Z941 27),(R Z5093 u78 78),(R u27 Z941 27),(R u27 Z941 27)⟩,⟨(R u44 Z1820 44),(R Z6064 u98 98),(R u44 Z1820 44),(R u44 Z1820 44)⟩,⟨Z2662,Z7091,Z2662,Z2662⟩,⟨Z3635,(R Z7646 u98 98),Z3635,Z3635⟩⟩⟩,⟨⟨⟨(R (R Z296 u66 66) u72 72),Z4112,(R (R Z296 u66 66) u72 72),(R (R Z296 u66 66) u72 72)⟩,⟨Z1329,(R (R Z5308 u56 56) u120 120),Z1329,Z1329⟩,⟨Z2135,(R Z6456 u98 98),Z2135,Z2135⟩,⟨(R u57 Z2949 57),Z7234,(R u57 Z2949 57),(R u57 Z2949 57)⟩⟩,⟨⟨(R u68 Z596 68),Z4428,(R u68 Z596 68),(R u68 Z596 68)⟩,⟨Z1500,Z5507,Z1500,Z1500⟩,⟨Z2361,Z6934,Z2361,Z2361⟩,⟨Z3194,Z7408,Z3194,Z3194⟩⟩,⟨⟨Z777,(R (R Z4678 u56 56) u120 120),Z777,Z777⟩,⟨Z1629,Z5799,Z1629,Z1629⟩,⟨Z2537,Z7028,Z2537,Z2537⟩,⟨Z3337,Z7552,Z3337,Z3337⟩⟩,⟨⟨Z1108,(R Z5116 u78 78),Z1108,Z1108⟩,⟨(R u37 Z1885 37),Z6116,(R u37 Z1885 37),(R u37 Z1885 37)⟩,⟨(R u37 Z2706 37),Z7113,(R u37 Z2706 37),(R u37 Z2706 37)⟩,⟨Z3726,(R Z7691 u98 98),Z3726,Z3726⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3799,(R Z7758 u98 98),(R u65 Z25 65)⟩,⟨(R Z1144 u85 85),(R Z5154 u78 78),(R Z1144 u85 85),(R Z1144 u85 85)⟩,⟨(R u40 (R u37 Z1908 37) 40),(R Z6196 u98 98),(R u40 (R u37 Z1908 37) 40),(R u40 (R u37 Z1908 37) 40)⟩,⟨Z2798,Z7143,Z2798,Z2798⟩⟩,⟨⟨(R u40 (R u8 Z373 8) 40),(R Z4178 u78 78),(R u40 (R u8 Z373 8) 40),(R u40 (R u8 Z373 8) 40)⟩,⟨(R u27 Z1377 27),(R Z5383 u84 84),(R u27 Z1377 27),(R u27 Z1377 27)⟩,⟨(R u44 Z2224 44),Z6708,(R u44 Z2224 44),(R u44 Z2224 44)⟩,⟨(R u57 (R u27 Z3012 27) 57),(R (R Z7294 u21 21) u85 85),(R u57 (R u27 Z3012 27) 57),(R u57 (R u27 Z3012 27) 57)⟩⟩,⟨⟨Z674,Z4524,Z674,Z674⟩,⟨Z1520,Z5641,Z1520,Z1520⟩,⟨Z2415,Z6958,Z2415,Z2415⟩,⟨Z3234,Z7435,Z3234,Z3234⟩⟩,⟨⟨(R Z826 u78 78),Z5022,(R Z826 u78 78),(R Z826 u78 78)⟩,⟨Z1654,(R (R Z5847 u56 56) u120 120),Z1654,Z1654⟩,⟨(R Z2591 u98 98),Z7052,(R Z2591 u98 98),(R Z2591 u98 98)⟩,⟨Z3445,(R (R Z7585 u21 21) u85 85),Z3445,Z3445⟩⟩⟩,⟨⟨⟨Z88,Z3861,Z7834,Z88⟩,⟨(R Z1198 u85 85),(R (R (R Z5179 u56 56) u78 78) u120 120),(R Z1198 u85 85),(R Z1198 u85 85)⟩,⟨(R u40 (R u37 Z1962 37) 40),Z6306,(R u40 (R u37 Z1962 37) 40),(R u40 (R u37 Z1962 37) 40)⟩,⟨Z2850,Z7182,Z2850,Z2850⟩⟩,⟨⟨Z481,(R Z4278 u84 84),Z481,Z481⟩,⟨Z1394,(R (R Z5427 u56 56) u120 120),Z1394,Z1394⟩,⟨(R u44 Z2249 44),Z6901,(R u44 Z2249 44),(R u44 Z2249 44)⟩,⟨(R Z3103 u108 108),(R (R Z7327 u21 21) u85 85),(R Z3103 u108 108),(R Z3103 u108 108)⟩⟩,⟨⟨Z690,Z4592,Z690,Z690⟩,⟨(R Z1551 u78 78),(R (R Z5713 u56 56) u120 120),(R Z1551 u78 78),(R Z1551 u78 78)⟩,⟨(R u44 (R u40 Z2440 40) 44),Z6979,(R u44 (R u40 Z2440 40) 44),(R u44 (R u40 Z2440 40) 44)⟩,⟨Z3267,Z7475,Z3267,Z3267⟩⟩,⟨⟨Z908,(R (R Z5074 u78 78) u84 84),Z908,Z908⟩,⟨Z1786,Z6038,Z1786,Z1786⟩,⟨Z2641,Z7077,Z2641,Z2641⟩,⟨Z3589,(R (R Z7620 u21 21) u85 85),Z3589,Z3589⟩⟩⟩,⟨⟨⟨(R (R (R u68 (R Z193 u66 66) 68) u72 72) u84 84),Z3942,(R (R (R u68 (R Z193 u66 66) 68) u72 72) u84 84),(R (R (R u68 (R Z193 u66 66) 68) u72 72) u84 84)⟩,⟨(R (R (R Z1250 u72 72) u84 84) u120 120),Z5215,(R (R (R Z1250 u72 72) u84 84) u120 120),(R (R (R Z1250 u72 72) u84 84) u120 120)⟩,⟨(R u57 Z2067 57),(R (R (R Z6412 u21 21) u85 85) u98 98),(R u57 Z2067 57),(R u57 Z2067 57)⟩,⟨(R u121 Z2937 121),Z7212,(R u121 Z2937 121),(R u121 Z2937 121)⟩⟩,⟨⟨(R u91 Z546 91),Z4344,(R u91 Z546 91),(R u91 Z546 91)⟩,⟨(R Z1446 u84 84),Z5481,(R Z1446 u84 84),(R Z1446 u84 84)⟩,⟨Z2336,(R (R Z6919 u21 21) u85 85),Z2336,Z2336⟩,⟨Z3160,Z7385,Z3160,Z3160⟩⟩,⟨⟨Z760,Z4638,Z760,Z760⟩,⟨(R u91 Z1591 91),Z5765,(R u91 Z1591 91),(R u91 Z1591 91)⟩,⟨Z2471,Z7003,Z2471,Z2471⟩,⟨Z3300,Z7503,Z3300,Z3300⟩⟩,⟨⟨(R u91 Z979 91),(R Z5099 u78 78),(R u91 Z979 91),(R u91 Z979 91)⟩,⟨(R u44 Z1826 44),Z6080,(R u44 Z1826 44),(R u44 Z1826 44)⟩,⟨(R Z2670 u56 56),(R (R Z7096 u21 21) u85 85),(R Z2670 u56 56),(R Z2670 u56 56)⟩,⟨Z3642,(R Z7650 u98 98),Z3642,Z3642⟩⟩⟩,⟨⟨⟨Z345,(R (R Z4126 u78 78) u84 84),Z345,Z345⟩,⟨Z1345,(R (R (R Z5323 u56 56) u84 84) u120 120),Z1345,Z1345⟩,⟨(R (R Z2165 u98 98) u108 108),Z6500,(R (R Z2165 u98 98) u108 108),(R (R Z2165 u98 98) u108 108)⟩,⟨(R u57 Z2953 57),Z7244,(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨(R u68 Z608 68),Z4448,(R u68 Z608 68),(R u68 Z608 68)⟩,⟨Z1504,(R (R Z5568 u56 56) u120 120),Z1504,Z1504⟩,⟨Z2376,Z6940,Z2376,Z2376⟩,⟨Z3198,(R (R Z7412 u21 21) u85 85),Z3198,Z3198⟩⟩,⟨⟨(R u8 Z786 8),(R (R Z4696 u56 56) u120 120),(R u8 Z786 8),(R u8 Z786 8)⟩,⟨Z1634,Z5805,Z1634,Z1634⟩,⟨Z2557,Z7032,Z2557,Z2557⟩,⟨Z3373,Z7558,Z3373,Z3373⟩⟩,⟨⟨Z1112,(R Z5125 u78 78),Z1112,Z1112⟩,⟨(R u101 Z1891 101),Z6124,(R u101 Z1891 101),(R u101 Z1891 101)⟩,⟨(R u101 Z2734 101),(R Z7118 u98 98),(R u101 Z2734 101),(R u101 Z2734 101)⟩,⟨Z3743,(R Z7696 u98 98),Z3743,Z3743⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3814,(R Z7765 u98 98),(R u65 Z29 65)⟩,⟨Z1148,(R (R (R Z5161 u56 56) u78 78) u120 120),Z1148,Z1148⟩,⟨(R u37 Z1912 37),Z6234,(R u37 Z1912 37),(R u37 Z1912 37)⟩,⟨(R Z2802 u120 120),Z7162,(R Z2802 u120 120),(R Z2802 u120 120)⟩⟩,⟨⟨(R u65 Z437 65),(R Z4188 u78 78),(R u65 Z437 65),(R u65 Z437 65)⟩,⟨(R u91 Z1381 91),(R Z5390 u84 84),(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨(R u44 Z2230 44),Z6887,(R u44 Z2230 44),(R u44 Z2230 44)⟩,⟨(R u121 (R u91 Z3038 91) 121),Z7298,(R u121 (R u91 Z3038 91) 121),(R u121 (R u91 Z3038 91) 121)⟩⟩,⟨⟨Z678,(R (R Z4540 u56 56) u120 120),Z678,Z678⟩,⟨Z1530,(R (R Z5659 u56 56) u120 120),Z1530,Z1530⟩,⟨Z2427,(R (R Z6962 u21 21) u85 85),Z2427,Z2427⟩,⟨Z3247,Z7442,Z3247,Z3247⟩⟩,⟨⟨Z830,Z5039,Z830,Z830⟩,⟨Z1658,Z5851,Z1658,Z1658⟩,⟨Z2600,Z7057,Z2600,Z2600⟩,⟨Z3452,(R (R (R Z7591 u21 21) u85 85) u98 98),Z3452,Z3452⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),Z3868,Z7840,(R u68 (R u65 Z117 65) 68)⟩,⟨(R u8 Z1204 8),(R (R (R Z5183 u56 56) u78 78) u120 120),(R u8 Z1204 8),(R u8 Z1204 8)⟩,⟨(R u37 Z1972 37),Z6326,(R u37 Z1972 37),(R u37 Z1972 37)⟩,⟨(R Z2856 u120 120),(R (R Z7189 u21 21) u85 85),(R Z2856 u120 120),(R Z2856 u120 120)⟩⟩,⟨⟨Z488,(R (R (R Z4298 u56 56) u84 84) u120 120),Z488,Z488⟩,⟨(R u27 Z1398 27),Z5432,(R u27 Z1398 27),(R u27 Z1398 27)⟩,⟨(R u37 Z2291 37),Z6905,(R u37 Z2291 37),(R u37 Z2291 37)⟩,⟨(R u57 Z3118 57),Z7334,(R u57 Z3118 57),(R u57 Z3118 57)⟩⟩,⟨⟨Z726,Z4597,Z726,Z726⟩,⟨(R u27 Z1558 27),(R (R Z5734 u56 56) u120 120),(R u27 Z1558 27),(R u27 Z1558 27)⟩,⟨(R u44 (R u40 Z2446 40) 44),Z6983,(R u44 (R u40 Z2446 40) 44),(R u44 (R u40 Z2446 40) 44)⟩,⟨Z3274,Z7482,Z3274,Z3274⟩⟩,⟨⟨Z918,(R (R Z5082 u78 78) u84 84),Z918,Z918⟩,⟨Z1799,Z6046,Z1799,Z1799⟩,⟨Z2646,Z7081,Z2646,Z2646⟩,⟨Z3613,(R (R Z7624 u21 21) u85 85),Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R u101 (R u65 Z227 65) 101),Z4072,(R u101 (R u65 Z227 65) 101),(R u101 (R u65 Z227 65) 101)⟩,⟨(R u57 (R u27 Z1258 27) 57),Z5278,(R u57 (R u27 Z1258 27) 57),(R u57 (R u27 Z1258 27) 57)⟩,⟨(R u121 Z2102 121),(R (R Z6432 u21 21) u85 85),(R u121 Z2102 121),(R u121 Z2102 121)⟩,⟨(R u121 Z2941 121),(R (R (R Z7217 u21 21) u85 85) u98 98),(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩,⟨⟨(R u91 Z555 91),Z4358,(R u91 Z555 91),(R u91 Z555 91)⟩,⟨Z1477,Z5492,Z1477,Z1477⟩,⟨Z2348,Z6926,Z2348,Z2348⟩,⟨Z3178,(R (R Z7398 u21 21) u85 85),Z3178,Z3178⟩⟩,⟨⟨Z768,(R (R Z4658 u56 56) u120 120),Z768,Z768⟩,⟨(R u91 Z1598 91),(R (R Z5779 u56 56) u120 120),(R u91 Z1598 91),(R u91 Z1598 91)⟩,⟨(R Z2485 u104 104),Z7007,(R Z2485 u104 104),(R Z2485 u104 104)⟩,⟨Z3309,Z7510,Z3309,Z3309⟩⟩,⟨⟨Z1002,(R Z5105 u78 78),Z1002,Z1002⟩,⟨(R u68 Z1854 68),Z6090,(R u68 Z1854 68),(R u68 Z1854 68)⟩,⟨Z2681,(R (R Z7102 u21 21) u85 85),Z2681,Z2681⟩,⟨Z3661,Z7673,Z3661,Z3661⟩⟩⟩,⟨⟨⟨(R Z349 u72 72),(R Z4142 u78 78),(R Z349 u72 72),(R Z349 u72 72)⟩,⟨Z1352,(R Z5331 u84 84),Z1352,Z1352⟩,⟨(R (R Z2169 u98 98) u108 108),(R Z6548 u98 98),(R (R Z2169 u98 98) u108 108),(R (R Z2169 u98 98) u108 108)⟩,⟨(R u121 Z2973 121),(R Z7253 u98 98),(R u121 Z2973 121),(R u121 Z2973 121)⟩⟩,⟨⟨Z622,Z4464,Z622,Z622⟩,⟨Z1508,Z5591,Z1508,Z1508⟩,⟨(R Z2380 u78 78),Z6944,(R Z2380 u78 78),(R Z2380 u78 78)⟩,⟨Z3202,(R (R Z7418 u21 21) u85 85),Z3202,Z3202⟩⟩,⟨⟨(R u8 Z791 8),(R (R Z4716 u56 56) u120 120),(R u8 Z791 8),(R u8 Z791 8)⟩,⟨Z1641,(R (R Z5813 u56 56) u120 120),Z1641,Z1641⟩,⟨Z2564,Z7036,Z2564,Z2564⟩,⟨Z3380,(R (R Z7569 u21 21) u85 85),Z3380,Z3380⟩⟩,⟨⟨Z1132,(R Z5131 u78 78),Z1132,Z1132⟩,⟨(R u101 Z1895 101),Z6136,(R u101 Z1895 101),(R u101 Z1895 101)⟩,⟨Z2758,Z7125,Z2758,Z2758⟩,⟨Z3750,Z7702,Z3750,Z3750⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z3823,Z7784,(R u65 Z33 65)⟩,⟨Z1182,(R Z5165 u78 78),Z1182,Z1182⟩,⟨(R u101 Z1939 101),(R Z6254 u98 98),(R u101 Z1939 101),(R u101 Z1939 101)⟩,⟨Z2806,Z7166,Z2806,Z2806⟩⟩,⟨⟨(R u65 Z450 65),Z4220,(R u65 Z450 65),(R u65 Z450 65)⟩,⟨(R u91 Z1385 91),(R Z5400 u84 84),(R u91 Z1385 91),(R u91 Z1385 91)⟩,⟨(R u44 Z2236 44),(R Z6891 u98 98),(R u44 Z2236 44),(R u44 Z2236 44)⟩,⟨(R u44 Z3069 44),(R (R Z7307 u21 21) u85 85),(R u44 Z3069 44),(R u44 Z3069 44)⟩⟩,⟨⟨Z682,Z4548,Z682,Z682⟩,⟨Z1537,Z5677,Z1537,Z1537⟩,⟨Z2432,(R (R Z6968 u21 21) u85 85),Z2432,Z2432⟩,⟨Z3257,(R Z7450 u98 98),Z3257,Z3257⟩⟩,⟨⟨(R u65 Z872 65),(R Z5064 u78 78),(R u65 Z872 65),(R u65 Z872 65)⟩,⟨(R u101 (R u65 Z1703 65) 101),(R (R Z5864 u56 56) u120 120),(R u101 (R u65 Z1703 65) 101),(R u101 (R u65 Z1703 65) 101)⟩,⟨Z2621,Z7067,Z2621,Z2621⟩,⟨Z3514,(R (R (R Z7595 u21 21) u85 85) u98 98),Z3514,Z3514⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3876,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1212,(R Z5190 u78 78),Z1212,Z1212⟩,⟨(R u101 Z1996 101),(R (R Z6350 u21 21) u85 85),(R u101 Z1996 101),(R u101 Z1996 101)⟩,⟨(R u57 Z2929 57),Z7196,(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨(R (R Z507 u66 66) u78 78),Z4322,(R (R Z507 u66 66) u78 78),(R (R Z507 u66 66) u78 78)⟩,⟨(R u27 Z1402 27),Z5464,(R u27 Z1402 27),(R u27 Z1402 27)⟩,⟨(R u101 Z2311 101),Z6911,(R u101 Z2311 101),(R u101 Z2311 101)⟩,⟨(R u121 Z3138 121),Z7347,(R u121 Z3138 121),(R u121 Z3138 121)⟩⟩,⟨⟨Z751,Z4610,Z751,Z751⟩,⟨(R u27 Z1565 27),(R (R Z5747 u56 56) u120 120),(R u27 Z1565 27),(R u27 Z1565 27)⟩,⟨(R u40 Z2450 40),Z6990,(R u40 Z2450 40),(R u40 Z2450 40)⟩,⟨Z3283,(R (R (R Z7491 u21 21) u85 85) u98 98),Z3283,Z3283⟩⟩,⟨⟨(R (R Z933 u66 66) u84 84),(R Z5089 u78 78),(R (R Z933 u66 66) u84 84),(R (R Z933 u66 66) u84 84)⟩,⟨Z1815,Z6054,Z1815,Z1815⟩,⟨Z2655,(R Z7085 u98 98),Z2655,Z2655⟩,⟨Z3619,(R (R Z7632 u21 21) u85 85),Z3619,Z3619⟩⟩⟩,⟨⟨⟨(R u8 Z261 8),Z4092,(R u8 Z261 8),(R u8 Z261 8)⟩,⟨(R u121 (R u91 Z1295 91) 121),Z5283,(R u121 (R u91 Z1295 91) 121),(R u121 (R u91 Z1295 91) 121)⟩,⟨Z2117,(R (R Z6444 u21 21) u85 85),Z2117,Z2117⟩,⟨(R u121 Z2945 121),(R Z7228 u98 98),(R u121 Z2945 121),(R u121 Z2945 121)⟩⟩,⟨⟨(R u44 Z578 44),(R (R Z4406 u56 56) u120 120),(R u44 Z578 44),(R u44 Z578 44)⟩,⟨(R Z1495 u85 85),Z5497,(R Z1495 u85 85),(R Z1495 u85 85)⟩,⟨Z2354,Z6930,Z2354,Z2354⟩,⟨Z3187,Z7402,Z3187,Z3187⟩⟩,⟨⟨Z773,Z4666,Z773,Z773⟩,⟨Z1622,Z5789,Z1622,Z1622⟩,⟨(R u121 Z2516 121),Z7024,(R u121 Z2516 121),(R u121 Z2516 121)⟩,⟨(R Z3314 u120 120),(R Z7529 u98 98),(R Z3314 u120 120),(R Z3314 u120 120)⟩⟩,⟨⟨(R Z1015 u4 4),(R (R (R Z5111 u56 56) u78 78) u120 120),(R Z1015 u4 4),(R Z1015 u4 4)⟩,⟨(R u37 Z1876 37),Z6100,(R u37 Z1876 37),(R u37 Z1876 37)⟩,⟨(R (R Z2698 u84 84) u120 120),(R (R Z7106 u21 21) u85 85),(R (R Z2698 u84 84) u120 120),(R (R Z2698 u84 84) u120 120)⟩,⟨Z3691,Z7677,Z3691,Z3691⟩⟩⟩,⟨⟨⟨(R u8 Z356 8),(R Z4154 u78 78),(R u8 Z356 8),(R u8 Z356 8)⟩,⟨Z1356,(R Z5337 u84 84),Z1356,Z1356⟩,⟨Z2207,(R Z6560 u98 98),Z2207,Z2207⟩,⟨(R u121 Z2977 121),Z7279,(R u121 Z2977 121),(R u121 Z2977 121)⟩⟩,⟨⟨Z660,Z4480,Z660,Z660⟩,⟨Z1512,(R (R Z5604 u56 56) u120 120),Z1512,Z1512⟩,⟨Z2389,Z6948,Z2389,Z2389⟩,⟨Z3206,(R (R Z7422 u21 21) u85 85),Z3206,Z3206⟩⟩,⟨⟨Z796,Z4724,Z796,Z796⟩,⟨Z1646,Z5820,Z1646,Z1646⟩,⟨Z2574,(R (R Z7040 u21 21) u85 85),Z2574,Z2574⟩,⟨Z3397,(R (R Z7575 u21 21) u85 85),Z3397,Z3397⟩⟩,⟨⟨Z1136,(R Z5136 u78 78),Z1136,Z1136⟩,⟨(R u101 Z1899 101),Z6160,(R u101 Z1899 101),(R u101 Z1899 101)⟩,⟨(R Z2776 u56 56),(R Z7132 u98 98),(R Z2776 u56 56),(R Z2776 u56 56)⟩,⟨Z3756,Z7720,Z3756,Z3756⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3783,(R Z7754 u98 98),(R u1 Z9 1)⟩,⟨Z1141,(R Z5150 u78 78),Z1141,Z1141⟩,⟨Z1905,(R (R Z6182 u21 21) u85 85),Z1905,Z1905⟩,⟨Z2788,Z7139,Z2788,Z2788⟩⟩,⟨⟨(R u8 Z367 8),(R Z4164 u78 78),(R u8 Z367 8),(R u8 Z367 8)⟩,⟨(R u27 Z1365 27),(R (R (R Z5369 u56 56) u84 84) u120 120),(R u27 Z1365 27),(R u27 Z1365 27)⟩,⟨(R Z2220 u108 108),Z6592,(R Z2220 u108 108),(R Z2220 u108 108)⟩,⟨(R u121 Z2982 121),Z7290,(R u121 Z2982 121),(R u121 Z2982 121)⟩⟩,⟨⟨Z670,Z4506,Z670,Z670⟩,⟨Z1517,(R (R Z5634 u56 56) u120 120),Z1517,Z1517⟩,⟨Z2406,Z6955,Z2406,Z2406⟩,⟨Z3211,Z7431,Z3211,Z3211⟩⟩,⟨⟨Z822,(R (R (R Z4917 u56 56) u78 78) u120 120),Z822,Z822⟩,⟨Z1651,Z5841,Z1651,Z1651⟩,⟨(R Z2588 u98 98),Z7047,(R Z2588 u98 98),(R Z2588 u98 98)⟩,⟨Z3437,(R (R Z7582 u21 21) u85 85),Z3437,Z3437⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3858,Z7793,(R u1 Z43 1)⟩,⟨(R Z1195 u85 85),(R Z5175 u78 78),(R Z1195 u85 85),(R Z1195 u85 85)⟩,⟨(R u40 (R u37 Z1959 37) 40),(R (R Z6298 u21 21) u85 85),(R u40 (R u37 Z1959 37) 40),(R u40 (R u37 Z1959 37) 40)⟩,⟨(R Z2830 u56 56),Z7177,(R Z2830 u56 56),(R Z2830 u56 56)⟩⟩,⟨⟨Z475,(R Z4256 u84 84),Z475,Z475⟩,⟨(R u91 Z1391 91),(R (R (R Z5413 u56 56) u84 84) u120 120),(R u91 Z1391 91),(R u91 Z1391 91)⟩,⟨(R u44 Z2242 44),Z6898,(R u44 Z2242 44),(R u44 Z2242 44)⟩,⟨Z3100,(R (R Z7320 u21 21) u85 85),Z3100,Z3100⟩⟩,⟨⟨Z687,(R (R Z4576 u56 56) u120 120),Z687,Z687⟩,⟨Z1548,(R (R Z5702 u56 56) u120 120),Z1548,Z1548⟩,⟨(R u40 Z2437 40),Z6976,(R u40 Z2437 40),(R u40 Z2437 40)⟩,⟨Z3263,Z7459,Z3263,Z3263⟩⟩,⟨⟨Z898,(R Z5070 u78 78),Z898,Z898⟩,⟨Z1735,Z6032,Z1735,Z1735⟩,⟨Z2632,(R Z7072 u98 98),Z2632,Z2632⟩,⟨Z3568,(R (R Z7603 u21 21) u85 85),Z3568,Z3568⟩⟩⟩,⟨⟨⟨(R (R u68 (R Z189 u66 66) 68) u72 72),Z3886,(R (R u68 (R Z189 u66 66) 68) u72 72),(R (R u68 (R Z189 u66 66) 68) u72 72)⟩,⟨Z1229,(R Z5201 u84 84),Z1229,Z1229⟩,⟨(R Z2009 u104 104),(R (R Z6402 u21 21) u85 85),(R Z2009 u104 104),(R Z2009 u104 104)⟩,⟨(R u121 Z2934 121),(R Z7205 u98 98),(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨(R u27 Z531 27),Z4336,(R u27 Z531 27),(R u27 Z531 27)⟩,⟨(R u91 Z1426 91),Z5475,(R u91 Z1426 91),(R u91 Z1426 91)⟩,⟨(R u101 Z2322 101),Z6916,(R u101 Z2322 101),(R u101 Z2322 101)⟩,⟨(R u121 Z3150 121),(R Z7360 u98 98),(R u121 Z3150 121),(R u121 Z3150 121)⟩⟩,⟨⟨Z757,Z4621,Z757,Z757⟩,⟨(R u91 Z1585 91),(R (R Z5757 u56 56) u120 120),(R u91 Z1585 91),(R u91 Z1585 91)⟩,⟨(R u40 Z2455 40),(R Z6998 u98 98),(R u40 Z2455 40),(R u40 Z2455 40)⟩,⟨Z3294,(R (R Z7499 u21 21) u85 85),Z3294,Z3294⟩⟩,⟨⟨(R u27 Z945 27),(R Z5095 u78 78),(R u27 Z945 27),(R u27 Z945 27)⟩,⟨Z1821,Z6066,Z1821,Z1821⟩,⟨Z2663,Z7092,Z2663,Z2663⟩,⟨Z3637,(R Z7647 u98 98),Z3637,Z3637⟩⟩⟩,⟨⟨⟨Z300,Z4116,Z300,Z300⟩,⟨Z1330,(R (R Z5309 u56 56) u120 120),Z1330,Z1330⟩,⟨Z2150,Z6470,Z2150,Z2150⟩,⟨(R u57 Z2950 57),Z7235,(R u57 Z2950 57),(R u57 Z2950 57)⟩⟩,⟨⟨(R u68 Z602 68),Z4436,(R u68 Z602 68),(R u68 Z602 68)⟩,⟨Z1501,(R (R Z5517 u56 56) u120 120),Z1501,Z1501⟩,⟨Z2366,Z6935,Z2366,Z2366⟩,⟨Z3195,Z7409,Z3195,Z3195⟩⟩,⟨⟨(R u8 Z779 8),(R (R Z4680 u56 56) u120 120),(R u8 Z779 8),(R u8 Z779 8)⟩,⟨Z1630,Z5800,Z1630,Z1630⟩,⟨Z2541,Z7029,Z2541,Z2541⟩,⟨Z3339,Z7554,Z3339,Z3339⟩⟩,⟨⟨Z1109,(R Z5118 u78 78),Z1109,Z1109⟩,⟨(R u37 Z1888 37),(R (R Z6118 u21 21) u85 85),(R u37 Z1888 37),(R u37 Z1888 37)⟩,⟨(R u37 Z2708 37),Z7114,(R u37 Z2708 37),(R u37 Z2708 37)⟩,⟨Z3727,(R Z7692 u98 98),Z3727,Z3727⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3810,(R Z7761 u98 98),(R u65 Z26 65)⟩,⟨(R Z1145 u85 85),(R Z5155 u78 78),(R Z1145 u85 85),(R Z1145 u85 85)⟩,⟨(R u40 (R u37 Z1909 37) 40),Z6210,(R u40 (R u37 Z1909 37) 40),(R u40 (R u37 Z1909 37) 40)⟩,⟨Z2799,Z7144,Z2799,Z2799⟩⟩,⟨⟨(R u8 (R Z374 u4 4) 8),(R Z4180 u78 78),(R u8 (R Z374 u4 4) 8),(R u8 (R Z374 u4 4) 8)⟩,⟨(R u91 Z1378 91),(R (R (R Z5386 u56 56) u84 84) u120 120),(R u91 Z1378 91),(R u91 Z1378 91)⟩,⟨(R u44 Z2226 44),Z6884,(R u44 Z2226 44),(R u44 Z2226 44)⟩,⟨(R u57 (R u27 Z3014 27) 57),Z7295,(R u57 (R u27 Z3014 27) 57),(R u57 (R u27 Z3014 27) 57)⟩⟩,⟨⟨Z675,Z4526,Z675,Z675⟩,⟨Z1526,(R (R Z5648 u56 56) u120 120),Z1526,Z1526⟩,⟨Z2417,(R (R Z6959 u21 21) u85 85),Z2417,Z2417⟩,⟨Z3239,Z7438,Z3239,Z3239⟩⟩,⟨⟨(R (R Z827 u72 72) u78 78),Z5026,(R (R Z827 u72 72) u78 78),(R (R Z827 u72 72) u78 78)⟩,⟨Z1655,(R (R Z5848 u56 56) u120 120),Z1655,Z1655⟩,⟨(R Z2592 u98 98),Z7053,(R Z2592 u98 98),(R Z2592 u98 98)⟩,⟨Z3446,(R (R Z7586 u21 21) u85 85),Z3446,Z3446⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3862,Z7836,(R u1 Z101 1)⟩,⟨(R Z1200 u85 85),(R Z5180 u78 78),(R Z1200 u85 85),(R Z1200 u85 85)⟩,⟨(R u37 Z1969 37),Z6308,(R u37 Z1969 37),(R u37 Z1969 37)⟩,⟨(R Z2853 u120 120),Z7185,(R Z2853 u120 120),(R Z2853 u120 120)⟩⟩,⟨⟨Z483,(R Z4280 u84 84),Z483,Z483⟩,⟨(R u27 Z1395 27),Z5428,(R u27 Z1395 27),(R u27 Z1395 27)⟩,⟨Z2276,Z6902,Z2276,Z2276⟩,⟨Z3105,(R (R Z7329 u21 21) u85 85),Z3105,Z3105⟩⟩,⟨⟨Z691,Z4593,Z691,Z691⟩,⟨(R Z1552 u78 78),Z5719,(R Z1552 u78 78),(R Z1552 u78 78)⟩,⟨(R u44 Z2441 44),Z6980,(R u44 Z2441 44),(R u44 Z2441 44)⟩,⟨Z3268,Z7476,Z3268,Z3268⟩⟩,⟨⟨Z909,(R (R Z5078 u78 78) u84 84),Z909,Z909⟩,⟨Z1787,Z6040,Z1787,Z1787⟩,⟨Z2642,Z7078,Z2642,Z2642⟩,⟨Z3593,(R (R Z7621 u21 21) u85 85),Z3593,Z3593⟩⟩⟩,⟨⟨⟨(R u37 (R u1 Z201 1) 37),(R Z4050 u78 78),(R u37 (R u1 Z201 1) 37),(R u37 (R u1 Z201 1) 37)⟩,⟨(R (R Z1251 u72 72) u120 120),Z5221,(R (R Z1251 u72 72) u120 120),(R (R Z1251 u72 72) u120 120)⟩,⟨(R u121 Z2093 121),(R (R Z6426 u21 21) u85 85),(R u121 Z2093 121),(R u121 Z2093 121)⟩,⟨(R u121 Z2938 121),Z7213,(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩,⟨⟨(R u91 Z548 91),Z4348,(R u91 Z548 91),(R u91 Z548 91)⟩,⟨(R Z1469 u21 21),Z5487,(R Z1469 u21 21),(R Z1469 u21 21)⟩,⟨Z2341,Z6920,Z2341,Z2341⟩,⟨Z3172,Z7392,Z3172,Z3172⟩⟩,⟨⟨Z761,Z4640,Z761,Z761⟩,⟨(R u91 Z1592 91),Z5768,(R u91 Z1592 91),(R u91 Z1592 91)⟩,⟨Z2477,Z7004,Z2477,Z2477⟩,⟨Z3302,Z7506,Z3302,Z3302⟩⟩,⟨⟨(R u91 Z980 91),(R Z5100 u78 78),(R u91 Z980 91),(R u91 Z980 91)⟩,⟨(R u44 (R u40 Z1829 40) 44),Z6082,(R u44 (R u40 Z1829 40) 44),(R u44 (R u40 Z1829 40) 44)⟩,⟨(R Z2673 u56 56),(R (R (R Z7097 u21 21) u85 85) u98 98),(R Z2673 u56 56),(R Z2673 u56 56)⟩,⟨Z3644,Z7654,Z3644,Z3644⟩⟩⟩,⟨⟨⟨Z346,(R (R Z4128 u78 78) u84 84),Z346,Z346⟩,⟨Z1347,(R Z5324 u84 84),Z1347,Z1347⟩,⟨(R Z2166 u108 108),Z6510,(R Z2166 u108 108),(R Z2166 u108 108)⟩,⟨(R u57 Z2954 57),(R Z7248 u98 98),(R u57 Z2954 57),(R u57 Z2954 57)⟩⟩,⟨⟨(R Z614 u108 108),(R (R Z4454 u56 56) u120 120),(R Z614 u108 108),(R Z614 u108 108)⟩,⟨Z1505,(R (R Z5582 u56 56) u120 120),Z1505,Z1505⟩,⟨(R Z2377 u78 78),Z6941,(R Z2377 u78 78),(R Z2377 u78 78)⟩,⟨Z3199,(R (R (R Z7413 u21 21) u85 85) u98 98),Z3199,Z3199⟩⟩,⟨⟨Z787,(R (R Z4710 u56 56) u120 120),Z787,Z787⟩,⟨Z1635,(R (R Z5807 u56 56) u120 120),Z1635,Z1635⟩,⟨Z2558,Z7033,Z2558,Z2558⟩,⟨Z3375,Z7559,Z3375,Z3375⟩⟩,⟨⟨Z1113,(R Z5127 u78 78),Z1113,Z1113⟩,⟨(R u101 Z1892 101),Z6126,(R u101 Z1892 101),(R u101 Z1892 101)⟩,⟨(R u101 Z2738 101),Z7119,(R u101 Z2738 101),(R u101 Z2738 101)⟩,⟨Z3745,Z7699,Z3745,Z3745⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3816,(R Z7767 u98 98),(R u65 Z30 65)⟩,⟨Z1158,(R Z5162 u78 78),Z1158,Z1158⟩,⟨(R u37 Z1913 37),Z6236,(R u37 Z1913 37),(R u37 Z1913 37)⟩,⟨(R Z2803 u120 120),Z7163,(R Z2803 u120 120),(R Z2803 u120 120)⟩⟩,⟨⟨(R u65 Z441 65),Z4204,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R u91 Z1382 91),(R Z5394 u84 84),(R u91 Z1382 91),(R u91 Z1382 91)⟩,⟨(R u44 Z2233 44),(R (R Z6888 u21 21) u85 85),(R u44 Z2233 44),(R u44 Z2233 44)⟩,⟨(R u121 (R u91 Z3040 91) 121),Z7301,(R u121 (R u91 Z3040 91) 121),(R u121 (R u91 Z3040 91) 121)⟩⟩,⟨⟨Z679,Z4542,Z679,Z679⟩,⟨Z1531,Z5673,Z1531,Z1531⟩,⟨Z2429,(R (R Z6965 u21 21) u85 85),Z2429,Z2429⟩,⟨Z3251,(R Z7444 u98 98),Z3251,Z3251⟩⟩,⟨⟨(R u1 Z833 1),(R (R Z5052 u56 56) u120 120),(R u1 Z833 1),(R u1 Z833 1)⟩,⟨(R u37 (R u1 Z1666 1) 37),(R (R Z5853 u56 56) u120 120),(R u37 (R u1 Z1666 1) 37),(R u37 (R u1 Z1666 1) 37)⟩,⟨Z2613,(R Z7058 u98 98),Z2613,Z2613⟩,⟨Z3495,(R (R (R Z7592 u21 21) u85 85) u98 98),Z3495,Z3495⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),Z3873,Z7841,(R u68 (R u65 Z118 65) 68)⟩,⟨Z1206,(R (R (R Z5187 u56 56) u78 78) u120 120),Z1206,Z1206⟩,⟨(R u37 Z1973 37),Z6328,(R u37 Z1973 37),(R u37 Z1973 37)⟩,⟨(R Z2857 u120 120),Z7191,(R Z2857 u120 120),(R Z2857 u120 120)⟩⟩,⟨⟨Z495,(R (R (R Z4300 u56 56) u84 84) u120 120),Z495,Z495⟩,⟨(R u27 Z1399 27),Z5443,(R u27 Z1399 27),(R u27 Z1399 27)⟩,⟨(R u101 Z2304 101),Z6906,(R u101 Z2304 101),(R u101 Z2304 101)⟩,⟨(R u121 Z3132 121),Z7337,(R u121 Z3132 121),(R u121 Z3132 121)⟩⟩,⟨⟨Z728,Z4600,Z728,Z728⟩,⟨(R u27 Z1559 27),Z5736,(R u27 Z1559 27),(R u27 Z1559 27)⟩,⟨(R u44 Z2447 44),Z6986,(R u44 Z2447 44),(R u44 Z2447 44)⟩,⟨Z3276,Z7483,Z3276,Z3276⟩⟩,⟨⟨Z927,(R (R (R (R Z5084 u56 56) u78 78) u84 84) u120 120),Z927,Z927⟩,⟨Z1801,Z6048,Z1801,Z1801⟩,⟨Z2647,(R (R Z7082 u21 21) u85 85),Z2647,Z2647⟩,⟨Z3614,(R (R Z7625 u21 21) u85 85),Z3614,Z3614⟩⟩⟩,⟨⟨⟨(R u101 (R u65 Z233 65) 101),Z4078,(R u101 (R u65 Z233 65) 101),(R u101 (R u65 Z233 65) 101)⟩,⟨(R u57 (R u27 Z1267 27) 57),Z5279,(R u57 (R u27 Z1267 27) 57),(R u57 (R u27 Z1267 27) 57)⟩,⟨(R u121 Z2106 121),(R (R Z6438 u21 21) u85 85),(R u121 Z2106 121),(R u121 Z2106 121)⟩,⟨(R u121 Z2942 121),(R (R Z7221 u21 21) u85 85),(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨(R u91 Z557 91),Z4362,(R u91 Z557 91),(R u91 Z557 91)⟩,⟨Z1483,Z5493,Z1483,Z1483⟩,⟨Z2350,Z6927,Z2350,Z2350⟩,⟨Z3180,Z7399,Z3180,Z3180⟩⟩,⟨⟨Z770,(R (R Z4660 u56 56) u120 120),Z770,Z770⟩,⟨Z1606,(R (R Z5783 u56 56) u120 120),Z1606,Z1606⟩,⟨(R (R Z2486 u104 104) u108 108),Z7008,(R (R Z2486 u104 104) u108 108),(R (R Z2486 u104 104) u108 108)⟩,⟨(R Z3311 u120 120),(R Z7512 u98 98),(R Z3311 u120 120),(R Z3311 u120 120)⟩⟩,⟨⟨(R Z1012 u4 4),(R Z5106 u78 78),(R Z1012 u4 4),(R Z1012 u4 4)⟩,⟨(R (R (R Z1865 u98 98) u104 104) u108 108),Z6092,(R (R (R Z1865 u98 98) u104 104) u108 108),(R (R (R Z1865 u98 98) u104 104) u108 108)⟩,⟨Z2687,(R (R Z7103 u21 21) u85 85),Z2687,Z2687⟩,⟨Z3663,Z7674,Z3663,Z3663⟩⟩⟩,⟨⟨⟨(R Z350 u72 72),(R Z4144 u78 78),(R Z350 u72 72),(R Z350 u72 72)⟩,⟨Z1353,(R Z5333 u84 84),Z1353,Z1353⟩,⟨Z2170,(R Z6550 u98 98),Z2170,Z2170⟩,⟨(R u121 Z2974 121),Z7262,(R u121 Z2974 121),(R u121 Z2974 121)⟩⟩,⟨⟨Z640,Z4468,Z640,Z640⟩,⟨Z1509,(R (R Z5594 u56 56) u120 120),Z1509,Z1509⟩,⟨(R Z2381 u78 78),Z6945,(R Z2381 u78 78),(R Z2381 u78 78)⟩,⟨Z3203,(R (R Z7419 u21 21) u85 85),Z3203,Z3203⟩⟩,⟨⟨(R u8 Z792 8),(R (R Z4718 u56 56) u120 120),(R u8 Z792 8),(R u8 Z792 8)⟩,⟨Z1642,Z5814,Z1642,Z1642⟩,⟨Z2567,Z7037,Z2567,Z2567⟩,⟨Z3382,(R (R Z7572 u21 21) u85 85),Z3382,Z3382⟩⟩,⟨⟨Z1133,(R Z5132 u78 78),Z1133,Z1133⟩,⟨(R u101 Z1896 101),Z6146,(R u101 Z1896 101),(R u101 Z1896 101)⟩,⟨Z2771,Z7126,Z2771,Z2771⟩,⟨Z3752,Z7703,Z3752,Z3752⟩⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u66 66),Z3824,Z7785,(R (R u65 Z34 65) u66 66)⟩,⟨Z1183,(R Z5169 u78 78),Z1183,Z1183⟩,⟨(R u101 Z1940 101),(R Z6256 u98 98),(R u101 Z1940 101),(R u101 Z1940 101)⟩,⟨Z2817,Z7167,Z2817,Z2817⟩⟩,⟨⟨Z455,Z4226,Z455,Z455⟩,⟨(R u91 Z1387 91),(R Z5401 u84 84),(R u91 Z1387 91),(R u91 Z1387 91)⟩,⟨(R u44 Z2237 44),Z6892,(R u44 Z2237 44),(R u44 Z2237 44)⟩,⟨Z3074,Z7308,Z3074,Z3074⟩⟩,⟨⟨Z683,Z4550,Z683,Z683⟩,⟨Z1539,(R (R Z5689 u56 56) u120 120),Z1539,Z1539⟩,⟨Z2433,(R (R Z6969 u21 21) u85 85),Z2433,Z2433⟩,⟨Z3258,(R Z7452 u98 98),Z3258,Z3258⟩⟩,⟨⟨(R Z878 u85 85),(R Z5065 u78 78),(R Z878 u85 85),(R Z878 u85 85)⟩,⟨(R u101 (R u65 Z1704 65) 101),(R (R Z5869 u56 56) u120 120),(R u101 (R u65 Z1704 65) 101),(R u101 (R u65 Z1704 65) 101)⟩,⟨Z2624,Z7068,Z2624,Z2624⟩,⟨Z3515,(R (R (R Z7596 u21 21) u85 85) u98 98),Z3515,Z3515⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3879,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R u8 Z1213 8),(R Z5191 u78 78),(R u8 Z1213 8),(R u8 Z1213 8)⟩,⟨(R u101 Z1997 101),Z6356,(R u101 Z1997 101),(R u101 Z1997 101)⟩,⟨(R u121 Z2930 121),Z7199,(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨(R Z509 u66 66),Z4324,(R Z509 u66 66),(R Z509 u66 66)⟩,⟨(R u27 Z1403 27),Z5466,(R u27 Z1403 27),(R u27 Z1403 27)⟩,⟨(R u101 Z2313 101),Z6912,(R u101 Z2313 101),(R u101 Z2313 101)⟩,⟨(R u121 Z3142 121),Z7349,(R u121 Z3142 121),(R u121 Z3142 121)⟩⟩,⟨⟨Z752,Z4612,Z752,Z752⟩,⟨(R u27 Z1566 27),(R (R Z5748 u56 56) u120 120),(R u27 Z1566 27),(R u27 Z1566 27)⟩,⟨Z2451,(R Z6992 u98 98),Z2451,Z2451⟩,⟨(R Z3285 u56 56),(R (R Z7495 u21 21) u85 85),(R Z3285 u56 56),(R Z3285 u56 56)⟩⟩,⟨⟨(R Z934 u66 66),(R Z5090 u78 78),(R Z934 u66 66),(R Z934 u66 66)⟩,⟨Z1817,Z6056,Z1817,Z1817⟩,⟨Z2656,Z7086,Z2656,Z2656⟩,⟨Z3620,(R Z7633 u98 98),Z3620,Z3620⟩⟩⟩,⟨⟨⟨Z272,Z4094,Z272,Z272⟩,⟨(R u121 (R u91 Z1296 91) 121),Z5292,(R u121 (R u91 Z1296 91) 121),(R u121 (R u91 Z1296 91) 121)⟩,⟨(R u44 Z2128 44),(R (R Z6446 u21 21) u85 85),(R u44 Z2128 44),(R u44 Z2128 44)⟩,⟨Z2946,Z7229,Z2946,Z2946⟩⟩,⟨⟨(R Z586 u4 4),(R (R Z4408 u56 56) u120 120),(R Z586 u4 4),(R Z586 u4 4)⟩,⟨Z1496,(R (R Z5499 u56 56) u120 120),Z1496,Z1496⟩,⟨Z2355,Z6931,Z2355,Z2355⟩,⟨Z3188,Z7405,Z3188,Z3188⟩⟩,⟨⟨Z774,Z4668,Z774,Z774⟩,⟨Z1626,Z5793,Z1626,Z1626⟩,⟨(R u121 Z2523 121),Z7025,(R u121 Z2523 121),(R u121 Z2523 121)⟩,⟨(R Z3315 u120 120),(R Z7530 u98 98),(R Z3315 u120 120),(R Z3315 u120 120)⟩⟩,⟨⟨Z1095,(R Z5112 u78 78),Z1095,Z1095⟩,⟨(R u37 Z1878 37),Z6110,(R u37 Z1878 37),(R u37 Z1878 37)⟩,⟨(R (R Z2699 u84 84) u120 120),(R Z7108 u98 98),(R (R Z2699 u84 84) u120 120),(R (R Z2699 u84 84) u120 120)⟩,⟨Z3692,Z7678,Z3692,Z3692⟩⟩⟩,⟨⟨⟨(R u40 (R u8 Z357 8) 40),(R Z4156 u78 78),(R u40 (R u8 Z357 8) 40),(R u40 (R u8 Z357 8) 40)⟩,⟨Z1357,(R Z5338 u84 84),Z1357,Z1357⟩,⟨Z2211,(R Z6564 u98 98),Z2211,Z2211⟩,⟨(R u121 Z2978 121),Z7280,(R u121 Z2978 121),(R u121 Z2978 121)⟩⟩,⟨⟨(R Z665 u78 78),Z4484,(R Z665 u78 78),(R Z665 u78 78)⟩,⟨Z1513,Z5611,Z1513,Z1513⟩,⟨Z2392,(R Z6949 u98 98),Z2392,Z2392⟩,⟨Z3207,(R Z7424 u98 98),Z3207,Z3207⟩⟩,⟨⟨(R u8 Z797 8),Z4726,(R u8 Z797 8),(R u8 Z797 8)⟩,⟨Z1647,Z5821,Z1647,Z1647⟩,⟨Z2578,Z7041,Z2578,Z2578⟩,⟨Z3412,(R (R Z7576 u21 21) u85 85),Z3412,Z3412⟩⟩,⟨⟨Z1137,(R Z5141 u78 78),Z1137,Z1137⟩,⟨(R u101 Z1901 101),Z6168,(R u101 Z1901 101),(R u101 Z1901 101)⟩,⟨(R Z2777 u56 56),(R Z7133 u98 98),(R Z2777 u56 56),(R Z2777 u56 56)⟩,⟨Z3757,Z7721,Z3757,Z3757⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p34058 ok34058)
