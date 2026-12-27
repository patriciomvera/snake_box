import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H4_R1_H3_R1_H3_R1_H2_R1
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
private def s31849 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 131951060148336) (lf 9445579739234849751088) (lf 57349)) (node (lf 61027123585067) (lf 98416625664008) (lf 61027123585067) (lf 61027123585067)) (node (lf 9076798001593970114710) (lf 738671705165299720) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 1040503) (lf 1153030364848504846) (lf 1040503) (lf 1040503))) (node (node (lf 9961593105864873598986) (lf 1026904287588679704) (lf 8707863122861712195676) (lf 9961593105864873598986)) (node (lf 1564823) (lf 98417296834574) (lf 1564823) (lf 1564823)) (node (lf 6510338081) (lf 1071960072789655560) (lf 6510338081) (lf 6510338081)) (node (lf 140204578824415) (lf 7674737328758622568468) (lf 140204578824415) (lf 140204578824415))) (node (node (lf 6241345557) (lf 810742501127651352) (lf 6241345557) (lf 6241345557)) (node (lf 4228341807) (lf 1153019921635999776) (lf 4228341807) (lf 4228341807)) (node (lf 16712081639) (lf 8117288045344570212364) (lf 16712081639) (lf 16712081639)) (node (lf 3244301) (lf 9445669799132769419290) (lf 3244301) (lf 3244301))) (node (node (lf 1351717) (lf 9150449844055423057960) (lf 1351717) (lf 1351717)) (node (lf 876611) (lf 990900775847247923) (lf 876611) (lf 876611)) (node (lf 62129856946257) (lf 891794094777597966) (lf 62129856946257) (lf 62129856946257)) (node (lf 3178845) (lf 8707655926492527198244) (lf 3178845) (lf 3178845)))) (node (node (node (lf 1204359) (lf 1080950781316562974) (lf 8781713125362212110384) (lf 1204359)) (node (lf 1369155862660497448) (lf 108856349188104) (lf 1369155862660497448) (lf 1369155862660497448)) (node (lf 6376087579) (lf 891797393312530440) (lf 6376087579) (lf 6376087579)) (node (lf 16980599019) (lf 5903651739295679725588) (lf 16980599019) (lf 16980599019))) (node (node (lf 10403111059) (lf 95669055520814) (lf 10403111059) (lf 10403111059)) (node (lf 16711622837) (lf 129754385448974) (lf 16711622837) (lf 16711622837)) (node (lf 123710025113761) (lf 1153042459476590600) (lf 123710025113761) (lf 123710025113761)) (node (lf 70927023743041) (lf 9445804903823055896596) (lf 70927023743041) (lf 70927023743041))) (node (node (lf 1302559) (lf 8265105198911463276568) (lf 1302559) (lf 1302559)) (node (lf 1581121) (lf 1071946878650048548) (lf 1581121) (lf 1581121)) (node (lf 7449960491) (lf 891789696731267084) (lf 7449960491) (lf 7449960491)) (node (lf 3178789) (lf 891800691847544864) (lf 3178789) (lf 3178789))) (node (node (lf 8412526040113556504708) (lf 1080966176693944378) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 7449731143) (lf 1071971072536854608) (lf 7449731143) (lf 7449731143)) (node (lf 16175194289) (lf 1153006175592333326) (lf 16175194289) (lf 16175194289)) (node (lf 3195245) (lf 8781587017975575740452) (lf 3195245) (lf 3195245)))) (node (node (node (lf 11074183301) (lf 1080959577409585198) (lf 8781641074365243818044) (lf 11074183301)) (node (lf 1466419) (lf 135805524606984) (lf 1466419) (lf 1466419)) (node (lf 12839492374438441861204) (lf 1071944679626637320) (lf 12839492374438441861204) (lf 12839492374438441861204)) (node (lf 114852675792889672658419772) (lf 8707583860102396117012) (lf 114852675792889672658419772) (lf 114852675792889672658419772))) (node (node (lf 14429708439) (lf 1080962876280012852) (lf 14429708439) (lf 14429708439)) (node (lf 1548349) (lf 936830091722645524) (lf 1548349) (lf 1548349)) (node (lf 1053968771944571042) (lf 990868890009583628) (lf 1053968771944571042) (lf 1053968771944571042)) (node (lf 141304358904033) (lf 8707601877799440515098) (lf 141304358904033) (lf 141304358904033))) (node (node (lf 999903581619609754) (lf 6641584558137745408030) (lf 999903581619609754) (lf 999903581619609754)) (node (lf 7121298999747529801888) (lf 846775148047990832) (lf 7121298999747529801888) (lf 7121298999747529801888)) (node (lf 130307900350637) (lf 8117414146134136815628) (lf 130307900350637) (lf 130307900350637)) (node (lf 3326257) (lf 7674692299359418548256) (lf 3326257) (lf 3326257))) (node (node (lf 12416589993) (lf 8265006131814288850990) (lf 12416589993) (lf 12416589993)) (node (lf 132505178595473) (lf 1153052358504087662) (lf 132505178595473) (lf 132505178595473)) (node (lf 111830139851395718072385586) (lf 936838887815544846) (lf 111830139851395718072385586) (lf 111830139851395718072385586)) (node (lf 3375481) (lf 1062946276330831914) (lf 3375481) (lf 3375481)))) (node (node (node (lf 9740061028098481635332) (lf 1117024658312331376) (lf 9445723866517553774662) (lf 9740061028098481635332)) (node (lf 6936804533563976614036) (lf 891811141905858572) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 123710025162911) (lf 122052099260424) (lf 123710025162911) (lf 123710025162911)) (node (lf 139104127525053) (lf 1062930883167993876) (lf 139104127525053) (lf 139104127525053))) (node (node (lf 3959676955) (lf 1144046256412147824) (lf 3959676955) (lf 3959676955)) (node (lf 139100906021037) (lf 1112503467505221658) (lf 139100906021037) (lf 139100906021037)) (node (lf 16443613413) (lf 6051225687487578062860) (lf 16443613413) (lf 16443613413)) (node (lf 9482770506746634698944) (lf 7305757414586021543962) (lf 9482770506746634698944) (lf 9482770506746634698944))) (node (node (lf 106113677910161) (lf 9371729708147047514152) (lf 106113677910161) (lf 106113677910161)) (node (lf 98531217821735768159698950) (lf 936852088599216188) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 110621361578709332567638062) (lf 8191345237617185357836) (lf 110621361578709332567638062) (lf 110621361578709332567638062)) (node (lf 3375425) (lf 8191345248612301635616) (lf 3375425) (lf 3375425))) (node (node (lf 130304812884109) (lf 9372026976508780085344) (lf 130304812884109) (lf 130304812884109)) (node (lf 121510330785941) (lf 81365202747400) (lf 121510330785941) (lf 121510330785941)) (node (lf 8121131061) (lf 999895880608120846) (lf 8121131061) (lf 8121131061)) (node (lf 3211649) (lf 999913472794427434) (lf 3211649) (lf 3211649))))) (node (node (node (node (lf 90119) (lf 139647641542782) (lf 8781541988576371720240) (lf 90119)) (node (lf 131404458762415) (lf 87968916439048) (lf 131404458762415) (lf 131404458762415)) (node (lf 991319) (lf 891794094777597960) (lf 991319) (lf 991319)) (node (lf 2023655) (lf 1071971067906097166) (lf 2023655) (lf 2023655))) (node (node (lf 114910844559501) (lf 1134990678645768216) (lf 9445795936206219739228) (lf 114910844559501)) (node (lf 2023575) (lf 135801497583630) (lf 2023575) (lf 2023575)) (node (lf 8657838173) (lf 999907975236206600) (lf 8657838173) (lf 8657838173)) (node (lf 9445881521099733975230) (lf 8781541973183208931348) (lf 9445881521099733975230) (lf 9445881521099733975230))) (node (node (lf 2214764557) (lf 1135001674298916888) (lf 2214764557) (lf 2214764557)) (node (lf 8523341871) (lf 846775147242684452) (lf 8523341871) (lf 8523341871)) (node (lf 16175112361) (lf 9445453618654073847820) (lf 16175112361) (lf 16175112361)) (node (lf 3162383) (lf 9445804907121590779930) (lf 3162383) (lf 3162383))) (node (node (lf 10773348927599102173218) (lf 9298167911833444024360) (lf 10773348927599102173218) (lf 10773348927599102173218)) (node (lf 1925327) (lf 1112518863621029958) (lf 1925327) (lf 1925327)) (node (lf 62129856716849) (lf 1062930883167813646) (lf 62129856716849) (lf 62129856716849)) (node (lf 3342685) (lf 8117414159328276348964) (lf 3342685) (lf 3342685)))) (node (node (node (lf 1335443) (lf 1144001176099864606) (lf 8117459208518689669180) (lf 1335443)) (node (lf 97318524526737) (lf 114354578415624) (lf 97318524526737) (lf 97318524526737)) (node (lf 14832853147) (lf 1062934181702746120) (lf 14832853147) (lf 14832853147)) (node (lf 17114816731) (lf 7305604288900155785236) (lf 17114816731) (lf 17114816731))) (node (node (lf 83418980840614172431630340) (lf 123156846215264) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 16711622809) (lf 140746079264782) (lf 16711622809) (lf 16711622809)) (node (lf 141302345474209) (lf 1071986461069115400) (lf 141302345474209) (lf 141302345474209)) (node (lf 70926889590849) (lf 6936696432321592819738) (lf 70926889590849) (lf 70926889590849))) (node (node (lf 52229017165839) (lf 9371909843336049639448) (lf 52229017165839) (lf 52229017165839)) (node (lf 35737953509409) (lf 135801497583658) (lf 35737953509409) (lf 35737953509409)) (node (lf 16040943843) (lf 1071933684510441484) (lf 16040943843) (lf 16040943843)) (node (lf 3326245) (lf 1062937480237760544) (lf 3326245) (lf 3326245))) (node (node (lf 11745435815) (lf 1144019870012129344) (lf 11745435815) (lf 11745435815)) (node (lf 7449731087) (lf 999920069864292403) (lf 7449731087) (lf 7449731087)) (node (lf 17248952557) (lf 846764694902669326) (lf 17248952557) (lf 17248952557)) (node (lf 3342701) (lf 8781641061171104284708) (lf 3342701) (lf 3342701)))) (node (node (node (lf 1006706695) (lf 1080969473014235200) (lf 9445732868219250393148) (lf 1006706695)) (node (lf 417811) (lf 140749501890568) (lf 417811) (lf 417811)) (node (lf 123160135155924) (lf 891802890870751240) (lf 123160135155924) (lf 123160135155924)) (node (lf 141304224768189) (lf 6936714443421567451156) (lf 141304224768189) (lf 141304224768189))) (node (node (lf 18143619751945) (lf 1116998270368809024) (lf 18143619751945) (lf 18143619751945)) (node (lf 4094124085) (lf 1062947928283119636) (lf 4094124085) (lf 4094124085)) (node (lf 1603345245797105700) (lf 1152998479010840588) (lf 1603345245797105700) (lf 1603345245797105700)) (node (lf 141304224751841) (lf 936833390257455130) (lf 141304224751841) (lf 141304224751841))) (node (node (lf 2214846489) (lf 8265105202209998159902) (lf 2214846489) (lf 2214846489)) (node (lf 9445602263833815416992) (lf 1112503468981616688) (lf 9445602263833815416992) (lf 9445602263833815416992)) (node (lf 139104127590573) (lf 9445579719443640451084) (lf 139104127590573) (lf 139104127590573)) (node (lf 3473717) (lf 8781496943784004911136) (lf 3473717) (lf 3473717))) (node (node (lf 10994736881380318601226) (lf 8855446060660679245876) (lf 10994736881380318601226) (lf 10994736881380318601226)) (node (lf 131955422773392) (lf 720652908340805640) (lf 131955422773392) (lf 131955422773392)) (node (lf 2007219) (lf 1071946878649925646) (lf 2007219) (lf 2007219)) (node (lf 3473785) (lf 936852081955274794) (lf 3473785) (lf 3473785)))) (node (node (node (lf 352267) (lf 1144046255204073539) (lf 8781713137456840015942) (lf 352267)) (node (lf 9002857884217955877012) (lf 990890333708189708) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 140202699579551) (lf 891809487940616200) (lf 140202699579551) (lf 140202699579551)) (node (lf 9445872513899808129212) (lf 7305703368091958116372) (lf 9445872513899808129212) (lf 9445872513899808129212))) (node (node (lf 85232590957989897410068490) (lf 774706007527112728) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 139100905971885) (lf 1112479278651703328) (lf 139100905971885) (lf 139100905971885)) (node (lf 13208400238163494748198) (lf 7305604284502109274124) (lf 13208400238163494748198) (lf 13208400238163494748198)) (node (lf 3195139) (lf 8707709964190497603610) (lf 3195139) (lf 3195139))) (node (node (lf 123708011454617) (lf 9150395800859894513704) (lf 123708011454617) (lf 123708011454617)) (node (lf 126457663250566) (lf 1112510066856788028) (lf 126457663250566) (lf 126457663250566)) (node (lf 140203907735759) (lf 8707863078881247084556) (lf 140203907735759) (lf 140203907735759)) (node (lf 3162439) (lf 8781650066171335786528) (lf 3162439) (lf 3162439))) (node (node (lf 1062952877965025420) (lf 9372081028500401651824) (lf 1062952877965025420) (lf 1062952877965025420)) (node (lf 134705007206549) (lf 2818686984) (lf 134705007206549) (lf 134705007206549)) (node (lf 7852564533) (lf 891816085010481166) (lf 7852564533) (lf 7852564533)) (node (lf 86871082819614) (lf 999920069864292394) (lf 86871082819614) (lf 86871082819614))))) (node (node (node (node (lf 286739) (lf 1080947482781679640) (lf 8707800048277673082928) (lf 286739)) (node (lf 130854635831471) (lf 90167939727368) (lf 130854635831471) (lf 130854635831471)) (node (lf 991317) (lf 1062930883167813640) (lf 991317) (lf 991317)) (node (lf 17249018041) (lf 1071977664975962126) (lf 17249018041) (lf 17249018041))) (node (node (lf 114361021636748) (lf 864777999537930270) (lf 114361021636748) (lf 114361021636748)) (node (lf 8120639541) (lf 114354578415630) (lf 8120639541) (lf 8120639541)) (node (lf 8657838161) (lf 990906273405468680) (lf 8657838161) (lf 8657838161)) (node (lf 70927023841401) (lf 8707800032884510294036) (lf 70927023841401) (lf 70927023841401))) (node (node (lf 6241394701) (lf 8855220865286147522584) (lf 6241394701) (lf 6241394701)) (node (lf 12953575583) (lf 936838890433151012) (lf 12953575583) (lf 12953575583)) (node (lf 1117024664420122792) (lf 7305649320498383061004) (lf 1117024664420122792) (lf 1117024664420122792)) (node (lf 3293455) (lf 7674584212968361459744) (lf 3293455) (lf 3293455))) (node (node (lf 99517413499043) (lf 864786797510000686) (lf 99517413499043) (lf 99517413499043)) (node (lf 1925259) (lf 990906273405468723) (lf 1925259) (lf 1925259)) (node (lf 70926083956785) (lf 738675003700232206) (lf 70926083956785) (lf 70926083956785)) (node (lf 3318163) (lf 7674737337554715590692) (lf 3318163) (lf 3318163)))) (node (node (node (lf 1409359877) (lf 864783491928686632) (lf 9445624781828193304636) (lf 1409359877)) (node (lf 132504104607917) (lf 120952453488648) (lf 132504104607917) (lf 132504104607917)) (node (lf 14698569883) (lf 87963749056520) (lf 14698569883) (lf 14698569883)) (node (lf 9372081034554964132026) (lf 6051252713483388846100) (lf 9372081034554964132026) (lf 9372081034554964132026))) (node (node (lf 954862087049461892) (lf 837765197866680366) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 94905178124558541550665754) (lf 806234503185203220) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 1153045214564941984) (lf 693631310173945868) (lf 1153045214564941984) (lf 1153045214564941984)) (node (lf 70926620958785) (lf 8707583863400931000346) (lf 70926620958785) (lf 70926620958785))) (node (node (lf 105014166282395) (lf 9298167903037351002136) (lf 105014166282395) (lf 105014166282395)) (node (lf 96718788228421268288241696) (lf 135803645329450) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 68727060930661) (lf 7674638245168773726220) (lf 68727060930661) (lf 68727060930661)) (node (lf 3244331) (lf 7305703374689027883040) (lf 3244331) (lf 3244331))) (node (node (lf 26940786663433) (lf 1080987067414872160) (lf 26940786663433) (lf 26940786663433)) (node (lf 14966972615) (lf 1153042462899437660) (lf 14966972615) (lf 14966972615)) (node (lf 141303419347121) (lf 999887084514967566) (lf 141303419347121) (lf 141303419347121)) (node (lf 3285391) (lf 9445732855025110859812) (lf 3285391) (lf 3285391)))) (node (node (node (lf 1543626759) (lf 1144019867797536832) (lf 8117504250012521594950) (lf 1543626759)) (node (lf 1466515) (lf 1112473779751305228) (lf 1466515) (lf 1466515)) (node (lf 1826911) (lf 1062939679260966920) (lf 1826911) (lf 1826911)) (node (lf 141304224719069) (lf 8707601874500905631764) (lf 141304224719069) (lf 141304224719069))) (node (node (lf 88520954929301) (lf 1080980468466057300) (lf 88520954929301) (lf 88520954929301)) (node (lf 68723839311925) (lf 806232304564568090) (lf 68723839311925) (lf 68723839311925)) (node (lf 15369789605) (lf 666609713483513868) (lf 15369789605) (lf 15369789605)) (node (lf 141304224555201) (lf 1153006175592464410) (lf 141304224555201) (lf 141304224555201))) (node (node (lf 53330676293663) (lf 783720904437121064) (lf 53330676293663) (lf 53330676293663)) (node (lf 15369674885) (lf 1071953475719815216) (lf 15369674885) (lf 15369674885)) (node (lf 1135037413930598572) (lf 8707754992490189996044) (lf 1135037413930598572) (lf 1135037413930598572)) (node (lf 3473719) (lf 8191246169420499304480) (lf 3473719) (lf 3473719))) (node (node (lf 97318390243469) (lf 9372026958916594040896) (lf 97318390243469) (lf 97318390243469)) (node (lf 14698586323) (lf 846753699786227720) (lf 14698586323) (lf 14698586323)) (node (lf 2056403) (lf 114354578341902) (lf 2056403) (lf 2056403)) (node (lf 3391869) (lf 1071960072789655594) (lf 3391869) (lf 3391869)))) (node (node (node (lf 147335430619140) (lf 711652313672171544) (lf 8781641085360360095824) (lf 147335430619140)) (node (lf 1564857) (lf 1071955127001006092) (lf 1564857) (lf 1564857)) (node (lf 9371950412022486253726) (lf 1062946276330831880) (lf 9371950412022486253726) (lf 9371950412022486253726)) (node (lf 70927023726687) (lf 9445525680646158417940) (lf 70927023726687) (lf 70927023726687))) (node (node (lf 981886983751221386) (lf 9371657641756916432920) (lf 981886983751221386) (lf 981886983751221386)) (node (lf 1135012671898730668) (lf 1112497970349654048) (lf 1135012671898730668) (lf 1135012671898730668)) (node (lf 16040911015) (lf 8707556834106585333772) (lf 16040911015) (lf 16040911015)) (node (lf 3326211) (lf 8117459189826991996954) (lf 3326211) (lf 3326211))) (node (node (lf 1008911880453079184) (lf 7822257249148155150376) (lf 1008911880453079184) (lf 1008911880453079184)) (node (lf 5436399625) (lf 1112518862949941308) (lf 5436399625) (lf 5436399625)) (node (lf 9372026984762366017742) (lf 9445795892225754628108) (lf 9372026984762366017742) (lf 9372026984762366017742)) (node (lf 3195211) (lf 891802890870800420) (lf 3195211) (lf 3195211))) (node (node (lf 34637904994347) (lf 98415686025224) (lf 34637904994347) (lf 34637904994347)) (node (lf 6376054855) (lf 114354578112520) (lf 6376054855) (lf 6376054855)) (node (lf 16712114357) (lf 1062952873400696846) (lf 16712114357) (lf 16712114357)) (node (lf 98965711314996) (lf 1071978764487606314) (lf 98965711314996) (lf 98965711314996))))) (node (node (node (node (lf 1138821) (lf 783713205909569566) (lf 8781641067768174051376) (lf 1138821)) (node (lf 35737416622121) (lf 98418102239240) (lf 35737416622121) (lf 35737416622121)) (node (lf 991257) (lf 738675003700232200) (lf 991257) (lf 991257)) (node (lf 8389615675) (lf 1153043558988234766) (lf 8389615675) (lf 8389615675))) (node (node (lf 1204243) (lf 1144001176435408926) (lf 1204243) (lf 1204243)) (node (lf 8120639529) (lf 120958292295694) (lf 8120639529) (lf 8120639529)) (node (lf 123710025212113) (lf 1153035862406725640) (lf 123710025212113) (lf 123710025212113)) (node (lf 70927023808625) (lf 8781641052375011262484) (lf 70927023808625) (lf 70927023808625))) (node (node (lf 6241624085) (lf 8265006119719660945432) (lf 6241624085) (lf 6241624085)) (node (lf 17114325179) (lf 990882085961695268) (lf 17114325179) (lf 17114325179)) (node (lf 136355549839528) (lf 8707601870102859120652) (lf 136355549839528) (lf 136355549839528)) (node (lf 3195163) (lf 8781388857392947822624) (lf 3195163) (lf 3195163))) (node (node (lf 6641602578041397330052) (lf 1135002775152721966) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 6376005711) (lf 1112511167710609488) (lf 6376005711) (lf 6376005711)) (node (lf 132507192107217) (lf 936833390257324046) (lf 132507192107217) (lf 132507192107217)) (node (lf 3424613) (lf 8781541981979301953572) (lf 3424613) (lf 3424613)))) (node (node (node (lf 2483200005) (lf 1134999473396146216) (lf 8781587031169715273788) (lf 2483200005)) (node (lf 132504104607889) (lf 122052099334152) (lf 132504104607889) (lf 132504104607889)) (node (lf 8389369947) (lf 936836688792256520) (lf 8389369947) (lf 8389369947)) (node (lf 70926889492541) (lf 7305631310497920057364) (lf 70926889492541) (lf 70926889492541))) (node (node (lf 14429659287) (lf 1080959577745129518) (lf 14429659287) (lf 14429659287)) (node (lf 855787295844221082) (lf 806241100255068180) (lf 855787295844221082) (lf 855787295844221082)) (node (lf 15504023779) (lf 792710503452491788) (lf 15504023779) (lf 15504023779)) (node (lf 141304359002337) (lf 6936714446720102334490) (lf 141304359002337) (lf 141304359002337))) (node (node (lf 122606218076311) (lf 9372026936926361485336) (lf 122606218076311) (lf 122606218076311)) (node (lf 141300197728433) (lf 130849266098218) (lf 141300197728433) (lf 141300197728433)) (node (lf 1639378441399517284) (lf 8781442889593360089100) (lf 1639378441399517284) (lf 1639378441399517284)) (node (lf 3178801) (lf 8707655924293503942688) (lf 3178801) (lf 3178801))) (node (node (lf 97318121824421) (lf 1144046258291196016) (lf 97318121824421) (lf 97318121824421)) (node (lf 7584096337) (lf 1071986461069115443) (lf 7584096337) (lf 7584096337)) (node (lf 16174948529) (lf 90162772344846) (lf 16174948529) (lf 16174948529)) (node (lf 3482023) (lf 891809487940616234) (lf 3482023) (lf 3482023)))) (node (node (node (lf 13356032135) (lf 1080987063388209219) (lf 9445669823322025230406) (lf 13356032135)) (node (lf 93091568025198314593337364) (lf 98415686270988) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 105785658228184424664121374) (lf 103358119886856) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (node (lf 141304224522429) (lf 891794094777778196) (lf 141304224522429) (lf 141304224522429))) (node (node (lf 101165338640532) (lf 1135030261064368224) (lf 101165338640532) (lf 101165338640532)) (node (lf 106115557187757) (lf 98416625795098) (lf 106115557187757) (lf 106115557187757)) (node (lf 1941733) (lf 8117234002149041668108) (lf 1941733) (lf 1941733)) (node (lf 141303419248833) (lf 8117360110635189665818) (lf 141303419248833) (lf 141303419248833))) (node (node (lf 10625756967207516225560) (lf 6641611585233067819048) (lf 10625756967207516225560) (lf 10625756967207516225560)) (node (lf 15302557828) (lf 1153057306105086000) (lf 15302557828) (lf 15302557828)) (node (lf 69826572574767) (lf 8191291194421656813580) (lf 69826572574767) (lf 69826572574767)) (node (lf 3506491) (lf 8117504229121800667168) (lf 3506491) (lf 3506491))) (node (node (lf 130304007577741) (lf 9150593984532266614870) (lf 130304007577741) (lf 130304007577741)) (node (lf 981902380739747986) (lf 999876089398525960) (lf 981902380739747986) (lf 981902380739747986)) (node (lf 1728691) (lf 140746078633998) (lf 1728691) (lf 1728691)) (node (lf 3359103) (lf 999907975236206634) (lf 3359103) (lf 3359103)))) (node (node (node (lf 94567463469188) (lf 864774701003046936) (lf 9445732879214366670928) (lf 94567463469188)) (node (lf 1564851) (lf 98416625664014) (lf 1564851) (lf 1564851)) (node (lf 70925010329693) (lf 936852081955274760) (lf 70925010329693) (lf 70925010329693)) (node (lf 141304358985951) (lf 8191201126827155750932) (lf 141304358985951) (lf 141304358985951))) (node (node (lf 4093911067) (lf 8412471985918548705304) (lf 4093911067) (lf 4093911067)) (node (lf 4362592315) (lf 1062947929088426016) (lf 4362592315) (lf 4362592315)) (node (lf 9076870067985174806694) (lf 6493974566855176880140) (lf 9076870067985174806694) (lf 9076870067985174806694)) (node (lf 3211529) (lf 8117504225823265783834) (lf 3211529) (lf 3211529))) (node (node (lf 2886000675) (lf 9297996775047603634216) (lf 2886000675) (lf 2886000675)) (node (lf 647235) (lf 1153024867290767420) (lf 647235) (lf 647235)) (node (lf 9372026984762097385646) (lf 738671705165299726) (lf 9372026984762097385646) (lf 9372026984762097385646)) (node (lf 3178833) (lf 1071946878649974820) (lf 3178833) (lf 3178833))) (node (node (lf 61027123601455) (lf 81367283171336) (lf 61027123601455) (lf 61027123601455)) (node (lf 1108007568553951430) (lf 130849265795080) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 16443547861) (lf 990900775847247886) (lf 16443547861) (lf 16443547861)) (node (lf 123154967126112) (lf 7674692308155511570480) (lf 123154967126112) (lf 123154967126112)))))) (node (node (node (node (node (lf 90117) (lf 131951059927107) (lf 7674737344151785357360) (lf 90117)) (node (lf 61026049810447) (lf 135800021008392) (lf 61026049810447) (lf 61026049810447)) (node (lf 712789) (lf 81366679191560) (lf 712789) (lf 712789)) (node (lf 974951) (lf 990906273405468686) (lf 974951) (lf 974951))) (node (node (lf 81605370723245044522893318) (lf 1035911486843437080) (lf 8781650099156684619868) (lf 81605370723245044522893318)) (node (lf 2023615) (lf 135800692178958) (lf 2023615) (lf 2023615)) (node (lf 70925010329681) (lf 1153024867290284040) (lf 70925010329681) (lf 70925010329681)) (node (lf 140203773386943) (lf 8117459186528457113620) (lf 140203773386943) (lf 140203773386943))) (node (node (lf 4093861901) (lf 1008900884732313624) (lf 4093861901) (lf 4093861901)) (node (lf 4228341791) (lf 98417296883748) (lf 4228341791) (lf 4228341791)) (node (lf 16175128745) (lf 8191075021639542636556) (lf 16175128745) (lf 16175128745)) (node (lf 3260685) (lf 8781641055673546145818) (lf 3260685) (lf 3260685))) (node (node (lf 29139809902627) (lf 9298023796645367906344) (lf 29139809902627) (lf 29139809902627)) (node (lf 876635) (lf 990900777659367494) (lf 876635) (lf 876635)) (node (lf 62129856946225) (lf 936830091722391566) (lf 62129856946225) (lf 62129856946225)) (node (lf 3195229) (lf 9445525689442251440164) (lf 3195229) (lf 3195229)))) (node (node (node (lf 1335431) (lf 1080950779504255006) (lf 9445795912016963928112) (lf 1335431)) (node (lf 1369155863667154990) (lf 108863664209928) (lf 1369155863667154990) (lf 1369155863667154990)) (node (lf 14967087323) (lf 936833390257324040) (lf 14967087323) (lf 14967087323)) (node (lf 16980599003) (lf 693635709294297108) (lf 16980599003) (lf 16980599003))) (node (node (lf 14161240211) (lf 98967590404148) (lf 14161240211) (lf 14161240211)) (node (lf 12953526425) (lf 130853897093134) (lf 12953526425) (lf 12953526425)) (node (lf 141302345490593) (lf 1062971565098647560) (lf 141302345490593) (lf 141302345490593)) (node (lf 70927023611969) (lf 6051252716781923729434) (lf 70927023611969) (lf 70927023611969))) (node (node (lf 18144022454287) (lf 8855401009271242670104) (lf 18144022454287) (lf 18144022454287)) (node (lf 35738356162593) (lf 1071955128611618852) (lf 35738356162593) (lf 35738356162593)) (node (lf 16040960235) (lf 936825693676060684) (lf 16040960235) (lf 16040960235)) (node (lf 3195173) (lf 936836688792338464) (lf 3195173) (lf 3195173))) (node (node (lf 8412526040113757855876) (lf 1135009372222488634) (lf 8412526040113757855876) (lf 8412526040113757855876)) (node (lf 5302181903) (lf 1071971068510322768) (lf 5302181903) (lf 5302181903)) (node (lf 141303419363537) (lf 738678302235164686) (lf 141303419363537) (lf 141303419363537)) (node (lf 3244397) (lf 9445669804630327558180) (lf 3244397) (lf 3244397)))) (node (node (node (lf 1220741) (lf 1008905281906409524) (lf 9445723861019995635772) (lf 1220741)) (node (lf 434227) (lf 130849266098184) (lf 434227) (lf 434227)) (node (lf 123709890978005) (lf 1153009474127265800) (lf 123709890978005) (lf 123709890978005)) (node (lf 114852675792889672658288700) (lf 8781370836397368541204) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 1253401) (lf 1080966174814896186) (lf 1253401) (lf 1253401)) (node (lf 35738222026805) (lf 936847138716516372) (lf 35738222026805) (lf 35738222026805)) (node (lf 1876069) (lf 999876089398542348) (lf 1876069) (lf 1876069)) (node (lf 141304358904001) (lf 8781388854094412939290) (lf 141304358904001) (lf 141304358904001))) (node (node (lf 999903581619609750) (lf 8264898036627138740254) (lf 999903581619609750) (lf 999903581619609750)) (node (lf 9445602264933595545776) (lf 1112492473865175088) (lf 9445602264933595545776) (lf 9445602264933595545776)) (node (lf 139104127639725) (lf 8191201122429109239820) (lf 139104127639725) (lf 139104127639725)) (node (lf 3375413) (lf 8117414157129253093408) (lf 3375413) (lf 3375413))) (node (node (lf 828759099802173604) (lf 8855301942174068244526) (lf 828759099802173604) (lf 828759099802173604)) (node (lf 132506252353681) (lf 76966753566728) (lf 132506252353681) (lf 132506252353681)) (node (lf 2023669) (lf 990882084149297166) (lf 2023669) (lf 2023669)) (node (lf 3408249) (lf 1071953475719790634) (lf 3408249) (lf 3408249)))) (node (node (node (lf 106507) (lf 1135039056821846128) (lf 8707863110767084290118) (lf 106507)) (node (lf 9002857885867424759972) (lf 1112497969007476748) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 123710025097375) (lf 129749620178952) (lf 123710025097375) (lf 123710025097375)) (node (lf 9445872513900345131228) (lf 1071938082556952596) (lf 9445872513900345131228) (lf 9445872513900345131228))) (node (node (lf 6107389979) (lf 1135043455203901560) (lf 6107389979) (lf 6107389979)) (node (lf 106115557138605) (lf 990890334647713818) (lf 106115557138605) (lf 106115557138605)) (node (lf 15906676901) (lf 693631311247785996) (lf 15906676901) (lf 15906676901)) (node (lf 9482770504547611443392) (lf 7674692296060883664922) (lf 9482770504547611443392) (lf 9482770504547611443392))) (node (node (lf 123705863954577) (lf 6862999535715749363752) (lf 123705863954577) (lf 123705863954577)) (node (lf 127008023044231) (lf 936852084572684348) (lf 127008023044231) (lf 127008023044231)) (node (lf 140203907735787) (lf 8707854071681992327180) (lf 140203907735787) (lf 140203907735787)) (node (lf 3408193) (lf 8707854082677108604960) (lf 3408193) (lf 3408193))) (node (node (lf 846773498580074636) (lf 9372063005305799114848) (lf 846773498580074636) (lf 846773498580074636)) (node (lf 14295916693) (lf 84664140283912) (lf 14295916693) (lf 14295916693)) (node (lf 8389566565) (lf 1062946276330831886) (lf 8389566565) (lf 8389566565)) (node (lf 3277185) (lf 1062963868517138474) (lf 3277185) (lf 3277185))))) (node (node (node (node (lf 286727) (lf 94568201674776) (lf 9445624775231123537968) (lf 286727)) (node (lf 104465417232550) (lf 135800423710728) (lf 104465417232550) (lf 104465417232550)) (node (lf 712729) (lf 936830091722391560) (lf 712729) (lf 712729)) (node (lf 2023639) (lf 1153035862406725646) (lf 2023639) (lf 2023639))) (node (node (lf 114910844690577) (lf 1143997877900525592) (lf 9445795937305731367006) (lf 114910844690577)) (node (lf 9076653869361316282518) (lf 103366105989134) (lf 9076653869361316282518) (lf 9076653869361316282518)) (node (lf 6510321697) (lf 1062958370958917640) (lf 6510321697) (lf 6510321697)) (node (lf 9445881518900173848766) (lf 9445624759837960749076) (lf 9445881518900173848766) (lf 9445881518900173848766))) (node (node (lf 4093911061) (lf 1144008873553674264) (lf 4093911061) (lf 4093911061)) (node (lf 8523341855) (lf 891811143516471332) (lf 8523341855) (lf 8523341855)) (node (lf 16711983273) (lf 738667307521572876) (lf 16711983273) (lf 16711983273)) (node (lf 3211535) (lf 6493992592248802672672) (lf 3211535) (lf 3211535))) (node (node (lf 10773348921001831055364) (lf 9298275998224501112872) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 1695883) (lf 1112519963132674118) (lf 1695883) (lf 1695883)) (node (lf 70926084186193) (lf 1071938082556772366) (lf 70926084186193) (lf 70926084186193)) (node (lf 3162463) (lf 8191201135623248773156) (lf 3162463) (lf 3162463)))) (node (node (node (lf 729663413244969092) (lf 810740295393411083) (lf 8191246184813662093372) (lf 729663413244969092)) (node (lf 132503030849681) (lf 114361222430728) (lf 132503030849681) (lf 132503030849681)) (node (lf 14967070931) (lf 1071941381091704840) (lf 14967070931) (lf 14967070931)) (node (lf 17114816699) (lf 8117261028144852451348) (lf 17114816699) (lf 17114816699))) (node (node (lf 117110136316053) (lf 131952939237488) (lf 117110136316053) (lf 117110136316053)) (node (lf 1531963) (lf 806229005626982420) (lf 1531963) (lf 1531963)) (node (lf 141302345375905) (lf 1153051255569743880) (lf 141302345375905) (lf 141302345375905)) (node (lf 70926889525313) (lf 7305631313796454940698) (lf 70926889525313) (lf 70926889525313))) (node (node (lf 52228882915343) (lf 8412724187497681911832) (lf 52228882915343) (lf 52228882915343)) (node (lf 70922862469153) (lf 103366105989162) (lf 70922862469153) (lf 70922862469153)) (node (lf 16846282987) (lf 1152998479011069964) (lf 16846282987) (lf 16846282987)) (node (lf 3457321) (lf 1071944679626719264) (lf 3457321) (lf 3457321))) (node (node (lf 15503532199) (lf 1080980470345105492) (lf 15503532199) (lf 15503532199)) (node (lf 14027448519) (lf 1062970470351863900) (lf 14027448519) (lf 14027448519)) (node (lf 16175177937) (lf 891800691847462926) (lf 16175177937) (lf 16175177937)) (node (lf 3162479) (lf 9445723847825856102436) (lf 3162479) (lf 3162479)))) (node (node (node (lf 1543577607) (lf 1080969471201927232) (lf 8781713131959281877052) (lf 1543577607)) (node (lf 1482931) (lf 98415686041612) (lf 1482931) (lf 1482931)) (node (lf 138553499295962) (lf 936838887815544840) (lf 138553499295962) (lf 138553499295962)) (node (lf 139105067180253) (lf 7305649324896429572116) (lf 139105067180253) (lf 139105067180253))) (node (node (lf 2214797333) (lf 1135012668878323776) (lf 2214797333) (lf 2214797333)) (node (lf 68723570860085) (lf 1071938082557026324) (lf 68723570860085) (lf 68723570860085)) (node (lf 1603345246266892324) (lf 5682263784414951669772) (lf 1603345246266892324) (lf 1603345246266892324)) (node (lf 141304224751809) (lf 990876586591207450) (lf 141304224751809) (lf 141304224751809))) (node (node (lf 4362346527) (lf 8486466131094915432478) (lf 4362346527) (lf 4362346527)) (node (lf 581699) (lf 990890336124108848) (lf 581699) (lf 581699)) (node (lf 1135039063399416036) (lf 7674737324360576057356) (lf 1135039063399416036) (lf 1135039063399416036)) (node (lf 3522869) (lf 9445579730438756728864) (lf 3522869) (lf 3522869))) (node (node (lf 10994736881380117200906) (lf 8855446063959214129210) (lf 10994736881380117200906) (lf 10994736881380117200906)) (node (lf 1080987069898670224) (lf 738667307118723080) (lf 1080987069898670224) (lf 1080987069898670224)) (node (lf 2056439) (lf 1153011673150554126) (lf 2056439) (lf 2056439)) (node (lf 3187075) (lf 990895278289027114) (lf 3187075) (lf 3187075)))) (node (node (node (lf 1155211) (lf 1135043454868357240) (lf 9445795924111591833670) (lf 1155211)) (node (lf 516153) (lf 999897532962947084) (lf 516153) (lf 516153)) (node (lf 9371954918371161194702) (lf 936845484885409800) (lf 9371954918371161194702) (lf 9371954918371161194702)) (node (lf 9335178535360133824700) (lf 7674638249566820237332) (lf 9335178535360133824700) (lf 9335178535360133824700))) (node (node (lf 837756402512576650) (lf 6420178589958019465240) (lf 837756402512576650) (lf 837756402512576650)) (node (lf 864795044787683500) (lf 98417028448288) (lf 864795044787683500) (lf 864795044787683500)) (node (lf 16040911075) (lf 7674539165976971395084) (lf 16040911075) (lf 16040911075)) (node (lf 3227907) (lf 8781496940485470027802) (lf 3227907) (lf 3227907))) (node (node (lf 123708011454609) (lf 9297969753449839362088) (lf 123708011454609) (lf 123708011454609)) (node (lf 126458200121478) (lf 999902483382517820) (lf 126458200121478) (lf 126458200121478)) (node (lf 132507191861423) (lf 8781650055176219508748) (lf 132507191861423) (lf 132507191861423)) (node (lf 3211591) (lf 8781713116566119088160) (lf 3211591) (lf 3211591))) (node (node (lf 1062952877763625100) (lf 9372081032898448162936) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 16443416725) (lf 96760244584456) (lf 16443416725) (lf 16443416725)) (node (lf 16980582645) (lf 936852081955274766) (lf 16980582645) (lf 16980582645)) (node (lf 92368641548328) (lf 1062970465587003434) (lf 92368641548328) (lf 92368641548328))))) (node (node (node (node (lf 548899) (lf 1080947480969371672) (lf 8781587024572645507120) (lf 548899)) (node (lf 1071961176731410598) (lf 12012830728) (lf 1071961176731410598) (lf 1071961176731410598)) (node (lf 696345) (lf 1071938082556772360) (lf 696345) (lf 696345)) (node (lf 1153058410315284664) (lf 1153042459476590606) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 936845490254913676) (lf 1008893187614048286) (lf 936845490254913676) (lf 936845490254913676)) (node (lf 4362543145) (lf 114361222430734) (lf 4362543145) (lf 4362543145)) (node (lf 6510223393) (lf 999913472794427400) (lf 6510223393) (lf 6510223393)) (node (lf 70927023841393) (lf 8781587009179482718228) (lf 70927023841393) (lf 70927023841393))) (node (node (lf 6241624097) (lf 9371729699350954491928) (lf 6241624097) (lf 6241624097)) (node (lf 17114341567) (lf 1112503468176310308) (lf 17114341567) (lf 17114341567)) (node (lf 131956832239784) (lf 7674584201973245181964) (lf 131956832239784) (lf 131956832239784)) (node (lf 3326223) (lf 8117306070738196004896) (lf 3326223) (lf 3326223))) (node (node (lf 99517413531813) (lf 1008901985586118702) (lf 99517413531813) (lf 99517413531813)) (node (lf 128657491869834) (lf 990906279244038224) (lf 128657491869834) (lf 128657491869834)) (node (lf 13577380161132323012656) (lf 84665214124046) (lf 13577380161132323012656) (lf 13577380161132323012656)) (node (lf 3342687) (lf 8117459195324550135844) (lf 3342687) (lf 3342687)))) (node (node (node (lf 2483101701) (lf 1116985074618007563) (lf 8117504244514963456060) (lf 2483101701)) (node (lf 132503030833297) (lf 120958292295688) (lf 132503030833297) (lf 132503030833297)) (node (lf 16846119067) (lf 792721498568917000) (lf 16846119067) (lf 16846119067)) (node (lf 2072701) (lf 720657307058569236) (lf 2072701) (lf 2072701))) (node (node (lf 10268893331) (lf 864786795630952494) (lf 10268893331) (lf 10268893331)) (node (lf 94905178115550791936065562) (lf 738671710735466516) (lf 94905178115550791936065562) (lf 94905178115550791936065562)) (node (lf 1153045214564843680) (lf 720652908340822028) (lf 1153045214564843680) (lf 1153045214564843680)) (node (lf 116061638510497148659695712) (lf 8781370839695903424538) (lf 116061638510497148659695712) (lf 116061638510497148659695712))) (node (node (lf 122606352326811) (lf 9371954879332323426328) (lf 122606352326811) (lf 122606352326811)) (node (lf 96718788228421268019740704) (lf 120958292295722) (lf 96718788228421268019740704) (lf 96718788228421268019740704)) (node (lf 13429788193594314408036) (lf 8117360102938608271372) (lf 13429788193594314408036) (lf 13429788193594314408036)) (node (lf 3260715) (lf 7674638256163890004000) (lf 3260715) (lf 3260715))) (node (node (lf 26940786647049) (lf 1117015864433901664) (lf 26940786647049) (lf 26940786647049)) (node (lf 16040714439) (lf 1112518865231642718) (lf 16040714439) (lf 16040714439)) (node (lf 132507057660081) (lf 1062937480237678606) (lf 132507057660081) (lf 132507057660081)) (node (lf 3309935) (lf 8781713118765142343716) (lf 3309935) (lf 3309935)))) (node (node (node (lf 2617368583) (lf 1008922874092453972) (lf 8191291226307494019142) (lf 2617368583)) (node (lf 1482805) (lf 806232303625043980) (lf 1482805) (lf 1482805)) (node (lf 69825364451359) (lf 1071946878649925640) (lf 69825364451359) (lf 69825364451359)) (node (lf 141304224719037) (lf 8781388850795878055956) (lf 141304224719037) (lf 141304224719037))) (node (node (lf 101715631349909) (lf 1117009265485086804) (lf 101715631349909) (lf 101715631349909)) (node (lf 8389140541) (lf 1112477079225761818) (lf 8389140541) (lf 8389140541)) (node (lf 15906676963) (lf 6936642381429482881036) (lf 15906676963) (lf 15906676963)) (node (lf 141303956250849) (lf 6936768489915630878746) (lf 141303956250849) (lf 141303956250849))) (node (node (lf 4362346521) (lf 864785697729937448) (lf 4362346521) (lf 4362346521)) (node (lf 1867988) (lf 1071955129416925232) (lf 1867988) (lf 1867988)) (node (lf 1135039063399366828) (lf 8781541968785162420236) (lf 1135039063399366828) (lf 1135039063399366828)) (node (lf 3359035) (lf 8707755003485306273824) (lf 3359035) (lf 3359035))) (node (node (lf 130304007577765) (lf 9298276011418640646208) (lf 130304007577765) (lf 130304007577765)) (node (lf 14295916691) (lf 891789696731021320) (lf 14295916691) (lf 14295916691)) (node (lf 2056371) (lf 120952453414926) (lf 2056371) (lf 2056371)) (node (lf 3416479) (lf 1153024867290284074) (lf 3416479) (lf 3416479)))) (node (node (node (lf 79174300680324) (lf 756688309945958424) (lf 9445723872015111913552) (lf 79174300680324)) (node (lf 1515687) (lf 1112519959240359948) (lf 1515687) (lf 1515687)) (node (lf 1843297) (lf 1071953475719790600) (lf 1843297) (lf 1843297)) (node (lf 115457138711704186634747966) (lf 7305757411287486660628) (lf 115457138711704186634747966) (lf 115457138711704186634747966))) (node (node (lf 8043618172539877081226) (lf 774711505085333528) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 1135011022429913260) (lf 936847139521822752) (lf 1135011022429913260) (lf 1135011022429913260)) (node (lf 15503777959) (lf 8781343810401557757964) (lf 15503777959) (lf 15503777959)) (node (lf 3547567) (lf 8707755000186771390490) (lf 3547567) (lf 3547567))) (node (node (lf 8265006124671624741008) (lf 7896044225443127574568) (lf 8265006124671624741008) (lf 8265006124671624741008)) (node (lf 581641) (lf 1071960077420576828) (lf 581641) (lf 581641)) (node (lf 9372026984762366017710) (lf 9445804899425009385484) (lf 9372026984762366017710) (lf 9372026984762366017710)) (node (lf 3260747) (lf 936838887815594020) (lf 3260747) (lf 3260747))) (node (node (lf 26941189349391) (lf 135799081369608) (lf 26941189349391) (lf 26941189349391)) (node (lf 6376054807) (lf 120952453185544) (lf 6376054807) (lf 6376054807)) (node (lf 16980549861) (lf 1071960072789655566) (lf 16980549861) (lf 16980549861)) (node (lf 102264246198330) (lf 1071986461069115434) (lf 102264246198330) (lf 102264246198330))))) (node (node (node (node (lf 1204357) (lf 837756401438113822) (lf 9445723854422925869104) (lf 1204357)) (node (lf 62125695688745) (lf 96765009592328) (lf 62125695688745) (lf 62125695688745)) (node (lf 1794139) (lf 84665214124040) (lf 1794139) (lf 1794139)) (node (lf 8523833435) (lf 1071986461069115406) (lf 8523833435) (lf 8523833435))) (node (node (lf 1812111379) (lf 94569275457576) (lf 1812111379) (lf 1812111379)) (node (lf 12953526453) (lf 135804450734094) (lf 12953526453) (lf 12953526453)) (node (lf 141302345490653) (lf 999920069864292360) (lf 141302345490653) (lf 141302345490653)) (node (lf 70927023808609) (lf 8707863083279293595668) (lf 70927023808609) (lf 70927023808609))) (node (node (lf 6241624077) (lf 8855301930079440338968) (lf 6241624077) (lf 6241624077)) (node (lf 12819226783) (lf 1112510065246175268) (lf 12819226783) (lf 12819226783)) (node (lf 1925227) (lf 8781388846397831544844) (lf 1925227) (lf 1925227)) (node (lf 3490077) (lf 9445471644047699640352) (lf 3490077) (lf 3490077))) (node (node (lf 8412526040113757855906) (lf 837768498280611892) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 7449747535) (lf 1062963873282097232) (lf 7449747535) (lf 7449747535)) (node (lf 132507192107185) (lf 990876586591076366) (lf 132507192107185) (lf 132507192107185)) (node (lf 3408231) (lf 8117504231320823922724) (lf 3408231) (lf 3408231)))) (node (node (node (lf 10000375941) (lf 95669055479854) (lf 9445669817824467091516) (lf 10000375941)) (node (lf 8855301943827497320616) (lf 122053777408008) (lf 8855301943827497320616) (lf 8855301943827497320616)) (node (lf 68725987057749) (lf 990879885126008840) (lf 68725987057749) (lf 68725987057749)) (node (lf 70926889361469) (lf 7674566191972782178324) (lf 70926889361469) (lf 70926889361469))) (node (node (lf 10671546515) (lf 1116988374764159022) (lf 10671546515) (lf 10671546515)) (node (lf 1126004373065261234) (lf 1112485874916261908) (lf 1126004373065261234) (lf 1126004373065261234)) (node (lf 15772459235) (lf 846753699786244108) (lf 15772459235) (lf 15772459235)) (node (lf 141304359002305) (lf 7305649328194964455450) (lf 141304359002305) (lf 141304359002305))) (node (node (lf 122608365592731) (lf 9298275989428408090648) (lf 122608365592731) (lf 122608365592731)) (node (lf 141300197728417) (lf 130853897093162) (lf 141300197728417) (lf 141300197728417)) (node (lf 1639378441600868452) (lf 9445525676248111906828) (lf 1639378441600868452) (lf 1639378441600868452)) (node (lf 3211569) (lf 8781442900588476366880) (lf 3211569) (lf 3211569))) (node (node (lf 11879653543) (lf 1135043457082949752) (lf 11879653543) (lf 11879653543)) (node (lf 1513271053890756686) (lf 1071986465699643500) (lf 1513271053890756686) (lf 1513271053890756686)) (node (lf 141303419117745) (lf 792723697592205326) (lf 141303419117745) (lf 141303419117745)) (node (lf 3359091) (lf 936845484885409834) (lf 3359091) (lf 3359091)))) (node (node (node (lf 108862792450183) (lf 1117015862219309152) (lf 8191345269503022563398) (lf 108862792450183)) (node (lf 103916265447573) (lf 135799081615372) (lf 103916265447573) (lf 103916265447573)) (node (lf 105785658228184424395685918) (lf 108856349114376) (lf 105785658228184424395685918) (lf 105785658228184424395685918)) (node (lf 139104664527069) (lf 936830091722571796) (lf 139104664527069) (lf 139104664527069))) (node (node (lf 101165808427158) (lf 1144037460319125600) (lf 101165808427158) (lf 101165808427158)) (node (lf 139101174472891) (lf 806241100657721370) (lf 139101174472891) (lf 139101174472891)) (node (lf 15906676901) (lf 8707529812508821061644) (lf 15906676901) (lf 15906676901)) (node (lf 9482770506747171700960) (lf 8191147086930162090010) (lf 9482770506747171700960) (lf 9482770506747171700960))) (node (node (lf 88521357598865) (lf 7084333443002902364200) (lf 88521357598865) (lf 88521357598865)) (node (lf 15302557828) (lf 891816092325429308) (lf 15302557828) (lf 15302557828)) (node (lf 69826438291503) (lf 8707800028486463782924) (lf 69826438291503) (lf 69826438291503)) (node (lf 3522875) (lf 8707800039481580060704) (lf 3522875) (lf 3522875))) (node (node (lf 103915460010125) (lf 9371954913417183887446) (lf 103915460010125) (lf 103915460010125)) (node (lf 1744981) (lf 1062926485121237000) (lf 1744981) (lf 1744981)) (node (lf 9224480056518695862450) (lf 891809487940616206) (lf 9224480056518695862450) (lf 9224480056518695862450)) (node (lf 3383707) (lf 1062958370958917674) (lf 3383707) (lf 3383707)))) (node (node (node (lf 9961448981879698046982) (lf 954846693550620696) (lf 8781713142954398154832) (lf 9961448981879698046982)) (node (lf 1466535) (lf 135800021008398) (lf 1466535) (lf 1466535)) (node (lf 53332690051105) (lf 990895278289027080) (lf 53332690051105) (lf 53332690051105)) (node (lf 141304358887647) (lf 8707709960891962720276) (lf 141304358887647) (lf 141304358887647))) (node (node (lf 6241394715) (lf 8855193843688383250456) (lf 6241394715) (lf 6241394715)) (node (lf 4362592303) (lf 1071944679626792992) (lf 4362592303) (lf 4362592303)) (node (lf 16175128805) (lf 6936696424625011425292) (lf 16175128805) (lf 16175128805)) (node (lf 3227913) (lf 8191291202118238208026) (lf 3227913) (lf 3227913))) (node (node (lf 11208532131) (lf 9371783751342576058408) (lf 11208532131) (lf 11208532131)) (node (lf 745551) (lf 1153057306910392380) (lf 745551) (lf 745551)) (node (lf 9372022478413690945710) (lf 81366679191566) (lf 9372022478413690945710) (lf 9372022478413690945710)) (node (lf 3211601) (lf 7305703376888051138596) (lf 3211601) (lf 3211601))) (node (node (lf 61026184060943) (lf 98416222961672) (lf 61026184060943) (lf 61026184060943)) (node (lf 1108007568553951382) (lf 140746078404616) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 16443547829) (lf 999907975236206606) (lf 16443547829) (lf 16443547829)) (node (lf 125353990381668) (lf 8117414165925346115632) (lf 125353990381668) (lf 125353990381668)))))) (node (node (node (node (node (lf 286725) (lf 136349106659448) (lf 8117459201921619902512) (lf 286725)) (node (lf 61026049777679) (lf 87964353036296) (lf 61026049777679) (lf 61026049777679)) (node (lf 8120885333) (lf 792714901499052040) (lf 8120885333) (lf 8120885333)) (node (lf 2040055) (lf 999913472794427406) (lf 2040055) (lf 2040055))) (node (node (lf 97317584773261) (lf 1080947483117223960) (lf 9445732885811436437596) (lf 97317584773261)) (node (lf 1368215) (lf 12012830734) (lf 1368215) (lf 1368215)) (node (lf 53332689952801) (lf 936857579513495560) (lf 53332689952801) (lf 53332689952801)) (node (lf 9445881521099734106334) (lf 8191246162823429537812) (lf 9445881521099734106334) (lf 9445881521099734106334))) (node (node (lf 6241345549) (lf 1080958478770372632) (lf 6241345549) (lf 6241345549)) (node (lf 8523341883) (lf 806241101328810020) (lf 8523341883) (lf 8523341883)) (node (lf 16711999657) (lf 8707583855704349605900) (lf 16711999657) (lf 16711999657)) (node (lf 3293453) (lf 8781650062872800903194) (lf 3293453) (lf 3293453))) (node (node (lf 55528894308389) (lf 9371810772940340330536) (lf 55528894308389) (lf 55528894308389)) (node (lf 12175328519692063621130) (lf 1112510067527876678) (lf 12175328519692063621130) (lf 12175328519692063621130)) (node (lf 70926084202577) (lf 990873288056143886) (lf 70926084202577) (lf 70926084202577)) (node (lf 3277149) (lf 7305757420083579682852) (lf 3277149) (lf 3277149)))) (node (node (node (lf 1204363) (lf 1116979578335592478) (lf 9445804919216218685488) (lf 1204363)) (node (lf 1369155863667154984) (lf 108859637678088) (lf 1369155863667154984) (lf 1369155863667154984)) (node (lf 14832853203) (lf 990876586591076360) (lf 14832853203) (lf 14832853203)) (node (lf 16980598971) (lf 6493947549655459119124) (lf 16980598971) (lf 16980598971))) (node (node (lf 1220629) (lf 105564660170816) (lf 1220629) (lf 1220629)) (node (lf 16711688377) (lf 135805658841102) (lf 16711688377) (lf 16711688377)) (node (lf 141302345474257) (lf 1071978764487606280) (lf 141302345474257) (lf 141302345474257)) (node (lf 70926889590897) (lf 720660605593452570) (lf 70926889590897) (lf 70926889590897))) (node (node (lf 52229017165851) (lf 9150548914451132366872) (lf 52229017165851) (lf 52229017165851)) (node (lf 35738221944865) (lf 1153019921904435236) (lf 35738221944865) (lf 35738221944865)) (node (lf 15906726115) (lf 990868890009813004) (lf 15906726115) (lf 15906726115)) (node (lf 3227941) (lf 990879885126090784) (lf 3227941) (lf 3227941))) (node (node (lf 3154452519) (lf 1116998272247857216) (lf 3154452519) (lf 3154452519)) (node (lf 7449862223) (lf 1112519963803762768) (lf 7449862223) (lf 7449862223)) (node (lf 141303419363505) (lf 87963749056526) (lf 141303419363505) (lf 141303419363505)) (node (lf 3260781) (lf 8191345250811324891172) (lf 3260781) (lf 3260781)))) (node (node (node (lf 1351813) (lf 1008908580441292858) (lf 8707863105269526151228) (lf 1351813)) (node (lf 483379) (lf 130853897093128) (lf 483379) (lf 483379)) (node (lf 139103322218709) (lf 90162772344840) (lf 139103322218709) (lf 139103322218709)) (node (lf 114852565098911132447113276) (lf 738671705568083988) (lf 114852565098911132447113276) (lf 114852565098911132447113276))) (node (node (lf 13745439023113) (lf 1008911879311720512) (lf 13745439023113) (lf 13745439023113)) (node (lf 4362575931) (lf 936830094340128788) (lf 4362575931) (lf 4362575931)) (node (lf 1603345246266892386) (lf 1062926485121253388) (lf 1603345246266892386) (lf 1603345246266892386)) (node (lf 141304358772929) (lf 792718200034115610) (lf 141304358772929) (lf 141304358772929))) (node (node (lf 999903581552459926) (lf 9150341752166807830558) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 9445602264933595480224) (lf 891811144321777712) (lf 9445602264933595480224) (lf 9445602264933595480224)) (node (lf 132507057823917) (lf 8707709956493916209164) (lf 132507057823917) (lf 132507057823917)) (node (lf 3391797) (lf 8191201133424225517600) (lf 3391797) (lf 3391797))) (node (node (lf 10994520702000933650442) (lf 8265105211006091182126) (lf 10994520702000933650442) (lf 10994520702000933650442)) (node (lf 131956429430990) (lf 666609712007053320) (lf 131956429430990) (lf 131956429430990)) (node (lf 2056437) (lf 999889283538255886) (lf 2056437) (lf 2056437)) (node (lf 3424633) (lf 1153018270220419114) (lf 3424633) (lf 3424633)))) (node (node (node (lf 122891) (lf 1135039055815114819) (lf 8781650087062056714310) (lf 122891)) (node (lf 9002857885867424759956) (lf 936847138179645452) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 140202833862815) (lf 130849266024456) (lf 140202833862815) (lf 140202833862815)) (node (lf 9445872513900345131196) (lf 1153002877057581076) (lf 9445872513900345131196) (lf 9445872513900345131196))) (node (node (lf 32437673615379) (lf 1144050654458658936) (lf 32437673615379) (lf 32437673615379)) (node (lf 139101174472885) (lf 1071941381091909658) (lf 139101174472885) (lf 139101174472885)) (node (lf 16443547813) (lf 6493947545257412608012) (lf 16443547813) (lf 16443547813)) (node (lf 9482761497348356702400) (lf 8117414153830718210074) (lf 9482761497348356702400) (lf 9482761497348356702400))) (node (node (lf 106113677861009) (lf 7084360464600666636328) (lf 106113677861009) (lf 106113677861009)) (node (lf 126458200178887) (lf 1112503469786923068) (lf 126458200178887) (lf 126458200178887)) (node (lf 132507192090799) (lf 8781641047976964751372) (lf 132507192090799) (lf 132507192090799)) (node (lf 3440961) (lf 8781641058972081029152) (lf 3440961) (lf 3440961))) (node (node (lf 1062952877965025444) (lf 9298276037806919712880) (lf 1062952877965025444) (lf 1062952877965025444)) (node (lf 16443482325) (lf 87963077820424) (lf 16443482325) (lf 16443482325)) (node (lf 8389566549) (lf 1071953475719790606) (lf 8389566549) (lf 8389566549)) (node (lf 83572548526104) (lf 1071971067906097194) (lf 83572548526104) (lf 83572548526104))))) (node (node (node (node (lf 548871) (lf 783709902542848024) (lf 8117504237917893689392) (lf 548871)) (node (lf 1071961176731410598) (lf 90163376324616) (lf 1071961176731410598) (lf 1071961176731410598)) (node (lf 8120885273) (lf 990873288056143880) (lf 8120885273) (lf 8120885273)) (node (lf 13872528070710259515448) (lf 999920069864292366) (lf 13872528070710259515448) (lf 13872528070710259515448))) (node (node (lf 96767761850508) (lf 783713206245113886) (lf 9445804944504986124382) (lf 96767761850508)) (node (lf 1515577) (lf 108863664209934) (lf 1515577) (lf 1515577)) (node (lf 70925010313297) (lf 1071965570347876360) (lf 70925010313297) (lf 70925010313297)) (node (lf 9408965512754617893054) (lf 8117504222524730900500) (lf 9408965512754617893054) (lf 9408965512754617893054))) (node (node (lf 6241394709) (lf 7084333434206809341976) (lf 6241394709) (lf 6241394709)) (node (lf 12953575611) (lf 936838887815667748) (lf 12953575611) (lf 12953575611)) (node (lf 16712081577) (lf 6493992581253686394892) (lf 16712081577) (lf 16712081577)) (node (lf 3244303) (lf 6936714450018637217824) (lf 3244303) (lf 3244303))) (node (node (lf 10773348927598900822020) (lf 9372062974519473537064) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 1925339) (lf 1153030368271532102) (lf 1925339) (lf 1925339)) (node (lf 70926084186161) (lf 1153002877057400846) (lf 70926084186161) (lf 70926084186161)) (node (lf 3211615) (lf 8707709969688055742500) (lf 3211615) (lf 3211615)))) (node (node (node (lf 1089541) (lf 810740296400142376) (lf 8707755018878469062716) (lf 1089541)) (node (lf 97318390276241) (lf 114357195898888) (lf 97318390276241) (lf 97318390276241)) (node (lf 16846151899) (lf 1153006175592333320) (lf 16846151899) (lf 16846151899)) (node (lf 16846250171) (lf 8707556838504631844884) (lf 16846250171) (lf 16846250171))) (node (node (lf 810731505810817156) (lf 138550009004156) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 33539064422427) (lf 806232304161914900) (lf 33539064422427) (lf 33539064422427)) (node (lf 1153045214564942032) (lf 1153052355081388040) (lf 1153045214564942032) (lf 1153045214564942032)) (node (lf 70926621089889) (lf 7674566195271317061658) (lf 70926621089889) (lf 70926621089889))) (node (node (lf 52228882882575) (lf 8855446045267516456984) (lf 52228882882575) (lf 52228882882575)) (node (lf 96716463925156082222497824) (lf 108863664209962) (lf 96716463925156082222497824) (lf 96716463925156082222497824)) (node (lf 1126030764565946594) (lf 6936768482219049484300) (lf 1126030764565946594) (lf 1126030764565946594)) (node (lf 3162411) (lf 1153009474127347744) (lf 3162411) (lf 3162411))) (node (node (lf 15503581351) (lf 1008923975818674262) (lf 15503581351) (lf 15503581351)) (node (lf 14966989007) (lf 1071977664975962163) (lf 14966989007) (lf 14966989007)) (node (lf 16175177905) (lf 936836688792256526) (lf 16175177905) (lf 16175177905)) (node (lf 3211631) (lf 8707863092075386617892) (lf 3211631) (lf 3211631)))) (node (node (node (lf 2617319431) (lf 1116998270033264704) (lf 9445795918614033694780) (lf 2617319431)) (node (lf 1532083) (lf 806225706555179020) (lf 1532083) (lf 1532083)) (node (lf 138553297944788) (lf 990882084149297160) (lf 138553297944788) (lf 138553297944788)) (node (lf 139105067049149) (lf 7674584206371291693076) (lf 139105067049149) (lf 139105067049149))) (node (node (lf 1677893641) (lf 1144019868133081152) (lf 1677893641) (lf 1677893641)) (node (lf 8389107771) (lf 1071955127537877012) (lf 8389107771) (lf 8389107771)) (node (lf 15906676963) (lf 5903624713299868942348) (lf 15906676963) (lf 15906676963)) (node (lf 141304224686305) (lf 1062934181702877210) (lf 141304224686305) (lf 141304224686305))) (node (node (lf 6509830175) (lf 8855401012569777553438) (lf 6509830175) (lf 6509830175)) (node (lf 680003) (lf 999897535378866224) (lf 680003) (lf 680003)) (node (lf 1080994218402152620) (lf 8117459182130410602508) (lf 1080994218402152620) (lf 1080994218402152620)) (node (lf 3359031) (lf 7674737335355692335136) (lf 3359031) (lf 3359031))) (node (node (lf 90068884532267569981440010) (lf 9150666030031676768320) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 131956429430928) (lf 76968632614920) (lf 131956429430928) (lf 131956429430928)) (node (lf 2023635) (lf 103358119886862) (lf 2023635) (lf 2023635)) (node (lf 3219847) (lf 999902477677985834) (lf 3219847) (lf 3219847)))) (node (node (node (lf 1269899) (lf 1144050654123114616) (lf 8191345275000580702288) (lf 1269899)) (node (lf 93696104730989123072213014) (lf 1062947927746248716) (lf 93696104730989123072213014) (lf 93696104730989123072213014)) (node (lf 8265145767599913156766) (lf 990888681219162120) (lf 8265145767599913156766) (lf 8265145767599913156766)) (node (lf 9445872510601273245884) (lf 8191147083631627206676) (lf 9445872510601273245884) (lf 9445872510601273245884))) (node (node (lf 981871590588432522) (lf 8264852997332330070040) (lf 981871590588432522) (lf 981871590588432522)) (node (lf 9298023808194401697964) (lf 806241101060374560) (lf 9298023808194401697964) (lf 9298023808194401697964)) (node (lf 15504007367) (lf 8117261023746805940236) (lf 15504007367) (lf 15504007367)) (node (lf 3293443) (lf 9445579727140221845530) (lf 3293443) (lf 3293443))) (node (node (lf 864779649745617040) (lf 9371756729744811786280) (lf 864779649745617040) (lf 864779649745617040)) (node (lf 1035945575865442438) (lf 1112511166368432188) (lf 1035945575865442438) (lf 1035945575865442438)) (node (lf 140203773485231) (lf 9445732841830971326476) (lf 140203773485231) (lf 140203773485231)) (node (lf 3424585) (lf 9445795903220870905888) (lf 3424585) (lf 3424585))) (node (node (lf 8707709976289488437388) (lf 135805658841139) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 1098999269653364884) (lf 103358119657480) (lf 1098999269653364884) (lf 1098999269653364884)) (node (lf 16712114405) (lf 990895278289027086) (lf 16712114405) (lf 16712114405)) (node (lf 11543904395) (lf 1071977664975962154) (lf 11543904395) (lf 11543904395))))) (node (node (node (node (lf 77978150488493595035746308) (lf 1134990678310223896) (lf 9445669811227397324848) (lf 77978150488493595035746308)) (node (lf 130854635823270) (lf 16576233480) (lf 130854635823270) (lf 130854635823270)) (node (lf 991329) (lf 1153002877057400840) (lf 991329) (lf 991329)) (node (lf 2056315) (lf 1062971565098647566) (lf 2056315) (lf 2056315))) (node (node (lf 114361021759633) (lf 1116979578671136798) (lf 114361021759633) (lf 114361021759633)) (node (lf 4362543129) (lf 114357195898894) (lf 4362543129) (lf 4362543129)) (node (lf 8657838113) (lf 1062963868517138440) (lf 8657838113) (lf 8657838113)) (node (lf 70927023841377) (lf 9445669795834234535956) (lf 70927023841377) (lf 70927023841377))) (node (node (lf 4093812749) (lf 8264952076524132401176) (lf 4093812749) (lf 4093812749)) (node (lf 12819325103) (lf 990882084149420068) (lf 12819325103) (lf 12819325103)) (node (lf 136354878750888) (lf 8117306059743079727116) (lf 136354878750888) (lf 136354878750888)) (node (lf 3227925) (lf 8191093047033168429088) (lf 3227925) (lf 3227925))) (node (node (lf 125906229469349) (lf 1080959579624177710) (lf 125906229469349) (lf 125906229469349)) (node (lf 1695823) (lf 990906275217506384) (lf 1695823) (lf 1695823)) (node (lf 16175194349) (lf 792718200033984526) (lf 16175194349) (lf 16175194349)) (node (lf 3514795) (lf 8191246171619522560036) (lf 3514795) (lf 3514795)))) (node (node (node (lf 1409392645) (lf 1116985074618228776) (lf 8191291220809935880252) (lf 1409392645)) (node (lf 106114751733905) (lf 120954265763848) (lf 106114751733905) (lf 106114751733905)) (node (lf 1810525) (lf 846764694902669320) (lf 1810525) (lf 1810525)) (node (lf 68727732019293) (lf 6493974571253223391252) (lf 68727732019293) (lf 68727732019293))) (node (node (lf 10671562903) (lf 1008901983707070510) (lf 10671562903) (lf 10671562903)) (node (lf 105016045559963) (lf 1112479277846396948) (lf 105016045559963) (lf 105016045559963)) (node (lf 6913040483) (lf 738667307118739468) (lf 6913040483) (lf 6913040483)) (node (lf 116061638501487749844697152) (lf 738675004102967322) (lf 116061638501487749844697152) (lf 116061638501487749844697152))) (node (node (lf 122606352326807) (lf 9150666008041444212760) (lf 122606352326807) (lf 122606352326807)) (node (lf 141300197744801) (lf 135804450734122) (lf 141300197744801) (lf 141300197744801)) (node (lf 1639371844329750628) (lf 8191147079233580695564) (lf 1639371844329750628) (lf 1639371844329750628)) (node (lf 3309867) (lf 8117360113933724549152) (lf 3309867) (lf 3309867))) (node (node (lf 31338833158153) (lf 1144037462198173792) (lf 31338833158153) (lf 31338833158153)) (node (lf 16040845519) (lf 1071978764487606323) (lf 16040845519) (lf 16040845519)) (node (lf 17248952529) (lf 1071944679626637326) (lf 17248952529) (lf 17248952529)) (node (lf 3342703) (lf 9445795905419894161444) (lf 3342703) (lf 3342703)))) (node (node (node (lf 4764852231) (lf 1135023663659057236) (lf 8707800060372300988486) (lf 4764852231)) (node (lf 33538661720085) (lf 806234502648332300) (lf 33538661720085) (lf 33538661720085)) (node (lf 105785658228184424664186958) (lf 1153011673150554120) (lf 105785658228184424664186958) (lf 105785658228184424664186958)) (node (lf 141304224653533) (lf 9445471637450629873684) (lf 141304224653533) (lf 141304224653533))) (node (node (lf 87971199107220) (lf 1080987065535823968) (lf 87971199107220) (lf 87971199107220)) (node (lf 8389107765) (lf 806234503587856410) (lf 8389107765) (lf 8389107765)) (node (lf 15369789605) (lf 7305577262904345001996) (lf 15369789605) (lf 15369789605)) (node (lf 141303956250817) (lf 7305703371390492999706) (lf 141303956250817) (lf 141303956250817))) (node (node (lf 6510092321) (lf 1080958479844114472) (lf 6510092321) (lf 6510092321)) (node (lf 1736836) (lf 1112519961656279088) (lf 1736836) (lf 1736836)) (node (lf 1957999) (lf 9445624755439914237964) (lf 1957999) (lf 1957999)) (node (lf 3391803) (lf 8781541979780278698016) (lf 3391803) (lf 3391803))) (node (node (lf 103915728511117) (lf 9372062987713613070400) (lf 103915728511117) (lf 103915728511117)) (node (lf 14698602707) (lf 936825693675814920) (lf 14698602707) (lf 14698602707)) (node (lf 1859795) (lf 129749620178958) (lf 1859795) (lf 1859795)) (node (lf 3441021) (lf 936857579513495594) (lf 3441021) (lf 3441021)))) (node (node (node (lf 774698310208405636) (lf 94568201715736) (lf 8707863116264642429008) (lf 774698310208405636)) (node (lf 1515671) (lf 1153019920293822476) (lf 1515671) (lf 1515671)) (node (lf 6510338141) (lf 1153018270220419080) (lf 6510338141) (lf 6510338141)) (node (lf 115457138711704186634616894) (lf 7674692292762348781588) (lf 115457138711704186634616894) (lf 115457138711704186634616894))) (node (node (lf 2214813717) (lf 6420223625954293252120) (lf 2214813717) (lf 2214813717)) (node (lf 1135012671898681516) (lf 1112503467907874848) (lf 1135012671898681516) (lf 1135012671898681516)) (node (lf 131407143526599) (lf 6051252709085342334988) (lf 131407143526599) (lf 131407143526599)) (node (lf 3383707) (lf 8781541976481743814682) (lf 3383707) (lf 3383707))) (node (node (lf 1008911880453030032) (lf 8264979106917989695528) (lf 1008911880453030032) (lf 1008911880453030032)) (node (lf 663561) (lf 1153024867290284083) (lf 663561) (lf 663561)) (node (lf 8855513644349823500462) (lf 693635708220506126) (lf 8855513644349823500462) (lf 8855513644349823500462)) (node (lf 3293515) (lf 990882084149346340) (lf 3293515) (lf 3293515))) (node (node (lf 61026184060971) (lf 12012601352) (lf 61026184060971) (lf 61026184060971)) (node (lf 122609976631495) (lf 122052099031048) (lf 122609976631495) (lf 122609976631495)) (node (lf 16980549845) (lf 1153024867290284046) (lf 16980549845) (lf 16980549845)) (node (lf 105562781081664) (lf 1153052355081388074) (lf 105562781081664) (lf 105562781081664))))) (node (node (node (node (lf 1335429) (lf 864777999202385950) (lf 8781650074967428808752) (lf 1335429)) (node (lf 62126769446953) (lf 135801497583624) (lf 62126769446953) (lf 62126769446953)) (node (lf 6376104027) (lf 792718200033984520) (lf 6376104027) (lf 6376104027)) (node (lf 8523833403) (lf 1153051255569743886) (lf 8523833403) (lf 8523833403))) (node (node (lf 10403094675) (lf 783718703803252776) (lf 10403094675) (lf 10403094675)) (node (lf 12416622761) (lf 122057803939854) (lf 12416622761) (lf 12416622761)) (node (lf 123710025212065) (lf 1062970465587003400) (lf 123710025212065) (lf 123710025212065)) (node (lf 70927023808577) (lf 8781650059574266019860) (lf 70927023808577) (lf 70927023808577))) (node (node (lf 10478164998020239933460) (lf 9371810764144247308312) (lf 10478164998020239933460) (lf 10478164998020239933460)) (node (lf 17114325167) (lf 1062947929356861476) (lf 17114325167) (lf 17114325167)) (node (lf 7449976939) (lf 9445471633052583362572) (lf 7449976939) (lf 7449976939)) (node (lf 3211553) (lf 792721498568998944) (lf 3211553) (lf 3211553))) (node (node (lf 8412490009117514285188) (lf 1080962878159061044) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 5436465167) (lf 1112518864292118608) (lf 5436465167) (lf 5436465167)) (node (lf 17248952559) (lf 1062934181702746126) (lf 17248952559) (lf 17248952559)) (node (lf 3457383) (lf 8191291207615796346916) (lf 3457383) (lf 3457383)))) (node (node (node (lf 11074117765) (lf 123156846174304) (lf 8191345264005464424508) (lf 11074117765)) (node (lf 8855301943827497320592) (lf 135804584968200) (lf 8855301943827497320592) (lf 8855301943827497320592)) (node (lf 8389402717) (lf 999887084514967560) (lf 8389402717) (lf 8389402717)) (node (lf 68727329366109) (lf 8117288049742616723476) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 14429642899) (lf 1135002773273673774) (lf 14429642899) (lf 14429642899)) (node (lf 9224227824150620029082) (lf 846775146168942612) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 15772475619) (lf 891789696731037708) (lf 15772475619) (lf 15772475619)) (node (lf 141304358969585) (lf 7674584209669826576410) (lf 141304358969585) (lf 141304358969585))) (node (node (lf 855771900802187414) (lf 9372062965723380514840) (lf 855771900802187414) (lf 855771900802187414)) (node (lf 141300197695649) (lf 135805658841130) (lf 141300197695649) (lf 141300197695649)) (node (lf 139104396091627) (lf 7305757406889440149516) (lf 139104396091627) (lf 139104396091627)) (node (lf 3244337) (lf 9445525687243228184608) (lf 3244337) (lf 3244337))) (node (node (lf 101716705222821) (lf 1144050656337707128) (lf 101716705222821) (lf 101716705222821)) (node (lf 132506252353743) (lf 1112519965682810988) (lf 132506252353743) (lf 132506252353743)) (node (lf 9445818464107209818288) (lf 846766893925957646) (lf 9445818464107209818288) (lf 9445818464107209818288)) (node (lf 3539315) (lf 990888681219162154) (lf 3539315) (lf 3539315)))) (node (node (node (lf 2751537159) (lf 1135030260728823904) (lf 8707854103567829532742) (lf 2751537159)) (node (lf 101716973625493) (lf 806241099718197260) (lf 101716973625493) (lf 101716973625493)) (node (lf 123710025195735) (lf 114354578341896) (lf 123710025195735) (lf 123710025195735)) (node (lf 139104664527037) (lf 990873288056324116) (lf 139104664527037) (lf 139104664527037))) (node (node (lf 101165808427156) (lf 1117024658647875696) (lf 101165808427156) (lf 101165808427156)) (node (lf 103916399665325) (lf 846775146571595802) (lf 103916399665325) (lf 103916399665325)) (node (lf 2007269) (lf 8781316788803793485836) (lf 2007269) (lf 2007269)) (node (lf 9482770506747171700928) (lf 8781442897289941483546) (lf 9482770506747171700928) (lf 9482770506747171700928))) (node (node (lf 106113677910169) (lf 8264925063722461151272) (lf 106113677910169) (lf 106113677910169)) (node (lf 1630279) (lf 1112497972228702268) (lf 1630279) (lf 1630279)) (node (lf 110621361578709332567834702) (lf 8781587004781436207116) (lf 110621361578709332567834702) (lf 110621361578709332567834702)) (node (lf 3277117) (lf 8781587015776552484896) (lf 3277117) (lf 3277117))) (node (node (lf 130304812884133) (lf 9150666042126304673878) (lf 130304812884133) (lf 130304812884133)) (node (lf 6241820693) (lf 1071933684510195720) (lf 6241820693) (lf 6241820693)) (node (lf 8389599349) (lf 936845484885409806) (lf 8389599349) (lf 8389599349)) (node (lf 3408255) (lf 1071965570347876394) (lf 3408255) (lf 3408255)))) (node (node (node (lf 9961593097067773902854) (lf 963853892805378072) (lf 9445795929609149972560) (lf 9961593097067773902854)) (node (lf 1466519) (lf 98417028366350) (lf 1466519) (lf 1466519)) (node (lf 6510338129) (lf 999902477677985800) (lf 6510338129) (lf 6510338129)) (node (lf 141304358887615) (lf 8781496937186935144468) (lf 141304358887615) (lf 141304358887615))) (node (node (lf 1812111373) (lf 9150341748868272947224) (lf 1812111373) (lf 1812111373)) (node (lf 4362592287) (lf 1071955128343183392) (lf 4362592287) (lf 4362592287)) (node (lf 16711999717) (lf 7305631306099873546252) (lf 16711999717) (lf 16711999717)) (node (lf 3178765) (lf 8707800036183045177370) (lf 3178765) (lf 3178765))) (node (node (lf 15235063971) (lf 7822284270745919422504) (lf 15235063971) (lf 15235063971)) (node (lf 876623) (lf 936857586157355078) (lf 876623) (lf 876623)) (node (lf 1974385) (lf 792714901499052046) (lf 1974385) (lf 1974385)) (node (lf 3293521) (lf 7674638258362913259556) (lf 3293521) (lf 3293521))) (node (node (lf 61026049810471) (lf 81371846574088) (lf 61026049810471) (lf 61026049810471)) (node (lf 1108003719927611542) (lf 693635708220506120) (lf 1108003719927611542) (lf 1108003719927611542)) (node (lf 16443416757) (lf 1062958370958917646) (lf 16443416757) (lf 16443416757)) (node (lf 126453502009446) (lf 8191201142220318539824) (lf 126453502009446) (lf 126453502009446)))))) (node (node (node (node (node (lf 548869) (lf 138548129915004) (lf 8191246178216592326704) (lf 548869)) (node (lf 131403519221927) (lf 98417028366344) (lf 131403519221927) (lf 131403519221927)) (node (lf 794711) (lf 846758097832804360) (lf 794711) (lf 794711)) (node (lf 2089207) (lf 1062963868517138446) (lf 2089207) (lf 2089207))) (node (node (lf 114909770817677) (lf 1116976280136253464) (lf 8781713149551467921500) (lf 114909770817677)) (node (lf 2023591) (lf 98418102239246) (lf 2023591) (lf 2023591)) (node (lf 6510321745) (lf 990900775847247880) (lf 6510321745) (lf 6510321745)) (node (lf 9445881521099734106302) (lf 8707754996888236507156) (lf 9445881521099734106302) (lf 9445881521099734106302))) (node (node (lf 6241624091) (lf 1116987275789402136) (lf 6241624091) (lf 6241624091)) (node (lf 4228243487) (lf 1112485875990003748) (lf 4228243487) (lf 4228243487)) (node (lf 16712081637) (lf 8781370831999322030092) (lf 16712081637) (lf 16712081637)) (node (lf 3326221) (lf 8781713113267584204826) (lf 3326221) (lf 3326221))) (node (node (lf 10773132748219717271556) (lf 9150593959243499175976) (lf 10773132748219717271556) (lf 10773132748219717271556)) (node (lf 1794255) (lf 1062958375723958342) (lf 1794255) (lf 1794255)) (node (lf 70926084202545) (lf 999880487445102606) (lf 70926084202545) (lf 70926084202545)) (node (lf 3293533) (lf 7674692301558441803812) (lf 3293533) (lf 3293533)))) (node (node (node (lf 1335435) (lf 1134993976845107230) (lf 7674737350748855124028) (lf 1335435)) (node (lf 106114751783085) (lf 135802974158856) (lf 106114751783085) (lf 106114751783085)) (node (lf 16846135515) (lf 999883785980035080) (lf 16846135515) (lf 16846135515)) (node (lf 17114816747) (lf 6936669407425293664276) (lf 17114816747) (lf 17114816747))) (node (node (lf 29138736029715) (lf 117659288076374) (lf 29138736029715) (lf 29138736029715)) (node (lf 12416524441) (lf 140749501890574) (lf 12416524441) (lf 12416524441)) (node (lf 123709890896033) (lf 1153043558988234760) (lf 123709890896033) (lf 123709890896033)) (node (lf 70926889590881) (lf 6493974574551758274586) (lf 70926889590881) (lf 70926889590881))) (node (node (lf 34636831121423) (lf 9298122867041077215256) (lf 34636831121423) (lf 34636831121423)) (node (lf 70922862567473) (lf 98418102239274) (lf 70922862567473) (lf 70922862567473)) (node (lf 16846266603) (lf 1062926485121482764) (lf 16846266603) (lf 16846266603)) (node (lf 3309861) (lf 999887084515049504) (lf 3309861) (lf 3309861))) (node (node (lf 6912548903) (lf 1135012670757371968) (lf 6912548903) (lf 6912548903)) (node (lf 6375989263) (lf 1153035865829670992) (lf 6375989263) (lf 6375989263)) (node (lf 132507191877809) (lf 792721498568917006) (lf 132507191877809) (lf 132507191877809)) (node (lf 3309933) (lf 8707854084876131860516) (lf 3309933) (lf 3309933)))) (node (node (node (lf 1105927) (lf 1008911878976176192) (lf 8781650081564498575420) (lf 1105927)) (node (lf 417827) (lf 135805658841096) (lf 417827) (lf 417827)) (node (lf 1135030266232520916) (lf 792723697592205320) (lf 1135030266232520916) (lf 1135030266232520916)) (node (lf 141304224768221) (lf 6493992585651732906004) (lf 141304224768221) (lf 141304224768221))) (node (node (lf 1677910025) (lf 1080969473349779520) (lf 1677910025) (lf 1677910025)) (node (lf 68723839311931) (lf 990890334245060628) (lf 68723839311931) (lf 68723839311931)) (node (lf 1603340847750594596) (lf 1071933684510212108) (lf 1603340847750594596) (lf 1603340847750594596)) (node (lf 141304224751857) (lf 891797393312661530) (lf 141304224751857) (lf 141304224751857))) (node (node (lf 1318945) (lf 8264925058224903012382) (lf 1318945) (lf 1318945)) (node (lf 9445602264933327044768) (lf 936847140595564592) (lf 9445602264933327044768) (lf 9445602264933327044768)) (node (lf 139104396091565) (lf 8781496932788888633356) (lf 139104396091565) (lf 139104396091565)) (node (lf 3424565) (lf 8707709967489032486944) (lf 3424565) (lf 3424565))) (node (node (lf 10994736874783047434250) (lf 8855446057362144362542) (lf 10994736874783047434250) (lf 10994736874783047434250)) (node (lf 123159329751184) (lf 693631310173929480) (lf 123159329751184) (lf 123159329751184)) (node (lf 2007267) (lf 1062939679260966926) (lf 2007267) (lf 2007267)) (node (lf 3449251) (lf 891816085010481194) (lf 3449251) (lf 3449251)))) (node (node (node (lf 221195) (lf 1144046256076603504) (lf 9445732873716808532038) (lf 221195)) (node (lf 9002839869819446395028) (lf 1112503466565697548) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 140202699612375) (lf 846773490995822600) (lf 140202699612375) (lf 140202699612375)) (node (lf 9445872513900345000124) (lf 6936768486617095995412) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 50031738707987) (lf 1144052853481914492) (lf 50031738707987) (lf 50031738707987)) (node (lf 139101174472877) (lf 806234503990509600) (lf 139101174472877) (lf 139101174472877)) (node (lf 1892455) (lf 6936669403027247153164) (lf 1892455) (lf 1892455)) (node (lf 3162371) (lf 8191201130125690634266) (lf 3162371) (lf 3162371))) (node (node (lf 123705863905425) (lf 8264952085320225423400) (lf 123705863905425) (lf 123705863905425)) (node (lf 117661570228358) (lf 990895284127760444) (lf 117661570228358) (lf 117661570228358)) (node (lf 132507192058063) (lf 9445723834631716569100) (lf 132507192058063) (lf 132507192058063)) (node (lf 3547567) (lf 8707863089876363362336) (lf 3547567) (lf 3547567))) (node (node (lf 1062946280693858444) (lf 9372063014101892137072) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 14832803989) (lf 90162369511432) (lf 14832803989) (lf 14832803989)) (node (lf 8389566517) (lf 1153018270220419086) (lf 8389566517) (lf 8389566517)) (node (lf 86871083409438) (lf 1153035862406725674) (lf 86871083409438) (lf 86871083409438))))) (node (node (node (node (lf 286731) (lf 1008889888743620632) (lf 8191291214212866113584) (lf 286731)) (node (lf 130853696299174) (lf 98417296834568) (lf 130853696299174) (lf 130853696299174)) (node (lf 794709) (lf 999880487445102600) (lf 794709) (lf 794709)) (node (lf 17249018101) (lf 1062970465587003406) (lf 17249018101) (lf 17249018101))) (node (node (lf 114359947894924) (lf 837756401773658142) (lf 114359947894924) (lf 114359947894924)) (node (lf 4362543157) (lf 135802974158862) (lf 4362543157) (lf 4362543157)) (node (lf 53332555735073) (lf 1153030364848504840) (lf 53332555735073) (lf 53332555735073)) (node (lf 2105473) (lf 8191291198819703324692) (lf 2105473) (lf 2105473))) (node (node (lf 4093911053) (lf 8264925054926368129048) (lf 4093911053) (lf 4093911053)) (node (lf 12953575599) (lf 936847139790258212) (lf 12953575599) (lf 12953575599)) (node (lf 136355549855972) (lf 6936714439023520940044) (lf 136355549855972) (lf 136355549855972)) (node (lf 3260687) (lf 7305649331493499338784) (lf 3260687) (lf 3260687))) (node (node (lf 10773348927599102173188) (lf 9372080988917983051816) (lf 10773348927599102173188) (lf 10773348927599102173188)) (node (lf 1794187) (lf 1153057307581481030) (lf 1794187) (lf 1794187)) (node (lf 62129722499121) (lf 720660604922314766) (lf 62129722499121) (lf 62129722499121)) (node (lf 3277151) (lf 9445579732637779984420) (lf 3277151) (lf 3277151)))) (node (node (node (lf 872488965) (lf 864783491727163403) (lf 8781541995173441486908) (lf 872488965)) (node (lf 106114751766673) (lf 135803645329416) (lf 106114751766673) (lf 106114751766673)) (node (lf 14967070875) (lf 738678302235164680) (lf 14967070875) (lf 14967070875)) (node (lf 16846119099) (lf 8781343814799604269076) (lf 16846119099) (lf 16846119099))) (node (node (lf 954846693886673028) (lf 810743600102408238) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 94905178124558541550665770) (lf 738671706172063764) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 1013431976714698912) (lf 666609712007069708) (lf 1013431976714698912) (lf 1013431976714698912)) (node (lf 70926621089857) (lf 8117288053041151606810) (lf 70926621089857) (lf 70926621089857))) (node (node (lf 88521357615255) (lf 9150593950447406153752) (lf 88521357615255) (lf 88521357615255)) (node (lf 96718788228421268288241712) (lf 114361222430762) (lf 96718788228421268288241712) (lf 96718788228421268288241712)) (node (lf 1941613) (lf 7305703363693911605260) (lf 1941613) (lf 1941613)) (node (lf 3195179) (lf 6936768493214165762080) (lf 3195179) (lf 3195179))) (node (node (lf 1384489) (lf 1080981569856733270) (lf 1384489) (lf 1384489)) (node (lf 16040730831) (lf 1071977669606621276) (lf 16040730831) (lf 16040730831)) (node (lf 141303419347153) (lf 990879885126008846) (lf 141303419347153) (lf 141303419347153)) (node (lf 3260783) (lf 8781650068370359042084) (lf 3260783) (lf 3260783)))) (node (node (node (lf 4764803079) (lf 1135012668542779456) (lf 9445804925813288452156) (lf 4764803079)) (node (lf 1466531) (lf 806229005090111500) (lf 1466531) (lf 1466531)) (node (lf 138553499295956) (lf 999889283538255880) (lf 138553499295956) (lf 138553499295956)) (node (lf 141304224719085) (lf 8117306064141126238228) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 2214797321) (lf 963886878154211412) (lf 2214797321) (lf 2214797321)) (node (lf 4362575925) (lf 1112519959777230868) (lf 4362575925) (lf 4362575925)) (node (lf 1876195) (lf 6051198665889813790732) (lf 1876195) (lf 1876195)) (node (lf 141304224686273) (lf 1071941381091835930) (lf 141304224686273) (lf 141304224686273))) (node (node (lf 35736342749209) (lf 9371909846634584522782) (lf 35736342749209) (lf 35736342749209)) (node (lf 811075) (lf 1062947930162167856) (lf 811075) (lf 811075)) (node (lf 1135039063399415980) (lf 8191246158425383026700) (lf 1135039063399415980) (lf 1135039063399415980)) (node (lf 3424567) (lf 8117459193125526880288) (lf 3424567) (lf 3424567))) (node (node (lf 103915728511141) (lf 9298239982621621616704) (lf 103915728511141) (lf 103915728511141)) (node (lf 14430150867) (lf 792710503452475400) (lf 14430150867) (lf 14430150867)) (node (lf 2056419) (lf 108856349114382) (lf 2056419) (lf 2056419)) (node (lf 3375485) (lf 1062952873400696874) (lf 3375485) (lf 3375485)))) (node (node (node (lf 1155085) (lf 1144052853146370172) (lf 8707854109065387671632) (lf 1155085)) (node (lf 1515699) (lf 1071933684510515212) (lf 1515699) (lf 1515699)) (node (lf 9371954918371161129118) (lf 999895880608120840) (lf 9371954918371161129118) (lf 9371954918371161129118)) (node (lf 2089087) (lf 8781442893991406600212) (lf 2089087) (lf 2089087))) (node (node (lf 981886983952621706) (lf 8855148807692109463576) (lf 981886983952621706) (lf 981886983952621706)) (node (lf 1135012671898730676) (lf 891811143248035872) (lf 1135012671898730676) (lf 1135012671898730676)) (node (lf 16040911047) (lf 8191048000041778364428) (lf 16040911047) (lf 16040911047)) (node (lf 3318163) (lf 7674737332057157451802) (lf 3318163) (lf 3318163))) (node (node (lf 1008894837821472912) (lf 7084387486198430908456) (lf 1008894837821472912) (lf 1008894837821472912)) (node (lf 663623) (lf 1062952878165819452) (lf 663623) (lf 663623)) (node (lf 140203773255855) (lf 8781713105571002810380) (lf 140203773255855) (lf 140203773255855)) (node (lf 3162443) (lf 792723697592254500) (lf 3162443) (lf 3162443))) (node (node (lf 1433647) (lf 76969236594696) (lf 1433647) (lf 1433647)) (node (lf 1761367) (lf 108856348885000) (lf 1761367) (lf 1761367)) (node (lf 16712114389) (lf 999902477677985806) (lf 16712114389) (lf 16712114389)) (node (lf 95667176431662) (lf 1153042459476590634) (lf 95667176431662) (lf 95667176431662))))) (node (node (node (node (lf 1106053) (lf 1143997877564981272) (lf 8707854091473201627184) (lf 1106053)) (node (lf 1450033) (lf 96760446189576) (lf 1450033) (lf 1450033)) (node (lf 794649) (lf 720660604922314760) (lf 794649) (lf 794649)) (node (lf 8523849851) (lf 1071978764487606286) (lf 8523849851) (lf 8523849851))) (node (node (lf 936845490254913676) (lf 1134993977180651550) (lf 936845490254913676) (lf 936845490254913676)) (node (lf 8120705081) (lf 135803645329422) (lf 8120705081) (lf 8120705081)) (node (lf 70925010214945) (lf 1071971067906097160) (lf 70925010214945) (lf 70925010214945)) (node (lf 70927023841345) (lf 8707854076080038838292) (lf 70927023841345) (lf 70927023841345))) (node (node (lf 6241296397) (lf 8264979098121896673304) (lf 6241296397) (lf 6241296397)) (node (lf 12819325087) (lf 990890335318802468) (lf 12819325087) (lf 12819325087)) (node (lf 136355549855912) (lf 8191093036038052151308) (lf 136355549855912) (lf 136355549855912)) (node (lf 3277077) (lf 8707601881097975398432) (lf 3277077) (lf 3277077))) (node (node (lf 125906229502117) (lf 1116988376643207214) (lf 125906229502117) (lf 125906229502117)) (node (lf 5436465223) (lf 999913478498795600) (lf 5436465223) (lf 5436465223)) (node (lf 141303419363565) (lf 891797393312530446) (lf 141303419363565) (lf 141303419363565)) (node (lf 3391845) (lf 8707755005684329529380) (lf 3391845) (lf 3391845)))) (node (node (node (lf 2483134469) (lf 1134999473395925003) (lf 8707800054874742849596) (lf 2483134469)) (node (lf 132503030800529) (lf 135804450734088) (lf 132503030800529) (lf 132503030800529)) (node (lf 6510321755) (lf 891800691847462920) (lf 6510321755) (lf 6510321755)) (node (lf 70926889492573) (lf 6936696429023057936404) (lf 70926889492573) (lf 70926889492573))) (node (node (lf 10268893319) (lf 1026916382216585262) (lf 10268893319) (lf 10268893319)) (node (lf 138001394393243) (lf 98416223141908) (lf 138001394393243) (lf 138001394393243)) (node (lf 7181475939) (lf 76968632631308) (lf 7181475939) (lf 7181475939)) (node (lf 141304359002353) (lf 6493992588950267789338) (lf 141304359002353) (lf 141304359002353))) (node (node (lf 122608365609119) (lf 9298239960631389061144) (lf 122608365609119) (lf 122608365609119)) (node (lf 106115557105825) (lf 129754385449002) (lf 106115557105825) (lf 106115557105825)) (node (lf 1639378441600868458) (lf 8707655913298387664908) (lf 1639378441600868458) (lf 1639378441600868458)) (node (lf 3326251) (lf 8191147090228696973344) (lf 3326251) (lf 3326251))) (node (node (lf 10920724719606218145828) (lf 1117024660526923888) (lf 10920724719606218145828) (lf 10920724719606218145828)) (node (lf 1712209) (lf 1071978769118249054) (lf 1712209) (lf 1712209)) (node (lf 17248952497) (lf 1153009474127265806) (lf 17248952497) (lf 17248952497)) (node (lf 3457393) (lf 9445804912619148918820) (lf 3457393) (lf 3457393)))) (node (node (node (lf 13355901063) (lf 1135024763170685014) (lf 8781587036667273412678) (lf 13355901063)) (node (lf 93091568025198314593337380) (lf 1112479277309526028) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 105784551419033653416149022) (lf 96760244813832) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (node (lf 141304224653501) (lf 792714901499232276) (lf 141304224653501) (lf 141304224653501))) (node (node (lf 828750302635278484) (lf 1117015862554853472) (lf 828750302635278484) (lf 828750302635278484)) (node (lf 11658900736126696767540) (lf 1112479278249050138) (lf 11658900736126696767540) (lf 11658900736126696767540)) (node (lf 16443613413) (lf 7674512144379207122956) (lf 16443613413) (lf 16443613413)) (node (lf 141303956119745) (lf 7674638252865355120666) (lf 141303956119745) (lf 141303956119745))) (node (node (lf 53330676293657) (lf 1144008874627416104) (lf 53330676293657) (lf 53330676293657)) (node (lf 1867908) (lf 1153019922709741616) (lf 1867908) (lf 1867908)) (node (lf 69826572574823) (lf 8117504218126684389388) (lf 69826572574823) (lf 69826572574823)) (node (lf 3440955) (lf 9445624766435030515744) (lf 3440955) (lf 3440955))) (node (node (lf 130304812916909) (lf 9372081002112122585152) (lf 130304812916909) (lf 130304812916909)) (node (lf 14430134419) (lf 990868890009567240) (lf 14430134419) (lf 14430134419)) (node (lf 1859763) (lf 130849266024462) (lf 1859763) (lf 1859763)) (node (lf 3539325) (lf 990900775847247914) (lf 3539325) (lf 3539325)))) (node (node (node (lf 94567664820362) (lf 783709907710230552) (lf 8781650092559614853200) (lf 94567664820362)) (node (lf 2023609) (lf 98416222961678) (lf 2023609) (lf 2023609)) (node (lf 53332690051153) (lf 891816085010481160) (lf 53332690051153) (lf 53332690051153)) (node (lf 141304358985967) (lf 8117414150532183326740) (lf 141304358985967) (lf 141304358985967))) (node (node (lf 2214813709) (lf 8264898033328603856920) (lf 2214813709) (lf 2214813709)) (node (lf 1564735) (lf 990890335050367008) (lf 1564735) (lf 1564735)) (node (lf 131407143297191) (lf 720652909012058124) (lf 131407143297191) (lf 131407143297191)) (node (lf 3178761) (lf 9445624763136495632410) (lf 3178761) (lf 3178761))) (node (node (lf 2885984291) (lf 9150422822457658785832) (lf 2885984291) (lf 2885984291)) (node (lf 180325276237832) (lf 1153024870713393212) (lf 180325276237832) (lf 180325276237832)) (node (lf 9372026984762365821102) (lf 720657306387382286) (lf 9372026984762365821102) (lf 9372026984762365821102)) (node (lf 3342667) (lf 999889283538305060) (lf 3342667) (lf 3342667))) (node (node (lf 61026184060967) (lf 16576004104) (lf 61026184060967) (lf 61026184060967)) (node (lf 122609976533143) (lf 129749619949576) (lf 122609976533143) (lf 122609976533143)) (node (lf 16980549813) (lf 936857579513495566) (lf 16980549813) (lf 16980549813)) (node (lf 117657408987222) (lf 7305757426680649449520) (lf 117657408987222) (lf 117657408987222))))) (node (node (node (node (lf 1138823) (lf 1008893187278503966) (lf 9445732861622180626480) (lf 1138823)) (node (lf 11216124835161333678120) (lf 103366105989128) (lf 11216124835161333678120) (lf 11216124835161333678120)) (node (lf 6241869851) (lf 846761396367736840) (lf 6241869851) (lf 6241869851)) (node (lf 17114833147) (lf 1153052355081388046) (lf 17114833147) (lf 17114833147))) (node (node (lf 14161191059) (lf 1008898685172187176) (lf 14161191059) (lf 14161191059)) (node (lf 12416622745) (lf 122053777408014) (lf 12416622745) (lf 12416622745)) (node (lf 141302345490641) (lf 1071977664975962120) (lf 141302345490641) (lf 141302345490641)) (node (lf 70927023743073) (lf 8781713109969049321492) (lf 70927023743073) (lf 70927023743073))) (node (node (lf 10478164998020239933452) (lf 9371900836136794882072) (lf 10478164998020239933452) (lf 10478164998020239933452)) (node (lf 17114325151) (lf 1112518861339328548) (lf 17114325151) (lf 17114325151)) (node (lf 7315742763) (lf 792710503452721164) (lf 7315742763) (lf 7315742763)) (node (lf 3277089) (lf 846764694902751264) (lf 3277089) (lf 3277089))) (node (node (lf 8412526037914533249156) (lf 1135006073687605300) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 6375989319) (lf 1071971067906097203) (lf 6375989319) (lf 6375989319)) (node (lf 16175194321) (lf 1071941381091704846) (lf 16175194321) (lf 16175194321)) (node (lf 3178861) (lf 8707800041680603316260) (lf 3178861) (lf 3178861)))) (node (node (node (lf 1155205) (lf 131952938975299) (lf 8707854098070271393852) (lf 1155205)) (node (lf 8855301943827363070096) (lf 129754385448968) (lf 8855301943827363070096) (lf 8855301943827363070096)) (node (lf 8389369941) (lf 1062937480237678600) (lf 8389369941) (lf 8389369941)) (node (lf 68726792364093) (lf 8191075026037589147668) (lf 68726792364093) (lf 68726792364093))) (node (node (lf 10671546503) (lf 1144009972528431150) (lf 10671546503) (lf 10671546503)) (node (lf 1126004372998078618) (lf 1112497969544347668) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 15772442787) (lf 936825693675831308) (lf 15772442787) (lf 15772442787)) (node (lf 141304358969569) (lf 8117306067439661121562) (lf 141304358969569) (lf 141304358969569))) (node (node (lf 999887088878043286) (lf 9372080980121890029592) (lf 999887088878043286) (lf 999887088878043286)) (node (lf 141300197630113) (lf 140749501890602) (lf 141300197630113) (lf 141300197630113)) (node (lf 132507057873069) (lf 7674692288364302270476) (lf 132507057873069) (lf 132507057873069)) (node (lf 3309873) (lf 7305757417884556427296) (lf 3309873) (lf 3309873))) (node (node (lf 11879653541) (lf 1144052855360962684) (lf 11879653541) (lf 11879653541)) (node (lf 123709085573265) (lf 1153051258992459884) (lf 123709085573265) (lf 123709085573265)) (node (lf 958563) (lf 891802890870751246) (lf 958563) (lf 958563)) (node (lf 3252619) (lf 999895880608120874) (lf 3252619) (lf 3252619)))) (node (node (node (lf 2751668233) (lf 1144037459983581280) (lf 8781641079862801956934) (lf 2751668233)) (node (lf 103915996881045) (lf 846775145632071692) (lf 103915996881045) (lf 103915996881045)) (node (lf 140202833862871) (lf 120952453414920) (lf 140202833862871) (lf 140202833862871)) (node (lf 139104664395965) (lf 999880487445282836) (lf 139104664395965) (lf 139104664395965))) (node (node (lf 1269787) (lf 1135039057157390448) (lf 1269787) (lf 1269787)) (node (lf 139100906021045) (lf 936847139119169562) (lf 139100906021045) (lf 139100906021045)) (node (lf 1876133) (lf 5903651734897633214476) (lf 1876133) (lf 1876133)) (node (lf 9482770506747171569856) (lf 9445525683944693301274) (lf 9482770506747171569856) (lf 9482770506747171569856))) (node (node (lf 123705863954585) (lf 9297942731852075089960) (lf 123705863954585) (lf 123705863954585)) (node (lf 6912925767) (lf 936852081955274803) (lf 6912925767) (lf 6912925767)) (node (lf 110620845065368920025317422) (lf 9445669791436188024844) (lf 110620845065368920025317422) (lf 110620845065368920025317422)) (node (lf 3350935) (lf 9445669802431304302624) (lf 3350935) (lf 3350935))) (node (node (lf 130303739076749) (lf 9372026971011221946454) (lf 130303739076749) (lf 130303739076749)) (node (lf 14832804051) (lf 1152998479010824200) (lf 14832804051) (lf 14832804051)) (node (lf 8121131109) (lf 990888681219162126) (lf 8121131109) (lf 8121131109)) (node (lf 3441023) (lf 990906273405468714) (lf 3441023) (lf 3441023)))) (node (node (node (lf 9961593105863866925062) (lf 1008889889079164952) (lf 9445804936808404729936) (lf 9961593105863866925062)) (node (lf 1564839) (lf 87968916439054) (lf 1564839) (lf 1564839)) (node (lf 8657838175) (lf 1062952873400696840) (lf 8657838175) (lf 8657838175)) (node (lf 141304358756543) (lf 9445579723841686962196) (lf 141304358756543) (lf 141304358756543))) (node (node (lf 4093861909) (lf 783720903363379224) (lf 4093861909) (lf 4093861909)) (node (lf 8523358271) (lf 1112519960582537248) (lf 8523358271) (lf 8523358271)) (node (lf 15504023721) (lf 7674566187574735667212) (lf 15504023721) (lf 15504023721)) (node (lf 3195149) (lf 8781587012478017601562) (lf 3195149) (lf 3195149))) (node (node (lf 1017911383462019235) (lf 8265006128515753967656) (lf 1017911383462019235) (lf 1017911383462019235)) (node (lf 647179) (lf 1112503470458011718) (lf 647179) (lf 647179)) (node (lf 70926084202605) (lf 846758097832804366) (lf 70926084202605) (lf 70926084202605)) (node (lf 3342673) (lf 8117360116132747804708) (lf 3342673) (lf 3342673))) (node (node (lf 34637770743823) (lf 135799618306056) (lf 34637770743823) (lf 34637770743823)) (node (lf 1108007568553853078) (lf 720657306387382280) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 991351) (lf 1071965570347876366) (lf 991351) (lf 991351)) (node (lf 131951059927051) (lf 8707709976285125509168) (lf 131951059927051) (lf 131951059927051)))))))
set_option maxRecDepth 524288 in
private def p31849 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1f9424c8092824b0e3c3e29139024a051c3fe834706260a0c14084690c6601ac06b830d089a12641f480930c26201434888088ffb049423482a50546051c3e2913900d61fcc04988050fca1a44404845f081b10343fb47f389320c323f6c06b01191f1609284690f8a054c0a3881d226a1f9c1e188210d261a94414882506260a941a341258f8a054c0a3806b024a1fd440e8093093e44e2092c1250d8b1294186c06d00d61ff467281111db1049636b86c50d1e1f140a3806b012644d44048805024a180418586170bba19d43ec87dd0fb61f4c3e787550fda0c343f982cd0563091407082b08fdb0b0432187ed05b21fcc07d8849848a0ac23e2c153028e01b4035813f08c21f1424f80930fee1fd418886d7027a201405a840d0fc91f160a3910502a618cc234832f10a243c434888490f8a213240cc0930fe91f1600c850706ad0d7e036827504e204f2197c06d225d054e0a3806b02a611a43558697065e4414433835f012620221afc147220a0f0c404432f82a611a4355814b226a20841e187e682a7052c0a3806d0d1e054c24f813f06be1f144148819221e0b4c197510f80da127c09f806b07160a5c41286d3103702341e448198c2e18040368147093e04fc1af868f06421d843ed87d90ce6155410788190ab220841e1910e8f8b0d7c347874b0d7e206c41282c70bfe0a5c2ee832f0eca1f1c3e2860c86bf0be417f881b0e9620a20a9c68f02960d7c0a3806b012644d4882913302a61f92899c8090c2e18040368147027e114403580b5027a0bdc18b87f30cea091416387dd0fa61d5415887fd81ee03ec69947fb8ec21fc63ed87d88fd7024c887435f828e01ac0138019003e0e2c89991370932126c049846922421aac34b86a910022024402860708be0aa43fb86130a1a141c28085f10fd6067c3fd83690ffa1fc40c2835f1ef544de8999139226a129489b5135828e01ac89a513980da049476d81231bc1049603681250252365289bc14708d21aac34b86a9104220a4412860709660f0c89082a90c26167c2e28684a26b024c3f35133828e01b40359105027e126424d809308d21a5c404512985020d1a234d12908d201b476f806b1a7600640129135203603dc07e8f3d1ce2059c899513580da3b7c03581051a7511a623487e7225201b476f806b1a76006401280f701fa041479e8e712036057c899c3e7015d11a60368edf1bce04ac80f81231e7a01ac69d9129093a11a2898c661089544be188834704ea04f2161c761058544b6060912b879e0ff2894c06d1dbe01ac69d838f01fa041473890e72035449e18d820b050a04f2892c38b0789448e261835688d3041480d4157828e01b40138019003e0e2c891813f08d20c7c09e90d10ff2055c3f251238fce05443fc51218fce053c3f247478f8e1d1a3a9c7db0ea5205642e81571029447e18d820aa21f443c3f3511d820a305a88dc7f5100a1a74404511999ba445e07b8e2e899b13342ed51158f760962889c5910b1a161c83d50f9863a15d287ac06b21e9436e87c90daa1ff13641ab50f9a1f243fa881c11919d91d2e18c91028de71bcc3a5425984860962888c6070c3e1a12887c14b0fe944361e18092a217092c172829b0bee0992884c81d0d5e2082883c7db0f811ee63dc86a90d4a21223dcc8630d5e213a395c7b90e5544160368465027d440e036824d0c560afa880c5470cd143fe42886b110bd43f63b290fb8f8e1f12134c24b04d143e634d869d108d0c36036824d061943de30f86648f931cac3dc87c8a1eb151c0f44e2781ee389a3ddc7450f85050605a831f027904fe09f828102811e7671381051ced0c3618682b88deb1ee43ce43498dea1eec2e0432d84da0d2419647458fa61d12879c62b0d111d3637a874d04d91ede3dc87b69c43044471050f1a1e21aac3498850a1e3213c350886ea1df041407b8e3ca1db092c13142678496099a875c25f033d0abe12282ae84ff147c29b42118c3e1a1a107c20f04fe0842874c0b301b11c5e3d887168cdb10a4076426184960982334c66d0b8a19a2854c965059225ba4f3c297052225924f2c60b01720f3c1fd4333849a0ae217dc2fb066609b41a4d0a90ec103762e285d107d9035606e827501a90d161a48271068927364e689e50d2e279a873c3e70891439601f8072a1c301ac87050e38546057406d407580d6077c01e8074a1c300ec03950df807e0d5a86ec06b007e01d286dc86d10b61a8c42650d3a1a60a0434550d983a201d286bc0b901b5435633d849f0aee0e3423550d38c0e0fec2e88684a1a302d4059846d071e00aa867c037219b01c411090cb8dfe1f3439d41c780d2071a864c7cb0e59431e38190c58f621e1239ac5f30bb51bbe3778734a18716cc1e547278f221c9a860c7cd0e5d42fe02a90bd83f601fa85dd0990e4142e603f9097a12e1cba85bc42f0725424e01b909300e142d61d7859f079101c60318070a16716ac2a650b18a4207d40e350af8bd6184a03fc06500fd1da63e58768a15b160c29a50ab8a3e14d2854c7db0e99429e01190a589de0da2851c72d0f961bf2850c05500fd427e1d783c8a13b01a403f837d038d426e37e90998f961c2284bc7cd0e1542563d387910e09424e0c587010e4b1efc39245e587120f1a21dc43b0bca190a848c3b50af1423e0e081bb05150b0e14782c3065d) (ReplayFast.packedGroup 6 0x484217846e84c71ad41ca90850fee042c089885b021e33546a6806d1a9632f404e842907520e9c0788d531a9e12641e584490896168c1f48262a10b085c1ca837d01261fdc0858113064a216c0878cd51a9a01b465e8a631aa2027421483a9074e14dc33680f11aa6353c3d0813909321f34224844b0e760fa41f08625044619941fe81ef0b464352839cdfd03e63f6a7b0c2a3068120861bf837d10413396864879e90df07bc190822290a7214c647486da0c6353c4128c8890cf12841e3485190a2323203bc07300ee00f40f247f799fa1fdc08a8f4f0f8a38e2383c75f0e0d1ad61be839d0d6a37f46f48537073a0e646fd88671b5604cc6cb810701fe37e46c0886b893a108c87348678f4a1ec43ae87a10f9a1c741ce8a8f073237ec1cd8dff02420e5419281131bf2108c0878cbd00d603e40858d971b0204e404e803b10ae03c470082ab092e218e16b815904a6030c05648578cf6108c24d844910ae11aa430c62d07251c7e3d8871e90bf1cec111485d8e5a1f2c39c485b821e03e467447838f9a1e0a42bc3e107f91ad61ce839b07320e5435a8dff1bf638046f487850cf637e40898dab094611bc21781071b2d215630583fc90a741ac4128d5490a341a44128d5290430ab40e447e1884611ba3c2c4230cf6126c23746b586fa208429b87a50f621e143d087cd0fc21a3c1cc839b073a0e541bd8dff1bf637a419388511b56213c6fc848d0882104435a484f893a213a428c39d10a2044c6fc485182161f146c0484f884611bc224844b0d0221362fa8664908f00fc42148458be61442421c4df06ad20a60368827813a19b2412c02f100d20861ce8dfc903f027421780ec903b0dd4645481986fa14dc831481786fa14dc7a948158dfe1e841be853719163544404c02f00e1201e1be87ec900b182c30384708ff3182c303846a8fef046c67e46538cf611ba324c6490ca6176a3f6c7ed00e11fd63dc8786866b0cd419e828a8fe70944127802a8fdb425429b47e78366061a3edc48709263d8239fc7910e7d1f663ec87db08fa121c84247db8fb241cc23a90788fb311fc248848920d91f1602183e706a91ee63c887a686b301141ac477f854e036a3bbc389071a11b22b4c5690ac60e4a344c0bd07f50ae6303831921e50996303868884c718943324191849a0b741328263057201040c886fb813a00aa362c7b9109a21ac35588608d730f8c2ed461389b2152a2acc177212510362da83c487231c243e586f686bf09d41388144865f1274225430d8eee0e120a9c01921fd053e383875f0efd05263028612828300d403841258f7e1bea012c025102a05040a381530292049440a8141028e0e2c35d86cf029e0f2c3e2415382a6049640a8125100e009440a8141028e1b440a4c32f0fcd009640a8141024a051c00c8025227205340a4830d100e1fe43f2849b088a0a8c1a2834705ca0a0405880d6829f0e3c1c5846f19ca11aa0a0c125028e01ac0a0840d029e213c42e886f0d46201c234885101250bde88387d885871c2c0abc7cd0f41053e0a08147029e0d7c20686b900da0e3c09f838b08d6030409e831705ee11440ab82c302aa105442642c3908e211442d885f0c3a17fc20c84110cea203c42987d901ae02ac3ed82c31085055e0a08147029e0d7c20686b908d20e2c0ab83910d8e15dc3f686c507961fe440487ef0ab2124c80946c580d61b123f6c14700d62004362d12501251ae634787eb21b510360a3814f06be01b409f8141024a01ac35c840d0126443424f84690d8a1fac3f688670d3a21823f6c6a10fed1b168788862881b049440386c5029e01b40a3813f08c20d7c0a087ed08d21b24402840d0fc91fb6347911b0fd7181485746c58282053c0a3806d016a04f40928807050604fc362846909360c32362c68f21a2446a35cc1470fda1fd20abc06d224d053e0a081570d721fcc2348125028e0e3c1c586c5029e44e4238860b0fd621bc40b8809221a434443387f78d5e21b23f5c60b028e1a7435087eb221a204443190d110c11fae3059121100a434440346c5828e20a4413869d0d422094410860521a2443489046b982ae11a40a0838f071611bc89c881f103a1a8c414415782820e3c1c5815708de1f142da912482af051c03586c50fd5050635c8141028e0e2c0ab91050789055e0ab87f7102b051c3f646b982ae051c035809310321fd4882912082af051c0ab9105221e051c0ab9105024a205435c849f2272209a40ac14702ae44140a08607024a11a440a88270f7244e4435845f0552184c42b85ef0806215240ac469028e055c88281410c0e434440a9109104920560a5814702ae44143f9c81d22721fcc88741578282051c0359125012620620a0c125028e01b40ab86b70d82213c42e8151102a05044134157828e01ac0ab912f011a2062897c147220a44343fbd1210fe9055e0a38157221a441430381250fce201c89c845f0fed4436035910c8fef434488783c30fee2012887c14700d61faa3fbc3c308121fda0abc469092a051c0358847011a055a868c2a9215d33960368311018204f2428c5b50dc120660ab87f48ffb0c4c36183468f8b051c036813f227244d2092c1250c66054e1c7844b061902e60138019003e0e2c05c90d0824b051c0358153024a20643e287f3227104963e281252272051c0358149061a)) (q (ReplayFast.packedGroup 6 0x4486035808500e54396035808521c9446e2f98664834712941e5419b834600740cd510f884a176a886c7f50a711c663e68718a213005c1ad51078c1e1b92754cea901ee04447724ea99e86041475450cb86e631f2857c6f916d31f3437f4b6796ce2da4145507389320f1a835c37318fd40a624f840c903f01b440f4dfb88461122676c62904c9268631f8536918b432c112485789420f3215ec24d062e0af2427c84f021e03e40898cec909f213c08d810719bd213e68081031d5d168e1e78b5c87fb2334462869b11910f86192822280ef01dc1f08397074637aa1f0c5a300ee0e841d1839f072e0e5454b8e051c12213c09981351b3203fc0838d831c06215c24e84230892112c2fa83e10cca0ff4340846a909f01dc1d083a3072e38241cf8e050b460e544d08cbf00d6213c70181070232366440f8d829343040c08a811b1b32360c4148e02909f1e1442747418ebe1d02437c17102de0a8c1a14863879e176a413c0cf00c11e861b98c788b4701dc1cb83a30b4637aa31dc4df033d168e2d1807707460e5c31d81131c051d7601d809d01611c761b98c908c77268403b45a38c7621bc259807707460e5c70380770c76168c43789a1064a108c035847307460e5c1be8e0b0c7214dc3d087a50f9a1ec438e875d104e048407c810b1b32360c04e803b01e20aac431482780d603e40858d99104e360a4d0c3a3072e36b2437c0770c760e8c1cf83970936381231dc07707460e7c1cb863b0b4601ac7028dad084603e4085844b089236646c185f5013a199431280f0902f17d45ae463b80ee0e841d1839f072e0e5454b8e051c1236b4211867b0f0a11ac06088570216360a2d1c3a3072e32fc0878dac86ff130c29a4077872a01dc1bf902d10de205c4d090290c6e40c425585a31a7a021c1e345a38c6e40c42558633072a37a41d483a7205e40ac2d1867b0dc20f2c0b08c770ca600bc038838d0e0a1cfc31d481790de0dfc81680770c66085c1ca89a1205218dc8188de907520e9c817902b0b4619ec24f86e10db60a9440b49a186fe21bc03b8de9074e42bc815486f86fe409c1ce8de890b71e843e6877a8c771b84437857686ff01dc3198217072a0dfc6fd863b13420ea41d3907310b6442431f906b220e41a2884d06120be441e24f867b0b461b8436d83cb054a021c40bc34106220c3c237838d102d216e4d083a720e6216c08d810f02063d3c08a8ef11d0643460368133103d37ee868837f00ee441c31c8dfb094a38041d39066a20f37f41d390629bf718e48838dfb074e0e946ff4dfb9bf60ea48325107872a441c1d390f11c01441e1ca90f120cd44161f283df16b9438e05a90e2a1ef0f9c86d50f3808a0d5a878c5a30789436e021835aa1ab0f7c77050d186fe01dc857c633210b12645adc42308951db63e3876c90a7167c1e246b588d6182c06083fc8577093415d437f80ee18cc35a905516b618e442990590846126c223849b08462dfc1ca8df70752415c3c2867b06fd1ad603b839d0d6a2682839d05b0c7e418a7ccc375190d0cbe211832e8d6b0e741cc86b51bf53e161ba8c889e7f0fa41f08ee196ba0e4a739c60b22552d7629585290bb518ee31c863b20b92d6e82a863f20a126866fe863f1bf1216e6a8863f1a9920964128853a0a60e9c6fb4825873a0e646fd46b5873a37f41ce839b084601dc31983950c722a3c6ff8e0109361e1433d844706ff44b4235426383d2229203bc2170d6a098c6f4902d204e209469e837f1e7e021c03b437f84c637a4816885b205231dc02488251a7a01ac1d3902b06fe0df429b879f0f961c2408680fb1ce63b84217809d01da0484429807a90b71ad413190271bd240b41be885b0f9621b63cf853690b70e9c815842309320ea4817839506fe1c2422584490bea2144090885300f6012463b485383e63f1a428c4230f0a43dc2374825874e40ac1d4902f16b62d741ca8807005a00dc01a8f851ce60d541ab83e307d613541f385db20520414216852b1dc21cb6036839280ef01ac03b42d789121102131c26305ae1cb4043806b042e01da40ac06b21c91cb61be86b520aa14dc3cf87cb0e5a1c246fb82d7190a01246fb83a720a601ac1bf837d1faa216c41081c900f63bbc1558121085e03ba329c4a30ca51a0e341846e8fef129c1e3472f83e6228216bc8150f9a1cec16b82230e5e07cc8398d21104a316a16bc2630d6a0b5c39783a710da12841d48851042e0e541908327058a214c2d187f7026e04cc0f483331341205e2d1867b0aed1fde2d1867b0f0a1b8423786e30c4617ac335472f9bfa32f44128bee85af352c6fb811b020604541d390511dde3a048298429093a439a131c7f70226042c07c832504c601ac35a82d7074e205c3978f98903317d42ed472f874e0dfc1be81f304461cec3e687a10e5e14dc40c81c91de63a1c21782ab013a03c27cccb2d1fae3b1c72c8fd90852027424c80f101da112c18b8f578c4a0aea40bc32506fa415429b87a10f9a1cec42d822285af01ac1be8dfd1b2e36046fc8537013a00ec21487a501e21ec4155875d05ae094c1f380b08fef1ad47a68dab102e1e7c3d087cb0f9a1c24396873b0fee30da7a8c1b31f31216e6fb81f31fa91fde3fb822303e63c823fbc049074e3d441d48f55064e3d5c33d849f1e420e9c7a8839506fe07cc410807b1d56) (ReplayFast.packedGroup 6 0x45b604281d921b9206626c839306d20d9c1a9854b09da0f3c3118818a2d745740f151698dca1b8c30f868c89af0c64315868c899b135c266516783e61e428b2c9e706fa071a8b1c3a90406279a37ac3890a9909b637a826ca2bb01148ae5161879e0fea183c3a9060d457e29185950a9945762718356a2b7136c2a651598bea199a8abc5ad09b215320c1c1831a7e455c042914aa2af060c40a8d3ea2ab002c03d47cd807a1e62329c59d0ca619ec3e65153800a071a8a8c67b08d5453e05d80bf005545360419097038d452e01f8079228b211c0f2513f8c6e163429d512782ee071a884c4ef06c943661da90b6818b031403050d38c6e163429b50a783e64284385807ea1434304032851f03e61dbc00981c68de3147c0bb86f1061940de05785fb032e0a7c8764b638986437a422c1c70e6e0c32183c0492179060e0c19033060e21146f583a721b240d2422c307030640cc8a28dea8f9b0e342b84307a14244fc18390a089a305f42684307a06e449c38190c50e0a1ee43e69037030640cc8a6902722960c1c29c8b6307b61104422847520692d8e2618b5fa2121e12183d03700c61bf40c190331bd6452c3a7834d069e004c84c87050dde2d7c5b186350c7a17043ad8c79214e279c18381051092434a8a6c063030640cc37e834b0e9e452e20d841f1dc61f4c81d47cd8f9a42828a4c4ed06d1451e10181c6a1b304cc86c5145874e211481a417b82f600aa272c4d509ca176a877c42f0ca50976020825ca1b3041477150d383963f2281dc1171ce9211608281171dc6207c73a47d3813a03b23d8c4a9072a2d845b283a3074e409c81a84ef084619ec235857107ea0cbc3288b5c830737ac86990d9030640dc3d88ff90b1a160c81d87d320711ec686c857d03060e545b08b651bd60ea41d183a72072409c81a849d08461a0c23683f7211e13bc19787b10bd62112869c183074e40d4099849d08463b8c07e90d2a1b337ac0c1837d206e0e9c81a849d0846436438287b90a6e18cc1974183a1de44fc0c15143876645062778574a27f37ac37e90990242429e63c8817809201f20c1c18321dd034606880d30515060e0c190370dfa42643b88817095240ec2bf90391bd6127481a847316ca429c771866d00421a2463c8373204e44e61d98366a14f04ac210845707de0fc481383b309de0db4023807c89a31344275c4eb0981205e6f590370306205c771842901de0aac7e487050dde147c0e58177227a3e1a40bc7cd0dfa42642be8b6116ca31e4024807d00fe04ac0f7903508460ed42368373204e13bc1fa8575065e205c22447cd8dfa426481c8deb18f201243e6807e93cf012403f41839bd642844f3812103061bf484c90a693cf279c3858b6921df01c401a913293cf279c850c80918f1279e4f39035030640dc85090390f7a43ba89bc09d015d43be81a8b6500fe1e440408047204e04ac1d98ee30cda1a241b350d980e200d4869d0e71ce9279e0c1849d0846279a858c071000201fa4f3c21700de31e4048880902e21c1437e83210e7e426411189e703f611bc81c83130cf621ba853c7bd0101429628f81f30391428637e90990e0a1ecc031851d03f61f8c03f808108a600343a74f578c560c6415d49e7876a0ec481c902710a307ec3c847e38a3a07ec2b047d38ece40d41d38dea8fa3139c1b447cd84063f223d0c7a1204d1f2e02486fd213201fa3e3c51f03e61efe03f800b038d1ef60f98fc88f630ed44284653876a194a341c3b50d051eae07e90ee8f4f181c869479980d643620e2c0690389072e03481ca89d3180c27441cd80d207320e4c0690391183603490b08bff17fc30646758c0219d2339c6010ce50d861a583608567091415940e980ce03a2040c0650101095e121825680f7019403d408380ca020a03ec06500f91e561268f568f0b0ecc8524767876a1e123adc7670eb51ba63e386e88ebf1f1c3cc46f18ebe1bc239bc75f0e6d1ca63af87288e271d7c389476f8f9a1dba00ac7cd00291c8e3e687228e371e5438d47978fa61f423c5c7d30f2d1d563e987548eeb1ec43f146eb8f7e1baa3a7c7cb0e9d1b9e3e586e68ee71f2c3d547718f961e2a2e0c7bd0b810e163b983848edf1dc41c247518eea0e123a7c76f070909b63a8826c8dd31d3c13640158dd20052378c6f100291bb637680148dd71bac00a46e78dce00523c8c3a300ca4282344c3d70d11084630382108cdb01b4336478f8532279a077c06d01dd03ae03680ea81e301b407840f380da03ca342c6070d090afe12682be8d1b181c34646878c0e1a1a076c06d01d901e603580788d17181c34544f98c1213e20bfc24f02fd1c561d990a680e701ac03943f98c160fe2200c60b08010fee30583fa87ff182c1ff41839ff2060c8728d3e8e131ec43c741839bd6018c63c8049005e44e40368183013a44dc336425d8516034c12e80ac830731e481b81831ce91bfe27685da830701b4017804900c6033489e8f8700e21c1437e86ff0e021e443e587cd0f7e1e9c37387090df21c5403e8061024219b400d809906aa0d5c1ed84c3015214d40c18381002944f60228842a27701141f284e506b5443e213910ea2733b8c07e9132a26f048403e9135a24a1c2a899c7c51ce944be26785da8f671e443d9512d899e13742ed512b8ce21582893c51f1f9144963e686ff00e1))) (q (q (ReplayFast.packedGroup 6 0x4422927c28104e2036a926c22f0689491e09588168be717cc1a949a3888a17d4331446588ca267e18f868a87730ee4454435989ca0d624cdc24b1336268c166899e93470b244cdc24d0496268c16a899aa463293c535812b1495441e126824b248d19469188d2e8bfb194488340b7815617f2059c0b7016600aa925c3e7008602c2924c39d00fd113e32c844ea48f0cec32c82eea48b012402a8bd2a4870fec1b245fd8bfa099a920c04900f5485e30b92170c8627663cb87dc924b49044ec8921082a24924ecc419082e2762920c4070812102c497523f873a0202041c0550746020a8e7c5e1239d48f63a987cea47718243038570a473015c1b45237808202b291ac05b0fe548ce1118f870f2148c61f88d34a45f1bf403850f1875e43c2916c51d07361d3a915c58f077548a62c18536a44f10741cc876ea3c301a48f0515583e6088c39d8739218242648aa91d4a44b19c422c5223885e04cc2365221829e0eea90fc51f03954876345868504e217140a4521b885e03ba339c6210c460e4a184c3090ce5068600b8023034107260fa81c88797129c1e552198c3a212290bc6170ce5485634b921385fe0cc2908c3ab06a60d5427d920f802e0da2906c5ab0789482e21183b50725482601b8070a12319ec848520783a201e2436c74f10d91dde1c4877708d60c7c343472b830a095c0db872b0e91471e8e387d2a40b464c076520388521122900c38d0891454624d9150a3ff00ec03c46b987d61ae28fec03f03b201e28fdc2ab23f310a407851f78c66112a8a8c3b522a1474e8608b6900c6147c3b78071083600148e980f0a3eb43045b480630a3e1dbc03880e3000a072a8f9c3852313431422045118c0a14422a6c5530a9a18848c451f189b243da8f7c4d922bd47b632a84a908960e342a551e58a4e14941f291e387be176a8e5c177002940e6090846e810b021487050378136107c37847298e521ea281ac177031540ce0ab8534a04f00bc29a8fc9a12a01c27c3d0990e713d0624d844a9dc707cc84c90c9217a002c8ea4e7587620da263cc42f0285060e0c18c789bd7012485281f30dde1c4403d4d3f8e260c320c1cd3f007e01e40c1913d21be13640f24b6586aa0d9c5b0c3df07f5168e01f9036832f17ec0cb418383063d046f585a30e162d8473a91e30f8a205c81991e501f63b8a5b0c1831e8234fc6f58049007e168c86f84dd099e0dcc813870b0cb640d41d8835500d62d845b280f5021a3b8c819842f07be0e4c2ed91a50c5a40e407783a92395168e69f803f00f207447c388151bd63f241b99027045208cc5b08b652182451c81c83b309de437c1aa83650aea13742d1486190c20aea3a8c7b90ea147ae2168392a3d3147c3a751e780aa0e8c03e51e383063d0409191e31dc5479604e83a9074e40e481a842f21b21f4c078852b02760aea8f1c1831e82048409487d3085e40d281bc09d0eba40dc03c4197832e43b28f0c51f0edd477e22b83ef06cd47761d98ee0a3b707ec04051d983e607128ebc1f323ab147c0e351d38556072a8e8c0f10f2a03b285ec3a92179473e14885fea39b112c22485f50c42176a315c62b06321a1a8e5c121102d47260a191c7862e03c28e2c203238742e48a351c1879e0fb28dfc0dd0a5946f62198431099946ee1019147212e1e428dcc55f0f661c428dbc123102d46d606083fea15b147485651b3874a1d3a8d8c4df06b146be1eb8854a35b048423851ab813a03c28d4c39301e218b415d51a78e0e01c22e0c75b0b8144ce29081c69a7f34fc0c18f412266044481951a596ba43628d1c57709f615ea8d0d097010144ce0c18d3f1e820424899519f824201f28cec71f0e1d466e02c828a8cb70e9c094807c87d3196c1f4844ca333148c86cc06d21b1465e1d88392a32711340788795862e1e527fcc09f0bb5060e0c18dea8f4311e4220418383061e848ca8f8722da3fe463c81b32326437c2618fc902ee062c39090992192060c3d0916d1ff231e402491951f0e3f2484ec1f302ee4272376c6ef0dd9029e0bb8187014e1baa8cac1df007a01e28c9c1830f4200b4019807903be3e1a3dec5f10f7946461d3812b0101463e05685fd015d4636254844aa317149c8c4c5250bb5461e05680af0bfa43b28c2c633088145ee86091478a4205dc8a3503b80c614844048707061921be21987d28f631dbc3c647a19a7e1e84819818309b20d5c021903a8f4334fc6f58c79005e060c3d087b11f0e21bc7fc81b322f5460e29183b30b2a45028bdc0490f8a136473a8357002e1e1481c80cd07230c1c1c8806090df060c4378c78a2f30e9c8bd486f8b5a01240178b6116ca1f1426c8e7506ae0d4c00b83df07ca1e1481c80cd22f21c340928061035e144c27685db0a4e192c2a547b18f42060c6f58d3f10de02443d85181a302176a3d8c18310de1ec463c518189da1302437c4db0b5a074c0df85530a32066c32d86550f7b0a840a4409f813e0f620cec02903391ec67fc804903061ef489a830700f601fc81c8121072a0e9c291859509de15c42ba90350f620c7424e886ea26b00bc89a517f8862176a857d0af101145f65b48808a2f704ac03e5179a2c63f228bbc6fd2132459a8bac35706aa0e4c26984e107a210b42ed51738caa152a3dfc7050dfa1bbc84c87bea2e3002c03f50a3a14618328b7c4d921bd) (ReplayFast.packedGroup 6 0x1bf484c8667079216e480090bf1be9199e1d68df520920bf432d8f4a8be735242a083ab079216e490890010be6140c27d90f31f1e07b40d9889a8be70eac1b29239079e0fec43392d48a9f0d2c20e839f0e9d150696992d90a9e410c2a085ab0cce17cc035806d1a920414776466789b2154a2f9c3ab0ce6199c8ac85f28a8345741d5854f1cfe4b6c8ae8f8f0a9e0eac73f9001036600cc8218b7b16ee0f24921806b007e437c04384c30a823f4c6fa8f4b206a45d43909049159f0e9c56752438756153c8b58e7f8b6607641e48d490116490a2a7cb7b16ee4b5c49d83e707ca39fc8c592d90756153c96e85b303b20f146a484a702123d2a96ec93b16f62ddc96b83e523164b641d5915d0a9e4b741e28443072601ac0f152dda5b2457449d8b7b16ee4b5c1f2918b0756153c96dc54521be078a2a7c5ab078a11142a752d986ea060a96bc3df12754b561d69073248542766a48147011e0eb4921849921394ab686091d4a4ef04a41d3847b083a49da921cf4b0222410a84ec3c509320f1c69fc5b901190ef61d3807c870b1bdc84c86f92182427217ed2ad05fa20546a442fd85fa410c9568867209210741d390b5209e019496a85b90b564004826851d070a0f1c1d59031069634fc85f4385a5aa16ac82682fd20864ab44339049216a413c1de83852062484408b8e7f00860f8c1ab84fb2472490a96ad2ad216a413c433904905fa410c1e48389075640c41c2904d09b20d5c1a9854b008603748ac52ad810e022c6a48c83200200bc02480710dfa426485e904f075e167c1e284a120920e9c9388fd285fb0bf46a48b79810e20525bac49907890bf63e28e7f006a2dd45bc814725aa15f42dc85ab0b3e4004826904f03f601c428e83a90e0a1bf43dc873f0f664264914929b04461f8c85e8081242a0bf495652d5894e0f141d58c8325a70dcc818438587e201541a5851d0752019420e8475061a0e143b787130e121dac22a83610ab601fa968c45506c24b3e2ab8534a59b0f3c1fc52cb883a46ca964c5a7213d4aee5ae8393086644ba2bcc1f31fa515ce2bc83890ae51eee95d87bb239d4b1e04e80ea82f701640bd52c5822e045463d456f8d160ae418982f08adb15b42b783928bff186432142598bd209622efc5df053217fa961c70500e14b06320923d055d0c5615f831504754afe24f83c4a57b179c12c52bb8bc2095a95cc29b0bef17dc87646cb8d960a943f552b78ea6212295ac61910910c7618e868aa5671a5c33ac6170ce94ac618a8576a06f13f41ab4743807240da379c61705fe1d0c3a286f30fe21d8c3eb8675066211ec32152af8c861e5c3e151a1875246848a352ad80a61d9293dc3a924f54aae32c844aa553187433a4195853a17ec0ca826680a7014402986e8a2cb1bf484c87050dde4592953c2e908990f2e2d383ca871f0e3c2538448a54b049403052a38cc2153a950c00d00fd19fe33f813708dd49de93b84568f271c4c3c9529f88fa0eea94ec0811f0e088a94dc2210526088a94cc1770c194a5e32f85daa52b108c1d69294809b06cc112404b8096013294ac49908dd4a4e064929183660182947c30703f64a2a433c3ad10cd491e1d39246a51b07cc938928b9f0e0882944c1b3019a0182940c03d25014a1e0438072a50b021c8705283891e0eea940c1db00f1072629081c8854f0a9c0e140a780d2029a130c29f04c149fe0bf802aa4fb14840bb855f24f2071a93dc07f0e221ecc2b052798e6e1ed23fbc3ab0fed49de3c9871300f949d619b8174825f028409780eca4e70a74130527183e601fa937c47724db0e641dd40ab853e02ac06c526b834e13a625a84e88cd30b9c3345269873616041dd5267878a117c88452658b560f22931c523241633b41c944db8fbe19d20efc4db03be457a92cc0890f9949562c7851f23bf0eec42d8534959f10743b8909908f6196c094804723bd249e31985329087249c92c92551d260e546c583a71d3a108c1d18e89094e2b345678843002e00641b4836707260fd492ec4bd2399210e493925924aa3a4c1ca87f724ba1c040928d8b1826021c66e802f0092022c73784a7078a0d5c42180610832105c2838509130d497692c925d1825496660992551d26249c931849924b1498e9318cdd007e01ac4938395159a2b3c86f835507be362c1d38e9d08460e4c25d91cca4c700bc72192551d26249c1ca80f7021e38bc73e8429089618cc3308e9f100e49862be83c4924f249c74483a31b15497e1b98e88924f249c92cce9d074e362a49dc4d906a5249e74c9259124e0d5492a8e93127612847218111007e337249dce9f007e24ea4d1c08b079924ee66e802d24aa3a4c1ca89a2924f496474f8e9924aa3a4c1ca892706ce0fd41f685f906ae437c0168cdd1276268e1e2857d100e18dc2068ea09277495474984a10222390a493d2551d26037492c8e9f1d320e5400b8357182617e41f683f506ca13ec27e83c50942127c72180d51d42268c0678637124e102449d525da4aa3a4c043880919b90f6605183d88b5f127c2d783c4a4b349547498e99072a49641e284a11c86136486f925b8222337292cd2550b563a4a92bc5f507d949561ce8d8a908706cc4218e52a337015c8cd440187560eb420052538b721462928c11502123d1a3a6c03f06b50136026874ca35b19bc8d651098766)) (q (ReplayFast.packedGroup 6 0x1fae3f581490bde11329a1c2ab26854d1608881091c9d2dd61d68b74a68705dc90f53418926310246bc66f07fa1a7435188d6a67f2dec81a423d867e16ec11e533d8c724ba299dc4ef221248e42b880a907f617441324fd38afe3f4a99cc2b901e54cde1d3874ea66b18dc97453339f9214ea998c67124f50f2e04583ca8a6714742bf8532a65f129c225532d8c0e15ca995cd9901fa360a1e5c3af07954ca61c18440a64f0e1c1e4425d813a0972992c47f0ce215fc4f052e98afe4ba2991c1310fa5066e0e7819aa6430f6c89b531f8c0a181c371531382ea02d40b842fb8b764c7a102c20505f519f62db83b309de4c4c91c867d211d4c7e0459314a63b14742c08536a63714742c08534a6330ea498bc2030f7f1efc03853138b6e4c4a98ac4ab079945c603887050dfa1bbc84c917123a94c4e1d984ef0f0a145c91c80590c220a2c33ec2090cfa15ca301c4a521e1068e2da81a28c031804301855ca46f097c91b5311894a103297fd2ff07f54c3e24e87e0a61b079c454530b820603dc7a35175873e45d2984c7050f6649b2015c17d00551c5e2c68716a60f10a4079530187364c02982cb7b25a94c0e1d291748d071274211868283930ab40e453018a3a157a97fc3cf015d4bf62908c62a5f707d42908177108947a603491e88d771aec10852f988fa235297bc30f06850e8628e83a10e9d4bd628e83a10edd4bce46388e125e30c4c345436d89ee0db286bc689016202bc14f90d6a5df05f4260512f80d244ba976c47718793d062118f40a5d718fc974c51d0a6d4b9e337857aa5cb43248ea52e38cf6126c37152e18496093c0cf52df8a3e14747e152dd8a3614da96dc5910e2d4b5e05a828aa5ab147c893526d8a4249b2961c7b90a3e4b0c85552d383b6060a961c6ef0e4e40d410d9126a573147c81a87290a714a9e3b9855c90db14742c1886c8ebb1d7421491ff254e1502007c725001e062a959c1570e7548de04e9236a55310a4077517580ce45d2858c42f21614a8e8e68392a4db07d42af4eaf8ee61e7a754c4292355388608781151c751eae3d58e210212045c7574e218f563884715419d80360672713c10f0212389a427c06f109e3aa2933c33705e938de933811b022e38da933cf43022a38f2921cf4902363d9290cc103022a2ff28efc41f083a309a8ecc39b072e32328d9c397073232228d0c1d7232719842a9517f83ae4a8a899c1772265111e2a5838d088d45ee1cc917588421d3a897c41d0a4246ca895c251049a03c287cc09d0082097c05850ef886645fa876c48524d915461c68550a1871dec93750bf81160f22858c09d01e542762fd90eca09f182c060828a8a231824288504d8cc20cba824c3a522553f4e33889b88337097c0cd46f38d2a1bca5dcc3ab24cd15be888856e976b0e7485847e7840646822d1c5a30e99194e1da86528fc7160c3f147bb80661f9a33fc2910f7512fe251867e848f12fc1234bad85fe4aca5cfc305255116be1d685ae96a312a42274b39860a4862590c13321dd0b9617292b895f700fc1aa40b7853e02da268c52909a11a26305868891cf14840e548cd91ca233435488e6847f0cdc11f4ae5840604a48d04acb87564992537c0b50285290e04590c293db0eb425090c290df10a422547178656088a22bc30f04250de62c1855e8493107422b42478c5a14b2121c04106f102a687c857080f7290c03d8a6f01522eb412181171595090e02180a9175a01ec537802f0092090c37e8fd302420d541f183eb06ae091c082886f15c9091e4f68241225d090e03d880914dd02a65da807b14de042457d80a9085203f457240a9848e2e7c253807b14de00bc124824308920f6c06680a90e2e1c0c0a0473188461274224437984be05ec0689236848f0dd4521407b80f6091601f807880f701941228247048601ec5a88a430092412453781d103b22c845dc8b390066487c398872506f141261248245048e00bc03887050dfa1bbc373838103962ce2821c03720631bbc9615001894a0f125dac7c515951f9e12382430fcd1bae21384cc80f701ec0248a4286f32d8c0c6407b9672400437787110e620194124824724e201ec1bc86ea80f72ce480086ef0e2207cc03d9271073a0e9c5cf8bb5206229bc01b913d164140c6090802d250e290c57d803102462b2c40f8ae4a003091412391d89fa70194124824721321b9c1bc807c9f1f10a42264f4b856a04c40754eed82663b8621780ec9cff12041f8839f08ad37d62d983c899070aa40a442fd85fa320a6a4c39b0b0214748ef47c78ef242643bd90c10f8d2dee392873096ef012432d4853862e46a2333c3af10a5150604e842923261f4a17ed2d905fa150480080890cce40c43ccc5b90be5199e17e854120020224964904f007e1e647c78fd3009e16e41e486671bea45ec38545f387560f222a0c54105fa44f486f8f8f098600cc0d985f3209e3f4c39ec1f5206a0884392873c8be70bf489e8f8f0b3e17cc84f454185fa1504826857d0b06413c1d7913d07923e3c2f9c0871e9637d402481b300663f4c1c288268af30f7c2218ee085fb4b642bc82fd1be915e62f992d90af20234045909d1e9515e68248df5074e012496c85f31a9200bc03886fd213201fc32d8f4b011615e48004721898642b22f9d2d91a9217cc81890b5209e0e84027802f00e2) (q (ReplayFast.packedGroup 6 0x2e7a0aac15505d90e5e0a882ed01be085c13d827904164eac1db809304de0d1c4598155072d0bb639c90990e762da49d58a53176a29f20a8c0df042e4eac1db809304f609e410588b904fa088c11081af05da0e5c24b92db091e05445d893850279125e06f8217076e0a7c9d5809304f609e410588a103ce093c1258a5315f229f45758b010a3e0e7435887bf117600b4283819e872f0a7c06f849706562be453e839715d5125e14f80df177e2a9c59f8397873a1f1c1dd42ed876e037c10b829f2756024c13d82790416092c45788a103d20b040f3818111724a6c111859d0b7a1a3c33f88bb0d8e1af436988bd117e22d42f386f304ad0a7e9d580df042e0edc9dc829f072e024c17982ed0b5222e2179c2f322d50546111815111190bce0fa81fb15090bb606f821704f209bc1a382f316d21dec38286ef0e7e0e5c14f8a8b2736093412592db167e2f041cd9133092e2c9433081dd05d90bce9d28a8b2736037c10b9209243203dc9c282f303ba2b521cbc3b701be4eac2978a8b05824ee414f83970d1e195c2cb8b8d0aaa4e949cd8217049a092c04988ab1186230445c88df03ba18642f38a810c8248243e78b690fe21dec18490ed11c219ec54e4b8d842e093412580931186230445c88df060218642f381f325810e5e54580df042e09e4137824d04960d1c1cb866105dd0e5e2ca839727360a7c90c8b690ef6125c1ca8523277245021cbd39b053e48645b4877b092e0e5c1ce8a8c892f0eec941849717610a7e9dc80df0afa16442c4829f1782148c8a18b8c853f15f45458657276a037c10b8375053d48669d28a8b2432037a9d2ca8b2756037c9d2857d0b22162453a93b714e14e969d583b701be4ee413c826f04fa09ec52c821727760d1c9cd8a750656085c04993a514954eee2d4827904de09f49d5827b14b24ee406f8217076e4eec0f98a4aa777024c45c5219842e482490c81dd05e54ee606f827b042e09e41054b8d971a0dc452453b78cae4ed62918612a2d72a8c0f98b3a9517037c9d5821722d62a2a595c04924e12a2e1db80df27564e6c59593b5042e09ec13c809304161cbc54553b5876e037c9d5939b042e09e4137834127692cae10b827904de0d0459593b5864a024c45242cf859e258a179c27904de093412582eb05e6195c1a353b3a12e4b529d8c21727514ebe0f98876a75b09bc13e824b04a24e229d5c0df042e0edc9d4c09510294e9e1b88b2ca74b07cc4594f87948a06cc5914a5f9f0e0f82376c6ed243d037e9c6939b14be037a9ccc06b007e1fca06fd3a101be03dc9cc5307849a094498340df81be4e6663c9398949f05dc01c8a4e911f0dd451f40df911e037a9c5c26f04fa092c128938a911f223c9cfc1d50489223e137827d0496094407c80f527162af206fc0df14d91fa63bc926881bf09e413e827b04de296413c827d01be04f4091839d076e093404789f10fd2223c40b80e323c21c2a52fd39b271a0934125916f273e03dc9d28a5f03ae19841794a5f81f2297a9d2c0fb14d14e861ba89f4a73f45bc9cd93a1273e4e940868a68a74b04249cf4c7984f209f4126825101d631e489553a1a73645bc9c293a0a747080c29087bea7434e7c13c827b04fa09bc084828aa73f4e7c3e2938515554e7e9bb8a4d02222b1a31dc24f049618ea9cec11701fa2bdc9c28ad0a7370dd4503539986ea28029cbc37314c14e561ba89f0a7270dc45a2539184062c9a9c7c26f04fa036a9c6c375143117fe2f385fea71700ec9c4c0db01594e1e0f08078a70b10a4895429f9432162452240af815e0a7c058538386ea2f4a004c009001a48b29add35b1a2d4e0627e86dca6ff027415b80f0a6fb133c26e91e2a6f7061498d537986e60dbc61c5377808643fa9bac04309b216b41ad83e30a99066e0df84df03354dce1b98c0aa6e30f6c57d536f86e62f52223c655088d4db61b783731895249e26189268dd71094375519387b60d4a473c1d709b2464a130c8a304c221d23a1c18d0596239a299c6370a650a660348742836f0a640db4a5b8e5214d2528c79f0a69239e0bb88e6949f09540c6428b94a2293c1454a5994b62964145536b8ce2277a22cc38308b14d6e3388d1c9dcb03f4772535981ee3c0a8c3c0b5230d38ae9ac811726b52ef65dd8bbd05151e763ce8103023638aa9b4c0f7021238b29b3c65910dd4a5e326929687730ee44554e29a6ce042407b8e28a6cf3aac9b2c0fd1c714d8e9108070a6170a8c06b511da23a044407b8c24a4332b9c0888b169dd3486460f80fd180d06e69858ee9021e3ac20cec1b90339494663c80f0a07319bc81c41bda4a239040878e7a837306f40dc828aa6c304c415a92a8a07f40fc087811b1ec540fe7a38111207d4d7e142827301ad4d7632a84a9088d3fe61398ff8a6b7045481f53599cf6046c74b4ff984e208521f4c3e9089a192c7fc465d894e268a2a6c1d70aa619742a6535787e2276e23f867113b52a3e5468a8f0bb5385e1cd8e169bf712646fd5355813a02b24f6c08b13d908fe045823e85bf0b7c058511da23a30ea37ac5ad0de948961d48421025648928c9c5ad23254d4e3388454a6a30c4c2bb4e21862e050a585ce210305082654087911615081e1038208a69f18243028516a69b092c1278198a69704848f3420984120a2a9a4c109021e301a9a3c4a50dc1) (ReplayFast.packedGroup 6 0x117424c8f3d203617dc86f81111a7517de80d846907262d5c5ac85f90976176c1f6862d216203ec76f429d853a17da73dc08d012239e625383c493d3178488a91ce93a343f48e749cd8bfe27344f489d09cef09cc14280da8d2704440848e768bff19bc34942cb859617fa11ec08b047937c61a591748fc70ea43f14d45813a471a447c109273918ee022863a8d070c144474137826e1a0a230c0c108c102f605e91ae95e7037c5794b9b82a22e6a63fc06d23511bc603486f0908b01a44224b6f871a47324f0c6270725271e4e3831d13c10a7e8b390bb1cf106e60dc8fff18fe0a7c89e8f8d036600cc6f8804900c20e147e7429f853e31fc8238183019e03345b78f46853f44f414f84c31a8a31fc0dc8fff1f1a06cc7e690929c5706cc017920921261c0400592a496e31284046429f9a8a0d4c14f83e507d638aa14fcc7f03723ffc8798f8d0366411c0c18357002e010c1b9902d07561e141b3904b079e0fb498882fd0b0e3f3c14f929896df4a1473d41b9837241ac81641b9a08e060c3cc904703063e2c0448d45037240fa429c3e3225906e6823818303720eac24c85b9078906e67c5904703062dc45b79137011235140dc8853207d44de823879903053e2e63f8f8b208e060c873c08b0f31432e25c927ea08f0dd463f415f8852010c1f3882921ce057c89b5045824219b27e6c1771f9d3e2e1b9902c9e8b160498043a186960e8273cc1b31bdf2d8c81a4d438f0a005c87f4b6196c247040c147518a3a1d448564b6196c239e263ec0a904152d868229047216a3e2c6a18c7d00662d840d98def0092021c7a280cf00c20e147e650459f16350c5b0904521961e7a822cb61007e437c87f84c3215a41127c5d1d307563e2c823878509de43c600b920706a93e2e5b0913d1f16482437e90cba13231f41838deea07b12ac878502b86560bf27fec51d24512dae1c4854a96c33ff45b5808916c139e689e8f8a96c3350c5b0903d1cf204447a245c78baa171c1f64ee78afe227628e889c9cf3022c5b5d0cb0f3240aa5b0c7c51cf22dac7a28b611dce4b6c04392c0a5b71f1473c8b611dce2054960c0fd1a85476e1d491da96d71f145b552b380860d525b5cb611dce03d473c4b6196d6474a02bc01700ae2d841aa4b6b96d61e56214928b0f2a03c2945c3ab23c6008405183fb06cd1e561d591e30f2a478c1b3925d80423884336479588524584344844d0f2a19b28f1c05701420d9c060866c90a701b421483ab0726486431691e30036214c33651e386ae0d542fc84bb23c5486621480ef01e2006c01080bb16c9481e1b291f5a47245822f2c3ab0726112c22485e5078a17d433983df23ca176c33284bb0b762db686f808c96d710a40368b6d16d6129c224812f07be0fec8e983ab072649741b251d3a19640aa151c16f02e20a8c06c51c186ea31f2230c46122c127ae743811720b9274e4f489cd139f27a44f546938d2627344f489ce8d271a64350869313a527ae35589ea93d31abc34e89e8939f1a6434889ce93d31aa44f4519784fa17641fd5193a51601fa3aec3e70eb94636219937e85bf0b7c7c751718caa46322a4c74d048a1524226516b87b646128afc07f0f2611528a0cb63215544ce0f99170a20b16641e250ed879e0d9a839c42f00da465a0e6d097039935d68f2839299cf12642244bb18a3a160c4d04b8d875a41ca59fc01706a92cde2619192966701ac57d8b03a20a482a580cb6324a92be6043886695d7127c8784ad981124b2255bc1f321a64acc38b4a8b899a152a542c58907360eea16fc09d05be3aa253ec5ef238117b615285ed0dae052252cc103022a35d24ecc91705922452461cd4119a6040467348c18d22232a45dc8d711b5149629284c0915f4ab4385489d8c6e1fb2447c61d055d1ff601e9206877b01241de46f38bde05220dfc045037e18ea35fcb69073a01c400391d28c832da4038800723e9183600b91228a0b00143064397885e09341288396892f148c905415182a2223a176c24d04a203aa0a8c15121fd06161ba8a0e82a34e841768497030a2cdc1768497030a28fc0228b1d005a005c0bb807122ca080c5dd878502a10616021801701be093412581850a0a07cc101864103ae0cdc175464196a628643c293928a0b284c55b8505164e0bcc3c293a68a0b239c08b8b32830b0e74022818514262c0c4f3870b04132da49044185808a00fc0168017076e09ec13c826f0496141426c878522be075c03881c30122082c37e889d115e22dc84c818504111416022803f005a09e413d8215073a0edc137824b09b214140e18091113a22bc45b87bf030a1484591450583ae455c28d87be892f00fc9ca4397826603ca176c375008600fc4f889fb022a287a14fc1f502ab2174110415186e22e1a06fd3ab01be09ec13c826f04fa05440aa8a4b03e629620aad3a101be05440f98aeb01ee31e456c415181be085c9d583b70126092c13d8279041622bc14f88a103d2079c160818102a215f42c8858f0b122be45df8bbb0cfe22ec24988b50dae1afc4598573043a141444e4151a756037c10b829f076e024c13d8279041622840f3818103d20b0412588af117205441cb868f02aa22d4369867f1175055617682c101be085c9d583b70126228412688b1049622bc137848f090a055445982e70ffa22f445f85ff13b2))))) (q (q (q (ReplayFast.packedGroup 6 0x1241bd807f23261c440d781b30e7e2c3c111803d064e4b4c0cc437b8b3e16845a39015152628ac2ce8ba70afa16545468b9b06f6407c3c385690e222e4c1ca92408ad318dc244937108810e5609083a7172e0e54035824d2552108c2b48adf0fc2048c24e8af2a03f0df4126824b0f721cfc29b82230c6618e4190901b85de060a546cb9b01222a345a38a65174e28ac549802f10121c1437e87b90e7e426480d837d074e434c5cb8b93202a1c5c111924115e60c84090849d02e1406e8998b2e951b4e549c6901f203600bc1b88a8d073a44cc596501b93ea288c02a901aa04718ec540501f8f0a011c1ba901b93ea284c1ce81f324e244cc38580052559405654981f3165d233e46788d299db07cc9d9916681cf1e1400b91090a560d541ab83cf2259005600a80e7243d119e2338ceca01731b47ffcbcf1ff7045c6024ff7885e46aa711ce2301ee03f47194e239d4a04247114fc580f2023269dcd3b0c6e34da2e6c5cd07d92ade28f8ab69f171a9c34a89bc9e5f1a4490b4ee5891211d46b6430389e60da2158c30305611b46368834485ef0bdc5cf47db88fa1f6a633c1f31169230e6128bd7020631ea1b6c05907660db23cecc6711861e7408b8ee49187319c46148cf882210244674edf87523aa628e93169ccf1814304851483770eac0dd46db8c0a181c36d4d2d8622332e5a1813c98cf319c6968ccb020e3362696c0ff2205319e08a879c9687494407543098c3a1d4c3f8868303ea0c222f2c5e5102a319c96c8b431e5e17946968ffb0fee3aa47fb4d2d9a5a3b7c08b8e669dbf319c96c8c671f160eac76f4f8b80863e2c63385e506aa0d5c1e484fb240e3b7a7c5cc6725b22d0c79785e510cd2d0e7e28d2d1f162d0c7fd4fc58bca20527c5c5e50222043469690e11ccd3b4e1d0879e8f1314ac1c945e598ce4b647c585e5028e02322f2cfc51cce010c87f8c671dbe17947fd8fc51cce3cbc7c58d2d0372041476990d116c211d420e804318ce00bc1aa83db1f9e0bf431b8441234e1e227e7c3ab1f9b12ac2064fc59f1634b42f281171ff53e2e89e916f1cf53e0e31b857f126d17962f28f829cf707941224e71a4d21dec0ab8b4196c64c6a2a4c42300d643dc1f385490892113424d867322351e56319931c8bcb2d0469680871e5e17947548ff70f8a1e547388e6696871f140848e669683319c76f8f8300de02343e28e67168203f47698429265e4a2c8e84b419f0601bc1d58e7b0f8a399c0468b4316823e2c21184a7240604cc839932f07ca479494a86210d6e19927c5c0fd1da53e0e0c1837518cd3cf684d865a8bcb319c2f28edf86e63fda2f2c499004a051c2118b4316821792754c37318cd39c607a8ed280eb021c03a4de7885217da3e3c39d0f8e48aa673d0c123c207d400991d4853b080c93d419383260a7263ac5b913452d968da868907f20f540794b598c4e1a12152c2a50fd5063e01980608313063c002818896af00ec567c08900e52946095914c90c330fc394c3731ea506ee1d785190a1e06ec27c45f787560e4a234c08907910a7e019829e88c340d439490aa86c72d9473884691f9a40549428f3d18ea11a4528901f16ca39c42fb837320162bec86f836309ba0f8c23045f788d2294480f83ad16ca39c45ab8b591bce2b3c57d90df07c644f489686671f0610b481285f71f8a04843f3413b885e1f4c8d5813b250221824ccc1570a7514f629e839288d3294480f8b651ce22d5c2348b5900863e2c80d8ce720160d2c6f383a31d520eb489e90ff06aa0d5c7c183e307d644b4216867307263f140f3851b16ba05dc812820f0406211421c89989d53339c805836f2029339e6f38d3b16ca39c4528901f0762010c5ab846916b244f41aa83571f060f8c1f58037225a10b41c991dd1f8a146c98c9024959f108c1f38ce694a33f3c2288f8b1dbe12c479e8fff20160eac1e2857d16ca39c40218fff20160d5c2618ea920460eac7c5901b1bce3f14567851f14a13b7e7c5901b1ffe402c1d58b651ce24a1469d804306aa411c0828edea08f2d9473883e300860d5c5ab8b59013a44b47a3918d205b351463f4243813a3d2c12144cd808613341ab4ea996ca4ddc7384e2190523aa48f18e208fd348b43f44fff86e631d27c5cb650f8a39c25b2cb651f9e3e2c7ff901b205a0f7c5b28fcf094e31d45ab846916b2411c1b980fd20163b7c1d58429025e0e4c5b783fb097a0d92823cc7516ca3f3c7ff901b205a00c45ab846916b20eb42118b75072615f428d91e520461fb481fc633265d40b65b28fcf1ffe406c2538afb240634ec07e8ede9fff31d47ff8b65022e3e2e5bc8d3a96cb3cf47c58b6510293ffe1ba90149f9f40547e6c37518e92d9604a8f3d16ca043480d4b659e7a2d947c5c1091a752d967c58f3d007e31d407a8edf16ea0dcc80583ab23c6486492e8b649f1b0eb41e24f8b87860f0479e8b5708d22d640848d3b15f6437c1ef83e5099e44b488786730895149627685248533015414c4f47886610c489644b987a60f44078447183c247fa230c3ad16ae11a45ac83651bce12e42ed842d072647747e28627204a11c489e81210fce3e0a1b1d13d1e8e11841d58469240e1a248b08363050a3e2c1a890ca9f17437c1ab8d3b008639c47c584a7022e406a7c5cf3d096203d43368ede9e8f11841e783ab0942) (ReplayFast.packedGroup 6 0x38e53a88091491017613d826f0385014e13d805d04de44f40e14009873614743cf87730c021ea43a0909903f61f8c85e808104464a6c17f800908a6014c30d84da80bb066414b820d029a038c02e8a4513ea0b1c3cf86fd04d605044f842c782a23b8c509426b9682054202ec1b304d60dc40d9815100ba408c85e81fb0e161c440ab87b326364c747a285e3056749ac157c4b50f361e2c2644297829a0a5c071420d829a038c1068297945606cc31d8b0e841b037c0cc81510a5e16f42be80e3029a0834883824b04a2492c0a8852f159a2af428e82970a6e14d431984c3133607a412789fb03662ac214bc79f213227ec1838a76841b0a5c106863b1f0e054406f82c7056618cc98e87a90e0e0abc5349209162d0b1e58481b3143d0ace126824b06760bba157c1510f721df42439268852f054414b863b1f0e437c26184871a910836106863b1f0d083610682978c762c5c0d98a32841b054428e85d30b9214bc160866b13421e7c84c863b133607b49cc8047217a4e820a6d38d168d038e0cc824d04960d0c0718b53168e037c0a8814d0bca441c19d8b4b05de0bac319931d0f3e4264864820d03b62c9c5829147150d08365a380df14ba045c55c810515b60bb48688a87143204841de8b4c829b08341a140e38686038c0a642918986093a135c63b1645095e0f3895081c705440cc820d01c6087e28f851d16750836126824b059e42a416a87e081c71a3c126824b01c608344b789630d861b5436786d912f625dc4bc89750c2e17848e7843d255d0836071815101be1a3c0cc857d041a0b4414882af04ae09ac1808305043e1cec0ab90c10a6e0a5c4c086c313190a5e30c91cf0cfe27a43e191270f2e0acc08082ca85231a3c2be86330d9e1adc3638537106220bc4c289810f3e2ce48e7917b05ed095e071819901be083416881510a5e1a3c126824b055e0a5c14891cf0cfe1f043e18745058e254c4c182ef04ad0b1e34781990afa0cec3618b73058e263c12b8956858f1a0c184929910ba087a14bc68f033215f44c08835052e262c19d86c30f9e18645b9898d0fe20c244248675043e4c0c39c42af8d1e1b5435e86d3130a25fc15782c70f9d0b4634787570eb643ec3eb91cf055e0a5e4c086cf052d0abe34786d50da62a344bf848705950a5e347898113161b64165843d130d0836347824b12ca0cec36186d50d9e1b645b9896d12d225ac4b3820d0c3a0c142ee843d055e48f432140e381be051c3478199049a092c19080e312c60be414b896b05de18645b9820d055e1d543ee876306621e3c4b486bd0da625b44b3847d1759083613d8279049607d41068958852f0be434786cd0d6e1b1c4b3896d12d20a5c1988761058f1fc423e8b9e81c70c8406f814702a21a3c2be828f058e0be419887650ec21d8c3a390fb0ea61fc43cb91cf01c618cc35b86c70a6e20cc41a898d0f3e2ce48bd8b9e81c70544347819904f609e4137827d049a092c1778b7307360b445b382cb270a20dc41c8add01c621b2168c2d10c324af4080884885a320dc41c898b10da1b4c21b898884af179c12b818103c90b1e19080df028e066413d827904de09f4126824b058e25e4177832905a22d9a194c321049a037c0a382c712f20a3c34784a912ea0ca435e897b08fa2eb43fd9212865312a42e982790dbe0cbc34642d1849a037c13e843d087e25d44b886d3094645844bb840912e50b1e147868f0d6e1b1c416414d86861a3c0cc857d049a092c5d082d1173614740a68321058e0ca40a382cf0306441c1778b930d6e1b1c29b879f08760a3c415882d92f625dc4e8921290570a3c17c83310eca1d8487d87f1239e20cc41a898d25962e7a21dc24d049620ac416896312d225b4965829724261fec5cf42cf849a092c16282ce86530534579832503060ca419083430d1e093412582ef0cb21b343638b930916259c4c3810d13d10b1e0a68321049a092c31982c7203505361a1824d0496257c0c18ba70c66053436a82ee829b2e9c0c1819917421a3c2be85c90bb20934125814d12ca25bc41889810c320a448e789e90f821f0c0528797059610d44a089850d8225fc21d83ed12f925063f8875306121a0c5cf821f225e1ce20a6c68f04fa0934125825106761b0c36c8af3128a259c0a68d2d1281251613e824d04a2407c4c3814d1a5a251280fc5e70522473c4f487c30f2e407c4bd89750c2e10f4321501f821a0b2a5d3c1830d1e09341258a8d174e0cec36186cf15e6263c4bc896b131618741828291239e27a43e080f5256d2e9e54681830d1e0934125896512de260c4c086590d6e0a448e78b93130a27a43e081010c3a0c1495b4a8d8daa1b1c4c1495f86860b54126824b21521f86126824b0d9e25e4164896a85ab093412582d5059a258a168c5a906850b1e126824b058e0b444b143438332174c13d827904de1a1c2de852f02a22e845a38ba7041a2cbc0fa895f12a22c3c0ee83430fc2060a4afc1990afa09ec13c81f5253208344a889612192151c39c895f0d2e087a3f0c32712b51f363e681d1046f08dc9a642c3a1560b0c9384787808e1fca2b4d09724910e5639d837ba182449a14cc34b07460a62127c03d25c106662d085950b3e2e6c2ce8199271a0dd4524849113ea1f1c50941998b3e28ac2ce8ba70b422d1c2be8595151a093c1258a93202a)) (q (ReplayFast.packedGroup 6 0x1d043be87e304461a8c93442ed85da3acc1508c1700de0dd475682f3811a42d2176c2a11d4e305c40487050dde4a6475242a18542305a16ac51f13410b4619c86dc85430a841ba8eac859f148c2cd917e8543305c15082cb86e63aaa163c3e50af10a862dc8d8f182e0b1c759913d05410b1e1d58ad315a219f427780e70f0a44242b880a90aea007c233856c85433a8c0e98ea4833b141403840a18142067214bc065266d0a4618d92d6851717bc64142798be20a8413342578c7e4c72128c3ab078909361ce839b198d092e2bf8938846f14741d4830c837f080c0ddc0370f7d052608a818281d703ac0c28145007a175c2e4827b04de09f41268251037e022c17d89a30be6215c1e493270292129c02d838b03761fcc1a8804301e217241378149232e08dc46783dd020a2aaa0dfc0eb030a06fc0a24237958e03f457141bf84fa06fc13780db04ae044413e826f01b609e40a1824b04a2223c11b8ac7260e03dc555425784fa09e40a1825715ee1f149838aad01fa2b4212bc24b04a2045c5568237808602b20dfc03d16ea06fc57b8c79020a2b4210fc6ab0d5224d20dfc11101ee31e457140eb830a087c0a28237037e28ac0758a92849f046c0c140eb872e2e5c017824d04a201c437e9099077a048407541bfa70a05140df806d049a0944075812106ea27d45078a33073a482408b86fd13f64264021878700f908de0c28145046e093c1ba8a01020a28ca127c24b04a2492c1ba8a0101fa27ea11bc14515be08dc0828b92846f05141258251249603f4561421f828a037c5798c7901ee2b7a0a2c21f046e299401e827b04f209bc13e824f16ea1f1452681450116294c0a1930701ea0a2a127c21f046e29944f8803d049e17cc9cb424f843e08dc532824f06aa010c5268a6901160434529424f843e08dc53285c90bb2051404583ed04de09f4125825100864e220a2c21f046e299401e85d70ba609ec13c85d904fa17cc96483c9264e298453884f908020eb4535868d2256051491883f1129a253c2ab894a846f00fc567803f22422bcc63c938b15be03d4561421f81be43949ca4185830a44f45824185943206141ba8b46842b17fc4e989d6830b286410a8b45043e465c8848184843f08545a2827b030209bc0e183ab143200f42e985c904de09f41e28b75093e12845a5836302922bb406d85190a2e033c26c84ef169e198c7c18b52842b0dcc50c420d89b2144a0c2cb53164e2a1c10680490752470a071c02f0fd9017e8219146807b0614071805f152628ac01e8b0f165e074e8a3909722c506663e58808807b00f4071818500be2a4c10f8a65145600bc0e9819904f609e4597821504062284022823683a70ea40e98b9b1d522cba10fc03d0b7200f401f87cd030a2c3c0c28a9301c60ea49cc8047238a2cba0c2c03d043e06fc0c2421f81c6054410f920916d21dec934857d006e14743f6803d0332174c2e4827904de16dc3438149049e0dd4524424f8d4e1a547c5823311c9087e9ca803d21ca037a071c199148a066402f83751741017e2dc803c80a741247579334807b066401e8b53150e28640298b6314ba202437e909922c62c9a029c03d150e2864024819916a6014c5a7851d075215f4106807f20661c2a029c5ab00a500f601e805e80bb202484a90ac807b017413c819900a615f42e9850109f616d42d58687007a2a9c55089f521be2a8c28e8a4b005e20243f687050e7e408c0d9804d0d2e1aa44c6403d80a606642d585b509f615f401e8a45149228fc0fd80e321be27c201ec2790ba6066402985b50d0e16ac02e827b042615f4137827d007a2ef45e0824f14e2202437e90990e0a1ee4106821f13ce490486983a702420b1a127c4fb21bd017e02985b500bd00f602481fb029a0b2c11181b30079017e02e8053033215f42e4826f00be093c55189f50b562a8428e8257149600bc03887050f7214d426181490a29093e0cc82f300be0664029857d049e291452485ab147e038c4f8825796f24e3a071c51d227a038a127c05d04f609e40cc821300a615f42d582cb044608840d982cf007b0c1c385871116d2055c3d98809007a2c9458e8a5506564cd43f18ae7162e1a8c2538087116900f601e851d0fc6095c53a837f049d095e34b92e8807b2efc5368327007a06e40ed934c80bf017c12b40e3941e00dc3f692090e0a1cfc3d982230d2e1f8a02fc0530b5609e40cc805d04f6084c2be820d00be29145248a3f142609341258ee30f3e1ce41118321064e287c177863304fd017e2d582790ba60664343857d0596088c110832103660b44183870b16d2055c14b83c300be2efc59290ad0522038a168c57d04420664167d13d1f0d0b2e02482790ba61a1c13d826f04fa1cec39c815721320c1c920807f177a2f04090837d074e434c163cbb7252a2eba12bc05304f2174c0cc868704f6084c2be826f154627d412b8321068e083416380870446292c8be873a858f2a9c45f867110ce2a7212bc9f5154e066402985ab04f2174c343805d04f6084c2eb825707560d941b4801f041a14b402f85f708ba465a02fc2c700be244c48686a3121d0b1e4b0895b0d46257212bc9f50332014c2d5827900ba09ec109827d00b60834811863b273206cc12b429780be21da135c1e7114108361798b5327222a1a02ed13d00b905360fd83a92325) (ReplayFast.packedGroup 6 0x4bd2356c12b05411a9e187935084230c7c10844f98746071a0d5c1ab09f11a8e038909b060d1a7e21687888d3709d4894469584fa09bc06c466b8266486a22ec66b08ba043c089810b19b11a4e3498695136a1a644d946958d3e1ab44de4693936e26e434d89b08d1b0e9c20e90a68d07160c0a681fb0002433233fd32921a500262c18009263919ae71b845d199a0464680445d8cd61a4c22e8d408cd738dc67d4643a2a601c21cac51f07290ba61e983d123a1064e17481928c370a6c17183408b7f0e6494f411da56a04742b6c71b0eb1132e6768c5e898f112c06e4467878624920d6c571035a15da22ec10d0226334a1e5c5230b2a15c218cc30703f60ea48dc41c783e644cc28f80050002071c84b927085e3131c2df84ca85234cfc94c423f8ada3fca11ec46708b906a689e819517fa0c6461182f10f8a309408d8c1f0c360f2c61481a9047a30b4255806f1346079a11ec66b184a30a40218063006e0d5c261823d183a022c96488570be630ac8ef8c211da64cd20d4c0430f8a309489e8c19006e06a46168357098608f460e808b2592215c615856f1fa6309a11ecfc9227d06a60218a03140212ac0d48c1d0cce0d5c3218c2a83530cec255808b24ea08fc11e817101a606a4148461b8632308c2d5861b0cd744f460c464389860d445f1461b98520c64611819517fa1f14612861b0c6e16d4616461b832a2ff401b804306ae30a42be84c326650bc60ca82f122390c6618c83cb832a4ddc5fe43199406280461483cb183a0c642c58581185a30ac33e864286330c64612811b183e0f2c60e819517fa066c60c8037090e2f8c282c39d26c50f2e18c8c251836121c61487c717c50d7e319899886330654178c7c517f90656052810901fa00d4150850506be0f2c7748c23032a307460d807116d21dec18c82f118510c665018a01209a15e46138c2d0732120c2c883ba85e301c438287b90b1e09fc319832f184e11f430d4195832a18cc3308659185a306c614858b057f147c3f64195866e065461482bf05de0bc40e7827918360c642d08c2b06fe2f8a321c36f18410c666148319185a306c5018a010d8a0dbc6108023089a2f8c1ef83e523ba0dfc6154319895216dc37242bf866e190c61684a90c7616dc370842706320afa321c2ab18520cbc34782b90c861ef493381cf1832306c0bb9031243d190e614858b065e309c19b89cd0b4230ac338845d046623320cac33703ae16b4933819505e118ee25492aa8af345c42d485788c3b162c1ce849126c5186e1cc86168c334884904461780e2053c91545e1a21e4a5c22545798dd647b21e5c50501fa045c612435f8a0a03f408b8c250af2042407e82a10a0a02947748be3006a02941e5832f184e0e9c1af85e1183917c684c851d0e9e003485e435f894e022c19b927502e24c4c1af80d8879718cc32c8c2d079630ac28e857f0fd90f2e1e58c1d0b1a201c2f0d1331835175e1c383c68af3141408480fd054202945008ee9140630a433085ab265e0e342bc45c9870e4cba2b6c1f3219d14162828375021203f4150856d0b9244f42538049019a00d41b985f11d76175c2f092908be3129c1d587f7011648342f88eb51d6e3b04899866707523b0a2f8c049215e01840d98ec50cce074c76e45efa21e4a8a2f3c60b0c120d922a8c6eb0aa1178601a91250df1175e1b98c751da917261b98eef1d9244f475e81d31dfe0ecc5708adf00461e14073801f072515b61ba80a52656141408480fd0542129c2b68c751b2915b628285c9021203f415083730ad917261ba80a5265515e62128427151515b6253856d1b3a365c128c5ab04a115b601a80710e0a1ee4253866714f629e46cb8d9f004647dc7fe450581fa045c01a85051db203340388701024a366c0248061036644f475f455780e2426c85e4505822e0dd407e8ef90b72042407e82a1022e0dd477c808b0be60c561b98ef080471094213912d06a60f941c3838d221e13b4260802306d106560eb917f2342149c0ca831489ef13d497744d1808a44ec26f84d106b6136e88790d4899309d4138814288cf119c4d386911349119e34e8697137511764df89a90d5226f216fc04307ce0b7a21fc41d0c6e1e821cac395044110f6339884c836f069410d81b688770f7c1a944378622050a215c41d074a47ca200c42325550e2e044881486ff14741ce82030f7e0014000856923a90dc61d692be86a342b43cf87a921321c1c85e800100e10d1e0d983008687039c8a1433980860ca63e98f4706ad0c261d6842b07250be637e920880b3016427b836885db07d493e42cba61201c2150c2a1227a3a8a150c2a105963ac41768eb30b2a148c17c8ead075e0c24755918309de0da4054805904150c261b98c1685f30b2c75882ed1d660be46a18eaa85f30dc460b42ed85423a9c17681b3182d05560aa929885db305c1658eb105da0dcc75583ab0b562b4c568916f127643fc9bb8cdf002e006440c91e50f550bb61508ea71d5a16249478d8e85970a8475382ed19be305c01981b321be130c1658ead0b1e0be2165cafb05423a9c16583731d560eac6c783011d6613bc9034305883a44fc31b847905ff46243d242cb85960a847538ad315a2363c17f8eb30603160c94742ff875a167c07384ef177215c217cc4611d490bde0fd858f0f3e1ea43dc80090ee6))) (q (q (ReplayFast.packedGroup 6 0xd5c00d91d0905720ac1b7882c90574ddc415879c905f00dc01a8e4c905747c4415482d86e6308a415c36f03060dbc08180ff19ad013e027836f22de4dba3f8c36f101d1ede04c91fa8e9300cc05346ad82521ab2174c36f05d1013e027836f06e6148c2ca91f10c26302c330814883bb45dc038409b8f6e1d22027d3770b2a0dbc04d87f1201a3a346488e03009e3e6c0ee8148809f0e8c027803506de0d2c7ef80a7836649c41c280a70e19203e1b98c5c8fe3026c08b880681370dbc407809b201a355c0ef8f9b19220a7c7ef409b901e0dbc40c809b05d30dcc635409b905620b417487f100aa0e8c032836f069649c4385875b01360a7c611482d83be4db2174d1ef03c20ba2053c0a700c120ae0ef836f1cd63934605829f1cb5203e1b7880e90330dbc9b7480f86e62fc2403c36f26e51fce082811105411fc61b78e5b02023b2233bc6810cee12c237dc06d0df515d663e85748fc301b48de839283bb148c0ee915a8fbb0dfc62f47d78282300a3e7c37f18ad1d9e603811b1819068623e8bf4805701b404e821701d601140e7825f0a8200ac26a81a08e5706a408288c2859b04140d4411d859a04721a2c3450c232da4860819c89e3043c27845a58222042474c4541a31a1ae487c44f1821239f214dc111021e4102103c3e705be150209ac137067e4c7c14d876725c604d43088207209e13c42d245978b2e1caa3e6c2b701dd149e29391ea8f9712444e445518aa211323dec4a90f7900a625484292406112c31d80288f9312b446a478b88ee10743c547c3892232b23e0c3e716a11ef626c85ad042e03ac19f935d05ca4c7c8f247ab86ea2f3a3d0d22721851e6e1f284cf09b51e5e155921e8907162c24185048f1f00dc2c8848d0a091e2e26c861322d60d4a3c4c4450c251e1e0f98f7885d3148c2ca803f09b2184c1ad85f505d20fb23bbcb030e611d8e8f08c568e9b123c18c45fb8bf61d323adc03923950976097825c8d3f0ed434f4759890e317a2d2c5a521211d5e08981b8827b0a24141813d10091456375851486f70dec8b34755876a108c3fc806b24163cfc900472b8a4645ca38cd0c90f3e2d0234cc4931a9103ce8dd8bcc802b05dc28f8067218200543b740bd817a03ca213c42725050dee0f9837b0e1518c61f1918d2259188e9cf93a88bd3027481645df90a207ec52f4569a18215a22e9c1f523a9172e192902a8b8b044c07d8c1e8adb2f7494c8bcc8ad7327c2c48c6c8ad34a6462f4567822e38e228ac6610a95143615580f30541125e8dd8cf6884f216c16a43c1a28e339498e401183e600421c0c0a3240903a61f284dd0e99004615684210256464438587192182004407441c580260e0452d818a802300440e243458f5a49b218cc37506de30da172c5a922e500a632391d107be00a45ae85db225a13aa169c60926590b160ea80788573074c79441d983b247ba158c42507be0f6214dc42322a10a4e0e98f208473080c2b4914682ab07d40d9815484630dcc6a5422b840648fa113c5f910c506468ff806b085202d205fc373200d02d604e803b235603b46a28143099202d405f918f032202b210dc6970d3a238a0e8c51d0b060c620d2c429013a47446a2882921c200ec63f844b08c6058c0cbc4c9230e050a0c9c5410cc23e3a0b0c62b092e0ae208fc427023e064c10d411f884e06dc08f8161125a109c0cb864d0895065e21382fd0bca16340dc864b0895047e0b0892d084e047c225861f0c9a191c118893305fa065c497411f823e064c48b8625034a24c20dbc647089506961698903044e24620b0c1d10c8e0584325811f0ba2172c2e785d316de109c407887f078216f42b5839282c3047c115887e823f109c2258161036e243c21a86150c4a193432586470a1a245c47b8193034a179408f8219123106964878161036e143447b81a50c4a245c0c98647042e08e448c82930f7a245414d850712550a6e2f4872a82c306dc21a8615125e074430f86250c9a192c3238933122e064c17e869d123208e408fc917068a051c14d806f023e0584476429b83d2240a11cc23910fd0746213844a836f06dc496892f0462074449842318c3e189432686471266245c34c819305f9074621391f6836f109c0e88933036e086e48b862508950746213861f089505860b0887e836f24b40c982ab0ba2172c2e785d316de109c33786310c9a191c17e81978d421b2c48c419385560b0416282cd13b22464498890305ca064c14d81970c3e192c0c088f7125624cc0e881e9044e08c4487892d036e1b2c49741b78d3206dc3e485de83a3187c499819311ee191c885829b05ca43840e882b125ee24b43de890f043624bc34c8362856308bc1738625122e49340b088ed0c46051c30a880f0a8e440421a83c10b7a17140378449087a159c365811f13b2064c14d81970a29047e070811f0ada0ac22e2c54705ce07a21e0c5cf0b8a174c2e885cb078217ba3a9c0eb225a443c1ef84488e8b147417b85348e370fc402a92768df303e47174311862202d466546dd8c0a181c36e46d58daa07ec0fa8dd08dab37741018fba8d9f2154060846e8c1f183c2ed449b871a1dda200c49b080108362d5820c8d7b1a8435e46c7875a40a235dc3af220901661d9805886270c4c35d40a78e4a029a362c3b326751b0e03492fa8d7b15f44e746b78696) (ReplayFast.packedGroup 6 0x322118c63310dd05d6254833b0cb24c4c0ba86e502930aa406c40c9834e03240a487c500860dcc6a58f9120a220243828727224606cc0c48e2b04a6030c9aa81051ddd05265ea8c851896018c90480370dfa0524648841121ed052623d854e8193032464c837320b1032606481a7029208c401788090e0204941b98f911d0206cc0668061009237da0a4cbd5190a312c60580632412045c37e871d073e106c31d8148873f0e7c1a5874f08f7147c4074411a4121c1426192c3101d06ae28781ab0a31003e8568751001e1e8a1adc1c30a2d08760e38c5c8193069c04b88d3019208743e2871d06b60dcc0888d4a86b704445ea421d81aa0874257848110fe033c0658c0a843b137c022835b259a120410e80cf110a21fc44084450a62222210ecc8518160fc4065887c8193069c4698097019211ec21a84af2619032606487c50e39032604b81a701aa1c74469887b0196221443a81ed01924b3443e821d0a62222432c81091abd087646983f11175032604b81a711a621ec06a88d106a6130c06484110a161204065887f10e61b5c10e887891a730e420cc3730d4d104620c841110f7302c1b98e808823032c20888868833234c20c887a91a30354468841311091c7638e90509177352c6428f91117638aa064cd5f1ebe32647d18e95019238aa467c7110101233670483a7038e3f92465c50b124921b60848e928b2f3d74088907089ef248c20c89dc86172d7427b426da2460d420d3c1a71196165a0d3c26d034e165c1b7830b21162e6c5d99063095220ac01187c510da232622490df08960f7c323912c90db3a6c5b081151ad1103e939899c8617165c1b7830b1f0a437c57d84c311ba0dd4467430b8b2e09b40d380910b1e0dbc7c2913d11920c2c43688ab0eb607b4239840f1057441c31d833b263e008a207c375194d101e254863b03da26c4203840f1355101e254863b03da26c420b8407120a27944d7426d8b2e09b441547138d124bfa136c7130b2e233413648cf8b1e28e45fa87451949233686f84c315f6163c46e88cd06ea233a46ec4ef076647d488448cf97ea121c3e38c608f6b133c06e82268e27165c41588cf0b2e0c2c43687130f6a15d627783b3221201642f3919701ce15d23dac37519491c4e34181af03f60d44261851309ce3d143d687b516d21c4c5da41a78b2e232c2cb882b034e165c2c788dd012a438471f8c3d01aa033444248dd8b2e069c04a90e10b1e035444280cf0196303a464d13d1191233e13685968fb712bc3ed88d4919b2ea470687452105069e2cb81a711970dd463741a7834e3d9c6b48e150222420489e87c51f5a3a6c90480370e0204946518049252520ae1ba8ca2834f165c0d38093227a1f142c780d5110a0c2c436882b11930dd4627486d86ea2f62415c58f006e105c282430b86ea2fd202bc78500ae4422136c36f1f09069e2cb858f095e1f6c43640518b0614740fd83a906a21a0c85e87e310a2476c94d855f034e49ac028830b04d9165e83a900f227a3e742cb90771056324a2cbcc9306e6165c829482b8b0620aa2cbcb99172e13bc1d980e70b2d231e0f388aa846f1c4c11b48c3a6ee495c49d48c189c2152a271c4e32139217e0fa861110bd22fe1d491b691773a040648c84916b0fbc273836a8c532d6434286290725223e0f989c290db024c46a486783ea1caa3e4c68f0f9120ae0aa8fe08e57148439592988ecf06cc947475b806e1412396c5210406451c395d2790ac11bae923879324491ace8c59180880b1acc20284548593272c16489c887970f2c39683328d7b01bc3954425a58a1d9a1c0c0690eb50c46212838082bb0574188429b8536490a113c60b044d1ac680a80ea82c31d2c0b045f180ca17c2321c51f0c8508de0328236827701b409d46a9850e0a0c10582d28d4f0c647a646a582d6112a0d6c6a7035918be76b80fd1cd517fe2ff862f0d561abc471462f91921a9446543fd87fa235c45d86b111c917fe46f88dd0d52231a2cac0210d1244e210dc8cd043623044644577813a43bc078404fa2ba013a0d6c1ad041615da18dc31f063615da247d0ef01d908562ff8215139a1af435289d4809f45bc02743cb8c5e0aea167cf5725620aea053c049014d093e24792ec809f093c1e5804f1a863e42127c3cb009e148c6a18c851a961654127882b059e1984801854b03661baa415c04f0796350c6a58183049e1654291861309b2040c4168eee849f0f2c0278d43190a352c1279003101237dc7ea878b82ee07cc8b2424f8796350c415804f1a96093c82846eb898615647ea459780b215d21e5c78b009e148c1ba83cb17a6165430991f10cc2302408a8c7687970ecc3c5852f02a2148c2ca84ef079602a42cb801f0f09165e291859524760e4c93186eb0b2d1e2e1ba878b009e350c624486383de011c92448498732482437e87711091216e1c18454909b0fbc22a484988aa0fbc884478b9a861e2c0278f988f1721241ba804f24121c0c86285950f15212602793828f17148c3c58c8921b220da41cc37518d120de0828c20906b32245908c8e8683043c7c4427384e60d02419c129253920c60ca8a591afd166e15b82ee83b33ba45e1404f8b360764027459b809e166c415c1d723dd166e1b7936f0b360dbc0c1811b0e39064e1f381928b3720ac291804f0b361364309882d8852)) (q (ReplayFast.packedGroup 6 0x3c0688712829f49a40a792088007147c001807081a303ac04880d106ea3fea068c375008628740b7858118e60ecc07384ef00b20f5405480d082df10741cc926f10061d8c3bd416d81a6003c38e40d3801e34c40698f3302de034c007816c82df1f140848e6a82db3ccc69881112019034e007809706c6069c69880d3201a19642548b5107ce21bc31740d39a6231ac19d8b4901d6045c7358ddd0122041476b809d1e960dcc80188090dfa42641de812102da03b406980d1070e466c1814097801e0d8c0d386d702de0ee404b913d0f8a07b406a887506ea30cc0658c0487731b5c0b784a9227a07b404883b88e3b0dbc41c436b895221bc097864707f644b419ec60906d505be36b816f0bca34c40878f3282df34c463585e510121bf484c8c6b095234c46ee809102060ef476b812102be19b40b78171067a43a236bc6d70f561b5c2f2811b0e270dd463646d79a62179408d900c8d8b21643f446ad8e7e1ecc84c80508b9b1ab403e45c39a8a29bc91b427d84fa09ec91a448585861e7c00592e48883000485e43d78f8e317a1eac36524721c4a11bc23710a10bbe1ea83d701e106260c485f084c318c4779424982220c6204fc11b0371003e124809f001e0dbc40e40bb856e4aa48fc82ef017610da124c249013e2e6c00784412752437c57d83df06ea29041308caa8883069c007809f04922bec46e84410b121212220c84715f62374220926f0ef643041ba8bf718a232a42bad14718c5135660880cb187d103e0668e40880f04540dc439f806a1412124c39f013e003c0d38249012e101c20787c5227a0e6423e80d50c32221478b80cf18a1092604f800f0492103e2c4850b090909261cf87c5227a027c2078bdb1ae2346466d84a9105606cc0dc81ed0491103e1cf913d001e027c0d38399012211f430c88d509523ed21cfc00f081e027c1cf8407001e027c5cd81a70882162420e8375148232a41d984ef11ba039c2b88b5f0cde137c4248c50890b0dd4654440f801e069c04f839f081d11061ba8c9c881f0e642038619081e104689e8c50881f0eec8be877a880f0dd45ed439f801e11f40d343958b86173204fc1a7001e027c23e836f06ea094e5f787c718b5000e00180070f4106263f1845323b5027e04f800f034e0e6486f8afb098623740c4847d24a9062623e8d4906ea319204fc00f034e062404f8252856b1f1406a425388fa163c04b87db07320dd412990f7098649545e64253979203545e280cb1109027e007818906de025c2c781a70fb6094c04f84b325f1094e1cc8319090a185c01780350f8a302204fc00f0312163c04b87db115620040d3837508fa23540f3839908fa48ac3bd8617006a00b406f809f01ee06a412987c518261844601425388520ecc0f4865905be11344ff82c6813f44ec06f8a0b17fe43dc1f384c309aa435c6a4910f013e47746204189801e0624129913d001e06242c781a706ea0e6462a82a988fa186212ec0e70d89094e1ba8bde8313003c0d3913d0b1e0dbc0c4837513e227cc5e985bf0ef2094c5eb8023080d094e84c836f17a6163c20e80911786200c3ff82a9052e2f7428d878510c6450a124c95504aa103a0c4c39906ea062423e84a90b1e186430b89b1006a07b43e08c008313163c1cc847d0c3248ac30b8c4d0ef6001c20e91e11889030e6a2825c801f0e549d48395001e41f40d38c95227a0ad45cd8b9d018612a401188c8818741bc64a8f9f006606cc01f90df15f6130c46e84751c0e41ec1d38049060e1c2c386870f0e460494384818900c2094c061840b019a0924748812b26aa3bf21cac00f227a356c7cf8c951012381c3c58fe2856b0dcc82a417583e60e52098c131056a03ba064c4091269003e0d380c902ea437c57d93a911ba003c1ef839f082211041808ba51742098483f4441a27a06bc0d9934f1f462c3c1304411952e382c5498260873f32645178a2b04c312a401181b72259003e86f84c3227a1044130841d001e0e9c024868d073e3f92208cc4b192e160c28e85350f3e432494c8c5c873f17c43cf90ac801f37040078e088703025487042619f3641c40d983011c0505d6064884702e9087620e84750c7e11020bac0c9034e0874130838102ea03a40d9837320b22df45bf8df7104a0124180905700523f54777851f02ee07cc52843818e3a0dcc7ea8df700921a32130cc85189631746768bf0843b4ea406441c5a18205dc1c087b7243d05d61b98f90801f0e942c181b30066071400740c9a27a0e7c06481a702ea29946898d5f14ce2f540d9821d1aae1f140118cd70c7603340c181ed04aa0244130421d94ce299420e8475043a357488483b30f0a13bc07383ef197e011c8a18571074e07bc337915e843b160c9478cbe82eb0e7c06481a7043a202437e909908221f140ba850b10121c040928e091f423a4c02481b3019a063a0bac0910b060c1c4558e0b02ea07b2208c8090dfa018c04884110aea2332208d09905520c1c701421d834e2fc41d3821c873f03240d3839f012e344c5ea8cff036612040678411095e165e3e280d508f7079c43a441190fe227c73b82a6873f025c1cf87c5082211ec285c78511ba2cfa23dc86d1eb910462c188c6873f025c257839f0aea202437e859700c6160c15488d509023d621cfcc91022230e2154c5830a3a200c96540c9a27a) (q (ReplayFast.packedGroup 6 0x27c1ba8bcf18e62fac1ac87cf18e10d669bb8ffa86170d6427283eb06161ae23a6c4fb06ad1afe06780cd1c691af61db857d0b16025a33ec869222221922e2c1d31f7d17061f78297a1321dc403f845503de4b9a10ec1d31cad027e1ba809f0439093e31e85c0843b08741b790e506320edc311811318ed09268ae8c48843b08741b7883717a508761b7821d049212343a684771069092610e8bef01d6093c12483b7009e322c2e2858b191e0e745138b211912045c20e8c090236027463b802b18b6312428f86bf24121c2c37e8297067200348cf45c5873a0edc0278c8b022e046c1dd8c0918ee1dec04e86bf0d7910961b78c8c843b093c1b78c8d17de08741b7811726ee3022127c36f17a50876645816d86fe316a04fc375013d02d605a8bdc813f03ac04f816d01520edc8728c410226188c640416d81d6027c0b680a90cfa0444620416d81d6027c21280a902da19f45238bf91952162c65685c5043a093a2e2c39d049e329420e8a47227a045c6298c1324120ce437e812118ca426403e800d23d11096075809f0b8a02a421246bd96d2482435e87d6800749bc3bd8b6900051af604e86bf188a28540154425884a1af465281171826434412746bd948e49bc08b877b18262da40829209185600ac62945c581d6027c33e4425884a171233ec0a917b917160548c80884b02a408d8bdc82db0edc027816d17b9093e0828c2a82db0edc027811726ee304a05ac1171825027e04f939f013e45bc05a816d010a093c2c08c2902023042127c39b090e0eec1278c070202307a127c77b02ae4bac0838c28816b027c8b780b5086a0ec421785e90aaa437c57d84cf0f4102d605a90e502db171461a8107054102d687280b517da044c5f240b5a1ca093c21a80b502da04640868c3482db301c0898bfe816b0194872803f00d60edc87084af00f21ff405a8233083605b461f8ca318a208ae5728c628143451c601409f81d6028404f8425059a121c21a913d0cfa1af41cd819b0f5610bc1d887d3024208ac2f3802a84570e6c1dd87792132053c3ad822b18891eae0a7858109c51af608b814f0a4330441bf8c02884b027c21a84870cfa44f4212814f97ee053c5f344258736138c1bf9269084a3182271cc6318a206fe29081be884b1dec3bc8b6904ae482462241cd8a3a080c0bb8845001a4532050cbc300ca03ac04f84e317b602845e3841f090e49a43f48779001a4264924820317990286075809f1786138c5ed8581084a2f640e680a10a332f140868bc88143138c5ed8581084a2f641d889f3014208745e68bcb17be18dc1e041cd93e602740158bcb179a05dc0e644e3886a19f2212c39b24de1de45e68257a132080c950912e813f027c2128256884f045c6084425886a109212bc09f17a204645e2409f813e095c271809f04ae046c9bb81b884af2f445e4937717b6109c5e6409f886a027c35e8bd1020e2f1a04fc09f04ae138e08d8bed06fe316212bd0d10b022f445ec85bf0ef6055c12b409fa6ee027c5ed40af8086436c05784e30161103e067840e879724ec26c8a7d0a310aee15d862d07951e868df90728d0343bc3e9421d8266087233ec5ad127643fc9bb84d903ae0e5400b86f521da153233cc3731aa509761b98d50843b128c1d885b7085e488c25f846f07ee0fd48478679225a146410e8512839f006c1ab40a981520ecc2f3825c815316841da910909de179c1fb83f501ce15c40548681211e44b428940a1826610bc77688050f9a028c27281cf085e04c40508eec84bb168433e825c8f2b437c2678afb00d6442446e869f044d1b7e21785e8839b080c290842f1dc203c409082ab039a08aa213c39b0b02109a2e0c635256a0d3c1a685c08b87170c3e943e18b062ec40fd87a90e820f822efc5830bbd181e211832f093a0ed43fc929686770cec32c863b09521b7c303910e80a301446fc4763890e2a123a9c1171c951d3e27290f28e3b045474447138c1e050236bc53f072508161cc820485ff18fc17f89a08d8b0e74937841d0be21de2028c0710dfa426438287b30e7e2e04028905c8d5b183c038462f83e607ec694436d9a3607ec65a417b86da1a240bd46118ce2219a307c7050d5a1bf227bc1fb03e63f72064c4f708160322220c1f325a90f560f981fb1fd901465c180508607080c68f405180a2417a10ec4ed0c1d08161ce8e1683b707ec1d485210c221efc3858440812f025c00780d3a0220dd4638409781a64ea404b41a781f63b720b7c10d1cdd04b60868e6881a7025c0078363034e034c09683750e3a31b423e84a917d601940db8c7324d205b43bd841b02ae1e54225412d834e003c04b836301a605bc096837501a504b650b8a1b08ee10741cc814717d601940db8c730b0205b43f49269001a200c3bc816b02c6059c84c884b1046204c03f812d052a08120b7c0d306ea034c1b78c6881a731ac12280d31bba076c1d380491efa3eec0b79013036e0dcc80141b791ba2bea0b7c6d52385034e63585e5169203ac1b990df15f6400c26183db0bf2133c46e90130a3a034c80684a9004606dc3a940d38c7e443410e4097801e034c3d5809701a6003c0b7830306ea1f141dcc10918090c0e1ba811118d905be1ba8c3282db160436240d18222401204bc0d3001e1eac0b68097001e0d8c06884a9105503460b680d3034e) (ReplayFast.packedGroup 6 0x2da43bd809f06ea32743b18028813f45bc8ae815106ea027c1658029076e013c1028bdd18a632949048b690ef616fc2be859106b21954656420582a20dd404f83b70052085c048804f0b120aa40fd820f117222842a281e30a8e0b0445e83b70052085c048804f041e22dc2f1858902a20dd404f82cb040a10d487f893b0876005c00e833d07ca14942ed86150c8a1f543af82f1098a12dc25a855f05da1eb41048bcc85530edc02782cb040a2f9c5fa82a917850b2e1db804f08460ec41658a470f550b2e01483b7009e085c1078423076202442c482cb03f61fbc45c86d711410b2e21183b113ee1eaa04fd16f013d02d62c4839d05da158411c409fa2ba05441ba809f016a0b2c5f98bd7189a0f043ad42cb82a20dd404f80b526ee0edc027820500520dd424383bb0ef64304165856d17950b2e30c824d822e300205ad377076e013c01482170b1202d42b5409f813e0cd41d883b7009e00a487f8017005a0da4273824d17e62f5c64f81db18bd0936014848707760b2c3bd877d16d21ecc0388bdd049a49b219ac3b70052085c048804f0b122fe4620937701aa304c065820f275e3192165cbe9179a1d6c622409f876e013c25183b1005243fc2f38017005a0d9c1b483f507ee139c27988c3066a2f5c04f8c5f0596327a19ac029076e013c87f802d002e24ec26c9377066a12341dd877b16d243040388bdd25322f2a1ddc02907762a14282c39d17f112365f4850517990cd6239848d0b0a16a419a86e489470edc01482170122013c2c885890ad632b45fc84a3090e083c6338c648b0b2f7c6508117182916060358776888f033c223414f876a053a2b0c0470fa1148610b83b70afa164400744d3824203ba241c63f05ee4c72229c1f50d861cac22987e6888f033472143e982aa32da185c39d06150f0624387da8733019428e87b124490c2e1cc8bf482db011c2e0414f8cf616742b8409f873a0e6c7084029a27a0dd4014809f18da0dbc63480eb003e00a41ba814f02da45bc638416d80520dd46398c47029e2fac38c914718ad053e0148375013e31b4075836f18d2007c014837518e644f4014837517d60e745e78c47037e315a09ac03f21fe01ac1d8842307261f1486f8afb102a133c04a852d093a188426340a188660c2a00fc7852212005c00f860b06aa2c0c46e402986ea027c050814f00521f141b790e50632302401f82c5021631da014c09f06ea02840a780eb02da00a418c836f17a60dbc3e28109181100a61b783b7009e08c45e98bef0f8a302409a8c89006a289c2d080fd0906308464784a9067e17f401441358f8a302401a85a1093a04d430e8c8e82db0dd4050842523b205b4118915d06de2f4c5f78c5b037e31220b6c42506de2f4c0b68bee84630dbc645414f86de321a050c0eb0152053c1ba8231227a02821bfc1230fcd02861bf803f058a47f40508c11021606e2050d0df09860dfc01f82c501421a640858c808143304c5f08c010e3202821bfd0e5188230bc1bf916f187d0dfe28e858121be2f9426185350f3e43248a38c308463053c075809f06ea1f1405490e50462327c61d84931ce108c68b78c9c829f03ac054814e83b303ac054414f81d6027c1ba87d70462053c3e281d884ab479490141d989b2239c2d68359105a07620a7c255178644f45fc8be50926053a12acbf717861f145fc85810a3a44f45f38037029e1fb423984910c662fec43786db03b108c61db80eb06ea027c3eb87c504620954047844701aa0e741bf8ca91882304c1f483c0888f2f6c3e283b7011e2f245e280d509260f06065887f073f24ec2d6844506b109563e28255073e0f0465443e9888e1f0a1e0cc1311ce0454640439f873a09541bfd13d09c6136449d90ff0b5a10ec1f28017003a0d6419e86b284ab1f145ed8bdd178a27cc89e88e709b224ec2d687bd17962f441f291e50a962f7c12a8269088a16143e5423181d60dd404f87d70f8a08c41e0837f18820424609437f8a5e0dfc2c085211862124c1cf43c184622f245ee8bcd227a0fa45e583b115ca2f62118c0eb0f8a0f0489e84d3148e31946098c530046050428f81770e0a1bbc0e582ab01fa30ac11887a123f2162c00d8021014632b41b5835689a744f4297837f0a3a16042908c45032a08c601b85050fda11cc11843c197ba134c5ec8bcd0406160428e839d227a2f2c1e091470c6643043d68561209219bc5ef84a9067e16dc37044d397ba0ec45e683e9840616041ce913d1796451c93e90c909ce1e7c1b4860d263502be26980af221e1a241f447d781522fcc5eb87d7181a00d464f839b2746317a3ebc7d726ee32723edc47d19351f5e64f8bf30fba2f5a3e7c8af00fd17ee13483e50bf51f0601980311ca11efe12a89008aa3075c33085508f6f4d1478947aba1fe24ec00c8d748f4304cc95446ff83a63f5a226c3e721ee249c22646db895216dc41545b184621fb219ec60b0679111e23986550b6213648b986db23ca111a288c5110dfe144a372cb6b0dca1af653e83668d67192c359435989b224ec3098b6b0bce479204fc09f06ea0d6435e80eb06de1e5463446bd86ea027c1ac8bcf0d7a041460e46bd979e1af40888c328d7b0edc0278bcf0d7a10d4868900a8d7b31c463786bd0006315a1acc09f06ea0d64639848722de31c42c092690ef6055c8a08c5686b3)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x3c9a004d2090e0a1bbc3dc86fd0a3e05dc0dd921f23d214e40ff824e800f044c6a3400386ea0dbc001839d17de001c001839d01bd001e00183750616001c001839d06ea2fcc001839d00120dd408b8be100534344166400780060e741ba8bf300060e74004837502222f92001c02900120dbc1ba809f00062fbc0e38c5a8007000c003800906ea00a404f80df038e284c00f40df8782001a001c003005209040044003801200a404f83750b1e185c9158005000200d43bd877916d2426406f8147000610d408e825318062fa4630815f22f206a2001c0df0052027c0048617006a163c1db806f042e02441ba852f046207c419d803d07ae027c01483750012185c01a858f0c3208c40f8811b000601b41ba8411188a300c50a8242800700a41ba809f0b1e071c0018bf4846300241ba81a9020a0f5a0f8d0d117c2071c60140df83e2037c00f800683e300241eb8029013e0dd40888be5038e30c208ed0c102ae050428f86410c86072c13f81f10239001e1ba8007073614120d0ca3b17ea28e43898c0e800f001c014800906de027c1ba81a1144228942128bef0c1e121c0a0823083430acc1db800900de00a410b8091000e027c2c7852f05ee147418c82ad0922025c01e85bd0f8a44f40d0868306a207ec0d784c31cce0d4c1ab802307ca00b431d80710fda07b413487050bc6228c3dc873f0f664dec12b41a186ea0682156c00708e600a4004809f06ea163c15643198052090604f83750482071c3ac42f780120dd404f802917f20b0e0e38c648567001c23980290012027c1ba858f067a0db41b582ad884614745ad84490c660f9c7fe87ed0f3e000401a9099217a2f82129c86b1805001e0148009013e018c1ba858f07761dec3bc8b6902ae42640a080710002001c15687e917f20e7412942ad8706106c29b8439055a42f45f0844d17e50ab6609844d193d094e014809f06ea163c1dd877b16d201c4003806304a5095e014836f013e163c11082b31e89094e3f491e118c908c660487c5190d0026004837506de2f4c5118a270462094c643825709260c642c082ac84af0dd41b78c5b06ea027c014825723662c0212bc37506de094c6438231144e288c5994253890e0dbc1ba802904a6027a118c37506de288404f80290b1e323428e8257190e08c42398bef05ee14dc3198b5b055b11f4644425786de0dd46468a210052027c5f7848318ee4a0462d8c490e324a62118c36f06ea32348ec8029013e48ac3bd877d02ae43043d982ad18b500261ba800904622f6423e800904620dd40148bc30586027a0b6c3b3221213bc0b68784846308c402b82310052085c04f852f076e0ccc1b682450922025c01e85bd108e03a486f84cf04ad0cce1998375061600a404f922b0f8e1df43bc87b307ed062684c818887ef4264632818918c10cce11883750616027c014858f17ea16fc3bd877d02ae43043d9833317f20f061ba89f5003d0cce1ba835d17d20ab604f80290b1e4a64095423186ea0f0404f802906ea0ab43e3823114261e52156c375061600a404f8bf517e611dc5808be884630dd41e08230855307cc24290aa846300a404f82310f8e0dd404f80290b1e318463286c518bd08c61ba830b17f22fd45f982a917d100261ba823113e20fdc00f823106ea0fdc21183b70052085c0488bc313de0ec404f8bdd03f61234239849309222f245ef8401097e2f44004863310de2f1c1998bcd041e0ab4458448d813e0dd41188bc3058600a21fbc37504622f0c014809f17ae121c161c7c7179908c611883750f0a1e5486f804713ea284c26182c287af0dd401483d7013d09061ba848717e508c603583b1013e00a42c7823107ee108c24e8731065e1fe41c983e507be18cc28d8537048217bc21dc4bb21bd09061ba8029013e09044fa82f714890f5e1eb8bf288230dd4014809f17da1f1c62c43f786ea027c014858f21be130c1fb848717e6327c518874487ef0dd404f80290b1e0eec3bd81572156352463242318052085c1db81350052085c1db8095013e14bc118436d86ea11f42498c3c86d70dd4243849318750cf61ba934086771f2404b43358a3e434a161c09f0052163c1ce82c285e318cc96e42cb83664a3469242af8366464a154c09f0052163c20e926f19ce1dea12bc50706760792124c0d5120508e610b852f03ce083c450862f06da0fa46634231807e0d5c26e84cf06aa01ac1d890e102f303741f6852d07a20e4a095d0ab04fe178c2e9926d02f204aa102c59d012d054626784ea82570abc27440b58c1e202204fc09f06ea08c41b7916f06ea027c1248375013e2f4c1db804f191a00a490487050dde4a6462d409fa27a027c1ba820502a20aa41ba809f17ee00a40fd80b50a42328c628820504ae0e745208151042e0edc01190df15f60f7c63188150e561f9c11c80950ce204ac0238cab06d630a205ac25706ea027c1028a4102a200a410b83b7016a32a42c093a884af027c1ba8bdb227a027c1ba820502a2095c154c01f1951095e04f837517ee0e742714205a27a027c1ba8257195208140a8879484af027c1ba8c9d17ee0e740148589016a328c937877904ae318a05ac375013e2fdc0148c51076202d46314205813e0dd4208809f06ea2f6c64e8bf7005229040a88217076e1e3c9048cab040a32a4104c4ef01ce16740a78096840b) (ReplayFast.packedGroup 6 0x92c1f4916f227a437c26182e908da30dc7a983471e1d11b60fd885106e61c2c3888c3d187e055c39f87b30a3a160c3f18223209219bc29d8321188618cc2da934687d31f1406a830196ea00f41d6806b08460e4c24c87f915f6437c1ef8507225a24943138e7301824a52174cf3106e630ca164c0d30716092e9bc86a681a7208c65982c90496034c682808d1595034e41182c907564c446848cb3049633e42c381fb0a3a2f24046804901a5092e41183ab2622342452985550b722dd41e28bc91a0611cc375867105421f141cf806d199a03546828629019a092a164ccb319fa44f424b8cf481a72e3493d86711a05007600e8b7922de034a10fc4a311721dda069c2e921ca1f144238afb21be034c45e835081a7130c42382c90092034c0fd83070e161c4438681570e7e1ecc09283590b060c0429d87e3043e088c0d984a90d2e120a1acc7cb0fba1f04944421f860e1c2c0ab8583060214ec0d9863307ee1044011844a81a70f7c87288150aaa03ac37087c301a604d4066912d0d320d64254844502d6059c2de83630afe19c449b891b1272487410f4359a1ca1a643e1802301a6155445a84c70b7a0d8c888932485930ea426783df21ca211c2aa887d111212443f4847d225a04d40fd85830eee0b2425488b709450b26444887d00460f7c42390e5116a131c25185bd252e189423f81830bf60b22174c2e906a20dcc1b542e980d600fc87280e9108e2bec86f827d0f8a03cc0fd83590fd213ac174851d0b06015424e84a924f61ddc33884a286b30dcc3ed834709d10ba626784c307be21f43f484eb225a443c2c1885106b2131a079c2e9097d00762aa801d094e0fa407985ab241a2dd44d1838907561364309835305ca444496684490a4a07ec236837307e2276c5ef43e9803a129c5e18373197a0eac3fb913d078a022c65a857d07d232e2079c01d094e44f407983ab0fee10341e2808b060748442aa820f03ce08440fd83028423264c20b841511fe0a2c4cb40f3a27a084404580f2889320bc5e740f38c960d7c2d6837301e50846325835f094e15545c685d7079a16e42da85250892084496686510ece0d1c5e94767894e175c1b983f11161192e12e8bda8b5b2f4c1a38d2e8a4b2f641b98d4e86bf2f2c1b98d1086b30d7c385401d87820cf4436882506e6138c89e8425119243fc49d84d9003a0f7c1f285250bb6192c1ac857d0b5a1d9c1eb48c990ce147489e842500920ea440982032172449a463cc4f18924d5c62a41c98c3207243eb48bd86320cec2c188bb873205542a348b98b0e22de338872b0b2122d64238023048a18ec0f2446d8aaa353c5318a610af235542c3867108fe271a17bc2f708d919463288d3513b60d8a458c4a70aaa2f7c10889da905f0dcc6974211894e4cbc108831302e1000e001882e8dab000c36a46b180061ac2457c003265522ae0018b0a9147000c5d1489f800628a2444c00314552206001907a90fb000c517487b80062e720c1c003030521b60018a6490d3000c6ae48678006356a432c003172d218e0018b9490b3000c5c8484b80063d72424c003158521160018b2e9073000c5d0483780062a5241ac003161920ae0018b10904b000c5ea4823800633fa40ec00319d5204e0018d22901f000c6af480380062e92400c00317311ffe0018af48fdf000c54b45938006164a3f4c00319291f760018f9e8fb7000c82a47d780063f8a3eac00320e91f460018f5a8f97000c748437780060dda3e4c00320251f1e001900c8f87000c5a447bd8006355a3d8c00320dd1e3e0018b928efb000c836477b800635623bcc00320f11dde0018c928ec7000c562475f8006396a3adc0031d1d1d660018e928e8b000c746471d8006302a38cc00319ad1c4e0018e3a8dcb000c56046e1800639aa36bc00320ed1b160018c968d87000c83846b3800641fa34cc003201d1a0e0018f328c8b000c7af464380063d62320c003166118860018ec88c3b000c6cc461980063bf230bc0031dfd18560018ebc8c1f000c56f460d80063bea2fec0031df1178e0018f008b83000c61145bf80063bba2d4c0031dad16460018c5c8b1f000c7dd458b80063f7a2c4c0031fa916160018fe08adb000c7f3456b80063c8a2a3c0031ba115160018fe48a5f000c82b45218006414a282c0031d0113ae0018c8489d3000c7c844e38006352a262c00320a112fe0019002896f000c82c44b580063242251c0031931124e0018c388923000c635448d800628b2243c0031f3912160018f7c8907000c7d1447d8006312a23bc0031e2111660018f72889b000c7cd443980063932212c0031a2510860018fa08823000c58743f780062c4a1ebc0031a610f060018a668777000c6c143b7800638221cec0031b590e6e0018e048733000c6e043758006380a1b7c00315250db60018a9086d7000c6fb435180062fc219ec003197d0cee0018e068667000c705431980063772151c49d084604bc09982a28617022c3fb424f875211fc12742bd8c560af498742f7842211aa0e8cd19196a07445e542b38ce20d8a156c003102a352a12bc32b10bd094e22c855d116a116a127c4210731090e08985e48483351c0858cdc84631c7481741ff99aa042c69e41f183ca01e20d4c1a9228d06ee0898d3c83532dec527411da412348206fcfa5037e3fa204fcf15037e)) (q (ReplayFast.packedGroup 6 0x30c2187c3a9037e16420f5c1eb056f1c74187843883d700740f5823b91ce115a0f5c01d0006085c07585df056e18e400183a90a3a07ac34e823b009203340e988090dfa1c0484c8125102e018409081af065e409c2be857f269e008c08a81830c7615b2197c4c306ae006c3368194847721f411d80fd09521b6c2e0886f2406191c9be882c847717842bf84a283d7000c1d484230d3a0ec490481bf0e0a1bf438085910f7242640928049019a279c40b806103de04840d7930f0b6e07ac31d832f0ada18cc97441eb830607ac99e823b067e15b22dbc5550b6e065431587a08d3b0ea40df86758fe2162231cc7e903a61f5a2f0c3a90eee128c338872d0b21177e3ee84c78a3a0ea498b845888cf391c7288ab3155e1ab222bc11503050e466238c5114222834356437797fe074c719430f83a61d7a15bc49304e7074c2b542698216060a133c0d30072068a114c457061e09ca0d4c033009206cc1c840bb81f2170203fc0cf01961c7201cc147007e01fc8b787c501aa0e2c40a803900f20794053860b0c1209dc14386050386119c28b40a7a70a2bec1ef803f06ae133c3e280e9225a4a5c15b886f255212642648267017500e60a387c501aa20541c58afb07be00fc1ab84cf22de03a42aa820f035239ec114826900722ff41a38e2c807307ec1d480cb007220341bb8ecd014e30a21bbc1fb0b060d1c4888a0314020f0c2f0426982461f9c07a8e61068e300a114c3a9045230747628049238908a609187e701ea395a0d4c0e922de1f140a380d515f600fc1ab84c30716205426781a90aaa083c1ef876704520ddc0fd826915aa3b0456b8583221e44b494b89110786131a134c3df099e1f140a3812301ea23ac5588ab5027e443c89692970932131a0d4c555041e0b0413481e50bbe06a411780f90dd638b20d4c0f91d8a06a471245df8ece08a40fd88fe86ef392407a8eb8845f0d1c1bb4229819e032c600407f828e4ea401f8147058a060c03f875d00f201cc06a8229045e177c085871d0ebe033c10187e7029624322efc10b087101fe01f82c5030647f43e283a90d3a1aac389820325aa1bbc38880f900fe01242e0453b825218321bbc32503f60ea42c185df04464a7439d87390252049c0ab87730a761f8c31c86750fbe1db41bb46d5841e1b5406a88768f7f033c0658be08ecf391c07a8eb68e271d7c07a86208dd7032c3df46ab8f9603d430c469d887203d430a41a3a27a068a34bc3ad0c4b023493241a3834634543128cc08d130eac87883688c4b0ea45eb8049238a34920d1d13d034517ee090929488db0dcc6aa4465894a4d9a15ac1290c49068e23680d30346051c15a808d073f16ac93283cd09b224ec2228b6a8347051c15a808d03460e7c5e141a3828e068c1cfc0cf0b2d068e1d48bdb179e160c0fd839f0756068c5c68bdf17b20cac419439f97b607ec2c18bd324661f141958b8d0bf616d45ef42b5856a11941d5839f241918960918cee873f05141cf446588ca0dcc3e288e703fd11963e288e7178a042c5e842b5828e15542328bc3198a033c2d68cc30c4a0eac2dc9311199215fc33882b50ca118965e18373197911962d68625075616e49888697019e0f1423985e70752051c2aa87c5028a008c06a84650d3a2ddc094870b0e1e430438f870902b203043448d710dd619c43558cf108b601b42018629123e111449f4689a28e15fc69540c191de1c4c09f86890182472234ec0cf07560f142399311075215546b48d6d0afe204431489390d3a23bc0918cef0e261a24076471387560d9c1b280c9002e40da34ec1470242132440b870f0e3e056434e87eb126911962aa8d191a2e34749ad81290afe24e423288ee8d2f15545ed8bd917be15fc33887c5028e03545e280cb0ca3204431489388c4f16ec80046258b5a0d7c2dc87c50bf614941b98b770e1643048a38d208bf7051c06a8bdb17a62f645e283f10252120406585d70afe2f7c25288ed236a24822ebc923236a23ba2d6c5b916e902f631580bc88db44f4236449786e6138a236c33d08d3209421ec42505d3074c409429d87524712069c01d01a60a741748daf087a3cd48b7913d1ec63c4c1a38c3a887b2d5c71e92591e26022401f835721ba130c79281d503523d0a18ec37320090ba600e80d316f20a72164c37320b90a761ba864321ca1f1c25a829d108e113214ec3070e16430494c858a81a700746608d0101a60ba45eb829d1a660b249bb8d6285d31ef41d5855519b20a7469981fb05d2358c2d58acb078a1284255816717ae35846b380cd0ce2161c488831d12710ba65eb82c9868e44f468a429da1ce1ef2069c01d1a9a0dcc5eb401d803a034c14e82c8855f12646fd843d16b50a7623482e9053a369c1d593111b6e161c5f2913d1b4605546d2429d88d20ba41d483ab262245bc89e846d053a07ec24b8c3f1eda3c5c0248587055d125e0fd83a90a3a160c24b8347188630f4338872b1861125e6178f151e360124998429d98660d8c79c8f37009219c42bf851d053a3c72236d0df099e2bec1ef80e90756179c035849916ea00f42f7446985d20e743418493012a012418390e10e1a1c4c0928031019a211c03081b308ed0ba61f482e907390fa61d585b908d10ba601f87c5108e437c162871308ee130c0c181a90ad50b2606982c905d236ac1b98be485d3) (ReplayFast.packedGroup 6 0x5ac1e78a7d06c6230c10a42b7834634d423a841d179e0ea469b851d06e634bc1d58fcd06c634ec2bf86710d12139c2ae87ad0f5e1e0c3848775080a10fa0e8c1a30752343468b841d08ea2f2c183870f0e120dcc68883ab03a243fc906801709560d9c9ad884c83a334340e884e70d11093e03e821d00060ea425083ad0d8e48341e282b706060e4401b81bf0342093c1b18ee71f81068601b857d07520fe40fd92090e0a1bf43d99099217a214402381a106d2139c27d855f06ae1474021842687f300dc6388ee706c50e4625083ad241a0ea4130839107ef07ec0cc439189420eb49068261005e0f142be86c71f0222741b14303856e0eb425083c50afa4834363839107ee0c0c1a381551a4d0c0e25083ad0d8e483415b83f7078a0dcc1818d2e87ef0ea45e78bdb17be1474869879f21321dcc2f891db0fc6106c81c4391875a12841e2857d241a1b1c6868bcb1a32347418386370e16055c13f8d0a856f12841d6920d034602d401b824d056e093e0d9824e856f12841d6920d006e0934136c1d31f790986623839118a200b4136424f80920ea40fd9261232509366368c9d146a28c435640b59f4e3dfc58c8b15016a313210ec2b7042e03ac03e808b00060934021824f0b7217cc87f835710ae0bec1aa84c307b60fdc10e802f07f23b9c5c4811b020a09840dc43f9971e041408d8ef70c620bf210ecc8b191e087464443f78b72268c239808b10ae17cc0218355259a4c9c17d837300860d541ab84c321fe0fdc1fc857f1482046c0dc863105990fe61a5804306aa0d5c87f855507f20fc433889df09ae46ac16643f987b60ea40328ca3147a147431b811b23e62d8431891de87ef01541a583a900ca32ac653851d083a0fc42a7876f0f3e1dac3c692d087bb13841f590da849f010c04585b90be643fc1ab885705f60d5499384c3259a093c1b9905d20c214742bf9026849f15546438c9b193a32841a583f10ce215fc12789df184a4c8c345438986e63e4a126c08b07ba16e42f9885705f6268c1e48389061e093401b83f7022e0dcc7438ee71d150fde23983a9022e30441fb8c14849b09341b9875287ef303c33883f726690f7604585b90be6215c17d83c907120c3c1ee83730dfe3e4a1eec3a9189a327464d8ca10afe0f72187c5b91276455c187861287bb19c43968c5e856f01f415b937707ba068a1fbc41d0f3e1e943b890c508aa100c21f43dd81161e6402183770b720d5c4d182fb06aa130c23983db0a4a10741ee83731aa2355410ec21d0a650f761d4806517b62f4c5ef851d0c6e0d2c8f94377811616e442b42b7800601f415b85b30116136449d832f85f649945b586f5061f03740eb9158856f01f40d1808b00ca16e42f989a310ae0bec3258473056e0c3c1ee832986e63352187c51d08e60adc23686370afe155429286710cfa10aa15bc51d178a2f4c5ec8bdf07ba0d2c15b40bda44602f423742e995960d7a15bc637085508763fa843e80fb0ea415b82e500fa06fc2c792090dfa4264183859083d7216443187c70d5a1ec203ec2e503d60adc10e8043042e03ac1d4830f0092074c32088090dfa426403e8121020a0ca431041eb856e000c0f542e5856e0ba441242b7843a109423e82b726ee1f7215bc02f098d087e08d8182843b0adc2348117000611a40f58117089907ae25a81d30b1506866348c8b144a288435640038f8a000a0c4c0710e0a1bf43d981888007000c0f5801d0342087c172821d1c6a02341a3839f1c81087602483a9094e08740fd834703660dcc8c9857d0b0e0f141c383ab265e3a1c32a8e8a85cb00bc7188467094e48341d583731c95087e2aa8c0117fe27f44fc8c05006e129c3568c110b56136449d920d16d62dd41ef83ab0caa444460783f918124d5c60a41a1800607ac00e81a1019a087c172808d073e165a172c115019a06a42f281d3094e0b941bb8fc085cb129c1d4851d10121c1437e87b92132205c090832f204e14e42be86330b920f1210fc1a1003a07ac10f4253a41e0d5a10fc0350d46202437e909922c63dba0d0c01d006a000c0f5821f034230cc0468a09140a0e7c3568c3e8343129c0d0825305ca0dde2d584d9241a19845b542e5894e0ea42aa8c7103f60b94651837719160eac98883c5195615f4338872b18c50dde428870b218215d2172c4a70d8e1cc410781e70421094e2aa84070b56136449d920d16d62dd41ef83ab0caa44441fc811516c231dc9ab82fc83430ea490481bf0e0a1bf43d98c57031342641d487e30312476c33785fb0341087e2aa8c2f0722129c2d584d912763e341e28b6b07be0eac32a83f92222231a001c1eb003a000c15b821f08ee124c34180cd0351087e10f80cd04a6074c0d4858e84a70ea424283f7105620d420883070d5a1c4438783730fba1ecc38484e909b2008c87f893b0f56006c00b91e507620b94243848301fa19c423f85870c2a4114129421f875211f4246887d113e124444486ad03f61fa408a8183209a15e410f41eb803a07ac2dc865d08720ddc71844398b72197406a821701d610e42b681d3022a16dc2ef88e71e3d177e2dc865d1e5116de0e980cd0b7219745ba855506e63c841d593111e4e128c796456d819a2dd42aa8ae91e2a0dcc78783ab00464c443d58f1b1e2e128e2bf86710ca110e62dc865d185e16e432e83a9037e))) (q (q (ReplayFast.packedGroup 6 0x8ac0888c4d18be00dc3f38edf0242048c0948c9d184a326c87f842f003603b202fc00301660444226805f0b1508ae001843d087216e405987c516ea114c11588e7269108ae1158ca288a7000c01b80b31dbe0424601443d800602cc3e28109180110e6001807508fa164401b8edf0fd2239c8f888aa885704243af44279e7a48220a6c3550f6a0d5a05dc501110e0f0c49740b3829a000e001838b0176000c05980750c46102e089818286b30dcc282427386e613a2059d13d01660124133844d053a162a05dc003016601d405d87fd08ed02ee03a827280b701b402d86fa800744f405983730176068c00180fb06b20124021814506ae0d54213840b053a010c1ab83550756179c26786b909ba338c0368f470bee18b42bb440b8816044c687442786be0a74690440b94ae18c467043598346000c0598049021a333c14e8cd0817710f4059d13d01660d6405d8b570006010c0a2835706aa27cc08980fb17a218c45e340bb816601d423e882509264e7c0c185910fce02ec0908129103e1dda1acc0b30346099c5ab84b4816744f40598359071601d428c43f9821a2f121acc075104a124c38e82e58c4609a20eac0fb0b8102ce06981a304ce12d40448c0d21ba07540858c7a80eb01d40a3814c80eb0b94059814706b201d402943598166051c8b7821c85cb02cc172919507f10b960a382e522de02ca176c0d3029b01bc02940b387f22de4176913d0aaa02cc202814707f201bc0698359009205340d984870fba1a3422c44058afa444c0074359828e0fe403780d301660ea43bb87e908fa160c2c8868d001a114a176d13d08160fe42028223809210aa0e4c4dd099e05e2059c3f922de0fe457c8427028e0fe422880b303064a040e483070e161c440ab90c10e7e1ecc11187dd25321f5a111c1fb0a3a160c3f185372536088c90a87fb175907261d487e908fa164428e858305da0dec14e84e709d6011c73a40b387f2051c03780d301660c1c385815721822ec41ac90d103910d66183870d024a012442383588167051c1fc806f01a61fa45d8879f0166046438e40b3a1a2170420f80b2884f0fe457c83f9080a0124213840b250210ae242829d0b1d109e1fc914b081743941fc440782021d7a202d0e50921100e083818286f314741bc43f9828e014a095c58302550a5e1d38296855f0eb415743cba6ee0f2a0e6c3a903990f6601b8ee687230e9c2e64371881e13521a1c2d30685003e10b800e867310c41ec43038d76013a0e8c599009d06fe1f284da80d301a437640b3875217c202dc0b300b502f602a80491811027e3e586e10dca1d8c356407d826610bc05e4053a27a000a00cc4330f99000e10e801900060c0c029807d21fe010c04f81d3022e38ca04fc11717fd01f6001807d0032074410e830300a6027c1d581bf011a0ae62f983c70b6a12c20dfc09f0606045c1d483ab037e085c07585e7023604141508e3300860d5c1aa86311e3d027e181809f06720ae461f433988ea107408b833903a60dcc79043398a3a0ea40328c3717fe01541f886b70742010c3b5878d0f3e0d5c1b0845509864b3a04fc3a9013d0c0e7898ae715d2046c08b81051e1a38c4150829380860d5c3188354849f0dcc67e41d180fa0eb400c800307520874127862509b243fc49d85ab042e005c02180eb072a0a4c0df8c311c660dcc08a81d11e3e0d9c1fa854c85273c4c08b8e30849f000c03e8019043a093c36383a900a606fc79483a9037e00dc7738f2c849f1b1c7898f1b1e2e30bc28e857f0c6e038a11bc6310bc9087600c83a919ea2f2402491c519ed07461498c3680a730ec0e98f2480a316ec1b84019843a01f400183a900ca093c00c805303f602d40e88051083a11d408b920903321bf43819099020a17c486290bd23b6003409092cb0a36076c49d85ab07b6461430941db982230a45208a3f0671014602890ff127616ac00b80430606076c0d480cd06e63a0a0edcc8710a215a43854051806e07ec1d48555049a01241a381b306e6464c028858707563f3484441d183f60ea40ed819918c102d605a811703b6074487f80431c8907460fd83a90332098205acc4d016a0124017830721fe16ac3868017008604947278373019a3e4c03083ab06ce06bc1e5405380fa000c10e824f00320ea407581d1046e014c1c883ab1f9a0fe49bb8117037e395a1fcc3630ce20fe40e9826d1f810e461c890ff00863fec08b83731cd10e4620e80650722074c1b98fb8872331a463883a105f109b61d583a90a3a20242bf8705204e1ecc261855d06ae139c90742378b8a31ba0e8cf7f160e041408b8eb71c8e010c1ab83550c62046c2f2405384da31b200cc1a303a2006402990ff127616ac00b8043046e0c0e1d5836906ce13cc8b083cb056f09d40e142378346014c49d90ff008603742d585550a4a4b3423a82370d0a0adc0d480cd06510ade5e98bdf07e2161c9b54237927643fc02183950b8e006c2d584d903f615542558fcd262a2dac327865724ae17643ce848f041e056c4e2840b121d014e0fd83a9046e0eac7e68ee5056e1074029830703520d1c387840b1ae21c249a9405397b62f7c28e858300a50ade5ec83471ad108de292816b17a60d1c6a8416b883a0d2c1b9823717b500662aa82b721fe24ec2d580170032010c22483ab159609441b38fcd0c52) (ReplayFast.packedGroup 6 0x2bec26184cf01ba42b43a882270f3e106c20e90990ee630f404187e3075a46b209dc03f21be0eac0a684c306ca42b4273879f0ee60de206bd37700a6035c000800500ea30c461f8583075207aa029c00100a5035e0008005000601d461940b39ec2186c056405f914a08a44504039a502108c40f809d02764744231886e8003000402f803f21fe01d400080d50166035c02f803f000a44f41ab803915f617e41f683cf02d6327462685830312132c643418987560d9427e84fb019105ae000805f007e0d5c26180d7021a000400283a91822160c1548c0281af000c02f8005180a0014001913d0072043463640b38002017c00180752751017e001807500be02cc34b80b300be000c03a8555016b16ac312893b09b202341d58b6b073e0f342e384b10d9206aa059c05f000a000c03a808d016602d40d1913d04c22e3401b824c816b02cc03a8003011a017c00283f9075a0014001913d0d8e09840d083c88167000c03a808d0166017c002913d016a068c1308037049a06241b88596816b017c0018075011a02cc0028435016a04445e9816b17b102ce002800307722f3a02fc00300ea017c0fd80930aaa035403f80b281a34d7c109828104e2035a000d377227a06a40378001000a03440e98c9d000206a40e9806f01a200ec0028a37189a28cc1ab8afb098608bc63d863118be0dfc61241d3800600140e9807518a2290451f803b06ae2bec8708c6302561f9c0918c2883a70f842c183a903a507ae5b182a883a700ec1ab8afb09860aa407d8c59142a284c3188c1a8353000489e81a8839b0a241418b428353155400181fb00ea023405d417981f6044440e4157824614ea05dc20f04d5000600080bb007643fa05dc0bb000600143e28c6c8177000405d80032502090a05dc005000631c462380bb183a048c20f81cd18ad02ee0018005143a00ec0c2835715f6044c11b4001a6ee000204fc3ad216d017e00280030921000602f81a3000600043e290168003000c00087c51f79017e001800502222f3a002c005007e43fc89e809f060e1c2c0ab8005007e017c03a8357098602ec8568f168177027c183870b2182017c03a9299068e3ca204fc05f000601d404f913d1e15027e03a800300be012414e8f1c800b017c002913d0439017e02f915d22de0dcc067809f000a000c03a808d017606a417440bb959634ba02fd13d019e027c002800300ea034405d81a903a62bec86f85f903d6033c0d484cf00d60c1c385815706e6155402f8f97075605e20f5cafb060e1c443d9873f019e06a40fd837307520f8c0f58fa71f260de41d584e706ca48e41fd86c70e2e3eaa0f5c0cf0352437c57d83070e16055c001807501f643843908b1d163e04ac76041d38aaa023468c8583047106f600b814c81a310d413340bb800600941b9809f000a012405d8afb21be17e406885c70aaa05e41d58f7b053a3ee2068c815000601240688f7f053a3ef2068d0df15f6000c0c2807501f60344583812b1d6d03460c2804901a204ac14e8ec4825700fc31881e51f89034614e8b2881770124686829d1a3d027e002800300ea027c4118683108e45bc23b83470fa1027e0678005013e000c8ae80bb035245bc21240bba2de0f5a04fc003000a027c05d83070e221ecc38590c102ae06041b983a9108e219c09588128177211c1eb409f819e027c18381a90e1610943ee815700bf1c8486f400580de014c002805f000601d4037808d073e000c03a80cf227a01bc046859680bf00bc024800300ea017c2ab868280bf0014067800300ea01bc04685550f8a035402f81fb0167083c43b405f80be457404fc0030445017e00187c5005e042404f400580de014c0028373016602ec8ae806f000601d431283ad00bd02ee89e800300ea01bc046802f0092017c1d683c9078e11cc2ab857d0d8e01d406a80cf000601bc046802f07520d8c0889005202e09b428e81990fda156c34880bb1105017e067800300ea01bc046805f016b0eac15c40b3808643fc001807500de02342aa913d041e079c45081fb040604447de405f81a206a405a4005800601d41d4800507ee1a0a002c005019e000c03a806f011a155436a4005805e000c021811121fe07aa001d13d000a06f400180b30f8a017c71388e726d1017e00180750002388a002c1bd0166000c002811101ee3afa002c005016608ac00181d308aa000c0de8075109d001602f81bd016608ac001800101be001436383411eea03ec75a43418002202437e9099117e3b2c1ec8ed0837b08ac059800300ea10ac1a084390f8a06f4473843d03a60424728443d821239820dec5b90f8a085c07581bd09b20e7c49d882d07ca0f7c2a9854b231608b47334439845610e447387d703a61f721a0c42b068210f410b80eb0166000c03a81111f4e2c6c9ba87b6887b0d04215821701d602cc115800303a610f42294455842e03ac0888453966a3fac08493751cb90d06059800308a610f41a04453885608ac00181d3087a3fac7e590ff022a010c72e443d816604440014439800602cc0878182885702cc1158003000210e421585b90f8a037c5ba81091cbd10ae3e2842a88730ea400180b30456000406f8005085e202437e9099102e04843e981110212397206fd13516ed001600180b30752044406f40018752080c76f800500021f3a115c0030166)) (q (ReplayFast.packedGroup 6 0xfb407680f5062a3092076c3d321de12e4076831702860a140bf914e84d7032c10b808d216a12bc43f848109161df20fdc10d02121ef206fc025042e0bca022c045075e07ec06f8269884612643fc8b3304c300f45ba40df80d60ebc0128217007e015c2cf90b504fa037c1e24073807e01ac1d78429270a01cc1c980df0a52480c0df860b0c0a24920fdc025042e023485a8045808a4ec4012404581aa07ec1da84230196009410b80950fca482c0ff867504c221d409e81e709a2011413e426786e61622130c7e5042e07cc43a887703ce15949c286a909a107fe00f913d08222114444886d0f1620220fdc025042e025406581fb04c2167425981ff10fd0986007858d110907ee084886683cb126421186b5252904ae60a8ab7180503066318c8b06f63142029ce591d0e071c66a4025800204ac0608053004a07943e28e6e83cb000407a8edd16aa1f2408585e5227a029a012c12b00a6030401281e501aa061400f8815060202520f2c185070212643aa402582561f140608053275204ac0fd80d503ca04fc012424d81be199a012c025030a205406f82391db603d47364239890204a447640df875e0f0c06f8afa83cb030402993a9075e04ac0f292810b3e1aa405341e5804a06142f2824503ca44ec11c810b157508e621483930a5206fc1888b5c80a70304029808d000234e485a83d683ab000408ec2690eb10306060811d02560e2c000803f058a060c08581d50eba1d620eac183037703e430b40c1823a04ac02980c1000216b443440c18f8a00046b58129090221a466e80cb17ba03545bb837301ea1c3c6a98cf30e3e0eac036842902b2189c2dc8d730c52030435786a1127a23c426487ea823b04ac3e281bb023a03ac0ea812a83ff120424a877883ab00fc162818303fe007c0ea41ff8216201a0eac2690a0906ee56c811d82561f140958053023a29b400f864a823b04ac029811d01d60516412812d86e6007c271411d80a604ac1d785a70c060f145ba8473023a015c15a812d01aa491429283a707221c3c38f870902b206ec67480f519a9047609585a716ea014c06a8057075e01b421483930a52169c1e2847316ea180c09692450a4a051409483a70cb644f4385870f06be2da4860871f0e1205640dd8a63023a07fc0df81771f1e487c94b82ab05de0ce20ddc52506e60fc45ef845b0d42175a096c0cb019e2f12095c12b037631b40298d33000240640c28795063904ae0dd805302564ea41eb412b83aa06ec0c28001025a04ac639837301f6044c8048edd029a1792095c12b025a061433384b1048606b657d83e30cce00fc1ab84cf09ba167c1d786a903d62d743248677034f06b49c08570825704b4000823916aa00fc0c2913d06ae2bec870812b034d08e60c2812d004a08be34f816f8b3e1aa40f5412d800205bc0c28795025a0dcc0868c0483ab06ec029800105e634e20ddc1d500a608bc56c8053037608bc5eb81d906e635320ddc053045e2b64029822f028a06ec11c89f307f2010c1ab83550bf20f8c8d280fb178d07ae02181ea8473014c11c81bb00a608bc0a281d900860d5c1aa85f907c60dcc53191a501f633a20ddc05303760fe40dd8053047308bc0ec810d065106ee029822f03762f640ec924517a60fc493b41bb80a608bc0dd80430b4e0ebc029814503b2199c1ab84cf09ba0d5425883e304721ae43248b5d0cee0b4427e857084730dcc53141bb80a608bc0ec8373037508de04f81a915f508be000822f07163592117c1450716088e0008bdd01f60434089837319e633746a3814d1aa50756029822f00a608dc11184b5104a0754086871c8447076400181d900a6088c24b41d5a73e07541da86de846f014c0ec8237047212d438d84ea84730dcc2718223098908de3bd82230ef908be000886904461b0a115c3730a5d08a607d861684474e7c205421d80861a7c0f5c35710a60d5209dcef306e630a206fc6a9058d014e02980df027607ac07b806f05e608740848bfc843b0dcc0ec8e2883d71f1407b813b01be014c0f5820380de0bca0f5c111184a0dcc0ec8ef08277037c09d80010212445a09dc7c5000204449ac40dfa27a04ec07581eb0222080c08480df181a007c60080bd084d080e08880eb00a601bc17986670152080c0848c0d0932303a101c37302123a0c24c8e8483f7032c35f8c0483d704ec029800103d6042473741eb800207ac0848e531826482484d8b7683d700042dc81d316ea042474e41d3800216920d5c00109e106a62e391be83430dcc8324189888e032c609413b831204ec037808d216a014a0c4c0010276081c08890188277014c09d81d902220ebc03680430f8a03ac1ab835509ba0f8c0c48a37257506261f184dd1012012437e90990cb60dcc82d8b85234904ee000813b0f8a044464f816b86e6417a09dc0530b7204ec0008111175e0a6c0a6c3ab0bce0a4a09dc3ab16ea388206ec1150a09035e07b861680ff4d0c2a24053a27a014c03f80d500de023c075847b01ae042438e40d781ae0dcc084850481af0004054808382121d6203ac3730fb5014e075800100a61f242488373097e007c08887c680a71f1400081110d86001625a80a900070dcc262400180020bb4001916f00a5000e03a8001000a30fc0018c3303f6124c503805301ae10d41d48065007e04ec61b834b06ae) (q (ReplayFast.packedGroup 6 0x4a040c480d5012a3a6474f8e9d0102398a04ac001021a085c1079083193e0f547f68fa9074e0124406874880e700040228039012a01ca053c4810916420a04ac5a5021a3592039c00124b63a6201cc7c5001e00e402280a700e60eb42118499210a37ec09e86590c9a0bdc1e790df04c244b2039c0a7001e035400080450312009409f809510e20324059849511da0f0c477858d00e63a7a064c001094a08e474e80f51e0902ce75080f51e11029e007803901aa000402281892502009423280c906561254053849901662462053c00f08ca00e40128217014e1a6c21b92a90cda0b6400d8078814f0094000804500724a04007818908ca032419580d5014d03267db8cad01be3fd2053c217041e4a04000890d03e62cf405340398f8a0114012800100720322039c0f51e0d00e60008045012600e40078045004a085c000842908ca1a6c152930b016601cc06580c99cc6210c66e81c71d3d02ce2328429270a01b41d68499013e42146fd87f905ee197c16d83cf0bde03c425d81ce80e71a6c214843505824bc421b80ef05b20b6c48388e91212242c2ee81271e5d00e6022800100723a7c0848d6e80730114012800100e600e402280010125025609181291e09024e08480f519e500e60078045004a00040398039065611940848d7280e7210c66e805f838e398a01cc045004a085c0658109011a085c43c80d10c5e22ca007c073001e01140128217000200e40c1805f012600ec8ff81bb085202746a280b28127011401c81d480bf000402280250072003c1908217012615140f481f300bd00e600783210002011444080250072025430b8123019247fc173854522aa10148898f410d650326000861701ea1d6204ac001008a22040128039250210840be86b30a8a147c0f9912710ba1c5a01cc001008a21a4084875901ae003c1908001008a2204012817d10521acc2a2812122264552007c001008a003c0c1803902261b0a01cc00f0306000402281bb012a003c064819100720692064c001008a003c08e4095804a003c0c18325042e024c064400f808a009410b800100e6003c2de86b30656444c107888f0a8901ce02280010d8608a4000804511021b0c012854501021b5c21780730fa646ac09082ab1bd61b12039c001008a1b0c0868758801f19647a0817d086a1a3c0008045004a085c36b800f09020254039417d8cb23d042148001008a009410b817d0b860644107854503ce024c397417d800201143ac81090c4621a20b7c06b0d3e00ec89e816f04de09f402c84ef06b505e6379826f02dd032610b826280b7447c2b94045808a0324012805b007644f410b81f082af237495940c197ae13e4643408183e604a41d3841d01024284385405b80b601140128217019201ac01d93ad045e0324022803b00b64eb494080250f2a055c06080cf02f205f406f83731fb505f67cb871b1f5903066518c630182322c09483831cfe1e4c8b34157a502055c02480cf0f8a05e40be81ad0366063c37b909916ee0dcc7ec41ad9eee1c6c7b8417d809200ec9d69281042e2adc34680df035a3ec20bcc7c5019e05e406f83731fad05e694087c50711055e940817902ae318438d8c5a82af4a0401d8179086a4eb410b8ab702ae06b462a417982f2055c3e28c5e82f31f1462641578a3e07cc676912719121bbc09483a7119d037e02481568193037c02dc045004a085c04a90e100b603240bc822700b6009410b809503060c940648179091618fc0f4826882f3060c08787bc80b7009410b8095008a438402d8025008a03240bc826c80b7009402280c904da016c0128045019209b40888825084a012406781b3031e0e14409405b98f2463402190f9246e0fac1f18e7702220f04272854116ba05f426084f500b509b602187bd096a01240678809005e1c041b98125098a018438a81af0366113426f90ea82bb027417182d9015a057496340ed8f6203b42624269914a22a436888ac844f0444433415783660e140c7412b8b7e1884676861481db162c676844c81931f1402240738d1e055c09f88930da61b3436c86c1112a225c44888990bba0c941919216808b009402280ed044e01cc05e80d503f603246088e971d0e398414f8e5125021d5a064c06b03f61a7c09580cf21be2bec57585f90cc6167c89e80c904d2163431b893684d33a2c732829f1ca904ae575812b181902f61d7826880e7089c0228073017a2b2474d8e970e361e5474340bd80e60094022826d017a0a0c14283731d090a161b98e830d1a3962141cc0d181e1c6c604426d836e089a135cc0d181e1a34601407381da089c012804501aa085c039813f007e01ac1d7805704fa2bec13580cf06e62afc74282c7047109ae96689ff181e3024163848102520fc44a4422781be03b20bfc06d1bcd014e74283a700a503b6022884901da1c743ca835881db01143e580250e3203b4088874481db1c643af84f903fe1412022c10d02fe03b40228c9d05922eac3ca41438f2a1f6a076c0ed008a00940a1817f01aa04340fd80cb15d60326035803f04fa1a7c2cf913d06ae199c2678afb044e09ac195858d123617b4064426b9fde41846768faa83f700fc86f83550bf20fb42ec879482ff037c0a1c025042e025440a804503f503b6012804501aa09ac01f806b021a06dc13e913d06ae133c57d85f9072a) (ReplayFast.packedGroup 6 0x29c7948f53227a2b6478b829f1e71029e00380810126011404a803f227a2b641b98f211e623c3c1ab81b303e600cc2619305206902566188c3f186e44f456c8c2f19da30ca022c093000e2184003913d012600e4022809506e6202438286ef010200e40038f4f1e422bbc5788f0f25aa07bc2b38667075e010c0f583570a5619dc8d14095800e00e4049913d049e01160328c3b179230c46178c37006e0d2c1d1805524121c1437e86ef213201148f440938102024c56c8afb00d600e40fd815715d61a7c0bc859f02dd024e04082f30107085c0ec40818102001c57987950495020600380390c86208c249808110121c143dc856b10461a0c02787d10ffe2bcc27c851f0d4e434c10486448103001c2498af301521062022c41b269605dc8f486e7243e107c04c850c80731f1402280070002310422380391e7644f478c80df1e5500e600380450002212c1c58038808b00e40228007017a2bcc3ff8b32808b00e401f806b0102011402b881504fa0932022c0450103020c01c803f00d6001c04083af06ae281c505879b15f502060038492808b2b6401cc007000200e44258045171a34fc5ba40458002001c01c8c411096011404687c5227a02d42238596808b00e400380011ed2341c620802f10962bf457f87c51c860dcc07e81151eaa0a847a4802302fe239c344807109da1bf429690990c5a134c1de40398072023485a8081008a020e0038af3012901160038a07010500e6040821701d6020c01c8045000e03ac04940398072001c10b80eb0102020c05382a1003e0dcc3e29364814f001c10b80eb0102020c0178095075e01b4007852b0a520dcc00f872915e23c8489e81bf00e23c3c1a9870502ee44b4377921f05620aac5b24095800e024e00f84188107001c5058493075e167c3e2913d003e199c3018b7517fe30bc61b8c3d24120e8c02a83f101fa1bf415090990ed201b4214879123ce0d8416381ef0242139c1aa857300364ce2040c0071792294c00f824e808b2e345ba85a70119003e03684290725001e0039377000e45bc022800f0002024c88c4045800e45bc022404187a20102022c007008a01ce02783af03a2148c8f790b509b218949068613045a494c364830e808b001c01cc04f075e0744291893b0f124832007c00722de001c9bb80730072000400780450b4a001c000818917ba34a433c83ad000244f468d85af01be35cc69c85b31bea3e3487f893b002e0d9c1fa845f079629f44618235042901ce00381930072001c0228b8d16ea16cc04640458002003c04188688073001c9bb800f008a074c01c800114e2088c6b24045840e003c21480450072001c05a88e70355011601c8007000229cc5388bdd06e6354c1d587aa80730004434811102121b0c012c7c50eb1003e03680070a46013c0e883af072610c4214800f0582009401f81df00720d54020d25711820fb201cc523009e01b41d78393086646640e8809d059e00e2012c00f0582001c291804f00da0ebc1c98429086210cc003802508b900e6963831b032d003e0079377000d0096291804f075e074491d909f099a023410b80ea801f001c8b7800f042e001c02783af03a2206a007c007001e013c0128ad90bc900960f08244801f001c291804f00da0ebc1c9842908ba001c291804f00da0ebc1c9843103a248ec07587e10a9a1892003c0450072001c00780250226000407c8f02804b000482080fb1dd5003e0078039010200941d686de804b00940208325000e01140898072810301040038045000202040898e988103042c02040738002327c03990828083001c0078039008a00940009041037201045b083ad085e17a40868e7c808300040408fd0800f001c01c800f00820eb42a48045001e00e400380950082029c000810b0df1029e1d680011dd603d42a48e7c8083025402280250002010419280a700e603e478240a7800203e46154095801e001c01c809500d61b1c1574095800e0114012800103220104192810b1d3a01cc60940418002011401c800f004a32045b0837300e640bc2e583ab2621001e02280390082001c000829a800f00e40228001000d01ce067848102522ddc8ce815880831f14020405f9086017a003c0071ac9010601c8045000213c401c80450002090201cc045004a00e402080732502025407d80011856033c05340958002327c0678094814f30ac76180df1d9d025664f8fa901be3fb2039c04100720114000807301f604446794073a6b23592020c073013a463463c8041007601e404a80ad05ba07340f5409580e60104007918d00da011404a809f087614b204ac025042e003c020807321c24a0473b82a7249e00ec03c815d008a083c63c918d007200040538a6f258e0b84059809503e63de46328ff1036604a44a140b389620f0c36e81ea812b251c0a589c0808301cc01c8045004a085c0209237011a085c05980ba808301cc8c6809d00da003c0228025042e023404a8ff71dc204e487180db0efe096c0648041013e14b412384bb033d032610b81e70176229410c889a812b01140128217249e39dc109808d007229bc04a80b38c5e04441ea4095800222340949083022235aa039c039008a000403980951d3203ec7174095807201cc0228001021a03d478140738072003c022806d012a08dc039409580720114012800100e6))))) (q (q (q (ReplayFast.packedGroup 6 0x208403b80810c1900e601c8027000600440028049036e03b434682668073000c00c8058804300640028027007200640018005004e016402983a7009206dc13981b3251a00843af405981d61e5407940538afa163404b4027908e000a008c7c50006001400c80530022060c940803f00d6015c13e80268023004430680ff0eb5004602c80110c1e1e540614011802203fc3af40598b5203fc37040538032000c01f807900a6451202ac68f0409014e9c280032502009a01cc585090e1a643ad8029819a037a013c003003200143ca80f304e600843af829f0a090086066837301be162200cc00321ca001a002c003000e22243ca84eb21ca124489e847d19da1642001c007000a000c250866680070014003800310ce00643d88021020a1862010d0d1022e1f2a00cc003173621ec00283b5000e21ac24e80270f9602840c180ff0c31000e002801900720154014802100a602540014053800e4344590800301e6202438287b900a6163431b827f022e1d7a029c373096d008601c80050032001c02a802909de0164010805b00a6026c40487050f72041403a409b820a16a2029c7c70bfa162c40480530df901d62f183350c41016e2ce867b00b6194a010c78500423bb2014c029000d0156003809110d60a8c02a807506e606542824075803e07fc0754055892216440ff84f909d500e64128497000a001c00c8091104a00e43de83d710da0f04073878509de00840a7880f0c6e3bb440e858d102609fc3cf8053a19242640f990a501c2490201cc86d003e0dcc1564019800a085c0ec80190072014c02a8075012b0dcc08285be80eb014c10b81d90005015600390d1015a000a029c21703b2001c075886b004e060c1b980dc804f0ed424e84230ff21cc41f28b0307be2d7401381510c0d00e600c821703b2125a00cc007104a0064014c4b5022e00a438e401990fa0ed4435849d0e3a02840ca400580720ebc00c8005000e02cc2cf8e7904ba0dcc5c48b8720ba046c4f581b903d64634082813a807300640028075000a219c3ea83a7173621ec073805711ba1ec48d8841d08ea1f740b682f8803300641d78005000e167c85a83c51cf2058c5ed8c9d022e04140ed40198fd2001600380050136029c00c8039009200bc05e83af0b3e44f47e68e79017e202438287010e061ee409290c506e6416c7ca90670366434c0308383082601ca01ccc89018231ba00cc0a70136001400383a7007201540e3880903321bf40f79099248e0ef41b98121012a0ebc2cf8e791fae045c08d8ec70b3e0b4c596805300323f1a04ac03901360014053805506e60e9c0e3858880ab001c07983af0b3e3f3485a86671cf20d8c0b388090dfa1c0c84c90c5248e0dcc8028ed5022e10fc04a8e6880730e9c053809b000a001c06580d1075e167c73c80c90072045c08d82cd00aa199c85a8163075e167c73c81c7142628541358c59003300640f540c9990e288c5138117023630240648c7681a30e9c04d80050196071c2c840cb800e03ac24883af0b3e39e46368a1d02363ffc2f280c983d6463416640c189f23182053c09b000a0ecc0598057221223742f3919716be130c05386990eee1df440487050f7244fc1048778814f23745af84c32212465c1d985e701ce46c43c2804707de13bc02b80b3074e029c40481990dfa07bc3b883430af615f42ce866f204e1f6442d40a7896a11f420e847524120a5c37e409b813602cc292809b01664914053800508921a345e683731a4102ce2778688814f026c1d78005000e167c89e8fcd1cf234546b38d331ac216345eb83a700920b2a050d385001d026e002877b07ae2094024809b0f7a1a34409409b904a21b40964005800e026c0508005042e03ac05480a70a420dcc3bb40a7842e03ac05480a70166041408d818303360304061c3730b7d030640487050dfa1bbc84c83bd06e60484274858926864b1a059c21701d602a427580b308fa164405dc037069610741d391e9245d02ce0cd821e814f029c056c11706b1029e08b871c8143001c04d821701d602a440c84e2810301b4021817b018610c40504005800e026c10b80eb000a085c075801f010202b43e283588103085c0758081003e02cc05d8373014d02ee10b80eb003e02ec05ec3730a4102ee214821701d6007c1b9913d09d2202438286fd0dde42641de8589024205dc3cb80ee8167029400380810b42085c075801f09d621f43bb83a300aa0fc407e85c1085204bc1ff82b1227a11f4059836109ce115c214812f042e03ac19b9361211e145c2898279099e44b494b859a816701541a5876b038a1642056c7c50e39029e07e85be8103001c040809b875e169c85f409580864c82040c21701d605143de400f80da480c0078529037d01ce31b82d6808b18dc244867e8073030462f40078002001c022803900e645bc683407380724ddc03940398002001c0228f6b227a3c6462080330072341c86f84c301023cec0d98f2b012705dc81a8b7b23ad020642583e906e63d5201cc007008a0004620913d1e323dac01c8f65101201cc0408f2b0f163cea040c21700860d5c26180a5227a3c6440487050e4e1ee40198f2b0a3e05dc2ac90ab023614e40c681b50c6e4af404d859280e7001c022800100723d9408b8e42808b01148b7804500724ddc0394045808a024c0408007012a) (ReplayFast.packedGroup 6 0x94014802b0072497a015c5ab09b239e45b5866106e608c2013c0150012000c0038001004a304c6398027005343fc00b913d0b5624ec1d5825106d20d9c73c84a122c213cc15b83ca804f32346328021006a0772012c0150012001c2d9808b09b224ec1cf832e804300249bb800922de002400180010042457468d40218002000c00a8007004a022c69c8cdd0042033401340258002000c010801500122b2c33c40218002000c004916f17b900560048003000200549bb875880330f7443583e721ee154405740158002000c3628009000e033400a916d003100560018001002a1b0c08b8868802b000c00086c5019a005400cc7c90052457400440158012000c000800721ca08ec434400980060054000800700122de44404015802a001c0108af90011005600a8003000208ac0018001004a1b0c00a80210012001c0158759010a43443e48617083e211c21080190a8900ae01083b100060094004806b014a2bec0e490de804b005400080030456002400380210006439409a4021801200845bc80068043009400180010d861b5c01080490012001c87287c90d1a1512012c0010006002401f8007250e00940008003001200fc003928721ca1f2401080cd108e00a621080df0a890086003800916f2005600080030d8900260018001002a32a4004837320d100260008003002a35bc5dd80090042421c08b810502363a7c783814d0371008600a80010006002489e8fb3075632a46b78007061639e4810857d036608fa00ac0090006001c0008021227a00541d684a10d8e3e3463a857d0052010403e802b00b22024380812500b6497c02183570986409c1be819906e613da02dc02f0092000c00080cd00c20dcc7a84059a032041476e402b802a001c015873080830084014802f00920024003801509423e342be8c750d8e44f4001800124220f6c015804110121c1438187b9218a016402d804306ae130c81390ab07063fb40398ff480b73a640228ea080b320243808125005e033402d4041a0320d8c31b82bf1f8500ae0148009000e00542508f8d0afa31d4363913d0042000c00087c50846083c0f388090e0a1ee4015805f10121c04092802f0092000c00080cd00c208440d9878680574b7c81f8536805300240038015094231d489e8021000600046298c7324121c14377844118c900560048021005600a40208003000206841d3837300290106001800700020eac7e685e70082010c3e292b306ae0f6c1f584c3099e016440487050dfa1ee484c8065211a44fc84140658006000492383bd024201941828bc10d023c22032cbaf0d023c0a02cc003000240741b190191012014e863843e8083012489e800300020104029802f019a01644048701024a016e03081b3022e3ea202cc1172031010600180010082014e02f8e6e8083001c1d58e790afa00bc024913d00060004066804110121c04092806103663ebc1d381c71ef1010600384a70006000407e88091dba1c140bf886f0f720bc2014c003000e000410b808b0b7203ac32e85f300720104021835706aa014c1b98b8b0052046c318902e80a7000c000816a8083000c000925e8073000c000811702d500ae0108003000232941d3802b058631ca015c021001244f4000800318a63294003808b0b7219742f98c9f191a02ec6324029820a3bd2010c00300022f740148cdd0086008469c913d06ae346c26180330366024c6944029800600045ee80211a7203340018001227a346c013c0df1a51008600480070116000c0008bdd0b7217cc33c40098006000443480090002000c36287c9101244f4210878b0a890026000800310d2220401087590f8a1b0c10f8001000621a400380090dae4344082861680130b0402180030002228c401807b074e041420e8617005610842a2912300110086000800310d21b14440802108ae03340248001000620e4401800706e614bc89e80230842202438287010f7204940c781af004e1b5c24e873116b617d41ef86330c9a1514896827f0afa1442013c8090dfa426438286ef0006000407e83bd0c2e048403f80ee802b000c00080152011008608b86c2802b071c7ee400380060c0c001800702a6013c25383af03a2148c1c9801189b20d4c1ab8043008100162508f8c8007001c0018011000a000c3f48b9b06e6050a002c0050006001c008c087216900160138003002200140038021002a00a4868803900a6107c02c88450f2a099a01cc78f0f2a03b2014c015000e0084014803900a6107c203805980920064853841107461e5427440538c1e1e540954039800e01ac34f83b502660e5c2178eed100a028c89690de805311342c580290e890056003802121ca012403280eb090a1f1c2c780330a3e05dc01c90d10b52107c3ca84bf06960e8c00a830d0de21c2c39b91e701ca072a01cc00721ca12142c780210f8e03ac02486e1007216a414c8795097d00e687284850b1e05dc01980eb0cd63bb4155809900d21e541a584be804343941da806b10d6108c09b849d0e621fe4581826f04f6212435880eb08221a540e1820b019a06cc47a4019836600cc0f980df012605d496a8417082614c48c487328023001400c80390d32014c0088487036605d42c24011803200e434c805300221df440088650006001c01080052502060c2c281f305aa1e7c84c90c91656)) (q (ReplayFast.packedGroup 6 0x4c074807d00ea02ec3e2811e826f0dcc04b411fa1ca00fc162824d030501d6009807481d3160c009806902aa01da009c0e90026047c09b803303662d8c85687a3024a1c940c5800b104d04de5b18013023e42b43cf90c92532039208fc0e9023e0e2c07480d304860e2c0ef8207030a03a406981eb231a03ec0e7411f821a034a009c0e901a6047c2c1913d21be130c0d081f521561e7c3d490c90e82174c38b801301a244bc36380bc823f0e2c89e81ac81d303a45bc838b031103a689e858316f2039e0c880d7027200fc1ab81b30066130c23040d381ce034c89e819881a703a43e2806f01a60e2c074913d01ce06b40678583028e03540c9819f035a15540358373019600fc1ab881506aa008c2fb84cf07be2dbc1078163034103a6073913d0191039e1c5855500de034c0a3815d01ce06940578209007e0d5c07487c50b062bec26780d5048e0f7c2ed8137017e125440a811f041e03940b1c3c303ea244209bc7c5048e12942da86c7125a120409340e7828e039c0c28207007e0d5c07487c5019e2bec26780d503be0f7c2ed81370afe0d8c252864701ea21bc0e7413781d20614103803f06ae133c8878afb07be1f142aa8137252e2054225908507860efc252812d0566194209bc1df02161792073c58302aa06cc0a381630f8a03540678137092a039a09bc373026e00fc1ab8179102a05b447d84ff0d1105b61e1816c82f32dd424c816d8a1223da0b1c0cf0b06051c2da84a5007e0d5c3e286c7081a2bec06a83ab11f64b34465415d8716016c1058033007e0d5c2c181b309861cf40dd40df86e606ba002d15d000902561d78e79011a427a049d13d0009007e2dc84d91276083428781c10de5001600281b906e605f2002c0050126025400f817e812b001421a81a2800b025406f8205000a1e640458237012a024c07d81d3021a044c11c814d038d00160bc8005012a42d42f98acb02fe16d40b1851d02f6434c3cf90c9253205b2002c17d02f202541d5808d00523f340b1817b0b1a00142cf817f02aa05b2002c09507563f340bd800502ba1a2405984e702fe14741d280250ce24a9a126c167021604ea125c4350001000e31982be80030004001424780021efa122c001106109060008a8e847f0004457423b80022a8211cc001195d08de0008cb2846b00046d0423180022fda117c00117f108ae0008e0e845300046cd422780022a7a111c001106d087e00087ee843300046fe42138002378a108c0011b65082e0008dde841300045f5420780022a22102c001198107fe0008d8c83f700046c441f3800229da0f8c0011b0907be0008d8683c300046bb41df800235f20eec0011bfd076e0008df283ab00046c941d3800232c20e8c0011b3d073e0008d94839b00045f141cb800218720e4c0011b21071e0008cba838b00046f641bf800237320ddc0011ba506e60008cbc836f00046c041b580022fba0d7c0011bf106b60008dba835700045f641a5800227da0d0c0011b71067e0008a80833700046de419980022f9a0cbc0011af1064e0008a82832300045f2418d800236da0c4c0011b4d05fe0008cc682fb00045e1417b800233220bcc001197105d60008d9c82df0004709416d800232da0b5c0011b15059e00083ba82c70004662415d8002330a0acc0011bc9054e0008e1e82a300046eb414f800236d20a5c0011c21051600083b6828700046f4413f800236a209ec0011b5d04ee000839c827300046d241378002373a09ac0011af504b60008de0825700046d8412980020e6a093c00117e9048e0008e0c8243000470a411d8002386208cc0011bb503e60008daa81e7000470040f18002386a076c00117c1039e0008dd881cb00045f440e180020e6206fc001196903760008dc881b700046e340d78002368a068c0011b95032e0008dbe819300046e140c380023872060c0011ba902fe0008bfa817b00046e240bb80020dd2057c00113e902b60008a9a814f000453f40a580022aa2051c001154902860008a98813700041b7409980020db204bc00106d50256000833c81270004525408580020cea040c001066501fe0008aa280fb000418c407b8b0e095a03cc3a50b0e184203bc0010a8d01d600084350aaa000a039c001021203dc1dd82df0c3901a6000835080cb24dc348893480bf0eb4988405b80022fca01cc039072501660a380d28093267c9544039893600e423540418ba210b401c86cf08d500e621689e0805717542968308804f161c19389c2804b1e043cf8533166e10fa003c671000d00862d583ad000a189200ad0b516e2199a004c6610b924832003d2f311c20c84888921d0bfd000e0018007273e0dd4004818302320eea004c00700060dd40c1808502260e72003c375067a001c0048375067a0dbc3f7811b0526060a004c33d06ea041430e400386ea000c00483bb06320edc1a880150676160c08c8020802b0eec01f93870232060a004c37507020c641db8351001243441cd8475083a4ddc19d84050a3a00540c185a307b60bfa004c35106320edc30e80090676160c08380218306005694088ba8013187423884028007000c1ba833d000f045c1dd4003867a0dd400181110739000e1ba833d06320edc1a881050c3a43441cd8547005e0e9420e903b00e2004c851400180124ddc0108009002a000c0038001004e) (q (ReplayFast.packedGroup 6 0xb4076400580d2006c01a805b004201a400c8051028e02340498209000a08c405f858d0656217c85a822e806b0064049801b01dd00b600d92b280431294227401b80d2014c002801b00424bf465440218036014c28e822e803702e4093807b0266014c00d8583045d006e029822f003602bc1f380210322129c076803501fa16c40e64021803604cc05783e70042130c29a879f0f5243243838141033a300a010c01b017203fc1ae92cd00a2001400c90f306ae00b403886fd1be2073401081ed09020fc44d789ad0786229a010c133003602bc1f3805308ca042401040ff836a01a405c812702b6001411880ff09ce0e94099801b0b060d1407240ff81721a22057c0190126016c166811b01fe06940578293035503fe07f805a82b7014c11740ff803203fc049413380a2082204ac277050e070c9a7405380a601a400c805105e5014e1ed801b00d20ebc05c8127000a08c402880190b3e3f3489e8095017e066402d8053241102e600c8093001e064403480510032023405c407b800a08c2028c0050462006404980690b72014402d865d03221f1403d40518032024c0288111032103be1aa804301fd014603485b90032024c0318051024e022c2f992c905f606d4117817f017d01ae08a80ec80a30064049800f032201ac02880bf001e064403480ef075a126424a83c50f8a08cc123824880a3014403440ef8032024c007819100d202e65c6806a800b01a40029377032205f403dc10901d901ae088805a80bf1bbc39381770e8500ae339873480433054609807b1805006e0498019803601a404381910032016c01080fb03990086034801900b6006c0438191015e0694010810d052603b2010c01900b6006c03480870322044c0d5401980d206940578019075e008403582c715f5008603486670031006e03490b50031003e02f802b00be003c05c806f0041003e02f84a10cce006c0078105022e05d486881fa813f4a64060401b801e027c00d810503a1027e0ad805f09420eb40b2842f026611bc36380ee8037017c036809f21a2003c21a8eed0352006c1aa40ef8c5603ba0b2c00f017205940d0c105039d059602f84a11f1a15f428e802f001e1fb431b816500be003c40487050f7242b426184a11f1a0d5c021851d005e15f43f686370d8e04040ff41658d8e08d20adc00f02b6434407f415b859a003a05cc37700bd02ae082809280bf02ac0e590d102ce017c0498117001d02ae02f8093020a003a02fc0e9028a0106034809b00731e5409b402796c64ae2007c039004e00e4007805f0072003c4358401034500e605d86c7001f003c05d83ad094200e4037804114860082020c00f037600e411580bb09420eb40b7805b078e00bc05d851f011601c410587050b1a1ee429a84c3078a43cc06481550b3e052a01cc00f017600ae57c8092801f003c013c09316f2087c04d80590b020512007c027171a003a013c00f0116009c211849d075a1fe403783c5007a00ac0f48731265e01041e7803880830eb4211866705ed00ae007802b004e1274211804102b602e40b29295265e0e3c3a5861f0bea02ac17586648083127441e8417101500e6326806f0e9e079a015c00f075a12742118393005614a41e2803d0ac606b4235402b801e12741d684230726009c1e2803d005600e429684bd0976094a01cc49d075a108c01c8041072500ae24e800f004e00aa020c5cf035900ae1d684230072010401581a0835b108c1d687f90371009e8268027037e003c0d687a1020607520dccdfb079e2dba013c027209a06e40e081da8373003c82681ad0f42009c0dc81c1893a0c0a0dcc10303a106b61d6816105760c5c94a4027a09a003c1d6849d1486155410781ad0a4e06e40138161057a04cc94a41b9875a108c0d68393209a127452185e505fa161c0fa81b90b5626520dcc53f16e9009e3d08027020608d2013c7a1001e0eb424e8a430aaa083c0d68103075a108c1c98555093a290c0e781f5064e06e4013853f132106e61d68423072612740dc853d0626150c36586928373108c3528b8c835b41341d6849d148601b40d681b90206073c2c381f5108220ec87a9084837317942c381f50b5621020d6c06d046a040c17e400f801e0214435904d0347060c08a8166801f01dc0078069005e020424e84230afe000c225400f828a0ed404d821f093a21ac0b3800f0329068642a81e505021a1a0c9c5eb0cc505b647c850711fa10540b6887280330064009822e83170e4c184842d225900668b78230800b001409389ed002345bc010400588a200140088387075e0eac11781b50316016c253886f240645c488892cd07e2276c05f4011800a0044214801880230694057800500da0e4c00880198316016a008c4a704a90016008916f015e06940e681ab0032001402d893b227a13648f281e3216503fe08b80ec803305f400c810500b500660d280af003203fc076418b82fa045c9bb80ec802300440c5800500b5062e2539130800b45bc1668004802316ac0d2838d031610d4008418b815e145402d417da2de05f20bfc41d0742009202ac055010104868b78075024105ee89e80230f56079a0bcc15906160772032c0651271058e1b981dc82bb0dcc0db413980d6024a08fc373019503a62aa824b00b301d404291fd00de01649d44075802601d489e80e080eb) (ReplayFast.packedGroup 6 0xd403b802500063e3a012c0690066009c05d815f02ce0334014842902621a2c03b812f028a04a40408671066e0b0410b81470132088c8b080250fd60a2c1468ff91226247449481fd04020fcc1964025804e02ec2148033025e458401481310d1604a4040814500721114012403980660cdc11e82150466086a01ac02701761f14014814501d208fc0494033805205140748093004e02ec09d803300e6060a019c13b00520514074810f012500b60af81ca8053009c05d8057012e0dcc0344027804e00d404981110275009e000804f0052003c0138054805301dc01a8093001e04a4034802f00e2000402780850a3e00d4049821700c61bf42a781d9012d009e0348029039600e4013803301c24a04201402780ee00040278085008201f42c680390052072c033802d0276003c094863700d2147c13f879f0f4a153c8628097087e041c1ed81010306059c02580e10366009a025c03b001e097c2ca80b0808300e401690e5027500e601480ab039500a6000809b00d200e4016813b001e1a3c21a804102ce12b404e812908f2000402780850c6e024c08d8183231a3d2c1328029012222a446c88db032619a446b402980d2000404d8028808300d401fc117012500d60208000805b00d420581470c4500a60548136804b11fc33889db0812278a00fc5b311ce13649bb801f16d620b4122401f92760f7c1f284d9042e03ac2d983c50c4e007c222854b0c12462a005c0190002002c02c809301760046007813b0f8a04240b3400b801e000400c800500160094105813d00221b1c89e822b02de03240098583065606cc04988c51011009600583ad001e000400c800509321f14906913d01aa2e345ba808d16da034c26185090426103c06d81b302d9002e0008005001616b410b80eb075a08ac2dc80ad22de136487f93771276024c00b81f1022a07142a683cf06e60d9c0d7400b875a003c0008019000a004c28e8093005e16b409e80cf0b721b1c89e800b02de03242bf920906e61fb438281af0c661ee429a84c306ae0d4c00b804306ce035422f8a7d00c9002e2dc8f8c8003002c000803f003200a42bf86370a3a001401680e30125002e00c8029005a024c1ec802d012600040058111004901162da85b906c500960128129023a04ac17d812c804b003c09d86c70319002e0008019005214740168093000a00bc404858302361fb438287010c6e1ee439f8727024a14d401280450f7601340d9822103f2014402581870016018406788090e0a1cfc2c1804d03661c04092802f00c20a5411081f90a3a1c9c3dd80250fda18dc08d83310eca031c374404b805e044402540518446089c36380a480970a3c19887650ec21d1c12c804b044e003c053404b8dd2012c0624045805200642c1802d01261474002802f0fda18dc000803fa27a038405e86c701a100960fb81b10441003605e800f01ad000601480190002160c01680930a3a001440487050f7214d426180630dfa4b2c1a6800d069e0e943d986010e020494393873f005e1fb431b86350c7a046c89e8357008604440128117032d009601787bb009a06cc1a4806104421d8414a81f90661000600c8029005a024c0028435000200940c28373023604642f2811703be05340d0402581d610d40008373004a15fc02287990116045c08d803f0222078201fc3ab0bce04440f5813f231a1fca012c063086a000401f86710c6e1a3c228851d0b72009433e92ca807f0dcc89e8435000200fc022c0f305f6011201fc11b0f32022c08b803f0336035c0cb814d01f6072201fc799075616e428e8063086a482438286fd0f724b2c29a883f098608b41a9835724a6005c02186bc8063050c08a81b6805310d40008031005a024c002837326ee00a4565803e80534ddc08b81b7022200a40f0404786e60012022c11101f100fe08b81b68053022c01440318062084c0168005010a024c2dc803f0be6008201fc0850116044410840358222024a018c019227a036c016809324121c14377809e805b00648b7807501d220540448213007e001489e835701b6130c01981b305220302010c3730431006600c8093028a00b4010814b021a0064049802102960514051807f02d64a1401d814f00624acc1ab863101f60742018c14f0296044c0ed40218032024c0a2802107160562010c01901260514010802d96f2053a010d13d0f8a05ac010810b03b5008600c8093000a45bc07880dd03661f140b58031028a054401081d108ca054c195858d044a1cec3918dee80431f1407a816a803300840a580190f8a05aa00cc0190212053a00cc005028a0064010814b06e605e2010c01902b20014088814f02c6439c0a24019806a053c01681db000a00640a2880906e60774380812500fe0084253814b022e04140b5814d03a100860a2913d01ba06cc1d580a300fe00841e2816b2422045c066814b031e008c1ef80470896452494b4019806a053c00c8144806b00d4002837303ba05141d58147022203dc0a581d1021238840b54035842e01bc007808d001e053c0a28b8d0222052a016c02d021e053a016c11502d6051400280190043054c021937701e2202438287030f7243143e283550296006e1ed8044803300141b98fcf03b90016072800503560064049802d00d5001600c809300d2006c0028191006a016c2539203032a)))) (q (q (ReplayFast.packedGroup 5 0x2bec0498373021203e200cc003075e0f7c1f28443072614ac294804704810046006806d032a04e2006c0090006001c0598047036d0026001800d0756006400384350012024c8b7812101a644f41f493110426004406d400980de000c00683ab0012007400f8624803b0074011810903f5008e0038009001a00740018005019e035401185b9004e04240f74027800600341d580070012007400280cf01aa008c3138019094604240ff4023800601bc1d585e7011a0f2401e817b10e900760018007001a00141d580190012078409580d5003a01bc0668023262208440c686710afe19442dc8027011a1e9c445400d80120034012c04701f1003600283730019008e0498009000e000c00f80b4801b006421a8003036e0424049916f01a60862004c0190012011c006913d0195003600184a7028e001c1d58005078a484489e9311004e065c006802901a1002602380230006129c00483ab078a484400184a70046011c00483ab078a15f40028007004a077c0aa8134804b000c25383ab078a0014012812d008a16d40138029819a11fc33887a713ca24ca012c005028e0074066800503660f7c00184a707560f1401e806f004e27941fd80250a0648e2013c3ab06ce0d9400b874c804b0eac2f3817b11e500260a3801d006e000c2538119036e009410c8009022a050a012c003094e14742c187ed0c6621bc0ca4023a1ca024c001830b0116129c0038047004a008c01880f3066e05c44cf83fc8047022c19f85bb00450096872809300060c2c04584a700620cdc93a93130291008e8b486e3050209c418f80d902e5004606180790181001e00184990cce002a001c00300160ed400780270176004400386230a91001e0088003001e023c00340118006003c09d81670022042404940118006003c09d82e502cd001e00180270176438400880928007009c05d8069025200a40a280e90066000c003802302ce00940408671005a0244066803508fe00e40b080488073236c4458445051605a410d402d80064574011816700d203340148145025200940408671000e000c0198027017600b419b81d70cc20bd42b780b7121500b601181670052051407484570125009601380bb0006195401984a910de00d2011c007004e0f9c05d40079276000e014814501d2024c042803300d200bc09480270176026c10f800300fa024420280710e0a1ee485684c321ee059c08a83730306025c011863b010216f400340038052051401980e90126009c05d8003030604540b381030059000e01380bb006601a404d821f000618ec1b98023012d000e01380bb005205140748093010a01a401780810afe) (ReplayFast.packedGroup 4 0x2541d7803b06ae133c95983eb07c64a1421a93ad03d600ac5ae818b0cee069c2584011801a024c0018013227a03740cf8795023e0012006c0110006003404590b5000100460888001004a020c006c005022200341088001001e001c1b98157043100360028001001a004408d85e5040e0614003804325660d5c31881a08023003c00188090e0a1c0c3dc90c506e640f40038157000e03cc00d92b2801b080c0014007801a002c00280070022000c00b8015042e076406f4017800e0044006800b000a02843ca80de8023000c006800b0cce00340058017000645bc0078011093e44f456c810d031a08440c4858d01cd005e01f8011800a0574006800b03e6001c3c281bd221100360038003001a07c405080ad0246004402d814b001203340498373035e0eac89e80c9022a071400b822b24121c1438087b3024a007c0d9801d0ac2063a00fc00306e606bc10587990116042409e401d8a3a000c1d583a50212160c09e855d1f9a19c40b74017875616ac49d84d921fe005c344836709e60f2c8b083cf04ea15340e14019808e02cc0d74011800a001c006850b01bd00360008005001a142c0ae400d800642d40028373022e024c0018087000602cc08680f8801345bc001814b01a608aa003c0070012003400880030cce129c0598019000a)) (q (ReplayFast.packedGroup 2 0x17c0dd400da1ce000a005c00101be142c0048001001e04f400580a1015a001c021835507c60fac8d280f70451002600380010272024c00680ad0142002410e80010006024c0068019001100363e280068003004411d800d01260014000879500410046008800d012604e400080030cce001c5ab859f0302) (q (ReplayFast.packedGroup 1 0x1c3e280050002002c1b981af001208ac0a580070086000c1ab84c300ba082c006813d0a3a00bc05088090e0a1ee407b8539045244f40a680c9038a) (ReplayFast.packedGroup 0 0x49bb80068003)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok31849 : (runProg 6 (evenMask 217) (s31849,get4 s31849 0) p31849).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012556.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H4_R1_H3_R1_H3_R1_H2_R1.H1 := by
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
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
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
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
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
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z151 := (m.upC 3 0 [2, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z324 := (m.lowC 6 0 [7, 4, 14, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
  have Z394 := (m.upC 7 1 [5, 15, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z578 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z583 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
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
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z726 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z728 := (m.upC 14 0 [15, 12, 46] (by decide))
  have Z732 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z733 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z742 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z754 := (m.upC 14 1 [15, 12, 46] (by decide))
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z760 := (m.upC 14 1 [15, 30, 46] (by decide))
  have Z763 := (m.upC 14 1 [12, 10, 46] (by decide))
  have Z766 := (m.upC 14 1 [12, 30, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z802 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z842 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z859 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z878 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z885 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z909 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z914 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z935 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1003 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1033 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1066 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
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
  have Z1150 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1152 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1157 := (m.upC 22 0 [23, 30, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1162 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1163 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1183 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1208 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1223 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1225 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1230 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1237 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1239 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1241 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1243 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1244 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1246 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1247 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1249 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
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
  have Z1324 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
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
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1483 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1522 := (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))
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
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1621 := (m.upC 31 0 [29, 23, 63] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1626 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1841 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1878 := (m.upC 36 0 [38, 32] (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
  have Z1881 := (m.upC 36 0 [38, 4] (by decide))
  have Z1883 := (m.upC 36 0 [32, 52] (by decide))
  have Z1885 := (m.upC 36 0 [44, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1896 := (m.upC 36 1 [38, 52] (by decide))
  have Z1897 := (m.upC 36 1 [38, 4] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1902 := (m.upC 36 1 [44, 4] (by decide))
  have Z1903 := (m.upC 36 1 [52, 4] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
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
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1986 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2130 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2162 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2175 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2177 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2225 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2232 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2234 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2237 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2238 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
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
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2350 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2403 := (m.lowC 46 0 [47, 44, 42, 38, 62] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2407 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2417 := (m.upC 46 1 [47, 38, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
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
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2447 := (m.upC 47 0 [45, 43, 63] (by decide))
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2449 := (m.upC 47 0 [45, 39, 63] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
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
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2564 := (m.lowC 49 0 [48, 51, 53, 33, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2578 := (m.upC 49 1 [51, 53, 57] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2581 := (m.upC 49 1 [51, 57, 33] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2584 := (m.upC 49 1 [53, 57, 33] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2587 := (m.upC 49 1 [57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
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
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2734 := (m.upC 52 1 [53, 60, 36] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2740 := (m.upC 52 1 [54, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2827 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2842 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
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
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2905 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2916 := (m.upC 56 0 [57, 48] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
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
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2955 := (m.upC 57 0 [56, 49, 25] (by decide))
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
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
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
  have Z3279 := (m.upC 63 0 [61, 55, 31] (by decide))
  have Z3281 := (m.upC 63 0 [59, 55, 47] (by decide))
  have Z3282 := (m.upC 63 0 [59, 55, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
  have Z3285 := (m.lowC 63 0 [62, 61, 59, 55, 47] (by decide))
  have Z3290 := (m.lowC 63 0 [61, 59, 55, 47, 31] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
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
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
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
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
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
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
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
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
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
  have Z3888 := (m.bitC 63 1 (by decide))
  have Z3890 := (m.bitC 63 3 (by decide))
  have Z3974 := (m.poolC true [7, 11] [4] 1 0 (by decide))
  have Z3982 := (m.poolC true [7, 14] [4] 1 0 (by decide))
  have Z3983 := (m.poolC true [7, 14] [32] 0 0 (by decide))
  have Z3986 := (m.poolC true [7, 19] [4] 1 0 (by decide))
  have Z3990 := (m.poolC true [7, 21] [4] 1 0 (by decide))
  have Z3994 := (m.poolC true [7, 22] [4] 1 0 (by decide))
  have Z3998 := (m.poolC true [7, 25] [4] 1 0 (by decide))
  have Z4002 := (m.poolC true [7, 28] [4] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [4] 1 0 (by decide))
  have Z4018 := (m.poolC true [7, 42] [4] 1 0 (by decide))
  have Z4022 := (m.poolC true [7, 47] [4] 1 0 (by decide))
  have Z4026 := (m.poolC true [7, 49] [4] 1 0 (by decide))
  have Z4030 := (m.poolC true [7, 50] [4] 1 0 (by decide))
  have Z4033 := (m.poolC true [7, 55] [4] 0 0 (by decide))
  have Z4034 := (m.poolC true [7, 55] [4] 1 0 (by decide))
  have Z4035 := (m.poolC true [7, 55] [32] 0 0 (by decide))
  have Z4038 := (m.poolC true [7, 59] [4] 1 0 (by decide))
  have Z4042 := (m.poolC true [7, 61] [4] 1 0 (by decide))
  have Z4046 := (m.poolC true [7, 62] [4] 1 0 (by decide))
  have Z4062 := (m.poolC true [11, 21] [4] 1 0 (by decide))
  have Z4067 := (m.poolC true [11, 22] [32] 0 0 (by decide))
  have Z4094 := (m.poolC true [11, 47] [4] 1 0 (by decide))
  have Z4106 := (m.poolC true [11, 55] [4] 1 0 (by decide))
  have Z4107 := (m.poolC true [11, 55] [32] 0 0 (by decide))
  have Z4114 := (m.poolC true [11, 61] [4] 1 0 (by decide))
  have Z4118 := (m.poolC true [11, 62] [4] 1 0 (by decide))
  have Z4198 := (m.poolC true [14, 22] [4] 1 0 (by decide))
  have Z4206 := (m.poolC true [14, 28] [4] 1 0 (by decide))
  have Z4210 := (m.poolC true [14, 31] [4] 1 0 (by decide))
  have Z4226 := (m.poolC true [14, 47] [4] 1 0 (by decide))
  have Z4238 := (m.poolC true [14, 55] [4] 1 0 (by decide))
  have Z4239 := (m.poolC true [14, 55] [32] 0 0 (by decide))
  have Z4242 := (m.poolC true [14, 59] [4] 1 0 (by decide))
  have Z4246 := (m.poolC true [14, 61] [4] 1 0 (by decide))
  have Z4250 := (m.poolC true [14, 62] [4] 1 0 (by decide))
  have Z4261 := (m.poolC true [19, 25] [4] 0 0 (by decide))
  have Z4263 := (m.poolC true [19, 25] [32] 0 0 (by decide))
  have Z4269 := (m.poolC true [19, 31] [4] 0 0 (by decide))
  have Z4271 := (m.poolC true [19, 31] [32] 0 0 (by decide))
  have Z4301 := (m.poolC true [19, 59] [4] 0 0 (by decide))
  have Z4303 := (m.poolC true [19, 59] [32] 0 0 (by decide))
  have Z4305 := (m.poolC true [19, 61] [4] 0 0 (by decide))
  have Z4307 := (m.poolC true [19, 61] [32] 0 0 (by decide))
  have Z4314 := (m.poolC true [21, 22] [4] 1 0 (by decide))
  have Z4342 := (m.poolC true [21, 47] [4] 1 0 (by decide))
  have Z4355 := (m.poolC true [21, 55] [32] 0 0 (by decide))
  have Z4406 := (m.poolC true [22, 55] [4] 1 0 (by decide))
  have Z4442 := (m.poolC true [25, 47] [4] 1 0 (by decide))
  have Z4486 := (m.poolC true [28, 47] [4] 1 0 (by decide))
  have Z4526 := (m.poolC true [31, 47] [4] 1 0 (by decide))
  have Z4538 := (m.poolC true [31, 55] [4] 1 0 (by decide))
  have Z4539 := (m.poolC true [31, 55] [32] 0 0 (by decide))
  have Z4542 := (m.poolC true [31, 59] [4] 1 0 (by decide))
  have Z4546 := (m.poolC true [31, 61] [4] 1 0 (by decide))
  have Z4550 := (m.poolC true [31, 62] [4] 1 0 (by decide))
  have Z4594 := (m.poolC true [41, 47] [4] 1 0 (by decide))
  have Z4614 := (m.poolC true [41, 61] [4] 1 0 (by decide))
  have Z4642 := (m.poolC true [42, 61] [4] 1 0 (by decide))
  have Z4659 := (m.poolC true [47, 55] [32] 0 0 (by decide))
  have Z4662 := (m.poolC true [47, 59] [4] 1 0 (by decide))
  have Z4666 := (m.poolC true [47, 61] [4] 1 0 (by decide))
  have Z4670 := (m.poolC true [47, 62] [4] 1 0 (by decide))
  have Z4710 := (m.poolC true [55, 59] [4] 1 0 (by decide))
  have Z4714 := (m.poolC true [55, 61] [4] 1 0 (by decide))
  have Z4715 := (m.poolC true [55, 61] [32] 0 0 (by decide))
  have Z4718 := (m.poolC true [55, 62] [4] 1 0 (by decide))
  have Z4719 := (m.poolC true [55, 62] [32] 0 0 (by decide))
  have Z4722 := (m.poolC true [59, 61] [4] 1 0 (by decide))
  have Z4726 := (m.poolC true [59, 62] [4] 1 0 (by decide))
  have Z4730 := (m.poolC true [61, 62] [4] 1 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 50] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 28] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 22, 49] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 28, 55] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 41, 42] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 49] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 22, 62] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [14, 19, 25] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [14, 19, 59] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 42, 50] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [19, 28, 42] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5946 := (m.poolC false [54] [24, 58] 0 1 (by decide))
  have Z5953 := (m.poolC false [3, 5] [24] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [24] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [58] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 6] [24] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 6] [58] 0 1 (by decide))
  have Z5961 := (m.poolC false [3, 9] [24] 0 0 (by decide))
  have Z5962 := (m.poolC false [3, 9] [24] 1 0 (by decide))
  have Z5963 := (m.poolC false [3, 9] [58] 0 0 (by decide))
  have Z5964 := (m.poolC false [3, 9] [58] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 12] [24] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 12] [58] 0 1 (by decide))
  have Z5969 := (m.poolC false [3, 15] [24] 0 0 (by decide))
  have Z5970 := (m.poolC false [3, 15] [24] 1 0 (by decide))
  have Z5971 := (m.poolC false [3, 15] [58] 0 0 (by decide))
  have Z5972 := (m.poolC false [3, 15] [58] 0 1 (by decide))
  have Z5973 := (m.poolC false [3, 17] [24] 0 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [24] 1 0 (by decide))
  have Z5975 := (m.poolC false [3, 17] [58] 0 0 (by decide))
  have Z5978 := (m.poolC false [3, 20] [24] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 20] [58] 0 1 (by decide))
  have Z5981 := (m.poolC false [3, 23] [24] 0 0 (by decide))
  have Z5982 := (m.poolC false [3, 23] [24] 1 0 (by decide))
  have Z5983 := (m.poolC false [3, 23] [58] 0 0 (by decide))
  have Z5984 := (m.poolC false [3, 23] [58] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 29] [24] 1 0 (by decide))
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
  have Z6009 := (m.poolC false [3, 46] [24] 0 0 (by decide))
  have Z6011 := (m.poolC false [3, 46] [58] 0 0 (by decide))
  have Z6012 := (m.poolC false [3, 46] [58] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 53] [24] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 53] [58] 0 1 (by decide))
  have Z6021 := (m.poolC false [3, 54] [24] 0 0 (by decide))
  have Z6022 := (m.poolC false [3, 54] [24] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 54] [58] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 63] [24] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 6] [24] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [24] 1 0 (by decide))
  have Z6038 := (m.poolC false [5, 12] [24] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 12] [58] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 15] [24] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [24] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [58] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 20] [24] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 20] [58] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 23] [24] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 29] [24] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [24] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [58] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 39] [24] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 39] [58] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 45] [24] 1 0 (by decide))
  have Z6082 := (m.poolC false [5, 46] [24] 1 0 (by decide))
  have Z6090 := (m.poolC false [5, 53] [24] 1 0 (by decide))
  have Z6093 := (m.poolC false [5, 54] [24] 0 0 (by decide))
  have Z6094 := (m.poolC false [5, 54] [24] 1 0 (by decide))
  have Z6096 := (m.poolC false [5, 54] [58] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 63] [24] 1 0 (by decide))
  have Z6102 := (m.poolC false [6, 9] [24] 1 0 (by decide))
  have Z6106 := (m.poolC false [6, 12] [24] 1 0 (by decide))
  have Z6108 := (m.poolC false [6, 12] [58] 0 1 (by decide))
  have Z6110 := (m.poolC false [6, 15] [24] 1 0 (by decide))
  have Z6111 := (m.poolC false [6, 15] [58] 0 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [24] 1 0 (by decide))
  have Z6116 := (m.poolC false [6, 17] [58] 0 1 (by decide))
  have Z6118 := (m.poolC false [6, 20] [24] 1 0 (by decide))
  have Z6122 := (m.poolC false [6, 23] [24] 1 0 (by decide))
  have Z6124 := (m.poolC false [6, 23] [58] 0 1 (by decide))
  have Z6126 := (m.poolC false [6, 29] [24] 1 0 (by decide))
  have Z6134 := (m.poolC false [6, 34] [24] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 34] [58] 0 1 (by decide))
  have Z6137 := (m.poolC false [6, 39] [24] 0 0 (by decide))
  have Z6138 := (m.poolC false [6, 39] [24] 1 0 (by decide))
  have Z6139 := (m.poolC false [6, 39] [58] 0 0 (by decide))
  have Z6140 := (m.poolC false [6, 39] [58] 0 1 (by decide))
  have Z6146 := (m.poolC false [6, 45] [24] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 45] [58] 0 1 (by decide))
  have Z6150 := (m.poolC false [6, 46] [24] 1 0 (by decide))
  have Z6151 := (m.poolC false [6, 46] [58] 0 0 (by decide))
  have Z6158 := (m.poolC false [6, 53] [24] 1 0 (by decide))
  have Z6162 := (m.poolC false [6, 54] [24] 1 0 (by decide))
  have Z6164 := (m.poolC false [6, 54] [58] 0 1 (by decide))
  have Z6166 := (m.poolC false [6, 63] [24] 1 0 (by decide))
  have Z6167 := (m.poolC false [6, 63] [58] 0 0 (by decide))
  have Z6170 := (m.poolC false [9, 12] [24] 1 0 (by decide))
  have Z6174 := (m.poolC false [9, 15] [24] 1 0 (by decide))
  have Z6177 := (m.poolC false [9, 17] [24] 0 0 (by decide))
  have Z6178 := (m.poolC false [9, 17] [24] 1 0 (by decide))
  have Z6179 := (m.poolC false [9, 17] [58] 0 0 (by decide))
  have Z6180 := (m.poolC false [9, 17] [58] 0 1 (by decide))
  have Z6182 := (m.poolC false [9, 20] [24] 1 0 (by decide))
  have Z6186 := (m.poolC false [9, 23] [24] 1 0 (by decide))
  have Z6188 := (m.poolC false [9, 23] [58] 0 1 (by decide))
  have Z6190 := (m.poolC false [9, 29] [24] 1 0 (by decide))
  have Z6200 := (m.poolC false [9, 34] [58] 0 1 (by decide))
  have Z6201 := (m.poolC false [9, 39] [24] 0 0 (by decide))
  have Z6202 := (m.poolC false [9, 39] [24] 1 0 (by decide))
  have Z6203 := (m.poolC false [9, 39] [58] 0 0 (by decide))
  have Z6210 := (m.poolC false [9, 45] [24] 1 0 (by decide))
  have Z6222 := (m.poolC false [9, 53] [24] 1 0 (by decide))
  have Z6225 := (m.poolC false [9, 54] [24] 0 0 (by decide))
  have Z6226 := (m.poolC false [9, 54] [24] 1 0 (by decide))
  have Z6228 := (m.poolC false [9, 54] [58] 0 1 (by decide))
  have Z6234 := (m.poolC false [12, 15] [24] 1 0 (by decide))
  have Z6236 := (m.poolC false [12, 15] [58] 0 1 (by decide))
  have Z6238 := (m.poolC false [12, 17] [24] 1 0 (by decide))
  have Z6240 := (m.poolC false [12, 17] [58] 0 1 (by decide))
  have Z6242 := (m.poolC false [12, 20] [24] 1 0 (by decide))
  have Z6246 := (m.poolC false [12, 23] [24] 1 0 (by decide))
  have Z6250 := (m.poolC false [12, 29] [24] 1 0 (by decide))
  have Z6262 := (m.poolC false [12, 39] [24] 1 0 (by decide))
  have Z6264 := (m.poolC false [12, 39] [58] 0 1 (by decide))
  have Z6270 := (m.poolC false [12, 45] [24] 1 0 (by decide))
  have Z6285 := (m.poolC false [12, 54] [24] 0 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [24] 1 0 (by decide))
  have Z6296 := (m.poolC false [15, 17] [58] 0 1 (by decide))
  have Z6298 := (m.poolC false [15, 20] [24] 1 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [24] 1 0 (by decide))
  have Z6314 := (m.poolC false [15, 34] [24] 1 0 (by decide))
  have Z6316 := (m.poolC false [15, 34] [58] 0 1 (by decide))
  have Z6318 := (m.poolC false [15, 39] [24] 1 0 (by decide))
  have Z6320 := (m.poolC false [15, 39] [58] 0 1 (by decide))
  have Z6326 := (m.poolC false [15, 45] [24] 1 0 (by decide))
  have Z6338 := (m.poolC false [15, 53] [24] 1 0 (by decide))
  have Z6341 := (m.poolC false [15, 54] [24] 0 0 (by decide))
  have Z6342 := (m.poolC false [15, 54] [24] 1 0 (by decide))
  have Z6344 := (m.poolC false [15, 54] [58] 0 1 (by decide))
  have Z6346 := (m.poolC false [15, 63] [24] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 20] [24] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [24] 1 0 (by decide))
  have Z6356 := (m.poolC false [17, 23] [58] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 29] [24] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [24] 1 0 (by decide))
  have Z6369 := (m.poolC false [17, 39] [24] 0 0 (by decide))
  have Z6370 := (m.poolC false [17, 39] [24] 1 0 (by decide))
  have Z6371 := (m.poolC false [17, 39] [58] 0 0 (by decide))
  have Z6372 := (m.poolC false [17, 39] [58] 0 1 (by decide))
  have Z6377 := (m.poolC false [17, 45] [24] 0 0 (by decide))
  have Z6378 := (m.poolC false [17, 45] [24] 1 0 (by decide))
  have Z6379 := (m.poolC false [17, 45] [58] 0 0 (by decide))
  have Z6380 := (m.poolC false [17, 45] [58] 0 1 (by decide))
  have Z6390 := (m.poolC false [17, 53] [24] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 53] [58] 0 1 (by decide))
  have Z6393 := (m.poolC false [17, 54] [24] 0 0 (by decide))
  have Z6394 := (m.poolC false [17, 54] [24] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [24] 1 0 (by decide))
  have Z6402 := (m.poolC false [20, 23] [24] 1 0 (by decide))
  have Z6404 := (m.poolC false [20, 23] [58] 0 1 (by decide))
  have Z6406 := (m.poolC false [20, 29] [24] 1 0 (by decide))
  have Z6414 := (m.poolC false [20, 34] [24] 1 0 (by decide))
  have Z6418 := (m.poolC false [20, 39] [24] 1 0 (by decide))
  have Z6420 := (m.poolC false [20, 39] [58] 0 1 (by decide))
  have Z6426 := (m.poolC false [20, 45] [24] 1 0 (by decide))
  have Z6428 := (m.poolC false [20, 45] [58] 0 1 (by decide))
  have Z6438 := (m.poolC false [20, 53] [24] 1 0 (by decide))
  have Z6441 := (m.poolC false [20, 54] [24] 0 0 (by decide))
  have Z6442 := (m.poolC false [20, 54] [24] 1 0 (by decide))
  have Z6444 := (m.poolC false [20, 54] [58] 0 1 (by decide))
  have Z6446 := (m.poolC false [20, 63] [24] 1 0 (by decide))
  have Z6450 := (m.poolC false [23, 29] [24] 1 0 (by decide))
  have Z6452 := (m.poolC false [23, 29] [58] 0 1 (by decide))
  have Z6458 := (m.poolC false [23, 34] [24] 1 0 (by decide))
  have Z6462 := (m.poolC false [23, 39] [24] 1 0 (by decide))
  have Z6464 := (m.poolC false [23, 39] [58] 0 1 (by decide))
  have Z6470 := (m.poolC false [23, 45] [24] 1 0 (by decide))
  have Z6474 := (m.poolC false [23, 46] [24] 1 0 (by decide))
  have Z6482 := (m.poolC false [23, 53] [24] 1 0 (by decide))
  have Z6485 := (m.poolC false [23, 54] [24] 0 0 (by decide))
  have Z6486 := (m.poolC false [23, 54] [24] 1 0 (by decide))
  have Z6488 := (m.poolC false [23, 54] [58] 0 1 (by decide))
  have Z6490 := (m.poolC false [23, 63] [24] 1 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [58] 0 1 (by decide))
  have Z6498 := (m.poolC false [29, 34] [24] 1 0 (by decide))
  have Z6500 := (m.poolC false [29, 34] [58] 0 1 (by decide))
  have Z6501 := (m.poolC false [29, 39] [24] 0 0 (by decide))
  have Z6502 := (m.poolC false [29, 39] [24] 1 0 (by decide))
  have Z6503 := (m.poolC false [29, 39] [58] 0 0 (by decide))
  have Z6504 := (m.poolC false [29, 39] [58] 0 1 (by decide))
  have Z6510 := (m.poolC false [29, 45] [24] 1 0 (by decide))
  have Z6512 := (m.poolC false [29, 45] [58] 0 1 (by decide))
  have Z6514 := (m.poolC false [29, 46] [24] 1 0 (by decide))
  have Z6516 := (m.poolC false [29, 46] [58] 0 1 (by decide))
  have Z6522 := (m.poolC false [29, 53] [24] 1 0 (by decide))
  have Z6524 := (m.poolC false [29, 53] [58] 0 1 (by decide))
  have Z6526 := (m.poolC false [29, 54] [24] 1 0 (by decide))
  have Z6529 := (m.poolC false [29, 63] [24] 0 0 (by decide))
  have Z6530 := (m.poolC false [29, 63] [24] 1 0 (by decide))
  have Z6531 := (m.poolC false [29, 63] [58] 0 0 (by decide))
  have Z6532 := (m.poolC false [29, 63] [58] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 39] [24] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 39] [58] 0 1 (by decide))
  have Z6577 := (m.poolC false [34, 45] [24] 0 0 (by decide))
  have Z6579 := (m.poolC false [34, 45] [58] 0 0 (by decide))
  have Z6580 := (m.poolC false [34, 45] [58] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 53] [24] 1 0 (by decide))
  have Z6592 := (m.poolC false [34, 53] [58] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 54] [58] 0 1 (by decide))
  have Z6598 := (m.poolC false [34, 63] [24] 1 0 (by decide))
  have Z6600 := (m.poolC false [34, 63] [58] 0 1 (by decide))
  have Z6605 := (m.poolC false [39, 45] [24] 0 0 (by decide))
  have Z6606 := (m.poolC false [39, 45] [24] 1 0 (by decide))
  have Z6607 := (m.poolC false [39, 45] [58] 0 0 (by decide))
  have Z6610 := (m.poolC false [39, 46] [24] 1 0 (by decide))
  have Z6612 := (m.poolC false [39, 46] [58] 0 1 (by decide))
  have Z6618 := (m.poolC false [39, 53] [24] 1 0 (by decide))
  have Z6620 := (m.poolC false [39, 53] [58] 0 1 (by decide))
  have Z6621 := (m.poolC false [39, 54] [24] 0 0 (by decide))
  have Z6622 := (m.poolC false [39, 54] [24] 1 0 (by decide))
  have Z6623 := (m.poolC false [39, 54] [58] 0 0 (by decide))
  have Z6624 := (m.poolC false [39, 54] [58] 0 1 (by decide))
  have Z6626 := (m.poolC false [39, 63] [24] 1 0 (by decide))
  have Z6653 := (m.poolC false [45, 46] [24] 0 0 (by decide))
  have Z6662 := (m.poolC false [45, 53] [24] 1 0 (by decide))
  have Z6665 := (m.poolC false [45, 54] [24] 0 0 (by decide))
  have Z6666 := (m.poolC false [45, 54] [24] 1 0 (by decide))
  have Z6670 := (m.poolC false [45, 63] [24] 1 0 (by decide))
  have Z6680 := (m.poolC false [46, 53] [58] 0 1 (by decide))
  have Z6681 := (m.poolC false [46, 54] [24] 0 0 (by decide))
  have Z6682 := (m.poolC false [46, 54] [24] 1 0 (by decide))
  have Z6701 := (m.poolC false [53, 54] [24] 0 0 (by decide))
  have Z6702 := (m.poolC false [53, 54] [24] 1 0 (by decide))
  have Z6704 := (m.poolC false [53, 54] [58] 0 1 (by decide))
  have Z6706 := (m.poolC false [53, 63] [24] 1 0 (by decide))
  have Z6710 := (m.poolC false [54, 63] [24] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 46] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 6, 9] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 20] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 29] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 34] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 45] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 46] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 63] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 23] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 12, 29] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 45] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 46] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 12, 53] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 54] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 12, 63] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 20] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 29] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 45] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 20, 45] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 20, 46] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 20, 54] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 45] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 46] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 29, 46] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 54] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 29, 63] [] 0 0 (by decide))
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
  have Z6882 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 6, 9] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 12] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 6, 20] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 45] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 46] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 29] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 12, 53] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 46] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 20, 45] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 20, 63] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 29, 34] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 29, 46] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 54] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 45] [] 0 0 (by decide))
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
  have Z7035 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 54, 63] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [6, 9, 12] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [6, 9, 20] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [6, 9, 23] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [6, 9, 29] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [6, 9, 34] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [6, 9, 39] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [6, 9, 45] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [6, 9, 46] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [6, 9, 53] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [6, 9, 54] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 12, 15] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 12, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 12, 20] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 12, 23] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 12, 34] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 12, 39] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 12, 45] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 12, 53] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 12, 54] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 12, 63] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 15, 20] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 15, 34] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [6, 15, 46] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 15, 53] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 20] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 45] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 17, 46] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [6, 20, 29] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 20, 34] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 20, 39] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 20, 45] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [6, 20, 53] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [6, 20, 54] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 20, 63] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 45] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 23, 46] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 23, 53] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 23, 54] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 29, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 29, 45] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [6, 29, 46] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [6, 29, 53] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 29, 54] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 39] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 45] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 34, 46] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 34, 53] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 54] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 39, 45] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 39, 46] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 39, 53] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 45, 46] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 45, 53] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 45, 54] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 45, 63] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [6, 46, 53] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 46, 54] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 46, 63] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [6, 53, 54] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [6, 53, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 54, 63] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 12, 29] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 12, 45] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [9, 12, 53] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 12, 54] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 15, 45] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [9, 17, 54] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [9, 20, 34] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [9, 20, 39] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [9, 20, 45] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [9, 20, 46] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [9, 20, 54] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [9, 20, 63] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 23, 46] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [9, 23, 54] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 29, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [9, 29, 46] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 29, 54] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 45] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 34, 54] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 34, 63] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 45, 53] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [9, 45, 54] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [9, 46, 53] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 46, 54] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [9, 53, 54] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [9, 54, 63] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 53] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 54] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [12, 17, 29] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [12, 17, 39] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 45] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [12, 17, 53] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [12, 17, 54] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [12, 20, 23] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [12, 20, 34] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [12, 20, 39] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [12, 20, 45] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [12, 20, 53] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [12, 20, 54] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [12, 20, 63] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 23, 29] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 23, 34] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 23, 45] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 23, 46] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [12, 23, 54] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 23, 63] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [12, 29, 34] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [12, 29, 39] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 29, 45] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [12, 29, 46] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [12, 29, 53] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [12, 29, 54] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [12, 29, 63] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 34, 45] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 34, 53] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [12, 34, 54] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [12, 34, 63] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [12, 39, 45] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [12, 39, 53] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 39, 54] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [12, 39, 63] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [12, 45, 54] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 46, 54] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [12, 53, 54] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [12, 54, 63] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 45] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 46] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 54] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 20, 23] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 20, 29] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 20, 34] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 20, 39] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 20, 45] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 20, 46] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 20, 53] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 20, 54] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 20, 63] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 29, 34] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 29, 46] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 29, 53] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 29, 54] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 34, 45] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 34, 53] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 34, 54] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 45, 53] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 45, 54] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 46, 53] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 46, 54] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 53, 54] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 53, 63] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 20, 45] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 20, 46] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 20, 54] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 29, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 29, 46] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 45] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 46] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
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
  have Z7565 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 54, 63] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [20, 23, 45] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [20, 23, 46] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [20, 23, 54] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [20, 23, 63] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [20, 29, 34] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [20, 29, 45] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [20, 29, 46] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [20, 29, 54] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [20, 29, 63] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [20, 34, 45] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [20, 34, 46] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [20, 34, 53] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [20, 34, 54] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [20, 39, 45] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [20, 39, 46] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [20, 39, 54] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [20, 39, 63] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [20, 45, 46] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [20, 45, 53] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [20, 45, 54] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [20, 45, 63] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [20, 46, 54] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [20, 53, 54] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [20, 54, 63] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 29, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 29, 46] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 45] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 45, 53] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 45, 54] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 45, 63] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 46, 54] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 46, 63] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [29, 34, 39] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [29, 34, 46] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 53] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [29, 34, 54] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [29, 34, 63] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [29, 39, 46] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [29, 39, 54] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [29, 45, 46] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [29, 45, 53] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [29, 45, 54] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [29, 45, 63] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [29, 46, 53] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [29, 46, 54] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [29, 46, 63] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 53, 54] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [29, 53, 63] [] 0 0 (by decide))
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
  have Z7795 := (m.poolC false [34, 53, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 45, 46] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [39, 45, 53] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [39, 45, 54] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 45, 63] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [39, 46, 53] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 46, 54] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 46, 63] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [45, 46, 53] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [45, 46, 54] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [45, 46, 63] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [45, 53, 54] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [45, 53, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [46, 53, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [46, 54, 63] [] 0 0 (by decide))
  intro h8 h14 h22 h36 h38 h44 h68 h71 h85 h98 h102 h108 h116
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u14 := posOk (f:=f) (i:=14) ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mpr h14)
  have u22 := negOk (f:=f) (i:=22) (fun eq => h22 ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u68 := negOk (f:=f) (i:=68) (fun eq => h68 ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mp eq))
  have u71 := negOk (f:=f) (i:=71) (fun eq => h71 ((cell (p:=z) (x:=6) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u98 := posOk (f:=f) (i:=98) ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mpr h98)
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u1 := Z1
  have u65 := Z2
  have u78 := (R u14 Z671 14)
  have u27 := Z1360
  have u91 := Z1361
  have u34 := (R u98 Z1712 98)
  have u100 := (R u36 Z1818 36)
  have u37 := Z1871
  have u101 := Z1872
  have u52 := (R u116 Z2647 116)
  have u57 := Z2912
  have u121 := Z2913
  have u97 := (R u101 (R u98 (R u65 Z1692 65) 98) 101)
  have good : Claims4 f s31849 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R Z4034 u8 8),Z7642,(R u1 Z3 1)⟩,⟨Z1163,(R Z5966 u68 68),Z1163,Z1163⟩,⟨Z2222,(R Z6750 u68 68),Z2222,Z2222⟩,⟨(R u57 (R u27 Z3012 27) 57),(R Z7144 u71 71),(R u57 (R u27 Z3012 27) 57),(R u57 (R u27 Z3012 27) 57)⟩⟩,⟨⟨(R Z324 u8 8),(R Z4745 u8 8),Z7834,(R Z324 u8 8)⟩,⟨(R u91 Z1388 91),(R Z6114 u71 71),(R u91 Z1388 91),(R u91 Z1388 91)⟩,⟨(R u44 Z2442 44),(R Z6837 u68 68),(R u44 Z2442 44),(R u44 Z2442 44)⟩,⟨Z3251,Z7257,Z3251,Z3251⟩⟩,⟨⟨(R u14 Z678 14),(R Z4953 u22 22),(R u14 Z678 14),(R u14 Z678 14)⟩,⟨(R u27 Z1564 27),Z6346,(R u27 Z1564 27),(R u27 Z1564 27)⟩,⟨(R u116 Z2678 116),Z6940,(R u116 Z2678 116),(R u116 Z2678 116)⟩,⟨Z3375,Z7376,Z3375,Z3375⟩⟩,⟨⟨Z883,Z5370,Z883,Z883⟩,⟨(R u37 Z1883 37),Z6577,(R u37 Z1883 37),(R u37 Z1883 37)⟩,⟨Z2862,(R Z7044 u71 71),Z2862,Z2862⟩,⟨Z3742,Z7509,Z3742,Z3742⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z4238,Z7685,(R u65 Z25 65)⟩,⟨(R (R Z1224 u8 8) u22 22),(R Z5993 u68 68),(R (R Z1224 u8 8) u22 22),(R (R Z1224 u8 8) u22 22)⟩,⟨(R u37 Z2291 37),(R Z6770 u68 68),(R u37 Z2291 37),(R u37 Z2291 37)⟩,⟨(R u121 Z3136 121),Z7173,(R u121 Z3136 121),(R u121 Z3136 121)⟩⟩,⟨⟨(R u65 Z443 65),(R (R Z4799 u8 8) u22 22),(R u65 Z443 65),(R u65 Z443 65)⟩,⟨(R u91 Z1424 91),(R Z6158 u71 71),(R u91 Z1424 91),(R u91 Z1424 91)⟩,⟨Z2470,(R Z6873 u68 68),Z2470,Z2470⟩,⟨Z3273,Z7292,Z3273,Z3273⟩⟩,⟨⟨Z724,Z5029,Z724,Z724⟩,⟨Z1606,Z6393,Z1606,Z1606⟩,⟨(R u37 Z2716 37),(R Z6962 u85 85),(R u37 Z2716 37),(R u37 Z2716 37)⟩,⟨Z3488,(R Z7414 u85 85),Z3488,Z3488⟩⟩,⟨⟨Z934,(R Z5450 u22 22),Z934,Z934⟩,⟨(R u37 Z1970 37),Z6622,(R u37 Z1970 37),(R u37 Z1970 37)⟩,⟨(R u116 Z2892 116),(R Z7067 u71 71),(R u116 Z2892 116),(R u116 Z2892 116)⟩,⟨Z3811,Z7544,Z3811,Z3811⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4406,Z7721,(R u65 Z69 65)⟩,⟨Z1254,(R Z6020 u68 68),Z1254,Z1254⟩,⟨(R Z2350 u38 38),(R Z6791 u68 68),(R Z2350 u38 38),(R Z2350 u38 38)⟩,⟨Z3180,Z7199,Z3180,Z3180⟩⟩,⟨⟨(R u91 Z557 91),(R Z4834 u8 8),(R u91 Z557 91),(R u91 Z557 91)⟩,⟨Z1500,Z6201,Z1500,Z1500⟩,⟨(R Z2537 u97 97),(R Z6895 u71 71),(R Z2537 u97 97),(R Z2537 u97 97)⟩,⟨Z3298,Z7317,Z3298,Z3298⟩⟩,⟨⟨(R Z774 u71 71),Z5195,(R Z774 u71 71),(R Z774 u71 71)⟩,⟨Z1653,Z6450,Z1653,Z1653⟩,⟨Z2786,Z6986,Z2786,Z2786⟩,⟨Z3551,Z7436,Z3551,Z3551⟩⟩,⟨⟨(R u116 Z1033 116),Z5535,(R u116 Z1033 116),(R u116 Z1033 116)⟩,⟨Z2047,Z6710,Z2047,Z2047⟩,⟨(R u57 Z2929 57),(R Z7087 u71 71),(R u57 Z2929 57),(R u57 Z2929 57)⟩,⟨Z3858,(R Z7575 u85 85),Z3858,Z3858⟩⟩⟩,⟨⟨⟨(R Z162 u8 8),Z4710,Z7786,(R Z162 u8 8)⟩,⟨Z1354,Z6066,Z1354,Z1354⟩,⟨Z2415,(R (R Z6813 u68 68) u85 85),Z2415,Z2415⟩,⟨Z3204,(R Z7224 u85 85),Z3204,Z3204⟩⟩,⟨⟨(R u14 Z621 14),(R Z4900 u8 8),(R u14 Z621 14),(R u14 Z621 14)⟩,⟨Z1535,Z6264,Z1535,Z1535⟩,⟨(R u98 Z2584 98),Z6918,(R u98 Z2584 98),(R u98 Z2584 98)⟩,⟨Z3314,Z7344,Z3314,Z3314⟩⟩,⟨⟨Z811,Z5339,Z811,Z811⟩,⟨Z1791,Z6502,Z1791,Z1791⟩,⟨Z2830,Z7022,Z2830,Z2830⟩,⟨Z3614,Z7474,Z3614,Z3614⟩⟩,⟨⟨Z1141,Z5849,Z1141,Z1141⟩,⟨Z2150,(R (R Z6731 u68 68) u71 71),Z2150,Z2150⟩,⟨(R u57 Z2950 57),(R Z7113 u71 71),(R u57 Z2950 57),(R u57 Z2950 57)⟩,⟨Z3888,(R Z7607 u85 85),Z3888,Z3888⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),(R Z4046 u8 8),Z7658,(R u1 Z8 1)⟩,⟨Z1183,(R Z5971 u68 68),Z1183,Z1183⟩,⟨(R u44 (R u36 Z2231 36) 44),(R Z6755 u68 68),(R u44 (R u36 Z2231 36) 44),(R u44 (R u36 Z2231 36) 44)⟩,⟨(R u121 (R u91 Z3040 91) 121),(R Z7150 u71 71),(R u121 (R u91 Z3040 91) 121),(R u121 (R u91 Z3040 91) 121)⟩⟩,⟨⟨Z395,(R Z4749 u8 8),Z7841,Z395⟩,⟨(R u91 Z1392 91),(R Z6124 u71 71),(R u91 Z1392 91),(R u91 Z1392 91)⟩,⟨(R u44 Z2447 44),(R Z6851 u68 68),(R u44 Z2447 44),(R u44 Z2447 44)⟩,⟨Z3260,Z7263,Z3260,Z3260⟩⟩,⟨⟨(R u14 Z682 14),(R Z4964 u22 22),(R u14 Z682 14),(R u14 Z682 14)⟩,⟨(R u27 Z1571 27),Z6358,(R u27 Z1571 27),(R u27 Z1571 27)⟩,⟨(R u116 Z2686 116),Z6945,(R u116 Z2686 116),(R u116 Z2686 116)⟩,⟨Z3382,Z7397,Z3382,Z3382⟩⟩,⟨⟨(R Z905 u22 22),Z5401,(R Z905 u22 22),(R Z905 u22 22)⟩,⟨(R u101 Z1896 101),Z6592,(R u101 Z1896 101),(R u101 Z1896 101)⟩,⟨Z2869,(R Z7050 u71 71),Z2869,Z2869⟩,⟨Z3749,Z7516,Z3749,Z3749⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z4250,Z7699,(R u65 Z31 65)⟩,⟨Z1230,(R Z5997 u68 68),Z1230,Z1230⟩,⟨(R u101 Z2311 101),(R Z6776 u68 68),(R u101 Z2311 101),(R u101 Z2311 101)⟩,⟨(R u121 Z3143 121),Z7179,(R u121 Z3143 121),(R u121 Z3143 121)⟩⟩,⟨⟨Z483,(R (R Z4806 u8 8) u22 22),Z483,Z483⟩,⟨(R u91 Z1430 91),(R Z6167 u71 71),(R u91 Z1430 91),(R u91 Z1430 91)⟩,⟨Z2477,(R Z6881 u68 68),Z2477,Z2477⟩,⟨Z3277,Z7296,Z3277,Z3277⟩⟩,⟨⟨Z733,Z5035,Z733,Z733⟩,⟨Z1623,(R Z6404 u85 85),Z1623,Z1623⟩,⟨(R u101 Z2738 101),(R Z6969 u85 85),(R u101 Z2738 101),(R u101 Z2738 101)⟩,⟨Z3496,(R Z7420 u85 85),Z3496,Z3496⟩⟩,⟨⟨(R u91 Z967 91),(R Z5463 u22 22),(R u91 Z967 91),(R u91 Z967 91)⟩,⟨(R u37 Z1974 37),Z6653,(R u37 Z1974 37),(R u37 Z1974 37)⟩,⟨(R u116 Z2896 116),(R Z7071 u71 71),(R u116 Z2896 116),(R u116 Z2896 116)⟩,⟨Z3817,Z7555,Z3817,Z3817⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z4538,Z7726,(R u1 Z89 1)⟩,⟨(R u57 (R u27 Z1270 27) 57),(R Z6026 u68 68),(R u57 (R u27 Z1270 27) 57),(R u57 (R u27 Z1270 27) 57)⟩,⟨(R (R Z2377 u78 78) u102 102),(R Z6797 u68 68),(R (R Z2377 u78 78) u102 102),(R (R Z2377 u78 78) u102 102)⟩,⟨Z3188,Z7204,Z3188,Z3188⟩⟩,⟨⟨Z576,(R Z4856 u8 8),Z576,Z576⟩,⟨(R u14 Z1506 14),Z6222,(R u14 Z1506 14),(R u14 Z1506 14)⟩,⟨(R (R Z2565 u34 34) u52 52),(R Z6900 u71 71),(R (R Z2565 u34 34) u52 52),(R (R Z2565 u34 34) u52 52)⟩,⟨Z3302,(R Z7324 u85 85),Z3302,Z3302⟩⟩,⟨⟨(R u14 Z778 14),Z5285,(R u14 Z778 14),(R u14 Z778 14)⟩,⟨Z1658,Z6464,Z1658,Z1658⟩,⟨Z2797,Z6991,Z2797,Z2797⟩,⟨Z3568,Z7442,Z3568,Z3568⟩⟩,⟨⟨(R Z1066 u22 22),Z5634,(R Z1066 u22 22),(R Z1066 u22 22)⟩,⟨(R (R Z2060 u100 100) u102 102),(R Z6716 u68 68),(R (R Z2060 u100 100) u102 102),(R (R Z2060 u100 100) u102 102)⟩,⟨(R u121 Z2934 121),(R Z7093 u71 71),(R u121 Z2934 121),(R u121 Z2934 121)⟩,⟨Z3862,(R Z7580 u85 85),Z3862,Z3862⟩⟩⟩,⟨⟨⟨(R u37 (R u1 Z213 1) 37),Z4719,Z7794,(R u37 (R u1 Z213 1) 37)⟩,⟨Z1358,Z6078,Z1358,Z1358⟩,⟨Z2427,(R Z6820 u68 68),Z2427,Z2427⟩,⟨Z3208,Z7229,Z3208,Z3208⟩⟩,⟨⟨Z644,(R Z4922 u22 22),Z644,Z644⟩,⟨Z1544,Z6296,Z1544,Z1544⟩,⟨(R Z2618 u52 52),Z6923,(R Z2618 u52 52),(R Z2618 u52 52)⟩,⟨Z3319,Z7350,Z3319,Z3319⟩⟩,⟨⟨Z822,Z5349,Z822,Z822⟩,⟨(R (R Z1814 u97 97) u100 100),Z6512,(R (R Z1814 u97 97) u100 100),(R (R Z1814 u97 97) u100 100)⟩,⟨Z2840,Z7028,Z2840,Z2840⟩,⟨Z3642,Z7481,Z3642,Z3642⟩⟩,⟨⟨(R Z1145 u85 85),Z5871,(R Z1145 u85 85),(R Z1145 u85 85)⟩,⟨Z2162,(R (R (R Z6735 u68 68) u71 71) u85 85),Z2162,Z2162⟩,⟨(R u57 Z2955 57),(R Z7119 u71 71),(R u57 Z2955 57),(R u57 Z2955 57)⟩,⟨(R Z3983 u8 8),(R Z7618 u85 85),(R Z3983 u8 8),(R Z3983 u8 8)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z4106,Z7664,(R u1 Z15 1)⟩,⟨(R (R Z1198 u71 71) u85 85),(R Z5975 u68 68),(R (R Z1198 u71 71) u85 85),(R (R Z1198 u71 71) u85 85)⟩,⟨(R u44 (R u36 Z2237 36) 44),(R Z6761 u68 68),(R u44 (R u36 Z2237 36) 44),(R u44 (R u36 Z2237 36) 44)⟩,⟨(R u116 Z3096 116),(R Z7161 u71 71),(R u116 Z3096 116),(R u116 Z3096 116)⟩⟩,⟨⟨(R (R Z402 u68 68) u71 71),(R Z4773 u8 8),(R (R Z402 u68 68) u71 71),(R (R Z402 u68 68) u71 71)⟩,⟨(R u27 Z1398 27),(R Z6137 u71 71),(R u27 Z1398 27),(R u27 Z1398 27)⟩,⟨(R u44 Z2452 44),(R Z6857 u68 68),(R u44 Z2452 44),(R u44 Z2452 44)⟩,⟨Z3265,Z7269,Z3265,Z3265⟩⟩,⟨⟨(R u14 Z686 14),Z4975,(R u14 Z686 14),(R u14 Z686 14)⟩,⟨(R u91 Z1585 91),Z6371,(R u91 Z1585 91),(R u91 Z1585 91)⟩,⟨(R u116 Z2695 116),Z6950,(R u116 Z2695 116),(R u116 Z2695 116)⟩,⟨Z3388,Z7403,Z3388,Z3388⟩⟩,⟨⟨Z914,(R Z5420 u22 22),Z914,Z914⟩,⟨(R u101 Z1903 101),Z6605,(R u101 Z1903 101),(R u101 Z1903 101)⟩,⟨Z2879,(R Z7054 u71 71),Z2879,Z2879⟩,⟨Z3756,Z7531,Z3756,Z3756⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z4271,Z7704,(R u1 Z37 1)⟩,⟨Z1242,(R Z6005 u68 68),Z1242,Z1242⟩,⟨(R u101 Z2320 101),(R (R Z6780 u68 68) u85 85),(R u101 Z2320 101),(R u101 Z2320 101)⟩,⟨Z3155,Z7188,Z3155,Z3155⟩⟩,⟨⟨(R Z510 u78 78),(R Z4814 u8 8),(R Z510 u78 78),(R Z510 u78 78)⟩,⟨Z1470,Z6178,Z1470,Z1470⟩,⟨(R Z2484 u108 108),(R Z6885 u71 71),(R Z2484 u108 108),(R Z2484 u108 108)⟩,⟨Z3283,Z7304,Z3283,Z3283⟩⟩,⟨⟨Z753,Z5040,Z753,Z753⟩,⟨Z1629,(R Z6420 u85 85),Z1629,Z1629⟩,⟨Z2764,Z6974,Z2764,Z2764⟩,⟨Z3521,Z7425,Z3521,Z3521⟩⟩,⟨⟨Z995,(R Z5490 u22 22),Z995,Z995⟩,⟨(R u101 Z1995 101),Z6670,(R u101 Z1995 101),(R u101 Z1995 101)⟩,⟨Z2900,(R Z7077 u71 71),Z2900,Z2900⟩,⟨Z3823,Z7560,Z3823,Z3823⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z4550,Z7770,(R u1 Z99 1)⟩,⟨(R u121 (R u91 Z1296 91) 121),Z6040,(R u121 (R u91 Z1296 91) 121),(R u121 (R u91 Z1296 91) 121)⟩,⟨Z2382,(R Z6803 u68 68),Z2382,Z2382⟩,⟨Z3196,Z7212,Z3196,Z3196⟩⟩,⟨⟨Z592,(R Z4872 u8 8),Z592,Z592⟩,⟨Z1513,Z6234,Z1513,Z1513⟩,⟨(R u116 Z2571 116),(R Z6904 u85 85),(R u116 Z2571 116),(R u116 Z2571 116)⟩,⟨Z3306,(R Z7331 u85 85),Z3306,Z3306⟩⟩,⟨⟨Z787,(R Z5313 u22 22),Z787,Z787⟩,⟨(R u98 Z1758 98),Z6485,(R u98 Z1758 98),(R u98 Z1758 98)⟩,⟨(R Z2804 u102 102),Z7006,(R Z2804 u102 102),(R Z2804 u102 102)⟩,⟨Z3577,Z7456,Z3577,Z3577⟩⟩,⟨⟨Z1133,Z5749,Z1133,Z1133⟩,⟨(R u121 Z2096 121),(R Z6720 u68 68),(R u121 Z2096 121),(R u121 Z2096 121)⟩,⟨(R u121 Z2940 121),(R (R Z7099 u71 71) u85 85),(R u121 Z2940 121),(R u121 Z2940 121)⟩,⟨Z3874,(R Z7586 u85 85),Z3874,Z3874⟩⟩⟩,⟨⟨⟨(R (R (R Z270 u8 8) u22 22) u38 38),(R Z4734 u8 8),Z7806,(R (R (R Z270 u8 8) u22 22) u38 38)⟩,⟨(R u91 Z1379 91),Z6094,(R u91 Z1379 91),(R u91 Z1379 91)⟩,⟨Z2434,(R Z6826 u68 68),Z2434,Z2434⟩,⟨Z3219,Z7237,Z3219,Z3219⟩⟩,⟨⟨(R Z669 u78 78),Z4936,(R Z669 u78 78),(R Z669 u78 78)⟩,⟨(R Z1550 u78 78),Z6316,(R Z1550 u78 78),(R Z1550 u78 78)⟩,⟨(R u116 Z2627 116),Z6929,(R u116 Z2627 116),(R u116 Z2627 116)⟩,⟨Z3327,Z7364,Z3327,Z3327⟩⟩,⟨⟨(R Z827 u78 78),Z5354,(R Z827 u78 78),(R Z827 u78 78)⟩,⟨(R u36 Z1825 36),Z6524,(R u36 Z1825 36),(R u36 Z1825 36)⟩,⟨Z2853,Z7035,Z2853,Z2853⟩,⟨Z3663,(R Z7492 u85 85),Z3663,Z3663⟩⟩,⟨⟨Z1150,(R Z5954 u68 68),Z1150,Z1150⟩,⟨(R u44 Z2175 44),(R (R Z6740 u68 68) u71 71),(R u44 Z2175 44),(R u44 Z2175 44)⟩,⟨(R u121 Z2976 121),(R Z7125 u71 71),(R u121 Z2976 121),(R u121 Z2976 121)⟩,⟨(R Z3998 u8 8),(R Z7625 u85 85),(R Z3998 u8 8),(R Z3998 u8 8)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z4198,Z7676,(R u65 Z20 65)⟩,⟨Z1206,(R Z5982 u68 68),Z1206,Z1206⟩,⟨(R u44 (R u36 Z2243 36) 44),(R Z6765 u68 68),(R u44 (R u36 Z2243 36) 44),(R u44 (R u36 Z2243 36) 44)⟩,⟨(R u57 Z3112 57),(R Z7166 u71 71),(R u57 Z3112 57),(R u57 Z3112 57)⟩⟩,⟨⟨Z406,(R Z4783 u8 8),Z406,Z406⟩,⟨(R u27 Z1403 27),(R Z6146 u71 71),(R u27 Z1403 27),(R u27 Z1403 27)⟩,⟨Z2463,(R Z6862 u68 68),Z2463,Z2463⟩,⟨Z3269,Z7281,Z3269,Z3269⟩⟩,⟨⟨(R u14 Z690 14),Z5005,(R u14 Z690 14),(R u14 Z690 14)⟩,⟨(R u91 Z1592 91),Z6379,(R u91 Z1592 91),(R u91 Z1592 91)⟩,⟨(R u116 (R Z2699 u100 100) 116),Z6956,(R u116 (R Z2699 u100 100) 116),(R u116 (R Z2699 u100 100) 116)⟩,⟨Z3443,Z7409,Z3443,Z3443⟩⟩,⟨⟨Z930,(R Z5429 u22 22),Z930,Z930⟩,⟨(R u37 Z1960 37),Z6612,(R u37 Z1960 37),(R u37 Z1960 37)⟩,⟨Z2888,(R Z7060 u71 71),Z2888,Z2888⟩,⟨Z3778,Z7537,Z3778,Z3778⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4307,Z7710,(R u1 Z43 1)⟩,⟨Z1247,(R Z6009 u68 68),Z1247,Z1247⟩,⟨(R u14 Z2339 14),(R Z6785 u68 68),(R u14 Z2339 14),(R u14 Z2339 14)⟩,⟨Z3173,Z7193,Z3173,Z3173⟩⟩,⟨⟨(R u91 Z548 91),(R Z4822 u8 8),(R u91 Z548 91),(R u91 Z548 91)⟩,⟨(R Z1494 u85 85),Z6186,(R Z1494 u85 85),(R Z1494 u85 85)⟩,⟨(R u121 Z2516 121),(R Z6889 u71 71),(R u121 Z2516 121),(R u121 Z2516 121)⟩,⟨Z3293,Z7309,Z3293,Z3293⟩⟩,⟨⟨Z763,Z5053,Z763,Z763⟩,⟨Z1647,(R Z6441 u85 85),Z1647,Z1647⟩,⟨(R (R Z2778 u22 22) u38 38),Z6980,(R (R Z2778 u22 22) u38 38),(R (R Z2778 u22 22) u38 38)⟩,⟨Z3545,Z7431,Z3545,Z3545⟩⟩,⟨⟨Z1016,(R Z5505 u22 22),Z1016,Z1016⟩,⟨(R u36 Z2028 36),Z6701,(R u36 Z2028 36),(R u36 Z2028 36)⟩,⟨(R u116 Z2904 116),(R (R Z7082 u71 71) u85 85),(R u116 Z2904 116),(R u116 Z2904 116)⟩,⟨Z3830,(R Z7569 u85 85),Z3830,Z3830⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4659,Z7775,(R u65 Z130 65)⟩,⟨Z1330,(R Z6050 u85 85),Z1330,Z1330⟩,⟨Z2406,(R (R Z6807 u68 68) u85 85),Z2406,Z2406⟩,⟨Z3200,(R Z7218 u85 85),Z3200,Z3200⟩⟩,⟨⟨(R (R Z615 u68 68) u108 108),(R Z4887 u8 8),(R (R Z615 u68 68) u108 108),(R (R Z615 u68 68) u108 108)⟩,⟨Z1528,(R Z6242 u85 85),Z1528,Z1528⟩,⟨(R u116 (R u98 Z2579 98) 116),Z6911,(R u116 (R u98 Z2579 98) 116),(R u116 (R u98 Z2579 98) 116)⟩,⟨Z3310,Z7337,Z3310,Z3310⟩⟩,⟨⟨(R Z802 u8 8),Z5327,(R Z802 u8 8),(R Z802 u8 8)⟩,⟨(R (R u98 (R Z1762 u97 97) 98) u100 100),Z6492,(R (R u98 (R Z1762 u97 97) 98) u100 100),(R (R u98 (R Z1762 u97 97) 98) u100 100)⟩,⟨Z2815,Z7011,Z2815,Z2815⟩,⟨Z3595,Z7462,Z3595,Z3595⟩⟩,⟨⟨Z1137,Z5820,Z1137,Z1137⟩,⟨(R Z2112 u97 97),(R Z6726 u68 68),(R Z2112 u97 97),(R Z2112 u97 97)⟩,⟨(R u121 Z2944 121),(R (R Z7106 u71 71) u85 85),(R u121 Z2944 121),(R u121 Z2944 121)⟩,⟨Z3880,(R Z7600 u85 85),Z3880,Z3880⟩⟩⟩,⟨⟨⟨(R (R Z298 u78 78) u102 102),(R Z4740 u8 8),Z7811,(R (R Z298 u78 78) u102 102)⟩,⟨(R u91 Z1383 91),(R Z6106 u71 71),(R u91 Z1383 91),(R u91 Z1383 91)⟩,⟨Z2438,(R Z6831 u68 68),Z2438,Z2438⟩,⟨Z3240,Z7243,Z3240,Z3240⟩⟩,⟨⟨(R u14 Z674 14),Z4946,(R u14 Z674 14),(R u14 Z674 14)⟩,⟨(R u27 Z1554 27),Z6338,(R u27 Z1554 27),(R u27 Z1554 27)⟩,⟨Z2646,Z6934,Z2646,Z2646⟩,⟨Z3352,Z7371,Z3352,Z3352⟩⟩,⟨⟨(R u1 Z842 1),Z5361,(R u1 Z842 1),(R u1 Z842 1)⟩,⟨(R u37 Z1878 37),Z6531,(R u37 Z1878 37),(R u37 Z1878 37)⟩,⟨Z2857,(R Z7039 u71 71),Z2857,Z2857⟩,⟨Z3689,(R Z7499 u85 85),Z3689,Z3689⟩⟩,⟨⟨Z1157,(R Z5961 u68 68),Z1157,Z1157⟩,⟨(R Z2217 u108 108),(R (R Z6746 u68 68) u71 71),(R Z2217 u108 108),(R Z2217 u108 108)⟩,⟨(R u121 Z2980 121),(R Z7139 u71 71),(R u121 Z2980 121),(R u121 Z2980 121)⟩,⟨(R Z4022 u8 8),Z7635,(R Z4022 u8 8),(R Z4022 u8 8)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),(R Z4035 u8 8),Z7652,(R u1 Z4 1)⟩,⟨Z1164,(R Z5968 u68 68),Z1164,Z1164⟩,⟨(R u44 (R u36 Z2225 36) 44),(R (R Z6751 u68 68) u85 85),(R u44 (R u36 Z2225 36) 44),(R u44 (R u36 Z2225 36) 44)⟩,⟨(R u57 (R u27 Z3014 27) 57),(R Z7146 u71 71),(R u57 (R u27 Z3014 27) 57),(R u57 (R u27 Z3014 27) 57)⟩⟩,⟨⟨Z326,(R Z4746 u8 8),Z7835,Z326⟩,⟨(R u91 Z1389 91),(R Z6116 u71 71),(R u91 Z1389 91),(R u91 Z1389 91)⟩,⟨Z2443,(R Z6838 u68 68),Z2443,Z2443⟩,⟨Z3257,Z7259,Z3257,Z3257⟩⟩,⟨⟨(R u14 Z679 14),(R Z4959 u22 22),(R u14 Z679 14),(R u14 Z679 14)⟩,⟨(R u27 Z1565 27),(R Z6350 u85 85),(R u27 Z1565 27),(R u27 Z1565 27)⟩,⟨(R u116 Z2680 116),Z6941,(R u116 Z2680 116),(R u116 Z2680 116)⟩,⟨Z3376,Z7386,Z3376,Z3376⟩⟩,⟨⟨Z885,Z5371,Z885,Z885⟩,⟨(R u37 Z1885 37),Z6579,(R u37 Z1885 37),(R u37 Z1885 37)⟩,⟨Z2863,(R Z7045 u71 71),Z2863,Z2863⟩,⟨Z3743,Z7511,Z3743,Z3743⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z4239,Z7686,(R u65 Z26 65)⟩,⟨(R (R Z1225 u8 8) u22 22),(R Z5994 u68 68),(R (R Z1225 u8 8) u22 22),(R (R Z1225 u8 8) u22 22)⟩,⟨(R u101 Z2304 101),(R Z6771 u68 68),(R u101 Z2304 101),(R u101 Z2304 101)⟩,⟨(R u121 Z3137 121),(R Z7175 u85 85),(R u121 Z3137 121),(R u121 Z3137 121)⟩⟩,⟨⟨(R u65 Z450 65),(R (R Z4800 u8 8) u22 22),(R u65 Z450 65),(R u65 Z450 65)⟩,⟨(R u91 Z1426 91),(R Z6162 u71 71),(R u91 Z1426 91),(R u91 Z1426 91)⟩,⟨Z2471,(R Z6875 u68 68),Z2471,Z2471⟩,⟨Z3274,Z7293,Z3274,Z3274⟩⟩,⟨⟨Z726,Z5032,Z726,Z726⟩,⟨Z1614,Z6394,Z1614,Z1614⟩,⟨(R u101 Z2729 101),(R Z6963 u85 85),(R u101 Z2729 101),(R u101 Z2729 101)⟩,⟨Z3489,(R Z7415 u85 85),Z3489,Z3489⟩⟩,⟨⟨Z935,(R Z5452 u22 22),Z935,Z935⟩,⟨(R u37 Z1971 37),Z6623,(R u37 Z1971 37),(R u37 Z1971 37)⟩,⟨Z2893,(R Z7068 u71 71),Z2893,Z2893⟩,⟨Z3813,Z7545,Z3813,Z3813⟩⟩⟩,⟨⟨⟨(R u98 (R u65 Z70 65) 98),Z4442,Z7722,(R u98 (R u65 Z70 65) 98)⟩,⟨(R u57 (R u27 Z1258 27) 57),(R Z6021 u68 68),(R u57 (R u27 Z1258 27) 57),(R u57 (R u27 Z1258 27) 57)⟩,⟨Z2356,(R Z6792 u68 68),Z2356,Z2356⟩,⟨Z3181,Z7200,Z3181,Z3181⟩⟩,⟨⟨Z565,(R Z4845 u8 8),Z565,Z565⟩,⟨Z1501,Z6202,Z1501,Z1501⟩,⟨Z2541,(R Z6896 u71 71),Z2541,Z2541⟩,⟨Z3299,Z7318,Z3299,Z3299⟩⟩,⟨⟨(R Z775 u71 71),Z5201,(R Z775 u71 71),(R Z775 u71 71)⟩,⟨Z1654,Z6452,Z1654,Z1654⟩,⟨Z2788,Z6987,Z2788,Z2788⟩,⟨Z3563,Z7438,Z3563,Z3563⟩⟩,⟨⟨(R Z1036 u68 68),Z5538,(R Z1036 u68 68),(R Z1036 u68 68)⟩,⟨Z2057,(R (R Z6713 u68 68) u71 71),Z2057,Z2057⟩,⟨(R u121 Z2930 121),(R Z7089 u71 71),(R u121 Z2930 121),(R u121 Z2930 121)⟩,⟨Z3859,(R Z7576 u85 85),Z3859,Z3859⟩⟩⟩,⟨⟨⟨(R u37 (R u1 Z201 1) 37),Z4714,Z7788,(R u37 (R u1 Z201 1) 37)⟩,⟨Z1355,Z6068,Z1355,Z1355⟩,⟨Z2417,(R (R Z6815 u68 68) u85 85),Z2417,Z2417⟩,⟨Z3205,(R Z7225 u85 85),Z3205,Z3205⟩⟩,⟨⟨(R u14 Z628 14),(R Z4901 u8 8),(R u14 Z628 14),(R u14 Z628 14)⟩,⟨Z1537,Z6270,Z1537,Z1537⟩,⟨(R u98 Z2586 98),(R Z6919 u85 85),(R u98 Z2586 98),(R u98 Z2586 98)⟩,⟨Z3315,Z7345,Z3315,Z3315⟩⟩,⟨⟨Z812,Z5340,Z812,Z812⟩,⟨Z1811,Z6503,Z1811,Z1811⟩,⟨Z2834,Z7024,Z2834,Z2834⟩,⟨Z3615,Z7476,Z3615,Z3615⟩⟩,⟨⟨(R Z1142 u85 85),Z5851,(R Z1142 u85 85),(R Z1142 u85 85)⟩,⟨(R u98 Z2152 98),(R (R Z6732 u68 68) u71 71),(R u98 Z2152 98),(R u98 Z2152 98)⟩,⟨(R u57 Z2951 57),(R Z7115 u71 71),(R u57 Z2951 57),(R u57 Z2951 57)⟩,⟨Z3890,(R Z7609 u85 85),Z3890,Z3890⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),(R Z4062 u22 22),Z7659,(R u1 Z10 1)⟩,⟨(R (R Z1195 u71 71) u85 85),(R Z5972 u68 68),(R (R Z1195 u71 71) u85 85),(R (R Z1195 u71 71) u85 85)⟩,⟨(R u44 (R u36 Z2232 36) 44),(R Z6756 u68 68),(R u44 (R u36 Z2232 36) 44),(R u44 (R u36 Z2232 36) 44)⟩,⟨(R u121 (R u91 Z3041 91) 121),(R Z7151 u71 71),(R u121 (R u91 Z3041 91) 121),(R u121 (R u91 Z3041 91) 121)⟩⟩,⟨⟨Z399,(R Z4750 u8 8),Z7847,Z399⟩,⟨(R u91 Z1393 91),(R Z6126 u71 71),(R u91 Z1393 91),(R u91 Z1393 91)⟩,⟨(R u44 Z2448 44),(R Z6853 u68 68),(R u44 Z2448 44),(R u44 Z2448 44)⟩,⟨Z3262,Z7264,Z3262,Z3262⟩⟩,⟨⟨(R u14 Z683 14),(R Z4965 u22 22),(R u14 Z683 14),(R u14 Z683 14)⟩,⟨(R u27 Z1572 27),Z6366,(R u27 Z1572 27),(R u27 Z1572 27)⟩,⟨(R u116 Z2688 116),(R Z6946 u85 85),(R u116 Z2688 116),(R u116 Z2688 116)⟩,⟨Z3384,Z7399,Z3384,Z3384⟩⟩,⟨⟨(R Z906 u22 22),Z5415,(R Z906 u22 22),(R Z906 u22 22)⟩,⟨(R u101 Z1897 101),Z6596,(R u101 Z1897 101),(R u101 Z1897 101)⟩,⟨Z2873,(R Z7051 u71 71),Z2873,Z2873⟩,⟨Z3750,Z7517,Z3750,Z3750⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u97 97),Z4261,Z7700,(R (R u65 Z34 65) u97 97)⟩,⟨Z1237,(R Z5998 u68 68),Z1237,Z1237⟩,⟨(R u101 Z2313 101),(R Z6777 u68 68),(R u101 Z2313 101),(R u101 Z2313 101)⟩,⟨(R u121 Z3144 121),Z7182,(R u121 Z3144 121),(R u121 Z3144 121)⟩⟩,⟨⟨Z501,(R (R Z4809 u8 8) u22 22),Z501,Z501⟩,⟨Z1447,Z6170,Z1447,Z1447⟩,⟨Z2481,(R Z6882 u68 68),Z2481,Z2481⟩,⟨Z3279,Z7298,Z3279,Z3279⟩⟩,⟨⟨Z739,Z5036,Z739,Z739⟩,⟨Z1626,(R Z6406 u85 85),Z1626,Z1626⟩,⟨(R u101 Z2740 101),(R Z6970 u85 85),(R u101 Z2740 101),(R u101 Z2740 101)⟩,⟨Z3512,(R Z7421 u85 85),Z3512,Z3512⟩⟩,⟨⟨(R u91 Z971 91),(R Z5477 u22 22),(R u91 Z971 91),(R u91 Z971 91)⟩,⟨(R u101 Z1985 101),Z6662,(R u101 Z1985 101),(R u101 Z1985 101)⟩,⟨(R u116 Z2897 116),(R Z7073 u71 71),(R u116 Z2897 116),(R u116 Z2897 116)⟩,⟨Z3818,Z7556,Z3818,Z3818⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z4539,Z7730,(R u1 Z90 1)⟩,⟨(R u121 (R u91 Z1284 91) 121),(R Z6030 u71 71),(R u121 (R u91 Z1284 91) 121),(R u121 (R u91 Z1284 91) 121)⟩,⟨(R (R Z2379 u78 78) u102 102),(R Z6798 u68 68),(R (R Z2379 u78 78) u102 102),(R (R Z2379 u78 78) u102 102)⟩,⟨Z3192,Z7206,Z3192,Z3192⟩⟩,⟨⟨(R u44 Z578 44),(R Z4857 u8 8),(R u44 Z578 44),(R u44 Z578 44)⟩,⟨Z1507,Z6225,Z1507,Z1507⟩,⟨(R (R Z2567 u34 34) u52 52),Z6901,(R (R Z2567 u34 34) u52 52),(R (R Z2567 u34 34) u52 52)⟩,⟨Z3303,(R Z7326 u85 85),Z3303,Z3303⟩⟩,⟨⟨(R u14 Z780 14),Z5287,(R u14 Z780 14),(R u14 Z780 14)⟩,⟨(R u37 (R u1 Z1672 1) 37),Z6470,(R u37 (R u1 Z1672 1) 37),(R u37 (R u1 Z1672 1) 37)⟩,⟨(R Z2800 u102 102),Z7001,(R Z2800 u102 102),(R Z2800 u102 102)⟩,⟨Z3570,Z7443,Z3570,Z3570⟩⟩,⟨⟨(R Z1067 u22 22),Z5689,(R Z1067 u22 22),(R Z1067 u22 22)⟩,⟨(R Z2061 u102 102),(R Z6717 u68 68),(R Z2061 u102 102),(R Z2061 u102 102)⟩,⟨(R u121 Z2935 121),(R Z7094 u71 71),(R u121 Z2935 121),(R u121 Z2935 121)⟩,⟨Z3866,(R Z7582 u85 85),Z3866,Z3866⟩⟩⟩,⟨⟨⟨(R u101 (R u65 Z227 65) 101),Z4722,Z7795,(R u101 (R u65 Z227 65) 101)⟩,⟨(R u27 Z1363 27),Z6082,(R u27 Z1363 27),(R u27 Z1363 27)⟩,⟨Z2429,(R Z6821 u68 68),Z2429,Z2429⟩,⟨Z3209,Z7230,Z3209,Z3209⟩⟩,⟨⟨(R Z665 u78 78),Z4923,(R Z665 u78 78),(R Z665 u78 78)⟩,⟨(R Z1547 u78 78),(R Z6298 u85 85),(R Z1547 u78 78),(R Z1547 u78 78)⟩,⟨(R u116 Z2621 116),Z6924,(R u116 Z2621 116),(R u116 Z2621 116)⟩,⟨Z3321,Z7351,Z3321,Z3321⟩⟩,⟨⟨Z823,Z5350,Z823,Z823⟩,⟨(R (R Z1815 u97 97) u100 100),Z6514,(R (R Z1815 u97 97) u100 100),(R (R Z1815 u97 97) u100 100)⟩,⟨Z2842,Z7029,Z2842,Z2842⟩,⟨Z3644,Z7486,Z3644,Z3644⟩⟩,⟨⟨(R Z1146 u85 85),Z5872,(R Z1146 u85 85),(R Z1146 u85 85)⟩,⟨(R u98 Z2163 98),(R (R Z6736 u68 68) u71 71),(R u98 Z2163 98),(R u98 Z2163 98)⟩,⟨(R u121 Z2973 121),(R Z7120 u71 71),(R u121 Z2973 121),(R u121 Z2973 121)⟩,⟨(R Z3986 u8 8),(R Z7620 u85 85),(R Z3986 u8 8),(R Z3986 u8 8)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z4107,Z7665,(R u1 Z17 1)⟩,⟨(R Z1199 u71 71),(R (R Z5978 u68 68) u85 85),(R Z1199 u71 71),(R Z1199 u71 71)⟩,⟨(R u44 (R u36 Z2238 36) 44),(R Z6762 u68 68),(R u44 (R u36 Z2238 36) 44),(R u44 (R u36 Z2238 36) 44)⟩,⟨(R Z3101 u108 108),(R Z7162 u71 71),(R Z3101 u108 108),(R Z3101 u108 108)⟩⟩,⟨⟨(R Z403 u71 71),(R Z4777 u8 8),(R Z403 u71 71),(R Z403 u71 71)⟩,⟨(R u27 Z1399 27),(R Z6138 u71 71),(R u27 Z1399 27),(R u27 Z1399 27)⟩,⟨(R u44 Z2453 44),(R Z6858 u68 68),(R u44 Z2453 44),(R u44 Z2453 44)⟩,⟨Z3266,Z7270,Z3266,Z3266⟩⟩,⟨⟨(R u14 Z687 14),Z4978,(R u14 Z687 14),(R u14 Z687 14)⟩,⟨(R u91 Z1586 91),Z6372,(R u91 Z1586 91),(R u91 Z1586 91)⟩,⟨(R u116 (R Z2696 u100 100) 116),Z6951,(R u116 (R Z2696 u100 100) 116),(R u116 (R Z2696 u100 100) 116)⟩,⟨Z3390,Z7405,Z3390,Z3390⟩⟩,⟨⟨Z920,(R Z5424 u22 22),Z920,Z920⟩,⟨(R (R u101 (R Z1904 u97 97) 101) u102 102),Z6606,(R (R u101 (R Z1904 u97 97) 101) u102 102),(R (R u101 (R Z1904 u97 97) 101) u102 102)⟩,⟨(R Z2884 u52 52),(R (R Z7055 u71 71) u85 85),(R Z2884 u52 52),(R Z2884 u52 52)⟩,⟨Z3757,Z7533,Z3757,Z3757⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4301,Z7706,(R u1 Z38 1)⟩,⟨Z1243,(R Z6006 u68 68),Z1243,Z1243⟩,⟨(R u101 Z2322 101),(R Z6781 u68 68),(R u101 Z2322 101),(R u101 Z2322 101)⟩,⟨Z3158,(R Z7189 u85 85),Z3158,Z3158⟩⟩,⟨⟨(R u91 Z541 91),(R Z4815 u8 8),(R u91 Z541 91),(R u91 Z541 91)⟩,⟨Z1472,Z6179,Z1472,Z1472⟩,⟨(R Z2486 u108 108),(R Z6886 u71 71),(R Z2486 u108 108),(R Z2486 u108 108)⟩,⟨Z3285,Z7305,Z3285,Z3285⟩⟩,⟨⟨Z754,Z5041,Z754,Z754⟩,⟨Z1631,(R Z6426 u85 85),Z1631,Z1631⟩,⟨(R Z2774 u38 38),Z6976,(R Z2774 u38 38),(R Z2774 u38 38)⟩,⟨Z3522,Z7426,Z3522,Z3522⟩⟩,⟨⟨Z1001,(R Z5491 u22 22),Z1001,Z1001⟩,⟨(R u101 Z1996 101),Z6680,(R u101 Z1996 101),(R u101 Z1996 101)⟩,⟨Z2901,(R Z7079 u71 71),Z2901,Z2901⟩,⟨Z3824,Z7564,Z3824,Z3824⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z4594,Z7771,(R u1 Z100 1)⟩,⟨Z1307,Z6042,Z1307,Z1307⟩,⟨Z2398,(R Z6804 u68 68),Z2398,Z2398⟩,⟨Z3197,Z7213,Z3197,Z3197⟩⟩,⟨⟨Z603,(R Z4873 u8 8),Z603,Z603⟩,⟨(R u14 Z1516 14),Z6236,(R u14 Z1516 14),(R u14 Z1516 14)⟩,⟨(R u98 Z2573 98),Z6906,(R u98 Z2573 98),(R u98 Z2573 98)⟩,⟨Z3307,Z7332,Z3307,Z3307⟩⟩,⟨⟨(R u14 Z789 14),(R Z5316 u22 22),(R u14 Z789 14),(R u14 Z789 14)⟩,⟨(R (R (R u98 (R Z1759 u97 97) 98) u100 100) u102 102),Z6486,(R (R (R u98 (R Z1759 u97 97) 98) u100 100) u102 102),(R (R (R u98 (R Z1759 u97 97) 98) u100 100) u102 102)⟩,⟨(R Z2805 u102 102),Z7007,(R Z2805 u102 102),(R Z2805 u102 102)⟩,⟨Z3589,Z7458,Z3589,Z3589⟩⟩,⟨⟨Z1134,Z5750,Z1134,Z1134⟩,⟨(R u121 Z2100 121),(R Z6722 u68 68),(R u121 Z2100 121),(R u121 Z2100 121)⟩,⟨(R u121 Z2941 121),(R (R Z7101 u71 71) u85 85),(R u121 Z2941 121),(R u121 Z2941 121)⟩,⟨Z3875,(R Z7587 u85 85),Z3875,Z3875⟩⟩⟩,⟨⟨⟨(R (R Z295 u78 78) u102 102),(R Z4735 u8 8),Z7807,(R (R Z295 u78 78) u102 102)⟩,⟨(R u91 Z1380 91),Z6096,(R u91 Z1380 91),(R u91 Z1380 91)⟩,⟨Z2435,(R Z6827 u68 68),Z2435,Z2435⟩,⟨Z3233,Z7239,Z3233,Z3233⟩⟩,⟨⟨Z670,(R Z4937 u22 22),Z670,Z670⟩,⟨(R Z1551 u78 78),Z6318,(R Z1551 u78 78),(R Z1551 u78 78)⟩,⟨(R u116 Z2630 116),Z6930,(R u116 Z2630 116),(R u116 Z2630 116)⟩,⟨Z3339,Z7367,Z3339,Z3339⟩⟩,⟨⟨Z828,Z5355,Z828,Z828⟩,⟨(R u44 (R u36 Z1827 36) 44),Z6526,(R u44 (R u36 Z1827 36) 44),(R u44 (R u36 Z1827 36) 44)⟩,⟨Z2854,Z7036,Z2854,Z2854⟩,⟨Z3666,(R Z7493 u85 85),Z3666,Z3666⟩⟩,⟨⟨Z1151,(R Z5956 u68 68),Z1151,Z1151⟩,⟨(R u44 Z2177 44),(R (R Z6742 u68 68) u71 71),(R u44 Z2177 44),(R u44 Z2177 44)⟩,⟨(R u121 Z2977 121),(R Z7126 u71 71),(R u121 Z2977 121),(R u121 Z2977 121)⟩,⟨(R Z4002 u8 8),(R Z7630 u85 85),(R Z4002 u8 8),(R Z4002 u8 8)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4206,Z7677,(R u65 Z21 65)⟩,⟨Z1208,(R Z5983 u68 68),Z1208,Z1208⟩,⟨Z2276,(R (R Z6766 u68 68) u85 85),Z2276,Z2276⟩,⟨(R u57 Z3117 57),(R Z7170 u71 71),(R u57 Z3117 57),(R u57 Z3117 57)⟩⟩,⟨⟨(R u1 Z411 1),(R (R Z4784 u8 8) u22 22),(R u1 Z411 1),(R u1 Z411 1)⟩,⟨(R u91 Z1421 91),(R Z6148 u71 71),(R u91 Z1421 91),(R u91 Z1421 91)⟩,⟨Z2464,(R Z6869 u68 68),Z2464,Z2464⟩,⟨Z3270,Z7284,Z3270,Z3270⟩⟩,⟨⟨(R u14 Z691 14),Z5008,(R u14 Z691 14),(R u14 Z691 14)⟩,⟨(R u91 Z1596 91),Z6380,(R u91 Z1596 91),(R u91 Z1596 91)⟩,⟨Z2700,Z6957,Z2700,Z2700⟩,⟨Z3456,Z7410,Z3456,Z3456⟩⟩,⟨⟨Z931,(R Z5431 u22 22),Z931,Z931⟩,⟨(R u37 Z1961 37),Z6618,(R u37 Z1961 37),(R u37 Z1961 37)⟩,⟨Z2889,(R Z7062 u71 71),Z2889,Z2889⟩,⟨Z3786,Z7540,Z3786,Z3786⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z4314 u22 22),Z7711,(R u65 Z66 65)⟩,⟨Z1249,(R Z6011 u68 68),Z1249,Z1249⟩,⟨Z2341,(R Z6787 u68 68),Z2341,Z2341⟩,⟨Z3174,Z7194,Z3174,Z3174⟩⟩,⟨⟨(R u91 Z550 91),(R Z4823 u8 8),(R u91 Z550 91),(R u91 Z550 91)⟩,⟨(R Z1495 u85 85),Z6188,(R Z1495 u85 85),(R Z1495 u85 85)⟩,⟨(R u121 Z2519 121),(R Z6890 u71 71),(R u121 Z2519 121),(R u121 Z2519 121)⟩,⟨Z3294,Z7311,Z3294,Z3294⟩⟩,⟨⟨Z766,Z5054,Z766,Z766⟩,⟨Z1648,(R Z6442 u85 85),Z1648,Z1648⟩,⟨(R (R Z2779 u22 22) u38 38),Z6981,(R (R Z2779 u22 22) u38 38),(R (R Z2779 u22 22) u38 38)⟩,⟨Z3546,Z7432,Z3546,Z3546⟩⟩,⟨⟨(R u116 Z1022 116),(R Z5506 u22 22),(R u116 Z1022 116),(R u116 Z1022 116)⟩,⟨(R (R Z2035 u8 8) u38 38),Z6702,(R (R Z2035 u8 8) u38 38),(R (R Z2035 u8 8) u38 38)⟩,⟨Z2905,(R Z7083 u71 71),Z2905,Z2905⟩,⟨Z3833,(R Z7570 u85 85),Z3833,Z3833⟩⟩⟩,⟨⟨⟨(R (R Z139 u68 68) u71 71),Z4662,Z7782,(R (R Z139 u68 68) u71 71)⟩,⟨Z1345,(R Z6052 u85 85),Z1345,Z1345⟩,⟨Z2407,(R (R Z6809 u68 68) u85 85),Z2407,Z2407⟩,⟨Z3201,(R Z7219 u85 85),Z3201,Z3201⟩⟩,⟨⟨(R (R Z616 u68 68) u108 108),(R Z4888 u8 8),(R (R Z616 u68 68) u108 108),(R (R Z616 u68 68) u108 108)⟩,⟨Z1530,Z6246,Z1530,Z1530⟩,⟨(R u116 Z2580 116),Z6914,(R u116 Z2580 116),(R u116 Z2580 116)⟩,⟨Z3311,Z7338,Z3311,Z3311⟩⟩,⟨⟨Z808,Z5329,Z808,Z808⟩,⟨(R (R u98 (R Z1763 u97 97) 98) u102 102),Z6498,(R (R u98 (R Z1763 u97 97) 98) u102 102),(R (R u98 (R Z1763 u97 97) 98) u102 102)⟩,⟨Z2824,Z7013,Z2824,Z2824⟩,⟨Z3596,Z7465,Z3596,Z3596⟩⟩,⟨⟨Z1138,Z5822,Z1138,Z1138⟩,⟨Z2117,(R Z6728 u68 68),Z2117,Z2117⟩,⟨(R u121 Z2945 121),(R Z7109 u71 71),(R u121 Z2945 121),(R u121 Z2945 121)⟩,⟨Z3881,(R Z7602 u85 85),Z3881,Z3881⟩⟩⟩,⟨⟨⟨(R Z321 u8 8),(R Z4742 u8 8),Z7815,(R Z321 u8 8)⟩,⟨(R u91 Z1384 91),(R Z6108 u71 71),(R u91 Z1384 91),(R u91 Z1384 91)⟩,⟨Z2439,(R Z6833 u68 68),Z2439,Z2439⟩,⟨Z3245,Z7245,Z3245,Z3245⟩⟩,⟨⟨(R u14 Z675 14),Z4948,(R u14 Z675 14),(R u14 Z675 14)⟩,⟨(R u27 Z1558 27),Z6341,(R u27 Z1558 27),(R u27 Z1558 27)⟩,⟨(R u116 Z2674 116),Z6935,(R u116 Z2674 116),(R u116 Z2674 116)⟩,⟨Z3353,Z7372,Z3353,Z3353⟩⟩,⟨⟨(R u65 Z859 65),Z5362,(R u65 Z859 65),(R u65 Z859 65)⟩,⟨(R u37 Z1879 37),Z6532,(R u37 Z1879 37),(R u37 Z1879 37)⟩,⟨Z2858,(R (R Z7040 u71 71) u85 85),Z2858,Z2858⟩,⟨Z3690,Z7503,Z3690,Z3690⟩⟩,⟨⟨Z1158,(R Z5962 u68 68),Z1158,Z1158⟩,⟨(R Z2219 u108 108),(R (R Z6747 u68 68) u71 71),(R Z2219 u108 108),(R Z2219 u108 108)⟩,⟨(R u121 Z2981 121),(R Z7140 u71 71),(R u121 Z2981 121),(R u121 Z2981 121)⟩,⟨(R Z4026 u8 8),Z7637,(R Z4026 u8 8),(R Z4026 u8 8)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R Z4038 u8 8),Z7654,(R u1 Z6 1)⟩,⟨Z1167,(R Z5969 u68 68),Z1167,Z1167⟩,⟨(R u44 Z2226 44),(R Z6752 u68 68),(R u44 Z2226 44),(R u44 Z2226 44)⟩,⟨(R u121 (R u91 Z3029 91) 121),(R Z7147 u71 71),(R u121 (R u91 Z3029 91) 121),(R u121 (R u91 Z3029 91) 121)⟩⟩,⟨⟨Z393,(R Z4747 u8 8),Z7836,Z393⟩,⟨(R u91 Z1390 91),(R (R Z6118 u71 71) u85 85),(R u91 Z1390 91),(R u91 Z1390 91)⟩,⟨Z2444,(R Z6848 u68 68),Z2444,Z2444⟩,⟨Z3258,Z7260,Z3258,Z3258⟩⟩,⟨⟨(R u14 Z680 14),(R Z4962 u22 22),(R u14 Z680 14),(R u14 Z680 14)⟩,⟨(R u27 Z1566 27),Z6354,(R u27 Z1566 27),(R u27 Z1566 27)⟩,⟨(R u116 Z2682 116),Z6943,(R u116 Z2682 116),(R u116 Z2682 116)⟩,⟨Z3378,Z7390,Z3378,Z3378⟩⟩,⟨⟨Z898,Z5372,Z898,Z898⟩,⟨(R (R u37 Z1888 37) u38 38),Z6580,(R (R u37 Z1888 37) u38 38),(R (R u37 Z1888 37) u38 38)⟩,⟨Z2867,(R Z7047 u71 71),Z2867,Z2867⟩,⟨Z3746,Z7513,Z3746,Z3746⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z4242,Z7687,(R u65 Z28 65)⟩,⟨(R (R Z1227 u8 8) u22 22),(R Z5995 u68 68),(R (R Z1227 u8 8) u22 22),(R (R Z1227 u8 8) u22 22)⟩,⟨(R u101 Z2307 101),(R Z6773 u68 68),(R u101 Z2307 101),(R u101 Z2307 101)⟩,⟨(R u121 Z3138 121),Z7176,(R u121 Z3138 121),(R u121 Z3138 121)⟩⟩,⟨⟨Z459,(R (R Z4802 u8 8) u22 22),Z459,Z459⟩,⟨(R u91 Z1427 91),(R Z6164 u71 71),(R u91 Z1427 91),(R u91 Z1427 91)⟩,⟨Z2475,(R Z6876 u68 68),Z2475,Z2475⟩,⟨Z3275,(R Z7294 u85 85),Z3275,Z3275⟩⟩,⟨⟨Z728,Z5033,Z728,Z728⟩,⟨Z1620,Z6398,Z1620,Z1620⟩,⟨(R u101 Z2732 101),(R Z6965 u85 85),(R u101 Z2732 101),(R u101 Z2732 101)⟩,⟨Z3491,(R Z7417 u85 85),Z3491,Z3491⟩⟩,⟨⟨(R u27 Z941 27),(R Z5461 u22 22),(R u27 Z941 27),(R u27 Z941 27)⟩,⟨(R u37 Z1972 37),Z6624,(R u37 Z1972 37),(R u37 Z1972 37)⟩,⟨Z2894,(R (R Z7069 u71 71) u85 85),Z2894,Z2894⟩,⟨Z3814,Z7552,Z3814,Z3814⟩⟩⟩,⟨⟨⟨(R u98 (R u65 Z71 65) 98),Z4486,Z7724,(R u98 (R u65 Z71 65) 98)⟩,⟨(R u57 (R u27 Z1267 27) 57),(R Z6022 u68 68),(R u57 (R u27 Z1267 27) 57),(R u57 (R u27 Z1267 27) 57)⟩,⟨Z2367,(R (R Z6793 u68 68) u85 85),Z2367,Z2367⟩,⟨Z3183,(R Z7202 u85 85),Z3183,Z3183⟩⟩,⟨⟨Z567,(R Z4852 u8 8),Z567,Z567⟩,⟨(R u14 Z1503 14),Z6203,(R u14 Z1503 14),(R u14 Z1503 14)⟩,⟨(R (R Z2562 u34 34) u52 52),(R Z6898 u71 71),(R (R Z2562 u34 34) u52 52),(R (R Z2562 u34 34) u52 52)⟩,⟨Z3300,(R Z7320 u85 85),Z3300,Z3300⟩⟩,⟨⟨(R Z776 u71 71),Z5205,(R Z776 u71 71),(R Z776 u71 71)⟩,⟨Z1656,Z6458,Z1656,Z1656⟩,⟨Z2792,Z6989,Z2792,Z2792⟩,⟨Z3564,Z7439,Z3564,Z3564⟩⟩,⟨⟨(R Z1063 u22 22),Z5559,(R Z1063 u22 22),(R Z1063 u22 22)⟩,⟨(R (R Z2058 u100 100) u102 102),(R Z6714 u68 68),(R (R Z2058 u100 100) u102 102),(R (R Z2058 u100 100) u102 102)⟩,⟨(R u121 Z2931 121),(R Z7090 u71 71),(R u121 Z2931 121),(R u121 Z2931 121)⟩,⟨Z3860,(R Z7577 u85 85),Z3860,Z3860⟩⟩⟩,⟨⟨⟨(R u37 (R u1 Z207 1) 37),Z4715,Z7789,(R u37 (R u1 Z207 1) 37)⟩,⟨Z1356,Z6070,Z1356,Z1356⟩,⟨Z2418,(R (R Z6816 u68 68) u85 85),Z2418,Z2418⟩,⟨Z3206,(R Z7226 u85 85),Z3206,Z3206⟩⟩,⟨⟨Z630,(R Z4902 u8 8),Z630,Z630⟩,⟨Z1539,Z6285,Z1539,Z1539⟩,⟨(R u98 Z2587 98),Z6920,(R u98 Z2587 98),(R u98 Z2587 98)⟩,⟨Z3316,Z7347,Z3316,Z3316⟩⟩,⟨⟨Z820,Z5341,Z820,Z820⟩,⟨(R (R Z1812 u97 97) u100 100),Z6504,(R (R Z1812 u97 97) u100 100),(R (R Z1812 u97 97) u100 100)⟩,⟨Z2836,Z7025,Z2836,Z2836⟩,⟨Z3616,Z7477,Z3616,Z3616⟩⟩,⟨⟨(R Z1143 u85 85),Z5869,(R Z1143 u85 85),(R Z1143 u85 85)⟩,⟨(R u98 Z2160 98),(R (R Z6733 u68 68) u71 71),(R u98 Z2160 98),(R u98 Z2160 98)⟩,⟨(R u57 Z2952 57),(R Z7116 u71 71),(R u57 Z2952 57),(R u57 Z2952 57)⟩,⟨(R Z3974 u8 8),(R Z7610 u85 85),(R Z3974 u8 8),(R Z3974 u8 8)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z4067,Z7661,(R u1 Z11 1)⟩,⟨(R Z1196 u85 85),(R Z5973 u68 68),(R Z1196 u85 85),(R Z1196 u85 85)⟩,⟨(R u44 Z2233 44),(R Z6758 u68 68),(R u44 Z2233 44),(R u44 Z2233 44)⟩,⟨(R Z3074 u52 52),(R Z7158 u71 71),(R Z3074 u52 52),(R Z3074 u52 52)⟩⟩,⟨⟨(R (R Z400 u68 68) u71 71),(R Z4770 u8 8),Z7848,(R (R Z400 u68 68) u71 71)⟩,⟨Z1394,(R Z6134 u71 71),Z1394,Z1394⟩,⟨Z2449,(R Z6854 u68 68),Z2449,Z2449⟩,⟨Z3263,Z7266,Z3263,Z3263⟩⟩,⟨⟨(R u14 Z684 14),Z4968,(R u14 Z684 14),(R u14 Z684 14)⟩,⟨(R u91 Z1580 91),Z6369,(R u91 Z1580 91),(R u91 Z1580 91)⟩,⟨(R u116 Z2691 116),Z6947,(R u116 Z2691 116),(R u116 Z2691 116)⟩,⟨Z3385,Z7400,Z3385,Z3385⟩⟩,⟨⟨(R Z908 u22 22),Z5416,(R Z908 u22 22),(R Z908 u22 22)⟩,⟨(R u101 Z1901 101),Z6598,(R u101 Z1901 101),(R u101 Z1901 101)⟩,⟨Z2874,(R Z7052 u71 71),Z2874,Z2874⟩,⟨Z3752,Z7519,Z3752,Z3752⟩⟩⟩,⟨⟨⟨Z35,Z4263,Z7702,Z35⟩,⟨Z1239,(R Z5999 u68 68),Z1239,Z1239⟩,⟨(R u101 Z2316 101),(R Z6778 u68 68),(R u101 Z2316 101),(R u101 Z2316 101)⟩,⟨(R u121 Z3149 121),Z7185,(R u121 Z3149 121),(R u121 Z3149 121)⟩⟩,⟨⟨(R Z506 u78 78),(R (R Z4811 u8 8) u22 22),(R Z506 u78 78),(R Z506 u78 78)⟩,⟨Z1455,Z6174,Z1455,Z1455⟩,⟨(R Z2482 u108 108),(R Z6883 u68 68),(R Z2482 u108 108),(R Z2482 u108 108)⟩,⟨Z3281,Z7299,Z3281,Z3281⟩⟩,⟨⟨Z742,Z5038,Z742,Z742⟩,⟨Z1627,(R Z6414 u85 85),Z1627,Z1627⟩,⟨(R Z2748 u85 85),Z6971,(R Z2748 u85 85),(R Z2748 u85 85)⟩,⟨Z3517,(R Z7422 u85 85),Z3517,Z3517⟩⟩,⟨⟨(R u91 Z980 91),(R Z5481 u22 22),(R u91 Z980 91),(R u91 Z980 91)⟩,⟨(R u101 Z1986 101),Z6665,(R u101 Z1986 101),(R u101 Z1986 101)⟩,⟨(R u116 Z2898 116),(R Z7074 u71 71),(R u116 Z2898 116),(R u116 Z2898 116)⟩,⟨Z3820,Z7558,Z3820,Z3820⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z4542,Z7731,(R u1 Z91 1)⟩,⟨(R u121 (R u91 Z1293 91) 121),Z6034,(R u121 (R u91 Z1293 91) 121),(R u121 (R u91 Z1293 91) 121)⟩,⟨(R (R Z2380 u78 78) u102 102),(R Z6800 u68 68),(R (R Z2380 u78 78) u102 102),(R (R Z2380 u78 78) u102 102)⟩,⟨Z3194,Z7207,Z3194,Z3194⟩⟩,⟨⟨(R u44 Z580 44),(R Z4858 u8 8),(R u44 Z580 44),(R u44 Z580 44)⟩,⟨(R u14 Z1510 14),Z6226,(R u14 Z1510 14),(R u14 Z1510 14)⟩,⟨(R u116 Z2568 116),Z6902,(R u116 Z2568 116),(R u116 Z2568 116)⟩,⟨Z3304,(R Z7329 u85 85),Z3304,Z3304⟩⟩,⟨⟨(R u14 Z781 14),Z5288,(R u14 Z781 14),(R u14 Z781 14)⟩,⟨(R u37 (R u1 Z1677 1) 37),Z6474,(R u37 (R u1 Z1677 1) 37),(R u37 (R u1 Z1677 1) 37)⟩,⟨(R Z2802 u102 102),Z7003,(R Z2802 u102 102),(R Z2802 u102 102)⟩,⟨Z3572,Z7453,Z3572,Z3572⟩⟩,⟨⟨Z1068,Z5747,Z1068,Z1068⟩,⟨(R (R Z2063 u100 100) u102 102),(R (R Z6718 u68 68) u85 85),(R (R Z2063 u100 100) u102 102),(R (R Z2063 u100 100) u102 102)⟩,⟨(R u121 Z2937 121),(R (R Z7096 u71 71) u85 85),(R u121 Z2937 121),(R u121 Z2937 121)⟩,⟨Z3868,(R Z7583 u85 85),Z3868,Z3868⟩⟩⟩,⟨⟨⟨(R u101 (R u65 Z238 65) 101),Z4726,Z7803,(R u101 (R u65 Z238 65) 101)⟩,⟨(R u27 Z1377 27),Z6090,(R u27 Z1377 27),(R u27 Z1377 27)⟩,⟨Z2430,(R Z6823 u68 68),Z2430,Z2430⟩,⟨Z3210,Z7233,Z3210,Z3210⟩⟩,⟨⟨(R Z666 u78 78),Z4930,(R Z666 u78 78),(R Z666 u78 78)⟩,⟨Z1548,Z6302,Z1548,Z1548⟩,⟨(R u116 Z2623 116),Z6926,(R u116 Z2623 116),(R u116 Z2623 116)⟩,⟨Z3325,Z7352,Z3325,Z3325⟩⟩,⟨⟨(R Z824 u78 78),Z5351,(R Z824 u78 78),(R Z824 u78 78)⟩,⟨(R Z1817 u97 97),Z6516,(R Z1817 u97 97),(R Z1817 u97 97)⟩,⟨Z2847,Z7030,Z2847,Z2847⟩,⟨Z3654,Z7487,Z3654,Z3654⟩⟩,⟨⟨Z1147,Z5946,Z1147,Z1147⟩,⟨(R Z2166 u108 108),(R (R Z6737 u68 68) u71 71),(R Z2166 u108 108),(R Z2166 u108 108)⟩,⟨(R u121 Z2974 121),(R Z7122 u71 71),(R u121 Z2974 121),(R u121 Z2974 121)⟩,⟨(R (R Z3990 u8 8) u22 22),(R Z7621 u85 85),(R (R Z3990 u8 8) u22 22),(R (R Z3990 u8 8) u22 22)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z4114,Z7666,(R u1 Z18 1)⟩,⟨(R (R Z1200 u71 71) u85 85),(R (R Z5980 u68 68) u85 85),(R (R Z1200 u71 71) u85 85),(R (R Z1200 u71 71) u85 85)⟩,⟨(R u44 (R u36 Z2240 36) 44),(R Z6763 u68 68),(R u44 (R u36 Z2240 36) 44),(R u44 (R u36 Z2240 36) 44)⟩,⟨Z3105,(R Z7164 u71 71),Z3105,Z3105⟩⟩,⟨⟨(R (R Z404 u68 68) u71 71),(R Z4781 u8 8),(R (R Z404 u68 68) u71 71),(R (R Z404 u68 68) u71 71)⟩,⟨(R u27 Z1400 27),(R Z6139 u71 71),(R u27 Z1400 27),(R u27 Z1400 27)⟩,⟨(R u44 Z2454 44),(R Z6860 u68 68),(R u44 Z2454 44),(R u44 Z2454 44)⟩,⟨Z3267,Z7271,Z3267,Z3267⟩⟩,⟨⟨(R u14 Z688 14),Z4984,(R u14 Z688 14),(R u14 Z688 14)⟩,⟨(R u91 Z1590 91),Z6377,(R u91 Z1590 91),(R u91 Z1590 91)⟩,⟨(R u116 (R Z2697 u100 100) 116),Z6953,(R u116 (R Z2697 u100 100) 116),(R u116 (R Z2697 u100 100) 116)⟩,⟨Z3415,Z7406,Z3415,Z3415⟩⟩,⟨⟨Z924,(R Z5427 u22 22),Z924,Z924⟩,⟨Z1958,Z6607,Z1958,Z1958⟩,⟨(R u116 Z2886 116),(R Z7056 u71 71),(R u116 Z2886 116),(R u116 Z2886 116)⟩,⟨Z3763,Z7534,Z3763,Z3763⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z4303,Z7707,(R u1 Z40 1)⟩,⟨Z1244,(R Z6007 u68 68),Z1244,Z1244⟩,⟨Z2329,(R Z6782 u68 68),Z2329,Z2329⟩,⟨Z3166,Z7190,Z3166,Z3166⟩⟩,⟨⟨(R u91 Z544 91),(R Z4819 u8 8),(R u91 Z544 91),(R u91 Z544 91)⟩,⟨Z1476,Z6180,Z1476,Z1476⟩,⟨(R u57 Z2490 57),(R Z6887 u71 71),(R u57 Z2490 57),(R u57 Z2490 57)⟩,⟨Z3290,(R Z7307 u85 85),Z3290,Z3290⟩⟩,⟨⟨Z757,Z5051,Z757,Z757⟩,⟨Z1642,(R Z6428 u85 85),Z1642,Z1642⟩,⟨(R (R Z2776 u22 22) u38 38),Z6977,(R (R Z2776 u22 22) u38 38),(R (R Z2776 u22 22) u38 38)⟩,⟨Z3524,Z7428,Z3524,Z3524⟩⟩,⟨⟨Z1003,(R Z5493 u22 22),Z1003,Z1003⟩,⟨(R u101 Z1998 101),Z6681,(R u101 Z1998 101),(R u101 Z1998 101)⟩,⟨(R u116 Z2902 116),(R Z7080 u71 71),(R u116 Z2902 116),(R u116 Z2902 116)⟩,⟨Z3825,Z7565,Z3825,Z3825⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z4614,Z7773,(R u1 Z101 1)⟩,⟨Z1324,Z6046,Z1324,Z1324⟩,⟨Z2403,(R Z6805 u68 68),Z2403,Z2403⟩,⟨Z3198,Z7214,Z3198,Z3198⟩⟩,⟨⟨(R (R Z613 u68 68) u108 108),(R Z4885 u8 8),(R (R Z613 u68 68) u108 108),(R (R Z613 u68 68) u108 108)⟩,⟨(R u14 Z1519 14),Z6238,(R u14 Z1519 14),(R u14 Z1519 14)⟩,⟨(R u98 Z2577 98),Z6908,(R u98 Z2577 98),(R u98 Z2577 98)⟩,⟨Z3308,Z7334,Z3308,Z3308⟩⟩,⟨⟨(R u14 Z793 14),(R Z5323 u22 22),(R u14 Z793 14),(R u14 Z793 14)⟩,⟨(R (R (R u98 (R Z1760 u97 97) 98) u100 100) u102 102),Z6488,(R (R (R u98 (R Z1760 u97 97) 98) u100 100) u102 102),(R (R (R u98 (R Z1760 u97 97) 98) u100 100) u102 102)⟩,⟨Z2806,Z7008,Z2806,Z2806⟩,⟨Z3591,Z7459,Z3591,Z3591⟩⟩,⟨⟨Z1135,Z5751,Z1135,Z1135⟩,⟨(R u121 Z2102 121),(R Z6723 u68 68),(R u121 Z2102 121),(R u121 Z2102 121)⟩,⟨(R u121 Z2942 121),(R (R Z7104 u71 71) u85 85),(R u121 Z2942 121),(R u121 Z2942 121)⟩,⟨Z3876,(R Z7597 u85 85),Z3876,Z3876⟩⟩⟩,⟨⟨⟨(R Z296 u102 102),(R (R Z4736 u8 8) u22 22),Z7809,(R Z296 u102 102)⟩,⟨(R u91 Z1381 91),Z6098,(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨(R u44 Z2436 44),(R Z6828 u68 68),(R u44 Z2436 44),(R u44 Z2436 44)⟩,⟨Z3234,Z7240,Z3234,Z3234⟩⟩,⟨⟨(R u14 Z672 14),Z4938,(R u14 Z672 14),(R u14 Z672 14)⟩,⟨(R Z1552 u78 78),Z6320,(R Z1552 u78 78),(R Z1552 u78 78)⟩,⟨Z2632,Z6932,Z2632,Z2632⟩,⟨Z3341,Z7368,Z3341,Z3341⟩⟩,⟨⟨(R Z829 u78 78),Z5356,(R Z829 u78 78),(R Z829 u78 78)⟩,⟨(R u44 (R u36 Z1836 36) 44),Z6529,(R u44 (R u36 Z1836 36) 44),(R u44 (R u36 Z1836 36) 44)⟩,⟨Z2855,(R Z7037 u71 71),Z2855,Z2855⟩,⟨Z3668,(R Z7495 u85 85),Z3668,Z3668⟩⟩,⟨⟨Z1152,(R (R Z5958 u68 68) u71 71),Z1152,Z1152⟩,⟨Z2207,(R (R Z6743 u68 68) u71 71),Z2207,Z2207⟩,⟨(R u121 Z2978 121),(R Z7127 u71 71),(R u121 Z2978 121),(R u121 Z2978 121)⟩,⟨(R Z4006 u8 8),(R Z7632 u85 85),(R Z4006 u8 8),(R Z4006 u8 8)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4210,Z7680,(R u65 Z22 65)⟩,⟨Z1219,(R Z5984 u68 68),Z1219,Z1219⟩,⟨(R u37 Z2278 37),(R Z6767 u68 68),(R u37 Z2278 37),(R u37 Z2278 37)⟩,⟨(R u57 Z3118 57),(R Z7171 u71 71),(R u57 Z3118 57),(R u57 Z3118 57)⟩⟩,⟨⟨(R u65 Z437 65),(R Z4785 u8 8),(R u65 Z437 65),(R u65 Z437 65)⟩,⟨(R u91 Z1422 91),(R Z6150 u71 71),(R u91 Z1422 91),(R u91 Z1422 91)⟩,⟨Z2465,(R Z6871 u68 68),Z2465,Z2465⟩,⟨Z3271,Z7285,Z3271,Z3271⟩⟩,⟨⟨(R u14 Z694 14),Z5011,(R u14 Z694 14),(R u14 Z694 14)⟩,⟨(R u91 Z1597 91),Z6390,(R u91 Z1597 91),(R u91 Z1597 91)⟩,⟨(R u37 Z2703 37),Z6958,(R u37 Z2703 37),(R u37 Z2703 37)⟩,⟨Z3470,(R Z7411 u85 85),Z3470,Z3470⟩⟩,⟨⟨Z932,(R Z5439 u22 22),Z932,Z932⟩,⟨(R u37 Z1962 37),Z6620,(R u37 Z1962 37),(R u37 Z1962 37)⟩,⟨(R u116 Z2890 116),(R Z7065 u71 71),(R u116 Z2890 116),(R u116 Z2890 116)⟩,⟨Z3789,Z7541,Z3789,Z3789⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z4342 u22 22),Z7718,(R u65 Z67 65)⟩,⟨Z1251,(R Z6012 u68 68),Z1251,Z1251⟩,⟨(R u14 Z2345 14),(R Z6788 u68 68),(R u14 Z2345 14),(R u14 Z2345 14)⟩,⟨Z3175,Z7196,Z3175,Z3175⟩⟩,⟨⟨(R u91 Z554 91),(R Z4824 u8 8),(R u91 Z554 91),(R u91 Z554 91)⟩,⟨Z1496,Z6190,Z1496,Z1496⟩,⟨(R u121 Z2525 121),(R Z6892 u71 71),(R u121 Z2525 121),(R u121 Z2525 121)⟩,⟨Z3295,Z7312,Z3295,Z3295⟩⟩,⟨⟨(R Z771 u71 71),Z5055,(R Z771 u71 71),(R Z771 u71 71)⟩,⟨Z1651,(R Z6444 u85 85),Z1651,Z1651⟩,⟨Z2781,Z6983,Z2781,Z2781⟩,⟨Z3547,Z7433,Z3547,Z3547⟩⟩,⟨⟨Z1026,(R Z5507 u22 22),Z1026,Z1026⟩,⟨Z2045,Z6704,Z2045,Z2045⟩,⟨Z2909,(R Z7084 u71 71),Z2909,Z2909⟩,⟨Z3841,(R Z7572 u85 85),Z3841,Z3841⟩⟩⟩,⟨⟨⟨(R u36 Z151 36),Z4666,Z7784,(R u36 Z151 36)⟩,⟨Z1347,Z6054,Z1347,Z1347⟩,⟨Z2409,(R (R Z6810 u68 68) u85 85),Z2409,Z2409⟩,⟨Z3202,(R Z7221 u85 85),Z3202,Z3202⟩⟩,⟨⟨(R (R Z617 u68 68) u108 108),(R Z4898 u8 8),(R (R Z617 u68 68) u108 108),(R (R Z617 u68 68) u108 108)⟩,⟨Z1531,Z6250,Z1531,Z1531⟩,⟨(R u116 (R u98 Z2581 98) 116),Z6915,(R u116 (R u98 Z2581 98) 116),(R u116 (R u98 Z2581 98) 116)⟩,⟨Z3312,Z7341,Z3312,Z3312⟩⟩,⟨⟨Z809,Z5333,Z809,Z809⟩,⟨Z1765,Z6500,Z1765,Z1765⟩,⟨Z2827,Z7014,Z2827,Z2827⟩,⟨Z3602,Z7466,Z3602,Z3602⟩⟩,⟨⟨Z1139,Z5832,Z1139,Z1139⟩,⟨(R u44 Z2130 44),(R Z6729 u68 68),(R u44 Z2130 44),(R u44 Z2130 44)⟩,⟨(R u57 Z2947 57),(R Z7110 u71 71),(R u57 Z2947 57),(R u57 Z2947 57)⟩,⟨Z3882,(R Z7603 u85 85),Z3882,Z3882⟩⟩⟩,⟨⟨⟨(R Z322 u8 8),(R Z4743 u8 8),Z7816,(R Z322 u8 8)⟩,⟨(R u91 Z1385 91),(R Z6110 u71 71),(R u91 Z1385 91),(R u91 Z1385 91)⟩,⟨(R u44 Z2440 44),(R Z6834 u68 68),(R u44 Z2440 44),(R u44 Z2440 44)⟩,⟨Z3246,Z7246,Z3246,Z3246⟩⟩,⟨⟨(R u14 Z676 14),Z4949,(R u14 Z676 14),(R u14 Z676 14)⟩,⟨(R u27 Z1559 27),Z6342,(R u27 Z1559 27),(R u27 Z1559 27)⟩,⟨(R u116 Z2675 116),Z6937,(R u116 Z2675 116),(R u116 Z2675 116)⟩,⟨Z3372,Z7374,Z3372,Z3372⟩⟩,⟨⟨(R u65 Z866 65),Z5364,(R u65 Z866 65),(R u65 Z866 65)⟩,⟨(R u37 Z1880 37),Z6570,(R u37 Z1880 37),(R u37 Z1880 37)⟩,⟨Z2859,(R Z7041 u71 71),Z2859,Z2859⟩,⟨Z3694,Z7504,Z3694,Z3694⟩⟩,⟨⟨Z1161,(R Z5963 u68 68),Z1161,Z1161⟩,⟨(R Z2220 u108 108),(R Z6748 u68 68),(R Z2220 u108 108),(R Z2220 u108 108)⟩,⟨(R u121 Z2982 121),(R Z7142 u71 71),(R u121 Z2982 121),(R u121 Z2982 121)⟩,⟨(R Z4030 u8 8),Z7638,(R Z4030 u8 8),(R Z4030 u8 8)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R Z4042 u8 8),Z7655,(R u1 Z7 1)⟩,⟨Z1181,(R Z5970 u68 68),Z1181,Z1181⟩,⟨(R u44 (R u36 Z2228 36) 44),(R Z6753 u68 68),(R u44 (R u36 Z2228 36) 44),(R u44 (R u36 Z2228 36) 44)⟩,⟨(R u121 (R u91 Z3038 91) 121),(R Z7149 u71 71),(R u121 (R u91 Z3038 91) 121),(R u121 (R u91 Z3038 91) 121)⟩⟩,⟨⟨Z394,(R Z4748 u8 8),Z7840,Z394⟩,⟨(R u91 Z1391 91),(R Z6122 u71 71),(R u91 Z1391 91),(R u91 Z1391 91)⟩,⟨(R u44 Z2446 44),(R Z6850 u68 68),(R u44 Z2446 44),(R u44 Z2446 44)⟩,⟨Z3259,Z7262,Z3259,Z3259⟩⟩,⟨⟨(R u14 Z681 14),(R Z4963 u22 22),(R u14 Z681 14),(R u14 Z681 14)⟩,⟨(R u27 Z1570 27),Z6356,(R u27 Z1570 27),(R u27 Z1570 27)⟩,⟨(R u116 Z2684 116),Z6944,(R u116 Z2684 116),(R u116 Z2684 116)⟩,⟨Z3380,Z7395,Z3380,Z3380⟩⟩,⟨⟨(R Z904 u22 22),Z5400,(R Z904 u22 22),(R Z904 u22 22)⟩,⟨(R u101 Z1895 101),Z6590,(R u101 Z1895 101),(R u101 Z1895 101)⟩,⟨Z2868,(R Z7048 u71 71),Z2868,Z2868⟩,⟨Z3747,Z7514,Z3747,Z3747⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z4246,Z7697,(R u65 Z29 65)⟩,⟨Z1229,(R Z5996 u68 68),Z1229,Z1229⟩,⟨(R u101 Z2310 101),(R Z6774 u68 68),(R u101 Z2310 101),(R u101 Z2310 101)⟩,⟨(R u121 Z3142 121),Z7177,(R u121 Z3142 121),(R u121 Z3142 121)⟩⟩,⟨⟨Z462,(R (R Z4805 u8 8) u22 22),Z462,Z462⟩,⟨(R u91 Z1428 91),(R Z6166 u71 71),(R u91 Z1428 91),(R u91 Z1428 91)⟩,⟨Z2476,(R Z6877 u68 68),Z2476,Z2476⟩,⟨Z3276,Z7295,Z3276,Z3276⟩⟩,⟨⟨Z732,Z5034,Z732,Z732⟩,⟨Z1621,(R Z6402 u85 85),Z1621,Z1621⟩,⟨(R u101 Z2734 101),(R Z6968 u85 85),(R u101 Z2734 101),(R u101 Z2734 101)⟩,⟨Z3495,(R Z7418 u85 85),Z3495,Z3495⟩⟩,⟨⟨(R u27 Z945 27),(R Z5462 u22 22),(R u27 Z945 27),(R u27 Z945 27)⟩,⟨(R u37 Z1973 37),Z6626,(R u37 Z1973 37),(R u37 Z1973 37)⟩,⟨Z2895,(R Z7070 u71 71),Z2895,Z2895⟩,⟨Z3816,Z7554,Z3816,Z3816⟩⟩⟩,⟨⟨⟨Z88,Z4526,Z7725,Z88⟩,⟨(R u57 (R u27 Z1269 27) 57),(R Z6024 u68 68),(R u57 (R u27 Z1269 27) 57),(R u57 (R u27 Z1269 27) 57)⟩,⟨(R Z2376 u102 102),(R Z6794 u68 68),(R Z2376 u102 102),(R Z2376 u102 102)⟩,⟨Z3187,Z7203,Z3187,Z3187⟩⟩,⟨⟨(R u44 Z574 44),(R Z4855 u8 8),(R u44 Z574 44),(R u44 Z574 44)⟩,⟨Z1504,Z6210,Z1504,Z1504⟩,⟨(R (R Z2564 u34 34) u52 52),(R Z6899 u71 71),(R (R Z2564 u34 34) u52 52),(R (R Z2564 u34 34) u52 52)⟩,⟨Z3301,(R Z7323 u85 85),Z3301,Z3301⟩⟩,⟨⟨Z777,Z5228,Z777,Z777⟩,⟨Z1657,Z6462,Z1657,Z1657⟩,⟨Z2794,Z6990,Z2794,Z2794⟩,⟨Z3566,Z7441,Z3566,Z3566⟩⟩,⟨⟨(R Z1065 u22 22),Z5568,(R Z1065 u22 22),(R Z1065 u22 22)⟩,⟨(R (R Z2059 u100 100) u102 102),(R Z6715 u68 68),(R (R Z2059 u100 100) u102 102),(R (R Z2059 u100 100) u102 102)⟩,⟨(R u121 Z2932 121),(R Z7092 u71 71),(R u121 Z2932 121),(R u121 Z2932 121)⟩,⟨Z3861,(R Z7579 u85 85),Z3861,Z3861⟩⟩⟩,⟨⟨⟨(R u37 (R u1 Z212 1) 37),Z4718,Z7790,(R u37 (R u1 Z212 1) 37)⟩,⟨Z1357,Z6072,Z1357,Z1357⟩,⟨Z2420,(R Z6818 u68 68),Z2420,Z2420⟩,⟨Z3207,Z7227,Z3207,Z3207⟩⟩,⟨⟨Z637,(R Z4903 u8 8),Z637,Z637⟩,⟨Z1541,Z6294,Z1541,Z1541⟩,⟨Z2594,Z6921,Z2594,Z2594⟩,⟨Z3317,Z7348,Z3317,Z3317⟩⟩,⟨⟨Z821,Z5345,Z821,Z821⟩,⟨(R (R Z1813 u97 97) u100 100),Z6510,(R (R Z1813 u97 97) u100 100),(R (R Z1813 u97 97) u100 100)⟩,⟨Z2838,Z7026,Z2838,Z2838⟩,⟨Z3620,Z7480,Z3620,Z3620⟩⟩,⟨⟨(R Z1144 u85 85),Z5870,(R Z1144 u85 85),(R Z1144 u85 85)⟩,⟨(R u98 Z2161 98),(R (R Z6734 u68 68) u71 71),(R u98 Z2161 98),(R u98 Z2161 98)⟩,⟨(R u57 Z2953 57),(R Z7117 u71 71),(R u57 Z2953 57),(R u57 Z2953 57)⟩,⟨(R Z3982 u8 8),(R Z7611 u85 85),(R Z3982 u8 8),(R Z3982 u8 8)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z4094,Z7662,(R u1 Z13 1)⟩,⟨(R (R Z1197 u71 71) u85 85),(R Z5974 u68 68),(R (R Z1197 u71 71) u85 85),(R (R Z1197 u71 71) u85 85)⟩,⟨(R u44 (R u36 Z2234 36) 44),(R Z6759 u68 68),(R u44 (R u36 Z2234 36) 44),(R u44 (R u36 Z2234 36) 44)⟩,⟨(R u116 Z3089 116),(R Z7160 u71 71),(R u116 Z3089 116),(R u116 Z3089 116)⟩⟩,⟨⟨(R (R Z401 u68 68) u71 71),(R Z4772 u8 8),(R (R Z401 u68 68) u71 71),(R (R Z401 u68 68) u71 71)⟩,⟨(R u27 Z1395 27),(R Z6136 u71 71),(R u27 Z1395 27),(R u27 Z1395 27)⟩,⟨Z2450,(R Z6855 u68 68),Z2450,Z2450⟩,⟨Z3264,Z7267,Z3264,Z3264⟩⟩,⟨⟨(R u14 Z685 14),Z4972,(R u14 Z685 14),(R u14 Z685 14)⟩,⟨(R u91 Z1584 91),Z6370,(R u91 Z1584 91),(R u91 Z1584 91)⟩,⟨(R u116 (R Z2694 u100 100) 116),Z6948,(R u116 (R Z2694 u100 100) 116),(R u116 (R Z2694 u100 100) 116)⟩,⟨Z3386,Z7402,Z3386,Z3386⟩⟩,⟨⟨(R Z909 u22 22),Z5417,(R Z909 u22 22),(R Z909 u22 22)⟩,⟨(R u101 Z1902 101),Z6600,(R u101 Z1902 101),(R u101 Z1902 101)⟩,⟨Z2875,(R Z7053 u71 71),Z2875,Z2875⟩,⟨Z3754,Z7521,Z3754,Z3754⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z4269,Z7703,(R u1 Z36 1)⟩,⟨Z1241,(R Z6000 u68 68),Z1241,Z1241⟩,⟨(R u101 Z2317 101),(R Z6779 u68 68),(R u101 Z2317 101),(R u101 Z2317 101)⟩,⟨(R u121 Z3150 121),Z7186,(R u121 Z3150 121),(R u121 Z3150 121)⟩⟩,⟨⟨(R Z507 u78 78),(R Z4813 u8 8),(R Z507 u78 78),(R Z507 u78 78)⟩,⟨Z1469,Z6177,Z1469,Z1469⟩,⟨(R Z2483 u108 108),(R Z6884 u71 71),(R Z2483 u108 108),(R Z2483 u108 108)⟩,⟨Z3282,Z7301,Z3282,Z3282⟩⟩,⟨⟨Z751,Z5039,Z751,Z751⟩,⟨Z1628,(R Z6418 u85 85),Z1628,Z1628⟩,⟨Z2753,Z6973,Z2753,Z2753⟩,⟨Z3519,Z7423,Z3519,Z3519⟩⟩,⟨⟨Z989,(R Z5484 u22 22),Z989,Z989⟩,⟨(R u101 Z1987 101),Z6666,(R u101 Z1987 101),(R u101 Z1987 101)⟩,⟨Z2899,(R Z7076 u71 71),Z2899,Z2899⟩,⟨Z3822,Z7559,Z3822,Z3822⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z4546,Z7732,(R u1 Z92 1)⟩,⟨(R u121 (R u91 Z1295 91) 121),Z6038,(R u121 (R u91 Z1295 91) 121),(R u121 (R u91 Z1295 91) 121)⟩,⟨(R (R Z2381 u78 78) u102 102),(R Z6801 u68 68),(R (R Z2381 u78 78) u102 102),(R (R Z2381 u78 78) u102 102)⟩,⟨Z3195,Z7209,Z3195,Z3195⟩⟩,⟨⟨(R u44 Z583 44),(R Z4868 u8 8),(R u44 Z583 44),(R u44 Z583 44)⟩,⟨(R u14 Z1512 14),Z6228,(R u14 Z1512 14),(R u14 Z1512 14)⟩,⟨(R u116 (R u98 Z2570 98) 116),Z6903,(R u116 (R u98 Z2570 98) 116),(R u116 (R u98 Z2570 98) 116)⟩,⟨Z3305,(R Z7330 u85 85),Z3305,Z3305⟩⟩,⟨⟨Z783,Z5291,Z783,Z783⟩,⟨(R u37 (R u1 Z1678 1) 37),Z6482,(R u37 (R u1 Z1678 1) 37),(R u37 (R u1 Z1678 1) 37)⟩,⟨(R Z2803 u102 102),Z7004,(R Z2803 u102 102),(R Z2803 u102 102)⟩,⟨Z3575,Z7455,Z3575,Z3575⟩⟩,⟨⟨Z1132,Z5748,Z1132,Z1132⟩,⟨(R u121 Z2093 121),(R Z6719 u68 68),(R u121 Z2093 121),(R u121 Z2093 121)⟩,⟨(R u121 Z2939 121),(R (R Z7098 u71 71) u85 85),(R u121 Z2939 121),(R u121 Z2939 121)⟩,⟨Z3873,(R Z7585 u85 85),Z3873,Z3873⟩⟩⟩,⟨⟨⟨Z247,Z4730,Z7805,Z247⟩,⟨(R u91 Z1378 91),Z6093,(R u91 Z1378 91),(R u91 Z1378 91)⟩,⟨Z2432,(R Z6824 u68 68),Z2432,Z2432⟩,⟨Z3211,Z7236,Z3211,Z3211⟩⟩,⟨⟨(R Z668 u78 78),Z4933,(R Z668 u78 78),(R Z668 u78 78)⟩,⟨(R Z1549 u78 78),Z6314,(R Z1549 u78 78),(R Z1549 u78 78)⟩,⟨(R u116 Z2626 116),Z6927,(R u116 Z2626 116),(R u116 Z2626 116)⟩,⟨Z3326,Z7362,Z3326,Z3326⟩⟩,⟨⟨(R Z825 u78 78),Z5352,(R Z825 u78 78),(R Z825 u78 78)⟩,⟨(R u44 (R u36 Z1823 36) 44),Z6522,(R u44 (R u36 Z1823 36) 44),(R u44 (R u36 Z1823 36) 44)⟩,⟨Z2852,Z7034,Z2852,Z2852⟩,⟨Z3661,(R Z7489 u85 85),Z3661,Z3661⟩⟩,⟨⟨Z1148,(R Z5953 u68 68),Z1148,Z1148⟩,⟨Z2170,(R (R Z6739 u68 68) u71 71),Z2170,Z2170⟩,⟨(R u121 Z2975 121),(R Z7123 u71 71),(R u121 Z2975 121),(R u121 Z2975 121)⟩,⟨(R Z3994 u8 8),(R Z7622 u85 85),(R Z3994 u8 8),(R Z3994 u8 8)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z4118,Z7675,(R u65 Z19 65)⟩,⟨Z1201,(R Z5981 u68 68),Z1201,Z1201⟩,⟨(R u44 (R u36 Z2241 36) 44),(R Z6764 u68 68),(R u44 (R u36 Z2241 36) 44),(R u44 (R u36 Z2241 36) 44)⟩,⟨(R u57 Z3106 57),(R Z7165 u71 71),(R u57 Z3106 57),(R u57 Z3106 57)⟩⟩,⟨⟨(R Z405 u68 68),(R Z4782 u8 8),(R Z405 u68 68),(R Z405 u68 68)⟩,⟨(R u27 Z1401 27),(R Z6140 u71 71),(R u27 Z1401 27),(R u27 Z1401 27)⟩,⟨Z2455,(R Z6861 u68 68),Z2455,Z2455⟩,⟨Z3268,Z7280,Z3268,Z3268⟩⟩,⟨⟨(R u14 Z689 14),Z4995,(R u14 Z689 14),(R u14 Z689 14)⟩,⟨(R u91 Z1591 91),Z6378,(R u91 Z1591 91),(R u91 Z1591 91)⟩,⟨(R u116 (R Z2698 u100 100) 116),Z6954,(R u116 (R Z2698 u100 100) 116),(R u116 (R Z2698 u100 100) 116)⟩,⟨Z3417,Z7408,Z3417,Z3417⟩⟩,⟨⟨Z927,(R Z5428 u22 22),Z927,Z927⟩,⟨(R u37 Z1959 37),Z6610,(R u37 Z1959 37),(R u37 Z1959 37)⟩,⟨Z2887,(R Z7059 u71 71),Z2887,Z2887⟩,⟨Z3776,Z7536,Z3776,Z3776⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z4305,Z7709,(R u1 Z41 1)⟩,⟨Z1246,(R Z6008 u68 68),Z1246,Z1246⟩,⟨(R u14 Z2333 14),(R Z6784 u68 68),(R u14 Z2333 14),(R u14 Z2333 14)⟩,⟨Z3172,Z7191,Z3172,Z3172⟩⟩,⟨⟨(R u91 Z546 91),(R Z4820 u8 8),(R u91 Z546 91),(R u91 Z546 91)⟩,⟨Z1483,(R Z6182 u85 85),Z1483,Z1483⟩,⟨(R u57 Z2493 57),(R (R Z6888 u71 71) u85 85),(R u57 Z2493 57),(R u57 Z2493 57)⟩,⟨Z3292,Z7308,Z3292,Z3292⟩⟩,⟨⟨Z760,Z5052,Z760,Z760⟩,⟨Z1646,(R Z6438 u85 85),Z1646,Z1646⟩,⟨(R (R Z2777 u22 22) u38 38),Z6979,(R (R Z2777 u22 22) u38 38),(R (R Z2777 u22 22) u38 38)⟩,⟨Z3525,Z7429,Z3525,Z3525⟩⟩,⟨⟨(R Z1011 u52 52),(R Z5503 u22 22),(R Z1011 u52 52),(R Z1011 u52 52)⟩,⟨Z2011,Z6682,Z2011,Z2011⟩,⟨(R u116 Z2903 116),(R Z7081 u71 71),(R u116 Z2903 116),(R u116 Z2903 116)⟩,⟨Z3829,Z7566,Z3829,Z3829⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4642,Z7774,(R u65 Z129 65)⟩,⟨Z1329,Z6048,Z1329,Z1329⟩,⟨Z2404,(R (R Z6806 u68 68) u85 85),Z2404,Z2404⟩,⟨Z3199,(R Z7215 u85 85),Z3199,Z3199⟩⟩,⟨⟨(R Z614 u108 108),(R Z4886 u8 8),(R Z614 u108 108),(R Z614 u108 108)⟩,⟨(R Z1522 u22 22),Z6240,(R Z1522 u22 22),(R Z1522 u22 22)⟩,⟨(R u116 Z2578 116),Z6909,(R u116 Z2578 116),(R u116 Z2578 116)⟩,⟨Z3309,Z7335,Z3309,Z3309⟩⟩,⟨⟨Z796,(R Z5326 u22 22),Z796,Z796⟩,⟨(R (R (R u98 (R Z1761 u97 97) 98) u100 100) u102 102),Z6490,(R (R (R u98 (R Z1761 u97 97) 98) u100 100) u102 102),(R (R (R u98 (R Z1761 u97 97) 98) u100 100) u102 102)⟩,⟨Z2811,Z7010,Z2811,Z2811⟩,⟨Z3593,Z7460,Z3593,Z3593⟩⟩,⟨⟨Z1136,Z5752,Z1136,Z1136⟩,⟨(R u121 Z2106 121),(R Z6725 u68 68),(R u121 Z2106 121),(R u121 Z2106 121)⟩,⟨(R u121 Z2943 121),(R (R Z7105 u71 71) u85 85),(R u121 Z2943 121),(R u121 Z2943 121)⟩,⟨Z3879,(R Z7599 u85 85),Z3879,Z3879⟩⟩⟩,⟨⟨⟨(R (R Z297 u78 78) u102 102),(R Z4737 u8 8),Z7810,(R (R Z297 u78 78) u102 102)⟩,⟨(R u91 Z1382 91),(R Z6102 u71 71),(R u91 Z1382 91),(R u91 Z1382 91)⟩,⟨Z2437,(R Z6830 u68 68),Z2437,Z2437⟩,⟨Z3239,Z7242,Z3239,Z3239⟩⟩,⟨⟨(R u14 Z673 14),Z4945,(R u14 Z673 14),(R u14 Z673 14)⟩,⟨Z1553,Z6326,Z1553,Z1553⟩,⟨Z2639,(R Z6933 u85 85),Z2639,Z2639⟩,⟨Z3351,Z7369,Z3351,Z3351⟩⟩,⟨⟨(R u1 Z836 1),Z5360,(R u1 Z836 1),(R u1 Z836 1)⟩,⟨(R (R u36 (R Z1841 u34 34) 36) u52 52),Z6530,(R (R u36 (R Z1841 u34 34) 36) u52 52),(R (R u36 (R Z1841 u34 34) 36) u52 52)⟩,⟨Z2856,(R Z7038 u71 71),Z2856,Z2856⟩,⟨Z3670,(R Z7496 u85 85),Z3670,Z3670⟩⟩,⟨⟨Z1155,(R (R Z5960 u68 68) u71 71),Z1155,Z1155⟩,⟨Z2214,(R (R Z6745 u68 68) u71 71),Z2214,Z2214⟩,⟨(R u121 Z2979 121),(R Z7137 u71 71),(R u121 Z2979 121),(R u121 Z2979 121)⟩,⟨(R Z4018 u8 8),Z7634,(R Z4018 u8 8),(R Z4018 u8 8)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z4226,Z7681,(R u65 Z24 65)⟩,⟨(R Z1223 u22 22),(R Z5986 u68 68),(R Z1223 u22 22),(R Z1223 u22 22)⟩,⟨(R u37 Z2285 37),(R Z6768 u68 68),(R u37 Z2285 37),(R u37 Z2285 37)⟩,⟨(R u121 Z3132 121),(R Z7172 u71 71),(R u121 Z3132 121),(R u121 Z3132 121)⟩⟩,⟨⟨(R u65 Z441 65),(R Z4792 u8 8),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R u91 Z1423 91),(R Z6151 u71 71),(R u91 Z1423 91),(R u91 Z1423 91)⟩,⟨Z2469,(R Z6872 u68 68),Z2469,Z2469⟩,⟨Z3272,Z7290,Z3272,Z3272⟩⟩,⟨⟨(R u14 Z695 14),Z5028,(R u14 Z695 14),(R u14 Z695 14)⟩,⟨(R u91 Z1598 91),Z6392,(R u91 Z1598 91),(R u91 Z1598 91)⟩,⟨(R u37 Z2710 37),(R Z6959 u85 85),(R u37 Z2710 37),(R u37 Z2710 37)⟩,⟨Z3472,(R Z7412 u85 85),Z3472,Z3472⟩⟩,⟨⟨Z933,(R Z5441 u22 22),Z933,Z933⟩,⟨(R u37 Z1969 37),Z6621,(R u37 Z1969 37),(R u37 Z1969 37)⟩,⟨(R u116 Z2891 116),(R Z7066 u71 71),(R u116 Z2891 116),(R u116 Z2891 116)⟩,⟨Z3810,Z7543,Z3810,Z3810⟩⟩⟩,⟨⟨⟨(R u98 (R u65 Z68 65) 98),(R Z4355 u22 22),Z7720,(R u98 (R u65 Z68 65) 98)⟩,⟨Z1253,(R Z6018 u68 68),Z1253,Z1253⟩,⟨(R u14 Z2348 14),(R Z6790 u68 68),(R u14 Z2348 14),(R u14 Z2348 14)⟩,⟨Z3178,Z7197,Z3178,Z3178⟩⟩,⟨⟨(R u91 Z555 91),(R Z4825 u8 8),(R u91 Z555 91),(R u91 Z555 91)⟩,⟨(R Z1499 u85 85),Z6200,(R Z1499 u85 85),(R Z1499 u85 85)⟩,⟨(R u121 Z2532 121),(R Z6893 u71 71),(R u121 Z2532 121),(R u121 Z2532 121)⟩,⟨Z3296,Z7314,Z3296,Z3296⟩⟩,⟨⟨(R Z772 u71 71),Z5056,(R Z772 u71 71),(R Z772 u71 71)⟩,⟨Z1652,(R Z6446 u85 85),Z1652,Z1652⟩,⟨Z2783,Z6984,Z2783,Z2783⟩,⟨Z3550,Z7435,Z3550,Z3550⟩⟩,⟨⟨(R u116 Z1028 116),(R Z5508 u22 22),(R u116 Z1028 116),(R u116 Z1028 116)⟩,⟨Z2046,Z6706,Z2046,Z2046⟩,⟨(R u57 Z2916 57),(R Z7086 u71 71),(R u57 Z2916 57),(R u57 Z2916 57)⟩,⟨Z3854,(R Z7573 u85 85),Z3854,Z3854⟩⟩⟩,⟨⟨⟨(R u36 Z161 36),Z4670,Z7785,(R u36 Z161 36)⟩,⟨Z1350,Z6058,Z1350,Z1350⟩,⟨Z2414,(R (R Z6812 u68 68) u85 85),Z2414,Z2414⟩,⟨Z3203,(R Z7222 u85 85),Z3203,Z3203⟩⟩,⟨⟨Z618,(R Z4899 u8 8),Z618,Z618⟩,⟨Z1533,Z6262,Z1533,Z1533⟩,⟨(R u116 (R u98 Z2583 98) 116),Z6917,(R u116 (R u98 Z2583 98) 116),(R u116 (R u98 Z2583 98) 116)⟩,⟨Z3313,Z7342,Z3313,Z3313⟩⟩,⟨⟨Z810,Z5338,Z810,Z810⟩,⟨(R u36 Z1773 36),Z6501,(R u36 Z1773 36),(R u36 Z1773 36)⟩,⟨Z2829,Z7015,Z2829,Z2829⟩,⟨Z3613,Z7467,Z3613,Z3613⟩⟩,⟨⟨Z1140,Z5834,Z1140,Z1140⟩,⟨(R u98 Z2148 98),(R Z6730 u68 68),(R u98 Z2148 98),(R u98 Z2148 98)⟩,⟨(R u57 Z2948 57),(R Z7112 u71 71),(R u57 Z2948 57),(R u57 Z2948 57)⟩,⟨Z3883,(R Z7606 u85 85),Z3883,Z3883⟩⟩⟩,⟨⟨⟨(R Z323 u8 8),(R Z4744 u8 8),Z7817,(R Z323 u8 8)⟩,⟨(R u91 Z1387 91),(R Z6111 u71 71),(R u91 Z1387 91),(R u91 Z1387 91)⟩,⟨(R u44 Z2441 44),(R Z6836 u68 68),(R u44 Z2441 44),(R u44 Z2441 44)⟩,⟨Z3247,Z7247,Z3247,Z3247⟩⟩,⟨⟨(R u14 Z677 14),(R Z4952 u22 22),(R u14 Z677 14),(R u14 Z677 14)⟩,⟨(R u27 Z1560 27),Z6344,(R u27 Z1560 27),(R u27 Z1560 27)⟩,⟨(R u116 Z2677 116),Z6938,(R u116 Z2677 116),(R u116 Z2677 116)⟩,⟨Z3373,Z7375,Z3373,Z3373⟩⟩,⟨⟨(R Z878 u85 85),Z5366,(R Z878 u85 85),(R Z878 u85 85)⟩,⟨(R u37 Z1881 37),Z6572,(R u37 Z1881 37),(R u37 Z1881 37)⟩,⟨Z2861,(R Z7042 u71 71),Z2861,Z2861⟩,⟨Z3696,Z7506,Z3696,Z3696⟩⟩,⟨⟨Z1162,(R Z5964 u68 68),Z1162,Z1162⟩,⟨(R Z2221 u108 108),(R Z6749 u68 68),(R Z2221 u108 108),(R Z2221 u108 108)⟩,⟨(R u57 (R u27 Z3003 27) 57),(R Z7143 u71 71),(R u57 (R u27 Z3003 27) 57),(R u57 (R u27 Z3003 27) 57)⟩,⟨(R Z4033 u8 8),Z7640,(R Z4033 u8 8),(R Z4033 u8 8)⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p31849 ok31849)
