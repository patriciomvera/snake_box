import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R1_H3_R1_H4_R1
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
private def s36919 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3547567) (lf 891802890870800420) (lf 57349)) (node (lf 101716705222821) (lf 963880284506996808) (lf 101716705222821) (lf 101716705222821)) (node (lf 1925327) (lf 1112511163147206668) (lf 1925327) (lf 1925327)) (node (lf 16040960235) (lf 1153043558988234760) (lf 16040960235) (lf 16040960235))) (node (node (lf 9740205152083657170950) (lf 3440961) (lf 655402) (lf 9740205152083657170950)) (node (lf 26941189365801) (lf 8265006119719660945432) (lf 26941189365801) (lf 26941189365801)) (node (lf 14832804037) (lf 1112518860668239898) (lf 14832804037) (lf 14832804037)) (node (lf 62129856946225) (lf 9445615748240659480588) (lf 62129856946225) (lf 62129856946225))) (node (node (lf 14429659287) (lf 3285391) (lf 9445804930211334963268) (lf 14429659287)) (node (lf 2023575) (lf 8265096202707324796972) (lf 2023575) (lf 2023575)) (node (lf 14832853147) (lf 1466448) (lf 14832853147) (lf 14832853147)) (node (lf 2040055) (lf 9530114062) (lf 2040055) (lf 2040055))) (node (node (lf 6510092319) (lf 900827139132686376) (lf 6510092319) (lf 6510092319)) (node (lf 12819226783) (lf 9371981927318366765128) (lf 12819226783) (lf 12819226783)) (node (lf 8657838173) (lf 1062930883167813640) (lf 8657838173) (lf 8657838173)) (node (lf 141304358985951) (lf 999880487445594132) (lf 141304358985951) (lf 141304358985951)))) (node (node (node (lf 1138823) (lf 3244303) (lf 8191237164420267802660) (lf 1138823)) (node (lf 59926672416811) (lf 1117009268907638868) (lf 59926672416811) (lf 59926672416811)) (node (lf 6376005711) (lf 999877190588547086) (lf 6376005711) (lf 6376005711)) (node (lf 13429788193594314407980) (lf 7305577262904345001996) (lf 13429788193594314407980) (lf 13429788193594314407980))) (node (node (lf 9961593105863866925062) (lf 3293515) (lf 882802289357127728) (lf 9961593105863866925062)) (node (lf 16174686383) (lf 9371846796239801221150) (lf 16174686383) (lf 16174686383)) (node (lf 14967038163) (lf 1071946878650048548) (lf 14967038163) (lf 14967038163)) (node (lf 1153054011731837104) (lf 8781641047976964751372) (lf 1153054011731837104) (lf 1153054011731837104))) (node (node (lf 1269787) (lf 3449251) (lf 130855172161606) (lf 1269787)) (node (lf 16711622837) (lf 8855464070661142249516) (lf 16711622837) (lf 16711622837)) (node (lf 139103322218715) (lf 1112519964609069148) (lf 139103322218715) (lf 139103322218715)) (node (lf 8389615707) (lf 7231817312605183361044) (lf 8389615707) (lf 8389615707))) (node (node (lf 55528357404707) (lf 1008900880973979692) (lf 55528357404707) (lf 55528357404707)) (node (lf 565315) (lf 9298276029010826690656) (lf 565315) (lf 565315)) (node (lf 15772442787) (lf 90165322481672) (lf 15772442787) (lf 15772442787)) (node (lf 70927023808609) (lf 9445804903823055896596) (lf 70927023808609) (lf 70927023808609)))) (node (node (node (lf 1409392645) (lf 3457321) (lf 1153011673150914596) (lf 1409392645)) (node (lf 11611185293) (lf 1117015865977405536) (lf 11611185293) (lf 11611185293)) (node (lf 1513262256791076936) (lf 98416223453204) (lf 1513262256791076936) (lf 1513262256791076936)) (node (lf 9298240007368015970476) (lf 738667307521572876) (lf 9298240007368015970476) (lf 9298240007368015970476))) (node (node (lf 10134659219) (lf 3424599) (lf 120958090969136) (lf 10134659219)) (node (lf 1466531) (lf 8855301938875533361192) (lf 1466531) (lf 1466531)) (node (lf 14430052505) (lf 11811577904) (lf 14430052505) (lf 14430052505)) (node (lf 2023651) (lf 8781316789903305113614) (lf 2023651) (lf 2023651))) (node (node (lf 6241345549) (lf 3473791) (lf 1153052355081388112) (lf 6241345549)) (node (lf 12953542837) (lf 9298239972726016966702) (lf 12953542837) (lf 12953542837)) (node (lf 69825364451415) (lf 738667307118723080) (lf 69825364451415) (lf 69825364451415)) (node (lf 68727732019293) (lf 882786895388819476) (lf 68727732019293) (lf 68727732019293))) (node (node (lf 125906229436549) (lf 1116999921649516590) (lf 125906229436549) (lf 125906229436549)) (node (lf 7822338331541218279556) (lf 98416222961672) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 134706081079493) (lf 882802288551657480) (lf 134706081079493) (lf 134706081079493)) (node (lf 141304359002361) (lf 7305703371390492999706) (lf 141304359002361) (lf 141304359002361)))) (node (node (node (lf 4764803079) (lf 3391797) (lf 891820483057057834) (lf 4764803079)) (node (lf 61026049810447) (lf 1117024662070427760) (lf 61026049810447) (lf 61026049810447)) (node (lf 1744981) (lf 98416625795098) (lf 1744981) (lf 1744981)) (node (lf 132507192090855) (lf 1062926485121482764) (lf 132507192090855) (lf 132507192090855))) (node (node (lf 99516071190661) (lf 3424613) (lf 13153992772) (lf 99516071190661)) (node (lf 417831) (lf 7822257251347178405932) (lf 417831) (lf 417831)) (node (lf 1117015867253129368) (lf 1153057307447263300) (lf 1117015867253129368) (lf 1117015867253129368)) (node (lf 7852433461) (lf 1062927584633110542) (lf 7852433461) (lf 7852433461))) (node (node (lf 122606218076311) (lf 1116999920173121560) (lf 140753461313646) (lf 122606218076311)) (node (lf 4362592315) (lf 9372026958916594040896) (lf 4362592315) (lf 4362592315)) (node (lf 140202699579551) (lf 891790796242665480) (lf 140202699579551) (lf 140202699579551)) (node (lf 17249050869) (lf 7305793440084505690132) (lf 17249050869) (lf 17249050869))) (node (node (lf 11745419427) (lf 1135014320964337722) (lf 11745419427) (lf 11745419427)) (node (lf 44535120453701) (lf 974856) (lf 44535120453701) (lf 44535120453701)) (node (lf 131407143526599) (lf 13288128520) (lf 131407143526599) (lf 131407143526599)) (node (lf 141303956119745) (lf 990876586591518746) (lf 141303956119745) (lf 141303956119745))))) (node (node (node (node (lf 548869) (lf 3522823) (lf 1062939679261016100) (lf 548869)) (node (lf 101166412513444) (lf 1080973874818842696) (lf 101166412513444) (lf 101166412513444)) (node (lf 1925339) (lf 16577036300) (lf 1925339) (lf 1925339)) (node (lf 16846282987) (lf 1071986461069115400) (lf 16846282987) (lf 16846282987))) (node (node (lf 221195) (lf 3195205) (lf 999920069864292394) (lf 221195)) (node (lf 62125695672361) (lf 9372026936926361485336) (lf 62125695672361) (lf 62125695672361)) (node (lf 14295802005) (lf 1112485875990003748) (lf 14295802005) (lf 14295802005)) (node (lf 70926084186193) (lf 108861046964236) (lf 70926084186193) (lf 70926084186193))) (node (node (lf 14429708439) (lf 3457393) (lf 1071965570347958342) (lf 14429708439)) (node (lf 3825639465) (lf 9298113870836938735660) (lf 3825639465) (lf 3825639465)) (node (lf 14698569883) (lf 135805524607056) (lf 14698569883) (lf 14698569883)) (node (lf 2039929) (lf 8707854072781503954958) (lf 2039929) (lf 2039929))) (node (node (lf 6510092313) (lf 1026927928699289640) (lf 6510092313) (lf 6510092313)) (node (lf 8657575999) (lf 8855446078252865290324) (lf 8657575999) (lf 8657575999)) (node (lf 17248821471) (lf 792718200033984520) (lf 17248821471) (lf 17248821471)) (node (lf 140203773386943) (lf 8191345242015231868948) (lf 140203773386943) (lf 140203773386943)))) (node (node (node (lf 1204363) (lf 3391763) (lf 891802891542118436) (lf 1204363)) (node (lf 26941055082509) (lf 1008923973604081750) (lf 26941055082509) (lf 26941055082509)) (node (lf 7449731143) (lf 806229005626982420) (lf 7449731143) (lf 7449731143)) (node (lf 139104127639781) (lf 81373255860236) (lf 139104127639781) (lf 139104127639781))) (node (node (lf 13892837519) (lf 3244369) (lf 8707746005082144538672) (lf 13892837519)) (node (lf 12953460905) (lf 9298239963929923944478) (lf 12953460905) (lf 12953460905)) (node (lf 14430036119) (lf 120952453488682) (lf 14430036119) (lf 14430036119)) (node (lf 958515) (lf 8781650055176219508748) (lf 958515) (lf 958515))) (node (node (lf 50031738707987) (lf 3187075) (lf 999920069864292432) (lf 50031738707987)) (node (lf 12416524441) (lf 9298194935630231552044) (lf 12416524441) (lf 12416524441)) (node (lf 9298167940976811344076) (lf 16577708126) (lf 9298167940976811344076) (lf 9298167940976811344076)) (node (lf 8523833403) (lf 84672327663636) (lf 8523833403) (lf 8523833403))) (node (node (lf 55528894341157) (lf 1080971124496269356) (lf 55528894341157) (lf 55528894341157)) (node (lf 1630403) (lf 9372063014101892137072) (lf 1630403) (lf 1630403)) (node (lf 59930162520101) (lf 1062939679260966920) (lf 59930162520101) (lf 59930162520101)) (node (lf 70927023611969) (lf 738675006653104154) (lf 70927023611969) (lf 70927023611969)))) (node (node (node (lf 4630683653) (lf 3309867) (lf 9445723847825856102436) (lf 4630683653)) (node (lf 1433647) (lf 1144037459983581280) (lf 1433647) (lf 1433647)) (node (lf 5839167571) (lf 999880487445356564) (lf 5839167571) (lf 5839167571)) (node (lf 62129856929895) (lf 738667310071709708) (lf 62129856929895) (lf 62129856929895))) (node (node (lf 14161207443) (lf 3359067) (lf 8781650074967428808752) (lf 14161207443)) (node (lf 11363716797751741530132) (lf 8855392010868080934952) (lf 11363716797751741530132) (lf 11363716797751741530132)) (node (lf 15101239449) (lf 1112519961656279088) (lf 15101239449) (lf 15101239449)) (node (lf 1859795) (lf 84671925010446) (lf 1859795) (lf 1859795))) (node (node (lf 6241296397) (lf 756688302966505483) (lf 9445732885811436437596) (lf 6241296397)) (node (lf 16980074677) (lf 9371846811632964010042) (lf 16980074677) (lf 16980074677)) (node (lf 105785658228184424664186958) (lf 891789696731021320) (lf 105785658228184424664186958) (lf 105785658228184424664186958)) (node (lf 14020102025499227619420) (lf 999880487445282836) (lf 14020102025499227619420) (lf 14020102025499227619420))) (node (node (lf 8412526037914533249156) (lf 900827139937992756) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 1630279) (lf 12012830728) (lf 1630279) (lf 1630279)) (node (lf 1099008066820260036) (lf 1071953475719790600) (lf 1099008066820260036) (lf 1099008066820260036)) (node (lf 141304358969569) (lf 8781442897289941483546) (lf 141304358969569) (lf 141304358969569)))) (node (node (node (lf 79187223900077411688054791) (lf 3522869) (lf 13153894442) (lf 79187223900077411688054791)) (node (lf 91277957943850287122137102) (lf 1144050657881211000) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 51132995510293) (lf 1112496870435356698) (lf 51132995510293) (lf 51132995510293)) (node (lf 140203773485287) (lf 792710505600253964) (lf 140203773485287) (lf 140203773485287))) (node (node (lf 954862087250813074) (lf 3408231) (lf 8191345268403510935620) (lf 954862087250813074)) (node (lf 1564857) (lf 9150422824656682041388) (lf 1564857) (lf 1564857)) (node (lf 6241869907) (lf 990900777659367494) (lf 6241869907) (lf 6241869907)) (node (lf 16712114357) (lf 7305793436785970806798) (lf 16712114357) (lf 16712114357))) (node (node (lf 122606218043535) (lf 900827138461597726) (lf 122606218043535) (lf 122606218043535)) (node (lf 4228341791) (lf 8265096218100487585864) (lf 4228341791) (lf 4228341791)) (node (lf 9371954918371161129118) (lf 1062927584632881160) (lf 9371954918371161129118) (lf 9371954918371161129118)) (node (lf 139104664527069) (lf 107762072190996) (lf 139104664527069) (lf 139104664527069))) (node (node (lf 15503515783) (lf 963877535526600768) (lf 15503515783) (lf 15503515783)) (node (lf 13490512069) (lf 135805658841096) (lf 13490512069) (lf 13490512069)) (node (lf 1108016365720846502) (lf 122052099571720) (lf 1108016365720846502) (lf 1108016365720846502)) (node (lf 9482770506747171569856) (lf 8191345245313766752282) (lf 9482770506747171569856) (lf 9482770506747171569856))))) (node (node (node (node (lf 286739) (lf 3326217) (lf 8117360116132747804708) (lf 286739)) (node (lf 90067113590792198824411146) (lf 1144024264971190339) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 14832738501) (lf 1071933685114978316) (lf 14832738501) (lf 14832738501)) (node (lf 68726792478821) (lf 7231763265011608305676) (lf 68726792478821) (lf 68726792478821))) (node (node (lf 1269899) (lf 3162439) (lf 1153042459476590634) (lf 1269899)) (node (lf 11216124835161333678124) (lf 8264916051025648255006) (lf 11216124835161333678124) (lf 11216124835161333678124)) (node (lf 134705007206549) (lf 98417297195044) (lf 134705007206549) (lf 134705007206549)) (node (lf 13577380161132323242032) (lf 999876089399083020) (lf 13577380161132323242032) (lf 13577380161132323242032))) (node (node (lf 1677910025) (lf 3424627) (lf 8707854103567829532742) (lf 1677910025)) (node (lf 4362543129) (lf 9150548925446248644652) (lf 4362543129) (lf 4362543129)) (node (lf 68725987057755) (lf 999920075568562268) (lf 68725987057755) (lf 68725987057755)) (node (lf 1693423836756623416) (lf 8781650056275731136526) (lf 1693423836756623416) (lf 1693423836756623416))) (node (node (lf 2886000675) (lf 1080971124227833896) (lf 2886000675) (lf 2886000675)) (node (lf 17248559295) (lf 8855446079352376918102) (lf 17248559295) (lf 17248559295)) (node (lf 6913040483) (lf 999883785980035080) (lf 6913040483) (lf 6913040483)) (node (lf 9445881518900173848766) (lf 9445723839029763080212) (lf 9445881518900173848766) (lf 9445881518900173848766)))) (node (node (node (lf 1597587) (lf 3178789) (lf 8707755005684329529380) (lf 1597587)) (node (lf 11068262641749675245580) (lf 1135024766928781398) (lf 11068262641749675245580) (lf 11068262641749675245580)) (node (lf 7449731087) (lf 98416223141908) (lf 7449731087) (lf 7449731087)) (node (lf 139104396091565) (lf 7231817308207136849932) (lf 139104396091565) (lf 139104396091565))) (node (node (lf 11812323468) (lf 3375445) (lf 108863462883376) (lf 11812323468)) (node (lf 8855301943827497320616) (lf 7379472340983537303592) (lf 8855301943827497320616) (lf 8855301943827497320616)) (node (lf 15101255893) (lf 417834) (lf 15101255893) (lf 15101255893)) (node (lf 811091) (lf 140746884644876) (lf 811091) (lf 811091))) (node (node (lf 981886983952621706) (lf 3416479) (lf 1153042459476590672) (lf 981886983952621706)) (node (lf 1531963) (lf 9298276000423524368428) (lf 1531963) (lf 1531963)) (node (lf 1135028616763703500) (lf 15973376110) (lf 1135028616763703500) (lf 1135028616763703500)) (node (lf 16980599003) (lf 7305649324896429572116) (lf 16980599003) (lf 16980599003))) (node (node (lf 99517145063587) (lf 1144021519279570988) (lf 99517145063587) (lf 99517145063587)) (node (lf 55531042054213) (lf 135802974158899) (lf 55531042054213) (lf 55531042054213)) (node (lf 59930162274341) (lf 108856349114376) (lf 59930162274341) (lf 59930162274341)) (node (lf 70926889525345) (lf 8707601877799440515098) (lf 70926889525345) (lf 70926889525345)))) (node (node (node (lf 13221601413) (lf 3440943) (lf 129753378816036) (lf 13221601413)) (node (lf 61026184060971) (lf 1117018065000661092) (lf 61026184060971) (lf 61026184060971)) (node (lf 6107586579) (lf 16577101844) (lf 6107586579) (lf 6107586579)) (node (lf 69826572574767) (lf 8707601870102859120652) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 46730922074131) (lf 3162463) (lf 8117459212916736180292) (lf 46730922074131)) (node (lf 101716973625493) (lf 9298167911833444024360) (lf 101716973625493) (lf 101716973625493)) (node (lf 16711950537) (lf 999906881429028932) (lf 16711950537) (lf 16711950537)) (node (lf 8121131109) (lf 8191093037137563779086) (lf 8121131109) (lf 8121131109))) (node (node (lf 2080563215) (lf 878297595049787416) (lf 8781713149551467921500) (lf 2080563215)) (node (lf 16980123821) (lf 8265042170506912530496) (lf 16980123821) (lf 16980123821)) (node (lf 105785658223678075989245982) (lf 9395339272) (lf 105785658223678075989245982) (lf 105785658223678075989245982)) (node (lf 141304224768237) (lf 7231916391796985692180) (lf 141304224768237) (lf 141304224768237))) (node (node (lf 2751782947) (lf 1080971125033140276) (lf 2751782947) (lf 2751782947)) (node (lf 98531217785703672605851654) (lf 108863664209928) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 9003074083391570215076) (lf 999906875724562440) (lf 9003074083391570215076) (lf 9003074083391570215076)) (node (lf 141304358772929) (lf 8191237158922709663770) (lf 141304358772929) (lf 141304358772929)))) (node (node (node (lf 13355901063) (lf 3473719) (lf 108857020432426) (lf 13355901063)) (node (lf 131404458762415) (lf 8264852997332330070040) (lf 131404458762415) (lf 131404458762415)) (node (lf 102762974726246480931749908) (lf 990876586591281178) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 9372026984762366017710) (lf 8781442889593360089100) (lf 9372026984762366017710) (lf 9372026984762366017710))) (node (node (lf 1237015) (lf 3539303) (lf 9445723865418042146884) (lf 1237015)) (node (lf 1564851) (lf 7822284272944942678060) (lf 1564851) (lf 1564851)) (node (lf 8255168603) (lf 16577511494) (lf 8255168603) (lf 8255168603)) (node (lf 16443547861) (lf 8707745986390446866446) (lf 16443547861) (lf 16443547861))) (node (node (lf 999903581552459926) (lf 1116999920575774750) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 8523341855) (lf 9371909869724328706120) (lf 8523341855) (lf 8523341855)) (node (lf 53332690051153) (lf 738671705165299720) (lf 53332690051153) (lf 53332690051153)) (node (lf 9445872513900345131228) (lf 891794095449096212) (lf 9445872513900345131228) (lf 9445872513900345131228))) (node (node (lf 26940786663433) (lf 1035935129564659776) (lf 26940786663433) (lf 26940786663433)) (node (lf 12175328519692063621130) (lf 738667308125552652) (lf 12175328519692063621130) (lf 12175328519692063621130)) (node (lf 7449976939) (lf 999920069864292360) (lf 7449976939) (lf 7449976939)) (node (lf 3162371) (lf 8707863086577828479002) (lf 3162371) (lf 3162371))))) (node (node (node (node (lf 1138821) (lf 3293453) (lf 9445525689442251440164) (lf 1138821)) (node (lf 90068884532267569981440010) (lf 1008922877850550356) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 14832738445) (lf 98415820488718) (lf 14832738445) (lf 14832738445)) (node (lf 68727060930605) (lf 5682263784414951669772) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 13758734477) (lf 3162443) (lf 15838576682) (lf 13758734477)) (node (lf 106114751783081) (lf 9371720695450234617886) (lf 106114751783081) (lf 106114751783081)) (node (lf 52232641470535) (lf 12013830180) (lf 52232641470535) (lf 52232641470535)) (node (lf 141303419363505) (lf 1152998479011381260) (lf 141303419363505) (lf 141303419363505))) (node (node (lf 10330428896601853558792) (lf 3252619) (lf 8707863110767084290118) (lf 10330428896601853558792)) (node (lf 8120639513) (lf 8855446056262632734764) (lf 8120639513) (lf 8120639513)) (node (lf 8389402717) (lf 16577691740) (lf 8389402717) (lf 8389402717)) (node (lf 1153058410315284664) (lf 140747018862606) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 15235080355) (lf 878300894926897196) (lf 15235080355) (lf 15235080355)) (node (lf 17248559281) (lf 8855473106447699329120) (lf 17248559281) (lf 17248559281)) (node (lf 15772459235) (lf 1153006175592333320) (lf 15772459235) (lf 15772459235)) (node (lf 70927023841393) (lf 129752305074196) (lf 70927023841393) (lf 70927023841393)))) (node (node (node (lf 872488965) (lf 3326245) (lf 999889283538616356) (lf 872488965)) (node (lf 130304007577765) (lf 1080987065200279648) (lf 130304007577765) (lf 130304007577765)) (node (lf 16040845519) (lf 882803943187972116) (lf 16040845519) (lf 16040845519)) (node (lf 130307497500845) (lf 84671790792716) (lf 130307497500845) (lf 130307497500845))) (node (node (lf 1204243) (lf 3490133) (lf 999895880608383024) (lf 1204243)) (node (lf 417827) (lf 8855211866882985787432) (lf 417827) (lf 417827)) (node (lf 15101255881) (lf 1112496871911751728) (lf 15101255881) (lf 15101255881)) (node (lf 2056437) (lf 666610815545278478) (lf 2056437) (lf 2056437))) (node (node (lf 221197) (lf 3359103) (lf 15972810832) (lf 221197)) (node (lf 12819325083) (lf 9371846805035894243374) (lf 12819325083) (lf 12819325083)) (node (lf 53332690034719) (lf 1153057310265835630) (lf 53332690034719) (lf 53332690034719)) (node (lf 17114816699) (lf 90169885884436) (lf 17114816699) (lf 17114816699))) (node (node (lf 125905692598437) (lf 1008913530592428078) (lf 125905692598437) (lf 125905692598437)) (node (lf 11953940565910645915652) (lf 135805658841139) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 13134604253569890156580) (lf 344072) (lf 13134604253569890156580) (lf 13134604253569890156580)) (node (lf 70926621089857) (lf 990876586591207450) (lf 70926621089857) (lf 70926621089857)))) (node (node (node (lf 882795696851353733) (lf 3244337) (lf 882802288551657514) (lf 882795696851353733)) (node (lf 25841409253391) (lf 1117019164512288870) (lf 25841409253391) (lf 25841409253391)) (node (lf 14698602707) (lf 1112518860265586708) (lf 14698602707) (lf 14698602707)) (node (lf 110620845065368920025317422) (lf 891789696731267084) (lf 110620845065368920025317422) (lf 110620845065368920025317422))) (node (node (lf 5704458261) (lf 3342687) (lf 8781541999571487998020) (lf 5704458261)) (node (lf 16443154597) (lf 8264925065921484406828) (lf 16443154597) (lf 16443154597)) (node (lf 1117015867253227720) (lf 16577495108) (lf 1117015867253227720) (lf 1117015867253227720)) (node (lf 8389566549) (lf 891790796242894862) (lf 8389566549) (lf 8389566549))) (node (node (lf 52228882915343) (lf 954870333587488792) (lf 140752387571806) (lf 52228882915343)) (node (lf 138551351525556) (lf 9298167925027583557696) (lf 138551351525556) (lf 138551351525556)) (node (lf 123710025097375) (lf 693632409685573640) (lf 123710025097375) (lf 123710025097375)) (node (lf 16980599021) (lf 8191147083631627206676) (lf 16980599021) (lf 16980599021))) (node (node (lf 11342766243) (lf 878307492936286266) (lf 11342766243) (lf 11342766243)) (node (lf 8486430125394151096454) (lf 120954265763848) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 61029808136231) (lf 1153029265336860680) (lf 61029808136231) (lf 61029808136231)) (node (lf 141304224686305) (lf 891797393983979546) (lf 141304224686305) (lf 141304224686305)))) (node (node (node (lf 40134926082057) (lf 3391803) (lf 1062958370958917674) (lf 40134926082057)) (node (lf 1071961176731410598) (lf 8855193843688383250456) (lf 1071961176731410598) (lf 1071961176731410598)) (node (lf 14295916693) (lf 10335182874) (lf 14295916693) (lf 14295916693)) (node (lf 9372022478413690945710) (lf 8191237151226128269324) (lf 9372022478413690945710) (lf 9372022478413690945710))) (node (node (lf 5838725143) (lf 3309933) (lf 129755526299716) (lf 5838725143)) (node (lf 1564823) (lf 9150485875051465343020) (lf 1564823) (lf 1564823)) (node (lf 104576584825608357357961242) (lf 1153057307581481030) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 991351) (lf 108861181181966) (lf 991351) (lf 991351))) (node (node (lf 532511) (lf 878297596123529256) (lf 532511) (lf 532511)) (node (lf 17114341567) (lf 9298167929425630068808) (lf 17114341567) (lf 17114341567)) (node (lf 6510338129) (lf 81369229328392) (lf 6510338129) (lf 6510338129)) (node (lf 69826438225983) (lf 8707754996888236507156) (lf 69826438225983) (lf 69826438225983))) (node (node (lf 10920724719606218145828) (lf 1116999922857476160) (lf 10920724719606218145828) (lf 10920724719606218145828)) (node (lf 1925325) (lf 891789700019830796) (lf 1925325) (lf 1925325)) (node (lf 8255299691) (lf 1153042459476590600) (lf 8255299691) (lf 8255299691)) (node (lf 3293443) (lf 140747824168986) (lf 3293443) (lf 3293443)))))) (node (node (node (node (node (lf 90117) (lf 3358983) (lf 90165322530852) (lf 90117)) (node (lf 828759099802173604) (lf 1008916280780783688) (lf 828759099802173604) (lf 828759099802173604)) (node (lf 1695883) (lf 9395658764) (lf 1695883) (lf 1695883)) (node (lf 15906726115) (lf 15838576648) (lf 15906726115) (lf 15906726115))) (node (node (lf 9740205152083657170948) (lf 3522881) (lf 129749620490282) (lf 9740205152083657170948)) (node (lf 62125695688745) (lf 9371846792941266337816) (lf 62125695688745) (lf 62125695688745)) (node (lf 16443482325) (lf 1071941381091909658) (lf 16443482325) (lf 16443482325)) (node (lf 70926084202577) (lf 891789697402585100) (lf 70926084202577) (lf 70926084202577))) (node (node (lf 10671546515) (lf 3309935) (lf 999907975236288582) (lf 10671546515)) (node (lf 9076653869361316282518) (lf 8412670155297269645356) (lf 9076653869361316282518) (lf 9076653869361316282518)) (node (lf 14967070931) (lf 974928) (lf 14967070931) (lf 14967070931)) (node (lf 2089207) (lf 1152999578523009038) (lf 2089207) (lf 2089207))) (node (node (lf 532505) (lf 954870334661230632) (lf 532505) (lf 532505)) (node (lf 17114325167) (lf 9372026963314640552008) (lf 17114325167) (lf 17114325167)) (node (lf 8657838161) (lf 1071938082556772360) (lf 8657838161) (lf 8657838161)) (node (lf 141304358887647) (lf 9932767252) (lf 141304358887647) (lf 141304358887647)))) (node (node (node (lf 1204359) (lf 3260687) (lf 107763145932836) (lf 1204359)) (node (lf 24741897609229) (lf 1135023663659057236) (lf 24741897609229) (lf 24741897609229)) (node (lf 7449747535) (lf 9529876494) (lf 7449747535) (lf 7449747535)) (node (lf 13429788191944845590572) (lf 666609716033650700) (lf 13429788191944845590572) (lf 13429788191944845590572))) (node (node (lf 9961593105864873598986) (lf 3342667) (lf 8117450194722365145136) (lf 9961593105864873598986)) (node (lf 12953460909) (lf 8855446048566051340318) (lf 12953460909) (lf 12953460909)) (node (lf 14430134471) (lf 108856349188138) (lf 14430134471) (lf 14430134471)) (node (lf 140753663541424) (lf 9445723834631716569100) (lf 140753663541424) (lf 140753663541424))) (node (node (lf 3959676955) (lf 3473785) (lf 140750776959046) (lf 3959676955)) (node (lf 12953526441) (lf 9150611975841031946284) (lf 12953526441) (lf 12953526441)) (node (lf 123709890928845) (lf 1153042459476590643) (lf 123709890928845) (lf 123709890928845)) (node (lf 8389615675) (lf 7305604288900155785236) (lf 8389615675) (lf 8389615675))) (node (node (lf 29140078370853) (lf 1008913530458210348) (lf 29140078370853) (lf 29140078370853)) (node (lf 581699) (lf 9372063005305799114848) (lf 581699) (lf 581699)) (node (lf 8634112179769926238370) (lf 990882084149297160) (lf 8634112179769926238370) (lf 8634112179769926238370)) (node (lf 70927023808577) (lf 6493992588950267789338) (lf 70927023808577) (lf 70927023808577)))) (node (node (node (lf 2483134469) (lf 3162411) (lf 8191345250811324891172) (lf 2483134469)) (node (lf 15906218149) (lf 1135030260728823904) (lf 15906218149) (lf 15906218149)) (node (lf 1513271052884099144) (lf 135799618797588) (lf 1513271052884099144) (lf 1513271052884099144)) (node (lf 9298226494919463764140) (lf 6493992581253686394892) (lf 9298226494919463764140) (lf 9298226494919463764140))) (node (node (lf 10403094675) (lf 3473751) (lf 8781641067768174051376) (lf 10403094675)) (node (lf 1466515) (lf 8265042157312772997160) (lf 1466515) (lf 1466515)) (node (lf 16711868569) (lf 12013928496) (lf 16711868569) (lf 16711868569)) (node (lf 2056419) (lf 6051225688587089690638) (lf 2056419) (lf 2056419))) (node (node (lf 172045) (lf 3506559) (lf 122060555403356) (lf 172045)) (node (lf 12953542829) (lf 9371846808334429126708) (lf 12953542829) (lf 12953542829)) (node (lf 52232909938719) (lf 76968632614920) (lf 52232909938719) (lf 52232909938719)) (node (lf 70926889492573) (lf 891794094777778196) (lf 70926889492573) (lf 70926889492573))) (node (node (lf 6641602578041397330052) (lf 1135014320159031342) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 8412634141899923931268) (lf 135799618306056) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 134706081079461) (lf 990888681219162120) (lf 134706081079461) (lf 134706081079461)) (node (lf 141304359002353) (lf 792718202181648410) (lf 141304359002353) (lf 141304359002353)))) (node (node (node (lf 1543626759) (lf 3424565) (lf 107757508788266) (lf 1543626759)) (node (lf 61026049777679) (lf 1135039060579942512) (lf 61026049777679) (lf 61026049777679)) (node (lf 51132995625029) (lf 792718200235491354) (lf 51132995625029) (lf 51132995625029)) (node (lf 140203907735783) (lf 1071933684510441484) (lf 140203907735783) (lf 140203907735783))) (node (node (lf 117110136316053) (lf 3457381) (lf 1062957271447371844) (lf 117110136316053)) (node (lf 417815) (lf 7896044227642150830124) (lf 417815) (lf 417815)) (node (lf 1117015867118911640) (lf 108863664291910) (lf 1117015867118911640) (lf 1117015867118911640)) (node (lf 16980582645) (lf 8117360104038119899150) (lf 16980582645) (lf 16980582645))) (node (node (lf 105014032031887) (lf 1135014318682636312) (lf 105014032031887) (lf 105014032031887)) (node (lf 4362592303) (lf 9298276011418640646208) (lf 4362592303) (lf 4362592303)) (node (lf 9371954918371161194702) (lf 990869989521211400) (lf 9371954918371161194702) (lf 9371954918371161194702)) (node (lf 141304224653533) (lf 882786896194338836) (lf 141304224653533) (lf 141304224653533))) (node (node (lf 15503515811) (lf 1144021520219095098) (lf 15503515811) (lf 15503515811)) (node (lf 40136939708425) (lf 2023432) (lf 40136939708425) (lf 40136939708425)) (node (lf 127008828350631) (lf 1062958370958917640) (lf 127008828350631) (lf 127008828350631)) (node (lf 141303419248833) (lf 10335420442) (lf 141303419248833) (lf 141303419248833))))) (node (node (node (node (lf 90119) (lf 3178761) (lf 1071946878649974820) (lf 90119)) (node (lf 101166882300070) (lf 1117002671837872200) (lf 101166882300070) (lf 101166882300070)) (node (lf 1794187) (lf 1062926485121556492) (lf 1794187) (lf 1794187)) (node (lf 1126030764565946594) (lf 1153051255569743880) (lf 1126030764565946594) (lf 1126030764565946594))) (node (node (lf 352267) (lf 3227973) (lf 14764703786) (lf 352267)) (node (lf 62126769446957) (lf 6346436652957855711262) (lf 62126769446957) (lf 62126769446957)) (node (lf 16443416725) (lf 882803944261713956) (lf 16443416725) (lf 16443416725)) (node (lf 70926084186161) (lf 8707754992490189996044) (lf 70926084186161) (lf 70926084186161))) (node (node (lf 14429642887) (lf 3482023) (lf 1153030364848586822) (lf 14429642887)) (node (lf 3825639449) (lf 9371900847131911159852) (lf 3825639449) (lf 3825639449)) (node (lf 16846119067) (lf 130853897093200) (lf 16846119067) (lf 16846119067)) (node (lf 1693423836756623476) (lf 8781641049076476379150) (lf 1693423836756623476) (lf 1693423836756623476))) (node (node (lf 1297089473536049176) (lf 1035935127954047016) (lf 1297089473536049176) (lf 1297089473536049176)) (node (lf 8657575985) (lf 9150593983432754987092) (lf 8657575985) (lf 8657575985)) (node (lf 17248821469) (lf 882790193923571720) (lf 17248821469) (lf 17248821469)) (node (lf 9445881521099734106334) (lf 120956211920916) (lf 9445881521099734106334) (lf 9445881521099734106334)))) (node (node (node (lf 1335435) (lf 3375385) (lf 8117459195324550135844) (lf 1335435)) (node (lf 59926672416805) (lf 1026938375871692886) (lf 59926672416805) (lf 59926672416805)) (node (lf 5302181903) (lf 1112473780288176148) (lf 5302181903) (lf 5302181903)) (node (lf 139104396091621) (lf 9445399575458545303564) (lf 139104396091621) (lf 139104396091621))) (node (node (lf 7600842271574514024582) (lf 3260753) (lf 8781532981377116962864) (lf 7600842271574514024582)) (node (lf 132504104607913) (lf 9372026940224896368670) (lf 132504104607913) (lf 132504104607913)) (node (lf 122609976631495) (lf 120958292295722) (lf 122609976631495) (lf 122609976631495)) (node (lf 1007715) (lf 9445732841830971326476) (lf 1007715) (lf 1007715))) (node (node (lf 120409073901723) (lf 3219847) (lf 14764703824) (lf 120409073901723)) (node (lf 16711622825) (lf 9150666019036560490540) (lf 16711622825) (lf 16711622825)) (node (lf 1008927827197329612) (lf 15839158380) (lf 1008927827197329612) (lf 1008927827197329612)) (node (lf 8255135803) (lf 9445426601454356086804) (lf 8255135803) (lf 8255135803))) (node (node (lf 88253503491431971867082756) (lf 1116999921515298860) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 1728707) (lf 9372081028500401651824) (lf 1728707) (lf 1728707)) (node (lf 55531981545509) (lf 1071946878649925640) (lf 55531981545509) (lf 55531981545509)) (node (lf 70926889590897) (lf 8117306067439661121562) (lf 70926889590897) (lf 70926889590897)))) (node (node (node (lf 4630814725) (lf 3326251) (lf 122056797306916) (lf 4630814725)) (node (lf 26941189349415) (lf 1144037463741677664) (lf 26941189349415) (lf 26941189349415)) (node (lf 6107603027) (lf 9932529684) (lf 6107603027) (lf 6107603027)) (node (lf 62129856929839) (lf 8117306059743079727116) (lf 62129856929839) (lf 62129856929839))) (node (node (lf 14161240211) (lf 3391835) (lf 129754184122416) (lf 14161240211)) (node (lf 93091568007182266614972436) (lf 9298113868637915480104) (lf 93091568007182266614972436) (lf 93091568007182266614972436)) (node (lf 16711852233) (lf 891820490371940420) (lf 16711852233) (lf 16711852233)) (node (lf 9224480056518695862450) (lf 8781343811501069385742) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 1302559) (lf 756688304778575896) (lf 129757136912476) (lf 1302559)) (node (lf 16980074669) (lf 8855446063959214129210) (lf 16980074669) (lf 16980074669)) (node (lf 105784551419033653416149022) (lf 76971182751752) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (node (lf 14020102025499227553884) (lf 9932455956) (lf 14020102025499227553884) (lf 14020102025499227553884))) (node (node (lf 8412526040113556504708) (lf 954870335466537012) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 56630687899719) (lf 98418102239240) (lf 56630687899719) (lf 56630687899719)) (node (lf 1099008066820260004) (lf 891820483057057800) (lf 1099008066820260004) (lf 1099008066820260004)) (node (lf 141304358969537) (lf 7305793443383040573466) (lf 141304358969537) (lf 141304358969537)))) (node (node (node (lf 10134610055) (lf 3359031) (lf 1062957271447273514) (lf 10134610055)) (node (lf 97318524477583) (lf 1144052856904466556) (lf 97318524477583) (lf 97318524477583)) (node (lf 64327135043605) (lf 891811142845382682) (lf 64327135043605) (lf 64327135043605)) (node (lf 131407411994799) (lf 8117360102938608271372) (lf 131407411994799) (lf 131407411994799))) (node (node (lf 7822230218758660702340) (lf 3424615) (lf 120959433146436) (lf 7822230218758660702340)) (node (lf 1515687) (lf 9297996777246626889772) (lf 1515687) (lf 1515687)) (node (lf 8255152219) (lf 1112510067527876678) (lf 8255152219) (lf 8255152219)) (node (lf 16980549861) (lf 8117450176030667472910) (lf 16980549861) (lf 16980549861))) (node (node (lf 122608365592719) (lf 963857191004717086) (lf 122608365592719) (lf 122608365592719)) (node (lf 8523341883) (lf 8412670170690432434248) (lf 8523341883) (lf 8523341883)) (node (lf 9371954918370892693662) (lf 1071934784021839880) (lf 9371954918370892693662) (lf 9371954918370892693662)) (node (lf 16980549869) (lf 8707745989688981749780) (lf 16980549869) (lf 16980549869))) (node (node (lf 8486285992611741450374) (lf 1008911878976176192) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 13490503876) (lf 140746078707720) (lf 13490503876) (lf 13490503876)) (node (lf 1108012517094375590) (lf 655368) (lf 1108012517094375590) (lf 1108012517094375590)) (node (lf 9482770506746634698944) (lf 120956614574106) (lf 9482770506746634698944) (lf 9482770506746634698944))))) (node (node (node (node (lf 548899) (lf 3178765) (lf 96768029491236) (lf 548899)) (node (lf 90068884478223274941366282) (lf 1144024269602144328) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 15906480325) (lf 1153057303689166860) (lf 15906480325) (lf 15906480325)) (node (lf 59930565189677) (lf 7305550241306580729868) (lf 59930565189677) (lf 59930565189677))) (node (node (lf 1155085) (lf 3211591) (lf 14898937898) (lf 1155085)) (node (lf 11216124835161333661736) (lf 8855211861385427648542) (lf 11216124835161333661736) (lf 11216124835161333661736)) (node (lf 134704470204565) (lf 990882084149420068) (lf 134704470204565) (lf 134704470204565)) (node (lf 13577380161132323012656) (lf 9395896332) (lf 13577380161132323012656) (lf 13577380161132323012656))) (node (node (lf 1677893641) (lf 3473779) (lf 8781641079862801956934) (lf 1677893641)) (node (lf 8120705081) (lf 9298122878036193493036) (lf 8120705081) (lf 8120705081)) (node (lf 68725718605909) (lf 14764703795) (lf 68725718605909) (lf 68725718605909)) (node (lf 17249018101) (lf 9445732842930482954254) (lf 17249018101) (lf 17249018101))) (node (node (lf 6644129827) (lf 1116999921246863400) (lf 6644129827) (lf 6644129827)) (node (lf 141300197744817) (lf 9372026971011221946454) (lf 141300197744817) (lf 141300197744817)) (node (lf 7181475939) (lf 10334978056) (lf 7181475939) (lf 7181475939)) (node (lf 9408965512754617893054) (lf 122055723565076) (lf 9408965512754617893054) (lf 9408965512754617893054)))) (node (node (node (lf 1597603) (lf 3195173) (lf 8781541981979301953572) (lf 1597603)) (node (lf 11068532859376786292772) (lf 1144031962425442390) (lf 11068532859376786292772) (lf 11068532859376786292772)) (node (lf 14966972615) (lf 135799618486292) (lf 14966972615) (lf 14966972615)) (node (lf 132507057627309) (lf 7305604284502109274124) (lf 132507057627309) (lf 132507057627309))) (node (node (lf 11812323468) (lf 3391829) (lf 8781541988576371720240) (lf 11812323468)) (node (lf 1466419) (lf 7822194198753371848744) (lf 1466419) (lf 1466419)) (node (lf 14430150857) (lf 1466410) (lf 14430150857) (lf 14430150857)) (node (lf 811059) (lf 9445795892225754628108) (lf 811059) (lf 811059))) (node (node (lf 981886983751221386) (lf 3441021) (lf 14898937936) (lf 981886983751221386)) (node (lf 67623924883483) (lf 9372062976718496792620) (lf 67623924883483) (lf 67623924883483)) (node (lf 1135030266232471756) (lf 16577839214) (lf 1135030266232471756) (lf 1135030266232471756)) (node (lf 16980598971) (lf 738671708118220820) (lf 16980598971) (lf 16980598971))) (node (node (lf 125905424130211) (lf 878300895061114926) (lf 125905424130211) (lf 125905424130211)) (node (lf 11953940565910847266882) (lf 16576544819) (lf 11953940565910847266882) (lf 11953940565910847266882)) (node (lf 64328208785445) (lf 5369053192) (lf 64328208785445) (lf 64328208785445)) (node (lf 70926889525313) (lf 792718200034115610) (lf 70926889525313) (lf 70926889525313)))) (node (node (node (lf 11074183301) (lf 3457327) (lf 130852890460196) (lf 11074183301)) (node (lf 26941189316623) (lf 1135032463510175844) (lf 26941189316623) (lf 26941189316623)) (node (lf 14430150867) (lf 1062930883168067604) (lf 14430150867) (lf 14430150867)) (node (lf 69826438324271) (lf 8781388846397831544844) (lf 69826438324271) (lf 69826438324271))) (node (node (lf 3556941843) (lf 3211615) (lf 8191246189211708604484) (lf 3556941843)) (node (lf 134702591025317) (lf 8855464068462118993960) (lf 134702591025317) (lf 134702591025317)) (node (lf 15101141145) (lf 13153894451) (lf 15101141145) (lf 15101141145)) (node (lf 8121131093) (lf 90169483231246) (lf 8121131093) (lf 8121131093))) (node (node (lf 4228112399) (lf 878300893584719896) (lf 9445795936206219739228) (lf 4228112399)) (node (lf 16980025517) (lf 9371846814931498893376) (lf 16980025517) (lf 16980025517)) (node (lf 123710025195679) (lf 1062926485121237000) (lf 123710025195679) (lf 123710025195679)) (node (lf 141304224768221) (lf 7305703368091958116372) (lf 141304224768221) (lf 141304224768221))) (node (node (lf 3154452519) (lf 1116999922052169780) (lf 3154452519) (lf 3154452519)) (node (lf 127007083520135) (lf 135802974158856) (lf 127007083520135) (lf 127007083520135)) (node (lf 1099008066820014244) (lf 13153894408) (lf 1099008066820014244) (lf 1099008066820014244)) (node (lf 141304224751857) (lf 107762474844186) (lf 141304224751857) (lf 141304224751857)))) (node (node (node (lf 13356032135) (lf 3506487) (lf 990900775847247914) (lf 13356032135)) (node (lf 131403519221903) (lf 6346436649659320827928) (lf 131403519221903) (lf 131403519221903)) (node (lf 12544308438262509764628) (lf 990890334647713818) (lf 12544308438262509764628) (lf 12544308438262509764628)) (node (lf 8855513644349823500462) (lf 7305793435686459179020) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 2080579607) (lf 3178861) (lf 122058944790596) (lf 2080579607)) (node (lf 1466535) (lf 8855301941074556616748) (lf 1466535) (lf 1466535)) (node (lf 6376087579) (lf 1062958371697426502) (lf 6376087579) (lf 6376087579)) (node (lf 16443547829) (lf 8781532962685419290638) (lf 16443547829) (lf 16443547829))) (node (node (lf 999903581552459918) (lf 1144001176099864606) (lf 999903581552459918) (lf 999903581552459918)) (node (lf 12953575611) (lf 8412724213885960978504) (lf 12953575611) (lf 12953575611)) (node (lf 70925010329693) (lf 81366679191560) (lf 70925010329693) (lf 70925010329693)) (node (lf 2089087) (lf 8117459186528457113620) (lf 2089087) (lf 2089087))) (node (node (lf 26940786647049) (lf 1080969473014235200) (lf 26940786647049) (lf 26940786647049)) (node (lf 1695949) (lf 738667312688955404) (lf 1695949) (lf 1695949)) (node (lf 7315742819) (lf 14764703752) (lf 7315742819) (lf 7315742819)) (node (lf 3195139) (lf 8781650062872800903194) (lf 3195139) (lf 3195139))))) (node (node (node (node (lf 1204357) (lf 3326221) (lf 7305793448880598712356) (lf 1204357)) (node (lf 1417261) (lf 1026937276360065108) (lf 1417261) (lf 1417261)) (node (lf 15906480269) (lf 882803942785318926) (lf 15906480269) (lf 15906480269)) (node (lf 68726792429613) (lf 6051198665889813790732) (lf 68726792429613) (lf 68726792429613))) (node (node (lf 918828891447050372) (lf 3195211) (lf 15972810794) (lf 918828891447050372)) (node (lf 11879702697) (lf 9297942726354516951070) (lf 11879702697) (lf 11879702697)) (node (lf 12618104422856248672278) (lf 11006828580) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 141303419347121) (lf 8191345237617185357836) (lf 141303419347121) (lf 141303419347121))) (node (node (lf 10268893333) (lf 3375481) (lf 8781650087062056714310) (lf 10268893333)) (node (lf 12953526453) (lf 9150593961442522431532) (lf 12953526453) (lf 12953526453)) (node (lf 8389369941) (lf 1112518865097424988) (lf 8389369941) (lf 8389369941)) (node (lf 2056315) (lf 9445795893325266255886) (lf 2056315) (lf 2056315))) (node (node (lf 1017911383462019235) (lf 878307491996762156) (lf 1017911383462019235) (lf 1017911383462019235)) (node (lf 141300197695665) (lf 9150666047623862812768) (lf 141300197695665) (lf 141300197695665)) (node (lf 15369789603) (lf 792723697592205320) (lf 15369789603) (lf 15369789603)) (node (lf 70927023841377) (lf 130851816718356) (lf 70927023841377) (lf 70927023841377)))) (node (node (node (lf 1409359877) (lf 3375401) (lf 11006509092) (lf 1409359877)) (node (lf 11879686285) (lf 1080987063388209219) (lf 11879686285) (lf 11879686285)) (node (lf 14966972559) (lf 1112496870032703508) (lf 14966972559) (lf 14966972559)) (node (lf 9298240007368016167116) (lf 8707556834106585333772) (lf 9298240007368016167116) (lf 9298240007368016167116))) (node (node (lf 1812111379) (lf 3539285) (lf 11811815472) (lf 1812111379)) (node (lf 417811) (lf 9297933724652820332584) (lf 417811) (lf 417811)) (node (lf 16711950551) (lf 1112497971423395888) (lf 16711950551) (lf 16711950551)) (node (lf 2007267) (lf 8191020979543525720078) (lf 2007267) (lf 2007267))) (node (node (lf 761883) (lf 3383707) (lf 17180917840) (lf 761883)) (node (lf 16845889723) (lf 8855446057362144362542) (lf 16845889723) (lf 16845889723)) (node (lf 69825498701911) (lf 639588113840177160) (lf 69825498701911) (lf 69825498701911)) (node (lf 9372081034554964132026) (lf 8707601874500905631764) (lf 9372081034554964132026) (lf 9372081034554964132026))) (node (node (lf 125906229469349) (lf 1026927929101942830) (lf 125906229469349) (lf 125906229469349)) (node (lf 125908377215173) (lf 140754065293363) (lf 125908377215173) (lf 125908377215173)) (node (lf 130307497681093) (lf 129749620178952) (lf 130307497681093) (lf 130307497681093)) (node (lf 70926620958785) (lf 10335109146) (lf 70926620958785) (lf 70926620958785)))) (node (node (node (lf 1105927) (lf 3309873) (lf 990888681219162154) (lf 1105927)) (node (lf 61026049810471) (lf 1135033563021803622) (lf 61026049810471) (lf 61026049810471)) (node (lf 14430134419) (lf 1071938082557026324) (lf 14430134419) (lf 14430134419)) (node (lf 110621361578709332567638062) (lf 76971182997516) (lf 110621361578709332567638062) (lf 110621361578709332567638062))) (node (node (lf 46732801155093) (lf 3514795) (lf 9445624786226239815748) (lf 46732801155093)) (node (lf 16443154581) (lf 9150368781461153497132) (lf 16443154581) (lf 16443154581)) (node (lf 1008923978503880856) (lf 1062957276212330564) (lf 1008923978503880856) (lf 1008923978503880856)) (node (lf 8389566517) (lf 990869989521440782) (lf 8389566517) (lf 8389566517))) (node (node (lf 52228882882575) (lf 1008913529116033048) (lf 9445804944504986124382) (lf 52228882882575)) (node (lf 138551351525548) (lf 9371954901322555981888) (lf 138551351525548) (lf 138551351525548)) (node (lf 140202833862815) (lf 738668406630367240) (lf 140202833862815) (lf 140202833862815)) (node (lf 16980599005) (lf 96766955749396) (lf 16980599005) (lf 16980599005))) (node (node (lf 11745435815) (lf 900827140340645946) (lf 11745435815) (lf 11745435815)) (node (lf 8486466154191170060422) (lf 135804450734088) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 13208400242012121219110) (lf 108857020432392) (lf 13208400242012121219110) (lf 13208400242012121219110)) (node (lf 141304224555201) (lf 8117459189826991996954) (lf 141304224555201) (lf 141304224555201)))) (node (node (node (lf 9740061028098481635332) (lf 3440955) (lf 1153030364848504874) (lf 9740061028098481635332)) (node (lf 8781505959783715618958) (lf 7822194189957278826520) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 121510330785989) (lf 12013748250) (lf 121510330785989) (lf 121510330785989)) (node (lf 1974385) (lf 107761535320076) (lf 1974385) (lf 1974385))) (node (node (lf 5838659591) (lf 3342701) (lf 130855037943876) (lf 5838659591)) (node (lf 2023615) (lf 9298059827641410191404) (lf 2023615) (lf 2023615)) (node (lf 14967087323) (lf 120952453726259) (lf 14967087323) (lf 14967087323)) (node (lf 1040503) (lf 8781541969884674048014) (lf 1040503) (lf 1040503))) (node (node (lf 794655) (lf 878300894658461736) (lf 794655) (lf 794655)) (node (lf 12819325103) (lf 9371954905720602493000) (lf 12819325103) (lf 12819325103)) (node (lf 8657838175) (lf 990873288056143880) (lf 8657838175) (lf 8657838175)) (node (lf 115457138711704186634747998) (lf 8781541973183208931348) (lf 115457138711704186634747998) (lf 115457138711704186634747998))) (node (node (lf 10920724715757726105608) (lf 1135014321366990912) (lf 10920724715757726105608) (lf 10920724715757726105608)) (node (lf 1679499) (lf 1112497969007476748) (lf 1679499) (lf 1679499)) (node (lf 7449960491) (lf 14898937864) (lf 7449960491) (lf 7449960491)) (node (lf 3318163) (lf 8781713113267584204826) (lf 3318163) (lf 3318163)))))) (node (node (node (node (node (lf 155653) (lf 3383707) (lf 990882084149346340) (lf 155653)) (node (lf 828759099802173604) (lf 1026930679290298440) (lf 828759099802173604) (lf 828759099802173604)) (node (lf 1794243) (lf 12013633548) (lf 1794243) (lf 1794243)) (node (lf 16846266603) (lf 15972810760) (lf 16846266603) (lf 16846266603))) (node (node (lf 106507) (lf 3547567) (lf 130849266335786) (lf 106507)) (node (lf 62126769446959) (lf 8855446045267516456984) (lf 62126769446959) (lf 62126769446959)) (node (lf 14832803989) (lf 1071955127940530202) (lf 14832803989) (lf 14832803989)) (node (lf 70926084202545) (lf 8117459182130410602508) (lf 70926084202545) (lf 70926084202545))) (node (node (lf 14429642899) (lf 3342703) (lf 13288210502) (lf 14429642899)) (node (lf 1515577) (lf 8855392013067104190508) (lf 1515577) (lf 1515577)) (node (lf 16846151899) (lf 2023504) (lf 16846151899) (lf 16846151899)) (node (lf 2023655) (lf 8191345238716696985614) (lf 2023655) (lf 2023655))) (node (node (lf 794649) (lf 1008898681950724136) (lf 794649) (lf 794649)) (node (lf 17114325151) (lf 9372081006510169096264) (lf 17114325151) (lf 17114325151)) (node (lf 15101321437) (lf 738675003700232200) (lf 15101321437) (lf 15101321437)) (node (lf 141304358887615) (lf 1062930883168305172) (lf 141304358887615) (lf 141304358887615)))) (node (node (node (lf 1335431) (lf 3293455) (lf 8707745998485074772004) (lf 1335431)) (node (lf 59926403964965) (lf 1135023667417153620) (lf 59926403964965) (lf 59926403964965)) (node (lf 5436465167) (lf 16577052686) (lf 5436465167) (lf 5436465167)) (node (lf 132507057873125) (lf 8117234002149041668108) (lf 132507057873125) (lf 132507057873125))) (node (node (lf 10671480967) (lf 3178833) (lf 8191237171017337569328) (lf 10671480967)) (node (lf 132504104607917) (lf 9371954882630858309662) (lf 132504104607917) (lf 132504104607917)) (node (lf 14967038151) (lf 135802974158890) (lf 14967038151) (lf 14967038151)) (node (lf 140753663525040) (lf 122055186694156) (lf 140753663525040) (lf 140753663525040))) (node (node (lf 6107160603) (lf 3506553) (lf 8781713137456840015942) (lf 6107160603)) (node (lf 12953526425) (lf 9298185928430976794668) (lf 12953526425) (lf 12953526425)) (node (lf 139103322218709) (lf 1153057309057876060) (lf 139103322218709) (lf 139103322218709)) (node (lf 8523833451) (lf 693635711844433940) (lf 8523833451) (lf 8523833451))) (node (node (lf 55528357437477) (lf 1026927928967725100) (lf 55528357437477) (lf 55528357437477)) (node (lf 680003) (lf 9372081019704308629600) (lf 680003) (lf 680003)) (node (lf 1876069) (lf 999889283538255880) (lf 1876069) (lf 1876069)) (node (lf 70927023743073) (lf 7231862351899992031258) (lf 70927023743073) (lf 70927023743073)))) (node (node (node (lf 4630618117) (lf 3195179) (lf 120957285662756) (lf 4630618117)) (node (lf 130303739076749) (lf 1135030264486920288) (lf 130303739076749) (lf 130303739076749)) (node (lf 1513271053890756686) (lf 990873288056397844) (lf 1513271053890756686) (lf 1513271053890756686)) (node (lf 9298240007367613317292) (lf 7231862344203410636812) (lf 9298240007367613317292) (lf 9298240007367613317292))) (node (node (lf 14161191059) (lf 3490135) (lf 9445723854422925869104) (lf 14161191059)) (node (lf 1482805) (lf 9371846801737359360040) (lf 1482805) (lf 1482805)) (node (lf 15101239497) (lf 11812134960) (lf 15101239497) (lf 15101239497)) (node (lf 2056403) (lf 693632410759413774) (lf 2056403) (lf 2056403))) (node (node (lf 761877) (lf 3309953) (lf 8707863122861712195676) (lf 761877)) (node (lf 16980123835) (lf 8855446060660679245876) (lf 16980123835) (lf 16980123835)) (node (lf 69825364451359) (lf 792710503452475400) (lf 69825364451359) (lf 69825364451359)) (node (lf 68727329366109) (lf 81369229508628) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 8412526040113757855906) (lf 1144021519413788718) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 8412670170696942895236) (lf 98416625664008) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 130307497435301) (lf 999895880608120840) (lf 130307497435301) (lf 130307497435301)) (node (lf 141304359002337) (lf 8117360110635189665818) (lf 141304359002337) (lf 141304359002337)))) (node (node (node (lf 4764852231) (lf 3473717) (lf 990899676335603754) (lf 4764852231)) (node (lf 61027123585039) (lf 1144046259834699888) (lf 61027123585039) (lf 61027123585039)) (node (lf 46734814781461) (lf 792718204798894106) (lf 46734814781461) (lf 46734814781461)) (node (lf 132507192058031) (lf 7231916387398939181068) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 810731505810817156) (lf 3539301) (lf 1071964470836330564) (lf 810731505810817156)) (node (lf 93696104730989123072213014) (lf 8412553061706957799468) (lf 93696104730989123072213014) (lf 93696104730989123072213014)) (node (lf 1794139) (lf 135802974240838) (lf 1794139) (lf 1794139)) (node (lf 16712114405) (lf 96766553096206) (lf 16712114405) (lf 16712114405))) (node (node (lf 122606218076303) (lf 1144021517937393688) (lf 122606218076303) (lf 122606218076303)) (node (lf 8523358271) (lf 9372062987713613070400) (lf 8523358271) (lf 8523358271)) (node (lf 8265145767599913156766) (lf 999877188910170120) (lf 8265145767599913156766) (lf 8265145767599913156766)) (node (lf 17249050861) (lf 8117450179329202356244) (lf 17249050861) (lf 17249050861))) (node (node (lf 11745419399) (lf 900827140743299136) (lf 11745419399) (lf 11745419399)) (node (lf 44535120453641) (lf 129754385448968) (lf 44535120453641) (lf 44535120453641)) (node (lf 131407143297191) (lf 1153030364848504840) (lf 131407143297191) (lf 131407143297191)) (node (lf 9482770506747171700960) (lf 1062934181703188506) (lf 9482770506747171700960) (lf 9482770506747171700960))))) (node (node (node (node (lf 286727) (lf 3211529) (lf 7305703376888051138596) (lf 286727)) (node (lf 101166882300068) (lf 1135017070347386952) (lf 101166882300068) (lf 101166882300068)) (node (lf 1925259) (lf 1062926485860220940) (lf 1925259) (lf 1925259)) (node (lf 1941613) (lf 1153052355081388040) (lf 1941613) (lf 1941613))) (node (node (lf 1155211) (lf 3293509) (lf 1062970465587003434) (lf 1155211)) (node (lf 62126769446953) (lf 7822194193255813709854) (lf 62126769446953) (lf 62126769446953)) (node (lf 134705007206597) (lf 891811143516471332) (lf 134705007206597) (lf 134705007206597)) (node (lf 62129722499121) (lf 8781541968785162420236) (lf 62129722499121) (lf 62129722499121))) (node (node (lf 7895918115861830975622) (lf 3359091) (lf 8191345269503022563398) (lf 7895918115861830975622)) (node (lf 8120639541) (lf 8265105209906579554348) (lf 8120639541) (lf 8120639541)) (node (lf 9224371956933029675162) (lf 135805658841168) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 13872528070710259515448) (lf 122055320911886) (lf 13872528070710259515448) (lf 13872528070710259515448))) (node (node (lf 1335331) (lf 1080956277062172683) (lf 1335331) (lf 1335331)) (node (lf 11806492703664705568816) (lf 9298185950421209350228) (lf 11806492703664705568816) (lf 11806492703664705568816)) (node (lf 140752589668572) (lf 84667764260872) (lf 140752589668572) (lf 140752589668572)) (node (lf 9445881521099734106302) (lf 8707854076080038838292) (lf 9445881521099734106302) (lf 9445881521099734106302)))) (node (node (node (lf 1597579) (lf 3490073) (lf 8191246171619522560036) (lf 1597579)) (node (lf 59926672416781) (lf 1080981571400237142) (lf 59926672416781) (lf 59926672416781)) (node (lf 7449862223) (lf 806234503185203220) (lf 7449862223) (lf 7449862223)) (node (lf 132507057823949) (lf 6051225687487578062860) (lf 132507057823949) (lf 132507057823949))) (node (node (lf 11879440525) (lf 3293521) (lf 8117459201921619902512) (lf 11879440525)) (node (lf 16174686377) (lf 9372080983420424912926) (lf 16174686377) (lf 16174686377)) (node (lf 122609976533143) (lf 120954265763882) (lf 122609976533143) (lf 122609976533143)) (node (lf 1007699) (lf 129751768203276) (lf 1007699) (lf 1007699))) (node (node (lf 837756402512576650) (lf 3375485) (lf 1062970465587003472) (lf 837756402512576650)) (node (lf 16711622809) (lf 9298239971626505338924) (lf 16711622809) (lf 16711622809)) (node (lf 1135030266232520916) (lf 16577822828) (lf 1135030266232520916) (lf 1135030266232520916)) (node (lf 17114833147) (lf 6493992585651732906004) (lf 17114833147) (lf 17114833147))) (node (node (lf 88255274378863047984037892) (lf 1135001673426501676) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 1859779) (lf 9372081032898448162936) (lf 1859779) (lf 1859779)) (node (lf 64328745918533) (lf 96760244813832) (lf 64328745918533) (lf 64328745918533)) (node (lf 70926889590881) (lf 8191093043734633545754) (lf 70926889590881) (lf 70926889590881)))) (node (node (node (lf 10000375941) (lf 3440941) (lf 8707863092075386617892) (lf 10000375941)) (node (lf 34637904994347) (lf 1035953271707844708) (lf 34637904994347) (lf 34637904994347)) (node (lf 6107619411) (lf 12013699092) (lf 6107619411) (lf 6107619411)) (node (lf 69826572574823) (lf 8191093036038052151308) (lf 69826572574823) (lf 69826572574823))) (node (node (lf 7748434236364146507923) (lf 3539291) (lf 130853695766576) (lf 7748434236364146507923)) (node (lf 12416622757) (lf 8855401018067335692328) (lf 12416622757) (lf 12416622757)) (node (lf 14295834777) (lf 1112497972765573188) (lf 14295834777) (lf 14295834777)) (node (lf 2007157) (lf 738668407033200654) (lf 2007157) (lf 2007157))) (node (node (lf 2080595983) (lf 878294296514854936) (lf 130856648556636) (lf 2080595983)) (node (lf 12953493677) (lf 9150593969139103825978) (lf 12953493677) (lf 12953493677)) (node (lf 105785658228184424664121374) (lf 990868890009567240) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (node (lf 14020088513050675347548) (lf 1062930883167993876) (lf 14020088513050675347548) (lf 14020088513050675347548))) (node (node (lf 8412526040113757855876) (lf 1008913530995081268) (lf 8412526040113757855876) (lf 8412526040113757855876)) (node (lf 98531217821735768226848834) (lf 135801497583624) (lf 98531217821735768226848834) (lf 98531217821735768226848834)) (node (lf 1062975421309026468) (lf 107757508788232) (lf 1062975421309026468) (lf 1062975421309026468)) (node (lf 141304358904033) (lf 882790194729222170) (lf 141304358904033) (lf 141304358904033)))) (node (node (node (lf 11208351879) (lf 3408183) (lf 1071964470836232234) (lf 11208351879)) (node (lf 131403519221927) (lf 6198817661073102192664) (lf 131403519221927) (lf 131403519221927)) (node (lf 12544308438262509879316) (lf 1112497969947000858) (lf 12544308438262509879316) (lf 12544308438262509879316)) (node (lf 140203773452463) (lf 96766418878476) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 954862087049461892) (lf 3457383) (lf 8707854102468317904964) (lf 954862087049461892)) (node (lf 1515671) (lf 9371783753541599313964) (lf 1515671) (lf 1515671)) (node (lf 6241869851) (lf 1112511167039520838) (lf 6241869851) (lf 6241869851)) (node (lf 16980549845) (lf 8191237152325639897102) (lf 16980549845) (lf 16980549845))) (node (node (lf 855771350710796430) (lf 1008893187278503966) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 4228243487) (lf 9298113886230101524552) (lf 4228243487) (lf 4228243487)) (node (lf 9371950412022486253726) (lf 1152999578522468360) (lf 9371950412022486253726) (lf 9371950412022486253726)) (node (lf 16980549853) (lf 8781532965983954173972) (lf 16980549853) (lf 16980549853))) (node (node (lf 1384489) (lf 1008913531800387648) (lf 1384489) (lf 1384489)) (node (lf 876623) (lf 140749501890568) (lf 876623) (lf 876623)) (node (lf 9076870067985174806694) (lf 129749620490248) (lf 9076870067985174806694) (lf 9076870067985174806694)) (node (lf 9482770504547611443392) (lf 8707854079378573721626) (lf 9482770504547611443392) (lf 9482770504547611443392))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3195149) (lf 8707655926492527198244) (lf 77978150488493595035746308)) (node (lf 90068884532267570048622602) (lf 963886881576763476) (lf 90068884532267570048622602) (lf 90068884532267570048622602)) (node (lf 13758931085) (lf 806225706689396750) (lf 13758931085) (lf 13758931085)) (node (lf 68727060930661) (lf 78074720927756) (lf 68727060930661) (lf 68727060930661))) (node (node (lf 1206988890263601156) (lf 3227975) (lf 1062971565098647594) (lf 1206988890263601156)) (node (lf 106114751783085) (lf 9150359766565317345310) (lf 106114751783085) (lf 106114751783085)) (node (lf 9003002017000365523092) (lf 1112510065246175268) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 141303419363565) (lf 1062926485121794060) (lf 141303419363565) (lf 141303419363565))) (node (node (lf 31337759285257) (lf 3506547) (lf 9445723866517553774662) (lf 31337759285257)) (node (lf 3825541145) (lf 9371909854331165917228) (lf 3825541145) (lf 3825541145)) (node (lf 68725987057749) (lf 14765416540) (lf 68725987057749) (lf 68725987057749)) (node (lf 16712114361) (lf 129751902421006) (lf 16712114361) (lf 16712114361))) (node (node (lf 11208532131) (lf 1135014319756378152) (lf 11208532131) (lf 11208532131)) (node (lf 12953526449) (lf 8855464099248444571744) (lf 12953526449) (lf 12953526449)) (node (lf 6778806307) (lf 1062934181702746120) (lf 6778806307) (lf 6778806307)) (node (lf 2105473) (lf 8707863083279293595668) (lf 2105473) (lf 2105473)))) (node (node (node (lf 7158066364012550996100) (lf 3227941) (lf 9445624768634053771300) (lf 7158066364012550996100)) (node (lf 11879686309) (lf 1144031966183538774) (lf 11879686309) (lf 11879686309)) (node (lf 16040714439) (lf 792714901700608020) (lf 16040714439) (lf 16040714439)) (node (lf 139104127590605) (lf 693631313797922828) (lf 139104127590605) (lf 139104127590605))) (node (node (lf 1441934) (lf 3424597) (lf 9445624775231123537968) (lf 1441934)) (node (lf 434227) (lf 8264916056523206393896) (lf 434227) (lf 434227)) (node (lf 16711868629) (lf 2023466) (lf 16711868629) (lf 16711868629)) (node (lf 679987) (lf 6051198666989325418510) (lf 679987) (lf 679987))) (node (node (lf 8043618172539877081226) (lf 3506557) (lf 1071978764487606352) (lf 8043618172539877081226)) (node (lf 11585104751532957909034) (lf 9372080991117006307372) (lf 11585104751532957909034) (lf 11585104751532957909034)) (node (lf 1826911) (lf 17180917811) (lf 1826911) (lf 1826911)) (node (lf 17114816747) (lf 8117306064141126238228) (lf 17114816747) (lf 17114816747))) (node (node (lf 125905692565667) (lf 878307492130979886) (lf 125905692565667) (lf 125905692565667)) (node (lf 11953868501719538221060) (lf 135804450734131) (lf 11953868501719538221060) (lf 11953868501719538221060)) (node (lf 13134604257418382426180) (lf 120952453414920) (lf 13134604257418382426180) (lf 13134604257418382426180)) (node (lf 70926889394241) (lf 882790193923702810) (lf 70926889394241) (lf 70926889394241)))) (node (node (node (lf 13221666949) (lf 3178801) (lf 140748495257636) (lf 13221666949)) (node (lf 61027123601455) (lf 1144039662764933220) (lf 61027123601455) (lf 61027123601455)) (node (lf 14698586323) (lf 1062947928283119636) (lf 14698586323) (lf 14698586323)) (node (lf 69826438291503) (lf 792710503452721164) (lf 69826438291503) (lf 69826438291503))) (node (node (lf 46732801122323) (lf 3277151) (lf 108864805060676) (lf 46732801122323)) (node (lf 134702591025301) (lf 9371972902526925963304) (lf 134702591025301) (lf 134702591025301)) (node (lf 16711950489) (lf 13154803780) (lf 16711950489) (lf 16711950489)) (node (lf 8121131061) (lf 8707601871202370748430) (lf 8121131061) (lf 8121131061))) (node (node (lf 6375596047) (lf 878307490654584856) (lf 129757271130206) (lf 6375596047)) (node (lf 105565599989932) (lf 8855446067257749012544) (lf 105565599989932) (lf 105565599989932)) (node (lf 140202833862871) (lf 1071933684510195720) (lf 140202833862871) (lf 140202833862871)) (node (lf 17249050875) (lf 792714903646765076) (lf 17249050875) (lf 17249050875))) (node (node (lf 6912548903) (lf 1135014320561684532) (lf 6912548903) (lf 6912548903)) (node (lf 8486466157489772093634) (lf 120952453488648) (lf 8486466157489772093634) (lf 8486466157489772093634)) (node (lf 1892455) (lf 1062957271447273480) (lf 1892455) (lf 1892455)) (node (lf 141304224751841) (lf 8707745992987516633114) (lf 141304224751841) (lf 141304224751841)))) (node (node (node (lf 891803995751956615) (lf 3522871) (lf 999907975236206634) (lf 891803995751956615)) (node (lf 131404458745999) (lf 6641584554839210524696) (lf 131404458745999) (lf 131404458745999)) (node (lf 14832804051) (lf 1112510064575086618) (lf 14832804051) (lf 14832804051)) (node (lf 9372026984762365821102) (lf 882782498147827724) (lf 9372026984762365821102) (lf 9372026984762365821102))) (node (node (lf 5838675991) (lf 3195245) (lf 8707863109667572662340) (lf 5838675991)) (node (lf 1466519) (lf 8265042159511796252716) (lf 1466519) (lf 1466519)) (node (lf 6107586587) (lf 1112519963132674118) (lf 6107586587) (lf 6107586587)) (node (lf 16443416757) (lf 9445615749340171108366) (lf 16443416757) (lf 16443416757))) (node (node (lf 999903581552427150) (lf 1144021518340046878) (lf 999903581552427150) (lf 999903581552427150)) (node (lf 12953575599) (lf 8855446071655795523656) (lf 12953575599) (lf 12953575599)) (node (lf 6510338141) (lf 792714901499052040) (lf 6510338141) (lf 6510338141)) (node (lf 70927023726687) (lf 8191246162823429537812) (lf 70927023726687) (lf 70927023726687))) (node (node (lf 31338833158153) (lf 1080971125838446656) (lf 31338833158153) (lf 31338833158153)) (node (lf 1679555) (lf 1112496869495832588) (lf 1679555) (lf 1679555)) (node (lf 7315742763) (lf 1062970465587003400) (lf 7315742763) (lf 7315742763)) (node (lf 3227907) (lf 129752707727386) (lf 3227907) (lf 3227907))))) (node (node (node (node (lf 1335429) (lf 3162383) (lf 882795692287361060) (lf 1335429)) (node (lf 26941055131685) (lf 1035944475614822484) (lf 26941055131685) (lf 26941055131685)) (node (lf 1695823) (lf 990890333842407438) (lf 1695823) (lf 1695823)) (node (lf 13429788193594314408036) (lf 666609713483513868) (lf 13429788193594314408036) (lf 13429788193594314408036))) (node (node (lf 1171471) (lf 3244363) (lf 17180917802) (lf 1171471)) (node (lf 12953460911) (lf 8265006123018195828766) (lf 12953460911) (lf 12953460911)) (node (lf 12618104419007622332438) (lf 16577232932) (lf 12618104419007622332438) (lf 12618104419007622332438)) (node (lf 140753663541484) (lf 120955675049996) (lf 140753663541484) (lf 140753663541484))) (node (node (lf 12416393365) (lf 3408249) (lf 9445732873716808532038) (lf 12416393365)) (node (lf 12416622761) (lf 9298167914032467279916) (lf 12416622761) (lf 12416622761)) (node (lf 12839492374438441861204) (lf 1071977664975962163) (lf 12839492374438441861204) (lf 12839492374438441861204)) (node (lf 8523849851) (lf 693635709294297108) (lf 8523849851) (lf 8523849851))) (node (node (lf 1351717) (lf 900814488306286603) (lf 1351717) (lf 1351717)) (node (lf 1153027620231119024) (lf 9298240000213807661152) (lf 1153027620231119024) (lf 1153027620231119024)) (node (lf 15772475619) (lf 882795691481792520) (lf 15772475619) (lf 15772475619)) (node (lf 70927023841345) (lf 140747421515796) (lf 70927023841345) (lf 70927023841345)))) (node (node (node (lf 2483101701) (lf 3408169) (lf 1062939679261327396) (lf 2483101701)) (node (lf 15906250925) (lf 1080987068958376032) (lf 15906250925) (lf 15906250925)) (node (lf 16040714383) (lf 891811142442729492) (lf 16040714383) (lf 16040714383)) (node (lf 9298240007368016167084) (lf 8781343810401557757964) (lf 9298240007368016167084) (lf 9298240007368016167084))) (node (node (lf 1812127763) (lf 3359063) (lf 1062946276331094064) (lf 1812127763)) (node (lf 1482931) (lf 9371720700947792756776) (lf 1482931) (lf 1482931)) (node (lf 15101255833) (lf 990888681219186736) (lf 15101255833) (lf 15101255833)) (node (lf 2007219) (lf 81373390077966) (lf 2007219) (lf 2007219))) (node (node (lf 1812111373) (lf 3408255) (lf 1071986461069115472) (lf 1812111373)) (node (lf 16845856923) (lf 9150593962542034059310) (lf 16845856923) (lf 16845856923)) (node (lf 53332690001951) (lf 666609712007053320) (lf 53332690001951) (lf 53332690001951)) (node (lf 2072701) (lf 8781388850795878055956) (lf 2072701) (lf 2072701))) (node (node (lf 125905424130181) (lf 1035935128356700206) (lf 125905424130181) (lf 125905424130181)) (node (lf 125908377247941) (lf 135799081369608) (lf 125908377247941) (lf 125908377247941)) (node (lf 130307497681061) (lf 130849266024456) (lf 130307497681061) (lf 130307497681061)) (node (lf 70926084087873) (lf 1071941381091835930) (lf 70926084087873) (lf 70926084087873)))) (node (node (node (lf 1006706695) (lf 3326257) (lf 11811553322) (lf 1006706695)) (node (lf 34637770743823) (lf 1144040762276560998) (lf 34637770743823) (lf 34637770743823)) (node (lf 14698569875) (lf 1153057304226037780) (lf 14698569875) (lf 14698569875)) (node (lf 110621361578709332299202606) (lf 990868890009813004) (lf 110621361578709332299202606) (lf 110621361578709332299202606))) (node (node (lf 5704687637) (lf 3375461) (lf 990899676335702084) (lf 5704687637)) (node (lf 9002839869819446395028) (lf 9297942734051098345516) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 1117015867253227672) (lf 1112518863486812228) (lf 1117015867253227672) (lf 1117015867253227672)) (node (lf 7852564565) (lf 999877188910399502) (lf 7852564565) (lf 7852564565))) (node (node (lf 52231030431759) (lf 1026927927625547800) (lf 130857722298476) (lf 52231030431759)) (node (lf 138550948823212) (lf 9150666030031676768320) (lf 138550948823212) (lf 138550948823212)) (node (lf 140202699612375) (lf 78068144259080) (lf 140202699612375) (lf 140202699612375)) (node (lf 141304224719085) (lf 8781442893991406600212) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 11342766215) (lf 1080971125435793466) (lf 11342766215) (lf 11342766215)) (node (lf 8486466157489704943750) (lf 417800) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 13208400238163494748198) (lf 990900775847247880) (lf 13208400238163494748198) (lf 13208400238163494748198)) (node (lf 141303956250849) (lf 8707755000186771390490) (lf 141303956250849) (lf 141303956250849)))) (node (node (node (lf 9740205143286557491204) (lf 3522875) (lf 120952453726250) (lf 9740205143286557491204)) (node (lf 1071961176664227982) (lf 8264916047727113371672) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 121510330785941) (lf 10335739930) (lf 121510330785941) (lf 121510330785941)) (node (lf 70926084202605) (lf 8707745985290935238668) (lf 70926084202605) (lf 70926084202605))) (node (node (lf 10268893331) (lf 3162479) (lf 140750642741316) (lf 10268893331)) (node (lf 1368215) (lf 9371846803936382615596) (lf 1368215) (lf 1368215)) (node (lf 14832853203) (lf 120954265763920) (lf 14832853203) (lf 14832853203)) (node (lf 974951) (lf 9445624756539425865742) (lf 974951) (lf 974951))) (node (node (lf 4362330137) (lf 878307491728326696) (lf 4362330137) (lf 4362330137)) (node (lf 12819325087) (lf 9298185943824139583560) (lf 12819325087) (lf 12819325087)) (node (lf 70925010313297) (lf 999880487445102600) (lf 70925010313297) (lf 70925010313297)) (node (lf 115457138711704186634747966) (lf 9445624759837960749076) (lf 115457138711704186634747966) (lf 115457138711704186634747966))) (node (node (lf 10920724719606218145800) (lf 1144021520621748288) (lf 10920724719606218145800) (lf 10920724719606218145800)) (node (lf 1695939) (lf 135799081926668) (lf 1695939) (lf 1695939)) (node (lf 7181459499) (lf 1062971565098647560) (lf 7181459499) (lf 7181459499)) (node (lf 3326211) (lf 792723697592254500) (lf 3326211) (lf 3326211)))))) (node (node (node (node (node (lf 286725) (lf 3424519) (lf 11006197796) (lf 286725)) (node (lf 96768366002340) (lf 1035937878545055816) (lf 96768366002340) (lf 96768366002340)) (node (lf 1925315) (lf 9396215820) (lf 1925315) (lf 1925315)) (node (lf 16040943843) (lf 17180917768) (lf 16040943843) (lf 16040943843))) (node (node (lf 122891) (lf 3178821) (lf 140746078945322) (lf 122891)) (node (lf 35737416605737) (lf 9371954879332323426328) (lf 35737416605737) (lf 35737416605737)) (node (lf 16443416773) (lf 1153006175592538138) (lf 16443416773) (lf 16443416773)) (node (lf 62129856716849) (lf 8191246158425383026700) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 10671546503) (lf 3441009) (lf 1062958370958999622) (lf 10671546503)) (node (lf 4362543157) (lf 9150539918246993887276) (lf 4362543157) (lf 4362543157)) (node (lf 14967070875) (lf 129754385449040) (lf 14967070875) (lf 14967070875)) (node (lf 2023639) (lf 120955809267726) (lf 2023639) (lf 2023639))) (node (node (lf 794689) (lf 1008913530189774888) (lf 794689) (lf 794689)) (node (lf 1581121) (lf 8412724220483030745172) (lf 1581121) (lf 1581121)) (node (lf 141302345490653) (lf 84665214124040) (lf 141302345490653) (lf 141302345490653)) (node (lf 140204578824415) (lf 1071938082557263892) (lf 140204578824415) (lf 140204578824415)))) (node (node (node (lf 1597575) (lf 3326223) (lf 9445615761434799013924) (lf 1597575)) (node (lf 59926403964941) (lf 1144030866671910996) (lf 59926403964941) (lf 59926403964941)) (node (lf 6375989319) (lf 1062927584633184270) (lf 6375989319) (lf 6375989319)) (node (lf 139104396091627) (lf 8191020978444014092300) (lf 139104396091627) (lf 139104396091627))) (node (node (lf 11745353871) (lf 3211601) (lf 107763951239216) (lf 11745353871)) (node (lf 16174686381) (lf 9298194927933650157598) (lf 16174686381) (lf 16174686381)) (node (lf 14967038103) (lf 5369126954) (lf 14967038103) (lf 14967038103)) (node (lf 1007733) (lf 8707863078881247084556) (lf 1007733) (lf 1007733))) (node (node (lf 6107389979) (lf 3539321) (lf 9445795924111591833670) (lf 6107389979)) (node (lf 16711688377) (lf 9150620983040286703660) (lf 16711688377) (lf 16711688377)) (node (lf 139103322218701) (lf 14898937907) (lf 139103322218701) (lf 139103322218701)) (node (lf 8523833435) (lf 8117261028144852451348) (lf 8523833435) (lf 8523833435))) (node (node (lf 55528894308389) (lf 1080958476085649452) (lf 55528894308389) (lf 55528894308389)) (node (lf 1614019) (lf 9298276037806919712880) (lf 1614019) (lf 1614019)) (node (lf 59930162520133) (lf 11006148616) (lf 59930162520133) (lf 59930162520133)) (node (lf 70927023743041) (lf 7305649328194964455450) (lf 70927023743041) (lf 70927023743041)))) (node (node (node (lf 2483200005) (lf 3244331) (lf 8707854084876131860516) (lf 2483200005)) (node (lf 15906218125) (lf 1144037459110920203) (lf 15906218125) (lf 15906218125)) (node (lf 1513271053890756680) (lf 990890334245060628) (lf 1513271053890756680) (lf 1513271053890756680)) (node (lf 1957999) (lf 7305649320498383061004) (lf 1957999) (lf 1957999))) (node (node (lf 10403111059) (lf 3539287) (lf 122057602613296) (lf 10403111059)) (node (lf 11363716797751741530148) (lf 8265096200508301541416) (lf 11363716797751741530148) (lf 11363716797751741530148)) (node (lf 16711950549) (lf 16577331248) (lf 16711950549) (lf 16711950549)) (node (lf 2056371) (lf 7231817309306648477710) (lf 2056371) (lf 2056371))) (node (node (lf 761869) (lf 109964249595915) (lf 8781650099156684619868) (lf 761869)) (node (lf 12550840493) (lf 8855337977568157040698) (lf 12550840493) (lf 12550840493)) (node (lf 69825364418591) (lf 882782497342062600) (lf 69825364418591) (lf 69825364418591)) (node (lf 14020102025499227619436) (lf 990873288056324116) (lf 14020102025499227619436) (lf 14020102025499227619436))) (node (node (lf 8412490009117514285188) (lf 878307492533633076) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 8412670172895966150788) (lf 98417296834568) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 134705543946405) (lf 11811553288) (lf 134705543946405) (lf 134705543946405)) (node (lf 141304359002305) (lf 96767358402586) (lf 141304359002305) (lf 141304359002305)))) (node (node (node (lf 4764917767) (lf 3506485) (lf 999906875724562474) (lf 4764917767)) (node (lf 91277957943850287122169894) (lf 1135043458626453624) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 64327672045637) (lf 882803943590625306) (lf 64327672045637) (lf 64327672045637)) (node (lf 140203907735727) (lf 7305703363693911605260) (lf 140203907735727) (lf 140203907735727))) (node (node (lf 954846693886673028) (lf 3359079) (lf 1153029265336959044) (lf 954846693886673028)) (node (lf 1515699) (lf 8855274919476792344620) (lf 1515699) (lf 1515699)) (node (lf 6376104027) (lf 990900775847247923) (lf 6376104027) (lf 6376104027)) (node (lf 16712114389) (lf 8707655914397899292686) (lf 16712114389) (lf 16712114389))) (node (node (lf 122608365592731) (lf 878307491057238046) (lf 122608365592731) (lf 122608365592731)) (node (lf 4228341807) (lf 9372081002112122585152) (lf 4228341807) (lf 4228341807)) (node (lf 9371954918371161194654) (lf 9529573384) (lf 9371954918371161194654) (lf 9371954918371161194654)) (node (lf 17249050845) (lf 8191237155624174780436) (lf 17249050845) (lf 17249050845))) (node (node (lf 15503581351) (lf 954870336271843392) (lf 15503581351) (lf 15503581351)) (node (lf 44535120437257) (lf 135805524606984) (lf 44535120437257) (lf 44535120437257)) (node (lf 1108016365720846534) (lf 120952453726216) (lf 1108016365720846534) (lf 1108016365720846534)) (node (lf 9482770506747171700928) (lf 1071941381092147226) (lf 9482770506747171700928) (lf 9482770506747171700928))))) (node (node (node (node (lf 548871) (lf 3227913) (lf 792723699739787300) (lf 548871)) (node (lf 32438747504683) (lf 1144024264971190283) (lf 32438747504683) (lf 32438747504683)) (node (lf 8634058124478226382986) (lf 1071933684510515212) (lf 8634058124478226382986) (lf 8634058124478226382986)) (node (lf 62129722712165) (lf 6051171644292049518604) (lf 62129722712165) (lf 62129722712165))) (node (node (lf 1171595) (lf 3342661) (lf 1071977664975962154) (lf 1171595)) (node (lf 11216124826914795126824) (lf 7895981169550786134046) (lf 11216124826914795126824) (lf 11216124826914795126824)) (node (lf 121510330671253) (lf 90165322604580) (lf 121510330671253) (lf 121510330671253)) (node (lf 70926083956785) (lf 990868890010124300) (lf 70926083956785) (lf 70926083956785))) (node (node (lf 1253401) (lf 3391859) (lf 120959567364166) (lf 1253401)) (node (lf 4362543145) (lf 8412679162496524402732) (lf 4362543145) (lf 4362543145)) (node (lf 1810525) (lf 999920069864292403) (lf 1810525) (lf 1810525)) (node (lf 1693419988264583224) (lf 8707863079980758712334) (lf 1693419988264583224) (lf 1693419988264583224))) (node (node (lf 2885984291) (lf 1080956277062393896) (lf 2885984291) (lf 2885984291)) (node (lf 12953575601) (lf 9298276022413756923988) (lf 12953575601) (lf 12953575601)) (node (lf 1859683) (lf 990876586591076360) (lf 1859683) (lf 1859683)) (node (lf 9445881521099733975230) (lf 8781641052375011262484) (lf 9445881521099733975230) (lf 9445881521099733975230)))) (node (node (node (lf 1335443) (lf 3277089) (lf 108862657576996) (lf 1335443)) (node (lf 59926403915789) (lf 1117010368419266646) (lf 59926403915789) (lf 59926403915789)) (node (lf 6375989263) (lf 81367283351572) (lf 6375989263) (lf 6375989263)) (node (lf 132507057823917) (lf 693631311247785996) (lf 132507057823917) (lf 132507057823917))) (node (node (lf 1163404) (lf 3342673) (lf 8191246178216592326704) (lf 1163404)) (node (lf 16174817457) (lf 6862963506918730334248) (lf 16174817457) (lf 16174817457)) (node (lf 9076798001593970114710) (lf 135804450734122) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 1007667) (lf 130851279847436) (lf 1007667) (lf 1007667))) (node (node (lf 981871590588432522) (lf 3391869) (lf 1071977664975962192) (lf 981871590588432522)) (node (lf 9150449853405299277976) (lf 9372026947921477763116) (lf 9150449853405299277976) (lf 9150449853405299277976)) (node (lf 1135030266232520908) (lf 15972810803) (lf 1135030266232520908) (lf 1135030266232520908)) (node (lf 16980599019) (lf 7231862348601457147924) (lf 16980599019) (lf 16980599019))) (node (node (lf 88255274414894044026257412) (lf 1135014320024813612) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 1613893) (lf 16576307208) (lf 1613893) (lf 1613893)) (node (lf 64328745918501) (lf 107756703268872) (lf 64328745918501) (lf 64328745918501)) (node (lf 70926889590849) (lf 90170288537626) (lf 70926889590849) (lf 70926889590849)))) (node (node (node (lf 11074117765) (lf 3457325) (lf 8781650068370359042084) (lf 11074117765)) (node (lf 26941189349391) (lf 1080989267981631588) (lf 26941189349391) (lf 26941189349391)) (node (lf 5839151123) (lf 9933086740) (lf 5839151123) (lf 5839151123)) (node (lf 62129856897071) (lf 90169349013516) (lf 62129856897071) (lf 62129856897071))) (node (node (lf 1220629) (lf 3195229) (lf 140749300564016) (lf 1220629)) (node (lf 12416622741) (lf 8855446054063609479208) (lf 12416622741) (lf 12416622741)) (node (lf 16711852185) (lf 990899682174271556) (lf 16711852185) (lf 16711852185)) (node (lf 8389599349) (lf 8117306060842591354894) (lf 8389599349) (lf 8389599349))) (node (node (lf 6375596059) (lf 774702703288090648) (lf 140752253354076) (lf 6375596059)) (node (lf 16980123829) (lf 9298239979323086733370) (lf 16980123829) (lf 16980123829)) (node (lf 105785658228184424395685918) (lf 999876089398525960) (lf 105785658228184424395685918) (lf 105785658228184424395685918)) (node (lf 14020102025498824900700) (lf 1071938082556952596) (lf 14020102025498824900700) (lf 14020102025498824900700))) (node (node (lf 1368103) (lf 1026927929504596020) (lf 1368103) (lf 1368103)) (node (lf 98530627489893313900199942) (lf 107764152565768) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 1099004218327990436) (lf 990899676335603720) (lf 1099004218327990436) (lf 1099004218327990436)) (node (lf 141304358904001) (lf 8117450182627737239578) (lf 141304358904001) (lf 141304358904001)))) (node (node (node (lf 13355835527) (lf 3424567) (lf 1153029265336860714) (lf 13355835527)) (node (lf 105015240155279) (lf 7084261376612771282968) (lf 105015240155279) (lf 105015240155279)) (node (lf 12544308434414017740820) (lf 84667764465690) (lf 12544308434414017740820) (lf 12544308434414017740820)) (node (lf 9372026984762366017742) (lf 8707655913298387664908) (lf 9372026984762366017742) (lf 9372026984762366017742))) (node (node (lf 954862087250813060) (lf 3506535) (lf 8781641078763290329156) (lf 954862087250813060)) (node (lf 2023609) (lf 7379562415175108132908) (lf 2023609) (lf 2023609)) (node (lf 6376087635) (lf 13288128563) (lf 6376087635) (lf 6376087635)) (node (lf 16980549813) (lf 107761669537806) (lf 16980549813) (lf 16980549813))) (node (node (lf 999886538786652302) (lf 1008893184392585246) (lf 999886538786652302) (lf 999886538786652302)) (node (lf 8523341871) (lf 9371900862525073948744) (lf 8523341871) (lf 8523341871)) (node (lf 1843297) (lf 693635708220506120) (lf 1843297) (lf 1843297)) (node (lf 16980484317) (lf 9445615752638705991700) (lf 16980484317) (lf 16980484317))) (node (node (lf 22542605918217) (lf 1026927930309902400) (lf 22542605918217) (lf 22542605918217)) (node (lf 876635) (lf 140754065293320) (lf 876635) (lf 876635)) (node (lf 1925227) (lf 130849266335752) (lf 1925227) (lf 1925227)) (node (lf 9482761497348356702400) (lf 8781641055673546145818) (lf 9482761497348356702400) (lf 9482761497348356702400))))) (node (node (node (node (lf 1106053) (lf 3244301) (lf 8781442902787499622436) (lf 1106053)) (node (lf 90068884532266470469812234) (lf 1008922874092453972) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 15906611405) (lf 806229005224329230) (lf 15906611405) (lf 15906611405)) (node (lf 62129722662957) (lf 8781289767206029213708) (lf 62129722662957) (lf 62129722662957))) (node (node (lf 11610988677) (lf 3342663) (lf 1153043558988234794) (lf 11610988677)) (node (lf 11879702701) (lf 9297933719155262193694) (lf 11879702701) (lf 11879702701)) (node (lf 1761367) (lf 11006271524) (lf 1761367) (lf 1761367)) (node (lf 132507192107185) (lf 1071933684510752780) (lf 132507192107185) (lf 132507192107185))) (node (node (lf 3825410057) (lf 3539315) (lf 122059079008326) (lf 3825410057)) (node (lf 8120639529) (lf 8412724198492798189612) (lf 8120639529) (lf 8120639529)) (node (lf 6510321749) (lf 14764925020) (lf 6510321749) (lf 6510321749)) (node (lf 17249018041) (lf 130851414065166) (lf 17249018041) (lf 17249018041))) (node (node (lf 15235063971) (lf 1144021519011135528) (lf 15235063971) (lf 15235063971)) (node (lf 17248559289) (lf 9298185957018279116896) (lf 17248559289) (lf 17248559289)) (node (lf 15504023779) (lf 1071941381091704840) (lf 15504023779) (lf 15504023779)) (node (lf 70927023841401) (lf 8781650059574266019860) (lf 70927023841401) (lf 70927023841401)))) (node (node (node (lf 1089541) (lf 3309861) (lf 990882084149657636) (lf 1089541)) (node (lf 97318390243469) (lf 1026943873429831776) (lf 97318390243469) (lf 97318390243469)) (node (lf 13893165199) (lf 792714906264010772) (lf 13893165199) (lf 13893165199)) (node (lf 139104127590573) (lf 8117261023746805940236) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 1441932) (lf 3473749) (lf 990888681219424304) (lf 1441932)) (node (lf 483379) (lf 8412490009113151242280) (lf 483379) (lf 483379)) (node (lf 14430150809) (lf 130849266098218) (lf 14430150809) (lf 14430150809)) (node (lf 111830139851395718072385586) (lf 666610812995141646) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 221205) (lf 3539325) (lf 15838576720) (lf 221205)) (node (lf 11585104751532957909018) (lf 8265042160611307880494) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 53332690034775) (lf 17181892736) (lf 53332690034775) (lf 53332690034775)) (node (lf 17114816731) (lf 8191093040436098662420) (lf 17114816731) (lf 17114816731))) (node (node (lf 125906229436579) (lf 900827139535339566) (lf 125906229436579) (lf 125906229436579)) (node (lf 11953940559313576148996) (lf 2023475) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 13134604257418382426148) (lf 122052099260424) (lf 13134604257418382426148) (lf 13134604257418382426148)) (node (lf 70926621089889) (lf 84667764391962) (lf 70926621089889) (lf 70926621089889)))) (node (node (node (lf 13221798021) (lf 3211569) (lf 9445795905419894161444) (lf 13221798021)) (node (lf 61026184060943) (lf 1080990367493259366) (lf 61026184060943) (lf 61026184060943)) (node (lf 14295916691) (lf 1062930883906732052) (lf 14295916691) (lf 14295916691)) (node (lf 110621361578709332567834702) (lf 882782497342308364) (lf 110621361578709332567834702) (lf 110621361578709332567834702))) (node (node (lf 3556974613) (lf 3318163) (lf 8707755023276515573828) (lf 3556974613)) (node (lf 12148056213) (lf 7822203208151649861676) (lf 12148056213) (lf 12148056213)) (node (lf 16711753881) (lf 13154312260) (lf 16711753881) (lf 16711753881)) (node (lf 8389566565) (lf 882783596853936142) (lf 8389566565) (lf 8389566565))) (node (node (lf 6375858207) (lf 900827138058944536) (lf 130856782774366) (lf 6375858207)) (node (lf 1135012671697354924) (lf 9150593972437638709312) (lf 1135012671697354924) (lf 1135012671697354924)) (node (lf 123710025162911) (lf 666610811518697480) (lf 123710025162911) (lf 123710025162911)) (node (lf 139105067180253) (lf 8117360107336654782484) (lf 139105067180253) (lf 139105067180253))) (node (node (lf 6912598055) (lf 1144021519816441908) (lf 6912598055) (lf 6912598055)) (node (lf 7896134315035445444742) (lf 120958292295688) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 61029808365639) (lf 1071964470836232200) (lf 61029808365639) (lf 61029808365639)) (node (lf 141304224751809) (lf 8781532969282489057306) (lf 141304224751809) (lf 141304224751809)))) (node (node (node (lf 22541666164743) (lf 3359035) (lf 13288128554) (lf 22541666164743)) (node (lf 855780697969049742) (lf 6862945483724127797272) (lf 855780697969049742) (lf 855780697969049742)) (node (lf 14295916741) (lf 999883785980239898) (lf 14295916741) (lf 14295916741)) (node (lf 9372026984762097385646) (lf 8117450174931155845132) (lf 9372026984762097385646) (lf 9372026984762097385646))) (node (node (lf 5838659603) (lf 3244397) (lf 8781650085962545086532) (lf 5838659603)) (node (lf 1564839) (lf 8412616112101741101100) (lf 1564839) (lf 1564839)) (node (lf 8255135771) (lf 1153030368271532102) (lf 8255135771) (lf 8255135771)) (node (lf 9298276040562678857908) (lf 8191246159524894654478) (lf 9298276040562678857908) (lf 9298276040562678857908))) (node (node (lf 253977) (lf 878296496611885096) (lf 253977) (lf 253977)) (node (lf 12953575583) (lf 9150593976835685220424) (lf 12953575583) (lf 12953575583)) (node (lf 70925010329681) (lf 891794094777597960) (lf 70925010329681) (lf 70925010329681)) (node (lf 69827243663455) (lf 108861583835156) (lf 69827243663455) (lf 69827243663455))) (node (node (lf 31339370061833) (lf 1116998270033264704) (lf 31339370061833) (lf 31339370061833)) (node (lf 1794253) (lf 891789696731340812) (lf 1794253) (lf 1794253)) (node (lf 7449960547) (lf 1071977664975962120) (lf 7449960547) (lf 7449960547)) (node (lf 3252619) (lf 130852219371546) (lf 3252619) (lf 3252619))))) (node (node (node (node (lf 1597573) (lf 3211535) (lf 8117450188125295378468) (lf 1597573)) (node (lf 26941055131661) (lf 1080980471888609364) (lf 26941055131661) (lf 26941055131661)) (node (lf 5436465223) (lf 999877188910473230) (lf 5436465223) (lf 5436465223)) (node (lf 13429734148749317144620) (lf 7231790286609372577804) (lf 13429734148749317144620) (lf 13429734148749317144620))) (node (node (lf 9961593097067773902854) (lf 3260747) (lf 7305793455477668479024) (lf 9961593097067773902854)) (node (lf 132504104607919) (lf 8855337962174994251806) (lf 132504104607919) (lf 132504104607919)) (node (lf 12618104422856248573974) (lf 1062947929356861476) (lf 12618104422856248573974) (lf 12618104422856248573974)) (node (lf 132507124990128) (lf 8707854071681992327180) (lf 132507124990128) (lf 132507124990128))) (node (node (lf 101165338640532) (lf 3424633) (lf 129755660517446) (lf 101165338640532)) (node (lf 12416622745) (lf 9371954890327439704108) (lf 12416622745) (lf 12416622745)) (node (lf 123709890978005) (lf 1071977665580089436) (lf 123709890978005) (lf 123709890978005)) (node (lf 8389615723) (lf 6493947549655459119124) (lf 8389615723) (lf 8389615723))) (node (node (lf 55528088969251) (lf 900827139401121836) (lf 55528088969251) (lf 55528088969251)) (node (lf 1597507) (lf 9372026976508780085344) (lf 1597507) (lf 1597507)) (node (lf 15504007331) (lf 891802890870751240) (lf 15504007331) (lf 15504007331)) (node (lf 70927023808625) (lf 8781713109969049321492) (lf 70927023808625) (lf 70927023808625)))) (node (node (node (lf 4630585349) (lf 3424553) (lf 1071946878650286116) (lf 4630585349)) (node (lf 130304007577741) (lf 1117015862219309152) (lf 130304007577741) (lf 130304007577741)) (node (lf 12396716473473078771784) (lf 1112497969544347668) (lf 12396716473473078771784) (lf 12396716473473078771784)) (node (lf 8855504637150434525356) (lf 9445426597056309575692) (lf 8855504637150434525356) (lf 8855504637150434525356))) (node (node (lf 82814444134824463330082835) (lf 3408215) (lf 8191345257408394657840) (lf 82814444134824463330082835)) (node (lf 1532083) (lf 8412580081105698816040) (lf 1532083) (lf 1532083)) (node (lf 16711868617) (lf 990888683031461936) (lf 16711868617) (lf 16711868617)) (node (lf 2056439) (lf 8707529813608332689422) (lf 2056439) (lf 2056439))) (node (node (lf 6241345557) (lf 3441023) (lf 1153051255569743952) (lf 6241345557)) (node (lf 1126004372998078618) (lf 9371954891426951331886) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 69825498701855) (lf 693631310173929480) (lf 69825498701855) (lf 69825498701855)) (node (lf 70926889607277) (lf 792714901499232276) (lf 70926889607277) (lf 70926889607277))) (node (node (lf 125906229502117) (lf 1080971124630487086) (lf 125906229502117) (lf 125906229502117)) (node (lf 8412670172896167502018) (lf 98415820259336) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 125909316706469) (lf 140746078633992) (lf 125909316706469) (lf 125909316706469)) (node (lf 116061638510497148122693696) (lf 7231916395095520575514) (lf 116061638510497148122693696) (lf 116061638510497148122693696)))) (node (node (node (lf 1543577607) (lf 3375413) (lf 1062946276330831914) (lf 1543577607)) (node (lf 61027123585067) (lf 1117024658312331376) (lf 61027123585067) (lf 61027123585067)) (node (lf 8043744303020015894674) (lf 84665818234906) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 110621361574202983892762670) (lf 9395585036) (lf 110621361574202983892762670) (lf 110621361574202983892762670))) (node (node (lf 99516071190675) (lf 3391845) (lf 999906875724660804) (lf 99516071190675)) (node (lf 516147) (lf 7379508371979579588652) (lf 516147) (lf 516147)) (node (lf 1117010369560772760) (lf 1112519962998456388) (lf 1117010369560772760) (lf 1117010369560772760)) (node (lf 7852564533) (lf 9529802766) (lf 7852564533) (lf 7852564533))) (node (node (lf 87421577519247) (lf 1080971123154092056) (lf 140753327095916) (lf 87421577519247)) (node (lf 138551351476396) (lf 9298239982621621616704) (lf 138551351476396) (lf 138551351476396)) (node (lf 140202699612319) (lf 792711602964119560) (lf 140202699612319) (lf 140202699612319)) (node (lf 141304224719069) (lf 9445525680646158417940) (lf 141304224719069) (lf 141304224719069))) (node (node (lf 15503532199) (lf 1116999922454822970) (lf 15503532199) (lf 15503532199)) (node (lf 1646665) (lf 1466376) (lf 1646665) (lf 1646665)) (node (lf 13208400242012120989734) (lf 999907975236206600) (lf 13208400242012120989734) (lf 13208400242012120989734)) (node (lf 141303956250817) (lf 9445624763136495632410) (lf 141303956250817) (lf 141303956250817)))) (node (node (node (lf 9740205152082650513412) (lf 3350935) (lf 122052099571754) (lf 9740205152082650513412)) (node (lf 1450033) (lf 8855211858086892765208) (lf 1450033) (lf 1450033)) (node (lf 117112149942421) (lf 16577151002) (lf 117112149942421) (lf 117112149942421)) (node (lf 62129856946257) (lf 8781532961585907662860) (lf 62129856946257) (lf 62129856946257))) (node (node (lf 10671562903) (lf 3211631) (lf 8781713136357328388164) (lf 10671562903)) (node (lf 2023591) (lf 7896161321232462676012) (lf 2023591) (lf 2023591)) (node (lf 16846135515) (lf 655411) (lf 16846135515) (lf 16846135515)) (node (lf 974935) (lf 990869989521752078) (lf 974935) (lf 974935))) (node (node (lf 6509813785) (lf 900812289282998283) (lf 6509813785) (lf 6509813785)) (node (lf 17114325179) (lf 9371972920119112007752) (lf 17114325179) (lf 17114325179)) (node (lf 6510321745) (lf 9932275720) (lf 6510321745) (lf 6510321745)) (node (lf 115457138711704186634616894) (lf 990873288056635412) (lf 115457138711704186634616894) (lf 115457138711704186634616894))) (node (node (lf 97318121824421) (lf 954873085252239432) (lf 97318121824421) (lf 97318121824421)) (node (lf 1794255) (lf 1112510063635562508) (lf 1794255) (lf 1794255)) (node (lf 8255266859) (lf 1071978764487606280) (lf 8255266859) (lf 8255266859)) (node (lf 3514795) (lf 882795691481841700) (lf 3514795) (lf 3514795)))))))
set_option maxRecDepth 524288 in
private def p36919 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1b2a92dd25b0d954a1e9438427085244d243ac2e5110a21d295ac02f01d54ace49f891f0e154ac60538674a55f203440ac92b10294ab61d5840ea5570e9c02b83c2a4cf024493352a993da27f43d089f8a54f1cdc3c752959f3211a487c4843a52a210a952c717023a1372475c92111d5217643f885c88a7114c3654a398b0a28e2487c90f0d6d4a8e02680c301d94a8607f838102d94a7e01281c6a53b106494dc73d0a5d4a6627d852e91eb23d449588a6810711842984081810600040405297891a11ec94752959252221a460c92111814a2e27d928aa4e31e0c93852938b1614ba948c40f251f182430386caa51b1614297528b8b0e14ba944c2d106054a1e9429109085a440a942c4230842446a941c031081d4a0608780e6a4ff1e0c33a527d875a1b2a93dc2d101d549e68dc88f2903721fc40d5277890214aa93ac421222d20be480882ea4e7210c4948854919f24ac46752718b1215a2937c4fb0ad149b627d87830b0e15a2935c0910186470a934c27f016d499e0618507025d499601c8094a4c70fb48c252618e0e1c0c2b6525f87ee0fcc92ec7070e06158a92dc4830e2a137292cc03900fd495e242852ca4ab1a6433a4761894a158a3aac7550ec21b2a929c2770cf146168c28094a4a31224073524f89124936061805501cd492e1fa83fb24930b0c1608034a30b4614310524783e606aa922c42121e5490e39e862090b7235c42d52418052006c20d809aa47f0154208848f078148f60ea9162a47715fc22348f991ae23e22b5c4150135159e2b583ff0acd48e620084090ac9476e381837f23b51e3e381878ea46f01f440ec81d1252202a451c8a307e148d644488a6a4670114918c095088248be40d887f115d48b604a881700fe203e48c880ea3ef11842944939a3ee24e2915c92b11e948a6048808f06ee04240b6440386f21f3c1ce40fd8816100c07e83790ac5489e25e856c866f0adc0918336a44b0adc19b522385da0ba40b65221927624e290fc2f90739487690c8094a437207c444c92b1111486640d887f111d485e44a89191041485646889291149218e4908862a427036c1644877927621da388c6f90e2148460dd8354a41f0504790520d863a082a905c1df0bd5482670f81391e41481e07c8449093948168f682c8a2ef1c048bb5203840a0bdc1ce5201894a15928ffc329023d47f623a86caa3cb1bac315877094bf0c8c8f24a39890a14aa4f9c701065645da4f5c3830ce520b64168a3914be1eec4f9482d905a47f43db89eaa3fb1ee43dd8a38a3f70bdc174820a8e331c041958718a3231c0438c48bd8df21b4c8be870f23ee22f2434c1f905ca464441d4801900221a2164c2b5059147e6381872d0f1522ce49888b28fff1ffc08c51dd8e0a47728fbc93b123547c618b86f923e1210648588409c5f397409d8e2ea3eb1a5c05848819102247e490891ea3e70abc1ce47ff8ffe24928f8c1fd0e1e47be420890b124547b6430891ca3d70e140b64173890a03b20b7c16f05f205ca8f4c2a70d49479e26680e49107200444151e586f20e728f1cfeb02723a728f0c8c311db242c47651df8e021b948ee82eb0e310c8638086e906421c62486c2a507392016402890d0d6d20ae8e5882aa3bb165c2f54861926221828edc7390f1d21ae402886b05c920fe490883e91cf24ec47351d980f235fa8ebc449233346648be51778dc61c62484c90b12111b1e3638302947f023c04680ae81fb102c2018091011e00b401580210032159407e816c93ef1bcc16e482d93ee1ef451f45df8dfe193c1e585de8fff1ffc4165015857e405282fc2bf0e061ce436542dd857a0b72737d0a90e86428a72ace6f20be08bc72a4e6f84460894737433586ce083c39182b70669405639c91769c87405472182271ff9475604791d3811a02ca8e8c1a503f1473e473893b1075473611385f50c41472e49d88bca3931cb43c651c7844636ea8e2c19503d5470e280812e8ba71c140f1859f0bd117362e686bb0ba547065ad8b9f0f722e8a5d3cb5d174e1e745d451bf8de217221cdc32904150e4e1cd8393060546f625283d6a2e323dc445c9191115127e37f849e90a701448b8426984d20b94428892110dd0f661d483d8841b25044858852840f081c175820c81fb03fc07e8565081600d28ddc1e70b2e17a2109c08b042546e649488428fef025440b87f711160eda8dbc3a10b620eda8dac3a10b62012c1db484983c6078433947fb8ff621228d9c601081d46c602583a1076e06bc8d7c88d106f235c41b51ad8a061b2a422c92b108946ae12b919ea353467c8c3d1871089469e283840ea307010c8c18095810a02528d2c04b03e60f8c8d1c06100fd46862fd82510425467e04380a0a33b0c941ce519b8936466635b88bf232f24c44874891925222428cac6810c3d464e2fa861ea32324ec435518f908624a4409518d80ca02828bdc3850e5a45ea8c5c08b01420fb41095189925220728c3c92b103d461647c88d71031460e0d69181902e20d648c8834a2ff0d8415b820f066945f6224849aa2f71c0c2ad87c50f1d45e638281df060545de1bf833ea2eb10f40555173836606f401a5171882a0f0a336c7030cda45be0f385eca2db193c0eb8266a2d7077c2f45169895e040427151678b2216da8b2c307056a06a416351638b22176a385c6f90e15) (ReplayFast.packedGroup 6 0x84a9c6c06b00da0c0a9b0c41326c113de0b192b889eb13d427b938b88da228645c88a0a71308e40e25387a6a2103a9c2c4490b2211b42db88e3116d4e0e0ea92c112214e06224849b08da4dfe45988bea6fb46f42df92d9256e10441d38485011e10ec2c2840f0a521cbc96280c526d54dee02a9379882612241e05377a51e469a9bac11d02360c0a9b9d18701454d561d49354a6e3052c04f482f905e208a9b7c07306054db62178155013d4dae250845ea6d317c4327861ea6cf105c3b484910a614d9630091a78122469a9b1d33d0d954d862e29316a6bf017403e535d822601f297ec5310b4a4bf28c5c24f031e462a9adc7fb0ff14d6620d824526af013c04d53558c024b5a9a9c2290129486690c83b6a6a318149a7c6030d954d360a591c2a6970f4412485d50ce54b9e2fd818f25cd03be07781aaa6934adc3658605081d4d1e2fd887091a721c44695345874e104c2075343a3ba19ca9a0c4a308bd4cfe0f6807ea4a3015492852ab88264aaa998c42f26614cf6062845ea67700bc0e352ab8b8a4aaa999c22903e64ccc8cb533987a2485c8c640ef858a03a6077801b01d14cde11481f3255f499495792588777104c2dd85c107764adc2988629081d4cd628486caa55b1da43ab92b7255a1b2a98bc60104724c5a999d2af24c94c369869264a663056404f52cf80ae1714967532f882e1d8c31d49299032204c3fd918912514cb6006919ea65711a41da532980ae17141e35327a6220efa992c37f0e721e4a991c5970bd14c862db88e311394c7e127918ca63b10c41309168a63712241e353198c024c5e34b863ea5d310c49745315a5b60ed2989c6050c064c4623b84870d954c3e4488886a61b01141f19197261706941db5309809a03b2983c7830ac54c1647c87f8a607040c0838034a603462404f52ff903e027a97ec73d0c454b36028841925994bee3788494a5f3063c10951a78872469a97bc5e107860f0497ac6f10b954bce25283d48027211404385f5049e21c40098212a5e317d40c787fd11454bbe96d83b6a5db084c975c84b11454ba602e91aaa5cf098410952e589ce228a971c43700de4b8612480aaa5bf065401a52c788fe1b2a962c5bf0b8e1b2a95ec46907714a1e37292858b2e172a936c9030cb148f62ea87730cad481e061812ea37b104402a848f078d468602e809ea2fb10d41eb516980ba467a8b1c43700de02aa4a2c0c301cd24ee12b918c926300bc072492f8be2095c32d492b80ba204c8c4919e9253467c0068212924300e496247f7808a1fda48cc70722d1245e20f92bc922b0e8496349138dfe481a488c6fd2479243e21991bc8423022c10842178116085a485c6fd22c5177637e85dc8bb71bf42ed43b587420ed210cc08b04310856045821491fb022c8d043b987420ee21d9c3a107650ede1d083b689371bfc24d48e18dfe45f2386c6f90e191c3e37c870e893b1bfc24e477f8df61dfa3bdc6fb0ef51df637d877c879b0e8c1e643d187460f42051c08701450b1e15a82c685970ad4165409f810e027a1e7c3a3079d236e943841f2509221621c926c8fe722143f9487d910a21f244fc921113d20264908808900f248440348b59242238243fc92111691ff643f87fc909721fc425483990fe20e2413c87f104d21c64958870802b24ac00a4833925620ca462c8db118922e646d88b891c7242c471484f9216213a46fc931121d22664988898817f24c405f48d7926224ba468c93111bd21e64988878913724ec44d4069927601a2466c8d712891fd648c87f4912b246444a486d925221b23f8c9290fe1232e49488fc919324a446846b7922e1ada450c9150d6d227e48886b6913b244c35b44f9919a13e244dc8c909f1226646584f887e3227c1f84873913a0fc2438c89b07e121be45083f090db22641f842e590e60b92414c87105c9202643782e4900721b417240bf905202fa034c80300d1201e40380688fe7202403440158fe600523fec7fd00291fe63fc80148feb1fd400a47f18fe200528c6c42b010e46322b5c08d0ad5482e382920aa3931c0c8e451c38122470a8ddc705237504c60488130825b02440964133812204ca09ac09102690f761d483dc87ab0ea41ea5175811e45d2055c08f01551e2e381878a867f0afc19f47938e061e4a3c6c7030f1904be048812e88bf0eac22f409b811a026a1e0c3a707811e463818790819b0b0c06645eb8e0a17aa8b7c70522dd17b638285ec8bcf1c142f351658dbe45928b5c70522d517a638285e887b70ea41ed43d787520f5a2d1c3ad0b450efe1d383be878f0e9c1e343c5874e0f121e1c3a70785066e160819a895f1c1c25752d9874e4b6291fc3a7247d1f4e3e989f290a70e9c429490188c214aa46ac90111a94b762f281eaa5b7222440652d980ae104424685c7078d4b5e21a840ea56f13fc95b52d587520fa491f5277882249da900c43324014b4e13591c4a5a31cf4296490391ae240a967c411259b0e9c24083c6a5971dd432d52c9887a09cc33940a180ca021c1d1880d103e224c03e807f013e02841e780f506da074c96252c7808a08bc2d887f6a58b496403e92c3862a21a2960d1cf03f14afe8b8861e902321fc40852bd87ca110a95dc3a70822120402b83c0a32f018492c41cd85ca1adc8cb886c838b073400e81c4a573057c18152b789fa)) (q (ReplayFast.packedGroup 6 0x174980807e82e70af41618172a9ef14f49c054f59a0a53ce1f08cf0a5df00fc97794eea9e31d7c2e554ef87ce00fc03e54ed808a0252a75c425233d48de212805d246e467aa74cbdf07ce3352984c2bd05864c22a73c03f007a322aa72c7670a59538e9f5870ca9c3229422154df8b6239eaa6ec69528cd536e0828034a9b317841ee54d788120ffca6ac7050e0619e2a69ce4f0b623ab249ec71d28de1d2446b893ca9a3109405154cf884a110aa66d2350885532e02483b4a99335fc7b483e71f05531e20483f70d2a18ea9e8c6d527a1531643b892ca987011490e83b4a983107c22154bf88120ffca5ec7050e0619baa5dc05d00fd2d1e02980e48fef0e843fb4a9f968e048c54f54b987821742a5bc5f1084621b2a5ac68d088949563c19254a967052c24b854ea963052c2b254afa92a0f84a51c8a711124caa931d4a324c64112a56d3fb294d526e2c4949aa94705140a3813b1e72393c7d7841b082a4144811903b0742401c04585f52946412c21094ab114e529447d54a3a7f63b4c21294a5294552ae273842110e152a680393e181164f82a51d263208a528ca53c13b1f5d528e931904511f6229c444932b1e7222948c483f727f6481c769814b2342369a931c4170832104481d90511c9e408ca5190550d12498c81d8411204652961f38da6a947106472783f70b161d9c92b948982863ce2931d48924c5528625a83d6a93f205c40a888b114e0ed422084610ade14b2299c06507a114b629683f70a655276a448094a9371294983549980ca0f3aa4bd22f0889248601c805d22d2027c92c807d06da03cc14081d3124152561f088faa9270b3c0725491843e0842968c5f5042d498e0228095102a229c40b888b07ee0ed4223844308c215bc9689262a91f01841e7548da46a0ed2a45c01700461404099809b069614baa44c227200d2276420889ca90f07540fd46458642070a31ec63d07f219128f8c07923e152160ed8204a907141c09841e1806a49240f083028e5f1cbc398840ea6f301541f49378a903029c0ba547f86de1df2a3ec017004a072aa3dc3e1088151e61d38411081d51de1d083e70fed51d636a870ea8e71ca491254718db2146c3a4546f8e3a1df2188c6d90622484a3e1c7c30706199c8e4546d87da22a4221546b8d1a245aa34c425088650848cf54678c021902a32c72d0f1d4e0e40b8815111646dc9c183b6a8c713ec21c840ea8c31d5c9db545f808608bc04a545d8d2e10f4339545b912a245aa2cc45f269d515e2c59414a537139494d545585760052a29c891101e466aa28c45f26a1513e295853309ca1cf443688f30c41241e3488907289b23ac460944b8bb61ac424d54498802511e91c8563070a1e32a22c19103ae084a0c9c015031e064c0c8883ca7070184406889300fa01fc1e883152705510e4079280a3370184273919aa883210443253bfa77e481a41ec1f9107a16daa1fc061007e2034453807d030a1102a1ec52b019612e422f543b89f6503aa1cc4090c7d50de280852a907b234441e5435881214aaa19c881071950c62c39306a85f013404d535d80764d72a16c47509064d42963c493258d50aea0d8440a8531404099530788724c1a980d30110154f4e4228815010a17d41138871012a139400393d30265049e4228815010a17d41138871012a049c0038216a69f191431f872f269d509e0c78014a84b4c0445254238afe0534212941f0881508641388aea83f22948c491a0a83b08dc04d52f1817613b497852ff81764bfa47dc57f088120e641c88faa83720444575419802a505e05f8802a82b1d8c29453898b8a4e22a09d3130c7d50460c781ac912b2254454540f8876159299ed33d251d50369178094a81713b443854098082025242ad18910a946ae1279189237246aca03c00d27ad4f6e1d493da9087012c42191b6a80b141c0ba540391120ed2a00c6010ce94fde216868127ed4ffe41388a2a7fb00fc21583e32342486e90d83b6a7f7059493353f989a649da9fbc25124db49b443753f5876e22344478837102206b49f9c00d00fd4fc639e8642a35f46bc0d653ef86ce09a29a3c429268d4fb62828503276d4fae43a8926a7d3012c2d883b8a7cf17d443653e580ca10ac04f53e389520f5a940c03f076a4a0403e519b89d613a401f83e3079e01f407a919aa5031184940519b876a0edc1e783d108ce16448cd4a3989f628e29f0c5f510e14f7e3c1866ea75b12249d653dd8a96125c1eb53db886a4a429ecc25701454f5e2fa822104254f562fa8212a7a70cc410b51ab886246aa9e8c30d0e194f3e130918ca79b13ec25293c9081e4f2e2ce83dca79312942f483dca78f14bc29586ed0e5e1b2a9e2c4fb094a16141ee86690ac54f0e295846107690dfe39c837f0f194f0602e804926ba4b6c99553bf86fa04ca995c04926554ef646b8746a777142c28493b6a77318243039310a76f16ec2e086caa76b4b9c8c3918ca767240c41253b1829a46829d7c481275b0fa41e052ff81120e8c032814d002a4bfa9d5c1e30b3e066a9d4c5b123294e9e2c28528a74b1da42418530a32b17c48ca53a38dd6172a9d0c42d10d94e7e23e9350a73b13ec9cdc5850a554e660b4816b06054e5e0618132802302e400880ed058a06ba9cac1b700694e4e912887d0d6d4e462c58528a4f7047493d538f8bf6) (q (ReplayFast.packedGroup 6 0x98410c88470ff621144458819104a21bc47f80950146196c11181250a8a14c444d846111ba16dc1dc56378ede105c11e80450742021c15b82b90c8619042d286971a5e10c465882610bf6086442387fb1116209443783b901460494b1b5647856e0ae410bc5fb042d59162b7852eac8701141d082bb05721fc4443808381060ee2b20d63b088556de20b95b6ac7f0f7ca8d563d8a024b5a8c7d18f042d58ee91a83b6ac7303fc0ba563788c2587c63c56358e7a14c2a48c0452922463cab65633828e344ab18c31b073958be3b7961eac5b1a0432c465389ce152a325c4e70ae2192c3299581242a1532b15c2610431524e08e9492ab171bcc2e449eb93d619ba8b5c59722d532de029958a994332841118cb6ac530ae415a8043035d524615b82b9049e52423fec4250742021c15d82b900ba0f9c01f84430ffa22ba2b5c0510ad5491e15c82b5248d589e27f93b6ac4b0184a7754a3a94623eab11c41f07ca557a9d4c22b2751588627d93a6ac3f1404298561d8b4a4c62307c60f10d9586e219840eac330f848da5407914a46244538845049e501cac4561781be00d2290c521081d58562108571088158162109604a5134b7c944538b80ba4db293ec3ab24f91c962a6859308921c949c55239875210dc27d8585094a103c91c85630a524f140b591c8a503030c9405613848a190aab3c06126b94a46ab38916835b01ec00681ac8a3f0e9c23d851f25215846037890eac1f108c33f8442ac1b0e8c273842710d9582e2ad878ea637015498d56098baa557a9eec42f27b94ca62099328a75f10449d7541f884a507c47d5607883250da8d7d1af076d462e0f9821d00ba00f48c5807eac0b15e4220560380a21204aa1559182aa10bc2ba84e72b21580621288faabff1184ab1518b901646244068845231519de27393a08ce319dc2008670a3db57648f693d0abfb106c04d55fb818604b296fc3a900e64b7aafcc5cf0826172a1dec3bd0b92105c24a55f78f22476c1bc835aabeb1c8c3a455f38dbe0b22af8c53d2a8957be06e85172a5957b60eb864f121557ae30d8746abd31b44af3c3170e19579618b8710abc714643a45181831e4602af0c4cf01c91fe641b87f8abbf1b3c38655dd83a607e2aedc6db0591576636a82c6a543024404792a0a60b17d40c793050c3d575e1178227200557563919224aba70e0c3c855d18f3a573e38e877e86f70dec19f52f1808e4bc2ae6c70d0e92572e46b891ca6e710c49b992e6ab9348d42225181812a46040d755c78eae561aae2c5a508c20ee2ae1c7670a5d5706394877ea9f71a5ca7d55bf863a1bcc0dd82dca69710ac9a54a438486190a511c3530a61285e5118a430a36285aaded221107556ee41d806310d556e6407807aab6f1dbc3204a238a2e1464511496b8a7614fc4b55591ab22152a46cc82711b156d6147830f052156ce0c788fca6a7010c9a955a18ebe5682ad8c76d0d9556be0378034ab5b12a42f2830290ab4ba412b8854aa1710bca85485590aa0a3aad2c04f2b4956ae365928f075a518aad4c57f0889569e2038678ab4b090404d55a3a836111aad0c7530d95563603083e52b1a245aaa9c1132aa5561603788ad2b0a240c1f78656a5e710cc979559f894a54eaacec4070069018e0318151013d4c06980807ca53f005c94f559b904a240c32d5599804a174c1ec55978cb256564258904ab27165c2f3559191b2209c04f558f884a0174221958da83601faac5c2d703855626127919eab0f170c2de86caab0b10dc45688a5120623242a685490296125c05583dd0492175432e55838ee61972ac0c5712aff1084222557d84c248daa1fc41f287d50e61fb943885970c34165557b856e0da443a557983aa17762c885dca9f30554a7c557782a64682abac43d00de17841ec5573884619fc22252838122142c19e9282aae300c4099549988565262ab7c423088555b610f8094aad717c42fc9320a69701948c488912696467a8dbc04b236e22343fd88f90b62063c11285f523624b4431182c506621cf41ae556984421a342fa84452acf23d430f5565807e0f9c1da5563808a0ed29eec4e7119246242ba936d02aa016c9ee5499912246240329499013e125ca585561a88a242a313c4170812189c298555f80c20f42aaec73d0c39556e1168094aab3204404055578e7a020aaaac0cb08bd554e0f98080921f0ea41f4890ea41b071c0e581df24195546037954f8752243aaa6c3950561552e3b2863caa9313ec2c39414aa8f13eca2bc41728ad4fbe9f78216aa8b03e447044738a2a1b64239477b8e3a1dea9b7c07126dd550e20a83c0aa830bf4105553f924e1c3aa9ed13707c2447aa9dc4fb0866158aa9cc051078d54de02e8425285750ac03e553580c20f8c03e553388520f3a95ac053256a072aa98c1f923de1c3aa97c0ad1d5954b6224846caa571a3c22352d787524b5aa94c26f2391549e02e842523422074a775525a8360202a91c06f2a4310dc1eb5283a50604caa8fc3e9077d54761f38440aa37108c3438442aa330f7c221551787be5422a8ac411078d544e48d870caa23014c075802f0391543e2159498aa1b1094220550b82b24682a84c411077d541e3b7876d0b91541629286ed0ee1540e2ad83850f2154067698eef0b623c52a7fc419013553f69628057078d53ee11c9466a9f3) (ReplayFast.packedGroup 6 0x30c02982d701d9020e285933480d30b7c5dc8cff0ede105c28785a50106151435a82e305760b8435482b9008a0e8404285510fe61abc40988170fe2222c1dc83b707ce0f840348c79116204f423646af808a1aba3f9c5a50ede105c022961f08c20ee4447881b0d5f55b4658455197d6587c2428bb485bf31c45dc8d350b4a020c2a286b505c60aec35782e105be0adc15c8045074202146438c8f1032204c40b87fb11921fc4445805b076e0f9c1f088070fe624fc463849d1962087c5db88fd04220fb41f78d2f049210f4055814b02ca349c2a585510aee1df2647c0452ada051c6544c87828e32f2641c5792afd31de21195a898bf0ed4622d235088d2ee60419633082e1dbc32185ef17722fac5db8c2f8272317a5f5c13918c52ee63b784172c3e12145da8bb7028630ba5dbc2b70572011410f918f2ad92ed60a18c34975f0fdc2048642915f0f7caa7484ba45e55b2159c8a72b01020e0418c228413212c457412b803e00cc0e1408381061a6c34b82ad05420abc15985a50c4a18ac316820906b604e463c83390b4a34bc095916319dd04ae04780a9014a04e463c815f06be04ac16681b7081e2fac0f583a92b2508260478209075210dc8b18139081e31e40958bb485670acc17d8baf038a0b5c622929f01560df45dc42b385660bbc5d78bb1859a07125d7cbaf02722ec45db4baf85760ae402283a1010a008c02d80a50fea205c09c8147012a31e48e18c93044632a2159c2b3175e071416b8bb997720d6a622cbb317731dbc6224baf975e01b409c8bb798f22ed405583ff02612ed6687835a85672ebc17f806d02722ec40e282d905ae0d245d980ab18f20acc0958c45082e31bc9a88642976304e463c8bb5176e02ac1ff8bb117652ede687835e976b0acc1a48bb3015604ac67d84170a62190c63786f526a12ece1f984010c852ebe1598bb7060601ac09c8c7902be031c05583ff025d0ef635c86c30b9d08266918cb081070ef410482b7057202145d985a50b8616f46588baf082e1dbcadb84010bde1024b21808300b64b8410c4bb3877a2eca5d7cc712caa142c5da43bd814e0ef405281390152082415980451772170c2de8c7902c6057c5d782b1072a2fac17f8195196e311420b95b7256e4d443b78c6f88ea14c2622c147028631125f5c2b3176e0c0a5d7c2b303da08040ff82a922d606ec1af8bbb06061d941ee8bae9773029c104863d191e18f43b2876f077a029409c80a9041208040ff82a913e62ee41c28c6e977307b431e87650ede0acc5dc8bbb17d60f7430185e898df058c0b58c8318de321c63b858d0b061dd48e04beb8c7a1d940f6876f05662ee45dd83dd22f2057cb294bbb8e0e04241814bb9856601146388baf25710ef610482730c0251741de917522c601b48ee9439262e105cb2a43bd8c0210f41398675070a52f4a2e82092b6e2fac158839507322eec3c7858d1a3a1b1435c86c30c7a53ec8c88bb905660ebc18181950bca32dc1f583bd023e138a5f5c6012b6e10f41398675070a517410482b3040245e45dcc15f18e108265dc82091766169465891631a4508261048bb90272343c31e85a518f246c4158839919f6105c2808beaa363082405281391a1e18f42d28c7902ca32c405483af055245ac1af86f30b9e0d6c9928d230b320f741ec95b719f612e43f54d23a36233fa687c76f0eca33ea104c60128ba2ee4adb820922ea01b403791dd28725952104c6012b6e10f45dc8675070a08241588399177634743c7863d28ce1ae436195f88413180421e8bb90cea0e14a2e82a903be082418e8d0f06be34763b294649a1f1804adb8bbb82ca31c25dcc2b70572092413980a71a5e2ecc2d28cb10bf608644238c97106a58a25d9d4390c7a2ec63b79654975f2ebc5d98bb917622eec650c6832b19323e0e2834f05612fae04180450a5e14c42b784610772223c445881b115202546508c8f08465474222868317d533ee638814702ca32a468e8cfb1926348c68795f70b1a088c2c18775163d2ed6159814718e259545da9334ac53088cb145655acaa31c2647cc8f194e088cb235655828e050c9038c44aca718fc20b8c71828e04e463852cb885a4b2a69ac14719f533be67f8d352ca233ba69ac6831a69594602283e12c765302b27d60d114959361db92352c2946c615c82b519de325c1f082232361308e2a28c22ac970b5c0e25649914e5252325c3ed0c9546be02591aea5ff10ac97f40138442004aafbd1f92bed57be37095eeabd71b5caf5537384c24dcaa7cc42f29f1522e20c948aa92b107ca4a52ef87ce4bba9a3c08b268d4f2621993c8a78b10cc9e2492f8d0224ba923c03d248d47b618691ecabbf1eacaef56378da21c3aa2ec27328b952061c09480817f0aec05f52bd80924af22efc1d70bbd576618695d8aba30d94ae84533885614caae0c36b2b810b2e36a82caa9b310d4a6c5475861a51d2a39c36b28e54dae281936a9473106451c53ad80aa4eb295fd2bf076d58ae20c942eaa871064ad2553980a2550aa48c4152a71226e37287188d67100432045458a8a32c4a488cc08a8b0adc15c823d2c66105c3b796370bde10243008d2f0a8a18f42d280832c5632c2041c045108e222c0414545ac6e18046978431081217bc3b784170c1a051c02283a1010e1ad435786a90d660adc15c867b1962)))) (q (q (ReplayFast.packedGroup 6 0xa44a22800d0e460d8437e844b29de237c0888802991f022464744efacda13ba402c2df1c711dde9ae8e2884ab00fca8d88a711120edc1da86dd1152203c4528891115a240c34384232c4a557ca4785d70bb216dc08b81110892237447288752ad6472c40282550cb61ddc24d5691807e245cac688a7114a22a40f888891122203c1da83b72abe523c9ae86dd121654b4b47c8b911dd5a364549604ad171b74b44d1671216239c46e566d911246d41d082512cd95a1e34091389087210cb3456858ee619e2b41c4ed296d5a06681843eacff16c48d7567d8b62599ab3dc04b0b6208ac95f56798b62404ab3bc57f217d4666a51908a8a8315fc8a1424b84960934401406787a20f3432b800b00ce52dc3938541233159d646288e0acdb240c42d88452456022c2fa93d72cea21c400694872cda196ab3ac5f50442464c9eb828f2b6a00340c881fb07a220ec4739560ace717c442e44ef90b6108ca43857909dd59c6060810cacdf1d9c92b566d8a820f3ab35c137244959a62fa822525f151b68da804b0b6208ac445946d257d599e2f892beaccb19fc86656638d12433ab30c68722b959762108579087d23de2fd88f68fd315843f452e382964b8ab2dc02f038556f616b80e882d705aca7ac27522c54a26047926b018603b40af816325115176a2e916306ee0e143f4545d87060dd43f44099813253d467dc43728b9026667d8d010131532611588f90bea59748c9409999f602644468837217644dca64903b1bd6012c0f985b10456504484054c999f6596c1d7954322560514a6493a902763f8a8c9c2212325521e34085f11206216c47c822104a2188432d8659051e0a44ada95d12b7a521ab2ec7fb106e504414192f8acb73a4c67dc3e707c2378404c888b115201bc1f383df19f6380c6e3868d190555e61f08e88a9c719fc6414099813234049fbc3af29d106b640781ac94474a8c20c8501144658aa9f5c24105ae0d729d4c0c3009e0b5cad280e507ee047490380a527512416482858b0ea61d7c8fe9606a753030c027808f07ea0fdc01a9207032a13da93cc27502d645d25f5c22b0bea2faa936c58b29c9473e04484ed2b52340ea5b88a499ff161420c84fb0a55321e1208cb697d72fac53e44ef8d1a088412884ef2ad20a3cada9579239e521a617c4192c3d2fae93c92f8960b053c279854a95e3489443cc87910052b660618b4695af14040984ad5896214c2482c419113b162cb2b485d8112321a277c2510442022c2f88681074210b4936865909de13c447f89052456211442e93a90c3e23f4ada828f0b5a169c0c8889d03f52afe2c5960694fb16c4115861e94f74f1c20748f784a2196204cc099086e20d204cc099106b1984418d10507c637aa330c3e707c2378204cc3df00de0f643308a7b1d26067410383af0b9a012c8409137217637ac112818f27d216c42fa81f308c22adca088099106220d48dc88f711fa4f54311861f22720a1412686d90a361a2c2f08abf127a44ac89d876d0fa22b5253dc06f07be0f9c7018db91b8e33ec2d8965c8cc3596c1ef806f07b20f5c04780b70cc22fac89985d5074240ec84091372176022c2fa95432256139c53d93f7227129ee25185e11bd600fcaa1912b0aea29ec1dc92bd08c204ec6174a7ba17644dc1108cff1a060ec42d68a7b160a1a2c30a913b0eaa2c742588b0894f71a94332879514f62c0456c84b7096a092c1268a7d1636045c08894e294f71e5425d84bd09621f8c5838a7b15ae2bc4189870d0222092c12693ea8cc30f7c1d083e71c0636e467d8dc7044217d404584210af21a34ab484450762229c4528b052956323c34f86611be658f46c94b05963212c4582565f87160a4ab2ec4210af255a2b1ec4192c791db6b2b852b0eda4adab2dd65b016e09046d3565b87ce02dc120903aacb3595c3af92b6acaf14bc2968483256d59562809396aca7050c09c81471e4d4e560e09394a677006c99d5643857a0b040e5563384020b440e2533f80b64cfc94f5629826e361aac9d037225e348c83e557f82ca45d40118134aa430fdc2048640a8bb1c14383806f07b9189e20b863d0c4e190a9d0c4ed09ce36429c7c683229d4d262b8857d1c014ae620f84211bbd4ad611e876f0c7947de02291b1a81a110a8c7c55b0ac21372253c06b02d2129c060811b021934d638283dc9a4f08f4adb4d23831e4e3a687c417269133eeaa78dfa99df105c31d84090a511ace1f986b2998310a4a474cb18d3610ec139860124fd32a6b1d9604994f04dc7db4ca3a076088c8404c8f8842321e279886c98e30b5c95a81c5021e07b40404c2f9f06308e16f8fe297d70f7c6f583e32aa244125dcc4e70bf64e825d8c20117612ede2bf858321212ed615e82bf06b922c616182bf0265201e2118f9a8fe7040c07f8b468d6b0f9c02981c5039607b40178b4701da043c230808125b65592357c5790b064522034c06918451aa61f084428a8b0f84a60406980d258cc20b876f0d5215145db85ef07da1abc09c8c788d5f01a410d8045012a2054453881711161dbc20b85012c3e14bc230856f0772169431d867b088a33fa354c21b194e30bc02283a1010a0ae415d809510261fc402d85012c3e14bc23094c307be0f8465184b12a41154621d8165052e02aa2a2c069047a3302034c06918450b8e2b791f685bf) (ReplayFast.packedGroup 6 0x54eca1d852905fa0bac3e0811f231d3d3662b9052977300fc4538889076e169cab286dd1152203c456890310b61a3420f94451771347e20c962083ef05a41d981f71a3e3d3420c96052a3601bc047915518ae45727a6cf4d2c0a55fc84a4f4d8226423c40688892aca1184b028cff2129347e01f88a7115220cc444880f2aca118468f900903e6020403f810f001a3d34b15821b01dd09569f981aa83ef106404781f72a3658147c7806f04aa455462b8a391f3d095612a956508c2454212ac113111e204412a5151ac0a33fc8aa4f8f83ee581495f9199111e20447c7848522a146660fb92bf2c0a546c01f83a12aca0edc23086dd278a1a3c8a8880d101620cc448919901161064b21818f043a06ac1629691009a03b405c87f100c228e488c569199fe3e52b21d04d20ae58d63b3928aa2a3454427d904d234a446295fd6052a3600fc1d08113211e2034405883311122244ab283b70dba4664230808b2c6a063c10e81ab01aa1fc403092beac6b33fc82653c5ac0a546c2878bb9257f33fc88c519983e607c48189689083e557a8a8d08f021e044c7c7962b2d320d4c074508fac4a02040f9903083ef00fc45388892aca118468f8f992c56086c454880f114e20cc8a8868f03ee020403f810f001a423a8a8c21b1152203c456885b114e20cc0fb808100fe0a4c087800d0716423e07482c506a606ac296858b20ad3e3e79d91a51ef1347e454880f0226095604081f783e641420b4c3b304aa1a340b4954303ee347ca8d923b211d347e0fb88a71a3e3e3c01f8889076e1694ab284612d3a3d2a7c7c4232331347e01f88a711120edc2d2956508c207dc68f969d1e9d347e0a2908e83ef1a340fb951b247645320fbc68d007e17d411092bf0b4a229c444956508c216b42d388ad10b6240c454880f03ee5a7444495650d1a48ac2b485f501160e84403944510e2144c7c741f7914e2224ab2868d245615a4454880f108a00fc2fa8221257e169c2d6814502264d742328081001a017c0fb93d725a223f415b87231a3e237c12545ff843658d431042d389ca14c20b4c2550766550c346915128d65814223923b0ade160c21e804f011e443c1d4806f2492450c8a784a502d61e0c1ee94d9260e159c2f285070a0614140b4833f0d960c0c16985fea2a3550c8a8415782ae1532952c58925494546027824122a2422c01f88a711120edc2d288a9101e55942308c71241b05147a551519152203c01f88a711120edc2d2956508c231c41d0808b0bea48348a88f8b29563e4a8a8c68d114e48ac2b48221007e22241db85a72aca1b74454880f108a0514089935d08ca345c6898081001a017c8a8520d8d1a229c91585690e7a088401f8889076e1694b2188a9101e4cfcab2846118e2211421e93c5094a05ac1ee85e5241a06349eb92d104920cc48b1816906060b340e2832306ad4f1634688a7245615a42fa808b1112559432383a1278a5a442898871083e3ddab48cbb91ee54f1634688a7245615a4110803f11120edc2d395650dba22a44078845028a044c9ae84651772339c040800d00be33a48a8c1f727ae4b44125872311bd314e2108c5298af0ea49e24c53a456022c2fa856910e21cf427296989773107c03096908ad317d4110862084ab0ecc2b4954304aa546c8a89661247517f60458bb884ab00fc4538889076e1694ab284611152203c027819d048231c499f96831f3e314c62b82551ef210dc2fe9697894a0f742e9920c8ad30eccaa1969f2d2e5814347867b0ad24552a88c4612a2115a621e915f0f061624ad283f707f24ac42b4569fad2e5a6e91d914a8bff09043aa839706ad17f645388892aca00fc1db86dd0b4a11840ce83a12d3a3d346298c571f2a3e340458463295617f42ff9320ad2f5a0c45388892aca00fc1db85a508c20ebcb4e92951f195a0e0a2914aaaff28e47cc548787525a5a9f5c1f12d114e9e044968287670ecc701946d1b4d2f5603784a507b9228622484ef914254b21d9ce03076613bca8d8e0489df4fac5ea8003009213ba5ecc5f10c4113be0ce88a7115a2294448954309de35cc9d383a12d3e36d25eac19d114e22b445288912a8613bc44483b70b4a0ed4230969d1ae64cac6da44ef8742022c2fa887109de528ca5584ed290e37fc6cb93fb1b0513be3468df717b22f5427753eb884638129d3c5f11b79184627d873d274d0ece701868d076648ecaa18df28767380c1d98db90842107c1f688a711122114915868d0442464c31085a50e7a550c308957f076a001c9eb92d104920cc49f58d7b1aee35f48b1813b02ca35baabfc4612d3a35fa308d32b1be50ece453969b000e000c024957f1ae6550c6da857f07425a7c1d984612d410ece1f78889119e0ecc308851cad430b7c6c3c13b1b0d5a7e43894ab09da36dc9fd8d86aaff229c422922b0d1a0e842fa822127ae4b44310887104920cc439e954327d613946bd94ab09da35f4abf8d6ead37229c44483b5076e11842d2969b2d3e5a746b9569f914e222499595431b695a7602782412d295a6e453808b074217d44388889076a1a3491582210c42144c39e84e508c237ccb4cc4190a615a5e20c93c5a78a518ab4ac2d72d2703b4b36c02f039556d606887f0a8db1a34a3654458be22224ab2884524561a341d0808b04420944b2393d7042a23dc43886212b6a)) (q (ReplayFast.packedGroup 6 0x22448cd886c98cb44ac631c1451f05314e5e5903a987f0b5c643802f168d30de2f8842910d930d62f8842910e12f3609d912a979700fc8da85b1045607cc44791af10224fca480c2d7009e03a4076810f005e02040f68c868bff0edc1da85a508c25a721cbc3790f2105a623c816885a71214ade40ef80a64a2205ec099016e02f407782d308464332169c0bd187e03bc1cb82d30bfe24023e0d4cd236917fe1cb83a10bfe2f344538889236a559480b901108d219fc8e78f2d27f63e8a2ffc5ff2cca110a2ffc4fb072e229c454922b1112203c8da9565202e118433f85f11a3e3cb408996250f824032169c0bd187e03bc5e58397007e0e842ff88a7114a0b4c4449565076e11842d28c351f1e5a747ab8f590bfa3cfa61ad0c3028a5a747ae45ffac0a110c33f90c885a730fc05e80ef072e2f2c02783a1114e2294454922b1112203cab28461219a19fc2f885ff05a630d22ffc4190a0217fc04d4c358be219fc9158c351a3e1394a5b93e101123eca61acf5910ba3c7a169c5f10cfe10649ab935d0436002c31094b70e7a0b4a5e5d543072e2f2c5e6c8fb088619fc8614bcb807e10ec02788a711120edc2d285ad0b4e43347c78bcb00de0904b4b4bcb97964fec45283a1179a416c9d38fb2979b229c4449565114a0e849f08bcd274e3f046318c651a592f3665e8cbf09ea3f125e5cf57186a30dc7a98d2d1e7d0e5e1d08dc90cfe108c2f883971b8a5974452885d1b1259744538889236a366c5e58bcd18a6370c0a293a91ae9314e8da8cae872f0e5c6e1867f084617c427d8c53195f550c6cd4c53883246d42d8888d111623e4454861d087e1cf4b224397884619fc1d0857f087e229c4528889274e4cac6c493fb1ae903be05e8c3f18a603bc1cb8901807e59e465490c6872f02f461f80ef2a860e5c1d090c72182417448084e727c2229a1cbc421218d07de48881d5022e4b02077cc53187e02f40fb80ef00de00fc21e808f094a521cb3c83b7111622a41cb87830b12159c9838409218248ec33d92b0872f59e41db888b1152598c1cb490191f64302077c0ef19e6125c657890111f6404485691b5261e523a679ccaf0c8e14d4679843d120223eca8e8443202242b4862856f0cf646d43c19307110e102444896090cdd240632388a71a5622248da8ffc81df191c29a8cf3011e106451c8901110a0594077841f1ea604dc7e040ef8a6a191c7af867b088603bc8584f5f8b0a13ec98384a10e0e1e0c5dc8cc31e9b1d4c3af95aa99e71a242c18447114e03bc44491b52019240680c90b51ebe16c4030811325dd07de6298c3f017a2404037804f011e0ea492494871e9a229c7c781f7072f33cc22341f780de1294a6c8cfb2cc63d6c2c49307072e140c282811d0e2e07dc3654f8f828a43027a6c03f111255941db8461218216940a2969d1eb524066298c3f017a2402696c3a1114e2294454888928a64f82480c901195e191c679951d20ba34ae454880f1a56229c29a83a127c234b47a990ad09da4fec7e04d2d8bea00fc4538889076e5594454880f114a224442280ef291e557cb12861701ea23848f095609a5705140899625215933ce2bf90c0995f107c858490194723d6c85884fb0b0a10640899625101a2224480956498a702f46e347c1883228e43e04c3f817a432a5dcc529076712d43f2439780de10f40b584a5094e0c0c197c5e507b9092e061817083ef122c26e4169818a4daa05ec0bd1a5a51b464e83b3017a33ec696868d2a8605a4a35923b19d505a667d803f114e22b4454888910b6240c4079565076e118436e85a50b4e05a40a281f70846511412541f799f605a44538145007e22241db85a52aca11840fb824bad3a30ca0fbccfb02d2051401f88a711120edc2d2956508c21a341d0808b0bea52acb4e80ef187d05a66758bb9195d02f61d9816903ee02f4346946d049648ec822424ba8da229c44495650496401c915868d0a3615a2125d46d208906ae27394a881df00fc4538889076e5594454880f114a224420f958d2c4a523caaf811111c2478448840bd81de58148aa80ef017a41440f981ab111e2044040810f022601bc21b84a5040e0f74b4d868f2cc2457c7cc8d2b02d617942538303072e0b3c38b832e835702f4a8d83af2aca118421b806f094a452c695915d252a0f7491d816b094e17943478303254a457a05ecf4d03e600fc7c7902d031e08748d780bd111a223c41b87fb1022491c0d5908f234a045c088911119e657cc47d886107da092c97c40bda05a02f44068c52a05b4234a4a907898a7314c7a640bd9e9a08740c7808b2aca11847c7902d03e600fc41981ab058a4a8c05e880b18a502f688f8891007e0edcab286dd2c0a0e8420f8061292a523c3f88fed017a4e02816cf8d292a3de27c7c1f3007e0e840a281132222423c030880d101620cc444908d2aca022c0c7821d0fe203540d54f4da08e525481840ef807e229c4548889101e559482881f3010201fc0878113001a3e644198461213208740774c53a34a447a0fbc169076607dc346946d18a651aca8d9605088e160c7c7904b28da01bc20c808f1e993e3e20c902d2c6a40d268fd62b2d32086c9214c5382d207dc1d9946d200e229c444956508c248aca36868d074215a439e8d1f0d1a314c82547c189f610dc03783a9011e12942c29239279a) (q (ReplayFast.packedGroup 6 0x1214a2b56d18ede4c3aad8c7630a5d40c63ad95b0a00340c4117822720015a8eaeb96a28d5f15fc3574f238b0244a2363c14302723c8a35fc6bf0d8d5a4e16b9692ad9f051c09c8d8ead27014cb4956cd80ba4d72b65d40502655b2623a845ead8f13ec90056c5840207fc1815693876e0ed42d284612d25539624294e4ad87050c0a38f8aad830edc1da85a508c2189aa3dc41f28f509f6175827cad7f105cb5ed5210a5d5aee15382af15dd5ae60cf81d0a8d751ac48556b7847a51da13ec2e904f94d269a48df10aee37e29b1c41726ce14c43ab9362ad6b08f431e876b269d5ace11e954aad4b1024298540d88463c4284ac045012a205c44583b7102a229c40988912312530ca0696a52a1916562fd909483a307442ca883ca7634ec4abb9416ad6310bc98056af8ede4ad469395210c064d9c2e756ad82723fb2a2cd43928b15aae0a3912aad530d2407656a79f72088c7d5508da11a088c8235031a0f2088c81856a5989a4ea2622cc45076d5a8e81e822321055a860bd818526015a7e1118db8ad3b1dbc20b92b52cfa51dc33d840908c2591462f569ba0a25a561119098acfb1dbc20b8642abe340dc111907ca9371a0cab754778ede189aa22c15527c94ea6299950f27ca46340eb890b23c257c2638c3790ce909b61368c70a2a30b0c8a8522d829604b284ac04527514066113900d82863d2a638c271060531461db83b50b4a11843c24c4da31a193c299478580a608d4b4a46b581ea4e02307c2bd201909be1378deb04de183c85a8045122a1fdc2d2903b012a205c40794c308c208d4638460f8f0a09be1378c4d0d6a01141d092a30fee530c04a8e0508c2204c40a88a71f8a58147038dfb0d321e0c21c860f1ace09cc33a83f908123144ab585870a55314621c87830d3209cc33a86070ce216945f18bdf176251140ff920b2732458a307d6051bf610e47e28e072a1a183c2b784e5260e52642528de0989b09bc48a8da68d6b089c6dc426f8d6a526c137892b245a08d40228095102a229cb02949b102e203c13f90952032530c23094770b4a4cfc0a19175176231c46268c511eee3e4c969cd31273148b602280952936205c407909529861184a3b85a5046a31c40a18f9a9a6301bc0ff85e525a524ae04980ae894f1624983426f8d6a526c0228095102a229c40b888b10321feca3b85a5212a0924495967d04d609cc137909b1a6234cc2fa82132c0a00348ab8143245a3e6c0f684a6acfb025440c87fb1dbe17d4109800d028648b475e81ed2889526e0228095102a229c13f909520322454829902f1f8a581421a905520961a643c1967d0cea1024a4d5699a3425a5e0bf950cacfb2454124827312563b4a35ac6b52cf9533e02982d7288a32dc0178197237e03b235ac22702863d2c11394cf1dbe011435a8ca90272424c9fd8fba8d6b0b5c10d85a50d69533e113804500ba533c0a381430c2e422c7a582d3021e4bbab3ec227122a401aa67d67d299d4ac611a933b2385129e95884a706055a464488812ad1f48843bf52b185a2047495852438186490ab3ec425114a22a48c4880f234259e60bb935e9f8b1a247e2521b8a0e1624900492b808a109490d892b012959d6286840ea12b19fc84a4bb1846a2ec2a98c3172a61599e344908eacc708bc113900aacbb0edc8b89510979716c45e556439c0e0f8c89156358b624152b04c5b124c556d611a82b0ab5b052ca4155ab8cfa44eaabfc5a5267555ae6bf81491be512b69b784ad07b954462f8867d0c394c0602e9300a99b1c0c338548d89ce1472a43c0851a07340cb07401d805e0074076546bacea23ba5ecc67d17b1511611a964aa8770f8481747ed8e021c0c3f6540d884a46c23f7c227045e401a3c2c22721011c5e21a87ef0fd61c5c3c2936f07ae56b41ec53f3a5be0c0a9f3c5f10cfe18829e2c5f10cfe187a32fc7730cbd4ea62188261125324a404a532d812a206440987fb23124cb49ea5383a91a110a307c085084a183ca67521b80ba0114212946922d2185c90d536b88c2500a80cc0452031197e2ea865ea3fb120c8fe535780de0f5a9a6c6fb0dfa195a987c5010a5d2b6616b8ad8a58333ec67552bf8cfe599a958c045076e558c2d29510a54b19fc21194cca54719fc21191b089eb13b427a5289849259a293dc8b7022e21040fc4f259f023ecc792424b8182092a925c3e3232d491eada807ca487014c93d5239884e21728d7c4f722c5466640c890311ed463e1d681970069062e2bd838b0315454615e80eaa18b16c481d50b582863e0a2fcc5f909e221b2856c14722953e8e2118fa2a12b108c8fb508fa81a5302816c8912c45406620f9382a02f3e6409e8ff481330264808c093016d403618d83029ffb13041ee4fc58b06111a7e0c229043e40227d9c42d10b93e8e2f886589f1f19fcb3e4f5f88c255927abc4970296194a6e4d3e11b1137162118dfe9b3709442fd818f25d9362645396149a5b21c447f4d2b81164f9a629c57d088d2f369f08e5e8bff203c8d245f7aa5a5a3c48840bd8bee55aa04cc099017a02dc2ff90ba97970edc8b886228bff37ac89b8c531bd62f2c02695430bfe569402d806124962f347f193a919f633925e5cdeb226e2f2c81d954318c933ce0a28f80997f02e49a645ff807e17fc96d807f00fa07b40878c3e997b4fec7f14caf8742) (ReplayFast.packedGroup 6 0x526ca8e960f1d6615bcb3740678a1e00fc1f180cf2aca0edc230820900ce39440d28ca124da3aca033c6dd0bf6022c01f83e308520e8c112867f2c1e169c5f98bf12b1a229c45688a5115221c4481880f0896019cb12846d0bb249ea104d56507c600fc1db86dd0a1e17ec04580cf08520e8c2778e51181630340c782090b5638ec27a934725da224c45396230c9e110a0e6c23507c650fc444970082af0ebc3bb945502ae20c40a381cc90630ebc3bb945502ae00fc1f18831047a1dbcb60888f1036328c04a415782ae3922418c03f07c60ebc0308777106209bc96d903c906320c474a5455a8aa5c0e89581471d255c0601f9692a8ab00fc1f18c51111e204401f83e300c201f408782d2839b073481b41d1807e0f8c03083a311f6229c45288a9111222444079565076e588cb12807f08ce1bf408b8caf03a25152b7fcc0b181a32ba104d65527f60cc41048ea6adfb229c4548889101e4a0295fc03f07c6025440a943e89df17ec045803f07c610a41d1867f257e583c2d685a7114e22b4452922b108a222461a890311224f9cb239565269a3304390844b09dd02fe21483a30116063c9a3801509da0aec05f56fb8c0a0cfab76c061122e506c9ae4209842e0824b0256e787c2374a85ac1cd20391dde0568777216a3a4ab64c0cb2d915a760b280aaa88f0f7c95d50b58eee42d279dc4010b0a1284a2347779e761ddc6a883e1085201846048e29180a044ca51935d25de3a7440785a51152526c354960f1d6219ec6778eac89e313c424d4067912219fc2f884290746019aa29c8a7114a22a4436888928a5503e2838165281d1dde79d87772d3a4032b72c1471be55aee34d8ceead3b0f841378147028650fc7c58f990472564e3b796dca913229c4548889101e559406c96249e771ddc79d8d511cf638a41f2806108524d7440788a911f6583ca4d8e9d1d5a3ac43b182390b8a1a6c31e4f3b8eee3cec80650198cfe380a79dc147028600e47b48f8b2b26120499490191f311dde3bb94891e763ccc0a18e489e77393c1f0826f1e765a746d34f3b82863ceab4ec147008a0f840a1943f1e6a20544448095076e086caa4c5a52d3952263bb83af039a1ddca44954907c2589e9528eacaa930f842148d511c520184a51935d1d3a20344078417111222a4ab287792c0a118475895491d4933be2c58763082e33bca16863aa9131ddc740900d828635fa740c147010a0f8402583a300c2050ca1f8815111202549869565076e202c40785b30342224445487f11982581407bc0f72701387620b96d08eef1ddca448e4e8eef352c740944f07ca00f403084290eee086c8068e1d1d5a38a49ae880f115223eca4d8e9d1d62120434d87632a42515a70ed00d07ca0184112960f1152203c9ae8e1ca01b088c806477787ca018421495930eee30247568e29180a4d7440788a911f6526c74e8eb10902162c34d876328ae33bcaf8c4fd2c4d1ddeac983e500c2583c454880f0eed564e1f28429074602140a38095028646c495188130d062244b11864910da13947c58f9d1f321204a2b544fa16a3a4a792c29b01553a067928d511a9637ac74084130ede1204b0f81391b253a067408f25aad63542740cd511d02050c6c04e818902010c042841108520e8c2f8867f045e513c2b796ec9a9739ec67ec1431ed11de62c186830889175e1f290e084b73a043ba8e78839b02b40abd0e110623c946a581cd1d2502fe22780bf117e200c24d87790aea139c0ab41cdad76051c0348cfd010a01841f1804b08520e8c323907d2be217ec0c794c3012a206440988170ff6224443687f1101e222cac982172abe330422580f700fa0edc12f825b0e56175c08b85b303995aee0a3912ca6d3053c2a64d4b9a96051c6f34f259e4a438441883c91bd64da41f596af1d261dbc11e806107c6012cb6e880d194601f40c196baa6d301840258e9525b7021421483a32d46420c04a85fb031e206440987fb0fe221b410b8129066259547f24f259e4a42d471181451d1d495e2838165025d3c9687088311bd6495c96d8f251d254a3623a961e9e4b17ec3b7841707c6012c1d182230286530c04a84611026587c9468f24a5b7396c0a18f44a4af3a540a18f84906343844188da107c609bc0568e489063438441880ad0852495c1f1826f236a221c44892db2abd495e2d8804b0be20e8c1e48d4b010a08bc13780951032204c40b88f9186e222c30f862309ca4fa433e873d0a26590c6f3858b24ad4b6eb7291b5111a23e413785b126d25b9a418d0e1207602b41e496fb10620f8c03091b525b64d72b7dce231af20f8c13748319a9620c413752f181164bc2544c77515114f4e06193d2adf3088c84256f78bf63962b7ac5830889565e2fd95971a455bce1128e5eaddf08bcb7756f19cf608bc81149999332069c4d256ef844a395a10bc18f042d5bb604a922f2ae55bae47a93c4add30894a08543ba87640ea62ccc5918aa0c0a952d2a523695b9e4218e5a9f1f012c7c756e5844a396ab71c3ef0a995b86360819aaaf355e47494ea9884610847544fef82723fba26ec70709b95b7e4539604ad4f04e40a396a6adb71dbc20b96daadbb011444496c0ad5f08f4b5756dbac3e1314b6856d98ec64562946c41709f61dbc94655b189f6105c2c395b0adaf162c3b187eaadab22b44818656ada7))))) (q (q (q (ReplayFast.packedGroup 6 0x351e24483e9078a0f64acc9323237600d417b824b22c5328e54496ab007217c465181391fc6121416f95d7012a461440c873d11f2587c30f960921c1328e24280391946025409c8d469947328c2c595aa9a8f089caeb82df1f6d32f61ef826f21c1328e40c88f9102617c46518fe3226643841d08fb29947121467d96550a0214b415f852b0e7a03bc8709263218a08bc3114a8980ce328c5448d7702863522544cca300ce2a24a278e89028e32f40a18f731a1313ec2c29276997b050c01c867f1eea320c453881504663d0a651ca8900de243c65e944f151219fc1f48d471afa15e46418d0909ce328c6bd4d4787d2050c6a785791946353427395731a1301bc21b83d90baa4d5c24b867f084622b4452890311923e8c971854a997b01bc544890f1979341e1509162997b32f4a278a8900de10dc33f84230c1a023c1f4935707b2125c2ea8d071c4e15e464195850eea22b44528e2b120623247d1824922c6052c2a5865309ca3894a3c841109024aec2c5859d2a1253c42944d078072328c6839573114e20540a382331e8d341e2bf85791f1132f60378a89121e2a240a18ca3195f051474e4ca380de10dc1f483d926ae12a430686470822120495d9509264646ec2cb85cb05ee458c3758ca1ac3e05c256acad50a5d17a62ce85e898171bcc3654a89951235fc0a18d5095132a247b48a89028639ea544d44f0cfe108c2f8860d00ce191c1d083e7007e09bcb1384431d1238a472788a7115201bc08981451112203c040807d1d3a55941db81ed001611842d2887109ca04dc71c8bb1256249b40af8c0b023e058c34e8eb10f222a247524c23828a39da605c55102ca4cec09748b589465b223bbc8711b1110a601c92a280cf02b403341cda74e2292033c0670eee10a41d188b5039a0f7c91f8deb1aa237cc9bd80850afe406470195730be2473c452960d1b264fec6fd41cd916a019c3bb808f039a3544b728c0b17c62f7c1dd8e02981702141d1960f114e48ac61a84e52dca2fce33f85f1091e46f420885a517e513e643a84f8916b22d403396e51aa122d60338777039a5b9c6058c231a8e367445a82231b5d308eb738d51116a09bc022821b1c06308caa49650984719ecb574c0b839a019c6a888b51ba61ddc10d806718161dbc16b96dd06be229c1cc949b1c0d302e022842920321aa445388892d2522d62148dd3008a48cc8d885830af2406470395b11bf507366f58067815a019a05fc5f11169019e0308777085207341f28067017e00e40a38c0b08264c6c2e08c23047a3284454880f00fa04e4087924f1fd532860a38d151a32526c2219605229e19ec8a1876502d24d443204c2398160154047923f027205cc1dd96db18fd302e1f281470072302c8a5960f25462fc4454821b208a30364078208981701541f283a3247e123c8de84110b4a04e46058ff50a024fe44a24c0b8be2583c33f9487114e13949158bf3aaba14c25f8c22f254502fe03381cd07ca01843bb80cf08522fc4209931b0b8a2fcc727803d180e3a7447d88a7114a22a444888c9101e588c660807f00fa17640fa8111017e397a5f9c413263617042dd83e5091e301460492b72da63ac4a4d88a51122330424b936297e3019c0e683e50eee10a41d18bf117e622947568e9d274e38e49fd8ea50bfa397a5f8cead1cbe01540b991bd0b4a2fc47278c0903a12fce47d960f1d3d2fc62fd867f044a4a4245ac67f2521019e0e680670eee22d473d814721d6121420b81392c5e3f4a45ac3e51cf600e487c88b500720f94b0792a31152086c117880f04123ffa498c10f128922d611392a289eb04440949416839b42040338777011e073427a90b51d2608f468296ab109b1dbc5da83bb88260e9c3b7923f091e46f41dd883187fe14c227ad0e109df1714276c413263507360338777039a42d474996a3226e00e42fd808b00c210a41d182331032204c47c87fb10da139427784f50bfa13b465e913289eb13940459037031e085c3f88331017204a40998fe089df123c8de841125f9073674981cd226e00e42fd808b08520e8c119881310da13bc895848909da308a277d0dd0bfa13b486f93fb1f99073601c81cd0466438c6838d0903a108ce1138094839b08d440b880f039a082601c82d700a601848cb807d03da043c4988cb683a30b5c91f848f237a104407485bf09a61db20e6c3df247e4382033c0ad00ce00fc1f18777019e09fc0e881cd0c1a397c0a38e81257e50fc1198889109a55941db88b510fe1b742db86b108d907360e683e304123a041379008841307341f18e41254a39820e8c0672101055ea6983b680cf02b42fd808b07c61ddc21483a304fe055c0e680670c1a08f410481d11d3a3a0482241d1811600fc1f18061074623ec0e888a7114a22a40c78889002a224440782bb2c461bf46574209807e105c3b796c1110e222c43688a909ca5914a8e4067839a0f8c0338209028e3a041379046841317ec04583e308520e8c10488fb114e2294454922b10e2203c44488912c461bf42fd808b0852559428996ff27ce08945f8919a8413392c9528e9e80cf022c2fd81cd007e0f8c0678429074609fc28780671d0209bca1f888910e255941db813908961b747d8846d27f622dc82688e32c0a16dc45285912059019e2fd808b07c610a41d18067110e222c43688a909ca) (ReplayFast.packedGroup 6 0xf62179d1871a450b0617982e704160b025e4d51b0d0e229c8d88845000e23f25e3c42522d12f1624280e8951358eca8e4a77887249fa53ac60128c50b0616082bd009e09140e14a73a8424f3a536c3e72a3650849744595843e1652161c08f05820b0c1d495ae9297180420b9462929349cc14747f5813a02ca04bc0971292096c3fa49499a8e025a3fac13918f51336022949f0129025e04b8c04826b015c121813485e30f84a3640d1883e52ba05dc24f17d5025e05d80d104fe02d4178809712922f3a04bc2f1048e034405d87f504fe02d4178809714da07cca7382bd0586026466d894b0d1a4c24072958d096e332c266952294db09fc6458949848e0262178c0d104fe02d44a482f105ce0afc15e835506ba1d941ce494b98720514667825b026e319a4a4c2e705e6034413f87f5040602ec04682c105ea0b0c04c8cdb19162f3c346822b03e600f44bb958d199601bc01a804d023e30e40898a728feb013c068827f05e60b9c16082bd0fe902ee068827f05e60b9c16082bd00a202ec3fac2410416070a069d1872cd102ee60b80d104fe15ac1238a89178e307417382f30406306c02d80d317ae2f245e08be504b6022c0c780470d1a2f1405d80b500de2f441d1841f260a1fd42d288a92a32214a069c0d105ea0b9c544811f048e09fc60b8c3d007a07cc17982f500ea30c401e805b057e0af41618113129229dc03d894b14ea0294406812d14da048c069942718c12f1e0688c2d193e2f1c3468c4700de323462ac3e52dd9311e13f80b4983b2a2460e4c3d80de02d260ec0d104fe15ac1238c1700b60afc16180b500de02940968c1d03e600f40a28c3198aa30f4614c68d2b1930765e48bc517822f945e883a3083e4bc260dc21b0ad530661f2935c950305dc0bd8a80951312249844173a6b64b42068ccc3151203440b94c17811a0e9c028924883271224a9c4173832604e40b98193832631ea0b9c173027634520b9c2f105ea0bcc1738c05182e05cc09b8c58982f305c6594173809a05ca60bd543047658ac2b58137178230e46168c1587ce46da5dfc8a52ae503460688a89015d064e17882f5057e0b0c0969405116104d616082bd0b8a072a068ccc315120afc161823f026a306c5df80d11832064c630825b195648b4a0f4193826e508c618962b195503465448cc3047e04d460d8bbf182a04dc11f8bbf022600fc20d860d01a2096c60b805d2afa4bbcb0e8c8481a30514089803f183a109402e80d126024db40a58192982b3054afe804d03a2311a60ac2bf058657f40268c15283e508c0a5812d0afe00fc60b8c292c0254dc02688a7021e22247af9150977f2efc21281d117ae528c6398bc098374fdc09ac135047e306c2b58145187231ce02695fc9837023417982f529d20e9c028924900ea4ebc68a4135847e11ac60d8bcf084a017409a91a1283e2084667880f2c564d7461c4135857e0b0c0a5814d02aa319c09a8cd088d708fc2b54193857e0b0c63981351a21045602893ae81a300fc1f383a100ba021c40f88211112203cab283b729de52ec23580d1022a064a730c815111220449864e5189024e72713c76f1769377e20b93549a8f051c68a47eb8f0616243f54a8999862a240568c7b02723012651c22324652a26661825b151234525f9c273087a180434b8672951302b40a38c04826b141c09a48f58db657d2330c2472bf9096e28088b083a31dbc1238bb482af019c5448ca302ae096c0e88e888c2348ac308861c83a319840e88d470cfe108c91f84fb07be110c47a8bf283a319840a381d1221d31ae09c8fda8cc319846ce90d484b7055c6518a8900ce096c744478589120b7a12dc67f04b62f445e98ddf1906229c40a922b28be367c3c28c6b1a8f051c6ee4c6ba37a4b642df92b717e51e1612d86619b961984137425b8cfe051c01c825b03a2443464188a7102a08cc83941d1807219fc21185f1247e123c8de841107be16942218bf1114e48ac30e81390e7a587c7d38c6d18d6074212dcd9d007219fc8698c83114e2054119906082af1e140ab8ca31512096c9fd8e3902763a723c2c15700de328c544890f0f0a096c9fd806f2a9e0f7c1378d8b0276373a3c2c1471b3a43ac12dc06f086e19fc2f884232a9e12942c283df07ba54ec22185d50ee65b520abcca31512191c3c28d471aa239444528ea504b6055c7308e77027638c20abc8a71112048473d956502ae1184402425b88463a942bc8e51114a23244538889245612147138e611c62053c279854d24da096a730c5f107423ecc71c4e2799f6595415f80ef1c4e39840abc60d07ce00fc0ab4e27a7ce4f1439e94df2c3e582472247858c8e351c04286471cf23f8445388a5102a517c6d38e2700de10dc30684850f0a08d416994cf22d63ff41ec4fe18cfe3ec66418dfa9cf3051c6ce90eb090a367401c867f1cf23a04ab988a7102a08cc09c8fb49d0315e48794e799b3a00e467d8501116203bc8798c83114e2054a2f82331ffd3986b778e449ca319fc641960f07ce39e2713ce2700120114a5b8dd109ce373a713c233028e36d26cec3e704dd328e0339105194637aa6a3c05500de10dc1d4808f1a8d32f6037843719f607fc1008cbc9b13030c19e81329947328c7494cbda7323c92651c06f1946243c65e954e994701bc21b83a91512191c0478ca300aa)) (q (ReplayFast.packedGroup 6 0x17404f969726bd366e1f38f8e985307cc6144d89883e0f94a1549eb8cde27ac9534d1588624f62667c3e302264c549af4c9f80e2031c1eb8109238532761168fc0993743e4853868b21f9326690b950e8707199c1c1878c992f08a41169046975b2eac5d38b6397562eb25afcb63174e2eac5af4b638f3e1e9c3cc8b6284f70e0413d4bad8f662eb25d5c7b90f462eaa5afc79f0f2e2d7a5d5c7af17552c161c08bba835706ac81d466b8cd6079c2f4475f8a16362231bd2b726c515662478c9f2c3d06ae0d58da6890f1d8c94941ab8ab2412c6679263090e229c31b905103563ebc27981371e721d7c81193ad205e0e8ca5441ab8c6e414424388a9101e229c4448815114a366c7278b0520460e841f3803f076a11840d5904514463ce49ae805d19963b4a0d5c5592096333c0d54b0580a215ac58290452c0612049d783df144640bcab38f38960b41442ac904b0476401c809808b0bea3454b068e788ebf414466783a1295118de31b8e4f24c604e40a181471f5e3ce48228725890a58ba31bcfe1090e229c822863720460f9c01f8889076a11841db83a10ab2412c6679263192e326c2bc87252c5e3eba392c6dd114a23242798b05026e21740a787248c6f498c64e8c991fc2411424094910b8216ec95b94910ad618dc2984731848e15aa2ccc03b248d121e2ac904b199e498c64e8c991ca20f7c1f383e5204640bc9d68f39090e41542bb84450cf61a3c34486832026414482985991c9e05248228481275e0efc00c85c10b764adc9aa45998c020234a9c823f26aa11dc3208731276e214a243ce5107ce408c93183e5205e4eb479c84871c9e16648288fb320a610d43af814920891d7e1f3902324c60f9481783df0b1612049d783bf002e0f642cb85cb0ebe14a428081391f5d3ece2ac94e3209516662438e4f1ca20f9c81183df24c6327464c8599208a162c24087630a5257c41df45999ca20f9c811926307ca16648174d478902351c6774599a75a46aa243ce5107ce408c93183df0ab2412c64e8c992c0654e44299045090e11dc27385712b0219ec2cc905126264edc3a888d9848e19022ccc3e5205e0f7c2ac904b199e1834ab985cb20a6165c2cc9575086a19cc33783d51da609243b9849700ba467c46c85489ca31564b02904a9b3700e4a4e4d478b8216ec95b94568ab3366c8098d471da640ec6d3855920a202b47278d9d2046498c0a38e512089351e81d8d47233641146678da700ba04eca0f88fb1f5e052c4548507240e203c8cb4d47a30a408c81d8fb31a8d46ae0a48f389f670f7c2ac9263121e4bcc6d3801725ee3eca8cdd19b234f0274057519ba07628e479c919b07be5294b019022a337369c01d81130ab2414481d8ccf26be54dc980880f0b06052c45490552c1e22148295185a94a40ea8a8c5990b95366e85a8e4f04fe15648289185208a401c1108d9b1da602646d3903b2046454434688a7115248ac422880f2326169442991bd07be3ce409b935d1f5e003402d816527aa10ec9704d9b8ab241446cd90530d02401c8d588f30ad21cf46679407230a411427d9263207659142224d9ba00e15648288ccf280e4614822903b0d1a366a8cbd35d1e71461613f80b5028a52b479c515184fe15648288ccf1b4e40ec04c868d2046110c6cd8fb2a18b08b4127932ca16b09fc80850198a0e116a66dc50701220ea4b0d4a75a30e08622acca75208a336c2ac803724c6026c53a90450ab200040038ccf24c6086c0a38e4f047e401c80990191da604ec12795891f5e207c283884511fa08441099053066217bcab891a6a03329d48228559295a369c01d8f3894eb156453a8037205929d672780391b4d156680c90450ab229d4727502d848e53fa53ad03b011a13ec93182470ede53fc2b5852f0a624a2c00f90230ade118482a8a751b4e0f9c62f868320a5156680c904509f6498c64e8c99028604e479c8faf26ce1dbc9038d8901225b4493e961f0ab211f49c350199fc2336a804c6871ffb462445295a89fc3091c93181450136013479c4fdb88c258827d9d26307be0f94817890f25e6005c039932307853d362c384fb260e1e0c2508f4d17713d7e4878017275d39e61f4902e985b4a5c6164d9b89f640ec6678445088615bc2c19055260e12946a3d02f07ca369a68ad03b0afe09fc66790510d1a55a4ad485a5280e214c7698099204534461238cd18eca5372667cccf1da6109481d4ccf9a22333c0378cd11b4e351c72780ad1a29351e81d806f20a2351c68ac0991a29351e0378d9d1a2b243c8114cd199a2333e667902e99a33344688d04b084240ea66dc1471c9d334681d9263011e0ea4211905314ea411430091a7294d333e20f903a999702b404c4cb38d0e108c222459f83c6167c2f54cab829a4f9264fc0c32d525952646c21d1b35322e079957b2a7d32163ef919098f71ebc8f64c61858e51040fd4ba38d6619d25adcb5b18c22d5c3d38ba298c31e943de8b6496b71ee43db879f16b5316602982d7039530f630185a29863132ca504c2d874e1044a314beb97d63a7460ec1431f152fae0a281471c512f9620b876329b9116e21c9270820b116c08280cc97af013ca0e4bd18b16570a092d45b2c4500262128127103e17d411380850466001c0008009013e048c09292eb25a1049e40a82330012049a5e7c06f086e) (q (ReplayFast.packedGroup 6 0x2b9674f82251cb9095612a839909a60f7c418949d063e047c16b8b0f192a06ac1a78341069a134c26080cf15ca452c8a783df155a37cc1f49491007a443c74e9667225532561a6831f023e20c416b8399293a043c64a8b2696470894591803d1b6932568a5822521152c8e11782251cba36d484880ad20fa2c8c76d4b279b46411c8249005044e392c2b580ad203e40dc767803f16471a2458e4b0f863e047c16b82a9069a0d3c5658b87158e159e0d281aa84ab134ca4e834d069e0c7c8468e51023e0b5c12a8acb170e159c1018ac7034a02dc2b580b5199640941108ffe8acf130458780b684ab0c7c08f82db05ae033c728908d0982134c1ef8831293a0d341a0834f04aa0bdc1ce85670f9e2c3c64b8ae5040e4a4c55c8abb0c2a452a587d1d50ad6026c1f983f5277a02d403694508acf0bfc06f91d5057a02dc04d80b507ea0fdc1fc806d27ee06640ee4255869a0d3c1c382c527b22c3c1bb839104aa325c2b580b5199643b4110906484ab159c5479145229237c4821868b03e60952587d3d9070e0b14307839d17b6346c64a87e5045607cc33d825584aa0a4a572cb2516062b945918b17161e1c8c369952d0f5a1d2445c893495b72b6c9e68b26a11b39441a784d3106252741a6831f211a06ac08f80df21822b2c5c381a5158e080c0ec809b1521423618f82d7023d394618f80e1023d2c762128e50960302648544ad195a208bc8464ad1a08e089c8024acb9596478c58e4acb8a3614645804ac7959614645634acb9596145c5684c97992e3a7c1158e4aa66b4e5c3af93349c83088472051e38a2e2c22206c40d2b39102e205840500693276abc8e7a98ff32745484831869a0c7c08f962b016e0d3c1a691e3099220c418f811f06825954b158585289e0e3c057829d015601b463f860ea3c70d3c18f852d01c6047a63fcc09027231fa22bd1e308ae051c71c44578276478a066c105019a115c26c549d869e0d3431e831f055e5272913d2270b19527605b8b05023d38aea4e8141027e38aaa4ecea3027a3e427f4ce9b02723fa2a43c3f5080e190a8fbc3e723ed07661fd83f503b10cde1b48336a90314fc1b895cea8db0ff4ad3545b923e57928f7c65128fd2e363d08b8c83f747bc18b81d303f52e5e04c80b4971b1c2c49c95c090630fcc4184b87970e145c28c8b8c970f2e1c28d8b96a8af332c05a5455832e1b2a563cac70a362b42a28c3dd07d5513e1bb817083cb0dd40f2860e865f01cc21a832ea8870ea41d383eaa86b06540e3542f87ea1014295542b87f25a92a12c5472a8950760a48f68a82f548c2eb54059aa20f9c74953a98e021c0c3f245d7906a4ea42eb90d4a7f31904a909450a78f0ddc9e353f788be1cec36553d98e060de430753cd86ea1c140f3860ea78f05b4096d6cb02594ef60f193bca78b0c7c15e83a926de07729dfc51b0a3228629dec1e903b94ea641a8dd2a74f24ac74e539d8a2a45329c3c67f22994db632085c8a6c701b40ee535789820f6425741dd81c2585a0ecc1dd03b109ee0ed80a704f54d1eafc83c08ff3063c3fc9410a673199c13c532d8c12103a98ac05d2b214c2e043918910da027c27294b0a613209c9c5530582aa5ac2324c6492abd486601f921924c94bf6212940729694bde0aa8d148a7b4f94a87853d088107660ec8034a5e31b4438652ed8e6a1e2a975c3a10bf94b861f0826ea367023c21e91b2a5b7161427d84a52a9e4804a9d91eb80e247aa958c3f928694a9e8ed838502de05d4953810302654a8e36a93d1252f4ef448e4255807a215c42c8833101e0952949c1ab179743040f98df2955b16c48754a9b80962f2a364c6b90d8617422d0caa915361944556419b8066066c36486c30b4259d2948c0ff0ab605c2349c64d0efa1a4c4848940a517069c0d54839add220e48c9527b874e4fb49c35205a7ca5084a3d51d18c0210e49a251759112510a5dfd4b7177d395603292729c87141c9004d8980c236225d5d499163f10249a54b15844a4b9a586c4832c4109d613a9174960b106c123942e9493069c63d4a3383a60a048e84a29a2be58d487e497383b62c123a5c74b0d4e1d3a4b6c6d5240a4f424b5c96b149228a42a3896c92d725ac519853d12e52a4672a8e42951f2a3c5868a910a8e2c7a547cb15151e14ec54c4b158a7a14fc58a4ba796be2e9c5d58b60a4e75814a10936ca4e30e9c2dd8d0ea4c74db4a108c82a34700f40f991a2a4ab07cc0d5524f8b6206aa5afc77316bd48e61d19238a4931a34b4352478d1a5982916c68d2cc947b6048963ca3570e8c9a3492f886224ba8cdc21d2b6530f62de8c3c990b0c9c642519781864efa688c41b1a21461627e96c8916b142445a50958d365aca847c3172bbd148e07f9480814310ac050451f8a46147a82ac433279900462169584800b0014008505388124f1a828c1f300724d4c8c18817001a56e2825c4152759402620f900912754116283816508b540ee8c48891275140be0a68fe0a047030c809c507029604ba803c14b240d3f86212805d284a54727e0c0650f0610e433a866f0492175499c4fb3885e021c8c4886d001e4db27d1c67f1f453ebe2f8842d2c5930de1d18c369f1f10e492a4f3987c24252769c04507c2423a73cc03d03e601fa61ec1970bc230f2728c44328364d7a727c03f101e222c98594ba9b4f) (ReplayFast.packedGroup 6 0x132407e834d0682048455481e115662c1c570908f0d9e1eac8a441e1863e0d041a680fd099207ac0908aa903b21b640f0837927b212f41ce81cf04fe177c23887ab0b1e423c18b8923123a210445988d703f257d40ce8ae313ee033ca96458f955e346c54544718db203f40ec834d06820c7c5748b11056e1c8c37f8449152a0cdc43d887d10fe227c49b858f0e9a183408f86f3019e0b5c23883af0ba1177e1bc855b0f1e513c3af811e83c31b6407e834d068207845748b330f320dac49e86510c9a2b6a0f0c7ab151e24cc496891f10ee48848478abd155e1c7456883371515048633d84c901fa0d341a0834f15762cc45848aeb062e1b4c0f08b350f3e0484a8941e1869e13241a68b0901fa2cc43698317135e26b418f870327b212f4589870f1236047c26988e701c2037c9de8afb03c22ca42ef8adc9553143c28d8ab3160e2b8484787ab0e46246c43b9221066e2a345688b0b154f156c2c6474b827651ca090c877244204822d0c6190e9504861a7836b0e520cdca3995c10efa048429a944f0b422aa49e6864d154d2b46a3995c1024214d4a27474bab961d2a547c6d9215107ae18f811f03b20d3416b8c2303d5285e9a385ce83d70e6405b40fd89aa03f458741e5960a15ac2e840fd83ca0d3c7ff80e309ae03f45928b6883cb076426b84c32a460d3c7ff80e301fa285c1a682bd0de61c0464280df05ae2db40708341071e183c03681eb015a07740548199266a513c0b486cb0a0a158c3c38147027638f40338e3281fb0af41a7834d03b21bcc3808c851ffe038c06f82d709862db429684d706820c7c07e8377278e183c047952300da02a40ee8199266a513c0b486cb0a0a158c5818787015a07940338fef1d4107966358e8481fb0d340ec8fff01c60b5c26180e109ae03f4afe81e481fb0af418f834d03b2135c7ff80e105ae0d3c071852d09860d04afd80df01fa2b441f983f70aca0fe457286f3190a4a143398b7d12d62a3c3e595f696fb07647ff82d7069a2e8a572c3f31fd242246f89043160a15ac8a290e916fa46dc1f1910c95a30d3c3798c850e020d3415e93f9078217324b5cad115ca392a364c3790f1d03f615e834f069a07643798701190a3ffc07180df05ae130c5b6852d01c2135c18f837503c2023404883fb01fa285c9508fe927f20f044b586c90f961e3a611cb05174715ac2e641e5815e02dca9181ea83c30dd40f281e096db0e9c1d683f527f21742587cb0f01692c9626b84c32a460d3459241eb8de63214380834d069e0e641c7829d0552477c307806d015607ac1f986b3033252e2593d03f2df23a5a592c0b70ad6175a591c28921812c0e1bc87cb07392bde3008ba2956f41446118e1e953f594c5b68e37026e38921c8ce311cee04fc70f41d983b2038c7ff42558276051478f42038276051479041d995ee0d047ff834d01c22c0c04d83f7272e2adc12a83c505ae527408781d9164a06ac2d88b8683b32bdc1a68fff01c22c0c04d8ab705ae037c1a7831f0722076459181aa83b30764101439186823ffc1a680e11606026c1fb939707e609541e282d71062527418f810f057a0e449ab839d192a02d42c48ccb164e513c8708fd3214e1a3454f4b8782763f4a57bcb03069a3ffc070809b07e62adc12a83c5069e0c7c15e8b8715ee325625e8b7d0bad0e461bb83790722489a5bec3d52a460f5c38280b5071e4dba5b5c3f707e60ddc1bc856c964f2c9405a8ccb21f12c9605681ab21f23c5489b8ff51c06012c0a68ece96072adc12a8fff01c20f1416b80df192a20c4a4e834d06820d3c5938b871606135475690251d6239b40d5874304562c92581c3991cda3ab40d58e7b0456386428d8b02964f3ffc07082d704aa0f1464a949d164e3914a6f8e7c964f527464a8fff05ae534a591cacb034a2b1a57bcb6b0a362df255bcfff05ae038464a8831293a0d341a0810f1c822adc8238e9f0096026c66583f71e124e5c89690371fd92ade7208da31ffe0b5c64a8831293a0d3457b8ccb1db6392c6a6804b164639ac64b81f3156d2c8e1cc8ea31d1e160c34483e718892bde6d18fff05ae0954418949d069a043c05a839928a22bdc5918b26a8a320c48958e4110620f9c6f94b2396462bda720c2551ffe03841e2883121d5368e12a8fff01c20f1416b8c95106252741a683411c82026c1fb93971b462ab68768aad203d368e0878ccb1b46411c8968fed1e12012c81bc14d1bea3b3e21294509b47043c2d890371f563b3c212814d1b4600fca28c3e72601390674f8e770b62392a70ccafb16120ec45924b6d828a04ec70c4a91952208ac7204b6996d2146c28b8b7896d32db428c8b68a7ef5a0c7cc53578fc61a928f1cfeb026e3e2a5c7cba10a2e2e3a8a4d5cb2be942a6afa94710e3a2bb2846c6d90a361c8c18b87972b9932564188c952d854146a0e81431ec93256418949d192a42b276dc2a9040d325612a80e105ae037c64a809310620d0476d8399204b0e3c22b80912bf64e5c09680a9080a141c28480a5006a16349d5935709b13b6e12a80e1078a3b6c418814705ae043c0d590c1155a41446f94edb812652747ff80e105ae4094b4d822f044e3b6c63f502581260aa463f4fff863e047a76dc34d071e06aca1a8cb50c1d3946113908a9a371c8c19b94c52be932568088b0f87320c8212ac4d704a9)))) (q (q (ReplayFast.packedGroup 6 0x11f49624acb89fe1cbc298458fab6e2b2c2c74b1385ae00745894b6b8eb21dac99485c508fe51545894b6997362e743d78b5496cf525c9a94a7baab648bca5a493388c224ca3b6d6570eda11d4818447b88f64adc53d4b4f8e0e1c141ea4b4d829204f47f54b41914e086cb6e4b3d8d2e519a59ad2b708f64a3ca3c4b3385da0ba40ba4b3181ba0b22314c6290c6a103a596c76f0b1d156602a84110ab12cae9f691d096530c6c19181c8964b101c1fa8247163f2c3c3204b1b961e090ca434b13848631624b6c30d12d92c4626889e4961f1d643b5927c96171a34212940708852c261f38b08871f0e3c1474b09807e4fd2559c21d15652c1e0268aeb01692bfe20f83e511f52bee11d856a8e3f1b5c38f85930d6d2bb6212809f28425802575c23f2bf92ba6283812e95cf098411293b495bb10e44438b1f15b924a62f88425044e098449480070002166c9ea4ae58a9a0924571c7730ce9215611581f310a92af61f2933285e70984a758abd05e52b86061804d22e92b761f088871116526456dc8a90ade51ea568d2b7272111f6062805305ae11f40764acb88124d9c9cf4abd87ce0174727882129d52aee03985e507b12ae68d984ff09fa4edc9664ab384a2565a557d51b2d12588a554d1992ad925264a4919a90ab1a0442a4a998c02147e34b8d26891b123428f452788721a5493f45218a4e148254bc3272321250e0c18a788d5b1b6c16346a78d4e1ab4236482b8a8e0dc4a1295cf118a250a085c10b29b5046607a844901b612744158118951b1b641648867100222e449b846d0d5a1d22545d2ed23f219024b5c2470ede5af249ec4250846385a499c5a51515228e2f88431114521261128d9a8ec316243b0483196be2eb45b3478d87ce563a30bc5910c1f23a446885b88b37461ca754561812e34021c7c857108a4be20f2c0392361077612780d3263d07662b0838502121e3c36284ae825b0f9c01f805d084a185c2219469163a563c45281d3062a4624519809f107604a61b680f310d5048600a812925a103f62e0927a81c70f9c58e40e180ba4bba06fc31f069a076408f82d701be308c05b40df81c20a74157838f063e047c16b80df106207642d28341147e038c42481472d9e00e416281392d4e3eac8c08fb881c71c143818671028e04e463a812d19f624f2070c2af07320c7c08f82d701c620c409080fd03b21bcc1a6834f01c21b0438181e517fe304c2c0859a81c30c7c08f82d701c207641a68a9903b9166e5548b8f0a362e2a0eec38f057a0d3c1a681d90de6048418f811f01c60b5c3c68a3f10920a741578acb0c1e20c449995210d6602bc03680ab289e05a49a893450c820fd40ee859b0b9d2126307831f023e037c0ec86f306820af49cb9335025a10142cd93628f1b0c7c08f80e105ae0e64418834d0f1a37e47519049226242442b595fd21e230548a9478d83b20c7c08f80e105ae0a7415783991062048407e834d06820d3c54b878d0f5a1edc5968b4f1682083c5db907c8f1b0484418831f023e038406f82d7055e0764424834f06820d3407e8a97147e2aa43c693c7015a3a72424c34d069e0fcc359809b12d63a7c5468e8e8f1b0e3c307829d055e0e6418f811f05ae038c070812103b21bcc1a6834f155e1304424816915661e343618a1695670af43c3928f24fa4ef43394849871e183c1578399063e047c1a695f70d92182442486c5278a12ba557c2d701be038c37982bd16da4ef455784090e6e19cc3c64aaf88be1594afb928f0ce52aa65548ba50f3e2e72554c7970f562e7a54bc29d152e2a662b595fd0b992a5e72e8e8f0b062c6c5a6820f16792a566e18d45029235d2549c6cf2a612a3e3d68710951b160c3448b189517011490e83b8881b0eac1d383f50a5e1252205c1c1036e1bcc15e9395081a102c4d646258c4a45424d6c73b24f904860ec812103763b6a49ecd2100ce33aa496c2ab240521f609c8143185507ae283939682430c7c0f58121023d177e2ef8227202d177e09c81431e3904861a6834f09920b5c09083410bbe21f20f5c1eb069a0c7c4968ffe926725ac0a38e2f027638b41128e3a925b038449645df812606ac2ef822f2d2924b6157839d016e12f4b15892d013521f609084c903b20d341a0834f063e21f408f492d96d6163243ec2d70356308c2ef96f31d59177ea90939708ae163ea1595b686d30dd414e839c83c30dd414f839c824307ac26480fd069a0d041a7831f024207845968abb16622c2457586d3055e0e742018377166a2a5c394887c83c3048407e834d06d20784595858f097a2c422c7c0fd069a0c7c0f5834115d21c8c43f847116662a5419b887b118250920f0c36902420d341a0831f0b1e2b9c55781e110fe2bb20f0c7970e3a07822c7c3690db2146c090834d06820c7c39185df157221fc55e87970b1e51c4496887724422b4243fc2af0805177e39186d90bbe21f619b887b123e1d2e18b870e8bbf07ac1a6831f0bbe42343a545df83d60d3418f83790bbe0e741578a928e972cbc54c847186ee47ca0f0c1e128e10da626480fd069a0d045598b0715c20c5c391836916161e5c238874b28b621ea1b4c4c906820d3457082b701fa2c1c37c81eb063e4f6425e85df039e2bfc5468369066e03e443c447189920d041a68ae101fa2c1c36795f503c3516c499412183d6) (ReplayFast.packedGroup 6 0x1ebc5064bef874e335458f4b499692298c53087af13e92fb65f68a41148a1eac51e4bed97da298c3db8a6697db1ec43d68a60971f280c50687b114112dee5bd87a70f7229a25c2cb850f4e1ecc5354b8594ca1e745314b7b93fa1e7c4fc4b5380f2258a5a4cb4913f61eac4fc4b498f721ecc53340bb874e43f405d8eb10ac22d4c86783a92c862d245c2840707ea381c69b915f161e190c2d2890d21392d4e2b08b5316922e1420383f5075a00b41fe8d3722be051c32092ad229d2d4e5a48b5322be24ac34b806722c12d261d48b8f16f62d24b21826e971f02ec05b4b8581763ac45a483a92c862e3c5c28bed17de086c5a494c308c230140a38df8980b0fd41d683ab2062587a5c2cb8504362d24a768817101e011400f803107c6050ca9a94c3021e11840738f9c971f04e47fc4b8587522e141d48b8f180a12147be4c05971e0eb41d48cf719f2101c1fa83fd026e3f7c94191fc971f0eb41d583a919ee33e4818840507ea14c25c2c14722292e0e34391b0970346244488c4c96ff482c4be4b7b9d6202ee05d913a96e30c8c9014b25903e45d441040bb8176433c1fa801f0476026a05dc0bb04fe2c943524b4d8e0a0bec17f870324a52c9600f86608177025c1d3801f075202ec8168b25160a33e46708d2501a2317205dc27f172e2d3405d83f5074e0ea486d841f088622a440795a5204e468c6ec40bb969a0e9c1d480bb21b60f946ec40bb84fe0fd41d483e10132449c77e95a5206a02ec83d4b4d8d1a457c04b8687164a101c1fe8b4c8d531a1c3544b6f825220ec0fc4b538752448a58fc40707ea08f458f4b4da97a34e25a4c3a721f92ce621d808f0a0a4cb207ec41301f92b5e176921e883b1044240951e87731a3492a958c867b10747148caf083a38a457b85c50b7a541c20b8c09180a16942e1841d067a4a34ac3433d97d60cf43ac8605048638a46048c05082e4adcadb873b077204dc71c8e1d0f9a2b5c94195f7087a4a9a1dcc605048656dc33d84170eb239ec71480491fb61e043c38eb11d5e3a4c1dc85830846572219ece29067a2bde09b8e388c534e44758441d9812171473d8c050b8616946a8803f16922d3474983b71952222c75288a902d22ce49a895871d3a1414b00923b11f62bfc70a841d08463a240478eaf0752129496b87870c5218e457b856304e61624736868f1d612d362e294051cf52d262e28e7b280a16942e28e7b16923ac433d8d511cf600fc73d8e930b0631125a4c67b1aa200fc34a8e93280a3abc2119640968700fc1f3964c9673121420b81692b8e588257ed2eb1cbd2b165a6920f1ec92a860f391dd0cdd2a366a881491afd2a0e00b801b0946117c1ff83d69423140cac34a0f8a0a561a49acb8f1de5243610f921891d72cac20983c2913f35041378da885c31644475889f05c2242a47ac6cf0e3a578a440c0db18fd1ffe19182ab08051d3e0d2861b0dae57a4491891d11c6235c2db86ab2bd5168618992f111020d8a28cc5190b422a3a38fc2410ad51aee4e187af13810c1e18c87ff0da61c3a14ac295060e2a5a356c3751c3d1a9e36d81a3058e510468d43078fc22dec183818515050c1e26a8b7b060e2d0c06f80ff02f62a82183c307158a0c2435684d516f6133c2618b6f16e21b8435382c8860f0c1c14a8a96860f1ab43eb8b850db61e5414a86bb170613545bd84c3099e2dc45b784490a2a11b445c89350e9e23d430c830716911ab626786ac8db31f5c54b46bb8fbe1c62356c0dd16dd0c463d9828d07190c1e1a18afc852b1b9c5b786e30e260c1c188829516a50c463748b43060e2a0c18586e716de036c15a86e516fe1b8c5c2817d0622217c4338801239622e438f84bb16f614543da8a8c860f1b9c5b786e916860c1c55086e3170a13545bd851509862dc43668e2501ba53da183c7130e2a1ba45a186e716de1b3435d830716a60ddc1ce8b3106123512183c6e716de1aec07f86e3170a1ba45a186e516fe0c1c35695f3034e033c8ff8ac48d77130c5b884d516f61ba45a186a790ce22e4af74295852a2ce43748b43056a1b945bf8b850db20c9c54180db06160b2442f88671002472c45c89370d762a841bb871f09762dec28a86a7151a1d343d8861b1706243457e471f95061b642308a0f14222dc426d86ff089203d4470849d2a5a15bc38f842709ce234e469854c8d77472c3748b4306160ad435d8c1302fe2e045bd84bb16e21bfc48981290792073c2f54e2581e603e454184c316e10a561908375064e2a5c3728295158a387e14c839c852b2dfc1ba8b4303da069c0d581c5052a0e721c7c5f5071d386621091f69b472d4c0c38b7a9b37108cb40436386c60e326a2c2a91589348644d863c9a370a04aee4d01890214b2675d36f07b9325e3738a96992b3c9c0a18e36990b4e3405546df80f21b7a63fc30b2bb5254e06e80d912a531d615787cf18ea091c3524c75855e02da635d209028631aa630ca9f048e332c1018f65026e3f3a36fc6df034e3182635c1371c6130ae48e947498271bf46094c15855e0c9c2014c1383ae04a25ffc04b2705079e33781e70ce92ede20985c50c7d2eb62cf85eb075a00d25d2c3032d8a47140f181c2974708b412790c50bea001c0008213230e56225c7c24f04ae41b2548cc7f15223ab25c5d55125b52df6121863c8b1f1dbc2c74b6da37a)) (q (ReplayFast.packedGroup 6 0x3c7c1a982d71336026c6024f1f8f460af43778e2507ea0e9c00f835305ae026c60289b09c7b007c0188e3d10cb03b4242872d803e00c407686ed09221af405d877118c21cb473b886513d938f624883a707563bac4e3830d0daa3c74a3a891d10c22cc471e89e69e3b02ec24885611e3a27f43d089ed0a4a279c06e8c389e3b1c0c1d683ab20613bae05d83ad074e0eac3d18eeb0dda12542928e770e061cb42b091fc9dd71af420283f5074e007c0188eeb156e026c11d834b0266077277ec34b01362ada101c3a704063d92775c3ad075630e463487031db715848184c69944e03744eb4c39875a0e9c1d58c3b18712fd605d849113f229042928a210d7a10141d683a7075600c415e834902663a7c5fa896101b230ec8184bf58dde0af41fa83ad074e0eac18f82dd206256946348c3b027a2fd274fc3f5074e007c1a982d701363a7a767ca21003e00c44e980ed01ba3b3a0e5ca210d7a0e9c019801f00621dc48f286ef14a2274c07680dd1d9e0d2c0e589ab035306a47974ecf874e3d9420280310266080a520c40507ea0e9c00f80311cee2904381872d0ac249f437686ef0a5603b451089d30a2e3a8e06e8f649d430eb41d3958a9c970eb41d38e4a9d3f30144d54e779cee292c3d18a409cef1eec3d48a6890cb1e844fe45b993de06741d68033003e0ea44e381c92bb2482c43289f111c616442dc4e6b874e43aa72ec6f30ba139161d683a71c89392e37285c89c8b1b942e84e37875a0e9c2e44e2d94c229943cb8a6298e31014373840c987330e481849b986ea31c24d4c3f5003e0a8c04d49a393561eac4d449879346261c4dc89cd0d4e29126a5c55b23b526fe1d389be99370e9c6358c61803e00c407284c901d93016b7890f897df0eb41d48e36958b2654529928b13a90b661d683a70066007c2e685c905b2070a0eec3f5074e0ea46358c610406569480f90a320ca3bac86881dd21d90e46562839089230e9c35e83f517de0a8c64d90a7092239ecad286a51ba6081c92a899097df0fd41d3801f013626fe73d8491874e335466c8cfd0272051c7e990eb0ebe3014248927c8d7b2fbc72286bd06ea46741ce831b074e007c018866101ca352a35ece4517de0e9c66a8cd9161e26fc71686bd03da02ec20383ad0066007c01383fd075243842c18e5d01560ddc1ce82eb063617ac339867918ea070c7259487077a156c3644e5d803e198405949bf9cba38b405d83a721f61a145f7906904a21a8c4df4e5d9c8a2fbc13cc37504f20bac1ce4e4b93720a044d14e419c82392c52587971489392e3d087ad14d539065338a690f36290271ec6ed092938ee09c8fd29c630eb41d4866522dd38b65f783a7214d26664cc81a3034a273a68dc9fb01760ea45a489f523be1ec44f889ed079612ec4f44b5396a62832615cc2b14d61ea45224c2b8f6a1e745254b7f9856299c3dd8a44936b0c64b1b497794d21e745334935870a4722468c0bb13f627e43cb87ad13fa540c4f646bd81761af44688e3b126a0e1c193832311ca38f44ca493581762d24716899112fa1ecc4ca48e593220c8c4fa48d1874e335466c8b0f126a2344a4388e50c8b226c32248e581762fbc1d390a70d7a2394a4382eb19aa0eac68d831d071627e43cb89fd06ae1ce44da48e5871627ea468c9350d7a2dfc30680bb0c5e2394195831d19ee25dc5338a5313aa1b542c888d09c5f1eb44f64c2b8f5e1ed4520498b92c21ebc4aa4977817624d45bf86bd0c5e23941958cf7063a18344bb89ef0b22271c4fc86db11a316d44688c2a92ef2fbc1d390a7071602ea472c6bd060a2dfc30680bb1316346c4be899513120c8419687b50b221b5c4bd894d130e16d426388e51306200490949358d7a02ec1938323132638ec4ca8797132e31d435e832306362fbc1d390a70066007c4bb81c30356087483446bd874e335466c8b0f16fe2fbc1d390a70176101c1fa8e310d7a190431d8b491c820bdc71789349c832fbc1ce4e3196fe38c47208e1f1c8b2fbc1d390a7074e0ea405d838b2886175c4f24e4197de1a8a4bcc73b2b0e2c6a49ac98b074e009c1fe837506f20ddc4bc899728da02ac32a89349c632dfc5f783a7214e02ec01383fd071625f41ce840303c20ddca368979015632ba5bfcbef01760eb41d485d50bce482c2f582eb05ee38ec4ca8e410cc638c41ce8b7e9c8302ec4c886bd1c7b1eac4c94e3b874e335466c8b0e9c6f198c2f34b7f875a0ea45bf89f0949b0eb41d48a4d24162622718c9950f3a265a717c1b9040938b619586bc9c4b1c0c396927c9c3f101c1fe8dd98ffe0c8c0f086789b53427c830821f1ce535165058a0d0f2e284a4dac20704160bbcac346bb8d7626d268dcd1b132919161d683a70066007c3228d398dca173a69bc3a719a934961d38cd899c3193487d4cafa1f641a41308eee938726fc4e087ab13851af620383f522ee4644372863a85cf0b9c35e919097df0e9c66c8bef195e0ab46704cf799ee296a670c3a70752175c11e840707ea15845878643074e0eb42e786f307520fac4cf89811392068c0d54caf847a101c1fa8bef0ac22c3c32186970066007c6578645033a0ea41d685e704fe338268dc97d0f5e264a67bca590f5e27c2670c3a707520fac2eb89811416281c50681d5152532be05d83a70752226c15583eb18bb175c609c9e51416) (q (ReplayFast.packedGroup 6 0x14ec06d85811f11169e30d82030d7a2832101c61b0ac20e443b980bb0f36080c51b86b709aa186c4e784d1098e007c01880eb098e286c4ae80db140a0ea425d8a2b23b229341e58f76840702ec3cd840507ea007c018820309ae1344265895b0642286429489cd01d6145e06d8516840702ec3cd83910b4e1dc41018c971431080e2b083910ee61adc26a84c70976285400f803101d6186c1d683a90f5e260c9058a1d0796080c7bb47af939600cc00f81ed0e591dc650184c713fd169e38e80bb0f361bec0d483b10b4e280a35bc701080e101437485eda4fa0d0439d45a783520ec423086d70c36158438083a7003e00c426a83210976255c4e480eb14020ad406d84490bda22ec35b952d0b56169c94a8b1b035517b6400888087231dcc0e581a9017627ec1c88799098e27d44f381fd8c3613444f783b113c9072e0d480bb070e072c3b9879d072225dc5c284d1098e186c5068a250762294a0eec0bb075a0ea40e785ed19ee075c1e586bb093e14d4ae941cb839602ec1c381a90752510c41a8c128397077453580bb075a0eac1d4877111361b948ef861b132a417c52d81cb14c60c3c14681d513c21bf425d84d5056e0d84518896301ea21ac41d81fd09a22d4a3b8c1dd14a606a43b88a4509a228341d884c714491dc60ee86bd141a135c0c489628e7f27545298033003e2654396c1c925151af61908a53035200cc00f83b1144a1b9c38c81c9158919165098a550762289a30dc6450c5e392a248c3a70752175a18fc3ad0752281c905898083bb077400f8031063e124419095e08923124418f45b9870a4a42292c3852c150c7e05d8387003e00c407680e706422dfc1d383a909a631720eec0bb0f5e10141fa831f03ba12442988a210a363e2a248c0bb0f5e12445bf4499876228da1a4ca4f0762287a0eec349063e16e40d480bb003e0ea40ee84d109323e2c71487430cc254f20eec5b903ba145e9df8f8a86930c7c2dc81dd06923e2a24cc0bb0f6a280c26a818312ad0d269df851b0282289c6a58f28863f0d2419080bb0f5e0e1c0d48b7f12ee352c24c8517144203644c5831f0de629441d884d318250c7e18f83f505ba569454f4517874e0eac37a8494893302ec5bf840507ea14c4248c4c9030625821a4c0bb0f6a0d240ee820309aa273406e8a1886931ebc1c38b7f13a6035c06e898b09922882101c9531396035c4ac41dd898e31c20d4c0bb074e1af424881a904060d2428b81dd0b720e4487c849914d61d0c7b284c718d1126605d81dd0a4a1e7424c81a90176080c0ee849109aa0e42292c1a903ba145c2dc834909221af405d83a713f6271c87c87431eca035c06e8955099e279a1c8cc2b13fa27ec3cd89ec83bb07740d48701075a0eac76d41dd83521b8c28b834909221af420383f5074e0ff43b892830e660d541c8823b03b9145e1a481a9003e00c428b420383520c840d4801f0062080c28bd5e101d9080e24885170406271c4fd81a9075a0e9c1d585b906b2417c37389e70a363a8a28bc1a905cf1b8c1738e24840706a420283f5003e00c41a4861b099e14c40768525003e0d2401881a90c36133c07683f5080a14c41d389d5144a03747b28517148a352c101461b893206a41a4801f0062039429285b9880a0fd429784c70a61149605d834909221af41d3835f156e08ec1c58e6e8933060c4b14349864206a20e5c1cb14c61ef452241cb8f661ed451e41a989221af405d83a7035212642dc81cb1692299c87c899b06923a84528861b23d226aa1a4cb7f006210140998c9a839712640d485b913be14940188405026602ec1d38a4122f625c40918c671c4a072c37783488b731264292872d0b723bac15e86ef1c491cb605d84911692266c4df44998a4a00c420281a90266124435e80bb075a0e9c1d489f913b21be415b872d169227ec87c8bef0d9e1cfc3a187ad19ee27b4797896711a20e140ec855b0c8e199c4f4878f0d761ae40eb85c913de164448590d521e623a424c88de8e5b12444fc85250ac238943778e3c8b73007c0188f1f10c914960188405035204cc24880bb074e2dec2dc89f913ea27f43cb89fb13362984292872d0721149624885b914c2271c4fc80bb13fa1e5c4fd8e77003e00c429280ed1e39298605d849116f616e44fa899b13f227f43cb89fb1e3e3c824cdc6bd07ea007c8f4809a8b7302ec4bb85b90ac2266c1d683a707563364818499b93361cb4775499b806210140d48133074e3c9c78f83908b7302ec4bb84911cee00c420281a902661af41fa83a7003e15840e5834906a63a7c7d54349874e0eac76786ed18c212520e5c3ad074e007c1d5803117ea149481889d301da288406e8c3a8353124435e80bb003e00c47178b7b1cee06a44bb8733069254140768eeb1442274c53080dd1872072a0d4c0bb092238bc73b8b7b0d7a0e9c00f803113f227d44fe879713f61ccc1a49505138e03b44f386d51e3a03748f2834b0b7227bc0d4899a9cef39dc9544e2f892202ec1d683ab20be3df477e8b7f13f238bc4fd4efd880a0fd41d3801f00620d2437680ed0a563bf27d5c09b07213df66a590149e5f276420283f5074e048c7e7853102ee13244aa4d4b880a00c40998d4b025d25de4bb87af0f4629aa793c3f5003e0d4c04d4f21806210141a48133074e31aa78fc6bd092202ec1fa83a7003e) (ReplayFast.packedGroup 6 0x9fc8f84123834e048c094c4c912c9048e4da807903f5046652a89970066007c18d8b292516275a073c0e701b206a463a80b7290e515a073c2af01b1036e06d84d101b6131c06c80e503520ea407386b7052a191451389d71136477c25d84d5132e297451a896506121af2073c0d9064e2c0c4d480d9064e036c263840507ea009c1fe8369015e02ac2ad81d881b7036464b80bb0232036c5c780d9064e03940738b030e02158458f840507ea00cc29481231c8a08d444d8cb70dca10141d683ab0062417c09989a9153d048e0d480bb06921ec424c8a1881b7135c26580bb0232036c19089cd0f62274206dc2c50176046420283f5003e00c429480eb01b6286428b895a81b71b6c3d88a1f12be145444080db10ce22e425f952d1459046606c80e5017610141fa801f07fa00c408c8123058a3054525829509ae132c4b284bf0a52289c07580db0ac614542bd8f8882470364193812301ca0c844eb411981b20c9c1ef811910fe186c2b0870101b203940d48407080a19144eb86e70bd9048e43f80d882330f7c06c832703c2186c07281a9023211841d886451376100c3ff82a51312269418486a6823303640728119058a0f7c30d8327035200cc00f83a90dce191420187ff054a07244c189992875046654b80d981ca072c0d480bb13fa03644e38129023227b43d889f50c362fbc09189ef13e2255418581dd0762279c373871912fa075436f41dd839604a405d811913da1ec44fa812312aa03644e3840507ea007c01889e50996279c29480eb0a2a036c2c18f7e823304a40e580d9138e2c440e581dd097627a426389e703520ec44f7889b1a3625f426a830912aa01e408c41dd898e279c0fe81a88253072c07289fd01b204a48ed83588253072c05d89f90f5a27b406c89c70db603944fe85350aaa156c4f4896701f204a44aa81dd182608144708202840b072c4fc830d117e21849098203898a279a0eec1cb13f20ad4186820313b20774462892528e907760e589f901f21be405d8b4901ca27f424f83cb13e2322c33181dc840703e40e589f90df202ec5a480e513fa0eb41d5873920be0dfc1c186470cc61aec67b836d03ae20a417288ed118a242c47089ef0de2279a094c1cb01ca27f405d89f90f5a27b42aa89e90ab6259c07c853501b2271c18684c9117a279a06cc0e5039627f438180bb075a0eac15e832113f21eb44f680d924fa417c38d89d9025227a410185350ab6259c19b80f902ee21ec4aa88c1099223844f3420383960eac1d680e513fa036482f89d9056e0c844fc86cf01761eb44f68703057a49f438d8d4b0df22d240d4820312ce23441c285b902de191c333866302e2255404e86bb19ee03c418c836703ae21d42c68269126e143c13f874d0c1a0262101c1cb064227e405d87ad13da10141fa817712aa13240ecc5310b1904a607281cb13fa0c844fc80bb0f5a27b41d481d9097a259c0bb895481b3072c19089f90d9e02ec3d689ed01ca27f40d4840507ea1ae437a86f30a4a279c29889ef12ce146c1d88c13097216344f4853509a603e49c080d912a9048e30d89ef0352133c4f383b109ae2792073ca650f62292a072c1cb01761dcc1018e41072238b4073879713f2081405d8797055e1c74091837313a61b6c1fa8033003e00c41ce834306460c944d5809b1326070c4b080e5058e068c06b88011e5a386c49b8147045a1d32091c0bb0f2e274c38e86fb080a0eb401383fd00620ea44ef836b055e04cc09489930646482c70f81e1073a29644e083770caa25c405581231f7a3f241278eca82532b5c36d82b5061211c44e081d302520e741bb8971066e21ec431880902ee2cc407c8961144212dc5174129856a0ba4192896101ae576c42f8129081621aa238c309056a0dd471881e114b20c940ea896101ae576c42f887710d60cdc205c0f512e228bc2ab8170858f0c1419182c70346264a102c203039602ec073879713f21dcc1c88e2d063602ec3cb82af073a2b5c1bb80df12e205dc4b040e78176080c3b983911c5a072c4fd8205063639040738581080a0fd41fe85310b1a12e4238856c81cf160451281cb13f6081405d82030ee606a41d683a7005a009c0188d450762294c37980e701be0c042e783410815039e512831b003e00b4013803112c6039c06c95bf13ee0d044ca840b16a62f0a2c0c203039627ec05d8773072238b415787730ac2072c4fd82050dea58c4165c407080a0bec1b989ac840b0814512820301761dcc72081a90752131441a8d44840b072c4fd80bb04061dcc1c88e2d0596160410242cb93aa080c53380bb0ee60e4471683a7132a1cfc165819d0346173431789ae8597275418686d50e1e247443080dd059508160e589fb0176080c3b983911c5a1584203840507560c8c15582050d4a0e7417d837312f1160617b82eb23e50e463cf879914cd080e3b980bb0722080c2c084c70b4e1adc3b889d503520ea425d84d109aa28c4506896307620c2c529889b23be265435e8a5a8d6f0af435b477181761e641018581098e169c0d483a913a212ec26884d5145a28244af83490616226c8ef899114ae1af603c83cb0231169e5128799143d16062c087990f3628f22c0ca630f4a2912101c773017610141fa801f07fa00c410185a709ae13442658963097e29141908a250a5228c42b189d501d6)))))) (q (q (q (q (ReplayFast.packedGroup 6 0xa3438e8365097e009c503864d03aa1a4ca37912128f624fc4a088a7107e242444481f92c321a42143c033141606fc50487d501760b9c50987a7058a2792019c981037e2824019801f050e28141888a0d05b202ec3dc89e5069e1cb44e442d994121e543e295e9142612fc48d82d9140d0c4650281bf1412101c1fa873d01b21eac84786150c76249c44183350fa22794524874f062227244cf834713b50cd65048a13097e009c503864d22b90a1e14381bf141202ec06c879f141a284c37585611c490a1e0df8a0913021e5414389e50fb61f445068a130d9e423c38e891d11ae0cd2205c3710a8e573a19aca0d0e8e183471b86f128e227fa143c79513020c5c0df8a09051a0a1c50687c514260d94a198710850f0e1c18b870914120eb41d5873d211e102c3f3891d124e2184441831113b61ce482f842b0de2272419a89fe837f0a1c4c084d514160c5c28b87950fc61f643e689e5141a284c1b286cf0e1a246c491891d124e488442088d7110651bc28d8a05037e0e3228dc6470e3a282c367879513020c5c28d869f0c1a1d1a28bc28709aa282c06c8a0d0a2e149431891e88a4b26045028033003e071c2b3899e8a370a8415389b71466267a26ac9810ac20eb41d587010fba135425d80d912ae2804506831501ea1bfc3718e250d96284c38d873313b60adc1b5851b13ca149415082a7136e267c0e9887922fd149606c8a0d0e02158458786a48a370fd400f82af06a302dc1a8809a850f0a1c50587dd0fa603645064287875a0ea490582ad0ac20a1c06c8a0d0a2e281428d89e50646387c1ce86a105f62c3a28dc6d101b2283405d81ed063e0ab42b083130f461c3c509891b123a1f0c71288e710c226dc37781d71392242c8b28647133e18c4350428783da0c7c3ca87e30fb21f344f28a0d14260c4c367871d06ca1c3448d92212ba21df41c88647136e09ec4b48547140212f40be8956837f19ec28b8a0d01b21b3c3ca87e30f9a279450982870e3a0d944cf862f037e2724af392a318f6246cb3d92210be21df228bc56107ea1f6437585170176389450987a313ca0abcad280b6857b0af437786ca89bb1c0426e436983da00cc00f82a7038e0da40d54517875a0e9c31585d08a231bb471244cba396238225fc3ad0752009c2f344ad893e42ec9249136893f491c24cd22d219511c6288886c85b3239c3268910837f06fc238402d880e0fd432082d8804f101c00f802d004e0ff401883a903ce2eb43374471875a0e9c72e442b875a0eac15e8c0a88171c0438187e688070bb4aa043cb87560ea408484ae87630c6438643918caa51fa0e5c1cb07560ea408484af0b121fa20e5c1cb01b227ea1acc40707ea0eb41d383590dca06e49b6436181b21e54505896d13910c46187836106210e0e1d383a90bae0fac4c04369874e0ea42eb83eb140a06944cf4359875a0e9c69c41dd89fa077217ac4092891076617a81d886930f8ca1f4341807e54d219bc24728ed0cd63708b30864f106cb0941298f4e04a2185c045076d0c163cd948085971614b6342c7809a251213dc29b04f50b1637186d8856b10d455d40d98e7a0362155c2bb2761028601c80a0854b1fb438b429f88563f0214ac67f239d09a61fb9658840b162c5dc420389fa31ba0fecc5720a907ee0458c8c83c3027449541dd8d8a3cea0ecc2ed095907261fc9052825319ec5b1412388461de208cc04317e103e621685f881cf096c48240e5874630d206dc3ad0752482a06cc0d90176036c0728bed055e039c06c80bb01b603945f68e410ffe100c18d830505d60de499c80f9132626ac4e086a713a503e63d6898681cf036405d80db01ca390463a8bec81cb510c06d83a7075203942eb8a0a81cb036405d80e501b6039c07c81cb0d9e1eac504811904fe048c0948991062e1c3c48d887703920da44e141c981760a8c4d186a7066a27441a089dc82530364154811882470eb41d4832511ca257c8f881d303aa270c3368a56823302ec3d580d901ca036c07c8379073a0c9418d895f13a2048ca3a40f994d21eac53240e781b6036407281a9075a0ea42b080e706460aac3ff920b0d5a0e745348a5d138a0ddc1b982cb0df21b3c0eb897513c603e432286f513ae0c34645812881f30aac191892d0b861a92073c0db01b2039c07c8993055e1b3c2018305064a0c6c4a681c912f503e608c8a0b062e0abc63a840301f2267c18d89b70d4e272208cc119064a21fa08ccbef0232258418a82af080603e418d89c113a61a9c63a89aa8233007c01383fd023209241578c75016e02d4a7f8aa701550466367811904fe0a7c4a889bd03aa47c208cc3170d9e100c18d80f9136607244a840f988060bac1bc933881cf039c06d80d901ca02ec5348d45132e1b3c18b811913ae03e44e281e1064a25940e4c70f0247247443080d781ae31fa07cc0e501ce02ec06d8d45132e04644eb8a69062e1b3c06c81a903a6048c19280f9073a0a9435389b081f30c5c37c837706e625d44f184bd146a1d2c07c957b124d048e4cb81d312ca47c413f8281136202dc31794568233039406d8a690d9e158406c8407080a0c6c1a086f303c21cec16589c524fa0e740e9830104fe037c8f8896481cf158406d80d901ca06a405d80e714d2191452a8d45132e1b3c08c81e1138a074c09189d70dea13241658965073a) (ReplayFast.packedGroup 6 0x276a016c0bb13fe009c50586d31412007c146803303521e54385828b123649f4910871b005a38943998a1313b647bc1b589b701b61df2016c0bb13fe009c50586d3141200cc0d487950e16248c471858b0b12251c20383f5074e0e7c1d48a0d005a18ec50286150b6a435c87190f521da164c20f84e70eed00b600f840707ea0eb41d385c90b9e090c3204027803e0eb41d38027019e00c41ac802c804f28241458033003e0e9c7128a13004e12fc6708a06819f280c05d89ff006606a420283f5141a4e4428a82c8806300cc0d487d5141a282420383f5074e035a00fc03303521c4c50586cd006606a43ca870b123a22cc49188e314121b3414680bb13fe00cc00f803101ba033c23786b1089228040788a0d08e6280c25e80eb0de6281430a85b481e31ae400f8031020203b206ec28d017627fc01983a701e203747b440f1923a22cc50586cd017627fc01981a9074e0eac1d48a0d037e3d847b1846f08e6107c2248a03088228042c488a5097a12bc448895701e2523c18340dd8d72040406e41bf817627fc0df80dd81ba27220dfca0d141200cc20383f5074e1bcc06bc63b140a185487c40bb806606a43ca8491141202ec36686ed0e261bc437a8a0d141628144e4830d0e1a1854491891d11c6235c2da86ab0e8d02ee24880bb0992255c06b803303521f440c189e481af124405d84c912ae131c505831901ad02ee1518491051649f401983a714060b6428887331426276c16281bf21be14ec29f80ba837f00cc0d487950a6a06fcae084b5096e24fc5058957123e0c12162c49105460a2c93e82d90e66276c2888a13006606a450182c50f2a15c4ae0893f123e0b9c0df84b5096e282c4ab830586321c42173c033074e43ca16cc49114060a8c145927d058a00cc1d382d905ce15c487942e785461244145927d05b20e9c1628a03006615d486f42d9806606a40df878107650b1601981a9074e0b142c590ea858b0b14164c0331cd50b1601981a9090a1d4c202840c857b00cc1d390e0854f00cc0d483a707561bb424a875324f90a8e0198d24851b28240198407074e0ff43828703297a281c509864d19bd0a2e0198d36850f107ca3d889507a10a1688f8f1522aa395489b40e3807e038a13dc3130e1a24e4ae8420dac2a4bac45241db83b619ca102cd95027637d20e5c097192100cea218032837f10141fe87810ac504ae1d382a7055a1a6c2e68ea1025500b62e785c9048600b20dcc2ef05f60e72080c3ad07560af206fc6cf06264a5c38640d9a7d245c453e403380660ea441a40bb92d20f2c50040338066280c05d818713c902ee05d80d907ea007c1a840db875a0ea4323864d22de281a05dc0d90066280c13f82af053a0aa41518561141226dc4c0899f03a60d144ed820f06ce02ec50987a50ca21ca4a3f820d04cd02ee3e38e2501761b8c3db8a0a81b3283406c80db0f9e037c154840707ea02d405b88d90131037e4c08a0d01b2036c3e58a0b062e1b3c3ca87cf14121c2c48e88d70066280c06f872313b614641a1899e81bf283406c80db0f96282c36787950066578c50140db941a03643ca8033080a0ff4509871d01b6260406f85631402040450381b914161f9436782af0e16246c9108391081626dc4b480a7016906e65038a13140614ec20383fd0fbe2824337864d22ad040606f8a0d01b204045098a03140214ec506871d01b21e5450587e5062e38c454789b712360dbcb4740df941a284c38e80d90f2a280c06f8a070202282c3f283171c622a3c4db891b06de48843bf83050a6a0f2c4b441018fbe12fa06fca13141a03645018407080a0fd41fe85d501be1f7c25a8a09040a19bc4ff864d2739037e5068a1301b21e545018a0b0d9e1c2c48e88d711e9036e5068a130e3a03643ca8033140607b4154832301b628242b087df063e282c36781b901be246c9108391060a26dc4b9896881bf4f441d889c912ae040406f41b994161b3c06c8795140214ec959871d01b21e541c8840b0ef626dc4b4864704f5036e50680d90066101c1fa83fd0cf61f9406d83590cde18ec2564033837e28241438a0b0066284c3cf80bb01ae0c4c18c830d13ca255c4e487db0992037c50689ff020203fc500882b12d1035e5058a0914261e7c05d80d713ca1f6c50686cf0e3a1c3448d891d10ee235c3a487470c32267c1a6834313b60d841b5813f2449035e5058a0914261e7c05d83870fce1c4448d891d124e21dc430888306ca1e7c1c6828b133e0d4c1a589c913b61b5416487292cd500ce0df8a0900660a1c505828d0f2a1f143e88a0d13ca1b3c189870d123a249c4308883039606e418e83291392035c4ab41cb84fe0a6c1b189b6837306fc5048033050e282c14687d113ca101c1d683fd075206e4905839b140e076c33989b7050a193c86641b9850e282c0df8a0900660a343e889e506261f143ca81cb13fe28343678a09080e0fd41d683a70e1a246c49188e711c60b1450286f1237e173c0dc8640858b0ea41d6920b140e1854af69167136e0674a4241cb92ae2794230817d09be072c4b4428d81761ee44f282a914bd0a1e1438a130f9203641738a0c850f00cc1958287141a1f548bb4287837e101c019877314120fd439e8359140a18ec30a8334806706fc504856f075226040198a0b050e283406c87950fc21f244f28a13061e)) (q (ReplayFast.packedGroup 6 0x4e4a26acc5b04be3d3a266c4970296523c90b93e4899710e4a5f925c89930f940329273007a021c20f83a3114a22a48c4889103be203c8c680632aee588ca4794bb0dfa075c0fa887511e2231c24d86b1089a30dc2ed44bf82264c12257c25127ad12b60338e0883ef0f84030803f1b12588c03f81f7076d102e9fe817f01c10c46032960f0cfe2294a34918906224f920d2c8a5231212b20c4c189081606946a883e500c22bfc45288912c4617542578eaf0c021a5c5f98e1524e64d2c21c8ea4895f2bfc452918900ce3854256d3cf1cbd12561f09495009658ea0d2c1ab034a125457d8dd2892b08fc056857f007a3624089856b034f2c1c7b441a58afe025c1d783e101a2525402583eb114e22944548889101e0edc1da8461015a06945838d7e834b1694448841b047e107c1d180611b1201fca47810f034a069c0cf8497133a2b7c3f884df0dd202e438083210d3651620c4c40b1d3a08fc20d81892632169405684950ad643aa24ac3e11be63c1c24693fd01c205fca3d41898312124657d90ea891b37cc03088a9101e4d745838f8a831308fc1d783e1015a3c1c0d5914d1be60fac0329273009611ec2a2947b0cf64e3c5c0856f1016221ca5d96252aca0edc0d2810f031211842d28aef09c61f5c31e447b807e01841f0841f114e229445488891122203cab283b7291e58949ae85b30d6911ce5c0880a887f37dc9e78db48817102c0d5843f1cda3a742078d50887f06ac398843e88a7506ca954451828a35fa21fd0a721d6103c6e9442b887252f48d68382881f2bfca0d80d68817102c05b8601075e2c140d583eb081e0344a4a8d7f1eb617fc454440f8356012c10383e1074637cc94990c11f1601848d2958d12fe202c33d868f065602d4448914f2c0a10f4b1191430baa4f7a205c1ab0816103c2158e6d0356102ca4a88a7081e10ac422919b1cbd10ae0688b051eb65254453884501a2466c7a5440f9d5e0344206cb051f35102e0d5914d07c2102ca8d90c08817229c42290c12336422a203c3e100c23624b11807f022e16440ea96890d0e20f2202c08928150ff66fb86871b8503de07b87f087eb1a5c1fa4305860a3e3a1fac23d0eb2519a1e5c24316d6190a00fc01f16710ece00f8aca8763007c29043ad803e4c0a085c01f02150eae00f91b28753007c9b243a7803e252a1d2c01f1a1d0e7e00f872e8723007ca3141fd803e07f21c7c01f26ed0e3600f91728707007c2074035803e00d21b7c22b071d0b8e34691b082571dbc20f812b2dba229c2a2947b0cf615bcb5f41fb8d0e012c20f83a3233607ec42387fb09ca222c45683b505c610fa1b6c331272d07360e6960e86b310941ac4269913a09a43a9836ba3fa14aa1b4d3cf2842583a1b2c88b15b50d8e1f0841f2c3216c40258add0cf659021b0c6010d2a0a7a1acc93b28421aa21a9c01f082a2ae21a8c01f25b2104421e808f07860f042df848d08f50d3603084fb110a161c983814b092e027c90b948e86971c14a664347847653fa1a1c8931cc2225a1a0c43909f60cd62c29498865700f445388a51152222440783b7076a01fc0cf859886531054a099490863f1d9c680431d8a02461424094fd0eb614c218bc853098a5242189c7c728c90c4609281d707ca563458e831516dd0c3e20f83e50746245c09296412706563445388a5115216442d6891127c2224440788e911de112ca47834111be231407a84f0861b4e64642430789f63d3421c925c860b102422d42e7883e0f94b2093830a8a0494ac685910dba22a40ea880f107a0c541a042d989f650c2164c5910c1e558207cc0f911410b16b20968b2705097e0c782250bea4fbcb344217908a089469182172356097c3958af0857b107c1f283a32c1e17c4a2941f183e22aba15dc41f07ca1514b209383024a229445486dd0b220754448880f0b6e5a24660834111ba03d426540bb803e104c98c8b3d011e09cc21e8bf323662cac39791dd276e0bf417582f70a1202ea15cc68918a5099e02e8425010e00f4ac78b1d088651a40f781f5114e229491588452312027c079836d100620244288267031e08942fa92d10c42187c39186d70b52237c1d2801508a24f82153c2610b364b9a151d6eb08850a3627180df09c10a2e02e8425114a22a48c4880f233e027ca5d935f04ba096407992c284f709440f9821d129107a600f80c300aa00d20f1c5fb04a234b496541df85720aec3f841bf83be47720d4c26129a105e63b196bf0257086c266410182f22a02078c0910a164f6a06fc6f108a503763dc85a081b7007c0f181e90069035e1f291a2819f0f7ca9140bb82e23212019d255214d00c6b11969124c9009e8f380ec803f510c15e801f006606a401380b702560ab41b48382804f0e9c1d485d7004e15e400f867b006606a43ca894714061f643ee87cd0fc628345058a1313ca1b3c38e836506261c3448d92210efa1b3c01981a90f2a0c4c386891d11ae0e7c06f874909ce366a013c033074e0ea466c90f30bae00c4501857f004e43aa018c01f006600c40d440278ac200cc0d4858b1472009a018c7d90fba1f343f1803303521e545098a0d14162794367827a805b107ca4c94e0804f10141fa852f054e50ba00fc49101760eac1d489ff051a007c0138a0b0da600b4501828b24fa136406789191c4a1ccc29a8a13171a) (q (ReplayFast.packedGroup 6 0x8c40d58dd3011319fc20f81fb122e315445380bf00ce3af491585f1074612145118d1f09ca03949f080891d8902fe7ad867f122e229c91585f1090a58ac5118d1f0436139405f80e50b4a02248de8fbe846306ac78b80ad219a38140fdc03d1851034e0eb81890a1e107c1f081fb010e019493980d30cfe17c41b483592c1e4a9445388a5245603948c488911956018ca87844d0936230c45f884f11321c84118862081a70f840329273010e143c20f83a31a5e06ac02585b105e25864126888d110e222c0a988370ff64624448818f044a17d406994111956018c299950f0fe206bc9688a9b10e6097412c86fd089e0c2439184f888db012403283e126ba044c406880b25de54dc444903b299507ee1f0860d03f64a94236849f1ab511b61f0960f1152203c4528891114e2224952867f0c1a143c20f8061007e588ca47935d2c4a01fcab296410bb2045c22485ad08da22dc42081f908e709fc5cb41fb87c218340d5804b0b620934654868903f611cc6ff8e0d08f713ec1434473ac32223c4088887112222343fd82f100960f84030962326ba589403f86fd022e04440f784d483f728e46658f1083af06240fd81d722ba06ac7018065083e0f9401e84731f324d74089880b101e4c045c088a902f6111a239d62b04360a9c84c446b995636521b2c04906b20f84032935d08e60b9a143c41917a1085e1f0841f17fe15141b2903b1149075e0c481fb08f606ac0eb821708d6374a10bce051b8e24ec2ba881e83af01941f09273042e37ea0a8c3e100ca49cc025920528f60a1c0a888a7114a22248c48891076a0edc8c6950f0b56075c47091e10bb511ee0fd8065083e0e8c04b83e5035611ec2a385990b4e08fcb15803d08d60f9403285b51ede3d04539949a8b6b4d74089880f2afa22a4a4d906e8b4f08fcb15846b0b4d16a67cd81371fed169e01e80871eda41b409b935d0226063c7eb880d260232fc00a4547813a02d223dc3e500ca143c939847b28f615142b7840b0cf616942d08217256a151a2d0c763275233ba24fc067013107ee0fd81ab1e2a380c056915d093e426413d90ca8b37012c1f0806126ba044c4068d89111215e4ab28f0f08c233fa2c9cccb1e2912b625680988b030f94ad1852486cb107c1f0804b2c81085e1f0821706ca14222b3c419011a13ec21d83828a4b01841f280d726ba3d6a0fdc0970356146c292859903f6159c2c085791bf5160604b85991c0a371c2c083df2c06374a2c0c6870b02111a2b3c0970b32107c1f280610b26159c2bc90c70a42424a2b3c0970b321d8c20c8567214e331c96684810b76170456845938b32433473c880f1152164c22045998b161d8c20c823f0d36548432093a90aab50b429441fb87c21d8c20c85991c0a15542bc90c703f6424a2ccc04b07c2143c2cc84db0af211eca8d90c689b70f841d7858b083e51ec6c488a7114a043c44488912aca523c230849707d6136a2ccc50f0a76164e2bc91568a4b164c2928599015a35aa292c23f2c560f94030852500ce3af49ae880f1152526c78c459980ce359a2c9c51b012e151c2c985830af238022c9ce051b8e32cc2c0c8a70aeb21142b1d19b1b7115561f085628a8f0f9403085550a8e160c2bc90cf0a42425a2a3c3e500c215542a390cf0acf39e434395a28a8f0f9403085470aaa107ca4d8453114a22a4448880f291e4d7424b8567160a3d422b3d2cd09023d6c66385bb0b8218da2aad0cd0a7e4584229c4531cf1151e1f2850f0a8e15542b1d47b0aaf229c44485088aab107c2c18579219e11ec35445478a7614fe2c1857922b514ee01e806107ca107c6c4828728f6044c45388a5115211ec4448891101e32a4ab2948f00fe16cc2fb452f8ed22c32292c0ad1e2d1486343827a8a37161410b45098ede091c81680372d81103e03083e5083e00fca3d82871b12229c452811311122244ab283b7079e1b749c2421788321dbc94c4189881e146c0c48217035614246a840d381a6463228bc4c9122d103e0c482170a2e146c0d58d511c2a301c2bf83a307ca018457f840f007a229c45288a91cda36244228891101e019c08b81112c4601fc0ea845b1cbd146e0c482171d3914660c78225024317d40448845024221c228bc189042e3ab2278d09d2136406484944cd8afe4bf47dd4495914e2294422918925a24f9419895ac877305147cc429f82762bb40a584f082a719fc032841f07c258649398887231222449f2918d00c614cca87815303ae45b4a268850849b107c1f087c0842f06ac14f8217013a142470183b90a2a374a10bc1ab042e380c6b38db90afe2f845ee824d015a371a126c41f07461a34a5a824d114d0ee69278494842f15fc20f83a307ca018457f840f007a229c45288a91b12224440781170222588c03f86fd03de0ee4266829508120e8c04581df042d133637e88450812116e04581df04bd102682e80ad1dbd0ee678a80ad21950a7e0d5841f229637cc1f2806107723c1c2649273122e583c2208fc5228619ec8a6856f229e0a7c2049307099a116a1dccdf3229606ac01e83b9015a430228acafb01691446043841f0746139c9ff94448a132bfc1f288a9101e507c01e967889e33dac7ea926721e90d2e139834a89b31bf437f83cc849b2114915822b031e17d48c985692cd24f8496884050b5216bc3a0824d09d2) (ReplayFast.packedGroup 6 0x2bfc454880f114a224445388890c1a15fc0ce841f07460c2487b84e708f74f84836430986120262236c36b0afe02b423693592196455465984e7114e46ac84c446da6b24572227c03f19510b1601f83e5083e56340ea82c486d71c7c1b5819d229a019c8a591432182106c2bc86871be60f94030840f088e43ac45485c52636203c60c8f8a83f7035c20f83a303f6113c2368eaf052a38e49fd8bea88db035c0fd8e9c889f035c0fd8d51089e035c0fd8e9d00c22bfc454880f18323ab42778e28889f035c0fd8e7b01ae07ec74e841f07460344a4a88a71d5e10267148e5f0bf61014203d3fb1c7107ee0fd860d2b4a10542038409089e02646e9444f883e0e8c0338dbd1bae17d406894951b06229c9fd84051b2d1026ad2841503f60dae306836a880f569420a81fb0c1a0674030836b0afe2bfc45388a511522224448880f1832101c04c849f0611101e20f83a321f63da414a93fb1fa50dae8a6849f21d50d8eab484af0b4a063462c434d82763ca20fdc1fb05e3569420d841521f107ee29a819d03f615fc0eb95a5083612b20fdcdf3229a034c03386872181075ea3d88a9101e229444888a711120f8401f840f01a655941db8467080d062618082fb02da498206bc1890112035c20f82f1035635441f2806103f639b40eb8e150a2e49cc3448ea5069a3ac20ebc1ab03ae354401e83e51cf6120420f83a3087a09cc6848ea50af258146c488a5021e044c44888c91c52588c02a89450baa38e40a784f310ba0d4e2a685ef2d090bc60eb809703560bc47568e150c0235441f2803d06223a94a7c81f30a3e39b2188ca3f074d0bc67568c091cf6105c1d584fd09fe14049db8e39237a093609b8e2883af025c0eb83110ade160c2bc8eb11d4a06ac1b182f1049a28fc70a8e6d0cf60c1c13983f914ed0c4630683e10c8e51ec45388a511122244b0c83111c1e019493992052a1e39340a5849709f610e42c28564862351ec454880f114a2244453888901323504184c27f03ed075e04b8ead0356105c0eb856f0b0615e47588ea50f06221434a82d9060e48a4b6b41d78c8e143c29d8d5082ff15e41f0846d26be05fc08893e5270232620a9c3691cbd035e04491a701ad05461f28d5081af022406b41218b0615e475540d7835638547578d5100ce397c2908e6c81130624044809701ae0544090809d00ca054c28a90f30bae49ca090c0d702a2183420c808d012e06ac0a9812103ae359c21e8dd300a21204a8a8d7f026e364c28085310706181c9d141d782420f940fd81d700a253fc11d8525218e203cb4642bb9eb6096609b8fc683af3bbc05690a68243107c1d184852c56288c0eb960307be04846fd8d9309e6581445393e11b7104861ef821b083e0e8c03081fb007a102411d818f1f8e431c09096de83af1214511962b083e0e8c0eb8d8b1ba215e4279823b1b8e52d445393e11b5d075e511962b083e0e8c1f2806103f600f411d90a51f7e4164b028519114d054e20c808d09f60e4421c858524ba181c304836a82a3191c20c841f07460f840eb8087035605441789619049a15bc0a9888b044a17d4439929b1535075e1f08647012e075c0d5804b0b625864654888b115251ec2b782591bf60bc41f0804b0b6232a4b0c888f1022221c448888d0ff6107c030948f2c46589403f8c190dfe03d40ea81171892097c7a442598832023427d8217872210e492e830883af0f8430684851472288c66581d7009616c46548f0c83af107c1d18ed11d86581427988a727c23b3206bc09701ae075c10b82591f3206ac02382bb2c06120470183df026e044c7fa93052c0e16148aa42bb80ca0aec87a94451042203c60c8e02857733740238419011a0e442c286070c1241ac8fe818f2c0e4bfc7ea42598c02147c2a3423184b235fa10bc0650c8e1064046809707c249cc11882bb02a215bc10b867b22aa1064046839109960c26303860923fa33fa15dc06507c249cc82684fb08721614a4c88a528f615142c1867b060e415a118c06507c249cc04683a71bf60e9c03283e124e6191c2368f9283af035c04e962b047602d206bc0d703ae380c04b8d6717c60d4c6e941d783ae08c40568f148463180411f86972b6d075e03083e50356035c11881d721963e6487c848119fe45542bc813708a63fd455f915e83af025c05a808d074e180420c843d0756075c28085790b0219eca5e835304bb3f4c09b8f6884630aec11883e500c2097215dc04d015a2bac78a425d890a28e458290cb22aa15e4229926d22bd075e694835321e5035e0d5809703ae035c12e85928547026478a425d883235fc6b383ab0a02096609b8d9281af191c287853b0b0615e406b825d1996096212ec08d074e02b42cc8f1281af143c323853b0af201841f0808d04ba0e9c151880d26ba035c7ac42a380962224ab283b708c2169419b425d813209662cd8ebe83af121451c81d704632c1470141d78c8e143c29d856f0b0615e429696d922a9034e01f82bb2b1902fe1ac85f1083e19fc1f0960f115a240c9a692a5007e1ff4188408983ae06240698089017e06ac33f851715ce36e205fc1ab1c0a01941f284c924e63f14a86856f017e12048ab9607147216a205fd0f708f64402044c2310356022405f8d6700ce371a05fc231035619fc20f822b017e0144b0184812a2a0f7c2d282a2817f)))) (q (q (ReplayFast.packedGroup 6 0x132486583ab09fe13f49db91bd02863d6a264c06107ca33140218647083e0e8ca2f822f1032204c40b8031255e1fec448880f03aa07d4a47807d01ea116c82e44a78822107c55e8d6717c62f7c2538e03095b0eac28084ff09fa364c9db91bd026e35fa253d3531032120402182e307be54242d294c91b7111b6236848d828e4302238d37b17d511b6236809703562af4044841f1ace37cc701847107be4dec5464471811e180421e934517c606ac9a98815114e08a402192312c2a15f46fd8e0716561d94a63446d8356010c20f8a7b0d1a4d4c40c88f910262af41d18df31b7202142fa84712399114e20f83e500720b8a205c6010a4d101e45388a9102a203c932828924b10da604487f485c708b41714365809e08dca7f40bf817e3c220b9c08b031e05ca1b1c60723f90d865808ee6808f011ca13430f9cf206aa184c8e72396512a170d2551f8d0b267798ef505b23bb215ec57708a5094e1e480d68113094c20c95a501260f2404442538126000e1e480028427357c04c8dc083f70f841f28dce83ef593cb0a41a78872069a0d2c5050705034621d969c80ff090cb254063870a5002001c0d101ae000c031807f00ca35441f28aff283e508c93988a9029638e4752880f0a0e30649038e2882ff501c6a1407f81a2035c00180630c8e067420f83a31c2a35440308aff114e22a44078c191c5201fc73d81fb1d5a397c04585f5295610142038ea480ff2bfc454880f114a224445388890afe01fc306830881a3035c0018e9d00c7084c11b827f00c606940bf8647033a094c2b580650276107c1d185d711f62bb445388a51152052c44493e11122203c27280d11fa6374c903836281a315fc06881f71afe0a169038d9284a7018c0bf8065027636e47dd83e515fe507c93988a90296424c40785071832481c7a5421380c606940bf813b0afe084c2fa92fd0a223f1c86385070e3e15fc85382bd200e4812109d05d00ca04ec2bf860d0c8e107c34684cd296a498c45688a5119a46248c693e50492052c27890932b4a1e543a1838b08720fe43528ae30f7d05fe031817f046e15ac13f857f0c8e067420f85d711f6229c45288a91112224440780ad1dde07dc6b3417f8e3e175c03181a5083e23ec323819d050a084c8538dd30d1a05fa109c41f11f615fc306821304a50a16306906901323b7a109c3a3083e23ec45393e109d213ac2fa8405114a2244422922b0afe1a348c98569044216b42898c5f000e0004968821307a20d9caea86fd05c221ea129c8a9101e229444888a7111202640fb8d5e82ff0e8c20f88a727c217d491591930ad208843a28513114a22444538889108a588cab282c880c70d840d2828500c610545eb90c11616422a031c065033a344c68b90eb07c249cc8a1806304fe422c6f983e10c8e107c01f829f051619ec2208add081655942d6903b02fd018e87583e121821a34585830f06ca01949398647083e51a422188a7114a22248c4889120b641947a380632a1e14cc1298049299651acb2043658d1a416a187c06524e6107c22188a52312422465593e520463ee214fc03f061d05fe405817e850b0694142829f06c30f946f9429f882a023420f83a3012e3c1c68c843d015a422c860868d0886229c91593e1232613942d2838327725242142c1a50c1a3c1c66590ea834b1c7c0d2829f0afe02749ac90f907c20344142920502763e640a592671fe90ca628384a6853f02748a5841b053e43ac9b080b4853f01941f0927322860ea41b08feb229e05342c19204834f14143048382834b06949ac8f1480ff5254454880f114a2244453888907c215fc03081f7007e5594b1183b700fe119c9f541a58e3e02b49ac809921f102fe04c90ec8007035c00181a7017e385474e8eaf0afe0694ab941d7a79e508409140bf8e3e075c14f813b017e0ca215ed0a701a23d6a05fc57f2ae622948c493e5029619fc2f8841f115a240c9a68087114e039427288a9101e019409d82bd240e02fc6e9836398323da205fc0d1017e35fa15ecd931fa631e415e43298afe019487d8ff707c2034490292731f36052c9339156853f43ac8a683e106d2422a0ebcf071dde0344a4a8ebd114e22a4444880f03ae359a102d1970605075e1f0956508c224020d3c00301ae107c0d381d71d5a3a747578e1525560f7c0d288fa83af035c00181a71d3a3abc73d8e15034a52520d3c1a7082a075c9ac915d1e2a40245eb90ca83af069c8a5914d048a171495583df1a32025c05a848d0652526c34d914e834f069c9ac90f907c20a120d3c1a703ae4d642bf8d691baa4814068814b040a499c6c041d79be6069e29a819d07ca01841b1857f15fe075c454880f1832069c14f8ef086c714d41b1819d012e3c1c8a58d1921d60d9420d824503ae034c7c5840b0cf64e3c2d2816906d718f43ae934e86c706748a6857f03ae43ea0fdc33d09d9000e1b1857f01ae07ec0018eaf00ce3a942738e6d1966229c8d58e5e86c7035c0fd8e9d00070dac236871f0c1a15fc20f83a3000612b40339573093e22941b185fd1b5d0d8e2bf9573114e21140a28362895b107c1d18dff09ce36f46eb93e12c91000e306857f083e0e8c0308aff114e22944548845101e3064256867f0be2019c24f83630bfa52ac0018d892b1a043c0f68c3f1e810d8e2bf90a51ece419c1208362895b) (ReplayFast.packedGroup 6 0x55b48324003853e00b40eb85f10cfe000c0a98411011235440a88505122e46f424788a70b4a18420ebc33502a700b40eb829f0112102c0a941d786b202247568089053e00b400180970176302419e96bb1d62075c72f4359853e00b404e8358866b12b4001402d811238540168089066a019c7574335811202da183c76f16f90a7e016846c84a7105cb17402d81120a7c016815180ca3a940a89272805b00b400180bb288e02246048253053e000c05d802d25b2025c20f83691d62129c4529189112232aca878e39092e0e3a14fc0890176025c00184eb005a3ab402b8e1518120d441ef829f1d4a581445288a9101e397c6a885f500c24d742409239100a38a214fc0970006022460484f1005b02241e48c9d011239ec183802d053e1a24001808907923ac47528d510af2132a14fc41f053e0c1e01684eb0006143c05d819d011239f47538579081e354a016c089079232742758439060e000c1b483350112133421c802d060d0cd600184fb011239f4759858328f60cd4452430781120f2464e825301120f4470a80030112023c13985110cf61a2404b8eb10b0e29dc1fc83068a23107c14fc443114a224426c86470112300c73d8e5f053e3542282ce2918aa35421e8c0891c2a13ac04483d084a713ac129438f89f61044048838f185a5552016c00309f6161401644fd996e0b5c00e44f9891e4adc99e947889eb46f4247923f08fa0b4c1d984d3258a535c29544f1882213ec0478c2d273513b6208850128f2181c9478b35287913ae05d800301120cf430082432cf9137612180d689b74aac2629328899b1a2475844cb807e136a264c4e71b910d0e1a1950d114a462444893e50a86543a1a1c5390a6e0d0a256c0bb01124b3c756444d8ae25232205c3c919390f4604c8e7a879b0a2c72f4359879a022470a83591cf50f360448e6c834b18140d243538af22324279814f06a6323a1b4c88505b2052c24b834399324f92199c41f103e224c453853c81af1a54aa540bb879202ec06b41a18d12099a07dc439175503de1988130817706ac07d80bb07c224ac0228085083e0e8c0a380670666018495f8343069214ec0a183cf102a22242bc956306164c342d981a101ee202a199c0bb066603ec05d83e11256019c0a392e1102e205444588a7061651ec2a296050b4a160c33d83691be237d46fb8cb11bf10da60338e031c0a0da4703436782563e62199d69f29d902ee05d81aa856700e403083e5010a107c4098817102a224440788a72abe523c03e92590886581422080f5022e07542c181f9120e20ec15991cb089a126a184c1f9061220ea05dc0bb0666088c2654333828e02ec199809d01124e9a199c0fb0086051c15bc095102a229c4098891083e37cc78383e50886557c03392312c0a19ec2ea914d0b06450c13986710f06453a08cc14721d502ee0f080fb056e0ccc04b83c906ce050c08c821b04463b7c0478067079a10f434b8601297a02ea1e6cf9b1a66213208cc06107ca12043068097008609fc20f8095255e48c48d88813102e07bc2b785830af219ec448880f2abe523c03e810f022213744838d470c8e019c08c43678822025c6b38be300ce12b470242b781f60ccc0218481056e380c0a18f9900aa34248aa8579027236244988ff4856f03ec1998043010a107c1d1822f28be20644098817102a23e43fd8891101e229c1e6818f0bea59a4968886d056e0d9c27283d107ca01840a18031255e523c03e87f10dfa07540fa844d09e90f4620f84a70902104470393910e7a34243118dfb0b4a545cb0243cda8be205445380fb066636e41f296051a12424a199c3c9083e3bbc03385d721f60ccc87c84170756140471d4333808608bca2f9231236220642c185790cf61fec87e84cd21e5046678c86831e2d03ee04480fb023239b2159c3a3099104660d582b301f604640a390c102570f8409542b382320f8448a80fb075e02241b08a911e7103ee1e480fb01ad094e0448eac84231dcca0041f1a9da20544538817101e204c44883e129861fdc36e841f008a0b8c0f8924a81f7046412982b30356107c1f0804505c64d4c11488191026205491994c323623ce43fb87fb1122229c33d868f0b5616cc15180690afe58148a68f071a2e453c8a18601087a1e0c20590450cde09247f5908b0baa063c10883d1079a0ccc07d91d6856706ac20f811907c2011417182291e7204ac1514253883e04641f08045170608a40d541198112094c08c8e6c827b52ac159411984a604f408c90cc89ab1cf4467851c82330464129848c823306ac27584d50822094c6618481198e431c6e3962107ca050c08c8f5b219646f40b4946089d706ac02181390af2135412984811b8e3f1c0a18d891eb6043c92644e98a6e21b226ac253214d132643688910c91094e12981ab26a620643fd8abd0ac61322265c1472115132612981ab157a04f4702446d81123aba1b4c601265d04f61b4841f0792094c23681ab214e3bbc0219353011e204c40a88c9114e132487584cb21e616141d390f914f6160c87e9045027a53947b4413d827a3f4a266c08f074e43e42c28cd5060e0fe4834928914ed132e21e8579190629ec33d868f21f243f43008417265e0eac55084e50a021dcc9b48fd28993051c12944a78d125bd2236c25306d206ac2368411094e330c6638ee51b8e)) (q (ReplayFast.packedGroup 6 0x104000802d017613bc0698df48083001c000802d000602ec0048d7f029237d46fb85c5293642546fc4009800e01a400188a5231200240a4843e801301a40038d83279e35ca003c069000600b420f8153000e104402084410ade02541448d7f091e50dc6dc80091b25025620f80950083054c0348003083e0e8c45388150286010407dc1411b71010603488a51122543c24b88a7102a00b405d800725b2054c0018097083e0e8c5e18d7300124f846b78343071e35f2003c15300d2000c20f83a3000e110407d80411afe36e40a0881f02f64f920a0c00927a6364a07dc41f000e0256220856f298219ec0348813102a03ec1998dfa800f054c05d80690006025c016841f0746229c4528815231246349f282490296010400381411b6a02546c34141902a00249f084e5050901060208149046636d2003c8a7102a054c0348003010a35ec6b98141044e17d41198d6f03ee001c24a8d7c82a702ec016800126c201a4032841f041237d40a9844124e6160c6fe83691c15054e05d802d00024d841048df500d222948c493e50296054c6c0926b08d5082605d8001005a4d8400180d38282034c0488d94824f00b427780ba812b481c3af82df07ee1154a6b821280d3000c20f83a300d202541048d6b2c1e229c0938d5c84130254104429fac1e3812144c041050708cc6dc423589a61db204ac0951acd049e1138815024e50246ac93d31aad025601680950ac208d44538be32c0a13c46fd4235800209cc05d809500d200b4001841f0ac2050c21e808f046a104427a4235887a023c96c8057178635cc1a8812709da35ba04ac09501ad084e962931a841300040338e04812b000c04a81471ac5025604780bb0002229c034802d0006107c1ac881517b636d411381272812363c04a8d7a83f758146fe406980d202ec01681f1a59e380a07cc58b063d01a6034800081af37cc20f88fa80d300b405d800300d235a46fa808f01a705246c08be70282365404ac0c30ac2015c11a82d7067a463c2df947c80d337cc05d802d08261714001814901a600b2000c001102a229ca6080690d1a371a034c001102a229ca60867b017600b406b8069012a380a06bc003298219ec20f8441005a02ec2be8e030486035a034c069048637d206bc5c5176e18f430087651b7e433c2368e0c812b171418340699bea13ac1fe85c501ad0006034800301f20254a04800103e200b400180bb02721e146c941f1883e35d434694c1114a22441e7849717862f040168003017604e4ab58d9308220c7207cc003044e08b46d640d3a63635fa034c003028600b405d81470272364c06980691b01034e20985c5259e4c6cab540698ab237d2016c06901a6000c01680f9007208cc83440f9800601a40168453007201841f280850176067420f83a31026205c40a8891101e229ca47955f24b201f4b078441062a075407a81f91076239c8e585db0d6217cc274849a805b01a401680f90143000c01c806107ca021405d819d083e0e8c4098817102a462444881df101e229c8c684d924b2110c14180a0825704acb5084408257000c932803900c20f9404280bb033a107c1d188a51152462444881df101e1364490402d81a643e4001806907ca107c07c8815114e11044098891291e125c069802d0176067415996050b06546c16490fb011e0e9c87940f981f2034c87c40f980d2000c932821b07ca00b420f84170ede03e440788a90886110433d856f2d7903e6034800324ca086c1f280bb0412050c7b480d38006034c970849281a7000c0f0806901a607c407c8069000600e405d802d025624ac1f28c51093e050c7cf40f980d203e40f8c889069103e6001802d125601a413f803901760674173867b07ca107cab18c5108c207c4a3d856f25624b242ea955f112e204407c41f180d2000c016948906cd034e001802d025601a403083e50a1e02ec0ce809906c2309c06981f10d1e0a242038f1b249651ec3b3880d0ade14b444495fe80d3374c00181e100060f8420f81fb00d202261378e0280d30114044806883f70a7c016c02d023302744958002805b0464016800307c209bc1ac914b005a02fc1ac83e1000609bc05d814306922224ab1830b08c216940fd947b0b062c4c84a8f9083f702ec0ce88a9101e103c07cc1852c4902fe1ac8df281130b8c1094069813235a2016c003005a01a40a390a308a6373a034c02d0c1a000c20f83e1008a026417183591dc500b600180bb00d202241ac90ed2146373c0fd824300720824406881500590226875941d000501a600180bb07c201140348359017e090cb49888f102208246f94069800602ec1ac80bf048601a404480d30cf603e431e8765024b4304347914e81f301841f080030b4a0c2c447881b10224994591925881a70184001804507c2021405d819d083e0e8c22193832ca2049445294890dba1bf416285911122034c07c9532811302ec12183e10006022420f8a951b6a087c2368ed30fee37dc27585a501ad13ae6e1868f1bf10cee81886cb06060cec1ae44cd846a533a265d1bf003912b685380991dc9124e3068099125511fe23b83c088db087c5e4440b891e0f4611a84fc8797452c1acc14700050cf63af92c705bd0cd6994849308fe4d4420985c507950a7e095800283af58148ac41538286000a08cc119000505460a3914c805b) (q (ReplayFast.packedGroup 6 0x23420d935509ca4d241238b050c02371c703868f1bf6560445388cf1112374c6bf92bd08d216949f8851c80670024019910f00861cc401980431a2200242eb83eb033e081c85881f30b1a15fc561419f848e2c1420d80ad263216940cf844f1dd20554a0f403380861cc4019412582263e22050c1131f1500ce0218d11012e020c5828033179643ac09283e72286108422182c51f1500ce0218d110b1a15fc04b8083048e2c1410380a100662ad4853821d028a3d02162c1132a4902862bf8097010600f41238b050c020f9c05081f3156a087416285a51686424a162c2470afe2c1420d863f0cf6317c15ec4691e9502860a28f5a8107023420d9355086a344412386010d2e0fd498c8b3d297a27ac3b585e10b9e020c365805108aa02841e99538825704acb0a42b7a1a60f9c83a8ef7231642ba0cfc1451ee905660ac819e8567106c1d48df3053f04ec6c9428980de2f3c25c83dc814310d40504235a4aa4a4c170813f1eb5077e02e82bc82f7020c9aa404382f6010c0ef8e9284530b5438a86f683bf5aac021c04302f72a6405b40438356077c0218df282b71a5c21a829e80870a240ad81df02f6025c021809d04520a1405883df046a43aa142c05d24e508a602e83e705664cdc86040438512056c0ef817b086a025c30082b71e0e023c67d804307be55d48759345050a029e09c8fea80873c1c0538cfb011e10840218435012e18045e590c121d608a499b91b108264d14006868f2306453c2d294c707d21d44aba9326814f3c1c0478421086a1804875934509ca15e4b029215014d0ade0bd815b03be0a2415983e70842010c86082290af248c2159c3e7084214d402184350d2e24ac139916328020e142bc8ca92466169410d8d1d0c790a260bd815b03be0a2405b429f84e60eac8b1855f28010a26495827322c605dc8a141df828e056e74e817b086a025c300815b011e33ec6a881df07be0f9caba8e7b268a4dec7148af7050b104c03e850b264d077e0ef84e70ae210840bd815b2c2a229446480b7014f1a5c13980a722c5077e0bd815b016e09cc8b18ea502ef059422b415d892e15220adc0b102f635440ad8e7b02ba38540ef83e7007a3ac42be941f02ee54da0efcea5094a15fc81783291c7105766a8815b1cf610842b8951d114a38541d0803d010e01740ac81df180e067a0adc17b0d2e056c21a8601297a025c1448ea482b705ec04b815b07be08d20adc4e70ae210840bd84131aa200f421a86010d2e52f404b80092c2a229c45288a9119e4624464880f1c2a300c603805d050a542ca5d919f02b6057471c81f503de0924172807d0cea231431d87730e7a1524489844c8513243c1f48017004223aa142c4252312232457294d0846b104c21a86010d2e52f411e83f526324edc2dd85c108ee2a0c50b4233847a5532109c1491eed05660ac85711fc1067e1f383a1007a017404385712c2a3f8445388a90656056c0ae8889101e55941db94bb08c607d40f7819f2831084600491048413123473640bf817e39d20fbc58b054907c60a38e7a83ab12dc8be419b8b0615e488e417b8012054e7448147221d0286050850d08b20cba0a0c421084a3bda095c8a7119e1132034c3ad060500c620b85010755002600486970c02349c034400980124d648088030801301a420b80090a020eac05a4009800242ec0d59011006200041e48b05205a091c02882070082175c1f58ab1001208746534127848e56da08dc4170ede094c499863a8233310c62086ca81f7069c21540f58ae63a62053c43d0296029c108854c81af013457540d3828a3d8a034c60d00d20004b5540bf828e437205dd07d028a3d12050c50d0336117401a40958122030c01a407d81224eec1c1406980d2000489b406980d22c14018406980023192020cdeb24aa42ea018c0011d25007e1d5801f142100b60b4958680133ccc10e8f44800705147aa40018006000420f83e5012a01040168003000201a42b0803907ca02ec20f80a10062002421492311a663c5c2bc937d22ad00c605d8003000201a4229803900c20f940ce841f0c8e002493292af006248c4409881703aa15e4448880f291e01f418a80f50611002605d802d008202848de85bf25b2002400180690ac2086c11382d708fa0b4c205811d023607fc65a833a814300241ac8003000200e415b806906b239440014009808201a40048041005a000c000806908a6158405d80a125b2104491f848f237a16fc6638ee523aa10f427c8139097250dc7e340a180060004034845306b24302020c1190006050c000841f00060f9403480a1008200e48d882271e95028605d80a1005a000c00080690ac200e41f2841f017e46c491886890ade0c7c7ce40bfa5b2183411385df1d6e30cc048843d09da4aea050c359183a000a04ac0a1007204aa034c097005a000c05d8069012a02fc208923f091e46f42df81390ab256f46408234817f0f2c04ac12700d3000c1ac802d0176050c7c592cf1f3100269168008808319fc7cd40098006000401c83e50176107c22191b11152086c60640078ade4c2a000c0bb005a0004a2380be8003001c000829f001200040348003083e0e8c453881501f50026000800700d2000c00481431ae5002649481431b05000605d802d03e20e8c20f800300d2000406b88a7102a03ec00440018006) (ReplayFast.packedGroup 6 0xa656b91fb064645e46ec40198ac200a400c8417006230f421a860101ea03b48ea92ac81db00c400c80290c0203b4081c327016d03b601880f5082e30f42e192b701da377a014c019082e00c421a86010d2e4c5ca5e802881eb0bec21a860105fe33eca5e94d50d2e09da014c0310b86105c61e84350c0253ec2b08757255a4adcac391fd00524d02064c1e701ea087c83f857320f901a616986af0af63c8a015c02b1dda05347e8402b82aa053c763402197360c2c5ce40198062090c61e860100560084034810b0c8615843b587590192040c2558503065e4b5c10580188193180401882430c861d643b58561187a0bbc365850302f501a6010802b0062042c064856100d1056e16887890ad9042e20d8021016d040e16a86ca80d301a405840c980620b0405a806999f6007a031c503141d00b616681b7038201a2010c02b006230f421a86010d2e1584a5e815b020600b41fa93172b0e170c255850301f600a401082b6805b00c4015856102b6040c21a86010d2e52f41218c3d07ee00b431e8bb10ed61d6436584ab065e018c9b78303046a032422f402d806200ac2b0815b086a180434b94bd0c6a042c34b8031048600b40dd835e82b710d43008697297a023420d9355034e284498b41038056040c0ad80ae820700c4015856107ee10d43008697297a090c61e81030c7a2ec43b587590d9612ac1978565273202ba081c031005610d43008697297a040c085c3950ac20a7405792d322c5040e018856100c60fdc1fd84350c021a5ca5e802d036206f40d996c50206042c2b24271807e01240228d3c808710d415a8b4f00fd00ae0189359016e010c01882430056334421a86010d2e0fd4364829d0ce905ee30092d701db0eac8e94043808600c49ac80b6808700c4121802b19a216340189359006230f421a86010d2e52f42b0802b262e170c0bd94fb07ea090c66882c9008619d4138833f05ca0d5416b80ec85cb180434b843500624c5ca5e856105c9010e121946523b6484402142e587ea561c416935508ba06c621a86010d2e52f42b0803100c606c401642c980621a5c01593170486334444d802c856f0b2422f41e78afa15dc844821f1d350756172913a832b0df4a7a410d821a15cc2be90b8821b42fc2bb90b681db38ac64a8e3f02923caa062c5792ced03065cf8b9d0f3a2d52015c02b08362faa03fd36f27c60c0a017c697016d00b615b95b4805700c41fb802b05ae090c017835d06be0dcc01686970c5a01fc62c833f08060c8c0ca86be805b00c412182d7005e0d741fd83f70056014c61e84350c0218f401685c303ce4b7c062905e805f00c416b8243086a18d4060402d886a1804a5e803105ae090c5da835f005a076c076402d8062090c16b835f06ba0dcc5da802f072a00b40b7810c80570b5c029843515b2030c90382df232e009c45884b7169e00aca918b3281db0c4c02980ed004e2d1c15a839b038600940ea43138036596a0edd1fb0646076a185c797173d05ee048817a806710d4a5e82d1060600ac260832e80570ad40194019803200ac0e34309820a00d2183c43505a253d2173cb6905ce2e843dc8b5885cf1ecc3d887ab16ad0b9687e83e71c0d03a624580e884eb058c13a42e18e0e34d216ac43519f62d32169c6af2275076e20181db04150b461c283810ce90b2626283d683b745e40ed40f59d1e03d474840638d2e10d413880af00c6458a162c2b1056f09cc057426d96b647045cd87a316a90306029966d056d00be0298023005e0304b6281c305a20c0c13692dc821b0c0c9b784a926ea043215bc053168e51f407684b7004e0f5a159c4a50ad908d6262954e842324ac758412996be20c45d381290f562d920d8c20126de0e32021c69704e250041bc82b080672eec9b7917c805b09cc8b18697086a50041c280311a6208e40478601297a15840198787061a00b4b19403380a60e1411c8171075a1fcc0db81b10c7a0c4c1584031806600c41084033808600cc046841b26aa13fc30091ed160a091c3b7967d03bf03f419f814181fa0ba41b989f706bd03f61ae835b063627da019c043006200ca001c003216d020e40e919e80672c1463240318356020c021808d00660e9c0048601048e53fc093967d006e014433d85a50bae00c495c96411b9500c630082472cfa1694093867b29fe014401b8a991a2202341d3803102820adcb20909f1dd2077c86d40318c02091cb3e85a5024e19eca7f805115322c1404683a7006203f2041c1ab008600cc0418601160a47b41184083808600cc30082472cfa1694093867b29fe01445828097010647b404683a701fb09741f380fd0575067e09b8fd281fb07cc01e96411612108410e90928107023420d9355086a0e9c3008697047e2cf4a5e8be5255a17844f54033835600cc0218009221e2c140a28f768067010c01982b3012e00cc0418043048e03f4b0880b481fb106c300808d08720e0c2818697263252f407e40838066010c582841b01060ea48f14083808600cc04180b5008600cc04182070836180404684390706140c0d383a9048e2c1404b8cfb17aa1784365876b0c822ebc33292fb22c6154c11a8ac68107106c300808d08720e0c28181a7048e025c34b8b3d297a1dac36585e10cde1574a6c801715d500ce00480331bc200cc6f98043012e020c01987311a22))))) (q (q (q (ReplayFast.packedGroup 6 0x25c3ca81c1047e2a2c5cf823f024e0d1c95a8b2d08021814301801701be131400091fd07ae33320e0c775084238440aa8d271cae17bc130959b035106c60a9801100121a0c0e781b100121a0c04b81db047e049c95a86050c061694596813f0381078e20b896a83b700243418eae839f39fc855823f1bae58ac7b680010076044c09b90d91fae140492080ad025e04cc779837d260a05d41ef8c9f0802349a0a9c0110aee1e54004858d03c6054c0ed81cf0501076e2bb8795046a073e3ba817d973e06fc3c89325072e1e2c8fc8389070a2d2c38d82e702fa2a8a0a9c5770f2a073c0a981da82fb053c0be922500022a1443d84c3099e23045c889131711073e2bb8795039e054e3ba815283c70044004868303c60914140d0c31ce22c1413bc1451eb909163418235815a3aba0f1c683039e1a0c0edc57703b61084a8e88a523124e2c7858e17028a2c1476041db9aaa37dc58281451b05073e73f90ef028a2c147b64011884215dc00481db1256073c0088235048a00042228143114e057440a8cbb03c63d4a122ccc9088a229c0a188151eba078e0f194ec83cf11140aec43700de1dd4210857702b900460e7892b03b610842bb800903ce42ac3ba8001088a427c452806f086e00420f3c4210aee1e5400482450eea11140a18067082e002411e8a8b173e079c666810b1ec10576452801182ba004446482490baa458ca5983dc848b337c0a18f6d047a042a0e7c1db0012073c0d8868300124ad42d2813f1c0908d602284210aee11144538815111253b410d8213a56a571459641e38436042a0e7c683039d076e2bb8795001216340ed87750d06054e5cf839723f2054c17341db801205420dbc0850d0a10b43ba87950012094410f81e3036e076c27982431f51082e12881b683c71a1421681e282bb10dc03786830aee10b43ba88ad114a004448188c90baa4b2c1ee83ef02b907a69758e5883cf00442ea80dc83b72a2c59741d987ce48ca0e7c00921f506de2fd81b7233507065f491fc837f2e7c1cb8b54836f565432d41b1836206dc85d41bd96b609b40de87bb0f522ea20dec26d16b62d843d08b5c83772cec1408ace836f1a1489c41b18d1e1a0c86641538f221e2c17486b92321053667d91ae827f0f9c22740478116011a09ac58b0b41042e713858e820710cc3b040fb826a0cd206fc70701bd03d620b848681df10cc0ec40dd886e0a22064c4170a5d018e04881e880631214296402f81161fe2014c4230529007e67d80ee8033021c4514009803200bc00480290eca007a017c03126b200640048029003e042c018802f00c610f404786010d2e08e413989b9069e19d41549465038a18042de85c30c5618d407d402f80624d640178311001200640a9406382f644146f09123216241dc74481b10d1e111c01c884a805f00c49ac8031005e4b3c018802f00120064081402f80120064014801f0ede00c41218009003200a400f802f0062448c03189f323f651942c683eb02f603d406480dc821b1b1c09f40dd96ee2d443d18da2805f002400c8029003e018c4f9802f006209fc34b817b07d6042c139858d00d22cdc5ba8b7716e603745a8410389de0532031c03126b2018c05b40f582f60fac57a8af90f762bba064c0c90219018e01780310d2e08e498b841b058900be00480190052007c01886010b7a170c3158635005e03ec081808f01d900be01885c50b4a0064004817b220a378488b844f21a900a604b8ce2803f0064018860101ea10e400f86950f062a8426e401f806200640bd80f50c0200a40178a43011e0e9c00c8031001218042d285bd0b8a170c00f80fb17a6333467292c119f219ec0e0402f806200a4a7d8601037a00c407a85bd0b86018c08180b0805300bc07a8439003200c430081b703761a5c01441b7836e00bc07a8031037e1a5c3168633038a4a7c18d9279073906fe0db8031005e03d45be8601087226e4a5e801908260fac20d80310b862a8454b87872b0e05a425080b7087209cc5f991dd05fa0bac08f8c850ab613820ddc60103b608e414c81ff268618f2017c0f5005e1a543f541038c02023420d80fa805f00640188601005e0fac9b085c5020500be018860103760c9c017803116fa06ee01892ab01ea06ec04783a7003205ec00485a5037e19ec316801f17a6333467292c119f2070601f857d188906fe01885c30b7a03d40dd808f0c0203ec20d8639016e00645f981bf058906f619380b0837700c430081bb064e47d40de863c837706ec031c62d0d2e00c407a84390c0247d40468383169a018a0ddc031037609140dec239016106eea3381b78836042e00c800901d903d60188243003203d434a863d0b4a18040188bb717ca0024085413f9d0a388409f8e3283671c0c39b86cb08b2115426f414d9d12084c88740f580120064018814d259e06cc20b860101ea18ec33d8643043644147448de1222e386486a41b3a6b200c207ac03100320534967817b01ea002405885c30b7a169420b83ab256e2fec5e98ccd1976243465241b18b0644120a6c0310c02053419380f5016d05ee1ef92ab0bad053600480190b4a00c42e2810ba20a378488791171686435207ac03126c200642eb83eb04721a5c31e85bd29f6105c20d827f033a00240768bf30b1a01a40df91df0bd62b0c5bc8b77039e2a4a076c92b1d11) (ReplayFast.packedGroup 6 0x26406f8f01085e139c0aa80132101054e21781ab02a64202009c013049e207c05141538b62012c1d0817c822b054c08a81a30002447a0a9c15300a24ebc0a9811507d2064c9fb4153822a3ab408a81bb1c0600e484c821f2ada206441b93af083a015c2d28153282206aa0ddc1151d5a04548564153a4aa380a08ac0df034602dc08a871f040e15e40008de100021a342109255159e0c5c2d2956920ed045605a80b7024a02d405b8115034602dc20a81bb01be1084a5a88a5082a06ec21b8051058633ec046868d084202ec9d683e90b1a214ca9c8bcf2a4616fc25a93110baa125c0608f9d17361c6c1cf8319173a1b3c386891b2442054c0898df882a72324273865302a615241b8877c837702ec03441b980023a220dbd5231eae458a05dc08f07d2015c1e183c10b8e02ea0d1c1a3226d02ee67d82c3017506c63aa82a4834706c4028841503464ebc9d68c64817710dc0379523179e30c425884b70b2e02ec14641a38362037c88281a31bd6018421383a32256139c38f8deb035606dc2448c62836f54e41ef8e79101a4f8484041b38cd60f720d8d703034703e489d417d811617d4a64886e82a710b446488cb0a964b8c7d74151904a028a0a0ce991e0610bc5d1908681bf431c8aa913301be43cc6fd809907ce3c345859092824b0fa408dc8532a722f3c2cb92f481bf02dc028841522661a3400091171bf60fa49d793ad2a7215047c981130182548c05a40c1896212dc54240bf883a46ec5e740bb873e12c43f2873503660e0a059c58b29c900664138018804340cc7468b67216500460018731016e15dc0018795001208f400880210eea02ec059858c8043000c11e80210167120459640218022000c2098795001208f4545858d0aee08f458c879501660e5414e82a916762b3c05f8021069e0d145a293891696068c107900a817f2a5c8bb85c10c7902ce2bb879516aa0304136876b23220cb40c18a848023025c0048683002234cc09281cf1fee04e4757401180062bec004868302a23aba001c0030022037c05f80b322522c1467940bf81be0044059858301be106c00880030f2a00242c680bf0d062c141238b192b4a046c1c581b116a9046e85f81451eb102fe58280be81bf02dc008c0df002208fc2b080fd2482470c056942906fa05d418081ce81fb08fcb15876f1a4e4ad4aa180fd02825bea06fc0032266004400180df0235042e01f810a81bf15843b7823d1a4e4ad412981250d66181430180df0e0a5b6c1ea800119d904962b0823d02a5046e00884170ac2000c3b7823d1a4e4ad459682030de24d44242887d1801042e1f3964081a7105c3b7823d1a4e54842aa401180061e5400480690b1a004411f80d3225231cc67940d3847e31cc06980bf047e1a0c58c8c730836569405681231152042c0a28df11e0a0494071410b9afa3cdc75d83e71c9d034e87481451ecd02fe8a381451f2d0046001913300063a94001879500d2163400491570d0608f405d8773163200040a18147221a3e2400882a9053a2cec844865504462e6482185d3196d00465aa81bd03062a1426184d72a4602ba001c003017e0044059c76f03a2073c38081b8802302cc05f8003002205f43ba842d01a61dbc1298e1d098e042c10d8243037206dc12d811a83731e5417782fb0e060e74094410b9c3a094c3ca84c704b61dbc20b80091516054c0dc812881a7004400180bf016605f4085842d0eea105c12180d3036f39a472d8e490d0a082a069c0d30bf604e47db410b82fa105cadb85ef0216034e2168775074215ec04280d31f8606dc7db417d80123a5c00481391fce343468581530436046e129942d0235054e20b876f04a656dc31e82030de24d4205fc003002202fa0a7c485003d046624b85d507b502fe2b0876f047a349c95a8605017e2c140e79543068e0c0417d80fd015a006c0ba91c3067d042e5fe8e35021604dc71140d389e6053c46940bfa56a349c3018605047a1dbc20b8e9302862cb410184850de20462059c01121c1000e3ca858d0af6004400480b301a61dd405f841b160a091c5458b9f0d0a000a069c009225e051c74b8b0501a502ee3ca81bf173e0e1c8fc95d305ce348415840b3847a1e540088009016602fc20d8b051516034c05680bb0f2a16342bd8775148e054c77f8de71efe05541308113154a2cfc2918a8682a717ec21683a109ce0fc446a81450a9a055475c40d3801244bc0a28f86817f0044b8140b38022437405f8b0501a500463ca8009012e004413f868f01660e2c0a9877502fa163409381cf25da0bbc17d839d16c1054e00080b3012e00240a981bb0382073a0edc501116a0e0c9d29350838333ec67a41bb80220e2c059841b0d1e09fc2bb8795001216345aa8247163256940d8cb7104f206ea0a9cc47002102ce93480118842025c0088153036207040ed80b3016a550c12381cf165a33ec64494f308c22ffa059c0091ce202cc2108577000211140ae8e6683b7076c05681c102a6004404b823d1a4e4ad430286030b4a04fc5de810b1a7a04dc8fe82531a7d076e0e081b102a602bc2108577088a229c444823f068e00dc109417d8aee1e540be41c182a6004404b81c11cca32e40e7c127048e50b459641c1801200440a981cf0362070403380ad084215dc0f38e72838300242bb801102a6073c3ba81b1082e)) (q (ReplayFast.packedGroup 6 0x40f3808f03b638ea0fac417086e07d2158c15721f107d604784fb034a0e0c3018585094a47f4aa382f4813f02fc0128e7b1dde027c0fa90eb082e050c09c8f690e4a3f4a04fc00121de3bcc86c842500ba0aa404f881f028604e440a8f6d1fae4994242825305be598c87f42a98296055416590f684bf1614acf41f5a1f224a483440bf804a02bc05f8245037207d412f824f8286093a12fc08f0ac2000467883ba83eb0004890800102ae447a05fc0af011e00942b0843719f607d4b08825f08224ebc1f4841d090202fc02b8bcf2a46165c8b1932309524e8c17b8ca084bf4ebc1f4841d09022a0c2e09270817f0fa405f424d884248c20fac1f522960fa423841f582ae45320dac1f504bd0456089957c802319ec75280111d6103c61268e3880f3397c75782671c2900960128dc7004a01e408a40cd886e059428391630ada0924ac1407d82461a0c0ae407980f200948534079804a1584154808f19f601bc21b807900120fa4a9184a9094601f405b841500a2214ca9c811b258a171c61884b101e20334060c035036a15aa03ec3e9032602da03cc079086e01bc04783e9016e01440c980fa80f3584428780c5016e01f424c869f00261e542c683e9179e548c429953916ea45ac0608079159d01f605b8051082a10dc67d856107d2092c03e88528553009405a41b7a31206da153c26125950a8e4948db0852b00046f0428da58a171c0784281828e35420dbc15500e2192ca6841b1969e01f2012c025050202b401281b1050206dc14a81570a1e2a7c2b0814705190a660a28f94851b0fa4a9184a3086e33ec04784230afe3ab4209823d00fa0a341df867b08c24c4c22293450c86229c27284d4852b055c9bc81471d590a36209807d2d690a262b8854080fb104c2e0807c84fb04ec7fa424b87d211fa0dbc1b700ce02b40a38e88836f051c00085151d1101f69a8807c83630a240d881b6846b12f44a741b7828e08d20d8c02505120a3414a8147036202b4b088ea48363158421085350afe09cc8b180ad19f60fa4a9182b52aea06dc25484a311aa22ac0a284a71c5209f475893ad07260fe40d88307097a092c92842958512051c00080ad1d110a360a380092a5d0a26012828195f602ba13ec6991d6109b671c8eb104da3a92019d493006507c60048ff4804b00946e9411d9dda4084833805d038500960f88025170e02b408e4269a1aa22bc8794233847e49045749066823b191c08e8281033a09a433d8683046641a400084230bf6063c1338261103e462442288a5043223ec19883df21aa067411d90f90cc2490400b813307fe50e4a9083d90b2e1dac2e7423384763bc477a8b070eca42541cc835f13ee56fc13e823284d3108c32395a9114a462414482691dad0a2621195a9114a46241338eee8503047417881aa84cf017413094ea823b02b408e41c3844a0a9a08eceef0cfe108c3238caf00ba3ff4a754025804a374a038c4e71f650096140802521f500ce8cb807e804b07c405680251dde04ec0198fd300ba000486a90f327164c54939881f092e0f7c422917d028a005c7b4823b20d2026c0c7822525a20fdc1b6403382763f4c0128425000243546698cd7094a0ca487e8689094e099c45288af2312008c80991a0804b0a042b081f1015a000414490fb170e43540d58237009e3bbc04695a507f21834012802d8a0e481c56c84cd02c204741568032804b15fc21c8cd91ed200ec0899537115e008c038802515d20ab416896c4804b141c011802500e64a7c574813303860df40164281850243ea144c0ad170e06acad283f7028209e2140c00921f109e60a28f6884db12941944269995e2f1a0a0c141240d037e21080de84b30004868424f80023dda122c001221d090e35280090d4500860008e8d222600840a48f7a843f000486b42138aee52d2107c00122410546343912081f70f5cacc830881d30b6c0744021800233d407d802081bf1094a0640bb8d0e43ea025c00100a24ebc8584013816a02dc06f8013219e012c00090b1082a0fa405d811a81bf004c05b80df2182433c0598f5b0382096206fc0df002642ec2b890a7095a05547f08dc6822b0004858404ba176004e08a804b21f2012c009811501be02dc0a884212a86083c2bc906f145255a2107c68d084207042bc8c83114e0a1c2c580b309ca28ec9f08fb5026e3d02105c58b04d1079e67d8ccc838314041434151822a4384025c1510546012c0a880df1c060f9c14241bf807e1e320ddc0991acd068e0008ef882a73614b398daa82a302640a88f19016e004caa1804b0026037c08a85790d1a1734927858b17290546025815101be15e497e909c82a3037c0098099009602dc2c584190d1a15e40aa8aa302de14045e8404b809644da0a0d1972c722b62025c0130096550c06f80990026054c0a0404b81be026400981531e0610bc0aa9041009616c4843824f299205420a9c15301323c0206cc5f101b1054e0a99543016d054e05b828709ca054a009c11500262e5c87c4013822a2e5c8758b970026045405b80df034610843469581114e139c12090690442269c9f041a381be004c5cb81150d1a5604454880f115a216c4538571040e17346e99255131a263c5698acf016a52ac30982930306250c04084d3097a505a0bed37515b100661d0801925d1004e08a90e12256) (q (ReplayFast.packedGroup 6 0x3fea0acc025002a012c096803f00020f9c0bb804f046e05bc0a29601114e229445488892312203c1db8267297616940f6933f286a071c0ac8f4282df4d641f3816e82ef009400a804b025a06ac1f3806902ee4f047a5417787ce2c1c0b7c27d24ce052ca0f412d87ce01f40a2813b283e3e6c8118ff680fb1094043803f07ce0e842f8867f2c1e340c9c1810b0ffa229c45685132456240c9f3934d0259012e783804b004a0f9c02e8053a4e6450a025c025002a012c2b08053229601f4783416383fe50d203ec001221e4534046841b0866069403e823f007e0f9c0b1867b271e3464845957d014205a4ac3836a82c7013c08581bf0b4a07b40e39435253e05660cb93c880fb06ac8a680692115014e02593871e0e45340858053249d01a602e82f280a701740ce83e70cfe583ca3481bf01c61ff4452826504c6098418a9189195a56ec0fc404b884a108c7854015804a005402581471b3a058a025c025002a012c00480531d3a3ab41f383a11d4a10842739615179a229a029c0011d1209cc0bb404b804a012c00a80091d3a3ab429a8001004a38540768647007e0f9c6038c031cbe04ecb00828b034209b2025ce9d007e0f9c70a8c0718063a94b0a81590799005600a804b004a15840b7814722964534000910f007e0f9c02980690472069c0d885a5114e22240a19693212a3e2403e8f9080d3108c1f3908b034e16940d888a7102a53b41119043212a01f403441b1ac0a450a0d3c13f2285014e21b8bd50ba606c40d38239197a4cec0e3805324ae2a7a0d8d1bb02ef05dc8b141a7894a10dc03781a702ca141c2a88d0722c6486c2b695290c79069e2119095271e5a9c8fb406980d2328c824416f802a009474e8eaf08460f9c0d3857f02de54720d3c4230742051447d8409114d067e0f48e8682df229457e8ea4802b24ac7578015125606e200ac92b1c2a00941f380bf004a012c74e83e7002a1a0c108813b283e162471c80fb8296390a00ac05d084600fc1f383a1088659049c181bf01c6229c452846708d2118c18a9189234253ac079826300ba021c60396b905560052025c0250096055c6ce8eae809700946ce8eaf004a36741f3960f114a462403c402b886e01bc20c808d0ace129412f81fd07ba1cd42f1860a804b009401590a6804b012c015802481d706c407d40a78c1a0492025c02b016d009602580250056430204fc0eb013d00ae0158dd30056029c14a40e79a920a8c6b040a7805600940538051275e37ca053c02b004a37cc6a892d52019010e2fd82a6801f46246c28153001e4cc2015c0250ac2010c015800901ce029c10f816f04b200040cf80ad1dd1067e7b0805d199a106409b8fcb0a02062486992630d122f4486d4189883202341c881a70b0a181c8fe960682df01341a3825881cf00ac004804315f643e4012804300562bec056856121d63bbc02b805d1ed233640cf91ed01d6181c87980e724c61a2487e41638012452a08ec051082a10d41f4824b10a62d3c146402b808602b402180250056029c08e80011dd1047612c800121b2047486b80571ec2175c089803b0002109409b957d260a4c047e5814b0465047600090d900ba096420c8bd72036070c83040a780a20d1c122402b808600942b08afb0056124487d8057014e3bbc0758501023a058c4109189101e2294b66812303aa43e466c82b682c7108c8d0938b04ce052c11990f4823b01747b58f6701ea3dbc3419262814f015c12e402b95f643ac777842500560aa48d0881f2312229425391010b1607047eb809f02de43dc2bc84f312de11ea015c05d083219fc0158bd7014e03ae28088b5083210cc252858519b6522c92e93cb039100ae212809f005646848c488a51d0255ca053d2630239027e20c808d0866129427d81890596097c1c19223070a33ac0b682fd0bd1015e02683468087027c02b8001014e158401280af21aa002487c82270002079c8758e3b01d633f4139916302c60f7c02182b502e34dd41678bc481d73a0401c800902e230140a780ea844f09cc8b1806f0002079c252816b02ca0cbc9cc84a529b20cbc875825f0f0e31ac0cac58502d24dd492d41718072491491840eb82863d047b382270499029e04f80af00ae000400480250ac2029c075911102723f742ac81431ef103ae2b08025013e015c05780a7048a3424127843d011e00042ac80eb027231b2075c00124ea120400080eb0af2445a075d23f07be104400080390ac248c4117813907662db47d340a7814e00241f4957501d61044240841d257614049d1853081d7002467d83e92aea0ad4037827504e6053460e805509124dd40618285078a03ac37985ca814f002405396ad25aa405a053c27322c60fa4a9184a92c2205c40ca82e9289e55d421e806f07b200240538481083a4b5495d85a5023e27dc9d1928709c6162c1589265103223e416083ed0842187c34491588583499440a88a7094e3e7409b8ff88563086c1ab41db860a445202bc025013e39ec0ed8e9d03724b549d783e9083a015caba800927461204208961f01e10a16244924283b706e474e8411001210d47af92d5275e0fa420e8481002e015c1ec85e127463ab470a805d1d4a03c493185010d1218a205fce15050a3a9204fc0250ac202fc04f8e7b000243ac86a90fb03b60ac215bc69b0b16034a0edc417086e) (ReplayFast.packedGroup 6 0x574758405f80a633ecb5d85a5027e3a9202cc76307ce05e42b7951d16820762029c4170012023c27d843b070656c4025c5850192077492e9350806b0024018ccfb03e9007e012803f07ce00c4000801f006a446474584212c0a15e445392331112086c0a18f792d26400200fc025000e005401883e7003e3ab48aa84212c0a15e4453923302863e6401f888918a25a6a00fc5611b3a055c00f804b027e3abc2d2924f01e209cc6988bb10299007e6ce803f07ce0e84025813f2c0a493c45388a51112397c1da85f508c2323c00f8e38809736747524031804a0004018911f006b00046ce8e88806300540038035006201640254031802a15840188cbd000e12141e8404b9d5a00d600a80251b3a055c01a8eaf04e6458c0b280f0806b00540ab80251b3a15840188cfb0876001c5ea8eaf04e634c40b585e1009500c60008015004a00c401a80531ef2050c74540358062005400380351d5a01662c284a5281e405a01ac025000e0054018806f075e016421d809d011e00fc1f38d9d02ae017c139916317aa534c0b293ab076e00d4445810511520b647e28eb08063000400a80250062447c029c001013a00fc1f383a11b3a055c7238bf917ee014c72c4031800e005421d856119f601bc03b803100d24572018c6470b0a097c16580b3126a00c203bc0070ac2009400a806f19f610ec04e8d9d02ae017c034c27324f22f542f281710619017e01f83e70742398c6088e53181e014e112818f236a017cb3f888d110e044408b807703de1fec22d404b861a097c2528787032900560038025002a01e4025805307ce3c342ab960480a7005411d8025000e005403c804b08322f5cb1583af00a6044c0349501027d01a660f8c211e1e3b74768884900bd014e75f8ebb00a63ad2025c079002a001c01283e700ba012c11f962b24e601f4070806880fb0f9c01f811301c654dc33d856f03c501a60048f371f2e01a47a4404b80ba01e400a8007004a0f9c9399155009608dc03e404bac56012c070c04f29fd012e02e83e724e600fc07081132d9a04dca9b880d0ade22241da84612c0e3fc40258fac81c301741f392731f2a012c79b40bfa36a06aa03cc0790ac2001c00a84fb0832023405f8585000203b492e80f3031203840d140f3813e3bea076c43908663bea05fc647013e068a03cc007002a146c0128007002a01e42b084fb083202342c28217017d03862c284fb2402315c8f5825e817f000420c809f224a012c5eb903280f300042b0803f07ce191c03c809f14723de408a9078802b24ac00a802507ce02fa00ac92b002a385206fc9352c41005600a8007004a037c00080ed084a00fc1f38ead0596052c8d0881f2312222445283b529361184aa3821081bf3ab4050c0091d5d00560128d9d002a385202fc3e70b6246d4112884325de223458481d300be1fec0da4015800200540128d9d000e3abc076825f05961e0c0a582110b063f8203cc5f10cfe108c1f3960f115a240c9a688a523124a9402e81bf01c61ff4a3491a101e60c54132826310d100560128d9d07ce583c45291890c8e01e2003c015015a001a029c5b1027d002e00081451ef5001e005800900a63c54003805302de014c003800b002a00941f383a101be3b7c0508f0c81bf00942b081a301be08dc21c804d00120ebc61284a5065e569416b84cd07ee0fe410082ad0536056c9b78ba526ea1fccb38402d87f200b206fc1ab004a0f9c01f83af001254041db888b11520ae42e6857f1e323b7c112858904762c5a050c4210991014e003800b0012005401280530772017400483e7009a028409d960124e65bf47f840a181be04ec0f84053804a001c00a805300fa067401f83e7028a58046258c4f05163d2a029c03f07ce01f40ce805301be2f5c1fb920702960a247f040538276580463e8c7905163eea003c00b002a009478383e700ba038402984250002002401f83e7000e44447c68113026e54dc9808fed0ade03ea003c43900ba109401f83e70742012c0878f8b21160284b6685f52a6e1294003880a821f10940008ce719d23dcc8398113051648dc9808fc50492052c0ed40e18012452c212803f07ce01f411b9693110e223c4459189102222a46d340df884a00fc1f392670296549c8d0810f103e4dac163407d8356012e21283e70b6246d407088871116462445496988017012c00a80250ac201f40968f1701be0f9c00580d711f6229c452888926563aec9758eb68017037c1f383a10342002c75d8ebf11f6139c4528d2b1d6d002e1f3800b02ee00fc1f3867f2c1e4e0c4548461101e2402005c3e711f6229c45288a91112203c0bb83e70742073495285f11da23b0c33b800b02b1068601f83e708d24cac9c1888b0cfe22a4b0a8f0e82ef3c3c1068ee0825b3c5c096816f828a3af2096c0d702de0ebc09685a52a0208dcb198f15009a000404683e70742073477c8c251d92499c061816102ce4fca096c423007e0f9c096964082df108c01f83e71d7a11a49c1812d8cfe3c5203ec04b002a0094096807d00ba0f9c0a2813b2c0249cc7f988a711522b847cb407d80ba00941f3807d028a580493988a52312099c5838f4880fb01f402e83e7027658049398ff1114e22a4444880f053205660269280825b009400a804b025a05640b78b07028a3e6a0b7c3e7028a04eca0f8f9f2046)))) (q (q (ReplayFast.packedGroup 6 0x14c13f8687013201146a48d531a7601a403f8d15104a462448188a5125e320c3b9825f1a9d01fe0a581550596353a034c037008a002c029827f013234ec6a98687084635340bf95a8808b002c029827f01321a1c000803708460e84042804500d208b42f882e32ab629ec1ef88191026216c4819189296e139403f82571a2a0604148407f884635842c185791ada3594081923d25e501a6005805304fe026401b8d690b2a36ea029c001006e002c00380151bc6055c07340378846002c1f3800314da546c13f8687114e026440a88891c2a09fc04c803f07ce47dc17193530436050c76a96931d7d00d613f81ba8017002c0008de1006e002401a403780a6002c034902d2a86006c01b807f238650a40a583311b72359c0d585fb04c206a40c78a7480ff014c582800b046100de0348053205a00dc21183af011219ec03f82531c3a118425880cf270501fe0298069015a001caa18b050016028403f8d85026e35c2050c053160a002cb148d7280ff1a1c2118ab3233617543fd8bcf115a58fa034c053001637cc582800b08a1017e07b821880b302b40034053a4d2005201ace05001700241f38003000200d4005805300b22c14aa185091ef640cc447811303e6556202cc0530006002c2118687021616941f3803f2706118419b4053806a000c02c800b082e000401f83e700120e8474684230d0e546c9c188a508c21dbc1298e331cb217ec64796211d0d002e01a800300a600040048b0500be002c889405f883656941f3951b1152203c3438b050002017c0a28f3104f63d0a02fd02b2aa63dca029c03500b2000c000803f07ce00241d08e8d1d0a108c343951b14da4e0c45388a51c2611a4710819f27f638ccb7b8404806b01a4029803500060f9c00483af00fe017c58295430a12223c44588111152022433d84430842201caa9904e8113550c123876f024e18f4596860300f901fe67d8035012e00240fa407d8de2173a02fc0590142014e00186870846042c2d2803507ce00fc9c18461066e49a201ac069001200d48a6803500be000c0048053160a01fc10e935900f900d6001803f07ce183421186872a36042c9c188a7115a22a4481880f011202bc582841b2b4a1b741d080b308ca554c64990050116094401a40b39e6a09ec7a340af8112016474e408980be014c582935907ce000c343803f08464e0c234951b115a240c452843707423d2c10e88f70bfa17545ea8f3680ff05147a7407d828a3cf2034cc470005017e02f807d00be0164004807f007e017c034805907ce00249c18469081a0282034c059001201a403fceaf160a0514403406980061a3c33d8059001201a42d280a1048e2c1431e8765028a3e8203ec009229901a601f83e7076e222c45488fa80bf000c01f83e70c1a0e8421186872a36042c9c188a7115a240c02f908b0006108c34383e72a36229c45683a10c1a042c01f93831206017c0348b05007e108c1f38687057a4e0a034c0591cbd017e422919b0dba022c2fd805f089621c202fc84501160944b23803480b3024c029d269000500d601a80bd10e2196c32c87270b224c8201ac6fb0dfa197200ac007000600942b08035002a35440578cfb008a014c02c83df2a4637ec21084a300be380caba903100d2381c25388a7102a0a0a034c3990d3207da02cc04504de01a46fe88a7084215e444492310286086c6c09693238e227a029cd510272364c1298485201900d60038003004a158400a8035015e01bc457807c806b097c381858509f6002402c84170ede00d40698053171614a433d827107be1184495893d270501ceaa78073002e008c2198b4f03d60ce4a49807e80fb02246a840799b4a46dc6db40779b3e46dc6d8406984de07ea02fce0502ae380a02cc41719b6180c219809104be22d406487030749012e09b8d56806335246f1883504dd007e4529189035100460a280111aae35f40db88a4802b000c6f98003050100462bf96151b8a1102003cdc70007001c0128b97000e02d400a8025000e002400883af219e1a8c00140158096001c0048011002a007c20b8025007e0f9c3b180590cf64e0c230961f000e00c415d40598002158402c90af027e169409a40598ec6023400480150ac233ec21b806f00b21184ab2888b115254742b78c31090611d4a2e87e5074a1b0c3c940598ec600fc1f3942b0a5a4cbc2b785a5151100c6582804a8023001c05a801f0096159c3028603000e13ec20b8009000215840188cbb0b0a00448fe941480a713ec20b825f05965b4c24280de8097001c05b4031803e00242b08030803f001c0128b97000e430400f8007004a012c06283e700120054a8e88a711124cac4528b051eb209dc9758f3e8097007c003804b016a016420d825502ca014c66d4059800205147a94053887601bc25281b322c5012e582801f800e082200ac42308424322003c015015a001a008c4fb0ace10ec0254007802a001c012803f07ce158400f800900a6000400888db00b2066ca8e8077114d016600488db00021a6c02c8e8717f604fc2d296ba8023014c004801100d201e429f805f07ce0764a8e821b2b26229a03cc3e700f2048c453823d2b2501e601f83e700ee229c0eb407791120ed41db84610b4a5ada034c0090d360164211805f8842455a008c0530012017c75780091d520484a8e80111d4a) (q (ReplayFast.packedGroup 6 0x4b7c0be40298016000c00880130c1a07b413c80218482321c16b819709960712009c003002209e40058003004a06ac92a868d002241a41b7824922c617d4045827f040e15fc037804d02763f4c0b2809521e64eac09e80dd13090046008806f182e10540288007011a0fa49d6811d00590046053800a800f001c001800121aa1c7c0088003004a001c0184011841e001e001802504fe02d4003800b0c1a000c012827f0d3e007c015801300420044879401f801618340194007801e002c30680030066001c01090eb0006002c012868d033a31dc45388ad24562114481800b0846000c012868d0002007c8344021800643ea003c00b0c1a000c012827f006601bc34f80010d1a081c92a85cd131e26345698aad0afe2b3c06e85d521f617c4211802918ee04f4456802112061294aa780cd000e16bc7d24033882a0fa4ad2811a8043000c012800b0d1a43dc810827b20cd007e8c985690dae12bc47b81910c2e1772008c4230d1a0574109400b8002002c6f080010016447c001800100160024008801f00424364028902c8043008400fc0090002002c890801100060094005801f259e00c200fc003004a1a1c2118001001609fc73985d7003d0046000800b001244840088021a6b200ca008c00900060094000800b04fe004401b88db006a446c889857102a2008201ac009001600dc46d8011006a4aac1ef932908c217142098003004a000404b84ef008a3a145fd8e87262604ac39e8a42808b4aac1ef800108da3d0c0a49072806f0024000800b2242004401a92ab07be4ca400180250002002c27784db09663a2434384230002110c23688a523124ba4086940f1db100d6004800100164484019c003004a002c018c1ab0d0e000413d90768023002c0018025000239cc008901b00124364211868704fe05ec00fcda903c90046004800121b21a1c13d90608017003c008800b1c05004600a80970012004400580031ba5002e007800b002a1c7c00f402d90a6548c08280c0803f007c00581250029007e005809700120054008c051002100560019269004900461f4952309464de4209806f086e023c07583c2801f000c62380248017002c00190f88017002c9ac8003004a09fc058800321f2000c00490fb001e000c0128015003e108c1ef8bcf002239ea00fc003004a108c2368e7a802b000c83440118baa00e4554400f8012000c05d80248017000c87c8003004a00240d580bb21f609ec83440078006131426984b9159229e456681110226112424e937f08dd000e005800f00220274001800700b2005441a80010059005602c801f0ac2001c0078003002a10d420c823b068e550cb15801705c236e40d58d7f236e0f7c09b917d07b2364c25185e10a0240c456a402d9256352411d954300ed003e0018df300b2000c01b80450022109400794b5114a00d401692fd07c20f7c6d88011000610d49ee8db6801f00b41ef80970062000c00783af000e08ec2eb8e0517c610d415a81451afe013404d83f700d2030c019403580b20044001800f0afe00d201bc02d00b200442128003001e0ebc2eb8e05115e129409d8d9301420ca48c481d5114a129a016c02d0017002c239402d80b200442128003074200b40228441114e2294444932b236a36e404e85f527c201c427293a11afa05046d2402d8002000c6f0804b006e001c04b80310006002c1d7813b028a00b2025c059002258044538889017d00b66c98d7f005a569201bc031000e08ec04b80590022000c007800b075e2fa4b00813b028a229c6cb8d831112013406191b5013636ac1fb84cd15b2465c09780ff2d8900d697e8dbc8063000c6f980030501007e001800f1c0900460058003006a001c00880ad0006359a008c0010006001c00a800b0061003e0058473006e001c11d80590022550c0078501050e19fc001864700160ebc2e68db90356493c34e82251641003e01b800704760044b159543083201642f880030846191c1d0801f010e012c02988a7114a48ac444887109ca0a1c02f8c8f001e36642d893e92aae544202fc0031b2204dc6be40538096016433f80031f61012e01b80112a8601640008003084613ec0258d9f19fe0a1c2308de527d248d4253404b806e00440258007047653fc00b88ae809700dc008954300b219fc02980010ac2000c2118647074255bc95288a502a6367c04f8da4803f00dc003823b002258ac029800300963562008c0590002000c03f8089002237746da826100be0f7c03c80451be255cc0aa801e80f3108c979954f0baa02849d98fa280bf0984043867f0be20e84ab78d0328d2229c45284e5001a21148c4821903520cc40a5813080230224043807f00b219fc2f8800308460e8409e857f2b522efc45388a509ca21148c480111b6e09840d494eb0296003402f40118846016433f800300fe022400883df2b5222948c4800100f20284aa781451aed0286011805b26e22ba203cc0010ac2499c0a581a900e636c2008c0590be20224043867f074204f401b807f00a6001c11d80030c8e340c27280a10022050403c40a180b219fcab788a711124cac0018d7f00b219fcab788a52312022403f800324ce052c0d48db88113000c0298d6680ff000c6f9806980060a7a02cc00b0006380a029c059006d01162bc857f1be1000e0058473000500de01b800b0002) (ReplayFast.packedGroup 6 0x2bec11d80d30862141c014812f0262006c19c809b07e601cc93083df007e03c407b807f00ba020a01fc0d300e60f7c063805b0a0e158402780ed01c6012c8db803f111200641db96c52afd00a6013814b009a00a2027c50701a601cc1ef93c12656022c444804a8053151c57d80d3086203c407b807f0076044c01483df260101360b08167004e151c02d850704761584069804d08d2038407680e30052017401f804b07be03644448019076e013c2d28bb102c60c0a026c027028a141c06980ed01c600a401f804b07be500a013c547011a0274026807504762bec04d83f7012a028c0618133240e465c19880b502ea0234026854715f608ec04d83f707f2028c90380c302660cc405a856101a601cc06b802702d2134c16d80be81af013411d809b07ee0fe457d808d01d20b1c23c84c5017f497c3af80c30d9605f406d81990b9a168a05ac14b01a610c40b083ad031a02d413085fb025902d60698111011601e403f85f10161028e069827d027602ec059805d017d02560838547009a08ec04d82d707ee02740a080278186034c013807280eb0134575854680e701dc014c0290a0e012e40f8261086245a4025402984c2016c2f891a724562114b34802902fe59a4283809d009a499c9cb80c30296058415f8331043208540c6821b012a01cc0518cb700ea02d2051c02d008a04fc0104029882a214c2d28c1b232a2becad2802880b7046c06b8546809717ec1308431103e23fc8cf93cf0146016c025814b086612941ee865f02f5035e0bf80d7234d05fe0a2812082fb030ca49820482f710cc15941798cfa4b2a0bbd31d0221034e0b68124806b00d40694171824e019c08a416d83c2004c01a8153813a1452084c145069903be02883468163021c2179309016100d60f08034811f051c07f403581e603bc00980a7006a28e4084803524ce05840b3814b018601342b0813f006e129419780c32926023c181413f80ba0f8c59293e481df004c0538547006a01341a3823b01360fcc1fb80ef021303fc083c13b018903be026808d007e02740a09207232e052cb1c8175058e042408383ad08c24eac1ee8835076a221c8c4938b27ca0162058c3a125c900d600480f3023604840f0816d014e051401a80ff013a004c21c858509f649742528153027e03ba01ac5d7087205c407f84fb0b0a05dc92e8035026e04fc05841778bae0d020b8c80b2d9905b609080d50242050c0538171024205dc00980a1007e10640478561006e12fc0bc843503aa162c09b816d018905e60898155271620bc0c5417782de02820b8c121014e02bc0508013083201749c5881f17ae01dc02381aa82df0f8c01f84be82db0244b03860906c505ae09080d5828a03fa023c18f044a16c402483a11066222402381af01aa4fa20aec1430241056e15a86990b160e4cad082a482b3550c0814153811a10641c840ef89f610e492e953b0aca1e2433480ef02d90246048850107050546538818315390536112807e82930fe43048607258e0f1a09cc139018902fe06c80be81070984041407583fe01d209fc25b031104f60e881ce81df0be407740d98862036209ad373026a086c19894ff003650a209ac4310bf609840c7812d94ea028a041c0832d9902f609b80bc81b309848d48b1480831a0406c400180020102095c001164d049e000913c824b000489c412380023a52090c0011f0504760008d0c8237000489b4119800237b208bc00120790456000910682230004841410f800244fa086c0011f09042e00090bc820b00048504103800244b207fc001225503ee0008de881ef00046e640f58002439a079c00121c103c60008f6281db00047a240eb80023e02073c0011f0d038e0008d7881c3000462140df80023d52069c00121c9033e0009134819b00046f740c980024502062c0011fc503060008fcc817f00047db40bd80023f9205dc0011f5102ce0008d8c816300047ec40af800242ea053c0011bd502860009132812f000489d408f80023412045c0011b650226000907080ff00048314079800241fa03bc001210101c6000908680d30004842405f8002442202cc0012205014e0008f70809700046ed4045800240a201bc001220900d60008e828067000467240318002442a016c001203900ae000903880530004807402580024102010c0011b41007e0009002803300047994015800240fa009c0011d2500460008f00801f00fc974881f1112006427293c28017140407a4007adc6195c08c854e800713ec2c2925d0ed900060008003000e374a000c003004a42d40058001000e3782005c00f000e007c6a84007802a000c000800721aa0044aa1800700224b342d28003004a0004005868d24aa06ac01e80128023001c000910f0e3e001c00180250002002c3469255035600f400885a5002720e483b4011882a001c00180250002002c346885326360f7c7bb81130055001e00780030022004c875841919aa33ec0378007086a0234012800b0d1a09fcaa1820724aa06ac1158c5721e63a042108c83115a229442d828f052609241c590fd0b16082c3b3930f130a17841a98fd28027000c008857f19f601bc012800100161a3413f860d00260904834808b044217d401480211ed2044c01583df04d2548c09e8235134100aea92923a8043013c66a808d004247ec09d8fd30186))) (q (ReplayFast.packedGroup 6 0x2617b8008800b0484000c01d0036008c079904b006e0044014801d082a4c6c244819307be5694611821b00ee029c0308001101a0c3a000c0a7000200a400e84152636169402a8061074620cc0d5803d000a00ba014c0f30046006600d801c801708ac0058292800f001c00c4003a9ea000a000c0070001009e0038ad6804b001c8ce40238006001c04c401d800e02da00bc43d0005004e00382428023001c057400f800e081a005c03d10ae216441981ac80130dd41bc800b1371001e00480070271002e30380408013000c0568012800f000c0568013000e0024007800b02ba156400e400bad86000c00382730ac2002c00b806d00d6029406192072bf6535c19c94930605002e001875f27f6003c00382730012002c2b082750f1e004400ec0f30bae09bc08d4011800610f403180550912167c16f801d0cf219c401382db0c4a0522007c08f0006001c139806f01a2458c004843d001615840ae84852caa053c96a91db0b9a003c06e92b10cf1003e001875f090a22d467d85e10bca40c4365822909ed001e0118003000e00440478561082e1dbc129820309064d440548090800f000c0478501240e003c21b80230c1a050c00340238126012a007c003011e470c01180ab053a0a8400580290a0204c48ed8093004a003c0948096801f28fc001800f23860044065856107621dbc818859d01ba0132012c0030126023c00791c3004602ac14b82a104923c9405c800b0052140409891db0662029c19084bb098e134418982532a4600943f78048801f000c28081310672470c01180110ac2031c055826b06060a74150800b0052476c70e800f037a0cb402340298006002c21d81650b0a00fc93740258072021401883a300c200cc01a8025005201e40b9802a804b01c40b98024806b044408b85fb031e4d6c10a40298eea021433e802915562e4c47f854301c900c602f803100b2022408a804500525654b344033824e01a400a812b02e5003e001800b001e0322008c0350005003e0ab810e801700cc0078501001603cc2c592768017004c029801100060ebc005800f0ac2046c025826f087a09cc1ef85d7009e55d445a815a80a7002c34c804b8096000a005c00b001d013e00182ed05f2057c642404b8096046a007c033001d0136024804b82ae0492008c0030022019c1a5811c809305c40014047820205440c2818714dd010e345965e808317ac33840358022019c08e4033815a000a00cc01901bd006e3988033003618141239543077a59f200cc01901da09ec073401b8006106c0468033048e2c14a7f95430ede006c02083ff08022ecc01a81de808300cc12394ff002e006c001841b015a1dbcaa181d1160a01040488c2f1c3a50a4301833900fa180c3b7863d008e0d7c37a804305b9011e3f1839d00870bbc8fe40418ede0104313804306ba0d6c37a831b05b9010e1bd833f06fa02aa020c76f03bd00d61c180a9025d00ce582816a805b0e2c04b402785fe5b82008ccfb0065003e07f81470025000e0018010800f0434029800900ce039a001c04d234e003c069800709f6161401380032a8649dc016885501ed00861108076801f034c0038027000605b404e800f2a8633fc2308041008a072c04f400f804e034c00180070b0a106401083e3001d0086013800301a6001caa18cff08c201040104007800e03ec003816d019e550c0138007000621540154027804e001c0504027815e469c0268365000600d40218047004e469c02685b10092161427d80f5253a034c02588f317b1012e069800323722c5403f4049800616c40a640278086009c0268585234e28e400c8021005a0124667813708c2581c05d4047806a010c013804d09f616148d38a3901a6000c0238019004a00840168049253a0f8cb2e4047806a010c0138065009a16148d3841901a6000c67f929908c21cf406c807f0792000c2f893e9111a221c47c91891122544430e96431899010e02680ef234d00d602684fb050e469a013c037009a469c0b6809d0ac2027a003c02703c2004c02680af00ae001a013c27f0a8d001e01380ff234e04842a3800702aa04dc059841917ae00840b680cd026a022a003c121006a469c20c800302da0174003938b103e2f5c00a804700d1001e00185f100ba048401a80490742469c2178087097e4e2c0b783df103e21c42729543068e0a1c00b8007004a011c0384007a716208c46a88251206055421780030af61dd433e8043000e022201ac04f234e04840a98035020a012c09b80f503820302027d1a7009e054c07b404f824200ec02e91a70832000c25f83df2c0600d45eb802d01b201fa025d2f704ae012a001d1a7009e009c02d80ff0a8e08fcb158121033a027411f962b0ac2106c1a3876f003604dc00182af06be03143b78253261e470c241858516660b72001c34700361dbc11f841b027a03f4359830105f61b048e1800302e9016e0b6804f004e040c0938111031e09842fd805b103e21148cd92e70432042c10d83312c560d1c086801b285202f202dc11902da05dc093404f8356013c0f08123004e0562027d359234d013601380fe80971a1441188d5104a240c21887750af60554b7192ca807f0dfca4140298be205e2013d1a70052009c0844029804e00a401f920d01a617ec0a280e3016203aa01fc54715f609e2014c0270a8e) (q (ReplayFast.packedGroup 2 0x2164422880f00f6020400683df07861694005801f11fa0052001c0170002004404b868b0042029c0099255001e29e4560802500120ddc0014001812e006c010802700260002013c0a702260012000c0110d1600041208af314fe009c192811e804300b4008401b82360084008400b83e6002a003c001000d) (ReplayFast.packedGroup 1 0x19003a046c0008005004603cc07c80d48003008c079841500a2029c008801b0042025c00080270006495405380110d16001c01d804310ae)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok36919 : (runProg 6 (evenMask 217) (s36919,get4 s36919 0) p36919).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012556.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R1_H3_R1_H4_R1.H1 := by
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
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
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
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z113 := (m.lowC 2 0 [3, 6, 10, 18, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z324 := (m.lowC 6 0 [7, 4, 14, 22, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z570 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z582 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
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
  have Z724 := (m.sepC 14 (by decide))
  have Z726 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z728 := (m.upC 14 0 [15, 12, 46] (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z732 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z733 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z734 := (m.upC 14 0 [15, 30, 46] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z742 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z744 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z763 := (m.upC 14 1 [12, 10, 46] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z766 := (m.upC 14 1 [12, 30, 46] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z770 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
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
  have Z802 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z830 := (m.sepC 16 (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z842 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z859 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z878 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z887 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z890 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z911 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z913 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z916 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z918 := (m.upC 17 1 [16, 25, 49] (by decide))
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
  have Z936 := (m.sepC 18 (by decide))
  have Z938 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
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
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1003 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z1006 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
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
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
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
  have Z1149 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1150 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1152 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1157 := (m.upC 22 0 [23, 30, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1162 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1163 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1168 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1182 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1183 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1202 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1208 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1214 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1225 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1230 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1233 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1235 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1237 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1241 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1243 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1244 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1245 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1246 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1247 := (m.upC 23 1 [31, 7, 55] (by decide))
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
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1331 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1352 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1360 := (m.pinC 26 0 (by decide))
  have Z1361 := (m.pinC 26 1 (by decide))
  have Z1367 := (m.upC 26 0 [24, 30] (by decide))
  have Z1368 := (m.upC 26 0 [24, 18] (by decide))
  have Z1369 := (m.upC 26 0 [24, 10] (by decide))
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
  have Z1467 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1477 := (m.upC 28 1 [29, 30, 60] (by decide))
  have Z1483 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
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
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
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
  have Z1616 := (m.upC 31 0 [30, 15, 63] (by decide))
  have Z1626 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1636 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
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
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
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
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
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
  have Z2032 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2037 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2137 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2144 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2147 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2155 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2159 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2162 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2197 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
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
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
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
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2296 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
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
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2350 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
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
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2403 := (m.lowC 46 0 [47, 44, 42, 38, 62] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2407 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2417 := (m.upC 46 1 [47, 38, 14] (by decide))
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
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2438 := (m.upC 47 0 [46, 45, 63] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2443 := (m.upC 47 0 [46, 39, 63] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2445 := (m.upC 47 0 [46, 63, 15] (by decide))
  have Z2449 := (m.upC 47 0 [45, 39, 63] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2451 := (m.upC 47 0 [45, 63, 15] (by decide))
  have Z2455 := (m.upC 47 0 [39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2497 := (m.upC 48 0 [49, 56, 16] (by decide))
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
  have Z2558 := (m.upC 49 0 [53, 57, 33] (by decide))
  have Z2559 := (m.upC 49 0 [53, 57, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2561 := (m.upC 49 0 [57, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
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
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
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
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [52, 55, 49] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2810 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2827 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2831 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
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
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2915 := (m.upC 56 0 [57, 60] (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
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
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3090 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3142 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3160 := (m.upC 61 0 [60, 63, 53] (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3175 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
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
  have Z3211 := (m.sepC 62 (by decide))
  have Z3219 := (m.upC 62 0 [63, 54, 46] (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3240 := (m.upC 62 1 [63, 60, 46] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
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
  have Z3288 := (m.lowC 63 0 [62, 61, 55, 47, 31] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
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
  have Z3322 := (m.conC 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3340 := (m.bitC 2 0 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3343 := (m.bitC 2 2 (by decide))
  have Z3349 := (m.bitC 2 5 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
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
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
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
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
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
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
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
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3891 := (m.bitC 63 4 (by decide))
  have Z3934 := (m.poolC true [35] [4, 32] 0 1 (by decide))
  have Z4057 := (m.poolC true [11, 19] [4] 0 0 (by decide))
  have Z4059 := (m.poolC true [11, 19] [32] 0 0 (by decide))
  have Z4060 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4063 := (m.poolC true [11, 21] [32] 0 0 (by decide))
  have Z4068 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4072 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4088 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4096 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4100 := (m.poolC true [11, 49] [32] 0 1 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4112 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4222 := (m.poolC true [14, 42] [4] 1 0 (by decide))
  have Z4226 := (m.poolC true [14, 47] [4] 1 0 (by decide))
  have Z4227 := (m.poolC true [14, 47] [32] 0 0 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4250 := (m.poolC true [14, 62] [4] 1 0 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4260 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4264 := (m.poolC true [19, 25] [32] 0 1 (by decide))
  have Z4272 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4273 := (m.poolC true [19, 35] [4] 0 0 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4280 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4287 := (m.poolC true [19, 47] [32] 0 0 (by decide))
  have Z4288 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4292 := (m.poolC true [19, 49] [32] 0 1 (by decide))
  have Z4296 := (m.poolC true [19, 50] [32] 0 1 (by decide))
  have Z4297 := (m.poolC true [19, 55] [4] 0 0 (by decide))
  have Z4299 := (m.poolC true [19, 55] [32] 0 0 (by decide))
  have Z4300 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4304 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4320 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4328 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4329 := (m.poolC true [21, 35] [4] 0 0 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4343 := (m.poolC true [21, 47] [32] 0 0 (by decide))
  have Z4344 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4348 := (m.poolC true [21, 49] [32] 0 1 (by decide))
  have Z4355 := (m.poolC true [21, 55] [32] 0 0 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4360 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [21, 61] [4] 1 0 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4372 := (m.poolC true [22, 25] [32] 0 1 (by decide))
  have Z4380 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4396 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4400 := (m.poolC true [22, 49] [32] 0 1 (by decide))
  have Z4404 := (m.poolC true [22, 50] [32] 0 1 (by decide))
  have Z4408 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4412 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4420 := (m.poolC true [22, 62] [32] 0 1 (by decide))
  have Z4428 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4432 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4436 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4444 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4448 := (m.poolC true [25, 49] [32] 0 1 (by decide))
  have Z4456 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4460 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4472 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4476 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4500 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4504 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4508 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [28, 62] [32] 0 1 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4520 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4524 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4526 := (m.poolC true [31, 47] [4] 1 0 (by decide))
  have Z4528 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4532 := (m.poolC true [31, 49] [32] 0 1 (by decide))
  have Z4536 := (m.poolC true [31, 50] [32] 0 1 (by decide))
  have Z4538 := (m.poolC true [31, 55] [4] 1 0 (by decide))
  have Z4540 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4542 := (m.poolC true [31, 59] [4] 1 0 (by decide))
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
  have Z4585 := (m.poolC true [35, 62] [4] 0 0 (by decide))
  have Z4587 := (m.poolC true [35, 62] [32] 0 0 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4594 := (m.poolC true [41, 47] [4] 1 0 (by decide))
  have Z4596 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [41, 49] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [41, 50] [32] 0 1 (by decide))
  have Z4608 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4612 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4614 := (m.poolC true [41, 61] [4] 1 0 (by decide))
  have Z4616 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4622 := (m.poolC true [42, 47] [4] 1 0 (by decide))
  have Z4628 := (m.poolC true [42, 49] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4646 := (m.poolC true [42, 62] [4] 1 0 (by decide))
  have Z4648 := (m.poolC true [42, 62] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [47, 49] [32] 0 1 (by decide))
  have Z4658 := (m.poolC true [47, 55] [4] 1 0 (by decide))
  have Z4659 := (m.poolC true [47, 55] [32] 0 0 (by decide))
  have Z4660 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4662 := (m.poolC true [47, 59] [4] 1 0 (by decide))
  have Z4664 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4666 := (m.poolC true [47, 61] [4] 1 0 (by decide))
  have Z4668 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4669 := (m.poolC true [47, 62] [4] 0 0 (by decide))
  have Z4670 := (m.poolC true [47, 62] [4] 1 0 (by decide))
  have Z4672 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [49, 50] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [49, 55] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [49, 59] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [49, 61] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [49, 62] [32] 0 1 (by decide))
  have Z4696 := (m.poolC true [50, 55] [32] 0 1 (by decide))
  have Z4700 := (m.poolC true [50, 59] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [50, 61] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [50, 62] [32] 0 1 (by decide))
  have Z4710 := (m.poolC true [55, 59] [4] 1 0 (by decide))
  have Z4712 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 50, 61] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 49, 62] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 49, 61] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 50, 61] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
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
  have Z5754 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 49, 61] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [41, 49, 61] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 61] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5874 := (m.poolC false [3] [24, 58] 0 1 (by decide))
  have Z5918 := (m.poolC false [34] [24, 58] 0 1 (by decide))
  have Z5922 := (m.poolC false [39] [24, 58] 0 1 (by decide))
  have Z5930 := (m.poolC false [45] [24, 58] 0 1 (by decide))
  have Z5938 := (m.poolC false [51] [24, 58] 0 1 (by decide))
  have Z5946 := (m.poolC false [54] [24, 58] 0 1 (by decide))
  have Z5950 := (m.poolC false [63] [24, 58] 0 1 (by decide))
  have Z5956 := (m.poolC false [3, 5] [58] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 6] [24] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 9] [24] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 9] [58] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 12] [24] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [24] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 20] [24] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 23] [24] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 23] [58] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [24] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 34] [24] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [58] 0 1 (by decide))
  have Z6005 := (m.poolC false [3, 45] [24] 0 0 (by decide))
  have Z6006 := (m.poolC false [3, 45] [24] 1 0 (by decide))
  have Z6007 := (m.poolC false [3, 45] [58] 0 0 (by decide))
  have Z6008 := (m.poolC false [3, 45] [58] 0 1 (by decide))
  have Z6013 := (m.poolC false [3, 51] [24] 0 0 (by decide))
  have Z6014 := (m.poolC false [3, 51] [24] 1 0 (by decide))
  have Z6015 := (m.poolC false [3, 51] [58] 0 0 (by decide))
  have Z6016 := (m.poolC false [3, 51] [58] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 53] [24] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 53] [58] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 54] [58] 0 1 (by decide))
  have Z6025 := (m.poolC false [3, 63] [24] 0 0 (by decide))
  have Z6026 := (m.poolC false [3, 63] [24] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 63] [58] 0 1 (by decide))
  have Z6045 := (m.poolC false [5, 17] [24] 0 0 (by decide))
  have Z6047 := (m.poolC false [5, 17] [58] 0 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [58] 0 1 (by decide))
  have Z6065 := (m.poolC false [5, 34] [24] 0 0 (by decide))
  have Z6067 := (m.poolC false [5, 34] [58] 0 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [58] 0 1 (by decide))
  have Z6072 := (m.poolC false [5, 39] [58] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 45] [58] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 46] [58] 0 1 (by decide))
  have Z6085 := (m.poolC false [5, 51] [24] 0 0 (by decide))
  have Z6086 := (m.poolC false [5, 51] [24] 1 0 (by decide))
  have Z6087 := (m.poolC false [5, 51] [58] 0 0 (by decide))
  have Z6088 := (m.poolC false [5, 51] [58] 0 1 (by decide))
  have Z6089 := (m.poolC false [5, 53] [24] 0 0 (by decide))
  have Z6091 := (m.poolC false [5, 53] [58] 0 0 (by decide))
  have Z6093 := (m.poolC false [5, 54] [24] 0 0 (by decide))
  have Z6095 := (m.poolC false [5, 54] [58] 0 0 (by decide))
  have Z6100 := (m.poolC false [5, 63] [58] 0 1 (by decide))
  have Z6102 := (m.poolC false [6, 9] [24] 1 0 (by decide))
  have Z6106 := (m.poolC false [6, 12] [24] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 20] [24] 1 0 (by decide))
  have Z6130 := (m.poolC false [6, 33] [24] 1 0 (by decide))
  have Z6146 := (m.poolC false [6, 45] [24] 1 0 (by decide))
  have Z6149 := (m.poolC false [6, 46] [24] 0 0 (by decide))
  have Z6151 := (m.poolC false [6, 46] [58] 0 0 (by decide))
  have Z6153 := (m.poolC false [6, 51] [24] 0 0 (by decide))
  have Z6156 := (m.poolC false [6, 51] [58] 0 1 (by decide))
  have Z6157 := (m.poolC false [6, 53] [24] 0 0 (by decide))
  have Z6170 := (m.poolC false [9, 12] [24] 1 0 (by decide))
  have Z6172 := (m.poolC false [9, 12] [58] 0 1 (by decide))
  have Z6178 := (m.poolC false [9, 17] [24] 1 0 (by decide))
  have Z6181 := (m.poolC false [9, 20] [24] 0 0 (by decide))
  have Z6182 := (m.poolC false [9, 20] [24] 1 0 (by decide))
  have Z6184 := (m.poolC false [9, 20] [58] 0 1 (by decide))
  have Z6185 := (m.poolC false [9, 23] [24] 0 0 (by decide))
  have Z6187 := (m.poolC false [9, 23] [58] 0 0 (by decide))
  have Z6194 := (m.poolC false [9, 33] [24] 1 0 (by decide))
  have Z6196 := (m.poolC false [9, 33] [58] 0 1 (by decide))
  have Z6198 := (m.poolC false [9, 34] [24] 1 0 (by decide))
  have Z6200 := (m.poolC false [9, 34] [58] 0 1 (by decide))
  have Z6202 := (m.poolC false [9, 39] [24] 1 0 (by decide))
  have Z6204 := (m.poolC false [9, 39] [58] 0 1 (by decide))
  have Z6209 := (m.poolC false [9, 45] [24] 0 0 (by decide))
  have Z6210 := (m.poolC false [9, 45] [24] 1 0 (by decide))
  have Z6213 := (m.poolC false [9, 46] [24] 0 0 (by decide))
  have Z6217 := (m.poolC false [9, 51] [24] 0 0 (by decide))
  have Z6218 := (m.poolC false [9, 51] [24] 1 0 (by decide))
  have Z6219 := (m.poolC false [9, 51] [58] 0 0 (by decide))
  have Z6220 := (m.poolC false [9, 51] [58] 0 1 (by decide))
  have Z6221 := (m.poolC false [9, 53] [24] 0 0 (by decide))
  have Z6222 := (m.poolC false [9, 53] [24] 1 0 (by decide))
  have Z6223 := (m.poolC false [9, 53] [58] 0 0 (by decide))
  have Z6224 := (m.poolC false [9, 53] [58] 0 1 (by decide))
  have Z6225 := (m.poolC false [9, 54] [24] 0 0 (by decide))
  have Z6232 := (m.poolC false [9, 63] [58] 0 1 (by decide))
  have Z6241 := (m.poolC false [12, 20] [24] 0 0 (by decide))
  have Z6242 := (m.poolC false [12, 20] [24] 1 0 (by decide))
  have Z6245 := (m.poolC false [12, 23] [24] 0 0 (by decide))
  have Z6247 := (m.poolC false [12, 23] [58] 0 0 (by decide))
  have Z6254 := (m.poolC false [12, 33] [24] 1 0 (by decide))
  have Z6256 := (m.poolC false [12, 33] [58] 0 1 (by decide))
  have Z6258 := (m.poolC false [12, 34] [24] 1 0 (by decide))
  have Z6260 := (m.poolC false [12, 34] [58] 0 1 (by decide))
  have Z6261 := (m.poolC false [12, 39] [24] 0 0 (by decide))
  have Z6269 := (m.poolC false [12, 45] [24] 0 0 (by decide))
  have Z6270 := (m.poolC false [12, 45] [24] 1 0 (by decide))
  have Z6272 := (m.poolC false [12, 45] [58] 0 1 (by decide))
  have Z6273 := (m.poolC false [12, 46] [24] 0 0 (by decide))
  have Z6277 := (m.poolC false [12, 51] [24] 0 0 (by decide))
  have Z6278 := (m.poolC false [12, 51] [24] 1 0 (by decide))
  have Z6279 := (m.poolC false [12, 51] [58] 0 0 (by decide))
  have Z6280 := (m.poolC false [12, 51] [58] 0 1 (by decide))
  have Z6284 := (m.poolC false [12, 53] [58] 0 1 (by decide))
  have Z6285 := (m.poolC false [12, 54] [24] 0 0 (by decide))
  have Z6286 := (m.poolC false [12, 54] [24] 1 0 (by decide))
  have Z6289 := (m.poolC false [12, 63] [24] 0 0 (by decide))
  have Z6356 := (m.poolC false [17, 23] [58] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 33] [24] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [24] 1 0 (by decide))
  have Z6369 := (m.poolC false [17, 39] [24] 0 0 (by decide))
  have Z6370 := (m.poolC false [17, 39] [24] 1 0 (by decide))
  have Z6377 := (m.poolC false [17, 45] [24] 0 0 (by decide))
  have Z6380 := (m.poolC false [17, 45] [58] 0 1 (by decide))
  have Z6385 := (m.poolC false [17, 51] [24] 0 0 (by decide))
  have Z6386 := (m.poolC false [17, 51] [24] 1 0 (by decide))
  have Z6387 := (m.poolC false [17, 51] [58] 0 0 (by decide))
  have Z6388 := (m.poolC false [17, 51] [58] 0 1 (by decide))
  have Z6390 := (m.poolC false [17, 53] [24] 1 0 (by decide))
  have Z6393 := (m.poolC false [17, 54] [24] 0 0 (by decide))
  have Z6413 := (m.poolC false [20, 34] [24] 0 0 (by decide))
  have Z6416 := (m.poolC false [20, 34] [58] 0 1 (by decide))
  have Z6417 := (m.poolC false [20, 39] [24] 0 0 (by decide))
  have Z6425 := (m.poolC false [20, 45] [24] 0 0 (by decide))
  have Z6426 := (m.poolC false [20, 45] [24] 1 0 (by decide))
  have Z6427 := (m.poolC false [20, 45] [58] 0 0 (by decide))
  have Z6428 := (m.poolC false [20, 45] [58] 0 1 (by decide))
  have Z6433 := (m.poolC false [20, 51] [24] 0 0 (by decide))
  have Z6434 := (m.poolC false [20, 51] [24] 1 0 (by decide))
  have Z6436 := (m.poolC false [20, 51] [58] 0 1 (by decide))
  have Z6441 := (m.poolC false [20, 54] [24] 0 0 (by decide))
  have Z6456 := (m.poolC false [23, 33] [58] 0 1 (by decide))
  have Z6460 := (m.poolC false [23, 34] [58] 0 1 (by decide))
  have Z6469 := (m.poolC false [23, 45] [24] 0 0 (by decide))
  have Z6471 := (m.poolC false [23, 45] [58] 0 0 (by decide))
  have Z6477 := (m.poolC false [23, 51] [24] 0 0 (by decide))
  have Z6478 := (m.poolC false [23, 51] [24] 1 0 (by decide))
  have Z6479 := (m.poolC false [23, 51] [58] 0 0 (by decide))
  have Z6480 := (m.poolC false [23, 51] [58] 0 1 (by decide))
  have Z6488 := (m.poolC false [23, 54] [58] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [24] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [58] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 45] [24] 1 0 (by decide))
  have Z6550 := (m.poolC false [33, 46] [24] 1 0 (by decide))
  have Z6553 := (m.poolC false [33, 51] [24] 0 0 (by decide))
  have Z6554 := (m.poolC false [33, 51] [24] 1 0 (by decide))
  have Z6555 := (m.poolC false [33, 51] [58] 0 0 (by decide))
  have Z6556 := (m.poolC false [33, 51] [58] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 53] [24] 1 0 (by decide))
  have Z6560 := (m.poolC false [33, 53] [58] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 54] [58] 0 1 (by decide))
  have Z6568 := (m.poolC false [33, 63] [58] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 39] [24] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 39] [58] 0 1 (by decide))
  have Z6577 := (m.poolC false [34, 45] [24] 0 0 (by decide))
  have Z6579 := (m.poolC false [34, 45] [58] 0 0 (by decide))
  have Z6580 := (m.poolC false [34, 45] [58] 0 1 (by decide))
  have Z6584 := (m.poolC false [34, 46] [58] 0 1 (by decide))
  have Z6585 := (m.poolC false [34, 51] [24] 0 0 (by decide))
  have Z6588 := (m.poolC false [34, 51] [58] 0 1 (by decide))
  have Z6591 := (m.poolC false [34, 53] [58] 0 0 (by decide))
  have Z6596 := (m.poolC false [34, 54] [58] 0 1 (by decide))
  have Z6598 := (m.poolC false [34, 63] [24] 1 0 (by decide))
  have Z6600 := (m.poolC false [34, 63] [58] 0 1 (by decide))
  have Z6605 := (m.poolC false [39, 45] [24] 0 0 (by decide))
  have Z6607 := (m.poolC false [39, 45] [58] 0 0 (by decide))
  have Z6613 := (m.poolC false [39, 51] [24] 0 0 (by decide))
  have Z6614 := (m.poolC false [39, 51] [24] 1 0 (by decide))
  have Z6615 := (m.poolC false [39, 51] [58] 0 0 (by decide))
  have Z6616 := (m.poolC false [39, 51] [58] 0 1 (by decide))
  have Z6618 := (m.poolC false [39, 53] [24] 1 0 (by decide))
  have Z6620 := (m.poolC false [39, 53] [58] 0 1 (by decide))
  have Z6622 := (m.poolC false [39, 54] [24] 1 0 (by decide))
  have Z6624 := (m.poolC false [39, 54] [58] 0 1 (by decide))
  have Z6653 := (m.poolC false [45, 46] [24] 0 0 (by decide))
  have Z6654 := (m.poolC false [45, 46] [24] 1 0 (by decide))
  have Z6657 := (m.poolC false [45, 51] [24] 0 0 (by decide))
  have Z6658 := (m.poolC false [45, 51] [24] 1 0 (by decide))
  have Z6659 := (m.poolC false [45, 51] [58] 0 0 (by decide))
  have Z6660 := (m.poolC false [45, 51] [58] 0 1 (by decide))
  have Z6664 := (m.poolC false [45, 53] [58] 0 1 (by decide))
  have Z6665 := (m.poolC false [45, 54] [24] 0 0 (by decide))
  have Z6667 := (m.poolC false [45, 54] [58] 0 0 (by decide))
  have Z6668 := (m.poolC false [45, 54] [58] 0 1 (by decide))
  have Z6669 := (m.poolC false [45, 63] [24] 0 0 (by decide))
  have Z6672 := (m.poolC false [45, 63] [58] 0 1 (by decide))
  have Z6673 := (m.poolC false [46, 51] [24] 0 0 (by decide))
  have Z6676 := (m.poolC false [46, 51] [58] 0 1 (by decide))
  have Z6690 := (m.poolC false [51, 53] [24] 1 0 (by decide))
  have Z6692 := (m.poolC false [51, 53] [58] 0 1 (by decide))
  have Z6693 := (m.poolC false [51, 54] [24] 0 0 (by decide))
  have Z6694 := (m.poolC false [51, 54] [24] 1 0 (by decide))
  have Z6696 := (m.poolC false [51, 54] [58] 0 1 (by decide))
  have Z6697 := (m.poolC false [51, 63] [24] 0 0 (by decide))
  have Z6700 := (m.poolC false [51, 63] [58] 0 1 (by decide))
  have Z6712 := (m.poolC false [54, 63] [58] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 46] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 6, 9] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 12] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 20] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 45] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 46] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 23] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 45] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 46] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 12, 53] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 54] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 12, 63] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 20, 45] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 20, 46] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 20, 54] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 20, 63] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 45] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 46] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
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
  have Z6852 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 45] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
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
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 33] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 12, 53] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 63] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 46] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 20, 45] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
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
  have Z7035 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [6, 9, 20] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [6, 9, 39] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [6, 9, 46] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [6, 9, 51] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [6, 9, 53] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [6, 9, 54] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 12, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 12, 20] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 12, 51] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 12, 54] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 20] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 45] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 17, 46] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [6, 20, 33] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 20, 34] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 20, 45] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [6, 20, 46] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [6, 20, 51] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [6, 20, 53] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 45] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 23, 53] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 45] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [6, 33, 46] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 33, 53] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 34, 46] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 54] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 39, 45] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 45, 46] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 45, 51] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 45, 53] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 45, 54] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [6, 46, 51] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [6, 46, 53] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 46, 54] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 46, 63] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [6, 51, 54] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [6, 53, 63] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 12, 45] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 12, 63] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [9, 17, 46] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [9, 17, 54] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [9, 20, 34] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [9, 20, 39] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [9, 20, 45] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [9, 20, 46] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [9, 20, 54] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 23, 46] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [9, 23, 54] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [9, 33, 46] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 33, 54] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 45] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 34, 54] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 34, 63] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 45, 46] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 45, 53] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [9, 45, 54] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 45, 63] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [9, 46, 53] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 46, 54] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [9, 53, 54] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [9, 54, 63] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [12, 17, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [12, 17, 39] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 45] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [12, 17, 46] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [12, 17, 51] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [12, 17, 53] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [12, 20, 23] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 20, 33] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [12, 20, 39] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [12, 20, 45] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [12, 20, 51] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [12, 20, 54] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 23, 33] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 23, 34] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 23, 45] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 23, 51] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [12, 23, 54] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 33, 39] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 33, 45] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 33, 46] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 33, 53] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 33, 54] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 34, 45] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 34, 53] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [12, 34, 63] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [12, 39, 45] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [12, 39, 53] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 39, 54] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 45, 46] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 45, 51] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 45, 53] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [12, 45, 54] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [12, 46, 53] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 46, 54] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 51, 53] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 51, 54] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [12, 51, 63] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [12, 53, 54] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 20, 45] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 20, 54] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 33, 46] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 45] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 46] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 63] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 39, 46] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 45, 46] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 45, 63] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 46, 51] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 46, 53] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 46, 54] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [20, 23, 45] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [20, 33, 45] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [20, 33, 46] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [20, 33, 54] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [20, 33, 63] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [20, 34, 45] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [20, 34, 46] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [20, 34, 53] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [20, 34, 63] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [20, 39, 45] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [20, 39, 46] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [20, 39, 54] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [20, 39, 63] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [20, 45, 46] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [20, 45, 51] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [20, 45, 53] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [20, 45, 54] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [20, 45, 63] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [20, 46, 51] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [20, 46, 53] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [20, 46, 63] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [20, 51, 54] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [20, 51, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 33, 46] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 33, 54] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 45] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 45, 46] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 45, 51] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 45, 54] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 45, 63] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 46, 51] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 46, 54] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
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
  have Z7759 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 46, 53] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 46, 54] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 53, 54] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 54, 63] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 45, 46] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 45, 51] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 45, 53] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 45, 54] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 45, 63] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 46, 53] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 46, 63] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 53, 54] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 53, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 45, 46] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [39, 45, 51] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [39, 45, 53] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [39, 45, 54] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 45, 63] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 46, 54] [] 0 0 (by decide))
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
  have Z7843 := (m.poolC false [46, 51, 53] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [46, 51, 54] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [46, 51, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [46, 54, 63] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [51, 54, 63] [] 0 0 (by decide))
  intro h8 h14 h16 h38 h52 h68 h72 h80 h85 h94 h104 h108 h116
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u14 := posOk (f:=f) (i:=14) ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mpr h14)
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u68 := negOk (f:=f) (i:=68) (fun eq => h68 ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mp eq))
  have u72 := posOk (f:=f) (i:=72) ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mpr h72)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u78 := (R u14 Z671 14)
  have u27 := Z1360
  have u91 := Z1361
  have u30 := (R u94 Z1500 94)
  have u37 := Z1871
  have u101 := Z1872
  have u44 := (R u108 Z2223 108)
  have u57 := Z2912
  have u121 := Z2913
  have good : Claims4 f s36919 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3339,(R Z7492 u85 85),(R u1 Z3 1)⟩,⟨Z1026,Z4560,Z1026,Z1026⟩,⟨(R u101 Z1896 101),Z6084,(R u101 Z1896 101),(R u101 Z1896 101)⟩,⟨(R u101 Z2729 101),(R Z6877 u68 68),(R u101 Z2729 101),(R u101 Z2729 101)⟩⟩,⟨⟨(R Z166 u8 8),Z3616,(R (R (R (R Z7608 u52 52) u85 85) u104 104) u116 116),(R Z166 u8 8)⟩,⟨Z1202,Z5005,Z1202,Z1202⟩,⟨(R u108 Z2154 108),Z6284,(R u108 Z2154 108),(R u108 Z2154 108)⟩,⟨Z2863,Z7000,Z2863,Z2863⟩⟩,⟨⟨(R u91 Z548 91),Z3823,Z7768,(R u91 Z548 91)⟩,⟨(R u91 Z1392 91),Z5474,(R u91 Z1392 91),(R u91 Z1392 91)⟩,⟨(R u101 Z2311 101),(R (R (R Z6614 u52 52) u104 104) u116 116),(R u101 Z2311 101),(R u101 Z2311 101)⟩,⟨(R u121 (R u91 Z3029 91) 121),(R (R (R Z7148 u52 52) u104 104) u116 116),(R u121 (R u91 Z3029 91) 121),(R u121 (R u91 Z3029 91) 121)⟩⟩,⟨⟨(R u16 Z787 16),Z4276,(R u16 Z787 16),(R u16 Z787 16)⟩,⟨(R u91 Z1596 91),Z5782,(R u91 Z1596 91),(R u91 Z1596 91)⟩,⟨(R u16 Z2451 16),(R Z6761 u68 68),(R u16 Z2451 16),(R u16 Z2451 16)⟩,⟨Z3240,(R Z7267 u104 104),Z3240,Z3240⟩⟩⟩,⟨⟨⟨(R u65 Z24 65),Z3385,Z7526,(R u65 Z24 65)⟩,⟨Z1099,Z4612,Z1099,Z1099⟩,⟨(R u37 Z1960 37),Z6151,(R u37 Z1960 37),(R u37 Z1960 37)⟩,⟨(R Z2777 u38 38),Z6908,(R Z2777 u38 38),(R Z2777 u38 38)⟩⟩,⟨⟨(R Z323 u8 8),Z3668,(R Z7644 u104 104),(R Z323 u8 8)⟩,⟨(R u72 Z1237 72),Z5276,(R u72 Z1237 72),(R u72 Z1237 72)⟩,⟨(R u108 Z2197 108),Z6393,(R u108 Z2197 108),(R u108 Z2197 108)⟩,⟨(R Z2909 u104 104),Z7025,(R Z2909 u104 104),(R Z2909 u104 104)⟩⟩,⟨⟨Z618,Z3861,(R (R Z7792 u52 52) u116 116),Z618⟩,⟨(R u91 Z1424 91),Z5495,(R u91 Z1424 91),(R u91 Z1424 91)⟩,⟨Z2358,Z6668,Z2358,Z2358⟩,⟨(R u57 Z3111 57),Z7178,(R u57 Z3111 57),(R u57 Z3111 57)⟩⟩,⟨⟨Z890,Z4343,Z890,Z890⟩,⟨(R u37 (R u1 Z1666 1) 37),Z5850,(R u37 (R u1 Z1666 1) 37),(R u37 (R u1 Z1666 1) 37)⟩,⟨(R u121 Z2532 121),(R (R Z6798 u68 68) u104 104),(R u121 Z2532 121),(R u121 Z2532 121)⟩,⟨Z3270,Z7292,Z3270,Z3270⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3512,(R Z7545 u104 104),(R u1 Z40 1)⟩,⟨(R u94 Z1138 94),Z4664,(R u94 Z1138 94),(R u94 Z1138 94)⟩,⟨(R (R Z2033 u8 8) u38 38),(R Z6202 u104 104),(R (R Z2033 u8 8) u38 38),(R (R Z2033 u8 8) u38 38)⟩,⟨Z2803,(R Z6946 u85 85),Z2803,Z2803⟩⟩,⟨⟨(R u65 Z434 65),Z3719,(R (R Z7674 u52 52) u116 116),(R u65 Z434 65)⟩,⟨(R u121 (R u91 Z1295 91) 121),Z5369,(R u121 (R u91 Z1295 91) 121),(R u121 (R u91 Z1295 91) 121)⟩,⟨(R u108 Z2258 108),(R (R Z6477 u52 52) u116 116),(R u108 Z2258 108),(R u108 Z2258 108)⟩,⟨(R u121 Z2936 121),Z7051,(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩,⟨⟨(R u14 Z680 14),Z3884,(R Z7817 u104 104),(R u14 Z680 14)⟩,⟨(R u94 Z1527 94),Z5582,(R u94 Z1527 94),(R u94 Z1527 94)⟩,⟨Z2394,(R Z6717 u68 68),Z2394,Z2394⟩,⟨Z3166,(R Z7217 u85 85),Z3166,Z3166⟩⟩,⟨⟨Z929,Z4412,Z929,Z929⟩,⟨Z1760,(R Z5962 u68 68),Z1760,Z1760⟩,⟨Z2584,(R Z6819 u68 68),Z2584,Z2584⟩,⟨Z3291,Z7334,Z3291,Z3291⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3564,(R Z7588 u85 85),(R u1 Z92 1)⟩,⟨Z1164,Z4712,Z1164,Z1164⟩,⟨Z2117,(R Z6242 u85 85),Z2117,Z2117⟩,⟨Z2833,(R Z6968 u85 85),Z2833,Z2833⟩⟩,⟨⟨Z499,Z3778,(R (R (R Z7744 u52 52) u104 104) u116 116),Z499⟩,⟨(R u27 Z1368 27),Z5445,(R u27 Z1368 27),(R u27 Z1368 27)⟩,⟨(R u108 Z2274 108),Z6568,(R u108 Z2274 108),(R u108 Z2274 108)⟩,⟨(R u57 Z2956 57),(R Z7104 u85 85),(R u57 Z2956 57),(R u57 Z2956 57)⟩⟩,⟨⟨Z763,Z4112,(R (R Z7851 u52 52) u116 116),Z763⟩,⟨(R u27 Z1554 27),Z5749,(R u27 Z1554 27),(R u27 Z1554 27)⟩,⟨Z2427,(R Z6739 u68 68),Z2427,Z2427⟩,⟨(R u94 Z3197 94),Z7248,(R u94 Z3197 94),(R u94 Z3197 94)⟩⟩,⟨⟨(R u91 Z973 91),Z4508,(R u91 Z973 91),(R u91 Z973 91)⟩,⟨Z1819,(R (R (R Z6015 u52 52) u68 68) u116 116),Z1819,Z1819⟩,⟨Z2632,(R (R (R Z6852 u52 52) u68 68) u116 116),Z2632,Z2632⟩,⟨Z3309,(R Z7371 u104 104),Z3309,Z3309⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),Z3349,(R Z7498 u85 85),(R u1 Z7 1)⟩,⟨(R (R Z1039 u68 68) u116 116),Z4576,(R (R Z1039 u68 68) u116 116),(R (R Z1039 u68 68) u116 116)⟩,⟨(R u101 Z1901 101),(R (R Z6088 u52 52) u116 116),(R u101 Z1901 101),(R u101 Z1901 101)⟩,⟨(R u101 Z2740 101),(R Z6881 u68 68),(R u101 Z2740 101),(R u101 Z2740 101)⟩⟩,⟨⟨(R u37 (R u1 Z212 1) 37),Z3633,(R Z7618 u85 85),(R u37 (R u1 Z212 1) 37)⟩,⟨Z1214,Z5053,Z1214,Z1214⟩,⟨(R u108 Z2158 108),Z6356,(R u108 Z2158 108),(R u108 Z2158 108)⟩,⟨Z2873,(R (R Z7005 u52 52) u116 116),Z2873,Z2873⟩⟩,⟨⟨(R u91 Z557 91),Z3829,(R Z7774 u104 104),(R u91 Z557 91)⟩,⟨(R u27 Z1396 27),Z5479,(R u27 Z1396 27),(R u27 Z1396 27)⟩,⟨(R u101 Z2320 101),(R Z6620 u104 104),(R u101 Z2320 101),(R u101 Z2320 101)⟩,⟨Z3052,Z7160,Z3052,Z3052⟩⟩,⟨⟨(R u16 Z796 16),Z4292,(R u16 Z796 16),(R u16 Z796 16)⟩,⟨(R u16 Z1616 16),Z5798,(R u16 Z1616 16),(R u16 Z1616 16)⟩,⟨(R u108 Z2467 108),(R Z6767 u68 68),(R u108 Z2467 108),(R u108 Z2467 108)⟩,⟨Z3257,Z7278,Z3257,Z3257⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3403,(R Z7531 u104 104),(R u65 Z28 65)⟩,⟨Z1107,Z4622,Z1107,Z1107⟩,⟨(R u37 Z1970 37),Z6170,(R u37 Z1970 37),(R u37 Z1970 37)⟩,⟨Z2784,(R (R Z6913 u52 52) u116 116),Z2784,Z2784⟩⟩,⟨⟨(R u72 Z335 72),Z3691,Z7649,(R u72 Z335 72)⟩,⟨(R u72 Z1244 72),Z5308,(R u72 Z1244 72),(R u72 Z1244 72)⟩,⟨(R u108 Z2205 108),(R Z6425 u85 85),(R u108 Z2205 108),(R u108 Z2205 108)⟩,⟨(R u57 Z2918 57),Z7029,(R u57 Z2918 57),(R u57 Z2918 57)⟩⟩,⟨⟨Z637,Z3866,(R Z7803 u104 104),Z637⟩,⟨(R u91 Z1428 91),Z5501,(R u91 Z1428 91),(R u91 Z1428 91)⟩,⟨Z2376,(R (R Z6676 u52 52) u116 116),Z2376,Z2376⟩,⟨(R u57 Z3118 57),(R (R Z7184 u52 52) u116 116),(R u57 Z3118 57),(R u57 Z3118 57)⟩⟩,⟨⟨Z901,Z4356,Z901,Z901⟩,⟨(R u101 (R u65 Z1698 65) 101),Z5870,(R u101 (R u65 Z1698 65) 101),(R u101 (R u65 Z1698 65) 101)⟩,⟨Z2548,(R Z6803 u68 68),Z2548,Z2548⟩,⟨Z3274,(R Z7312 u104 104),Z3274,Z3274⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3524,Z7556,(R u1 Z44 1)⟩,⟨Z1148,Z4670,Z1148,Z1148⟩,⟨(R u57 Z2067 57),Z6213,(R u57 Z2067 57),(R u57 Z2067 57)⟩,⟨Z2807,(R Z6951 u104 104),Z2807,Z2807⟩⟩,⟨⟨(R u65 Z447 65),Z3733,Z7680,(R u65 Z447 65)⟩,⟨(R Z1330 u30 30),Z5386,(R Z1330 u30 30),(R Z1330 u30 30)⟩,⟨(R u108 Z2262 108),Z6488,(R u108 Z2262 108),(R u108 Z2262 108)⟩,⟨(R u121 Z2942 121),(R (R Z7064 u52 52) u116 116),(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨(R u14 Z689 14),Z4057,Z7836,(R u14 Z689 14)⟩,⟨(R u94 Z1533 94),Z5671,(R u94 Z1533 94),(R u94 Z1533 94)⟩,⟨Z2403,(R Z6722 u68 68),Z2403,Z2403⟩,⟨(R Z3181 u30 30),(R Z7222 u85 85),(R Z3181 u30 30),(R Z3181 u30 30)⟩⟩,⟨⟨Z933,Z4432,Z933,Z933⟩,⟨Z1765,(R (R Z5978 u68 68) u85 85),Z1765,Z1765⟩,⟨(R Z2588 u116 116),(R Z6827 u68 68),(R Z2588 u116 116),(R Z2588 u116 116)⟩,⟨Z3296,Z7341,Z3296,Z3296⟩⟩⟩,⟨⟨⟨Z113,Z3570,(R (R (R Z7593 u52 52) u85 85) u116 116),Z113⟩,⟨Z1173,Z4728,Z1173,Z1173⟩,⟨Z2135,Z6256,Z2135,Z2135⟩,⟨Z2843,(R Z6974 u104 104),Z2843,Z2843⟩⟩,⟨⟨(R Z508 u78 78),Z3786,Z7754,(R Z508 u78 78)⟩,⟨(R u91 Z1379 91),Z5451,(R u91 Z1379 91),(R u91 Z1379 91)⟩,⟨(R u37 Z2281 37),Z6579,(R u37 Z2281 37),(R u37 Z2281 37)⟩,⟨(R u121 Z2976 121),Z7128,(R u121 Z2976 121),(R u121 Z2976 121)⟩⟩,⟨⟨Z768,Z4216,Z768,Z768⟩,⟨(R u27 Z1565 27),Z5754,(R u27 Z1565 27),(R u27 Z1565 27)⟩,⟨Z2432,(R Z6745 u68 68),Z2432,Z2432⟩,⟨Z3201,(R (R Z7253 u52 52) u116 116),Z3201,Z3201⟩⟩,⟨⟨(R u91 Z982 91),Z4524,(R u91 Z982 91),(R u91 Z982 91)⟩,⟨(R u108 Z1846 108),(R Z6024 u68 68),(R u108 Z1846 108),(R u108 Z1846 108)⟩,⟨(R Z2642 u116 116),(R (R Z6858 u68 68) u104 104),(R Z2642 u116 116),(R Z2642 u116 116)⟩,⟨Z3313,Z7383,Z3313,Z3313⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3359,Z7506,(R u1 Z15 1)⟩,⟨Z1063,Z4587,Z1063,Z1063⟩,⟨(R u101 Z1936 101),Z6095,(R u101 Z1936 101),(R u101 Z1936 101)⟩,⟨Z2758,Z6891,Z2758,Z2758⟩⟩,⟨⟨(R u101 (R u65 Z238 65) 101),Z3642,(R Z7622 u85 85),(R u101 (R u65 Z238 65) 101)⟩,⟨(R Z1225 u8 8),Z5215,(R Z1225 u8 8),(R Z1225 u8 8)⟩,⟨Z2162,(R Z6370 u104 104),Z2162,Z2162⟩,⟨(R Z2881 u52 52),(R Z7011 u104 104),(R Z2881 u52 52),(R Z2881 u52 52)⟩⟩,⟨⟨(R u16 Z570 16),Z3837,Z7784,(R u16 Z570 16)⟩,⟨(R u27 Z1400 27),Z5485,(R u27 Z1400 27),(R u27 Z1400 27)⟩,⟨Z2332,Z6654,Z2332,Z2332⟩,⟨(R (R Z3077 u44 44) u52 52),Z7165,(R (R Z3077 u44 44) u52 52),(R (R Z3077 u44 44) u52 52)⟩⟩,⟨⟨(R u1 Z842 1),Z4300,(R u1 Z842 1),(R u1 Z842 1)⟩,⟨(R u94 Z1636 94),Z5819,(R u94 Z1636 94),(R u94 Z1636 94)⟩,⟨(R u57 Z2490 57),(R Z6774 u68 68),(R u57 Z2490 57),(R u57 Z2490 57)⟩,⟨Z3262,Z7282,Z3262,Z3262⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3488,Z7536,(R u65 Z32 65)⟩,⟨(R Z1116 u30 30),Z4644,(R Z1116 u30 30),(R Z1116 u30 30)⟩,⟨(R u37 Z1974 37),(R Z6182 u85 85),(R u37 Z1974 37),(R u37 Z1974 37)⟩,⟨Z2794,Z6922,Z2794,Z2794⟩⟩,⟨⟨(R (R u72 (R Z402 u68 68) 72) u104 104),Z3707,(R (R Z7656 u52 52) u116 116),(R (R u72 (R Z402 u68 68) 72) u104 104)⟩,⟨Z1249,Z5317,Z1249,Z1249⟩,⟨(R u108 Z2250 108),(R (R (R Z6433 u52 52) u85 85) u116 116),(R u108 Z2250 108),(R u108 Z2250 108)⟩,⟨(R u57 Z2926 57),(R (R Z7033 u52 52) u116 116),(R u57 Z2926 57),(R u57 Z2926 57)⟩⟩,⟨⟨(R Z668 u78 78),Z3875,(R Z7807 u104 104),(R Z668 u78 78)⟩,⟨Z1447,Z5506,Z1447,Z1447⟩,⟨(R Z2380 u78 78),(R (R Z6694 u52 52) u116 116),(R Z2380 u78 78),(R Z2380 u78 78)⟩,⟨(R u121 Z3137 121),Z7206,(R u121 Z3137 121),(R u121 Z3137 121)⟩⟩,⟨⟨Z911,Z4368,Z911,Z911⟩,⟨Z1726,Z5918,Z1726,Z1726⟩,⟨Z2560,(R (R Z6809 u68 68) u85 85),Z2560,Z2560⟩,⟨Z3278,Z7317,Z3278,Z3278⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3539,(R (R Z7561 u52 52) u116 116),(R u65 Z68 65)⟩,⟨Z1152,Z4684,Z1152,Z1152⟩,⟨(R u57 Z2083 57),(R (R Z6220 u52 52) u116 116),(R u57 Z2083 57),(R u57 Z2083 57)⟩,⟨Z2815,Z6956,Z2815,Z2815⟩⟩,⟨⟨Z463,Z3750,Z7735,Z463⟩,⟨Z1347,Z5401,Z1347,Z1347⟩,⟨(R u108 Z2266 108),Z6550,(R u108 Z2266 108),(R u108 Z2266 108)⟩,⟨(R u57 Z2948 57),Z7090,(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨(R u16 Z729 16),Z4068,Z7840,(R u16 Z729 16)⟩,⟨(R u94 Z1541 94),Z5710,(R u94 Z1541 94),(R u94 Z1541 94)⟩,⟨Z2408,(R (R (R Z6727 u52 52) u68 68) u116 116),Z2408,Z2408⟩,⟨Z3186,Z7228,Z3186,Z3186⟩⟩,⟨⟨(R u27 Z938 27),Z4456,(R u27 Z938 27),(R u27 Z938 27)⟩,⟨Z1788,(R Z5994 u68 68),Z1788,Z1788⟩,⟨Z2592,(R Z6843 u68 68),Z2592,Z2592⟩,⟨Z3300,Z7357,Z3300,Z3300⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3577,(R (R Z7597 u85 85) u104 104),(R u65 Z129 65)⟩,⟨Z1183,Z4930,Z1183,Z1183⟩,⟨Z2142,Z6269,Z2142,Z2142⟩,⟨Z2854,Z6980,Z2854,Z2854⟩⟩,⟨⟨Z512,Z3792,Z7758,Z512⟩,⟨(R u91 Z1383 91),Z5455,(R u91 Z1383 91),(R u91 Z1383 91)⟩,⟨(R u37 Z2290 37),(R (R Z6588 u52 52) u116 116),(R u37 Z2290 37),(R u37 Z2290 37)⟩,⟨(R u121 Z2980 121),Z7134,(R u121 Z2980 121),(R u121 Z2980 121)⟩⟩,⟨⟨(R Z773 u80 80),Z4244,(R Z773 u80 80),(R Z773 u80 80)⟩,⟨(R u27 Z1572 27),Z5767,(R u27 Z1572 27),(R u27 Z1572 27)⟩,⟨Z2437,(R Z6750 u68 68),Z2437,Z2437⟩,⟨Z3205,(R Z7257 u104 104),Z3205,Z3205⟩⟩,⟨⟨Z995,Z4536,Z995,Z995⟩,⟨(R (R u37 Z1888 37) u38 38),Z6045,(R (R u37 Z1888 37) u38 38),(R (R u37 Z1888 37) u38 38)⟩,⟨(R u37 Z2703 37),(R Z6869 u68 68),(R u37 Z2703 37),(R u37 Z2703 37)⟩,⟨Z3317,Z7389,Z3317,Z3317⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3378,Z7511,(R u65 Z20 65)⟩,⟨Z1068,Z4596,Z1068,Z1068⟩,⟨(R u101 Z1940 101),(R Z6118 u85 85),(R u101 Z1940 101),(R u101 Z1940 101)⟩,⟨Z2768,Z6901,Z2768,Z2768⟩⟩,⟨⟨(R u72 Z289 72),Z3661,(R (R (R Z7627 u52 52) u85 85) u116 116),(R u72 Z289 72)⟩,⟨Z1232,Z5221,Z1232,Z1232⟩,⟨Z2181,(R (R Z6386 u52 52) u116 116),Z2181,Z2181⟩,⟨Z2894,(R Z7015 u104 104),Z2894,Z2894⟩⟩,⟨⟨(R Z589 u44 44),Z3854,Z7788,(R Z589 u44 44)⟩,⟨(R u27 Z1404 27),Z5490,(R u27 Z1404 27),(R u27 Z1404 27)⟩,⟨(R u14 Z2345 14),(R (R Z6660 u52 52) u116 116),(R u14 Z2345 14),(R u14 Z2345 14)⟩,⟨(R Z3100 u116 116),(R (R Z7169 u52 52) u116 116),(R Z3100 u116 116),(R Z3100 u116 116)⟩⟩,⟨⟨(R u65 Z872 65),Z4320,(R u65 Z872 65),(R u65 Z872 65)⟩,⟨(R u94 Z1647 94),Z5843,(R u94 Z1647 94),(R u94 Z1647 94)⟩,⟨(R u121 Z2519 121),(R Z6778 u68 68),(R u121 Z2519 121),(R u121 Z2519 121)⟩,⟨Z3266,(R (R Z7287 u52 52) u116 116),Z3266,Z3266⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3496,(R Z7541 u104 104),(R u1 Z36 1)⟩,⟨Z1134,Z4658,Z1134,Z1134⟩,⟨(R u101 Z1998 101),Z6194,(R u101 Z1998 101),(R u101 Z1998 101)⟩,⟨Z2798,(R (R Z6928 u52 52) u116 116),Z2798,Z2798⟩⟩,⟨⟨Z406,Z3713,(R Z7662 u104 104),Z406⟩,⟨(R u57 (R u27 Z1269 27) 57),Z5323,(R u57 (R u27 Z1269 27) 57),(R u57 (R u27 Z1269 27) 57)⟩,⟨(R u108 Z2254 108),Z6456,(R u108 Z2254 108),(R u108 Z2254 108)⟩,⟨(R u121 Z2931 121),(R Z7045 u104 104),(R u121 Z2931 121),(R u121 Z2931 121)⟩⟩,⟨⟨(R u16 (R u14 Z673 14) 16),Z3880,(R (R (R Z7813 u52 52) u104 104) u116 116),(R u16 (R u14 Z673 14) 16)⟩,⟨(R u94 Z1476 94),Z5550,(R u94 Z1476 94),(R u94 Z1476 94)⟩,⟨Z2386,Z6712,Z2386,Z2386⟩,⟨(R u121 Z3144 121),(R (R Z7211 u52 52) u116 116),(R u121 Z3144 121),(R u121 Z3144 121)⟩⟩,⟨⟨Z922,Z4396,Z922,Z922⟩,⟨(R Z1737 u38 38),Z5946,(R Z1737 u38 38),(R Z1737 u38 38)⟩,⟨(R Z2565 u52 52),(R (R (R (R Z6814 u52 52) u68 68) u85 85) u116 116),(R Z2565 u52 52),(R Z2565 u52 52)⟩,⟨Z3282,(R Z7326 u85 85),Z3282,Z3282⟩⟩⟩,⟨⟨⟨(R Z87 u68 68),Z3547,(R Z7568 u85 85),(R Z87 u68 68)⟩,⟨Z1160,Z4700,Z1160,Z1160⟩,⟨(R u121 Z2102 121),Z6224,(R u121 Z2102 121),(R u121 Z2102 121)⟩,⟨Z2829,(R Z6962 u85 85),Z2829,Z2829⟩⟩,⟨⟨(R u14 Z472 14),Z3757,Z7739,(R u14 Z472 14)⟩,⟨(R u94 Z1351 94),Z5424,(R u94 Z1351 94),(R u94 Z1351 94)⟩,⟨(R u108 Z2270 108),(R (R Z6556 u52 52) u116 116),(R u108 Z2270 108),(R u108 Z2270 108)⟩,⟨(R u57 Z2952 57),(R Z7098 u85 85),(R u57 Z2952 57),(R u57 Z2952 57)⟩⟩,⟨⟨Z739,Z4088,(R (R Z7845 u52 52) u116 116),Z739⟩,⟨(R u94 (R Z1549 u78 78) 94),Z5736,(R u94 (R Z1549 u78 78) 94),(R u94 (R Z1549 u78 78) 94)⟩,⟨Z2417,(R Z6732 u68 68),Z2417,Z2417⟩,⟨(R u94 Z3193 94),Z7233,(R u94 Z3193 94),(R u94 Z3193 94)⟩⟩,⟨⟨(R u91 Z964 91),Z4472,(R u91 Z964 91),(R u91 Z964 91)⟩,⟨Z1814,(R Z6007 u68 68),Z1814,Z1814⟩,⟨Z2613,(R Z6847 u68 68),Z2613,Z2613⟩,⟨Z3304,(R Z7362 u104 104),Z3304,Z3304⟩⟩⟩,⟨⟨⟨Z161,Z3591,(R Z7602 u85 85),Z161⟩,⟨(R Z1196 u85 85),Z4948,(R Z1196 u85 85),(R Z1196 u85 85)⟩,⟨(R u108 Z2147 108),(R (R Z6277 u52 52) u116 116),(R u108 Z2147 108),(R u108 Z2147 108)⟩,⟨Z2858,Z6996,Z2858,Z2858⟩⟩,⟨⟨(R u27 Z531 27),Z3816,(R (R Z7763 u52 52) u116 116),(R u27 Z531 27)⟩,⟨(R u91 Z1388 91),Z5470,(R u91 Z1388 91),(R u91 Z1388 91)⟩,⟨Z2299,Z6600,Z2299,Z2299⟩,⟨(R u57 (R u27 Z3003 27) 57),(R (R Z7141 u52 52) u116 116),(R u57 (R u27 Z3003 27) 57),(R u57 (R u27 Z3003 27) 57)⟩⟩,⟨⟨(R u16 (R u14 Z780 14) 16),Z4260,(R u16 (R u14 Z780 14) 16),(R u16 (R u14 Z780 14) 16)⟩,⟨(R u91 Z1586 91),Z5772,(R u91 Z1586 91),(R u91 Z1586 91)⟩,⟨(R u16 Z2444 16),(R (R Z6756 u68 68) u104 104),(R u16 Z2444 16),(R u16 Z2444 16)⟩,⟨Z3231,Z7262,Z3231,Z3231⟩⟩,⟨⟨(R Z1011 u52 52),Z4544,(R Z1011 u52 52),(R Z1011 u52 52)⟩,⟨(R u101 Z1892 101),Z6067,(R u101 Z1892 101),(R u101 Z1892 101)⟩,⟨(R u37 Z2714 37),(R Z6873 u68 68),(R u37 Z2714 37),(R u37 Z2714 37)⟩,⟨Z3325,(R (R Z7394 u52 52) u116 116),Z3325,Z3325⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3340,(R (R Z7493 u85 85) u104 104),(R u1 Z4 1)⟩,⟨(R Z1036 u68 68),Z4564,(R Z1036 u68 68),(R Z1036 u68 68)⟩,⟨(R u101 Z1897 101),(R (R Z6085 u52 52) u116 116),(R u101 Z1897 101),(R u101 Z1897 101)⟩,⟨(R u101 Z2732 101),(R (R (R Z6878 u52 52) u68 68) u116 116),(R u101 Z2732 101),(R u101 Z2732 101)⟩⟩,⟨⟨(R Z167 u8 8),Z3619,(R (R Z7609 u85 85) u104 104),(R Z167 u8 8)⟩,⟨Z1208,Z5020,Z1208,Z1208⟩,⟨(R u108 Z2155 108),Z6285,(R u108 Z2155 108),(R u108 Z2155 108)⟩,⟨Z2867,(R Z7001 u104 104),Z2867,Z2867⟩⟩,⟨⟨(R u91 Z550 91),Z3824,(R Z7771 u104 104),(R u91 Z550 91)⟩,⟨(R u91 Z1393 91),Z5475,(R u91 Z1393 91),(R u91 Z1393 91)⟩,⟨(R u101 Z2313 101),(R (R (R Z6615 u52 52) u104 104) u116 116),(R u101 Z2313 101),(R u101 Z2313 101)⟩,⟨(R u121 (R u91 Z3038 91) 121),(R Z7151 u104 104),(R u121 (R u91 Z3038 91) 121),(R u121 (R u91 Z3038 91) 121)⟩⟩,⟨⟨(R u16 (R u14 Z789 14) 16),Z4280,(R u16 (R u14 Z789 14) 16),(R u16 (R u14 Z789 14) 16)⟩,⟨(R u91 Z1597 91),Z5785,(R u91 Z1597 91),(R u91 Z1597 91)⟩,⟨(R u16 Z2455 16),(R Z6762 u68 68),(R u16 Z2455 16),(R u16 Z2455 16)⟩,⟨Z3245,(R (R (R Z7268 u52 52) u104 104) u116 116),Z3245,Z3245⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3386,(R (R Z7527 u52 52) u116 116),(R u65 Z25 65)⟩,⟨Z1101,Z4614,Z1101,Z1101⟩,⟨(R u37 Z1961 37),(R (R Z6153 u52 52) u116 116),(R u37 Z1961 37),(R u37 Z1961 37)⟩,⟨(R Z2778 u38 38),(R Z6909 u104 104),(R Z2778 u38 38),(R Z2778 u38 38)⟩⟩,⟨⟨(R Z324 u8 8),Z3670,Z7646,(R Z324 u8 8)⟩,⟨(R u72 Z1241 72),Z5294,(R u72 Z1241 72),(R u72 Z1241 72)⟩,⟨(R u108 Z2198 108),(R Z6413 u85 85),(R u108 Z2198 108),(R u108 Z2198 108)⟩,⟨(R (R Z2910 u104 104) u116 116),Z7026,(R (R Z2910 u104 104) u116 116),(R (R Z2910 u104 104) u116 116)⟩⟩,⟨⟨(R u14 Z621 14),Z3862,(R (R Z7793 u52 52) u116 116),(R u14 Z621 14)⟩,⟨(R u91 Z1425 91),Z5496,(R u91 Z1425 91),(R u91 Z1425 91)⟩,⟨Z2366,Z6669,Z2366,Z2366⟩,⟨(R u57 Z3112 57),Z7179,(R u57 Z3112 57),(R u57 Z3112 57)⟩⟩,⟨⟨Z894,Z4344,Z894,Z894⟩,⟨(R u37 (R u1 Z1672 1) 37),Z5851,(R u37 (R u1 Z1672 1) 37),(R u37 (R u1 Z1672 1) 37)⟩,⟨Z2537,(R Z6800 u68 68),Z2537,Z2537⟩,⟨Z3271,Z7308,Z3271,Z3271⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3517,Z7552,(R u1 Z41 1)⟩,⟨(R u94 Z1139 94),Z4666,(R u94 Z1139 94),(R u94 Z1139 94)⟩,⟨(R (R Z2034 u8 8) u38 38),(R Z6204 u104 104),(R (R Z2034 u8 8) u38 38),(R (R Z2034 u8 8) u38 38)⟩,⟨Z2804,Z6947,Z2804,Z2804⟩⟩,⟨⟨(R u65 Z437 65),Z3721,Z7676,(R u65 Z437 65)⟩,⟨(R u121 (R u91 Z1296 91) 121),Z5375,(R u121 (R u91 Z1296 91) 121),(R u121 (R u91 Z1296 91) 121)⟩,⟨(R u108 Z2259 108),(R (R Z6478 u52 52) u116 116),(R u108 Z2259 108),(R u108 Z2259 108)⟩,⟨(R u121 Z2939 121),Z7054,(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨(R u16 (R u14 Z682 14) 16),Z3885,(R (R Z7833 u52 52) u116 116),(R u16 (R u14 Z682 14) 16)⟩,⟨(R u94 Z1528 94),Z5616,(R u94 Z1528 94),(R u94 Z1528 94)⟩,⟨Z2395,(R (R Z6718 u68 68) u85 85),Z2395,Z2395⟩,⟨Z3172,(R Z7218 u85 85),Z3172,Z3172⟩⟩,⟨⟨Z930,Z4416,Z930,Z930⟩,⟨Z1761,(R Z5964 u68 68),Z1761,Z1761⟩,⟨Z2585,(R Z6823 u68 68),Z2585,Z2585⟩,⟨Z3292,(R Z7335 u104 104),Z3292,Z3292⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3566,(R (R Z7589 u85 85) u104 104),(R u1 Z99 1)⟩,⟨Z1167,Z4716,Z1167,Z1167⟩,⟨Z2122,Z6245,Z2122,Z2122⟩,⟨Z2837,(R Z6969 u85 85),Z2837,Z2837⟩⟩,⟨⟨Z501,Z3780,(R Z7745 u104 104),Z501⟩,⟨(R u27 Z1369 27),Z5446,(R u27 Z1369 27),(R u27 Z1369 27)⟩,⟨(R u108 Z2275 108),(R Z6570 u104 104),(R u108 Z2275 108),(R u108 Z2275 108)⟩,⟨(R u121 Z2973 121),Z7112,(R u121 Z2973 121),(R u121 Z2973 121)⟩⟩,⟨⟨Z764,Z4116,Z764,Z764⟩,⟨(R u27 Z1558 27),Z5750,(R u27 Z1558 27),(R u27 Z1558 27)⟩,⟨Z2429,(R Z6742 u68 68),Z2429,Z2429⟩,⟨Z3198,(R Z7249 u104 104),Z3198,Z3198⟩⟩,⟨⟨(R u91 Z977 91),Z4512,(R u91 Z977 91),(R u91 Z977 91)⟩,⟨Z1822,(R (R (R Z6016 u52 52) u68 68) u116 116),Z1822,Z1822⟩,⟨Z2636,(R Z6853 u68 68),Z2636,Z2636⟩,⟨Z3310,(R (R (R Z7373 u52 52) u104 104) u116 116),Z3310,Z3310⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),Z3351,(R Z7499 u85 85),(R u1 Z8 1)⟩,⟨(R (R Z1040 u68 68) u116 116),Z4580,(R (R Z1040 u68 68) u116 116),(R (R Z1040 u68 68) u116 116)⟩,⟨(R u101 Z1902 101),Z6089,(R u101 Z1902 101),(R u101 Z1902 101)⟩,⟨(R Z2748 u85 85),(R Z6882 u68 68),(R Z2748 u85 85),(R Z2748 u85 85)⟩⟩,⟨⟨(R u37 (R u1 Z213 1) 37),Z3635,(R (R (R Z7619 u52 52) u85 85) u116 116),(R u37 (R u1 Z213 1) 37)⟩,⟨Z1216,Z5193,Z1216,Z1216⟩,⟨(R u108 Z2159 108),Z6362,(R u108 Z2159 108),(R u108 Z2159 108)⟩,⟨Z2874,Z7006,Z2874,Z2874⟩⟩,⟨⟨(R u91 Z558 91),Z3830,(R Z7775 u104 104),(R u91 Z558 91)⟩,⟨(R u27 Z1397 27),Z5480,(R u27 Z1397 27),(R u27 Z1397 27)⟩,⟨(R u101 Z2322 101),(R Z6622 u104 104),(R u101 Z2322 101),(R u101 Z2322 101)⟩,⟨(R (R Z3073 u44 44) u52 52),Z7161,(R (R Z3073 u44 44) u52 52),(R (R Z3073 u44 44) u52 52)⟩⟩,⟨⟨(R u16 (R Z802 u8 8) 16),Z4296,(R u16 (R Z802 u8 8) 16),(R u16 (R Z802 u8 8) 16)⟩,⟨(R u16 Z1626 16),Z5799,(R u16 Z1626 16),(R u16 Z1626 16)⟩,⟨(R u108 Z2473 108),(R Z6769 u68 68),(R u108 Z2473 108),(R u108 Z2473 108)⟩,⟨Z3258,(R (R Z7279 u52 52) u116 116),Z3258,Z3258⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3432,Z7533,(R u65 Z29 65)⟩,⟨Z1108,Z4628,Z1108,Z1108⟩,⟨(R u37 Z1971 37),Z6172,(R u37 Z1971 37),(R u37 Z1971 37)⟩,⟨Z2790,Z6916,Z2790,Z2790⟩⟩,⟨⟨Z352,Z3692,Z7650,Z352⟩,⟨Z1245,Z5309,Z1245,Z1245⟩,⟨Z2207,(R Z6426 u85 85),Z2207,Z2207⟩,⟨(R u57 Z2923 57),Z7030,(R u57 Z2923 57),(R u57 Z2923 57)⟩⟩,⟨⟨Z660,Z3868,(R (R (R Z7804 u52 52) u104 104) u116 116),Z660⟩,⟨(R u91 Z1429 91),Z5503,(R u91 Z1429 91),(R u91 Z1429 91)⟩,⟨(R Z2377 u78 78),(R (R Z6690 u52 52) u116 116),(R Z2377 u78 78),(R Z2377 u78 78)⟩,⟨(R u57 Z3124 57),Z7187,(R u57 Z3124 57),(R u57 Z3124 57)⟩⟩,⟨⟨Z904,Z4360,Z904,Z904⟩,⟨(R u101 (R u65 Z1703 65) 101),Z5871,(R u101 (R u65 Z1703 65) 101),(R u101 (R u65 Z1703 65) 101)⟩,⟨Z2551,(R Z6804 u68 68),Z2551,Z2551⟩,⟨Z3275,Z7314,Z3275,Z3275⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3525,(R (R Z7557 u52 52) u116 116),(R u1 Z45 1)⟩,⟨Z1149,Z4672,Z1149,Z1149⟩,⟨(R u57 Z2070 57),(R (R Z6217 u52 52) u116 116),(R u57 Z2070 57),(R u57 Z2070 57)⟩,⟨Z2810,Z6953,Z2810,Z2810⟩⟩,⟨⟨(R u65 Z450 65),Z3735,(R (R Z7682 u52 52) u116 116),(R u65 Z450 65)⟩,⟨Z1331,Z5388,Z1331,Z1331⟩,⟨(R u108 Z2263 108),Z6534,(R u108 Z2263 108),(R u108 Z2263 108)⟩,⟨(R u121 Z2945 121),Z7066,(R u121 Z2945 121),(R u121 Z2945 121)⟩⟩,⟨⟨Z724,Z4059,(R (R Z7837 u52 52) u116 116),Z724⟩,⟨(R u94 Z1535 94),Z5689,(R u94 Z1535 94),(R u94 Z1535 94)⟩,⟨Z2404,(R (R Z6723 u68 68) u104 104),Z2404,Z2404⟩,⟨(R Z3182 u30 30),(R (R (R Z7223 u52 52) u85 85) u116 116),(R Z3182 u30 30),(R Z3182 u30 30)⟩⟩,⟨⟨Z934,Z4436,Z934,Z934⟩,⟨Z1773,(R Z5982 u68 68),Z1773,Z1773⟩,⟨(R Z2589 u116 116),(R Z6839 u68 68),(R Z2589 u116 116),(R Z2589 u116 116)⟩,⟨Z3297,Z7353,Z3297,Z3297⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3572,(R Z7594 u85 85),(R u65 Z125 65)⟩,⟨Z1180,Z4732,Z1180,Z1180⟩,⟨Z2137,Z6258,Z2137,Z2137⟩,⟨Z2845,Z6976,Z2845,Z2845⟩⟩,⟨⟨Z509,Z3787,(R (R Z7755 u52 52) u116 116),Z509⟩,⟨(R u91 Z1380 91),Z5452,(R u91 Z1380 91),(R u91 Z1380 91)⟩,⟨(R u37 Z2284 37),Z6580,(R u37 Z2284 37),(R u37 Z2284 37)⟩,⟨(R u121 Z2977 121),Z7131,(R u121 Z2977 121),(R u121 Z2977 121)⟩⟩,⟨⟨Z770,Z4222,Z770,Z770⟩,⟨(R u27 Z1566 27),Z5755,(R u27 Z1566 27),(R u27 Z1566 27)⟩,⟨Z2433,(R Z6746 u68 68),Z2433,Z2433⟩,⟨(R u94 Z3202 94),Z7254,(R u94 Z3202 94),(R u94 Z3202 94)⟩⟩,⟨⟨Z985,Z4526,Z985,Z985⟩,⟨(R (R (R Z1867 u68 68) u104 104) u116 116),(R Z6025 u68 68),(R (R (R Z1867 u68 68) u104 104) u116 116),(R (R (R Z1867 u68 68) u104 104) u116 116)⟩,⟨(R Z2644 u116 116),(R (R (R (R Z6859 u52 52) u68 68) u104 104) u116 116),(R Z2644 u116 116),(R Z2644 u116 116)⟩,⟨Z3314,(R (R Z7384 u52 52) u116 116),Z3314,Z3314⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3372,(R (R Z7508 u52 52) u116 116),(R u1 Z17 1)⟩,⟨Z1065,Z4588,Z1065,Z1065⟩,⟨(R u101 Z1937 101),Z6100,(R u101 Z1937 101),(R u101 Z1937 101)⟩,⟨Z2760,Z6892,Z2760,Z2760⟩⟩,⟨⟨Z247,Z3644,(R (R (R Z7623 u52 52) u85 85) u116 116),Z247⟩,⟨(R Z1227 u8 8),Z5218,(R Z1227 u8 8),(R Z1227 u8 8)⟩,⟨Z2163,Z6377,Z2163,Z2163⟩,⟨(R Z2884 u52 52),(R (R (R Z7012 u52 52) u104 104) u116 116),(R Z2884 u52 52),(R Z2884 u52 52)⟩⟩,⟨⟨(R u16 Z576 16),Z3839,Z7785,(R u16 Z576 16)⟩,⟨(R u27 Z1401 27),Z5486,(R u27 Z1401 27),(R u27 Z1401 27)⟩,⟨Z2335,(R (R Z6657 u52 52) u116 116),Z2335,Z2335⟩,⟨(R u108 Z3090 108),Z7166,(R u108 Z3090 108),(R u108 Z3090 108)⟩⟩,⟨⟨(R u1 Z849 1),Z4304,(R u1 Z849 1),(R u1 Z849 1)⟩,⟨Z1641,Z5834,Z1641,Z1641⟩,⟨(R u57 Z2493 57),(R (R (R Z6775 u52 52) u68 68) u116 116),(R u57 Z2493 57),(R u57 Z2493 57)⟩,⟨Z3263,(R (R Z7283 u52 52) u116 116),Z3263,Z3263⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3489,Z7537,(R u65 Z33 65)⟩,⟨(R Z1117 u30 30),Z4646,(R Z1117 u30 30),(R Z1117 u30 30)⟩,⟨(R u101 Z1995 101),(R Z6184 u85 85),(R u101 Z1995 101),(R u101 Z1995 101)⟩,⟨Z2795,Z6923,Z2795,Z2795⟩⟩,⟨⟨(R (R (R u72 Z403 72) u80 80) u104 104),Z3708,Z7658,(R (R (R u72 Z403 72) u80 80) u104 104)⟩,⟨Z1254,Z5318,Z1254,Z1254⟩,⟨(R u108 Z2251 108),(R (R (R Z6434 u52 52) u85 85) u116 116),(R u108 Z2251 108),(R u108 Z2251 108)⟩,⟨(R u57 Z2927 57),Z7035,(R u57 Z2927 57),(R u57 Z2927 57)⟩⟩,⟨⟨(R Z669 u78 78),Z3876,(R (R (R Z7808 u52 52) u104 104) u116 116),(R Z669 u78 78)⟩,⟨Z1467,Z5507,Z1467,Z1467⟩,⟨(R Z2381 u78 78),(R (R Z6696 u52 52) u116 116),(R Z2381 u78 78),(R Z2381 u78 78)⟩,⟨(R u121 Z3138 121),(R Z7207 u104 104),(R u121 Z3138 121),(R u121 Z3138 121)⟩⟩,⟨⟨Z913,Z4372,Z913,Z913⟩,⟨(R Z1733 u38 38),(R Z5922 u104 104),(R Z1733 u38 38),(R Z1733 u38 38)⟩,⟨Z2561,(R (R (R Z6810 u68 68) u85 85) u104 104),Z2561,Z2561⟩,⟨Z3279,(R Z7320 u85 85),Z3279,Z3279⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3540,(R (R Z7562 u52 52) u116 116),(R u65 Z69 65)⟩,⟨Z1154,Z4688,Z1154,Z1154⟩,⟨(R u121 Z2093 121),Z6221,(R u121 Z2093 121),(R u121 Z2093 121)⟩,⟨Z2821,Z6957,Z2821,Z2821⟩⟩,⟨⟨(R u14 Z465 14),Z3752,Z7736,(R u14 Z465 14)⟩,⟨Z1348,Z5404,Z1348,Z1348⟩,⟨(R u108 Z2267 108),(R (R Z6553 u52 52) u116 116),(R u108 Z2267 108),(R u108 Z2267 108)⟩,⟨(R u57 Z2949 57),(R (R Z7091 u52 52) u116 116),(R u57 Z2949 57),(R u57 Z2949 57)⟩⟩,⟨⟨(R u16 Z732 16),Z4072,Z7841,(R u16 Z732 16)⟩,⟨(R u94 Z1544 94),Z5716,(R u94 Z1544 94),(R u94 Z1544 94)⟩,⟨Z2412,(R Z6728 u68 68),Z2412,Z2412⟩,⟨Z3187,Z7229,Z3187,Z3187⟩⟩,⟨⟨(R u27 Z941 27),Z4460,(R u27 Z941 27),(R u27 Z941 27)⟩,⟨Z1801,(R Z5996 u68 68),Z1801,Z1801⟩,⟨(R Z2593 u116 116),(R (R (R Z6844 u52 52) u68 68) u116 116),(R Z2593 u116 116),(R Z2593 u116 116)⟩,⟨Z3301,(R (R Z7358 u52 52) u116 116),Z3301,Z3301⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3578,(R Z7599 u85 85),(R u65 Z130 65)⟩,⟨Z1184,Z4937,Z1184,Z1184⟩,⟨(R Z2143 u44 44),Z6270,(R Z2143 u44 44),(R Z2143 u44 44)⟩,⟨Z2855,Z6992,Z2855,Z2855⟩⟩,⟨⟨(R u27 Z518 27),Z3810,(R (R Z7759 u52 52) u116 116),(R u27 Z518 27)⟩,⟨(R u91 Z1384 91),Z5460,(R u91 Z1384 91),(R u91 Z1384 91)⟩,⟨(R u37 Z2291 37),Z6591,(R u37 Z2291 37),(R u37 Z2291 37)⟩,⟨(R u121 Z2981 121),Z7135,(R u121 Z2981 121),(R u121 Z2981 121)⟩⟩,⟨⟨(R Z774 u80 80),Z4250,(R Z774 u80 80),(R Z774 u80 80)⟩,⟨(R u91 Z1580 91),Z5768,(R u91 Z1580 91),(R u91 Z1580 91)⟩,⟨Z2438,(R (R Z6751 u68 68) u85 85),Z2438,Z2438⟩,⟨Z3211,Z7259,Z3211,Z3211⟩⟩,⟨⟨Z1001,Z4538,Z1001,Z1001⟩,⟨(R u101 Z1889 101),Z6047,(R u101 Z1889 101),(R u101 Z1889 101)⟩,⟨(R u37 Z2706 37),(R (R (R Z6870 u52 52) u68 68) u116 116),(R u37 Z2706 37),(R u37 Z2706 37)⟩,⟨Z3319,Z7390,Z3319,Z3319⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3380,Z7522,(R u65 Z21 65)⟩,⟨Z1095,Z4600,Z1095,Z1095⟩,⟨(R u101 Z1941 101),Z6130,(R u101 Z1941 101),(R u101 Z1941 101)⟩,⟨Z2771,Z6903,Z2771,Z2771⟩⟩,⟨⟨(R Z298 u78 78),Z3663,(R (R (R Z7628 u52 52) u85 85) u116 116),(R Z298 u78 78)⟩,⟨(R u72 Z1233 72),Z5233,(R u72 Z1233 72),(R u72 Z1233 72)⟩,⟨(R Z2193 u44 44),(R (R Z6387 u52 52) u116 116),(R Z2193 u44 44),(R Z2193 u44 44)⟩,⟨Z2900,Z7022,Z2900,Z2900⟩⟩,⟨⟨(R u108 Z595 108),Z3858,Z7789,(R u108 Z595 108)⟩,⟨(R u91 Z1421 91),Z5491,(R u91 Z1421 91),(R u91 Z1421 91)⟩,⟨(R u14 Z2348 14),Z6664,(R u14 Z2348 14),(R u14 Z2348 14)⟩,⟨Z3105,Z7171,Z3105,Z3105⟩⟩,⟨⟨(R Z878 u85 85),Z4328,(R Z878 u85 85),(R Z878 u85 85)⟩,⟨Z1650,Z5847,Z1650,Z1650⟩,⟨(R u121 Z2523 121),(R Z6794 u68 68),(R u121 Z2523 121),(R u121 Z2523 121)⟩,⟨Z3267,(R (R Z7288 u52 52) u116 116),Z3267,Z3267⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3508,(R (R (R Z7542 u52 52) u104 104) u116 116),(R u1 Z37 1)⟩,⟨(R u94 Z1135 94),Z4659,(R u94 Z1135 94),(R u94 Z1135 94)⟩,⟨(R u101 Z1999 101),Z6196,(R u101 Z1999 101),(R u101 Z1999 101)⟩,⟨Z2800,Z6929,Z2800,Z2800⟩⟩,⟨⟨(R u1 Z411 1),Z3715,(R (R (R Z7663 u52 52) u104 104) u116 116),(R u1 Z411 1)⟩,⟨(R u57 (R u27 Z1270 27) 57),Z5325,(R u57 (R u27 Z1270 27) 57),(R u57 (R u27 Z1270 27) 57)⟩,⟨(R u108 Z2255 108),Z6460,(R u108 Z2255 108),(R u108 Z2255 108)⟩,⟨(R u121 Z2932 121),Z7048,(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨(R u16 (R u14 Z675 14) 16),Z3881,(R (R (R Z7814 u52 52) u104 104) u116 116),(R u16 (R u14 Z675 14) 16)⟩,⟨(R u94 Z1477 94),Z5568,(R u94 Z1477 94),(R u94 Z1477 94)⟩,⟨Z2388,(R Z6713 u68 68),Z2388,Z2388⟩,⟨Z3155,Z7212,Z3155,Z3155⟩⟩,⟨⟨Z924,Z4400,Z924,Z924⟩,⟨Z1752,Z5950,Z1752,Z1752⟩,⟨Z2573,(R (R Z6815 u68 68) u85 85),Z2573,Z2573⟩,⟨Z3283,(R (R (R Z7328 u52 52) u85 85) u116 116),Z3283,Z3283⟩⟩⟩,⟨⟨⟨Z88,Z3550,(R Z7572 u85 85),Z88⟩,⟨Z1161,Z4704,Z1161,Z1161⟩,⟨(R u121 Z2106 121),Z6225,(R u121 Z2106 121),(R u121 Z2106 121)⟩,⟨Z2830,(R (R Z6963 u85 85) u104 104),Z2830,Z2830⟩⟩,⟨⟨Z475,Z3763,Z7740,Z475⟩,⟨(R u94 Z1352 94),Z5428,(R u94 Z1352 94),(R u94 Z1352 94)⟩,⟨(R u108 Z2271 108),Z6558,(R u108 Z2271 108),(R u108 Z2271 108)⟩,⟨(R u57 Z2953 57),(R Z7101 u85 85),(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨Z742,Z4096,Z7848,Z742⟩,⟨(R u94 (R Z1550 u78 78) 94),Z5737,(R u94 (R Z1550 u78 78) 94),(R u94 (R Z1550 u78 78) 94)⟩,⟨Z2418,(R Z6734 u68 68),Z2418,Z2418⟩,⟨(R u94 Z3194 94),(R (R Z7234 u52 52) u116 116),(R u94 Z3194 94),(R u94 Z3194 94)⟩⟩,⟨⟨(R u91 Z967 91),Z4476,(R u91 Z967 91),(R u91 Z967 91)⟩,⟨Z1815,(R Z6008 u68 68),Z1815,Z1815⟩,⟨(R Z2616 u52 52),(R (R Z6848 u68 68) u104 104),(R Z2616 u52 52),(R Z2616 u52 52)⟩,⟨Z3306,Z7364,Z3306,Z3306⟩⟩⟩,⟨⟨⟨(R Z162 u8 8),Z3593,(R Z7604 u85 85),(R Z162 u8 8)⟩,⟨Z1199,Z4957,Z1199,Z1199⟩,⟨Z2148,(R (R Z6278 u52 52) u116 116),Z2148,Z2148⟩,⟨Z2859,(R (R Z6997 u52 52) u116 116),Z2859,Z2859⟩⟩,⟨⟨(R u27 Z532 27),Z3817,(R (R Z7764 u52 52) u116 116),(R u27 Z532 27)⟩,⟨(R u91 Z1389 91),Z5471,(R u91 Z1389 91),(R u91 Z1389 91)⟩,⟨(R u101 Z2304 101),(R Z6605 u104 104),(R u101 Z2304 101),(R u101 Z2304 101)⟩,⟨(R u57 (R u27 Z3012 27) 57),Z7143,(R u57 (R u27 Z3012 27) 57),(R u57 (R u27 Z3012 27) 57)⟩⟩,⟨⟨(R u16 (R u14 Z781 14) 16),Z4264,(R u16 (R u14 Z781 14) 16),(R u16 (R u14 Z781 14) 16)⟩,⟨(R u91 Z1590 91),Z5773,(R u91 Z1590 91),(R u91 Z1590 91)⟩,⟨(R u16 Z2445 16),(R Z6758 u68 68),(R u16 Z2445 16),(R u16 Z2445 16)⟩,⟨Z3232,Z7263,Z3232,Z3232⟩⟩,⟨⟨(R Z1013 u52 52),Z4548,(R Z1013 u52 52),(R Z1013 u52 52)⟩,⟨(R u101 Z1893 101),Z6068,(R u101 Z1893 101),(R u101 Z1893 101)⟩,⟨(R u37 Z2716 37),(R (R (R Z6874 u52 52) u68 68) u116 116),(R u37 Z2716 37),(R u37 Z2716 37)⟩,⟨Z3326,Z7395,Z3326,Z3326⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3341,(R Z7495 u85 85),(R u1 Z5 1)⟩,⟨(R Z1037 u116 116),Z4568,(R Z1037 u116 116),(R Z1037 u116 116)⟩,⟨(R u101 Z1898 101),(R (R Z6086 u52 52) u116 116),(R u101 Z1898 101),(R u101 Z1898 101)⟩,⟨(R u101 Z2734 101),(R (R (R Z6879 u52 52) u68 68) u116 116),(R u101 Z2734 101),(R u101 Z2734 101)⟩⟩,⟨⟨(R u37 (R u1 Z201 1) 37),Z3620,(R (R Z7610 u85 85) u104 104),(R u37 (R u1 Z201 1) 37)⟩,⟨Z1210,Z5038,Z1210,Z1210⟩,⟨(R u108 Z2156 108),Z6286,(R u108 Z2156 108),(R u108 Z2156 108)⟩,⟨Z2868,Z7003,Z2868,Z2868⟩⟩,⟨⟨(R u91 Z554 91),Z3825,(R (R (R Z7772 u52 52) u104 104) u116 116),(R u91 Z554 91)⟩,⟨Z1394,Z5477,Z1394,Z1394⟩,⟨(R u101 Z2316 101),(R (R (R Z6616 u52 52) u104 104) u116 116),(R u101 Z2316 101),(R u101 Z2316 101)⟩,⟨(R u121 (R u91 Z3040 91) 121),Z7158,(R u121 (R u91 Z3040 91) 121),(R u121 (R u91 Z3040 91) 121)⟩⟩,⟨⟨(R u16 (R u14 Z790 14) 16),Z4287,(R u16 (R u14 Z790 14) 16),(R u16 (R u14 Z790 14) 16)⟩,⟨(R u91 Z1598 91),Z5788,(R u91 Z1598 91),(R u91 Z1598 91)⟩,⟨(R u108 Z2462 108),(R Z6765 u68 68),(R u108 Z2462 108),(R u108 Z2462 108)⟩,⟨Z3246,(R Z7269 u104 104),Z3246,Z3246⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3388,Z7528,(R u65 Z26 65)⟩,⟨Z1102,Z4616,Z1102,Z1102⟩,⟨(R u37 Z1962 37),(R (R Z6156 u52 52) u116 116),(R u37 Z1962 37),(R u37 Z1962 37)⟩,⟨Z2780,Z6911,Z2780,Z2780⟩⟩,⟨⟨(R u72 Z331 72),Z3689,Z7647,(R u72 Z331 72)⟩,⟨Z1242,Z5297,Z1242,Z1242⟩,⟨(R u108 Z2201 108),(R Z6416 u85 85),(R u108 Z2201 108),(R u108 Z2201 108)⟩,⟨(R (R Z2911 u104 104) u116 116),(R (R Z7027 u52 52) u116 116),(R (R Z2911 u104 104) u116 116),(R (R Z2911 u104 104) u116 116)⟩⟩,⟨⟨(R u14 Z622 14),Z3863,Z7794,(R u14 Z622 14)⟩,⟨(R u91 Z1426 91),Z5497,(R u91 Z1426 91),(R u91 Z1426 91)⟩,⟨Z2367,Z6672,Z2367,Z2367⟩,⟨(R u57 Z3116 57),(R Z7180 u104 104),(R u57 Z3116 57),(R u57 Z3116 57)⟩⟩,⟨⟨Z896,Z4348,Z896,Z896⟩,⟨(R u37 (R u1 Z1677 1) 37),Z5852,(R u37 (R u1 Z1677 1) 37),(R u37 (R u1 Z1677 1) 37)⟩,⟨Z2541,(R Z6801 u68 68),Z2541,Z2541⟩,⟨Z3272,Z7310,Z3272,Z3272⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3519,(R (R Z7553 u52 52) u116 116),(R u1 Z42 1)⟩,⟨Z1140,Z4668,Z1140,Z1140⟩,⟨(R (R Z2035 u8 8) u38 38),Z6209,(R (R Z2035 u8 8) u38 38),(R (R Z2035 u8 8) u38 38)⟩,⟨Z2805,Z6949,Z2805,Z2805⟩⟩,⟨⟨(R u65 Z441 65),Z3722,Z7677,(R u65 Z441 65)⟩,⟨Z1307,Z5381,Z1307,Z1307⟩,⟨(R u108 Z2260 108),(R (R Z6479 u52 52) u116 116),(R u108 Z2260 108),(R u108 Z2260 108)⟩,⟨(R u121 Z2940 121),(R Z7055 u85 85),(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨(R u16 (R u14 Z684 14) 16),Z3891,Z7834,(R u16 (R u14 Z684 14) 16)⟩,⟨(R u94 Z1530 94),Z5634,(R u94 Z1530 94),(R u94 Z1530 94)⟩,⟨Z2398,(R Z6719 u68 68),Z2398,Z2398⟩,⟨Z3175,(R (R Z7219 u85 85) u104 104),Z3175,Z3175⟩⟩,⟨⟨Z931,Z4420,Z931,Z931⟩,⟨Z1762,(R Z5966 u68 68),Z1762,Z1762⟩,⟨Z2586,(R Z6824 u68 68),Z2586,Z2586⟩,⟨Z3293,Z7337,Z3293,Z3293⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3568,(R Z7591 u85 85),(R u1 Z101 1)⟩,⟨Z1168,Z4720,Z1168,Z1168⟩,⟨Z2126,Z6247,Z2126,Z2126⟩,⟨Z2839,Z6972,Z2839,Z2839⟩⟩,⟨⟨(R Z506 u78 78),Z3783,(R Z7746 u104 104),(R Z506 u78 78)⟩,⟨(R u27 Z1377 27),Z5448,(R u27 Z1377 27),(R u27 Z1377 27)⟩,⟨Z2276,(R Z6572 u104 104),Z2276,Z2276⟩,⟨(R u121 Z2974 121),(R (R Z7114 u52 52) u116 116),(R u121 Z2974 121),(R u121 Z2974 121)⟩⟩,⟨⟨Z765,Z4120,Z765,Z765⟩,⟨(R u27 Z1560 27),Z5751,(R u27 Z1560 27),(R u27 Z1560 27)⟩,⟨Z2430,(R Z6743 u68 68),Z2430,Z2430⟩,⟨(R u94 Z3199 94),Z7251,(R u94 Z3199 94),(R u94 Z3199 94)⟩⟩,⟨⟨(R u91 Z979 91),Z4516,(R u91 Z979 91),(R u91 Z979 91)⟩,⟨Z1825,(R Z6018 u68 68),Z1825,Z1825⟩,⟨Z2639,(R Z6855 u68 68),Z2639,Z2639⟩,⟨Z3311,(R Z7374 u104 104),Z3311,Z3311⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z3352,Z7503,(R u1 Z10 1)⟩,⟨(R (R Z1041 u68 68) u116 116),Z4584,(R (R Z1041 u68 68) u116 116),(R (R Z1041 u68 68) u116 116)⟩,⟨(R u101 Z1903 101),Z6091,(R u101 Z1903 101),(R u101 Z1903 101)⟩,⟨Z2753,(R Z6883 u68 68),Z2753,Z2753⟩⟩,⟨⟨(R u101 (R u65 Z227 65) 101),Z3639,(R Z7620 u85 85),(R u101 (R u65 Z227 65) 101)⟩,⟨Z1219,Z5213,Z1219,Z1219⟩,⟨Z2160,Z6366,Z2160,Z2160⟩,⟨Z2875,Z7007,Z2875,Z2875⟩⟩,⟨⟨Z560,Z3833,Z7782,Z560⟩,⟨(R u27 Z1398 27),Z5481,(R u27 Z1398 27),(R u27 Z1398 27)⟩,⟨Z2325,(R Z6624 u104 104),Z2325,Z2325⟩,⟨(R Z3074 u52 52),(R (R Z7163 u52 52) u116 116),(R Z3074 u52 52),(R Z3074 u52 52)⟩⟩,⟨⟨Z830,Z4297,Z830,Z830⟩,⟨(R Z1628 u30 30),Z5805,(R Z1628 u30 30),(R Z1628 u30 30)⟩,⟨(R (R Z2485 u80 80) u104 104),(R (R Z6771 u68 68) u104 104),(R (R Z2485 u80 80) u104 104),(R (R Z2485 u80 80) u104 104)⟩,⟨Z3259,Z7280,Z3259,Z3259⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3437,Z7534,(R u65 Z30 65)⟩,⟨Z1111,Z4636,Z1111,Z1111⟩,⟨(R u37 Z1972 37),Z6178,(R u37 Z1972 37),(R u37 Z1972 37)⟩,⟨Z2791,Z6918,Z2791,Z2791⟩⟩,⟨⟨(R u72 Z382 72),Z3694,Z7654,(R u72 Z382 72)⟩,⟨(R u72 Z1246 72),Z5312,(R u72 Z1246 72),(R u72 Z1246 72)⟩,⟨Z2214,(R Z6427 u85 85),Z2214,Z2214⟩,⟨(R u57 Z2924 57),(R (R Z7031 u52 52) u116 116),(R u57 Z2924 57),(R u57 Z2924 57)⟩⟩,⟨⟨(R Z665 u78 78),Z3873,(R Z7805 u104 104),(R Z665 u78 78)⟩,⟨(R u91 Z1430 91),Z5504,(R u91 Z1430 91),(R u91 Z1430 91)⟩,⟨(R Z2378 u78 78),(R (R Z6692 u52 52) u116 116),(R Z2378 u78 78),(R Z2378 u78 78)⟩,⟨(R u121 Z3132 121),Z7203,(R u121 Z3132 121),(R u121 Z3132 121)⟩⟩,⟨⟨Z906,Z4362,Z906,Z906⟩,⟨(R u101 (R u65 Z1704 65) 101),Z5872,(R u101 (R u65 Z1704 65) 101),(R u101 (R u65 Z1704 65) 101)⟩,⟨Z2558,(R (R Z6806 u68 68) u85 85),Z2558,Z2558⟩,⟨Z3276,Z7315,Z3276,Z3276⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3530,Z7558,(R u65 Z66 65)⟩,⟨Z1150,Z4676,Z1150,Z1150⟩,⟨(R u57 Z2076 57),(R (R Z6218 u52 52) u116 116),(R u57 Z2076 57),(R u57 Z2076 57)⟩,⟨Z2811,Z6954,Z2811,Z2811⟩⟩,⟨⟨Z455,Z3741,(R (R Z7683 u52 52) u116 116),Z455⟩,⟨(R u94 Z1344 94),Z5393,(R u94 Z1344 94),(R u94 Z1344 94)⟩,⟨(R u108 Z2264 108),Z6536,(R u108 Z2264 108),(R u108 Z2264 108)⟩,⟨Z2946,(R Z7082 u85 85),Z2946,Z2946⟩⟩,⟨⟨(R u16 Z726 16),Z4060,(R (R Z7838 u52 52) u116 116),(R u16 Z726 16)⟩,⟨(R u94 Z1537 94),Z5690,(R u94 Z1537 94),(R u94 Z1537 94)⟩,⟨Z2406,(R Z6725 u68 68),Z2406,Z2406⟩,⟨(R Z3183 u30 30),(R Z7224 u85 85),(R Z3183 u30 30),(R Z3183 u30 30)⟩⟩,⟨⟨Z935,Z4444,Z935,Z935⟩,⟨Z1786,(R Z5984 u68 68),Z1786,Z1786⟩,⟨(R Z2590 u116 116),(R (R Z6840 u68 68) u104 104),(R Z2590 u116 116),(R Z2590 u116 116)⟩,⟨Z3298,(R Z7354 u104 104),Z3298,Z3298⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3574,(R Z7595 u85 85),(R u65 Z126 65)⟩,⟨Z1181,Z4921,Z1181,Z1181⟩,⟨(R Z2140 u44 44),Z6260,(R Z2140 u44 44),(R Z2140 u44 44)⟩,⟨Z2850,(R (R Z6978 u52 52) u116 116),Z2850,Z2850⟩⟩,⟨⟨(R Z510 u78 78),Z3789,Z7756,(R Z510 u78 78)⟩,⟨(R u91 Z1381 91),Z5453,(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨(R u37 Z2285 37),Z6584,(R u37 Z2285 37),(R u37 Z2285 37)⟩,⟨(R u121 Z2978 121),Z7132,(R u121 Z2978 121),(R u121 Z2978 121)⟩⟩,⟨⟨(R Z771 u80 80),Z4226,(R Z771 u80 80),(R Z771 u80 80)⟩,⟨(R u27 Z1570 27),Z5759,(R u27 Z1570 27),(R u27 Z1570 27)⟩,⟨Z2434,(R Z6747 u68 68),Z2434,Z2434⟩,⟨(R u94 Z3203 94),Z7255,(R u94 Z3203 94),(R u94 Z3203 94)⟩⟩,⟨⟨Z989,Z4528,Z989,Z989⟩,⟨(R u37 Z1880 37),(R Z6026 u68 68),(R u37 Z1880 37),(R u37 Z1880 37)⟩,⟨Z2646,(R (R Z6860 u68 68) u104 104),Z2646,Z2646⟩,⟨Z3315,Z7385,Z3315,Z3315⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3373,Z7509,(R u1 Z18 1)⟩,⟨Z1066,Z4592,Z1066,Z1066⟩,⟨(R u101 Z1938 101),Z6102,(R u101 Z1938 101),(R u101 Z1938 101)⟩,⟨Z2764,(R (R Z6897 u52 52) u116 116),Z2764,Z2764⟩⟩,⟨⟨(R (R Z270 u8 8) u38 38),Z3645,(R Z7624 u85 85),(R (R Z270 u8 8) u38 38)⟩,⟨Z1229,Z5219,Z1229,Z1229⟩,⟨Z2168,Z6380,Z2168,Z2168⟩,⟨Z2887,(R Z7013 u104 104),Z2887,Z2887⟩⟩,⟨⟨Z579,Z3840,Z7786,Z579⟩,⟨(R u27 Z1402 27),Z5487,(R u27 Z1402 27),(R u27 Z1402 27)⟩,⟨Z2341,(R (R Z6658 u52 52) u116 116),Z2341,Z2341⟩,⟨(R u108 Z3094 108),(R (R Z7167 u52 52) u116 116),(R u108 Z3094 108),(R u108 Z3094 108)⟩⟩,⟨⟨(R u65 Z859 65),Z4308,(R u65 Z859 65),(R u65 Z859 65)⟩,⟨(R u94 Z1643 94),Z5839,(R u94 Z1643 94),(R u94 Z1643 94)⟩,⟨(R u57 Z2497 57),(R Z6776 u68 68),(R u57 Z2497 57),(R u57 Z2497 57)⟩,⟨Z3264,Z7284,Z3264,Z3264⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3491,Z7538,(R u65 Z34 65)⟩,⟨(R u94 Z1132 94),Z4648,(R u94 Z1132 94),(R u94 Z1132 94)⟩,⟨(R u101 Z1996 101),Z6185,(R u101 Z1996 101),(R u101 Z1996 101)⟩,⟨Z2796,(R Z6924 u104 104),Z2796,Z2796⟩⟩,⟨⟨(R (R (R u72 (R Z404 u68 68) 72) u80 80) u104 104),Z3710,Z7659,(R (R (R u72 (R Z404 u68 68) 72) u80 80) u104 104)⟩,⟨(R u57 (R u27 Z1258 27) 57),Z5320,(R u57 (R u27 Z1258 27) 57),(R u57 (R u27 Z1258 27) 57)⟩,⟨(R u108 Z2252 108),(R (R (R Z6436 u52 52) u85 85) u116 116),(R u108 Z2252 108),(R u108 Z2252 108)⟩,⟨(R u57 Z2928 57),Z7039,(R u57 Z2928 57),(R u57 Z2928 57)⟩⟩,⟨⟨Z670,Z3878,(R Z7810 u104 104),Z670⟩,⟨(R Z1469 u30 30),Z5508,(R Z1469 u30 30),(R Z1469 u30 30)⟩,⟨Z2382,(R (R Z6697 u52 52) u116 116),Z2382,Z2382⟩,⟨(R u121 Z3142 121),Z7209,(R u121 Z3142 121),(R u121 Z3142 121)⟩⟩,⟨⟨Z916,Z4380,Z916,Z916⟩,⟨(R Z1734 u38 38),Z5930,(R Z1734 u38 38),(R Z1734 u38 38)⟩,⟨(R Z2562 u52 52),(R (R Z6812 u68 68) u85 85),(R Z2562 u52 52),(R Z2562 u52 52)⟩,⟨Z3280,(R Z7322 u85 85),Z3280,Z3280⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3545,(R (R Z7563 u52 52) u116 116),(R u65 Z70 65)⟩,⟨Z1157,Z4692,Z1157,Z1157⟩,⟨(R u121 Z2096 121),Z6222,(R u121 Z2096 121),(R u121 Z2096 121)⟩,⟨Z2824,(R Z6959 u85 85),Z2824,Z2824⟩⟩,⟨⟨Z469,Z3754,(R (R Z7737 u52 52) u116 116),Z469⟩,⟨Z1349,Z5407,Z1349,Z1349⟩,⟨(R u108 Z2268 108),(R (R Z6554 u52 52) u116 116),(R u108 Z2268 108),(R u108 Z2268 108)⟩,⟨(R u57 Z2950 57),Z7092,(R u57 Z2950 57),(R u57 Z2950 57)⟩⟩,⟨⟨(R u16 Z733 16),Z4080,(R (R Z7843 u52 52) u116 116),(R u16 Z733 16)⟩,⟨(R u94 (R Z1547 u78 78) 94),Z5734,(R u94 (R Z1547 u78 78) 94),(R u94 (R Z1547 u78 78) 94)⟩,⟨Z2414,(R Z6729 u68 68),Z2414,Z2414⟩,⟨(R u94 Z3188 94),(R Z7230 u104 104),(R u94 Z3188 94),(R u94 Z3188 94)⟩⟩,⟨⟨(R u27 Z945 27),Z4464,(R u27 Z945 27),(R u27 Z945 27)⟩,⟨Z1812,(R Z6005 u68 68),Z1812,Z1812⟩,⟨Z2594,(R Z6845 u68 68),Z2594,Z2594⟩,⟨Z3302,Z7359,Z3302,Z3302⟩⟩⟩,⟨⟨⟨(R Z139 u68 68),Z3579,(R Z7600 u85 85),(R Z139 u68 68)⟩,⟨Z1194,Z4939,Z1194,Z1194⟩,⟨(R u108 Z2144 108),Z6272,(R u108 Z2144 108),(R u108 Z2144 108)⟩,⟨Z2856,(R Z6993 u104 104),Z2856,Z2856⟩⟩,⟨⟨(R u27 Z522 27),Z3811,Z7760,(R u27 Z522 27)⟩,⟨(R u91 Z1385 91),Z5466,(R u91 Z1385 91),(R u91 Z1385 91)⟩,⟨(R u37 Z2294 37),Z6596,(R u37 Z2294 37),(R u37 Z2294 37)⟩,⟨(R u121 Z2982 121),Z7136,(R u121 Z2982 121),(R u121 Z2982 121)⟩⟩,⟨⟨(R Z775 u80 80),Z4252,(R Z775 u80 80),(R Z775 u80 80)⟩,⟨(R u91 Z1584 91),Z5770,(R u91 Z1584 91),(R u91 Z1584 91)⟩,⟨(R u16 Z2439 16),(R Z6752 u68 68),(R u16 Z2439 16),(R u16 Z2439 16)⟩,⟨Z3219,Z7260,Z3219,Z3219⟩⟩,⟨⟨Z1003,Z4540,Z1003,Z1003⟩,⟨(R u101 Z1890 101),Z6064,(R u101 Z1890 101),(R u101 Z1890 101)⟩,⟨(R u37 Z2710 37),(R Z6871 u68 68),(R u37 Z2710 37),(R u37 Z2710 37)⟩,⟨Z3321,(R (R Z7392 u52 52) u116 116),Z3321,Z3321⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3382,(R Z7523 u104 104),(R u65 Z22 65)⟩,⟨Z1096,Z4604,Z1096,Z1096⟩,⟨Z1958,Z6146,Z1958,Z1958⟩,⟨(R Z2774 u38 38),(R Z6904 u85 85),(R Z2774 u38 38),(R Z2774 u38 38)⟩⟩,⟨⟨Z300,Z3665,(R (R (R Z7629 u52 52) u85 85) u116 116),Z300⟩,⟨(R u72 Z1235 72),Z5261,(R u72 Z1235 72),(R u72 Z1235 72)⟩,⟨(R Z2194 u44 44),(R (R Z6388 u52 52) u116 116),(R Z2194 u44 44),(R Z2194 u44 44)⟩,⟨(R (R Z2906 u104 104) u116 116),(R (R Z7023 u52 52) u116 116),(R (R Z2906 u104 104) u116 116),(R (R Z2906 u104 104) u116 116)⟩⟩,⟨⟨(R u108 Z607 108),Z3859,Z7790,(R u108 Z607 108)⟩,⟨(R u91 Z1422 91),Z5492,(R u91 Z1422 91),(R u91 Z1422 91)⟩,⟨(R Z2350 u38 38),Z6665,(R Z2350 u38 38),(R Z2350 u38 38)⟩,⟨(R u57 Z3106 57),(R Z7175 u85 85),(R u57 Z3106 57),(R u57 Z3106 57)⟩⟩,⟨⟨Z883,Z4329,Z883,Z883⟩,⟨(R Z1657 u80 80),Z5848,(R Z1657 u80 80),(R Z1657 u80 80)⟩,⟨(R u121 Z2525 121),(R Z6796 u68 68),(R u121 Z2525 121),(R u121 Z2525 121)⟩,⟨Z3268,(R (R Z7289 u52 52) u116 116),Z3268,Z3268⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3509,(R Z7543 u104 104),(R u1 Z38 1)⟩,⟨(R u94 Z1136 94),Z4660,(R u94 Z1136 94),(R u94 Z1136 94)⟩,⟨(R u101 Z2000 101),Z6198,(R u101 Z2000 101),(R u101 Z2000 101)⟩,⟨Z2801,Z6930,Z2801,Z2801⟩⟩,⟨⟨(R u1 Z417 1),Z3716,(R Z7664 u104 104),(R u1 Z417 1)⟩,⟨(R u121 (R u91 Z1284 91) 121),Z5326,(R u121 (R u91 Z1284 91) 121),(R u121 (R u91 Z1284 91) 121)⟩,⟨(R u108 Z2256 108),Z6469,(R u108 Z2256 108),(R u108 Z2256 108)⟩,⟨(R u121 Z2934 121),(R (R Z7049 u52 52) u116 116),(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨(R u14 Z676 14),Z3882,(R Z7815 u104 104),(R u14 Z676 14)⟩,⟨(R u94 Z1483 94),Z5569,(R u94 Z1483 94),(R u94 Z1483 94)⟩,⟨Z2389,(R Z6714 u68 68),Z2389,Z2389⟩,⟨Z3158,Z7213,Z3158,Z3158⟩⟩,⟨⟨Z925,Z4404,Z925,Z925⟩,⟨Z1755,(R Z5956 u68 68),Z1755,Z1755⟩,⟨Z2574,(R (R Z6816 u68 68) u85 85),Z2574,Z2574⟩,⟨Z3284,(R Z7330 u85 85),Z3284,Z3284⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3551,(R (R (R Z7574 u52 52) u85 85) u116 116),(R u1 Z89 1)⟩,⟨Z1162,Z4708,Z1162,Z1162⟩,⟨(R u121 Z2109 121),Z6232,(R u121 Z2109 121),(R u121 Z2109 121)⟩,⟨Z2831,(R Z6965 u85 85),Z2831,Z2831⟩⟩,⟨⟨(R u14 Z478 14),Z3775,(R Z7742 u104 104),(R u14 Z478 14)⟩,⟨Z1357,Z5429,Z1357,Z1357⟩,⟨(R u108 Z2272 108),Z6560,(R u108 Z2272 108),(R u108 Z2272 108)⟩,⟨(R u57 Z2954 57),(R Z7102 u85 85),(R u57 Z2954 57),(R u57 Z2954 57)⟩⟩,⟨⟨Z744,Z4100,(R (R Z7849 u52 52) u116 116),Z744⟩,⟨(R u94 (R Z1551 u78 78) 94),Z5747,(R u94 (R Z1551 u78 78) 94),(R u94 (R Z1551 u78 78) 94)⟩,⟨Z2420,(R (R Z6735 u68 68) u85 85),Z2420,Z2420⟩,⟨Z3195,Z7236,Z3195,Z3195⟩⟩,⟨⟨(R u91 Z970 91),Z4500,(R u91 Z970 91),(R u91 Z970 91)⟩,⟨Z1817,(R (R (R Z6013 u52 52) u68 68) u116 116),Z1817,Z1817⟩,⟨(R Z2618 u52 52),(R Z6850 u68 68),(R Z2618 u52 52),(R Z2618 u52 52)⟩,⟨Z3307,Z7367,Z3307,Z3307⟩⟩⟩,⟨⟨⟨(R Z163 u8 8),Z3596,(R (R Z7606 u85 85) u104 104),(R Z163 u8 8)⟩,⟨(R Z1200 u85 85),Z4959,(R Z1200 u85 85),(R Z1200 u85 85)⟩,⟨Z2150,(R (R Z6279 u52 52) u116 116),Z2150,Z2150⟩,⟨Z2861,Z6998,Z2861,Z2861⟩⟩,⟨⟨(R u91 Z541 91),Z3818,(R (R Z7765 u52 52) u116 116),(R u91 Z541 91)⟩,⟨(R u91 Z1390 91),Z5472,(R u91 Z1390 91),(R u91 Z1390 91)⟩,⟨(R u101 Z2307 101),(R Z6607 u104 104),(R u101 Z2307 101),(R u101 Z2307 101)⟩,⟨(R u57 (R u27 Z3014 27) 57),Z7144,(R u57 (R u27 Z3014 27) 57),(R u57 (R u27 Z3014 27) 57)⟩⟩,⟨⟨(R u16 Z783 16),Z4272,(R u16 Z783 16),(R u16 Z783 16)⟩,⟨(R u91 Z1591 91),Z5777,(R u91 Z1591 91),(R u91 Z1591 91)⟩,⟨Z2449,(R Z6759 u68 68),Z2449,Z2449⟩,⟨Z3233,Z7264,Z3233,Z3233⟩⟩,⟨⟨(R Z1014 u52 52),Z4552,(R Z1014 u52 52),(R Z1014 u52 52)⟩,⟨(R u101 Z1894 101),(R Z6072 u104 104),(R u101 Z1894 101),(R u101 Z1894 101)⟩,⟨(R u37 Z2719 37),(R Z6875 u68 68),(R u37 Z2719 37),(R u37 Z2719 37)⟩,⟨Z3327,(R Z7489 u85 85),Z3327,Z3327⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3343,(R (R (R Z7497 u52 52) u85 85) u116 116),(R u1 Z6 1)⟩,⟨(R (R Z1038 u68 68) u116 116),Z4572,(R (R Z1038 u68 68) u116 116),(R (R Z1038 u68 68) u116 116)⟩,⟨(R u101 Z1899 101),(R (R Z6087 u52 52) u116 116),(R u101 Z1899 101),(R u101 Z1899 101)⟩,⟨(R u101 Z2738 101),(R (R (R Z6880 u52 52) u68 68) u116 116),(R u101 Z2738 101),(R u101 Z2738 101)⟩⟩,⟨⟨(R u37 (R u1 Z207 1) 37),Z3632,(R (R Z7611 u85 85) u104 104),(R u37 (R u1 Z207 1) 37)⟩,⟨Z1212,Z5041,Z1212,Z1212⟩,⟨(R u108 Z2157 108),Z6289,(R u108 Z2157 108),(R u108 Z2157 108)⟩,⟨Z2869,Z7004,Z2869,Z2869⟩⟩,⟨⟨(R u91 Z555 91),Z3828,(R Z7773 u104 104),(R u91 Z555 91)⟩,⟨(R u27 Z1395 27),Z5478,(R u27 Z1395 27),(R u27 Z1395 27)⟩,⟨(R u101 Z2317 101),(R Z6618 u104 104),(R u101 Z2317 101),(R u101 Z2317 101)⟩,⟨(R u121 (R u91 Z3041 91) 121),(R (R Z7159 u52 52) u116 116),(R u121 (R u91 Z3041 91) 121),(R u121 (R u91 Z3041 91) 121)⟩⟩,⟨⟨(R u16 (R u14 Z793 14) 16),Z4288,(R u16 (R u14 Z793 14) 16),(R u16 (R u14 Z793 14) 16)⟩,⟨Z1606,Z5796,Z1606,Z1606⟩,⟨Z2464,(R (R Z6766 u68 68) u85 85),Z2464,Z2464⟩,⟨Z3251,(R Z7270 u104 104),Z3251,Z3251⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3390,Z7530,(R u65 Z27 65)⟩,⟨Z1105,Z4620,Z1105,Z1105⟩,⟨(R u37 Z1969 37),Z6157,(R u37 Z1969 37),(R u37 Z1969 37)⟩,⟨Z2781,Z6912,Z2781,Z2781⟩⟩,⟨⟨(R u72 Z334 72),Z3690,(R (R Z7648 u52 52) u116 116),(R u72 Z334 72)⟩,⟨(R u72 Z1243 72),Z5305,(R u72 Z1243 72),(R u72 Z1243 72)⟩,⟨(R u108 Z2203 108),(R (R Z6417 u85 85) u104 104),(R u108 Z2203 108),(R u108 Z2203 108)⟩,⟨(R u57 Z2915 57),Z7028,(R u57 Z2915 57),(R u57 Z2915 57)⟩⟩,⟨⟨(R u14 Z628 14),Z3864,Z7795,(R u14 Z628 14)⟩,⟨(R u91 Z1427 91),Z5500,(R u91 Z1427 91),(R u91 Z1427 91)⟩,⟨Z2369,(R (R Z6673 u52 52) u116 116),Z2369,Z2369⟩,⟨(R u57 Z3117 57),Z7182,(R u57 Z3117 57),(R u57 Z3117 57)⟩⟩,⟨⟨Z898,Z4355,Z898,Z898⟩,⟨(R u101 (R u65 Z1692 65) 101),Z5869,(R u101 (R u65 Z1692 65) 101),(R u101 (R u65 Z1692 65) 101)⟩,⟨Z2547,(R (R (R Z6802 u52 52) u68 68) u116 116),Z2547,Z2547⟩,⟨Z3273,Z7311,Z3273,Z3273⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3521,Z7554,(R u1 Z43 1)⟩,⟨(R u94 Z1141 94),Z4669,(R u94 Z1141 94),(R u94 Z1141 94)⟩,⟨(R (R Z2037 u8 8) u38 38),Z6210,(R (R Z2037 u8 8) u38 38),(R (R Z2037 u8 8) u38 38)⟩,⟨Z2806,Z6950,Z2806,Z2806⟩⟩,⟨⟨(R u65 Z443 65),Z3724,(R (R Z7678 u52 52) u116 116),(R u65 Z443 65)⟩,⟨(R Z1329 u30 30),Z5383,(R Z1329 u30 30),(R Z1329 u30 30)⟩,⟨(R u108 Z2261 108),(R (R Z6480 u52 52) u116 116),(R u108 Z2261 108),(R u108 Z2261 108)⟩,⟨(R u121 Z2941 121),Z7058,(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩,⟨⟨(R u16 (R u14 Z686 14) 16),Z3934,Z7835,(R u16 (R u14 Z686 14) 16)⟩,⟨(R u94 Z1531 94),Z5668,(R u94 Z1531 94),(R u94 Z1531 94)⟩,⟨Z2401,(R Z6721 u68 68),Z2401,Z2401⟩,⟨(R Z3180 u30 30),(R Z7221 u85 85),(R Z3180 u30 30),(R Z3180 u30 30)⟩⟩,⟨⟨Z932,Z4428,Z932,Z932⟩,⟨Z1763,(R Z5974 u68 68),Z1763,Z1763⟩,⟨Z2587,(R (R (R Z6825 u52 52) u68 68) u116 116),Z2587,Z2587⟩,⟨Z3294,(R (R Z7339 u52 52) u116 116),Z3294,Z3294⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3569,(R Z7592 u85 85),(R u1 Z103 1)⟩,⟨Z1170,Z4724,Z1170,Z1170⟩,⟨Z2134,Z6254,Z2134,Z2134⟩,⟨Z2841,Z6973,Z2841,Z2841⟩⟩,⟨⟨(R Z507 u78 78),Z3784,(R Z7747 u104 104),(R Z507 u78 78)⟩,⟨(R u91 Z1378 91),Z5450,(R u91 Z1378 91),(R u91 Z1378 91)⟩,⟨(R u37 Z2278 37),Z6577,(R u37 Z2278 37),(R u37 Z2278 37)⟩,⟨(R u121 Z2975 121),Z7115,(R u121 Z2975 121),(R u121 Z2975 121)⟩⟩,⟨⟨Z766,Z4212,Z766,Z766⟩,⟨(R u27 Z1564 27),Z5752,(R u27 Z1564 27),(R u27 Z1564 27)⟩,⟨Z2431,(R (R (R Z6744 u52 52) u68 68) u116 116),Z2431,Z2431⟩,⟨(R u94 Z3200 94),Z7252,(R u94 Z3200 94),(R u94 Z3200 94)⟩⟩,⟨⟨(R u91 Z980 91),Z4520,(R u91 Z980 91),(R u91 Z980 91)⟩,⟨Z1831,(R Z6020 u68 68),Z1831,Z1831⟩,⟨(R Z2641 u116 116),(R (R Z6857 u68 68) u104 104),(R Z2641 u116 116),(R Z2641 u116 116)⟩,⟨Z3312,(R Z7375 u104 104),Z3312,Z3312⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3353,(R Z7504 u104 104),(R u1 Z11 1)⟩,⟨Z1044,Z4585,Z1044,Z1044⟩,⟨(R u101 Z1904 101),Z6093,(R u101 Z1904 101),(R u101 Z1904 101)⟩,⟨Z2754,Z6887,Z2754,Z2754⟩⟩,⟨⟨(R u101 (R u65 Z233 65) 101),Z3641,(R Z7621 u85 85),(R u101 (R u65 Z233 65) 101)⟩,⟨(R Z1224 u8 8),Z5214,(R Z1224 u8 8),(R Z1224 u8 8)⟩,⟨Z2161,(R Z6369 u104 104),Z2161,Z2161⟩,⟨Z2879,(R Z7010 u104 104),Z2879,Z2879⟩⟩,⟨⟨Z565,Z3835,(R (R Z7783 u52 52) u116 116),Z565⟩,⟨(R u27 Z1399 27),Z5482,(R u27 Z1399 27),(R u27 Z1399 27)⟩,⟨Z2329,Z6653,Z2329,Z2329⟩,⟨(R (R Z3076 u44 44) u52 52),Z7164,(R (R Z3076 u44 44) u52 52),(R (R Z3076 u44 44) u52 52)⟩⟩,⟨⟨(R u1 Z836 1),Z4299,(R u1 Z836 1),(R u1 Z836 1)⟩,⟨(R u94 Z1634 94),Z5814,(R u94 Z1634 94),(R u94 Z1634 94)⟩,⟨Z2488,(R Z6773 u68 68),Z2488,Z2488⟩,⟨Z3260,Z7281,Z3260,Z3260⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3472,(R (R Z7535 u52 52) u116 116),(R u65 Z31 65)⟩,⟨Z1114,Z4640,Z1114,Z1114⟩,⟨(R u37 Z1973 37),(R Z6181 u85 85),(R u37 Z1973 37),(R u37 Z1973 37)⟩,⟨Z2792,(R Z6919 u85 85),Z2792,Z2792⟩⟩,⟨⟨(R (R (R u72 (R Z401 u68 68) 72) u80 80) u104 104),Z3696,Z7655,(R (R (R u72 (R Z401 u68 68) 72) u80 80) u104 104)⟩,⟨(R u72 Z1247 72),Z5315,(R u72 Z1247 72),(R u72 Z1247 72)⟩,⟨Z2222,(R Z6428 u85 85),Z2222,Z2222⟩,⟨(R u57 Z2925 57),(R (R Z7032 u52 52) u116 116),(R u57 Z2925 57),(R u57 Z2925 57)⟩⟩,⟨⟨(R Z666 u78 78),Z3874,(R Z7806 u104 104),(R Z666 u78 78)⟩,⟨Z1446,Z5505,Z1446,Z1446⟩,⟨(R Z2379 u78 78),(R (R Z6693 u52 52) u116 116),(R Z2379 u78 78),(R Z2379 u78 78)⟩,⟨(R u121 Z3136 121),Z7205,(R u121 Z3136 121),(R u121 Z3136 121)⟩⟩,⟨⟨Z908,Z4364,Z908,Z908⟩,⟨Z1712,(R Z5874 u68 68),Z1712,Z1712⟩,⟨Z2559,(R (R Z6808 u68 68) u85 85),Z2559,Z2559⟩,⟨Z3277,(R (R Z7316 u52 52) u116 116),Z3277,Z3277⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3531,Z7559,(R u65 Z67 65)⟩,⟨Z1151,Z4680,Z1151,Z1151⟩,⟨(R u57 Z2080 57),(R (R Z6219 u52 52) u116 116),(R u57 Z2080 57),(R u57 Z2080 57)⟩,⟨Z2813,(R (R Z6955 u52 52) u116 116),Z2813,Z2813⟩⟩,⟨⟨Z459,Z3743,(R (R Z7684 u52 52) u116 116),Z459⟩,⟨(R u94 Z1345 94),Z5399,(R u94 Z1345 94),(R u94 Z1345 94)⟩,⟨(R u108 Z2265 108),Z6546,(R u108 Z2265 108),(R u108 Z2265 108)⟩,⟨(R u57 Z2947 57),Z7089,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u16 Z728 16),Z4063,(R (R Z7839 u52 52) u116 116),(R u16 Z728 16)⟩,⟨(R u94 Z1539 94),Z5703,(R u94 Z1539 94),(R u94 Z1539 94)⟩,⟨Z2407,(R Z6726 u68 68),Z2407,Z2407⟩,⟨(R Z3184 u30 30),(R Z7225 u85 85),(R Z3184 u30 30),(R Z3184 u30 30)⟩⟩,⟨⟨Z936,Z4448,Z936,Z936⟩,⟨Z1787,(R Z5990 u68 68),Z1787,Z1787⟩,⟨(R Z2591 u116 116),(R Z6842 u68 68),(R Z2591 u116 116),(R Z2591 u116 116)⟩,⟨Z3299,Z7356,Z3299,Z3299⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3575,(R Z7596 u85 85),(R u65 Z127 65)⟩,⟨Z1182,Z4926,Z1182,Z1182⟩,⟨(R Z2141 u44 44),(R Z6261 u104 104),(R Z2141 u44 44),(R Z2141 u44 44)⟩,⟨Z2853,Z6979,Z2853,Z2853⟩⟩,⟨⟨(R Z511 u78 78),Z3791,Z7757,(R Z511 u78 78)⟩,⟨(R u91 Z1382 91),Z5454,(R u91 Z1382 91),(R u91 Z1382 91)⟩,⟨(R u37 Z2287 37),(R (R Z6585 u52 52) u116 116),(R u37 Z2287 37),(R u37 Z2287 37)⟩,⟨(R u121 Z2979 121),(R (R Z7133 u52 52) u116 116),(R u121 Z2979 121),(R u121 Z2979 121)⟩⟩,⟨⟨(R Z772 u80 80),Z4227,(R Z772 u80 80),(R Z772 u80 80)⟩,⟨(R u27 Z1571 27),Z5760,(R u27 Z1571 27),(R u27 Z1571 27)⟩,⟨Z2435,(R Z6748 u68 68),Z2435,Z2435⟩,⟨(R u94 Z3204 94),Z7256,(R u94 Z3204 94),(R u94 Z3204 94)⟩⟩,⟨⟨Z992,Z4532,Z992,Z992⟩,⟨(R u37 Z1885 37),(R Z6028 u68 68),(R u37 Z1885 37),(R u37 Z1885 37)⟩,⟨Z2700,(R (R Z6861 u68 68) u104 104),Z2700,Z2700⟩,⟨Z3316,Z7386,Z3316,Z3316⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3375,Z7510,(R u65 Z19 65)⟩,⟨Z1067,Z4594,Z1067,Z1067⟩,⟨(R u101 Z1939 101),Z6106,(R u101 Z1939 101),(R u101 Z1939 101)⟩,⟨Z2766,Z6899,Z2766,Z2766⟩⟩,⟨⟨(R u72 Z285 72),Z3651,(R Z7626 u85 85),(R u72 Z285 72)⟩,⟨(R u72 Z1230 72),Z5220,(R u72 Z1230 72),(R u72 Z1230 72)⟩,⟨Z2170,(R (R Z6385 u52 52) u116 116),Z2170,Z2170⟩,⟨Z2889,(R Z7014 u104 104),Z2889,Z2889⟩⟩,⟨⟨(R u16 Z582 16),Z3841,(R (R Z7787 u52 52) u116 116),(R u16 Z582 16)⟩,⟨(R u27 Z1403 27),Z5488,(R u27 Z1403 27),(R u27 Z1403 27)⟩,⟨(R u14 Z2342 14),(R (R Z6659 u52 52) u116 116),(R u14 Z2342 14),(R u14 Z2342 14)⟩,⟨(R u108 Z3097 108),(R (R Z7168 u52 52) u116 116),(R u108 Z3097 108),(R u108 Z3097 108)⟩⟩,⟨⟨(R u65 Z866 65),Z4312,(R u65 Z866 65),(R u65 Z866 65)⟩,⟨(R u94 Z1645 94),Z5841,(R u94 Z1645 94),(R u94 Z1645 94)⟩,⟨(R u121 Z2516 121),(R Z6777 u68 68),(R u121 Z2516 121),(R u121 Z2516 121)⟩,⟨Z3265,Z7285,Z3265,Z3265⟩⟩⟩,⟨⟨⟨Z35,Z3495,(R Z7540 u104 104),Z35⟩,⟨Z1133,Z4652,Z1133,Z1133⟩,⟨(R u101 Z1997 101),Z6187,(R u101 Z1997 101),(R u101 Z1997 101)⟩,⟨Z2797,Z6926,Z2797,Z2797⟩⟩,⟨⟨(R (R (R u72 (R Z405 u68 68) 72) u80 80) u104 104),Z3712,(R Z7661 u104 104),(R (R (R u72 (R Z405 u68 68) 72) u80 80) u104 104)⟩,⟨(R u57 (R u27 Z1267 27) 57),Z5321,(R u57 (R u27 Z1267 27) 57),(R u57 (R u27 Z1267 27) 57)⟩,⟨(R u108 Z2253 108),(R Z6441 u85 85),(R u108 Z2253 108),(R u108 Z2253 108)⟩,⟨(R u57 Z2929 57),(R Z7040 u85 85),(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨(R u16 (R u14 Z672 14) 16),Z3879,(R (R (R Z7812 u52 52) u104 104) u116 116),(R u16 (R u14 Z672 14) 16)⟩,⟨(R Z1470 u30 30),Z5544,(R Z1470 u30 30),(R Z1470 u30 30)⟩,⟨Z2383,(R (R Z6700 u52 52) u116 116),Z2383,Z2383⟩,⟨(R u121 Z3143 121),Z7210,(R u121 Z3143 121),(R u121 Z3143 121)⟩⟩,⟨⟨Z918,Z4384,Z918,Z918⟩,⟨(R Z1735 u38 38),(R (R Z5938 u52 52) u116 116),(R Z1735 u38 38),(R Z1735 u38 38)⟩,⟨(R Z2563 u52 52),(R (R Z6813 u68 68) u85 85),(R Z2563 u52 52),(R Z2563 u52 52)⟩,⟨Z3281,(R (R Z7324 u85 85) u104 104),Z3281,Z3281⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3546,Z7565,(R u65 Z71 65)⟩,⟨Z1158,Z4696,Z1158,Z1158⟩,⟨(R u121 Z2100 121),Z6223,(R u121 Z2100 121),(R u121 Z2100 121)⟩,⟨Z2827,(R Z6961 u85 85),Z2827,Z2827⟩⟩,⟨⟨(R u14 Z471 14),Z3756,Z7738,(R u14 Z471 14)⟩,⟨(R u94 Z1350 94),Z5422,(R u94 Z1350 94),(R u94 Z1350 94)⟩,⟨(R u108 Z2269 108),(R (R Z6555 u52 52) u116 116),(R u108 Z2269 108),(R u108 Z2269 108)⟩,⟨(R u57 Z2951 57),(R Z7097 u85 85),(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨(R u16 Z734 16),Z4084,(R (R Z7844 u52 52) u116 116),(R u16 Z734 16)⟩,⟨(R u94 Z1548 94),Z5735,(R u94 Z1548 94),(R u94 Z1548 94)⟩,⟨Z2415,(R Z6731 u68 68),Z2415,Z2415⟩,⟨Z3192,Z7232,Z3192,Z3192⟩⟩,⟨⟨(R u27 Z954 27),Z4468,(R u27 Z954 27),(R u27 Z954 27)⟩,⟨Z1813,(R Z6006 u68 68),Z1813,Z1813⟩,⟨Z2606,(R Z6846 u68 68),Z2606,Z2606⟩,⟨Z3303,Z7360,Z3303,Z3303⟩⟩⟩,⟨⟨⟨Z149,Z3589,(R (R (R Z7601 u52 52) u85 85) u116 116),Z149⟩,⟨(R Z1195 u85 85),Z4940,(R Z1195 u85 85),(R Z1195 u85 85)⟩,⟨(R u108 Z2145 108),Z6273,(R u108 Z2145 108),(R u108 Z2145 108)⟩,⟨Z2857,Z6995,Z2857,Z2857⟩⟩,⟨⟨(R u27 Z528 27),Z3813,Z7761,(R u27 Z528 27)⟩,⟨(R u91 Z1387 91),Z5467,(R u91 Z1387 91),(R u91 Z1387 91)⟩,⟨(R u37 Z2296 37),Z6598,(R u37 Z2296 37),(R u37 Z2296 37)⟩,⟨Z2998,Z7140,Z2998,Z2998⟩⟩,⟨⟨(R u16 (R u14 Z778 14) 16),Z4256,(R u16 (R u14 Z778 14) 16),(R u16 (R u14 Z778 14) 16)⟩,⟨(R u91 Z1585 91),Z5771,(R u91 Z1585 91),(R u91 Z1585 91)⟩,⟨Z2443,(R Z6755 u68 68),Z2443,Z2443⟩,⟨Z3225,(R (R Z7261 u52 52) u116 116),Z3225,Z3225⟩⟩,⟨⟨Z1006,Z4542,Z1006,Z1006⟩,⟨(R u101 Z1891 101),Z6065,(R u101 Z1891 101),(R u101 Z1891 101)⟩,⟨(R u37 Z2712 37),(R Z6872 u68 68),(R u37 Z2712 37),(R u37 Z2712 37)⟩,⟨Z3322,(R (R Z7393 u52 52) u116 116),Z3322,Z3322⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3384,Z7525,(R u65 Z23 65)⟩,⟨Z1098,Z4608,Z1098,Z1098⟩,⟨(R u37 Z1959 37),Z6149,(R u37 Z1959 37),(R u37 Z1959 37)⟩,⟨(R Z2776 u38 38),Z6907,(R Z2776 u38 38),(R Z2776 u38 38)⟩⟩,⟨⟨(R Z322 u8 8),Z3666,Z7643,(R Z322 u8 8)⟩,⟨Z1236,Z5273,Z1236,Z1236⟩,⟨(R Z2195 u44 44),Z6390,(R Z2195 u44 44),(R Z2195 u44 44)⟩,⟨(R (R Z2908 u104 104) u116 116),Z7024,(R (R Z2908 u104 104) u116 116),(R (R Z2908 u104 104) u116 116)⟩⟩,⟨⟨(R (R Z612 u68 68) u80 80),Z3860,(R (R Z7791 u52 52) u116 116),(R (R Z612 u68 68) u80 80)⟩,⟨(R u91 Z1423 91),Z5493,(R u91 Z1423 91),(R u91 Z1423 91)⟩,⟨Z2356,Z6667,Z2356,Z2356⟩,⟨(R u57 Z3110 57),Z7176,(R u57 Z3110 57),(R u57 Z3110 57)⟩⟩,⟨⟨Z887,Z4332,Z887,Z887⟩,⟨Z1659,Z5849,Z1659,Z1659⟩,⟨(R u121 Z2529 121),(R Z6797 u68 68),(R u121 Z2529 121),(R u121 Z2529 121)⟩,⟨Z3269,Z7290,Z3269,Z3269⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3510,(R Z7544 u104 104),(R u1 Z39 1)⟩,⟨Z1137,Z4662,Z1137,Z1137⟩,⟨(R Z2032 u38 38),Z6200,(R Z2032 u38 38),(R Z2032 u38 38)⟩,⟨Z2802,Z6931,Z2802,Z2802⟩⟩,⟨⟨Z429,Z3718,Z7673,Z429⟩,⟨(R u121 (R u91 Z1293 91) 121),Z5367,(R u121 (R u91 Z1293 91) 121),(R u121 (R u91 Z1293 91) 121)⟩,⟨(R u108 Z2257 108),Z6471,(R u108 Z2257 108),(R u108 Z2257 108)⟩,⟨(R u121 Z2935 121),Z7050,(R u121 Z2935 121),(R u121 Z2935 121)⟩⟩,⟨⟨(R u14 Z678 14),Z3883,(R Z7816 u104 104),(R u14 Z678 14)⟩,⟨(R Z1499 u85 85),Z5571,(R Z1499 u85 85),(R Z1499 u85 85)⟩,⟨Z2392,(R Z6715 u68 68),Z2392,Z2392⟩,⟨Z3160,(R Z7215 u85 85),Z3160,Z3160⟩⟩,⟨⟨Z927,Z4408,Z927,Z927⟩,⟨Z1759,(R Z5958 u68 68),Z1759,Z1759⟩,⟨Z2577,(R (R Z6817 u68 68) u85 85),Z2577,Z2577⟩,⟨Z3288,Z7333,Z3288,Z3288⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3563,(R Z7575 u85 85),(R u1 Z90 1)⟩,⟨Z1163,Z4710,Z1163,Z1163⟩,⟨Z2112,(R Z6241 u85 85),Z2112,Z2112⟩,⟨Z2832,(R (R (R Z6967 u52 52) u85 85) u116 116),Z2832,Z2832⟩⟩,⟨⟨Z488,Z3776,(R Z7743 u104 104),Z488⟩,⟨(R u27 Z1367 27),Z5433,(R u27 Z1367 27),(R u27 Z1367 27)⟩,⟨(R u108 Z2273 108),Z6564,(R u108 Z2273 108),(R u108 Z2273 108)⟩,⟨(R u57 Z2955 57),(R (R (R Z7103 u52 52) u85 85) u116 116),(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩,⟨⟨Z761,Z4108,(R (R Z7850 u52 52) u116 116),Z761⟩,⟨(R u94 (R Z1552 u78 78) 94),Z5748,(R u94 (R Z1552 u78 78) 94),(R u94 (R Z1552 u78 78) 94)⟩,⟨Z2424,(R Z6736 u68 68),Z2424,Z2424⟩,⟨Z3196,Z7237,Z3196,Z3196⟩⟩,⟨⟨(R u91 Z971 91),Z4504,(R u91 Z971 91),(R u91 Z971 91)⟩,⟨Z1818,(R (R (R Z6014 u52 52) u68 68) u116 116),Z1818,Z1818⟩,⟨(R Z2619 u52 52),(R Z6851 u68 68),(R Z2619 u52 52),(R Z2619 u52 52)⟩,⟨Z3308,Z7369,Z3308,Z3308⟩⟩⟩,⟨⟨⟨(R Z164 u8 8),Z3613,(R (R Z7607 u85 85) u104 104),(R Z164 u8 8)⟩,⟨Z1201,Z4962,Z1201,Z1201⟩,⟨Z2152,(R (R Z6280 u52 52) u116 116),Z2152,Z2152⟩,⟨Z2862,Z6999,Z2862,Z2862⟩⟩,⟨⟨(R u91 Z544 91),Z3820,Z7766,(R u91 Z544 91)⟩,⟨(R u91 Z1391 91),Z5473,(R u91 Z1391 91),(R u91 Z1391 91)⟩,⟨(R u101 Z2310 101),(R (R (R Z6613 u52 52) u104 104) u116 116),(R u101 Z2310 101),(R u101 Z2310 101)⟩,⟨(R u57 (R u27 Z3015 27) 57),(R Z7146 u104 104),(R u57 (R u27 Z3015 27) 57),(R u57 (R u27 Z3015 27) 57)⟩⟩,⟨⟨(R u16 Z784 16),Z4273,(R u16 Z784 16),(R u16 Z784 16)⟩,⟨(R u91 Z1592 91),Z5778,(R u91 Z1592 91),(R u91 Z1592 91)⟩,⟨(R u16 Z2450 16),(R (R (R Z6760 u52 52) u68 68) u116 116),(R u16 Z2450 16),(R u16 Z2450 16)⟩,⟨Z3234,(R Z7266 u104 104),Z3234,Z3234⟩⟩,⟨⟨Z1016,Z4556,Z1016,Z1016⟩,⟨(R u101 Z1895 101),Z6080,(R u101 Z1895 101),(R u101 Z1895 101)⟩,⟨(R u37 Z2720 37),(R Z6876 u68 68),(R u37 Z2720 37),(R u37 Z2720 37)⟩,⟨Z3337,(R Z7491 u85 85),Z3337,Z3337⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p36919 ok36919)
