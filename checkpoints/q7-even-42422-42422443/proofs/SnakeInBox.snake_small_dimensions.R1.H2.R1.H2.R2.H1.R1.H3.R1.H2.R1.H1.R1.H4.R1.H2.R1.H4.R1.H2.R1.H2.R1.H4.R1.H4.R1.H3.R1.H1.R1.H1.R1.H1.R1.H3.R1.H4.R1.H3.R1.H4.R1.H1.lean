import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H3_R1_H4_R1_H3_R1_H4_R1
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
private def s22474 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 136354877866086) (lf 57349) (lf 57349)) (node (lf 8560118009301034123428) (lf 963886881912307796) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 6376054855) (lf 127553684439066) (lf 6376054855) (lf 6376054855)) (lf 70927023808577)) (node (node (lf 1206988891270258692) (lf 8486276978811053899804) (lf 1206988891270258692) (lf 1206988891270258692)) (node (lf 132503030833321) (lf 98416625664012) (lf 132503030833321) (lf 132503030833321)) (node (lf 141302345490593) (lf 1071965570347876420) (lf 141302345490593) (lf 141302345490593)) (lf 3244331)) (node (node (lf 18143888236557) (lf 9150359772062875484200) (lf 18143888236557) (lf 18143888236557)) (node (lf 35738222026805) (lf 1112519963132674118) (lf 35738222026805) (lf 35738222026805)) (lf 909419) (lf 3473779)) (node (node (lf 1008911880453062808) (lf 9371900847131911159852) (lf 1008911880453062808) (lf 1008911880453062808)) (node (lf 106115557171361) (lf 11006148620) (lf 106115557171361) (lf 106115557171361)) (lf 16980549813) (lf 95669054717996))) (node (node (node (lf 872488965) (lf 9150359763266782461976) (lf 872488965) (lf 872488965)) (node (lf 3020201997) (lf 1135043458961997944) (lf 3020201997) (lf 3020201997)) (node (lf 6510256153) (lf 1044923081460056096) (lf 6510256153) (lf 6510256153)) (lf 141304359002353)) (node (node (lf 10537345171) (lf 9371783744745506291740) (lf 10537345171) (lf 10537345171)) (node (lf 11363716799950966136882) (lf 1112516660839645198) (lf 11363716799950966136882) (lf 11363716799950966136882)) (node (lf 134155989721252) (lf 140750776959046) (lf 134155989721252) (lf 134155989721252)) (lf 3350935)) (node (node (lf 18144022454287) (lf 7896161319033439420456) (lf 18144022454287) (lf 18144022454287)) (node (lf 106115557187765) (lf 999873890375270408) (lf 106115557187765) (lf 106115557187765)) (lf 131957436235950) (lf 3383707)) (node (node (lf 125905692565667) (lf 9298276000423524368428) (lf 125905692565667) (lf 125905692565667)) (node (lf 680003) (lf 130849266237452) (lf 680003) (lf 680003)) (lf 8121032761) (lf 125356003328046))) (node (node (node (lf 10134560903) (lf 8855446045267516456984) (lf 10134560903) (lf 10134560903)) (node (lf 97318524477583) (lf 9150593984532266614870) (lf 97318524477583) (lf 97318524477583)) (node (lf 1567320846489042972) (lf 103365099356196) (lf 1567320846489042972) (lf 1567320846489042972)) (lf 3318163)) (node (node (lf 5838725143) (lf 8412724189696705167388) (lf 5838725143) (lf 5838725143)) (node (lf 1564839) (lf 98417028661280) (lf 1564839) (lf 1564839)) (lf 66527500755045) (lf 3244363)) (node (node (lf 122608365609119) (lf 9150611973642008690728) (lf 122608365609119) (lf 122608365609119)) (node (lf 9298023808194401697964) (lf 103363220307976) (lf 9298023808194401697964) (lf 9298023808194401697964)) (lf 141303419314353) (lf 102265050841116)) (node (node (lf 11745435815) (lf 9298023806540972556346) (lf 11745435815) (lf 11745435815)) (node (lf 15638012103) (lf 90169483231246) (lf 15638012103) (lf 15638012103)) (lf 17114816699) (lf 136352327729216))) (node (node (node (lf 92919001325703) (lf 6862945485923151052828) (lf 92919001325703) (lf 92919001325703)) (node (lf 35737416622121) (lf 9298194966416557129828) (lf 35737416622121) (lf 35737416622121)) (node (lf 123160269340830) (lf 108863462883376) (lf 123160269340830) (lf 123160269340830)) (lf 3293455)) (node (node (lf 12416458905) (lf 9372080982320913285148) (lf 12416458905) (lf 12416458905)) (node (lf 12953526425) (lf 1112516663926652988) (lf 12953526425) (lf 12953526425)) (lf 136904835915977) (lf 3342687)) (node (node (lf 10625756967207516225564) (lf 7822257251347178405932) (lf 10625756967207516225564) (lf 10625756967207516225564)) (node (lf 17114325179) (lf 84666958954508) (lf 17114325179) (lf 17114325179)) (lf 2056371) (lf 117658348077086)) (node (node (lf 97318121824421) (lf 9372080998813587701818) (lf 97318121824421) (lf 97318121824421)) (node (lf 1843401) (lf 792718201376342042) (lf 1843401) (lf 1843401)) (lf 141304358985951) (lf 139652204838996)))) (node (node (node (node (lf 286727) (lf 139654083887216) (lf 286727) (lf 286727)) (node (lf 8560118009301034107016) (lf 1080981571735781462) (lf 8560118009301034107016) (lf 8560118009301034107016)) (node (lf 1108007568553951430) (lf 8560027928508030550048) (lf 1108007568553951430) (lf 1108007568553951430)) (lf 70926889590897)) (node (node (lf 1216014783430647814) (lf 9371720694350722990108) (lf 1216014783430647814) (lf 1216014783430647814)) (node (lf 1080961229026328744) (lf 135802302988300) (lf 1080961229026328744) (lf 1080961229026328744)) (node (lf 7181492323) (lf 1071978764487606340) (lf 7181492323) (lf 7181492323)) (lf 3211569)) (node (node (lf 1946378253) (lf 900822191330246696) (lf 1946378253) (lf 1946378253)) (node (lf 33539064504365) (lf 14899634270) (lf 33539064504365) (lf 33539064504365)) (lf 69826572574767) (lf 3408249)) (node (node (lf 15235063971) (lf 8486511174787770613804) (lf 15235063971) (lf 15235063971)) (node (lf 106115288670369) (lf 891809487940616204) (lf 106115288670369) (lf 106115288670369)) (lf 9298276040562678857908) (lf 13423181868))) (node (node (node (lf 4630618117) (lf 1008916277895102488) (lf 4630618117) (lf 4630618117)) (node (lf 33538393350157) (lf 9150593983432754987092) (lf 33538393350157) (lf 33538393350157)) (node (lf 1549291054145634328) (lf 8560181050895361425440) (lf 1549291054145634328) (lf 1549291054145634328)) (lf 141304358772929)) (node (node (lf 12147990681) (lf 1080973872201596956) (lf 12147990681) (lf 12147990681)) (node (lf 16443220149) (lf 135800021352474) (lf 16443220149) (lf 16443220149)) (node (lf 108203214782563847118798886) (lf 140752387571806) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (lf 3227973)) (node (node (lf 52228882915351) (lf 9150539916047970631720) (lf 52228882915351) (lf 52228882915351)) (node (lf 139100906021037) (lf 6936669400828223897608) (lf 139100906021037) (lf 139100906021037)) (lf 70926084202601) (lf 3309953)) (node (node (lf 125906229502117) (lf 9150539919346505515054) (lf 125906229502117) (lf 125906229502117)) (node (lf 11953940565910645915652) (lf 1071965570347876364) (lf 11953940565910645915652) (lf 11953940565910645915652)) (lf 1153058410315284712) (lf 13423247412))) (node (node (node (lf 11208351879) (lf 8855464059666025971736) (lf 11208351879) (lf 11208351879)) (node (lf 131403519221903) (lf 8855464099248444571744) (lf 131403519221903) (lf 131403519221903)) (node (lf 69825498701911) (lf 11006410788) (lf 69825498701911) (lf 69825498701911)) (lf 3227913)) (node (node (lf 10671546515) (lf 9371954881531346681884) (lf 10671546515) (lf 10671546515)) (node (lf 2023591) (lf 1153057305031344160) (lf 2023591) (lf 2023591)) (lf 66527500754985) (lf 3277145)) (node (node (lf 122606218076303) (lf 9150620980841263448104) (lf 122606218076303) (lf 122606218076303)) (node (lf 1564735) (lf 108860778528776) (lf 1564735) (lf 1564735)) (lf 111830139851395718072385586) (lf 117658213859356)) (node (node (lf 15503515811) (lf 1135017069743407162) (lf 15503515811) (lf 15503515811)) (node (lf 127556839325832) (lf 1044913185855406094) (lf 127556839325832) (lf 127556839325832)) (lf 141304224768189) (lf 14362935382))) (node (node (node (lf 110511187370117) (lf 8264898035527627112476) (lf 110511187370117) (lf 110511187370117)) (node (lf 62125695672361) (lf 9298240003512342544486) (lf 62125695672361) (lf 62125695672361)) (node (lf 1843297) (lf 130853695766576) (lf 1843297) (lf 1843297)) (lf 3277083)) (node (node (lf 1269787) (lf 9371720695450234617886) (lf 1269787) (lf 1269787)) (node (lf 16711622809) (lf 16577429564) (lf 16711622809) (lf 16711622809)) (lf 128108474212521) (lf 3211625)) (node (node (lf 123705863954589) (lf 954873083708735532) (lf 123705863954589) (lf 123705863954589)) (node (lf 1581121) (lf 1153006175592333324) (lf 1581121) (lf 1581121)) (lf 9224480056518695862450) (lf 94569274638376)) (node (node (lf 128104447402121) (lf 8486511185782886891584) (lf 128104447402121) (lf 128104447402121)) (node (lf 16107962568) (lf 846761396904886298) (lf 16107962568) (lf 16107962568)) (lf 140203773386943) (lf 139652339056726)))) (node (node (node (node (lf 1106053) (lf 7822176175558769311768) (lf 1106053) (lf 1106053)) (node (lf 1342130966965370924) (lf 1035951073020133472) (lf 1342130966965370924) (lf 1342130966965370924)) (node (lf 9076798001593970114710) (lf 7305703374689027883040) (lf 9076798001593970114710) (lf 9076798001593970114710)) (lf 70926889525313)) (node (node (lf 10604372102) (lf 9297942725255005323292) (lf 10604372102) (lf 10604372102)) (node (lf 434227) (lf 122057803939852) (lf 434227) (lf 434227)) (node (lf 1876069) (lf 15972810820) (lf 1876069) (lf 1876069)) (lf 3408183)) (node (node (lf 4093911069) (lf 9150449844055423057960) (lf 4093911069) (lf 4093911069)) (node (lf 68723570860061) (lf 16577839214) (lf 68723570860061) (lf 68723570860061)) (lf 110621361578709332567834702) (lf 3187075)) (node (node (lf 55528894308389) (lf 9371954890327439704108) (lf 55528894308389) (lf 55528894308389)) (node (lf 7121298999747529801888) (lf 103358656905228) (lf 7121298999747529801888) (lf 7121298999747529801888)) (lf 974951) (lf 126455380754476))) (node (node (node (lf 1351813) (lf 8265096191712208519192) (lf 1351813) (lf 1351813)) (node (lf 12617908397) (lf 9150621005030519259220) (lf 12617908397) (lf 12617908397)) (node (lf 745499) (lf 8781695102167609573408) (lf 745499) (lf 745499)) (lf 141303956250817)) (node (node (lf 14295670941) (lf 8486457122796149047324) (lf 14295670941) (lf 14295670941)) (node (lf 1515699) (lf 1112516661644951578) (lf 1515699) (lf 1515699)) (lf 131407143297191) (lf 3162439)) (node (node (lf 88521357615255) (lf 9150548923247225389096) (lf 88521357615255) (lf 88521357615255)) (node (lf 139101174472885) (lf 87970057289736) (lf 139101174472885) (lf 139101174472885)) (lf 13577380161132323209264) (lf 105563317338136)) (node (node (lf 8412490009117514285188) (lf 7084387492795500675124) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 12027736546106338197510) (lf 15570108428) (lf 12027736546106338197510) (lf 12027736546106338197510)) (lf 1153058410315186360) (lf 13423296570))) (node (node (node (lf 7305658333200028598407) (lf 9372080980121890029592) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 1071961176731410598) (lf 9298194964217533874272) (lf 1071961176731410598) (lf 1071961176731410598)) (node (lf 105785658228184424664186958) (lf 127554355527716) (lf 105785658228184424664186958) (lf 105785658228184424664186958)) (lf 3244301)) (node (node (lf 14429642887) (lf 8855473069064303984668) (lf 14429642887) (lf 14429642887)) (node (lf 3825541145) (lf 98417297096740) (lf 3825541145) (lf 3825541145)) (lf 66528037642281) (lf 3277149)) (node (node (lf 8191075032088930599054) (lf 9298239969427482083368) (lf 8191075032088930599054) (lf 8191075032088930599054)) (node (lf 8523341871) (lf 130851011411976) (lf 8523341871) (lf 8523341871)) (lf 2007251) (lf 131951865233436)) (node (node (lf 8486285992611741450374) (lf 8486511182484352008250) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 876635) (lf 6493974574551758274586) (lf 876635) (lf 876635)) (lf 1153060609606975676) (lf 16644636792))) (node (node (node (lf 900803497552822404) (lf 9150341751067296202780) (lf 900803497552822404) (lf 900803497552822404)) (node (lf 11216124835161333661736) (lf 9372081028500401651824) (lf 11216124835161333661736) (lf 11216124835161333661736)) (node (lf 8657838175) (lf 1071960072789721148) (lf 8657838175) (lf 8657838175)) (lf 3211553)) (node (node (lf 10404369013426366930962) (lf 9298113863140357341214) (lf 10404369013426366930962) (lf 10404369013426366930962)) (node (lf 105016045559963) (lf 1466436) (lf 105016045559963) (lf 105016045559963)) (lf 9150666052579048063176) (lf 3244399)) (node (node (lf 106113677893785) (lf 1080973873275338796) (lf 106113677893785) (lf 106113677893785)) (node (lf 70922862469153) (lf 1044923081459761164) (lf 70922862469153) (lf 70922862469153)) (lf 8389566565) (lf 13423149096)) (node (node (lf 101716168319113) (lf 9371954901322555981888) (lf 101716168319113) (lf 101716168319113)) (node (lf 14430134419) (lf 8781496940485470027802) (lf 14430134419) (lf 14430134419)) (lf 9408965512754617893054) (lf 136354475212896)))) (node (node (node (node (lf 1335431) (lf 8486258962213521129496) (lf 1335431) (lf 1335431)) (node (lf 3288703013) (lf 1117018065336205412) (lf 3288703013) (lf 3288703013)) (node (lf 8120967255) (lf 8560136014899087638560) (lf 8120967255) (lf 8120967255)) (lf 70926620958785)) (node (node (lf 1204243) (lf 8412553052910864777244) (lf 1204243) (lf 1204243)) (node (lf 1532083) (lf 974860) (lf 1532083) (lf 1532083)) (node (lf 1099005867797004452) (lf 122059079008326) (lf 1099005867797004452) (lf 1099005867797004452)) (lf 3522875)) (node (node (lf 12684861595) (lf 1026930677478359080) (lf 12684861595) (lf 12684861595)) (node (lf 68723839311917) (lf 738665108095467528) (lf 68723839311917) (lf 68723839311917)) (lf 132507192058031) (lf 3416479)) (node (node (lf 95119098552483) (lf 9150620983040286703660) (lf 95119098552483) (lf 95119098552483)) (node (lf 9445602264933327044768) (lf 108856349327372) (lf 9445602264933327044768) (lf 9445602264933327044768)) (lf 2023639) (lf 139649520484396))) (node (node (node (lf 4764852231) (lf 8855401009271242670104) (lf 4764852231) (lf 4764852231)) (node (lf 3288719375) (lf 9372026969911710318676) (lf 3288719375) (lf 3288719375)) (node (lf 8389402653) (lf 792723698934480932) (lf 8389402653) (lf 8389402653)) (lf 9482770506747171700928)) (node (node (lf 954862087250788484) (lf 8265105201110486532124) (lf 954862087250788484) (lf 954862087250788484)) (node (lf 2023609) (lf 16577151002) (lf 2023609) (lf 2023609)) (lf 9076870068535266164902) (lf 3293511)) (node (node (lf 88521357582479) (lf 9298167911833444024360) (lf 88521357582479) (lf 88521357582479)) (node (lf 103915996946589) (lf 792708305771692040) (lf 103915996946589) (lf 103915996946589)) (lf 17248952559) (lf 136349643374616)) (node (node (lf 1368103) (lf 9298023803242437673012) (lf 1368103) (lf 1368103)) (node (lf 117661167575174) (lf 6936669404126758780942) (lf 117661167575174) (lf 117661167575174)) (lf 8523833435) (lf 116561118134336))) (node (node (node (lf 1188972292462395396) (lf 8855148809891132719132) (lf 1188972292462395396) (lf 1188972292462395396)) (node (lf 1071961176664227982) (lf 9298276029010826690656) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 123710025162911) (lf 999895880608284720) (lf 123710025162911) (lf 123710025162911)) (lf 3162383)) (node (node (lf 10805780631) (lf 9298239962830412316700) (lf 10805780631) (lf 10805780631)) (node (lf 12416622761) (lf 12013928496) (lf 12416622761) (lf 12416622761)) (lf 13282196226605860044840) (lf 3211615)) (node (node (lf 1318945) (lf 7084360466799689891884) (lf 1318945) (lf 1318945)) (node (lf 12953575583) (lf 720660604922314764) (lf 12953575583) (lf 12953575583)) (lf 2023635) (lf 94568603549726)) (node (node (lf 57727112224777) (lf 9298185936127558189114) (lf 57727112224777) (lf 57727112224777)) (node (lf 5302181903) (lf 6493992588950267789338) (lf 5302181903) (lf 5302181903)) (lf 2089087) (lf 126458065109076))) (node (node (node (lf 900812294652502148) (lf 900814493943431196) (lf 900812294652502148) (lf 900812294652502148)) (node (lf 106114751783081) (lf 9127223304) (lf 106114751783081) (lf 106114751783081)) (node (lf 8657838113) (lf 130854501072956) (lf 8657838113) (lf 8657838113)) (lf 3375401)) (node (node (lf 102265185861787) (lf 900814494748737576) (lf 102265185861787) (lf 102265185861787)) (node (lf 9224227824150620029082) (lf 140754065293380) (lf 9224227824150620029082) (lf 9224227824150620029082)) (lf 9150666052579047833768) (lf 3342703)) (node (node (lf 864779649745649816) (lf 8412670155297269645356) (lf 864779649745649816) (lf 864779649745649816)) (node (lf 106115691323553) (lf 792723697592205324) (lf 106115691323553) (lf 106115691323553)) (lf 16712114389) (lf 126455112319016)) (node (node (lf 128105521225897) (lf 9298239982621621616704) (lf 128105521225897) (lf 128105521225897)) (node (lf 7852433477) (lf 1071941381092048922) (lf 7852433477) (lf 7852433477)) (lf 70927023841377) (lf 131956697071716))))) (node (node (node (node (node (lf 155653) (lf 138553901154406) (lf 155653) (lf 155653)) (node (lf 8560081976655523119240) (lf 1026937276695609428) (lf 8560081976655523119240) (lf 8560081976655523119240)) (node (lf 122609976631495) (lf 130852219371546) (lf 122609976631495) (lf 122609976631495)) (lf 70927023743073)) (node (node (lf 1171471) (lf 8855211860285916020764) (lf 1171471) (lf 1171471)) (node (lf 132504104607917) (lf 135800021008396) (lf 132504104607917) (lf 132504104607917)) (node (lf 17248821409) (lf 1153030364848504900) (lf 17248821409) (lf 17248821409)) (lf 3309867)) (node (node (lf 33537319477275) (lf 7822203205952626606120) (lf 33537319477275) (lf 33537319477275)) (node (lf 35738222026797) (lf 1153057307581481030) (lf 35738222026797) (lf 35738222026797)) (lf 1957999) (lf 3539315)) (node (node (lf 1335331) (lf 8265105209906579554348) (lf 1335331) (lf 1335331)) (node (lf 106115557105825) (lf 1071946878649925644) (lf 106115557105825) (lf 106115557105825)) (lf 16443547861) (lf 98967589650476))) (node (node (node (lf 2483101701) (lf 8486285983811285401624) (lf 2483101701) (lf 2483101701)) (node (lf 4094009357) (lf 8265105231896812109908) (lf 4094009357) (lf 4094009357)) (node (lf 8120868889) (lf 10737975328) (lf 8120868889) (lf 8120868889)) (lf 141304359002305)) (node (node (lf 12147957907) (lf 963880281889751068) (lf 12147957907) (lf 12147957907)) (node (lf 12685090997) (lf 12013649934) (lf 12685090997) (lf 12685090997)) (node (lf 1892455) (lf 127558247841886) (lf 1892455) (lf 1892455)) (lf 3547567)) (node (node (lf 52229017165851) (lf 8265096200508301541416) (lf 52229017165851) (lf 52229017165851)) (node (lf 106115557187757) (lf 9126903816) (lf 106115557187757) (lf 106115557187757)) (lf 139654084812974) (lf 3408255)) (node (node (lf 125906229436579) (lf 9372062976718496792620) (lf 125906229436579) (lf 125906229436579)) (node (lf 1459221260487139394) (lf 140746078846988) (lf 1459221260487139394) (lf 1459221260487139394)) (lf 113643749955258445950943288) (lf 131953073193006))) (node (node (node (lf 11208302727) (lf 9150593950447406153752) (lf 11208302727) (lf 11208302727)) (node (lf 131403519221927) (lf 9371954913417183887446) (lf 131403519221927) (lf 131403519221927)) (node (lf 1567320846086340636) (lf 891802890871013412) (lf 1567320846086340636) (lf 1567320846086340636)) (lf 3383707)) (node (node (lf 10671562903) (lf 8486511165991677591580) (lf 10671562903) (lf 10671562903)) (node (lf 1564823) (lf 1112516662047604768) (lf 1564823) (lf 1564823)) (lf 57731273498665) (lf 3342667)) (node (node (lf 87421577519247) (lf 9298185926231953539112) (lf 87421577519247) (lf 87421577519247)) (node (lf 9298023808194401697948) (lf 1044909887320522760) (lf 9298023808194401697948) (lf 9298023808194401697948)) (lf 16175145137) (lf 105563585773596)) (node (node (lf 11342766215) (lf 954873084648259642) (lf 11342766215) (lf 11342766215)) (node (lf 13490512009) (lf 792711604306575374) (lf 13490512009) (lf 13490512009)) (lf 2072701) (lf 138551351017536))) (node (node (node (lf 110511187370119) (lf 900812294920142876) (lf 110511187370119) (lf 110511187370119)) (node (lf 62125695688745) (lf 9371981942711529554020) (lf 62125695688745) (lf 62125695688745)) (node (lf 139653010940062) (lf 8560289146082511536176) (lf 139653010940062) (lf 139653010940062)) (lf 3326223)) (node (node (lf 12416393353) (lf 7822194193255813709854) (lf 12416393353) (lf 12416393353)) (node (lf 16711688377) (lf 12616958003) (lf 16711688377) (lf 16711688377)) (lf 132506789388489) (lf 3391845)) (node (node (lf 10625756967207516225560) (lf 9150422824656682041388) (lf 10625756967207516225560) (lf 10625756967207516225560)) (node (lf 12819226783) (lf 999883785980035084) (lf 12819226783) (lf 12819226783)) (lf 1859795) (lf 123155906297886)) (node (node (lf 92919941079177) (lf 1035937878343729216) (lf 92919941079177) (lf 92919941079177)) (node (lf 1974473) (lf 7305703371390492999706) (lf 1974473) (lf 1974473)) (lf 141304358887647) (lf 123159664394326)))) (node (node (node (node (lf 286739) (lf 138555109113976) (lf 286739) (lf 286739)) (node (lf 3959808045) (lf 1117010368754810966) (lf 3959808045) (lf 3959808045)) (node (lf 1108007568553951382) (lf 90170691190816) (lf 1108007568553951382) (lf 1108007568553951382)) (lf 70926889590881)) (node (node (lf 1216014783430770703) (lf 6862972507520915324956) (lf 1216014783430770703) (lf 1216014783430770703)) (node (lf 1080969475564880044) (lf 12013043724) (lf 1080969475564880044) (lf 1080969475564880044)) (node (lf 15504023779) (lf 1153043558988234820) (lf 15504023779) (lf 15504023779)) (lf 3309873)) (node (node (lf 4093878299) (lf 7822257249148155150376) (lf 4093878299) (lf 4093878299)) (node (lf 68723570860085) (lf 16577708126) (lf 68723570860085) (lf 68723570860085)) (lf 69826438324327) (lf 3424633)) (node (node (lf 1017911383462019235) (lf 8855446056262632734764) (lf 1017911383462019235) (lf 1017911383462019235)) (node (lf 141300197695665) (lf 999895880608120844) (lf 141300197695665) (lf 141300197695665)) (lf 2023543) (lf 116559775957036))) (node (node (node (lf 4630814725) (lf 1080973871933161496) (lf 4630814725) (lf 4630814725)) (node (lf 33538124849165) (lf 9298167936022699835476) (lf 33538124849165) (lf 33538124849165)) (node (lf 1549304248956272664) (lf 108862389141536) (lf 1549304248956272664) (lf 1549304248956272664)) (lf 141304224751809)) (node (node (lf 12147957893) (lf 1117002669220626460) (lf 12147957893) (lf 12147957893)) (node (lf 16443154597) (lf 1112497969947000858) (lf 16443154597) (lf 16443154597)) (node (lf 131407277777095) (lf 130857453863016) (lf 131407277777095) (lf 131407277777095)) (lf 3260741)) (node (node (lf 52228882915343) (lf 9298113868637915480104) (lf 52228882915343) (lf 52228882915343)) (node (lf 139100906021021) (lf 8191047997842755108872) (lf 139100906021021) (lf 139100906021021)) (lf 62129856913457) (lf 85772107743256)) (node (node (lf 125906229436549) (lf 8486511175887282241582) (lf 125906229436549) (lf 125906229436549)) (node (lf 1630279) (lf 1044957166320730124) (lf 1630279) (lf 1630279)) (lf 9445854497302812360888) (lf 126455917625396))) (node (node (node (lf 13355835527) (lf 8855473066865280729112) (lf 13355835527) (lf 13355835527)) (node (lf 131403384938639) (lf 9298185957018279116896) (lf 131403384938639) (lf 131403384938639)) (node (lf 53332690001951) (lf 1153011673150816292) (lf 53332690001951) (lf 53332690001951)) (lf 3326217)) (node (node (lf 14429642899) (lf 8486529180390187106332) (lf 14429642899) (lf 14429642899)) (node (lf 2023575) (lf 792723697793630244) (lf 2023575) (lf 2023575)) (lf 66528037642341) (lf 3178845)) (node (node (lf 122606218043535) (lf 9298194933431208296488) (lf 122606218043535) (lf 122606218043535)) (node (lf 4228341791) (lf 122054918258696) (lf 4228341791) (lf 4228341791)) (lf 2023669) (lf 123155772080156)) (node (node (lf 11745419399) (lf 8855392020763685584954) (lf 11745419399) (lf 11745419399)) (node (lf 876623) (lf 9530015758) (lf 876623) (lf 876623)) (lf 141304224719037) (lf 15034024032))) (node (node (node (lf 110512261111941) (lf 8412471988117571960860) (lf 110512261111941) (lf 110512261111941)) (node (lf 62126769446953) (lf 9298276032309361573990) (lf 62126769446953) (lf 62126769446953)) (node (lf 794719) (lf 140749300564016) (lf 794719) (lf 794719)) (lf 3293467)) (node (node (lf 32437673631771) (lf 9297942726354516951070) (lf 32437673631771) (lf 32437673631771)) (node (lf 1531963) (lf 122057803939908) (lf 1531963) (lf 1531963)) (lf 136905372803273) (lf 3228009)) (node (node (lf 106113677910169) (lf 963880282963492908) (lf 106113677910169) (lf 106113677910169)) (node (lf 35738221944865) (lf 792721498568917004) (lf 35738221944865) (lf 35738221944865)) (lf 8389599349) (lf 95668786282536)) (node (node (lf 101716705222821) (lf 8855446067257749012544) (lf 101716705222821) (lf 101716705222821)) (node (lf 102157552558725185994768402) (lf 8191201130125690634266) (lf 102157552558725185994768402) (lf 102157552558725185994768402)) (lf 9445881521099734106302) (lf 125359358771296)))) (node (node (node (node (lf 1204357) (lf 7895963151853741735960) (lf 1204357) (lf 1204357)) (node (lf 1342130966965354530) (lf 1117015866312949856) (lf 1342130966965354530) (lf 1342130966965354530)) (node (lf 6510272597) (lf 8191147090228696973344) (lf 6510272597) (lf 6510272597)) (lf 70926889394241)) (node (node (lf 11678113926) (lf 900822190524940316) (lf 11678113926) (lf 11678113926)) (node (lf 483379) (lf 135805256138764) (lf 483379) (lf 483379)) (node (lf 57731139018789) (lf 17180917828) (lf 57731139018789) (lf 57731139018789)) (lf 3522871)) (node (node (lf 4093878285) (lf 9371810772940340330536) (lf 4093878285) (lf 4093878285)) (node (lf 35738221977645) (lf 17181335680) (lf 35738221977645) (lf 35738221977645)) (lf 110620845065368920025317422) (lf 3219847)) (node (node (lf 55528894341157) (lf 8486529189186280128556) (lf 55528894341157) (lf 55528894341157)) (node (lf 9445602264933595545776) (lf 999902477677985804) (lf 9445602264933595545776) (lf 9445602264933595545776)) (lf 2040055) (lf 131952938975276))) (node (node (node (lf 1105927) (lf 9150539907251877609496) (lf 1105927) (lf 1105927)) (node (lf 12617883812) (lf 9298194957620464107604) (lf 12617883812) (lf 12617883812)) (node (lf 6376087579) (lf 9445777888822361391136) (lf 6376087579) (lf 6376087579)) (lf 141303956119745)) (node (node (lf 810733705035399300) (lf 8855392004271011168284) (lf 810733705035399300) (lf 810733705035399300)) (node (lf 1564857) (lf 10335182874) (lf 1564857) (lf 1564857)) (lf 9076870068535266394310) (lf 3211591)) (node (node (lf 88521357615247) (lf 8412724196293774934056) (lf 88521357615247) (lf 88521357615247)) (node (lf 106115557073053) (lf 6493992579054663139336) (lf 106115557073053) (lf 106115557073053)) (lf 141303419363561) (lf 13423018008)) (node (node (lf 8412526037914533249156) (lf 8264979113515059462196) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 127008023060679) (lf 1071984262045827084) (lf 127008023060679) (lf 127008023060679)) (lf 2056315) (lf 125356808634426))) (node (node (node (lf 1122313) (lf 6862900449926877265948) (lf 1122313) (lf 1122313)) (node (lf 1071953480082833550) (lf 9150666047623862812768) (lf 1071953480082833550) (lf 1071953480082833550)) (node (lf 105784551419033653416149022) (lf 140748495257636) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (lf 3260685)) (node (node (lf 7895918115861830975622) (lf 9150620974244193681436) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 8120639529) (lf 12013830180) (lf 8120639529) (lf 8120639529)) (lf 13282196226605860044900) (lf 3293533)) (node (node (lf 8191210140627843104918) (lf 9298275998224501112872) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 8523341855) (lf 140746616209416) (lf 8523341855) (lf 8523341855)) (lf 2007219) (lf 136349911810076)) (node (node (lf 1384489) (lf 9150593969139103825978) (lf 1384489) (lf 1384489)) (node (lf 1486246157188972610) (lf 6936696432321592819738) (lf 1486246157188972610) (lf 1486246157188972610)) (lf 140754468946108) (lf 117661971955796))) (node (node (node (lf 900812293645844612) (lf 9297915703657241051164) (lf 900812293645844612) (lf 900812293645844612)) (node (lf 97318524526761) (lf 9372081032898448162936) (lf 97318524526761) (lf 97318524526761)) (node (lf 6510338081) (lf 108864268189756) (lf 6510338081) (lf 6510338081)) (lf 3277089)) (node (node (lf 102815008792731) (lf 9298194927933650157598) (lf 102815008792731) (lf 102815008792731)) (node (lf 138001394393243) (lf 2023492) (lf 138001394393243) (lf 138001394393243)) (lf 9150666052579048063144) (lf 3260783)) (node (node (lf 123705863938201) (lf 1117002670294368300) (lf 123705863938201) (lf 123705863938201)) (node (lf 106115691421873) (lf 10737680396) (lf 106115691421873) (lf 106115691421873)) (lf 8389566549) (lf 116559507521576)) (node (node (lf 128105521160357) (lf 9150611986836148224064) (lf 128105521160357) (lf 128105521160357)) (node (lf 1744981) (lf 999883785980379162) (lf 1744981) (lf 1744981)) (lf 2105473) (lf 138553498501216)))) (node (node (node (node (lf 1335443) (lf 8855193843688383250456) (lf 1335443) (lf 1335443)) (node (lf 4094042157) (lf 1117019164847833190) (lf 4094042157) (lf 4094042157)) (node (lf 6510272537) (lf 103364830920736) (lf 6510272537) (lf 6510272537)) (lf 70926084087873)) (node (node (lf 1237139) (lf 8855274910680699322396) (lf 1237139) (lf 1237139)) (node (lf 1466531) (lf 2023436) (lf 1466531) (lf 1466531)) (node (lf 127558718603428) (lf 127556637229126) (lf 127558718603428) (lf 127558718603428)) (lf 3178813)) (node (node (lf 12684894365) (lf 1035937876733116456) (lf 12684894365) (lf 12684894365)) (node (lf 68723570810925) (lf 792708304429219848) (lf 68723570810925) (lf 68723570810925)) (lf 140203907735727) (lf 3441021)) (node (node (lf 99517145063587) (lf 9371981911925203976236) (lf 99517145063587) (lf 99517145063587)) (node (lf 9445602263833815416992) (lf 122052099473420) (lf 9445602263833815416992) (lf 9445602263833815416992)) (lf 2039929) (lf 105564793733166))) (node (node (node (lf 4764917767) (lf 9150548914451132366872) (lf 4764917767) (lf 4764917767)) (node (lf 7449485359) (lf 9298276022413756923988) (lf 7449485359) (lf 7449485359)) (node (lf 8389304349) (lf 7305703376888051138596) (lf 8389304349) (lf 8389304349)) (lf 9482770506746634698944)) (node (node (lf 954862087519223940) (lf 8855401011470265925660) (lf 954862087519223940) (lf 954862087519223940)) (node (lf 1564851) (lf 806234503990509600) (lf 1564851) (lf 1564851)) (lf 9076870067985174806694) (lf 3342663)) (node (node (lf 122606352326807) (lf 9371954888128416448552) (lf 122606352326807) (lf 122606352326807)) (node (lf 139100905971885) (lf 8191147077034557440008) (lf 139100905971885) (lf 139100905971885)) (lf 141303419363505) (lf 92369446043676)) (node (node (lf 3154452519) (lf 9150593965840568942644) (lf 3154452519) (lf 3154452519)) (node (lf 126457260597382) (lf 84671925010446) (lf 126457260597382) (lf 126457260597382)) (lf 8523833403) (lf 123158187999296))) (node (node (node (lf 9740061028098481635332) (lf 9371657643955939688476) (lf 9740061028098481635332) (lf 9740061028098481635332)) (node (lf 1450033) (lf 9372063005305799114848) (lf 1450033) (lf 1450033)) (node (lf 140202833862815) (lf 1044931877553078320) (lf 140202833862815) (lf 140202833862815)) (lf 3211535)) (node (node (lf 10268893321) (lf 9372026939125384740892) (lf 10268893321) (lf 10268893321)) (node (lf 12416622745) (lf 16577331248) (lf 12416622745) (lf 12416622745)) (lf 13282196226605860028456) (lf 3244383)) (node (node (lf 35736342749213) (lf 9150395803058917769260) (lf 35736342749213) (lf 35736342749213)) (node (lf 17114341567) (lf 738675003700232204) (lf 17114341567) (lf 17114341567)) (lf 2023603) (lf 95668115193886)) (node (node (lf 57727649128457) (lf 9298194943326812946490) (lf 57727649128457) (lf 57727649128457)) (node (lf 7449862223) (lf 738675005847797786) (lf 7449862223) (lf 7449862223)) (lf 70927023726687) (lf 131955623329876))) (node (node (node (lf 147336437276676) (lf 7822194192156302082076) (lf 147336437276676) (lf 147336437276676)) (node (lf 132503030849705) (lf 12013600776) (lf 132503030849705) (lf 132503030849705)) (node (lf 8657838113) (lf 140750105870396) (lf 8657838113) (lf 8657838113)) (lf 3457321)) (node (node (lf 102265051635858) (lf 7822194198753371848744) (lf 102265051635858) (lf 102265051635858)) (node (lf 1126003273486450842) (lf 1112516664597741638) (lf 1126003273486450842) (lf 1126003273486450842)) (lf 9150666052578913616040) (lf 3457393)) (node (node (lf 1008894837821505688) (lf 8486457131592242069548) (lf 1008894837821505688) (lf 1008894837821505688)) (node (lf 141300197744817) (lf 90164517175308) (lf 141300197744817) (lf 141300197744817)) (lf 16712114357) (lf 131952670539816)) (node (node (lf 128104984289417) (lf 9372026958916594040896) (lf 128104984289417) (lf 128104984289417)) (node (lf 16376307922) (lf 1153006175592677402) (lf 16376307922) (lf 16376307922)) (lf 70927023841345) (lf 136354743648356))))) (node (node (node (node (node (lf 286725) (lf 136355548954736) (lf 286725) (lf 286725)) (node (lf 8560118005452542083208) (lf 1080980472224153684) (lf 8560118005452542083208) (lf 8560118005452542083208)) (node (lf 118211661586583) (lf 6493992592248802672672) (lf 118211661586583) (lf 118211661586583)) (lf 70927023743041)) (node (node (lf 1215997190170861574) (lf 9150359765465805717532) (lf 1215997190170861574) (lf 1215997190170861574)) (node (lf 132504104607913) (lf 98417028366348) (lf 132504104607913) (lf 132504104607913)) (node (lf 140752589668512) (lf 1044957166320730180) (lf 140752589668512) (lf 140752589668512)) (lf 3326251)) (node (node (lf 2214830107) (lf 8486285992607378423848) (lf 2214830107) (lf 2214830107)) (node (lf 35738222026781) (lf 1112516666208354398) (lf 35738222026781) (lf 35738222026781)) (lf 62129856929895) (lf 3252619)) (node (node (lf 303139) (lf 9371909854331165917228) (lf 303139) (lf 303139)) (node (lf 141300197728433) (lf 1153011673150554124) (lf 141300197728433) (lf 141300197728433)) (lf 16443547829) (lf 102266124582956))) (node (node (node (lf 4630585349) (lf 8265006119719660945432) (lf 4630585349) (lf 4630585349)) (node (lf 33538393350181) (lf 9150548947436481200212) (lf 33538393350181) (lf 33538393350181)) (node (lf 8120967193) (lf 1071944679626932256) (lf 8120967193) (lf 8120967193)) (lf 141304358969537)) (node (node (lf 14295441555) (lf 1026930676673052700) (lf 14295441555) (lf 14295441555)) (node (lf 12416622757) (lf 1071955127135223822) (lf 12416622757) (lf 12416622757)) (node (lf 61029942616135) (lf 8781695136252470034526) (lf 61029942616135) (lf 61029942616135)) (lf 3178821)) (node (node (lf 52229017165847) (lf 8486457129393218813992) (lf 52229017165847) (lf 52229017165847)) (node (lf 106115557187741) (lf 78074452492296) (lf 106115557187741) (lf 106115557187741)) (lf 1144046262788341934) (lf 3473791)) (node (node (lf 125906229469349) (lf 9372080991117006307372) (lf 125906229469349) (lf 125906229469349)) (node (lf 1459212463387459588) (lf 999907975236206604) (lf 1459212463387459588) (lf 1459212463387459588)) (lf 136905641238713) (lf 136351119769646))) (node (node (node (lf 13355786375) (lf 9371954879332323426328) (lf 13355786375) (lf 13355786375)) (node (lf 105015240155279) (lf 9372081014206750490710) (lf 105015240155279) (lf 105015240155279)) (node (lf 1567320846488993820) (lf 999889283538518052) (lf 1567320846488993820) (lf 1567320846488993820)) (lf 3178761)) (node (node (lf 10268893319) (lf 9150593952646429409308) (lf 10268893319) (lf 10268893319)) (node (lf 2023615) (lf 12013797408) (lf 2023615) (lf 2023615)) (lf 66528037642343) (lf 3162451)) (node (node (lf 122606218076311) (lf 9371972902526925963304) (lf 122606218076311) (lf 122606218076311)) (node (lf 9298023808194401632412) (lf 9127362568) (lf 9298023808194401632412) (lf 9298023808194401632412)) (lf 17248952497) (lf 13423050780)) (node (node (lf 15503532199) (lf 963880283903017018) (lf 15503532199) (lf 15503532199)) (node (lf 128106595147913) (lf 96766553096206) (lf 128106595147913) (lf 128106595147913)) (lf 8658067517) (lf 139650862661696))) (node (node (node (lf 110512261111943) (lf 7822176177757792567324) (lf 110512261111943) (lf 110512261111943)) (node (lf 62126769446959) (lf 9150666049822886068324) (lf 62126769446959) (lf 62126769446959)) (node (lf 1144037465621446814) (lf 122057602613296) (lf 1144037465621446814) (lf 1144037465621446814)) (lf 3162395)) (node (node (lf 101715631349897) (lf 7895981169550786134046) (lf 101715631349897) (lf 101715631349897)) (node (lf 12416524441) (lf 12617932860) (lf 12416524441) (lf 12416524441)) (lf 136904835899593) (lf 3457381)) (node (node (lf 10625756967207516209176) (lf 9297996777246626889772) (lf 10625756967207516209176) (lf 10625756967207516209176)) (node (lf 17114325167) (lf 1044919782924828684) (lf 17114325167) (lf 17114325167)) (lf 1859763) (lf 136350046027806)) (node (node (lf 97318121824393) (lf 1144024269400817728) (lf 97318121824393) (lf 97318121824393)) (node (lf 1974497) (lf 8560081968405024210970) (lf 1974497) (lf 1974497)) (lf 141304358887615) (lf 126458199326806)))) (node (node (node (node (lf 548883) (lf 139654620758136) (lf 548883) (lf 548883)) (node (lf 1342104577880981538) (lf 1144031966519083094) (lf 1342104577880981538) (lf 1342104577880981538)) (node (lf 1108003719927611542) (lf 9445471644047699640352) (lf 1108003719927611542) (lf 1108003719927611542)) (lf 70926889590849)) (node (node (lf 9961593105864873598982) (lf 8855220867485170778140) (lf 9961593105864873598982) (lf 9961593105864873598982)) (node (lf 1080969475564880040) (lf 16576446476) (lf 1080969475564880040) (lf 1080969475564880040)) (node (lf 15369789603) (lf 15570108484) (lf 15369789603) (lf 15369789603)) (lf 3391797)) (node (node (lf 33537319477261) (lf 9297996775047603634216) (lf 33537319477261) (lf 33537319477261)) (node (lf 33539064438813) (lf 15570722920) (lf 33539064438813) (lf 33539064438813)) (lf 69826438324271) (lf 3449251)) (node (node (lf 1351717) (lf 9150593961442522431532) (lf 1351717) (lf 1351717)) (node (lf 141300197695649) (lf 1044931877552914444) (lf 141300197695649) (lf 141300197695649)) (lf 991351) (lf 123156845821996))) (node (node (node (lf 1122437) (lf 1117002668952191000) (lf 1122437) (lf 1122437)) (node (lf 103915728511141) (lf 9298185950421209350228) (lf 103915728511141) (lf 103915728511141)) (node (lf 1549304248956256280) (lf 122056528871456) (lf 1549304248956256280) (lf 1549304248956256280)) (lf 141304224686273)) (node (node (lf 14295670937) (lf 1135017067730141212) (lf 14295670937) (lf 14295670937)) (node (lf 9002857885867424759972) (lf 999897533902471194) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 131407277777063) (lf 140753058660456) (lf 131407277777063) (lf 131407277777063)) (lf 3293509)) (node (node (lf 52228882882575) (lf 9371900844932887904296) (lf 52228882882575) (lf 52228882882575)) (node (lf 106115557138605) (lf 84671522357256) (lf 106115557138605) (lf 106115557138605)) (lf 70926084202545) (lf 92369177608216)) (node (node (lf 6641602578041397330052) (lf 9298276001523035996206) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 12027736550504854511682) (lf 14898937868) (lf 12027736550504854511682) (lf 12027736550504854511682)) (lf 1153058410315284664) (lf 131953475846196))) (node (node (node (lf 13355901063) (lf 9372026936926361485336) (lf 13355901063) (lf 13355901063)) (node (lf 131404458745999) (lf 8855473106447699329120) (lf 131404458745999) (lf 131404458745999)) (node (lf 69825498701855) (lf 108862657576996) (lf 69825498701855) (lf 69825498701855)) (lf 3178765)) (node (node (lf 10671546503) (lf 9150611967044938924060) (lf 10671546503) (lf 10671546503)) (node (lf 9076653869361316282518) (lf 792723702357032996) (lf 9076653869361316282518) (lf 9076653869361316282518)) (lf 62129454227497) (lf 3195229)) (node (node (lf 122608365592719) (lf 9371981909726180720680) (lf 122608365592719) (lf 122608365592719)) (node (lf 8523341883) (lf 8781650052977196253192) (lf 8523341883) (lf 8523341883)) (lf 2056437) (lf 125354795368476)) (node (node (lf 15503581351) (lf 9150539925943575281722) (lf 15503581351) (lf 15503581351)) (node (lf 745539) (lf 1071934784022282254) (lf 745539) (lf 745539)) (lf 140754468946164) (lf 15436677222))) (node (node (node (lf 110512261243017) (lf 8486258964412544385052) (lf 110512261243017) (lf 110512261243017)) (node (lf 11216124826914795126824) (lf 9298276037806919712880) (lf 11216124826914795126824) (lf 11216124826914795126824)) (node (lf 8657838175) (lf 1044938474622844988) (lf 8657838175) (lf 8657838175)) (lf 3326235)) (node (node (lf 10404368998033204142098) (lf 1026930676807270430) (lf 10404368998033204142098) (lf 10404368998033204142098)) (node (lf 4094124059) (lf 127555362160708) (lf 4094124059) (lf 4094124059)) (lf 136905372803241) (lf 3309929)) (node (node (lf 123705863954585) (lf 1026930677746794540) (lf 123705863954585) (lf 123705863954585)) (node (lf 70922862567473) (lf 846764694902669324) (lf 70922862567473) (lf 70922862567473)) (lf 8121131093) (lf 98967321215016)) (node (node (lf 97318121808009) (lf 9150593972437638709312) (lf 97318121808009) (lf 97318121808009)) (node (lf 14430150867) (lf 8560136011600552755226) (lf 14430150867) (lf 14430150867)) (lf 9445881521099733975230) (lf 126458870415456)))) (node (node (node (node (lf 1335429) (lf 8264898033328603856920) (lf 1335429) (lf 1335429)) (node (lf 1342130966965370914) (lf 1035953272043389028) (lf 1342130966965370914) (lf 1342130966965370914)) (node (lf 8120885333) (lf 8560081971703559094304) (lf 8120885333) (lf 8120885333)) (lf 70926621089889)) (node (node (lf 11678236815) (lf 7822257242551085383708) (lf 11678236815) (lf 11678236815)) (node (lf 417827) (lf 417804) (lf 417827) (lf 417827)) (node (lf 13134604255219359170596) (lf 1153052355081388100) (lf 13134604255219359170596) (lf 13134604255219359170596)) (lf 3359035)) (node (node (lf 10805813403) (lf 954873083440300072) (lf 10805813403) (lf 10805813403)) (node (lf 68723839311925) (lf 17181892736) (lf 68723839311925) (lf 68723839311925)) (lf 110621361578709332567638062) (lf 3375485)) (node (node (lf 88255274378863047984037892) (lf 9150611975841031946284) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 9445602264933595545760) (lf 1044938474622779404) (lf 9445602264933595545760) (lf 9445602264933595545760)) (lf 2089207) (lf 136350985551916))) (node (node (node (lf 1006706695) (lf 9371900836136794882072) (lf 1006706695) (lf 1006706695)) (node (lf 103365905588388) (lf 9150666041026793046100) (lf 103365905588388) (lf 103365905588388)) (node (lf 8389402709) (lf 130852622024736) (lf 8389402709) (lf 8389402709)) (lf 141303419248833)) (node (node (lf 954848893111255172) (lf 9150539909450900865052) (lf 954848893111255172) (lf 954848893111255172)) (node (lf 1515687) (lf 12013748250) (lf 1515687) (lf 1515687)) (lf 9076870068535266394278) (lf 3227975)) (node (node (lf 105014166282395) (lf 8855446054063609479208) (lf 105014166282395) (lf 105014166282395)) (node (lf 139101174472877) (lf 738665110243147784) (lf 139101174472877) (lf 139101174472877)) (lf 16175194345) (lf 123155503644696)) (node (node (lf 8412526040113556504708) (lf 9297996781644673400884) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 127007083520135) (lf 15972810764) (lf 127007083520135) (lf 127007083520135)) (lf 8523849851) (lf 136351925076026))) (node (node (node (lf 9740061028098481635332) (lf 7895918118056491204636) (lf 9740061028098481635332) (lf 9740061028098481635332)) (node (lf 1071961176731410574) (lf 9298240000213807661152) (lf 1071961176731410574) (lf 1071961176731410574)) (node (lf 105785658228184424664121374) (lf 103365904662576) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (lf 3293453)) (node (node (lf 1253401) (lf 9298194926834138529820) (lf 1253401) (lf 1253401)) (node (lf 8120639513) (lf 16577232932) (lf 8120639513) (lf 8120639513)) (lf 13282160193960349040680) (lf 3342685)) (node (node (lf 8191210140627843104910) (lf 9372080988917983051816) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 12953575611) (lf 1044913185854963724) (lf 12953575611) (lf 12953575611)) (lf 2056439) (lf 138548935098396)) (node (node (lf 26940786647049) (lf 9298167921729048674362) (lf 26940786647049) (lf 26940786647049)) (node (lf 6375989319) (lf 8560009910810986151962) (lf 6375989319) (lf 6375989319)) (lf 139105000128700) (lf 123159530176596))) (node (node (node (lf 7379454317793297612932) (lf 9371702679952213475356) (lf 7379454317793297612932) (lf 7379454317793297612932)) (node (lf 106114751783085) (lf 135800021213210) (lf 106114751783085) (lf 106114751783085)) (node (lf 1056865) (lf 122058407919676) (lf 1056865) (lf 1056865)) (lf 3227941)) (node (node (lf 837756402579759250) (lf 9298239963929923944478) (lf 837756402579759250) (lf 837756402579759250)) (node (lf 855787295844221082) (lf 130853897093188) (lf 855787295844221082) (lf 855787295844221082)) (lf 8855486620552901755048) (lf 3285391)) (node (node (lf 123708011454621) (lf 7896161321232462676012) (lf 123708011454621) (lf 123708011454621)) (node (lf 106115691421857) (lf 1071944679626637324) (lf 106115691421857) (lf 106115691421857)) (lf 16980582645) (lf 123156577386536)) (node (node (lf 128104447385737) (lf 9150620994035402981440) (lf 128104447385737) (lf 128104447385737)) (node (lf 5704933445) (lf 1044919782925172762) (lf 5704933445) (lf 5704933445)) (lf 70927023841401) (lf 139653010145376)))) (node (node (node (node (lf 89070240841860) (lf 7822194189957278826520) (lf 89070240841860) (lf 89070240841860)) (node (lf 3288702989) (lf 1117024662405972080) (lf 3288702989) (lf 3288702989)) (node (lf 8120885273) (lf 8781496943784004911136) (lf 8120885273) (lf 8120885273)) (lf 116061638501487749844697152)) (node (node (lf 1269907) (lf 9150422815860589019164) (lf 1269907) (lf 1269907)) (node (lf 1466515) (lf 140754065293324) (lf 1466515) (lf 1466515)) (node (lf 1099005867797004452) (lf 8781695123058330501190) (lf 1099005867797004452) (lf 1099005867797004452)) (lf 3309885)) (node (node (lf 103364831715482) (lf 1080973873006903336) (lf 103364831715482) (lf 103364831715482)) (node (lf 68723570745373) (lf 846751500762972168) (lf 68723570745373) (lf 68723570745373)) (lf 140203773452463) (lf 3473789)) (node (node (lf 125905424130211) (lf 9150666019036560490540) (lf 125905424130211) (lf 125905424130211)) (node (lf 565315) (lf 127550328700940) (lf 565315) (lf 565315)) (lf 8121131113) (lf 13423198254))) (node (node (node (lf 4765048839) (lf 9371909843336049639448) (lf 4765048839) (lf 4765048839)) (node (lf 61026184060943) (lf 9372062998708729348180) (lf 61026184060943) (lf 61026184060943)) (node (lf 1567320846489043028) (lf 8191147092427720228900) (lf 1567320846489043028) (lf 1567320846489043028)) (lf 9482770504547611443392)) (node (node (lf 954862087519273092) (lf 9298122869240100470812) (lf 954862087519273092) (lf 954862087519273092)) (node (lf 1466535) (lf 846775146974248992) (lf 1466535) (lf 1466535)) (lf 1908841) (lf 3162443)) (node (node (lf 105014166282383) (lf 8486529186987256873000) (lf 105014166282383) (lf 105014166282383)) (node (lf 139100905906333) (lf 8560081958509419560968) (lf 139100905906333) (lf 139100905906333)) (lf 16175194289) (lf 94568469331996)) (node (node (lf 6912548903) (lf 9298167918430513791028) (lf 6912548903) (lf 6912548903)) (node (lf 1035945575462789254) (lf 8560009904213916385294) (lf 1035945575462789254) (lf 1035945575462789254)) (lf 17114833147) (lf 126456722931776))) (node (node (node (lf 1188972293469052934) (lf 6346436651858344083484) (lf 1188972293469052934) (lf 1188972293469052934)) (node (lf 26941189365801) (lf 8855473108646722584676) (lf 26941189365801) (lf 26941189365801)) (node (lf 140202699579551) (lf 11811717168) (lf 140202699579551) (lf 140202699579551)) (lf 3244303)) (node (node (lf 88520954929289) (lf 9298275991627431346204) (lf 88520954929289) (lf 88520954929289)) (node (lf 16711622837) (lf 1071955129416925232) (lf 16711622837) (lf 16711622837)) (lf 132506789404901) (lf 3277151)) (node (node (lf 53330676293657) (lf 9297969755648862617644) (lf 53330676293657) (lf 53330676293657)) (node (lf 12819325103) (lf 792718200033984524) (lf 12819325103) (lf 12819325103)) (lf 2056419) (lf 13423067166)) (node (node (lf 89464347826477860678582308) (lf 9298239979323086733370) (lf 89464347826477860678582308) (lf 89464347826477860678582308)) (node (lf 6375989263) (lf 7305649328194964455450) (lf 6375989263) (lf 6375989263)) (lf 115457138711704186634747966) (lf 136353669906516))) (node (node (node (lf 147337511018500) (lf 8264916049926136627228) (lf 147337511018500) (lf 147337511018500)) (node (lf 132504104607919) (lf 9127780360) (lf 132504104607919) (lf 132504104607919)) (node (lf 17248821471) (lf 1044943972181000260) (lf 17248821471) (lf 17248821471)) (lf 3162411)) (node (node (lf 102265185853586) (lf 8412490009113151242280) (lf 102265185853586) (lf 102265185853586)) (node (lf 1126004372998078618) (lf 13289021510) (lf 1126004372998078618) (lf 1126004372998078618)) (lf 7449960547) (lf 3482023)) (node (node (lf 1008911880453079196) (lf 9150539918246993887276) (lf 1008911880453079196) (lf 1008911880453079196)) (node (lf 141300197744801) (lf 891802890870751244) (lf 141300197744801) (lf 141300197744801)) (lf 16980549861) (lf 136350717116456)) (node (node (lf 128105521160329) (lf 9298276011418640646208) (lf 128105521160329) (lf 128105521160329)) (node (lf 1761367) (lf 108861986488346) (lf 1761367) (lf 1761367)) (lf 70927023808625) (lf 139653278580836))))) (node (node (node (node (node (lf 155655) (lf 138554572243056) (lf 155655) (lf 155655)) (node (lf 8560118009301034123400) (lf 1008923977697722454) (lf 8560118009301034123400) (lf 8560118009301034123400)) (node (lf 122609976533143) (lf 738678304382681120) (lf 122609976533143) (lf 122609976533143)) (lf 70927023611969)) (node (node (lf 1216014782356905990) (lf 9297933718055750565916) (lf 1216014782356905990) (lf 1216014782356905990)) (node (lf 864788446912544936) (lf 135800423710732) (lf 864788446912544936) (lf 864788446912544936)) (node (lf 6913040483) (lf 14898937924) (lf 6913040483) (lf 6913040483)) (lf 3178801)) (node (node (lf 33537051025421) (lf 9297942731852075089960) (lf 33537051025421) (lf 33537051025421)) (node (lf 68723839311931) (lf 14898937907) (lf 68723839311931) (lf 68723839311931)) (lf 69826572574823) (lf 3375481)) (node (node (lf 11208532131) (lf 8412724198492798189612) (lf 11208532131) (lf 11208532131)) (node (lf 141300197728417) (lf 96761587040268) (lf 141300197728417) (lf 141300197728417)) (lf 16443416757) (lf 105564659515436))) (node (node (node (lf 2483134469) (lf 963880281621315608) (lf 2483134469) (lf 2483134469)) (node (lf 26941055082509) (lf 8412724220483030745172) (lf 26941055082509) (lf 26941055082509)) (node (lf 1549304248956272724) (lf 1153009474127560736) (lf 1549304248956272724) (lf 1549304248956272724)) (lf 141304358904001)) (node (node (lf 10537345157) (lf 1035937875927810076) (lf 10537345157) (lf 10537345157)) (node (lf 12685058213) (lf 1112492472388780058) (lf 12685058213) (lf 12685058213)) (node (lf 61029942616103) (lf 130856782774366) (lf 61029942616103) (lf 61029942616103)) (lf 3195205)) (node (node (lf 52229017165839) (lf 8855392010868080934952) (lf 52229017165839) (lf 52229017165839)) (node (lf 103916399599773) (lf 6493947543058389352456) (lf 103916399599773) (lf 103916399599773)) (lf 1974385) (lf 3539327)) (node (node (lf 125905424130181) (lf 9297996778346138517550) (lf 125905424130181) (lf 125905424130181)) (node (lf 1459221259480481796) (lf 13288128524) (lf 1459221259480481796) (lf 1459221259480481796)) (lf 141303956185273) (lf 138550143057966))) (node (node (node (lf 10134610055) (lf 8486529178191163850776) (lf 10134610055) (lf 10134610055)) (node (lf 131404458762415) (lf 8486529217773582450784) (lf 131404458762415) (lf 131404458762415)) (node (lf 1826911) (lf 1044925280483311652) (lf 1826911) (lf 1826911)) (lf 3211529)) (node (node (lf 14429659287) (lf 9298167905236374257692) (lf 14429659287) (lf 14429659287)) (node (lf 1368215) (lf 16577200160) (lf 1368215) (lf 1368215)) (lf 62129454243881) (lf 3211609)) (node (node (lf 105014032031887) (lf 8855473075661373751336) (lf 105014032031887) (lf 105014032031887)) (node (lf 9298023808193998979228) (lf 1071931485487398920) (lf 9298023808193998979228) (lf 9298023808193998979228)) (lf 1153054011731804336) (lf 116558702215196)) (node (node (lf 11745419427) (lf 1035937877941076026) (lf 11745419427) (lf 11745419427)) (node (lf 15638012041) (lf 103363622961166) (lf 15638012041) (lf 15638012041)) (lf 14020102025499227619388) (lf 14228717652))) (node (node (node (lf 92919001325701) (lf 7895963154052764991516) (lf 92919001325701) (lf 92919001325701)) (node (lf 35737416605737) (lf 9150666050922397696102) (lf 35737416605737) (lf 35737416605737)) (node (lf 139652943757470) (lf 127555160834096) (lf 139652943757470) (lf 139652943757470)) (lf 3195163)) (node (node (lf 828750302635278472) (lf 8264916051025648255006) (lf 828750302635278472) (lf 828750302635278472)) (node (lf 16711622825) (lf 12617441340) (lf 16711622825) (lf 16711622825)) (lf 136904835899561) (lf 3408231)) (node (node (lf 88521357631641) (lf 9298023798844391161900) (lf 88521357631641) (lf 88521357631641)) (node (lf 17114325151) (lf 10334978060) (lf 17114325151) (lf 17114325151)) (lf 1728691) (lf 139648580960286)) (node (node (lf 128104984289447) (lf 8412724209487914467392) (lf 128104984289447) (lf 128104984289447)) (node (lf 16175079625) (lf 96767358402586) (lf 16175079625) (lf 16175079625)) (lf 141304358756543) (lf 136353804124246)))) (node (node (node (node (lf 548899) (lf 139654889193596) (lf 548899) (lf 548899)) (node (lf 1342130966160048162) (lf 1026943873765376096) (lf 1342130966160048162) (lf 1342130966160048162)) (node (lf 1108007568553853078) (lf 792721499911225376) (lf 1108007568553853078) (lf 1108007568553853078)) (lf 70926889525345)) (node (node (lf 95668115988614) (lf 9150368772665060474908) (lf 95668115988614) (lf 95668115988614)) (node (lf 1080969475564863656) (lf 135802974158860) (lf 1080969475564863656) (lf 1080969475564863656)) (node (lf 15504007331) (lf 1153049056546455620) (lf 15504007331) (lf 15504007331)) (lf 3359031)) (node (node (lf 2214830093) (lf 8265006128515753967656) (lf 2214830093) (lf 2214830093)) (node (lf 68723570860077) (lf 15973376110) (lf 68723570860077) (lf 68723570860077)) (lf 69826438291503) (lf 3473785)) (node (node (lf 55528357437477) (lf 9298167914032467279916) (lf 55528357437477) (lf 55528357437477)) (node (lf 141300197630113) (lf 11811553292) (lf 141300197630113) (lf 141300197630113)) (lf 1040503) (lf 125355869110316))) (node (node (node (lf 11074084997) (lf 7896161310237346398232) (lf 11074084997) (lf 11074084997)) (node (lf 11812577444) (lf 8855473099850629562452) (lf 11812577444) (lf 11812577444)) (node (lf 778331) (lf 127554087092256) (lf 778331) (lf 778331)) (lf 141304224555201)) (node (node (lf 12147990661) (lf 8412670146501176623132) (lf 12147990661) (lf 12147990661)) (node (lf 93696104730989123072213014) (lf 1112511164086730778) (lf 93696104730989123072213014) (lf 93696104730989123072213014)) (node (lf 131407143526599) (lf 140753461313646) (lf 131407143526599) (lf 131407143526599)) (lf 3342661)) (node (node (lf 52231030431759) (lf 8265105207707556298792) (lf 52231030431759) (lf 52231030431759)) (node (lf 106115557138589) (lf 8560009900915381501960) (lf 106115557138589) (lf 106115557138589)) (lf 70926084153393) (lf 98966247473176)) (node (node (lf 8412526040113757855906) (lf 9372080992216517935150) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 12027664488512300269574) (lf 1071978764487606284) (lf 12027664488512300269574) (lf 12027664488512300269574)) (lf 1121531563521933496) (lf 105565599039546))) (node (node (node (lf 13356032135) (lf 9372062965723380514840) (lf 13356032135) (lf 13356032135)) (node (lf 855780697969049742) (lf 9150621011627589025888) (lf 855780697969049742) (lf 855780697969049742)) (node (lf 69825364418591) (lf 122056797306916) (lf 69825364418591) (lf 69825364418591)) (lf 3195149)) (node (node (lf 14429708439) (lf 9298185919634883772444) (lf 14429708439) (lf 14429708439)) (node (lf 8120639541) (lf 846775147242684452) (lf 8120639541) (lf 8120639541)) (lf 66527500738601) (lf 3244381)) (node (node (lf 7010483411371519295630) (lf 9150666016837537234984) (lf 7010483411371519295630) (lf 7010483411371519295630)) (node (lf 4228243487) (lf 127552476479496) (lf 4228243487) (lf 4228243487)) (lf 2007267) (lf 126454307012636)) (node (node (lf 15503515783) (lf 9298113878533520130106) (lf 15503515783) (lf 15503515783)) (node (lf 876611) (lf 127552879132686) (lf 876611) (lf 876611)) (lf 1153060609606975676) (lf 16107765872))) (node (node (node (lf 756688309476966532) (lf 8855193845887406506012) (lf 756688309476966532) (lf 756688309476966532)) (node (lf 11216124835161333678124) (lf 9372063014101892137072) (lf 11216124835161333678124) (lf 11216124835161333678124)) (node (lf 6510338081) (lf 12617023548) (lf 6510338081) (lf 6510338081)) (lf 3178785)) (node (node (lf 10404369013426501156891) (lf 8855392005370522796062) (lf 10404369013426501156891) (lf 10404369013426501156891)) (node (lf 94905178124558541550665754) (lf 135805256138820) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (lf 136904835670185) (lf 3211631)) (node (node (lf 123708011454623) (lf 1035937877001551916) (lf 123708011454623) (lf 123708011454623)) (node (lf 70922862567457) (lf 87965493886988) (lf 70922862567457) (lf 70922862567457)) (lf 8121131061) (lf 105564391079976)) (node (node (lf 128104984289445) (lf 9298167925027583557696) (lf 128104984289445) (lf 128104984289445)) (node (lf 14295916691) (lf 103364428267546) (lf 14295916691) (lf 14295916691)) (lf 9445881518900173848766) (lf 131956428636256)))) (node (node (node (node (lf 1204359) (lf 8412471985918548705304) (lf 1204359) (lf 1204359)) (node (lf 1417261) (lf 1080989268317175908) (lf 1417261) (lf 1417261)) (node (lf 5839167513) (lf 96767761055776) (lf 5839167513) (lf 5839167513)) (lf 70926621089857)) (node (node (lf 95668115988614) (lf 8264979100320919928860) (lf 95668115988614) (lf 95668115988614)) (node (lf 1482931) (lf 1466380) (lf 1482931) (lf 1482931)) (node (lf 134155989721314) (lf 8560289158177139441734) (lf 134155989721314) (lf 134155989721314)) (lf 3391803)) (node (node (lf 103914654638235) (lf 1008916278968844328) (lf 103914654638235) (lf 103914654638235)) (node (lf 35738221912093) (lf 693629111150673928) (lf 35738221912093) (lf 35738221912093)) (lf 110621361578709332299202606) (lf 3391869)) (node (node (lf 88255274414891845003001860) (lf 9298185928430976794668) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 9445602264933595480224) (lf 12616957964) (lf 9445602264933595480224) (lf 9445602264933595480224)) (lf 2023655) (lf 138550008840236))) (node (node (node (lf 4764803079) (lf 8265105198911463276568) (lf 4764803079) (lf 4764803079)) (node (lf 1433647) (lf 9298239993616737894484) (lf 1433647) (lf 1433647)) (node (lf 6510256157) (lf 140748226822176) (lf 6510256157) (lf 6510256157)) (lf 9482770506747171700960)) (node (node (lf 954862087519273106) (lf 9298113862040845713436) (lf 954862087519273106) (lf 954862087519273106)) (node (lf 1515671) (lf 10335739930) (lf 1515671) (lf 1515671)) (lf 9076843046387410583718) (lf 3260743)) (node (node (lf 122606352326811) (lf 9150593959243499175976) (lf 122606352326811) (lf 122606352326811)) (node (lf 139101174472861) (lf 90169080578056) (lf 139101174472861) (lf 139101174472861)) (lf 132507192074417) (lf 131951596797976)) (node (node (lf 8412526040113757855876) (lf 8265006135112823734324) (lf 8412526040113757855876) (lf 8412526040113757855876)) (node (lf 126458200129735) (lf 17180917772) (lf 126458200129735) (lf 126458200129735)) (lf 8389615675) (lf 13423345728))) (node (node (node (lf 1188963496369373188) (lf 8264852999531353325596) (lf 1188963496369373188) (lf 1188963496369373188)) (node (lf 8781505959783715618958) (lf 9372026976508780085344) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 140202833862871) (lf 891809487940780080) (lf 140202833862871) (lf 140202833862871)) (lf 3326221)) (node (node (lf 2214797321) (lf 9150666010240467468316) (lf 2214797321) (lf 2214797321)) (node (lf 12953526453) (lf 1112497971423395888) (lf 12953526453) (lf 12953526453)) (lf 13282196222757368004648) (lf 3162463)) (node (node (lf 8191210140627843072142) (lf 6862999537914772619308) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 12953575599) (lf 9529573388) (lf 12953575599) (lf 12953575599)) (lf 2023651) (lf 139648446742556)) (node (node (lf 57727649128485) (lf 8486529196882861523002) (lf 57727649128485) (lf 57727649128485)) (node (lf 7449731143) (lf 87971265249306) (lf 7449731143) (lf 7449731143)) (lf 140754468896956) (lf 125358553464916))) (node (node (node (lf 900812294652502150) (lf 6420241642551826022428) (lf 900812294652502150) (lf 900812294652502150)) (node (lf 132503030849709) (lf 2023475) (lf 132503030849709) (lf 132503030849709)) (node (lf 794657) (lf 127555966140476) (lf 794657) (lf 794657)) (lf 3309861)) (node (node (lf 86871888846994) (lf 9372080983420424912926) (lf 86871888846994) (lf 86871888846994)) (node (lf 1126004373065261234) (lf 140749501890628) (lf 1126004373065261234) (lf 1126004373065261234)) (lf 9150634525732254580904) (lf 3309935)) (node (node (lf 123708011454617) (lf 8265096202707324796972) (lf 123708011454617) (lf 123708011454617)) (node (lf 141300197744829) (lf 1153009474127265804) (lf 141300197744829) (lf 141300197744829)) (lf 16712114405) (lf 125355600674856)) (node (node (lf 101716705222793) (lf 9150666030031676768320) (lf 101716705222793) (lf 101716705222793)) (node (lf 696389) (lf 10335322138) (lf 696389) (lf 696389)) (lf 70927023841393) (lf 126459138850916)))) (node (node (node (node (lf 1089541) (lf 8264916047727113371672) (lf 1089541) (lf 1089541)) (node (lf 4094009381) (lf 1135039060915486832) (lf 4094009381) (lf 4094009381)) (node (lf 8120967253) (lf 999887084515262496) (lf 8120967253) (lf 8120967253)) (lf 141304359002361)) (node (node (lf 1728659) (lf 9297996768450533867548) (lf 1728659) (lf 1728659)) (node (lf 93091568025198314593337380) (lf 806241099852414990) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 134155788370084) (lf 130855172161606) (lf 134155788370084) (lf 134155788370084)) (lf 3326269)) (node (node (lf 1302559) (lf 1117002670025932840) (lf 1302559) (lf 1302559)) (node (lf 95509714830349899919622172) (lf 74771354189832) (lf 95509714830349899919622172) (lf 95509714830349899919622172)) (lf 139654084813030) (lf 3359103)) (node (node (lf 99517413499043) (lf 9372026947921477763116) (lf 99517413499043) (lf 99517413499043)) (node (lf 581699) (lf 557068) (lf 581699) (lf 581699)) (lf 8658034793) (lf 123156980039726))) (node (node (node (lf 9597689991) (lf 8486511163792654336024) (lf 9597689991) (lf 9597689991)) (node (lf 7449468943) (lf 9372081013107238862932) (lf 7449468943) (lf 7449468943)) (node (lf 1567305452923551772) (lf 96768029491236) (lf 1567305452923551772) (lf 1567305452923551772)) (lf 9482761497348356702400)) (node (node (lf 2080579607) (lf 9371909845535072895004) (lf 2080579607) (lf 2080579607)) (node (lf 1466519) (lf 1112492472791433248) (lf 1466519) (lf 1466519)) (lf 62129454243941) (lf 3195211)) (node (node (lf 122606352326799) (lf 8855464068462118993960) (lf 122606352326799) (lf 122606352326799)) (node (lf 7084401006900703232156) (lf 96766150443016) (lf 7084401006900703232156) (lf 7084401006900703232156)) (lf 17248952553) (lf 95667980976156)) (node (node (lf 11342766243) (lf 8265006138411358617658) (lf 11342766243) (lf 11342766243)) (node (lf 126458200121478) (lf 87970459942926) (lf 126458200121478) (lf 126458200121478)) (lf 16980598971) (lf 131954281152576))) (node (node (node (lf 1188972293469052932) (lf 6420223628153316507676) (lf 1188972293469052932) (lf 1188972293469052932)) (node (lf 62125695688749) (lf 9150621013826612281444) (lf 62125695688749) (lf 62125695688749)) (node (lf 139653010940118) (lf 1071953475719954480) (lf 139653010940118) (lf 139653010940118)) (lf 3260687)) (node (node (lf 10805780617) (lf 9372062967922403770396) (lf 10805780617) (lf 10805780617)) (node (lf 12953526441) (lf 103366106054716) (lf 12953526441) (lf 12953526441)) (lf 128108608659657) (lf 3318163)) (node (node (lf 10625756950164884652056) (lf 7084387488397454164012) (lf 10625756950164884652056) (lf 10625756950164884652056)) (node (lf 12819325087) (lf 846761396367736844) (lf 12819325087) (lf 12819325087)) (lf 2056403) (lf 116558836432926)) (node (node (lf 89464347826477860678582280) (lf 9298276008120105762874) (lf 89464347826477860678582280) (lf 89464347826477860678582280)) (node (lf 7449731087) (lf 90170288537626) (lf 7449731087) (lf 7449731087)) (lf 115457138711704186634616894) (lf 138552693194836))) (node (node (node (lf 147337511141389) (lf 8412490002516081475612) (lf 147337511141389) (lf 147337511141389)) (node (lf 106114751766697) (lf 16577003528) (lf 106114751766697) (lf 106114751766697)) (node (lf 15101321377) (lf 13288128580) (lf 15101321377) (lf 15101321377)) (lf 3195179)) (node (node (lf 1286173) (lf 8486276985408123666472) (lf 1286173) (lf 1286173)) (node (lf 1548349) (lf 16577511494) (lf 1548349) (lf 1548349)) (lf 8255299691) (lf 3391859)) (node (node (lf 1008911880453079192) (lf 9298113870836938735660) (lf 1008911880453079192) (lf 1008911880453079192)) (node (lf 106115557171377) (lf 999889283538255884) (lf 106115557171377) (lf 106115557171377)) (lf 16980549845) (lf 138549740404776)) (node (node (lf 6789194545579406164104) (lf 9372062987713613070400) (lf 6789194545579406164104) (lf 6789194545579406164104)) (node (lf 6376054867) (lf 122056126218266) (lf 6376054867) (lf 6376054867)) (lf 70927023808609) (lf 131956831289446))))))
set_option maxRecDepth 524288 in
private def p22474 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0xa6417d45f18b2a17c22f5c5950bd516be2c985ae8b57164c2d545a98b2616a22f7c5950bdd12de2cb84b694cf165c53344b38b2e12ca526c597149912d62cb84b48973165c25c418b8536062a659c599196510262cc840888231664208440b8b32102a207c599081d156e2ad8d568de71bcc36ec6f50db936e616680e1054a02ca6dbc6a70c8d36c606f8d9f03ee07946a38db102f136d620083d3075e1afc38986b29b67090416646f78dbe1bda6d8cd4706f209e41668047011d36be1c482d09b5b00c40d8417b81aa047c0bd42d180820b426d5c379048e0a32168c043059907766aa805705a20772325c6a10c9501e60fd807780ee004403c46ff806e366a0dbc2af0a921bfc34841af836e00540d74da98092092c0494da782860b326d2c00b01e107f60fe82cc9b471a0c3354693855e1a8c3494d6f8c7635bc31e46678e26199a6bdc01b017112ee27d84f9091612ea5e9c231036d2db60a48d7a96bf2f4c5b6810516bd2f4e087810917a53686323864f8e26193a6c1cd830f75363e0108d8e9b3b367403d46d18da21bd43554d7b81ee005c0484ce78226042c5b149558042076c03e8ce704e1254e4a989390bfe255233ecd7b0cf9367e01f802d00dd0be614c835f05f1367632787130c8e366e06b805696b30444089810b16b136663e287bb0bfe1f026cbc29905f136560088d8a8ad30fb42b44d9383e2038c0374d918b4e0b326c7c1db19a936266c480f09b1b00640d84d8b803206b26c4c00b0425361e0e68d4c9b0b11dc21f4d838f7e0f9c3db464981ae057a02fc7050c92017602f800100b936061fb8d209aff0b0c1c846ed81861bb26bec6530ce605926bdc7110d4935e60e0825085ef0a6417b46658cca1c443374d7785d20b3268fc5991a3d35d61b581608d17195436f868b047609ba6a9c4811aa535ce01780e503e201e26b8c54f0aba1752104c539041135be2ba85d49adb16fc17b4d6b85c20e426b4c46d0881359e06f8070881b038416685670819359623981608caf1a8432b4d6381aa015a339c6f50ce51b3638986cc9ac316642064d5f807e02426aec02100f9356e2cc859508cd35662cc859508bd355e15e85650969355601080588cd31bd43344d538bc6118a6a8c5c90b9615a2675c1d719d5353e11682869a9b0df41c682cc9a970a7414d801c99d300840ed8ce89a931b7c3454d47827204f41664d4585ca039a6a1c0cb08151a3e2ca83610d1d17b62ca85ec9a83027400e4d3f8b6a163c2fb85090bb934f60438d3b80ae196632c87110c8934e60848b6a9a6f00d469ac07d1a67193c389864700ad1b0e36183d29a630d6c1c945ad8b2616b2697c32d016534b619080b28b631c1432444eb8b260b8c27585b09a57164c2d84cd18b263342694c2e919a10bbe14980eb05dd349e14982ee8e430adc159814e8e3f1c8438f4d259a3201f2353c7130d4d348e1b2824e9a430e7468dc0291a3601ea68fc3ed081934761ce807d1a370e9468cc6570d421aba68bc6b50e0a197234ac7210d290a860aa82a0998b13b4687470d86ca14820eec1dd055e331433c42a185220a82346c68d03bd19ee37e867a8e171c34385468d8cf61bf438741558d1a1c220a8c1510586055268ac15f1a27193c38986709a23122c24b4d0f8b2615ec16e85aa9a1b122c25b468d8e321a32347c5c10bd9190e321868f055d342e0e6851909711bee37e86fa9a1315841664d07895a0b32156c297055920861108b8e84ab16f42f5425384a60b0412a481d9042107c40e4d05830e07422ebc29905ee155416645d38bae15342e942f585320bd2498c5931a09244e2bf85d48943164c498449b8b2e072424784b48737126c2a784a0872f0e6c15983969223244c48785ff1221341617385790b5d340e4f88a570c2e296a680c2b30582081267fc9f714da17ec5374cfd8b06125a67dc62906b617b267cc2e5040d33de073814105991bb6170816b01cd0e2e1c5837b0599135635684d50c83190437646a98e0a1aa267ac2e30b6110b621686c78d4e1c4c3634cf38b260b9c2d8483b8a9a157c1fd42098bc6148a0e2c1c50971080e10182b5041120ce17385ae906320c4419883b0826210a678c2e90b6124c617485ae907b20dc4988937082624a241bc837125e105449148378832107c4904831905e20dc20a8830905f106420f882e906b213c41e8415106933be0e6848b096933b62bb85a888bb033c22e83670816157c2f64ceb804e089c674c07d04da339e32787130d113396048809300e601c4067836305ca069a671c7110cf933863ca878f09961e4a66fc65319bb1bd43684cdb8046076402c46838c821a0a33bc6ad0dbe19da33fc7130cfd336601c8cd7847a022233ac6750cfd029e01380a700f9335601b805899a7140411d820e99a315d42d64ccf80320054666c1fb00e5332e17381fe99930b941004cc785c20e6237fc7190dfd1ac638886b0998b1c843474cc383da01ca660c039011132fe0fa8072879702241e5820e997b193465dc7110cb132e606e82cc996f1c4433246758e26196a053c1950ca21c1433a40a18142029c00e41a78b2e0714166419d833a069c00e4a67839a12ea4a7c94f14ce13344a4494f897e130c4a74cb5897e2872526c1c50969291e5268a47098a2922526c4cb09822932659c0c7081532c60fc81e70599) (ReplayFast.packedGroup 6 0x3bf448f891b0982246277ecefd099e132450a4efd9436130c50c4efb8b7a17b26b4c42f1ad13be6000807a9def0d9c2f84ebb9d76373236fc5370dbd3bd6023838a9de70084778c10f00f53bbe08a81371b993bb62c984f29dd704fc0484ee9846e0252773c38f051d029e0ec8221014d36fe09f8dbe8cef19dc1d34ee5804a3782764c5851d913b8e04d82cc9dc33ac413980c31b3d3b0e1fb8ec29da31a447684edf8802114a0cac67703293b7601283f71b0a1b441d24edb83a60a22725c3d71c953b666d98ed78296024276ac03907b2021a769c6b507a53b463658d849d9f33746c24ecd9b0a1b2c3678cb70d5203b400183a49d97198c73f4ec983520ab2763c45307fa0ee2762c23d01153b0e76183a48dfb01141dd86fd0771335e1ef8cd69d871b4470c4ec1859e168a75fc23f19813af616382508b8312d41df43618b820d842f54ebb86be03ea75cc6e30b8d3ade33186d49b0b0fdc6c24eb58392123c0c54eb1807e36cc3948eb09d67050c0a38729059a3ac60718d9e9d5f033c20746c7874a1b1c21441fd83d207f2753c3db0d213a8601f8ea11d4d3ab608084330246114c36c86db0cce1ad40768007075d36ce0488db301253aae0878e8a9d53092c12682cc9d4f00fc6e84ea5882e057a751c14b029a0b32750c0910126038c06d8db386c636ca74fc02f007e330a74ec3f11ac138662378e189d373a6437f4df78dfe00dc1ea84011bed3a66323864f1b953a5e0d1801c9d2b0acc0a94e93824610cc0764e918a02083a747c04700920b326ecc3d71bb1369e0a38da69d1b33dc233466588620484076866502bd19a621881210cd203b2745c39f1cd53a2607182d09d0f047c0434e85824e11cc73f815f1d0719cc32f4e81809e0b3273fc3dd024e021a73ec03907b204840808cbd810e32f403d4e7b85b6039a73cc0d71ba539de72e807a879708e40c283ca9ceb12ac27a4e73844e01f2723c57b1c8d39c62008e609cdf00b40384e6d85be0802735c3f71a3539a60cd801c8b0f02cc2c380b49ccf04fc6af4e659a8e357a731c2d9055939861eb84a50759397e0148227092601f472ecd19074d390611c8e411981396e05980b50b0e0ab272cc0df1ba1395e2cf852909b539561d8823709461482729c64109b5394620083ae9c9f08846f2c501030a379205ec0210179393635e86d89c97140435e4e498ac6102a708c3d71c21391e16e85ac9c8b006c0d84e438762345c66040bd87ee0e9435786571c6d02de05e8013016d390632d864f1c7f087403e4e3d844201f26d0c02103b2384c6db8d548dcf368403e46df9b7e09246d4813d0272351c65883890519125637386df092938ee0998de88d430d743504e398a021a4271bc21d1ab938d66d08d5c9c670884718cd5d1c5f1934716ccbb1b7938ae01f8167027a04e4714c72900dd1c4632a864d0d0632ec3884e278e0a196c327807e9c4b19340404e238c7e18f4710c5bd0be11b9624584b48d7f125437286be9b7b0f7c6de4e1f8122011c1664e1d87da102a6f8c3df1be1386e0ed80591b6e0e926edcddb0d953866217843e9973039465c4df9885e37e270bc65700f5385670a83a49c23124c7084e158d621a92709c493074d38461d384a50d4a1ac41d84e0f88a6383636e86b69c1713640c784d29c131acc327807a9c0f1ac43224e058d523782701c6a9074938062f1845e9bff0324066801c8cd319a432f80869bfb158c24f4dfb89560eda6fcc46b087d37de32286b1075d37ce6f9820e9beb0b440374df38d0a1b0a6f8c03519ad37be119828e9bdb0e3c0bf4deb899a01626f4c1151b99379e2af8d609bcb08fc1074de3805237861fb83a49bbf061c00e4727886203ba34cc6990e4d12b608a84ac9bbb178c31d4db9806236e26edccb7086203b400686909bb312941d84dd78762375628986f70d7137460178dd09ba700d402b4dd183da01ba6e7c0df02fd373604e80f69b5f0de46d74dcb804201ea6e4c2490125371e01483a49b8b32c41464dc388021c626e0c0d901c20b326dfc249012936f601a8dbb847e02226b6c0350111355e00786c2895b027405a41d1895a074269fc46319ef17041b082f699cb08f46604cb5800e021a417c4ab07751ca60f281f705991c6601c83ae8e2f012c0484713806a193465d80888e230224004820e8e0b08e4660470387fa0eba0eec02103b91c060618cf68dfb00fc672440d818e103237ac21910411bae212882e8953164425443a5873a0e921d4c39d07510e8e1ce83a2874f0e741d345a38b1a168a2efc58f0bbd17762c785dc875b0e7c1d643b1873e0ec2351c4c119690a7e148829e875f0e7c1d746a1853235b234cc6a30d311a7e350869e8d0b1a84342466d8d4219b2331c6a10cc51af638986bc8dcb1bf437246e38e321c5a36fc7190dc51a5e38c86968daf1b7c394469d8dbe1a72364c6f50d911b1638286ea8d6b1c1435a43eb8e220faa348c7110d211b0638886d68a931c0c2a446bf8e0215221f5c6c507d50f4e36083d28d7b1afc1e946918d7a0f4a157c691055d33061ec8cc09a53164c69444eb8c6213aa1a8c3511a7d350e1f88d4284ab165412a4d0b8b2e342a686c5971a1933ee2ca8cfa88bb165422e4cf18b2633c2676c59319d933d62c98cf49067164c4194cef8b2e33ba0e2c59703890bf614c82fc85f7)) (q (ReplayFast.packedGroup 6 0x150c646853d1922134c2528c7f03263bfc5e587a1050e13ac3d547a18a86323429e8c9109a6129463f8eff17960f9c2a28c9303260a0c3de84c3047e1e8467687a48f7b1df43ba876f0b52184c2ba877e89a7134c5cf46c587ae3dba269c3e707622d1429e8c910a8a324c2a18c8d0a4e00842698bcb07be00d43de823704ee09f46b6865b0cc2197432786410b62136402b81d901aa01ec62480ff1ef606043628c228f7b134c5e583e70a7a32442a28c930a861eac67a8d2b0b520ad42a78575096a200c3de86130fd91eae11f87a48ddf32441ef8c7f1ede1aec3318dbc89a70f9c1d88b450a7a32442a28c930a8632340c985270dde024c77f8011003200cc0248c7f097237641eb86b90dee190426c84d303b2124462481b30362343c14189f50a021442377c3e707622d1429e8c910a8632342a281930a4e08dc13b82450a021bc463f86ef1a1e33b42d481af0a9e312478a81d9044223fa377cc910dde324a378c3d71baa3dba377c6c518463d9464385ef0bb611c452d46c588f61fc21d8c53d192215146498543191a064c2938af115e638b43d5823704ee2e7c2808a1b07863e3463f8bcb0b3e0f5c01f8d5f0a261bbc378867f0d6a1b141d883ad09a600242008491041e321c110814b189236cc6e882db035d286e2a18c8d0a8a324c2cf81930f5609dc2a1853d0a8a01dc5cf8c8d192238b46788a1b12e6342c1108045189200bc0394f8d87be08dc64683c318fe00e46ec86bb0cc602223d5c53d192236ec5e5823f0f5527d64fa8607149d1eae6dd8bcb032614f46488543191a1eac03b83c318fe00e46ec86bb0cc60f7c04446f98d0a1be2716c4a3094a31fc662c3c3008a0eea3d5c5430a8a324c6468cf10b3e037c611847b0fa21b861f387f08cd7122c25940878dc2198c04341c581aa01720c9c285050209ec0e985430a8a14f46468c93192219ac63f81c5094a1ef43c88e2d168a07b4624839b0fee064c3d58cc5100218643f683e70f9938b61e78021173d381e5e58dbb807e024a335ceff179632443358b45078608fc3ce466b9dfe2f2c0e980350cd62e7a66ac645197636ea335cc911aaa38b432243cf806e33547038dd8879b171418f4213843a2e7a006c3cd001a0f3c07882ed0cd61a0c10940f185da042c0784f8b822235d27c4c2a703593e1e025882e9f0b2fdc6438f8382322db27c0c1e3030e06b27bfc09b01b602e27bec10901d93d7e2808f5e9ef7166c68784d909a6074c24881ae9ef300c415381b300360a6c0c38db89eef0cd42e9471987b21c627bac4ff0d7d395601c8cbb0d6239540444ecb9b8600e476586ba9ee710c408280ec9dd3043404040ef996e338c077820d023e3ba27b8c02507493b1e21786c1197611bc73f812700663b1a38cc6b1197600e438c80871e7f0ff479f4da1806a36827b7c03707613a6e010810f1d353db61d286d108793dae048817f008e01246a64f6987da033c2054e1788821b5670b86d49ecf04246c04f65827e1c5a367c6cf1ec71aa41d14f3b86fe07ac1474e819e7601fa026c04d1d013d860a480fc9ebf176c2884d7b806235ec0da4f5d931a108c4bb4f5b88f611c46164f5985ee03ea7abc18f18153d5602583b8872b0b841ca4f5385860acc0734f51835e312269ac035004234d27a7c01b03653d361ec87189ccb154c2a58e6480bf017c32848a3882a228a7a5c1d300b93d261158080940310045004a0b8afe1732503c3670bdd25c620586ea92db25c44b684cb12e5257e4af89679416281a4afca0b171d25766378a0b1a3925664ab8223043e2e024abc95712ce2574180896492af255c4af830b12b1255e183831512ad3d1e1c3817c9a7700d469d80889e8b1ddc26887f89b2f0be46cb817e9cef00a473b4a0b941631541158c3e941708a41138c40940f2e5c1128b80905b032400e4829806a0212413c827140e20a420c882c940f107420d8a12904f281c41384251415023601c83d901193b062b78ec091a313244684f438d2a1c5268ec0291a39386e2cb85950a3d290601a8058945301341dd4a25806202ca511c09b016520c60128e1a8dd720c43758a230836105c5144a23944a108452046eb88461bac20e8a229e83137c6864ee39546330457e491f806202dc05a82971dc5247648e891f142e133c50e491f899a134450c491d923a247c26589189b1f31fc62e8d8f16893cfe08f84609d9f3b3c3294cb5996a03b279ec109086203b279dccdf087d3ce61fb843c9e6f01141dc4f35820a3612799c03907613cc61b182509e5f09bc34486870c9e32ec03e80010109033606680c300e13cb6021824e9e5700a47784cc980e201cc0e08cc89e53176c22a4f2785ca0812792c13708c13c8e11b809288871b44221469f8d3e1b52756c3d508023ab2726c5011c993c861fb8f1f874a1b4421f4e5b81be00b41bc83830712396c168809b1c510d3e099809083bb04cc6af40bf804200d46b680871aaa015c1a780bf04ba06ec0ee4f1d81c63c6e15180b29e3300dc1d74f17805201ea78ac5191e27073425a4cfb88ae33ec2af8cb29e2300746a581c705993c3e17480e69e1b138c24b4f0b802200640da4f09849a3c1e09e80949e0b08ec1084f038c7a18ec2ba88329e0316ec6934d9786aa365a77fc04b01253bf62da85dc8c4318841b2851b04a90be607982f89237) (q (ReplayFast.packedGroup 6 0x36962cf8bb09b4707b40d84d8f8e3e3bf26c6c177051d358e1b285ee8bbf16d42ef4d3186860d7417e4ce386ba148a508c13b028238a2108c577094108366718cb7042208341e88da493c70d9477d482f8b76177a3f6c021006a3a6402c4689878220ba275c57b05ba16ba271c2dd0af60ab2137c3d91ca9064e10e8e2682d30b8c3128d3080ab2bc4579819318ba01545a281691846138c649837104de2f2c01f8d5f1b761a243f283e7078e323423d859f0f7613ac3f847e586c601c403980cd01c60704166468980aa00b45a2426f973e064c62e823902d2308c2718c9306e2149c10e8f2f04de047c090868917ee193c03f80ff1b99138e29c8c9100aa2d140c98c5d09c608dc11e8e0689c714e46488055168a14fc6468e2d09c6321c23e87e50f3e1fb468583c30f951f960b484771845138e0b48c2308e614e46488055168a14fc6468e2d09c62f2c4f18dbb1a161fb41f38d8c89c7138c29c8c9100aa2d1429f8c8d1c5a05a461185271ac6049c04586610cbe1bdc36e851307a2114c1fe87e51e6e31fa3f2c4e302d2308c0938a11011505a61f187e50a7214d402a8b4502d2321c23f80df00ee324c6468cf30b3e11d43f847e580aa2d140b48c871cce2f2c23f819318ba324411e87e51ac611d4649853f191a38b46c680450776179c3ce81cd04ad179e2f3814108c536363ce8d0b0f99358e1ef8055168a064c62e83c3078e31fc6468cd90072355e68b8dd88fcb01545a28169190e399c5e5819318ba324411e847f0f3e355c1e183c71a161f946464d5782d2321c23f87ca8fcb38b43f644e380aa2d141ee83d509c505a63f2816907b60f546488d5718fd05a602a8b450fca10bc2358447032631742938169008a278c1dc83bb17960ff42518d57192208f437985db192614fc241879f1e2a07342b182570586102a379c5170de611426abc055168a01144f18bcb0776064c62e85350a7214646468c930b3e286c11c87a4943733c4679807682d31f9423584470326317463f840102d22f2c01c8a1119ae324429a8539191a324c2cf87c90fa2103c15b8d2a9423197435a8dc2810f021c229416980aa2d1401f809103ba04e45fb840f0fc605a43a48109173d1f962238055168a0f0c1f383c718fe32341ea84010fca370c73083af179632440198091027214e42078c9308e21f8a3f2c055168a0f0c63f840107aa0f1c64684470326317435d8663142211c46498539192238b466c8bcb007e02446dd81391a16103c3f24a118d6e1b7402a8b45078631fc20083d507ce111c3f18a11081e2fdc0678de8942301545a2843308a6047c0958d5f179503c621882ed01e2368c50d495586660e5a271cbcb13c631fa26ec42f1dbd09c6087807e838b0614669415d804e39ca077c10100f50156077819318ba2e7c02a8c6f04520574646853f19260db4508415d8a4e064c62e8b9f00aa31bc1148d5d0c9a32ec0ae8c911be22f2c32885b100a6363c0c1cce900963c8a0aec19318ba2e7c02a8c6f0452149c29a8539191a324c1b6895480ab2e7c0c98c5d1b1a085c6ae86550c9a1a0c65d805503a6076c0ea8c8d18920a9c018815d038a10c41388bcb0a6a32446698501001e060c34881b307ae13742718c7f13eb012c1dd42719b7a27d20e2cbf702323e145e58dcd0472047c414415d973e064c62e8d5d0caa1a0c32b842f0a6a3244669850107b6355a02acb9f0326317410b8d5d0ca216c43268cb701de149c1368271046e08bc6b18239054e00c45e5804b012e047c02a8bf7023202740e28a2480ab00842188f7d0132001c02a80d5016602e407f811b07e6308c0ae8e809b1b36346ea8d638a4e064c62e8b9f01de0084029821d1c7e09b4328823b0b6232446c78d629bab2e7c6c680ef03263174293821d04da08dc11c8eff179536360c98c5d03aa31241538031173e00840c98c5d1c7e1954341821d03a6076c0d68c8d0306334c4fa4d638a6a3232676c04b003903be344864f0326317471b8b9e801710c417680f1001603ba1e6c36d0799286e2808f049423064c62e852704e209bc0ed823b191a27d629a8c9093d3012c38b83b9023e0ff422949e789821df24f1c3c315e200b437e47bd808a01ca377c0391bb11b1620087e28c43092477f45118bb6324a26cc0df00ed134e5cf822318dd12ce2c383fb0169064e1f2819287631aec3318ebe8327134c1d88b450a7a32442a28c930a8632340c985270f7a188463f83d7094a1b1435986b90c9e1bdc32089e3050e12cc10b850109b214440ec85d90bb63124643822d173e31bc01086ef1dd22f2c231813f1845278e29382371a16145c4f18607142118863de84d307622d1429e8c910a8a150c0c989e704ee2e7c4f48bcb00960eec6778c8d0c4231240ec82210ed118866498c8d035e343c2cf862093d3008411b83df006a35b432d865d0c9e16c403d8ef301fe308c6b1818093cf0ec45a2853d1922279c10b8eff179638c45cf49e78f7a064c14347bd89a615146498543191a33d42cf847514251eae0088d8c8f43006424d83ba89a715146498543191a167c26944b39922323463f84a50d8a1ae437b83d70a0214442ff8601121e27a426784b30916279a269c3e707622d142a285430326134c13b827d192632343de862103b2343c6768f508c431fc43e086070c262034310880a89a7) (ReplayFast.packedGroup 6 0x127c27b40158032005403843bd808a0ef2827c55f0b9941366d7828ca09715641fd4e0383da1eac72c46819c061a026e8cdaf1ba1362e01880df03da362c6e8482986ba0962143c0351ba6355406a81d302f220a41434d3d806a34f2824c5950a493ffe1538ffea08f0a5c14c833e9ceb0f0473a4db9813a36e226cc3c709b13ffe7ff8f88a07b11fc81e504588fe0fa2821c3c701be01e2820c28d05120e0c119502d870640b281fc5930b2a18f27d0c22d1f4140f609d817f018e118281dc545206940e61168fc0a06f0f7c11f87118e2201f281ac48307d140ce32e86b51b8540c61e287bca05f00a41fb81131a3140b6116828e826337a404e81311b71400608487ec9fc713ec27c848b093d20a608f823710513f6680086a4841b0bb4083820d1c49021611b811f01093dfe0e58f109ef30a9c7ec4e5d8102124472e440982363de2069c0d3081215441f68fe31efe046c156502b83aa017c0ae4ea588263a92814c10102bd409e176820c9fef026c7fb43cf83b60f3a812c1890039408e0e684b89eeb13f47ba502185ae0b3280fc6a91c2532fe0178cbea03b012c1dd901b9dfe0734798444387ee110c77250199076244a80bc6a51dc91b463688f7aa02b027c1fd50138122005c05982d702f1404615280b6a01f157c6b08466a01b16642ca8464a01736a4784829705ae19da804c23b0a0206146f94e399c721a920cac493043206520fec1fd197201da803cd43077d3eae01780e51f5540160e08200a0070d5c1c950018d623a62749c6671d253ffe00d8a249ffb10c476e4ffb8c6a0e5a005c10b00153fe625883be9fef02740a94ff58d4e3b927f9c1b3003602ea254c0bb003606d224ac487092a12a27f2c5d50c713dce0718fe49d7b000c65b8f7285870b0c75e4ff18ac6125a7f7c297053606ca7f6c29d052e02e27f5c0031ee53fa614b829b0aa6159424b81b29fc700b406d809b01693f5e2528fd6887f03fc21f41e383e2078c1664d93823203ea0a5c14b1b263f8a7edc4011fb53f9e06182cc9fcb0a94512435f86be0d0a069c0db0136034a766c3f7086204147664fe39f46054a7f0c35d04a1052e017803f02963f826c9c02f007e364c6d34fd78a023f5a7f0cd9305993f7e0818d749fbb10c4082843e9fb7048c2198452855f1a5c1574fd9813a04645124f318e2e3cc477f4fd78476144a7eac35907213f4e23c836f02c13f4601f802f1a953f3e01f804b07913f36122809506b20a2a74bc1ab1d2d39160098e4494cf299c1e084b49f971fdc3fc84c50ff53f26322811c9f8f337c0404ed7808e3b5a7e2c431021211027e1c5950b3204fc2334fc1854e046c1c183469f7f01246d94fbd848a02527ddc04b0e2e04e46d94fb98b2e166402583be983b044c60e4fb787da0fea68cc0811a320e92595c245027a023a416c431085e2caa37ec0df1b3d06560c2819480d701ac77f824504821c5c01f802d1f46367c6a580e31d620a542cb83be80d73bfc12287171ca200fc0fd81f70dfa01ac1dd83b90ab6033c0d346fd83ee07ec77f824504821c5c728803f1a961bf414a83bf0b2e126c4164e91830a3a4270cc10f1c313c661eb8f189e970a9c6bd81af01aa3d2a753c42f0a023a9a7dac0371bb13b6601f8ed89f670a7414c80fa9ee300c40d781b503a6006c51280bb01aa0fcc02e8db71ee13ec61fb8d1c9f5f047c2ec84549f5b05240484fab83e201ba7d4c2fd06ba024a7d3c09d023200c415380ba9ddb04fc04a4e1f8b0a0ab233bcd471c3d0a562cc80cf05990a462cb8eec832f0a541488677032d20b601f872900d620b27d2c37f051d3e8e06d8d9e9efb14a47be4405819610120cac02b032919a608286688ccb041433240f1843603c2765c3d91d953d7e1ed8f5e9c2300ac7084e2d804a366a206c599081933361e38ccc82ab0b3c0aa45e78902179a007c6091c590036007800c9b870f646e14ee980423ba278ec02d1e39384e0158e1287d7008c70943a187420faa7c0c3c7199d1a861ac86a09eff00b47bf4f33805e3e02787c3d91e6520be1a6882e9e03031c7874d53869a3c0209bc1371aa5389e1988e269a8716646a14fa1854e06ba7cfc80d0f8a18344074f9d87060a3a7cdc0450786330a7ccc0c302ad3e5e10e8d1c9f2b04c40bc4f9383ea01da7c8c42f08a53b3e0878ecf1e553ca61108df2896711b47944405818e101425944ad805a037c256470d8e1a147a6d1c02f1b4536361e380790a8607ec6c683e89f1300c47c442f1822e0bc409a80f49f1f11cc20083d508a5359e02283c31aaf00b46b34cd980720f646ab8cd8998700bc6614f8d85d216b27c2c0291c7d3df625287fe9ef70fdc6fc4f6f9a3a1a943578cbb0c9602fa7a8c0a3003939fe01a8e7e9e6f00cc6cd4f23821e3602053c1850926029a78ac5790b513b6e11b8eda9e0b00440494edf894a1f3275fc39f085e0f543484e99806e2d7a739c3dd1d8d06560ca83a68797075410c803500460f2a043c12707ba11bc21780868c8b027407e43cb80b2191465d86470cfe0f2a72ac54307d1394601f8dc88fcb00fc6af87e51b751a860b58394853f0ca43504155853e05547604e37813a03d2718c04f1bbd2d7e1ea8e5096b32d645af45a385a6168a716c56b09a2168a714c4ed19e50a7e2b7829e9c4f0b5c703c5810559375631582e319a1)))) (q (q (ReplayFast.packedGroup 6 0xd1424185cc9327264c47e84c913292b5621783f702123c7a33ed077005a19f40f68ad5042e41ac8378e771d412b5633e81ed005a41dc0148e5d1052020432886a9074e12447f78ea1205e2ba233ecdbb048a3a1c76b867d1ba23e54758467d9ca236ec11b90770cfa3a1c0878ed7048a00a404086550ca21a0c3548d9d19562b52743ce511b7608dc83b867d1d0e043c11082869d2311cc7564e879b76394411b90771d0e19f256acad51d613a1e014810f18130204143839d0c9a194480f8c089cef088c5744b11961e2c441664e6b8266416a701c5db0fe932ae7098e91195536765868e1315a519f68448c0b185e19f46ce4dd184422b4a6d1cac5158e0b326cecc0b1d2230d233ec67d1c25366e06181529b1703f407b811705ed353e2b184b49a1311642054ca381fa03dc1928327051d13de2c985970a96155c27b4c418aaa3422604ccab1d4e328a5f7c11b054e0cfa24ec58307f6158c24e4bbf897e3c3a55dc8291b0122c6089810917dd06260c48fb08da3088c7b844a990ca22c426488b4845700e470841eb83d6078416641898da208ac0188217035a12f425481ed157639dc2488da30f5606bc0c481871f3601bc25b80a9165f1cec261874e9577085c07f9093105112a6368822b177e2aec10b84a91f3a00a403d86510b62088c01a8d9b18352aee10b8bbf04561b4425488298226043c60d44a9873a39ac1538031005203fc55d88290c8e1a9c1d383a509220fcc2544abb821e2cc2368c22b0062085c0d684bd0da2037c0f68e031b1641bc03b8491055639dc24b80ff0aae30246e88aba8da306b410b8bbf04561b446c08b2f02262d02597c223006a3b9408486a517de32ec7778c7507ba3a1c6f446d1897a046c1c18fc1054e33f4823833f03c216fc0188b2f0036027c0da857d092e17341fd85570906415c36880b6965f02cc05d857f07f617342ac848320ae1b466e0836302f908ae110839d1cd608ac0878c0a850f313c3688de284572efc0d682870456359c1108c41189a044c745422b965e36841158b40965f088c6204287977e06b41438029042e0e0c08d80df02f2047c70d802d097a359c597847f090633cc6a786a519763b548464d4f874a384c1f98c53016a167c6a18739082e1f9a143cbbf21020e0c08d821700523b9435286af1976192c1434bbf9a9e2efc83f810f1cee12446ce8b2503da3e847ab4d9d873a353c5df810f1a360fcc73b84911e5619442d8907f042e3d2c7ab4d4f842e41fc6a78b251c06362c24882a71b3a39da6a7d07f042e3d5c0d684bd02360a9c67e81d31a9e00a41d38e770d5e04243258bbb20c20172849c1ed19f9423e02283c30771422e78881cb0599420e1118c7a9db70ad476d50378f120a0c3db4f9d84462d027abc223178d3b6e15982589cb7027408a80fa9c37046c1c181809ad317146b44a43880211c42ed8a429ba3037c6e88e5a9ba7140481b41ad835a3ec26cec113178d302601680df210d2f3e2e28444835b088c0d64abd806a043c6ce41e79c3641e20d6cf23042e06b40f38bcf18322afc55e81fb0a860f1c144828f06ae3a225e7c2171b1a31da0f3c1ad183631dc10b854300522f1c5a08ee51b02042476d8bef07ba3bbc63a41ad835a079c5e781ed21052f3e10b8bcf02362cba5e7c1e7185d2ef60e38f88965f037c1c18f9d00ee2aee1f3818083cf00b410b81fb1b1a150c1e38f81199a0a3c27c8f8906e60dfc1688221157506b60d681e701fe046c5978bbd0fda39dc0e98491031e3e8460441e7835a2d3c5e78029211e074c6db8a40835b06b40f380ff02362cc43f68e7703a612440c78fa11815079e0d6854303ce374c0e981ef0fda42020f3c2171eae07bc845809d21120e0c178904703ce3e561108ad483cf079c6588dc11f29422e084908aa12304245eb4db79b6e3b927abd0910359374e10b8f9d1662374c3f68f571ced42462a182171f3a2cc46e99088835b085c5df81ad20fd423e10b8cfd210542361108c4ca11708845ef50898442302a843c06f1b5e0a3a842c6af0c96366a76dc6a50d5e32ec3258eda9ee308846204d4f89223dc2414c0291ba6074c52041ad854e00c40f781ad030e046c8168d4f07060cfc29b8828a10708846284edb94823b6c6b6508184422cda83fc22117813a2601680731d1201da83ed06f05120a3c1ab838b072941ee72385ad0aee06ca83cc2cd20da0a341ad8522a0db090c8365077807e41d60168ccc9db33b6415b82b31d613a7e1e38e9e9cbb08b40148cfd1f4203fc72e507382323732838c47d07d113e62cb859309f140de0149036a0d700bc0f6906f1f423e24750848d20d541be14b829b03591ef61e187bca0db091c166506b8a96125a834ccb10511419e1bf828c9c0b19440148e04a0430a5c8104dd380523e841538f890922006c1d38a250d5e03543258dd299fb00c41538fa11f12006c0c48cfd01754196358864ca0c7344c03d506181aa3de282fc5d91b32180430387f09fcb152c2aa85951fc9417609980fca0b7045c0bc449f8a96155c2c9849f09e120ce7118f03106615342f84e259d4e044c71250599d4e405a82bc38f0a8a0a2a6dcc1151b7137ce2198df29fb33f647724d4f8706353a82ac543078e357c03c816d07d1414e2558dfb1452147c386840b0abe17b2348c3dd0d21414622b851e89ef) (q (ReplayFast.packedGroup 6 0x193c0ae8c4901be046c0c083810d7505ee0328d67050e06242ac8029046e378c35286ab0d5e32ec35886c119ba195c0bd86c712e233045dd8109043a02024b8cbc5087e3192363c0291bc61a9436086ab19ba05ec74580ff0226037c0168eef013a060463a8d2d01f51566630845387ee3e5a143c0650052359c73381dd1abe0a1c64c8bfd08d62b52143ce67027200fc3e4806b0052378c35286ab0d5e1b0466e865702f631942298b0b1612020406f8d9f044e078c14344539cce03fc089810917d62ab45578e0d01be07046cf417b9ef603fc1fb846b085e0f5420086c702f6114a112cd610ac612da032cb9f09da0fa41e38d67046e0fdc5d380651e560e8c3528cbb0d6208945ab8dc30ab110fe0468f3f1e99089611b84ed07d20f1c6b3843f174e01941cd8f2b07ee0e8c352897101be20ec3558cdd1cce07746cf81c104020b7c16c818101fe046c6cb8f7b046a2e4c4898b7f044a2e2a4b8c3f7144e11ac4b88e67175925c63588cbb16ae15660468f4d023e0ff42308bac80cb359c27683e9078e10fc03282b505663ca47d5406589da0fa41e380651ace10fc06f85590d7501960178d4b00ca3fa235dcf57005e37d40e08677049d10fe5d3806b16ae3e74218843e8cc710c4235812b1c1d156616585590b26296c6ac8970887f0fdc11b8a9b152e2ec43318f4d0dde0ff45da8243048e32e421f8dc3175910fe54b8a9b08c2380408f813b176e023416684750cb60e24366843f0301198e54b8a9b0d661aec353866307460234795811f01be39646d7817e9f3b2d9c7ce8eef17593e76235842f1c1e3e5608f8de89e5b00bc796806e9ebf0e6c7958a029c53004c00b807289db037c27648278f920942276c3e31ace01dc0e0827b1eae38a4276853504ae399c6af8139081e209a770ca5b13fe078a714c3e31ace3d5c7148ee1056e103c7338f5f00ed3b862cc80771dc200bc038804105a23e3e2b38d609ebf07047ab827b049d38a61f180771ebe14e471488269ebf3d5c1f1807704f635e27abc35706c605fa67fcf571ebe33fa7b9cf591f3d3d7e7ab8f5e9eb33dcc67f8f571eb13dce2fe86050bee27f27b8c56319653d7e3088a729eaf185c3008f569eb317f42fa89f89eaf18345384f4b857e159c205427980ee05e413c82df20053cae7958bb09e930154795c49317013ca601f824e9dc309ec8024e0d9b82351c1c081808ceb2d7c7068f8e81f33f2407c42158cea085276cccbb19ad1a1634286c29dab3eb40a4814b00923f8404a4eb38af216ba758c14908c537762408ddc9d5b3b94012803521093a860108080891f072424784b69d3f08648044e9180d606b2707c3dd0802383c7a640c7818e0ecc0738e9d096e018c03481c90039377e04e8f7314b627fc01782d11d22036c6ef82cc9d23027441d8f791eb1296e2a5904a93ff159c2a983fa93e327c44ff89ed0c0a296a112c22512ad27fe301861b13fd27c630b86150bfa27c2548c46b1521031606180c501213a1e2fa87c29c13417c3fa47c981260d8c048407b821201ea068cc8718fe100406887c88edf15e42d640d198fe2e7c6438eaf081e37a40688bf71aae04245a280211c123a62132c77b0ede09943b54d89843a09c2342c66d0d0a362273bc299053a4172732c5530ace0a5c14e83fb0175364e0028cd2959f0a6c14b82171b262b3a0cac1d70329398610e8dd299db0a6c14e8cec9cbb037c7f64779898a13443bc4e51843a2a5a552c23b154938ae2f88636954b08e45524e2585320a7407e8ab49be7088c6e94acf8442088c5674db181ae1cba6c9c0310369322605a82db017532161118e24981330245bf42f3813a0bcc6c94c47813a0472612c2e101cd307e111808097f305242304b2b85d603f257ac6f71ebd2bb61eb84011d32176c541c6b70dba114233ec14901ed052e0a4864481a702746c9406b81a6052c035803f1cb1083e0008b5e829701ac0f6802f029612f47f48ea0829701ac0f6867d20ee2bb46dd8d5f048209140a5406b80d6034e33e8af280d719f4728820f15ea034c107867d1ca201ac64040d3841e19f472880d31742394433e8c251db232245418e9117f1083e107803f005a352a107c0d3041e01ac33e8c7e950736ec6af82411d65034e76c802d00d600fc59586fd1b621ca40fb8e2b01a5293e0138f488f2333c4527420f805a19f401f820f16de36ec6af8ccd0482091408f8eb1173a3acc76b8b6115062e6a107c02d00d619f401f8e511b76357c66682370482091408f8eb11dc212e47598ed7188e1e446228c1f17e6009c1108101041d1e4625287910442301c5418bda988f0f5c1cf8c4717ea32142808185044237ca724c501030a3ca26ecc49b031639241df4d9d94b633c44224a8388662a0a107c0810a02195432686830d62083a541c4011f1e3834730420f841e00246ec47f7818e103a33ec7f703da00b433e8d9d1fd22a6c5414d9d9d3e1fda541c03f1b3e3e8c0718db28fef394433e8bb500d6394401f802d199a36ec12084b9073619f45c08ba71762129424987f695032a0c54082cc9957155c0c54c098bb62e12081cb9502062dc233ec03f1b76357c122867d0272302472c86fd1ba23e543944c099abe19f409c905503ba399c6dd8245048200a401f8e5101be396437e81f704f209cc6208e6505fa302407f88b10302) (ReplayFast.packedGroup 6 0x228249ec93d061e0c7443084cf113924f649e830d10e6133c46e493d93b6130c486491790ae0a0c4c980bf10ff21fc18e830d13b12266264877690ff233c44c830f10fd07260e485d68ae30b6c1aa857118ee0ab242bc93d129e29944a38a5e8baf073c5f5457186aa0b6c14b80a910ae0bdc2aa85d705a21bb2287c43b08721f5224ac5710a1e125247fc86d11fe0c744a548bf917e1f3426488ab142610e451048bf922e218c21b89148baf0b6c1aa85d717d522e60e58bea90b7216c54381111511216e0878113157d215e1aa8dcd05e9215642a88571172113c4644857889a112c45f485590ae2154224885a998301240484c79809209040474c778a9a0bda639c7df0e9610d43a347df8eaa1f7c21b87f298df21f4443843510f5175e0c385d698ab3a5c70f4c1b85b60a5c16681bf838606fc5f5c0ab1ea12ba60e18ae88dc71b8c2b585b70b8d2f1e2db834d1dfa3ae439147038e063c9255ec02115792e5e0878ec2972706b45ca49e580720f644f24b4188022a0c6e14af59de6043c6be4aed824e09ca574c1bf003926f61fb89b588ea3c7a33ac39d1d4d103e38b8091008e103a091c4730866048c1ea8fdb0cea1b640038e9291ef0bb45fa448d891a062a180c9bd060227ba367c9b5185d11161fb86cf088923ae47a88eb0a1223da52ec5630a9e0fea4a3c4c7128124f649e8a5d127e13044a34a5d899e132452e493d89a21314265893c936b302c2498c228e4b1bec39249b180a6039a0c8c19118a11fb60ec87ec810f0f740878086930b3d4c6cd4983804237da1f7c3ef01f50fae52086470d4e0faa125c24b1b4d23a62db85c71e86349a473c29705b20b322b7c3651c410c6e18d830f13610a862b782a11d8120864108c3e91cb23944c188e7089e2642472c98511ca11244744985889611344c2431386060c6418989b495cf0ad416380e695cb07540ed8c5092b3088c4ac4ae38a6a39d256ac22d1e75299e0e68a6695773ee47dd4219873e392a0e2c21903892ab604e8eba943b00b472e45798af23eda007c2d3001d034606780d08197032c74e46f387b61bca4b8cfb5094a2bd435c46a98b621aa46f583a6817f02fc637495d88ee3a0205fc0bf15762e5a414c12108ee0fdc2188d851e3e3af436540bf943a2f1c4ae8b41006a25c462a802515ce2b8c1fb8ee510621a943578cbb0cae192c5208b9703aa347441480bf07ba31d24aec3f712e22e5c1ce895d1a3603fc45884ad149f027475d8dde943b293c50e8b40949f3b9452786af18ea195c4148b96949f28745a08ee50d56337435286b11d323dec6398717026622c45cb4a1d802a36ea4b8cc6f143a2d044b88ee50d4a1abc32b8b97073a0624779804b183637247b28c791d4e31d250eca1d18dd25c66378971168228760358a1c92e331bc50e8c6f1dca1a943588c731fb231d45cb89711d3631dc60d8fb51b7e31e250ec189172d021e76380870c9a3be2504c0291cf92796291851f046e128c7214971831200944b883c118e600dc4f28c1b1c5a37dc3238c750c9e20a64148f1693cb2ba457286df18f23b9435286b11d323c6463a83fd08fe25ce09f846092e3150c5748ae507d211a455d847f0dbe40ec63a8c7918f63b9421783db0d4a2bb436089e918e525ae1e08e5492d336a47848676905320a477788b092b3087462a482b9dde2fa23b7c045197d1c366e48047049214dc7e690688d8f37246d48ef48d772014679877a8d071c3412744ed9be23fd432d43b186e231ea17dc52b047a33aa13cc6550d06393a139c3df1d8906d61d886ee82f7167c63d41798336398a068c4591c3902c61e380658a7e40d200ac01501a201941f083e50906037c6ab802d00ee005c01f804309da02c407f81750236174c0c4817b1a4605e20bdc18900523814040817b18f502c600b802d01be02cc05a82d9016105ee1148c6a802b01941f0801501be09e403b811b04e608c20bccf5919fe279200ac0d100ca0f841f2847f0906359c06f8d57005a005403b8017007e010c020840f09da05ec0da82d9016202d408d817905f636344af855992d225cc20a896a85f70fdc7af417983da07d45d88bb70a5e2e3a058c29701be296c0588178836b00b406f80b9016620ec0ba811b022a282c17d855903da07d40da82531a1a1c34770455992b22e5a276ce4705ce1dbc05c417985a20d5c1b18178883b0a5c16c8d4684f301941f080df1aae00b4732827900ee005c05a83630166296c16c82d084f301941f0848301be355c016817904f2005c697433f84d61da2143c33f068e16fc17e424381be046c0bc417b81be05ec50e841d105507766468c930a5e3172068c06507c211fc6b380d082f7355c020840f141102360898a4e80cb05ec03284ed1ace31fc0ee824318de037c0168f57011a045404e84ad0302161c0598ddf05ae0ab2046c0df1eae2f2c11b8bf70cc6321c046846107fa330468b8f4c811b00b406f8bcb02262bcc5788237023e04ec046865b0c9e199c5278f3d1892000c0f180811e5a085c843424398fe399c6af8139190e103c23586c483bb05ec6b38c7f00ca13b41f483c704862f2c73381dd1abe04e4643840f17ee11ac2008109023622e2121cc8d046e0a1c1c18243011a047c6e7424395e62bc432e86b50dde324412182471972386a143caf315e208dc62e8cc10cb6))) (q (ReplayFast.packedGroup 6 0x31a081c10301fe15c43324103898a1de4047810306f202ac05186a10f622b84558810715251ec616d902118363dfc14446a187c60c42262c543098906c60c381b0898b1ec407f83110ae20b6c26285851c3e068c27287b30aaa16543f585d50c6e1a8471b87fd91620b241628a8102162a223f5c31105b61fac5f547b385b61ec42628e1f03461de41448357117240823d8c0ff0ae20b6c14b81ef055a152c4558cb0898b1de414b8291098a13cc2718dad1c8e061c1c544c5898a1de616d8ec90ae2023c141877906f205ac1c787b104fe391c3d987ff02160b6c5b287fd15011ffe0478a89172a40843fec1c909e51ece3bc857106f205ac3d880df042e03540898109154e2ca4810802118f234dc5dc47b181fe38da3bcc0ff0ae22d64332c0a301f50c462b88311015219941b48745206e0c343d8420596aa08145b24763876a40842cc900d160a2a4c11188e48ccb02a4188808f0ae219945ca87630a8a1a823b1ce3717da04243a246658a860c422acc87b112a0c3c45b448b9e562e72188c3e906221614054857b0a9615c414b855909f6122c6584559811e05dc05480a30ae20b6c073806b018e38dc2ac4311862205dc1f4444f8fea1f8c22787628ab3040c3a241e197ea31b46108bc911ee0782262c93d0511040e262810316c913162628bed021a2f52262c10702023062188c3110ae202a41ca848b91561d121dec5c5017d0dee46c88dd0bfa2382188c2db055a0c440f680e686230b6c05180a9011e15c406a83110b32165c27c8ac301ce01ac1de80fb15422a4c57d8477156239f40018664863b01ac0734311852e0dec7448e7a840b0bb40f0c12110a5023e25e84eb011d06a64568893061e21e20a7c14f02f621b4262886e82f71344468414f90e2235c26388d2818f0d6448e408f815a06a404780a90ab205ec0a781e10916081416d85710ef20a0c0638297063a174c2cf84a918f622ac18890210992166441b446588ca215463a431d897a0b241608d0505a201341e443118622107c4bd831d14650c46528831113a112a6254841f11861324434448b8b0a122c786414f811e161425e8d11015215640d48627071e0dec0bd820505b6028c3bc80c70ae2039c035806301f634145ac814f204216648068855161505ee2ac80a90ae206a414181e1018e02b43d9817b0c5a22fa3d9c205097a023c24587b301463a5a3d9c597039e408425b8379008a3d4a0bdc7b30ffa05ec43184c9114d1ff64e384c912111ece47c84c912dd05ee186817a8ab3023c2c280a905b615c40d481e1018e02b43d985590fd7018c35145598c6a05dc1ca82c1097a039c0228d0d0ab23fc46b045598c6a0a0c3f585590fb2132448a4559882a27142cf8c7b061a15623f5c8a309511ece0bb82db040a039c1f38cc2811f15c410281a905060784063808f015a0a5c3d580ab015206c40c383b50ffa1ecc0bb8635072a0f9c6618f528f671fac3d985ff0ffe107c45747ff85061ffc63d830d0f1d1ffe1c7885b07150ed62ca835b204106a63bc8205018e0a2404781a91e8a0782028c063076a0254028477983c2031c13e893d0ef213443d2c4c90ffd1de63bc877a83c3031c0f0827d127a1e9442b493d86ae165c0e690208f4b078413e80c7097a0b6c14b87a50efa2014400c4c710011e962cb906d19dd07862b887b503c21e943ca491d81f6053a455c35906f221fe71b8b588f4b082c3d246a382ee039a0f0c0c7040a12f416d8297033e06a4141891d10ae165c0e48beb076a41e425c40c7840a07b473d8205034a0a1404782db052e0de40d38fca811f081425e8571015a0b6c14b8491011e0a1413f81ed03c2031c0bb837902d605c41c781a711ce310480685ed0d4616642a583c910fe13042658a47083e28ba43fce37157617444a380bf12c60c7418689de818f023c10281ed1cf5023e43f8491040a023c0cf82750506215c2cb8beb0392018c1da902100a20d6404a408f840a00c4248820510fe22ac04783e70362061c42b859720f9023e10284910362061c43f88ab0ae224f4350839506b60d5c05484910f56023c722902505b603d44a584bd018e2d644a3c46510aa31d45d681891916251c5f9494b96b22cba4a3c2ed128d24f645584910ae20a5c1c5859710ae02a4316885b13b22682455c49106f224f4455887e927b0a0c42b89178b2e23fe0e49020915708140b5837909220b6c14b87ab01220f8c42b82890b2e07348368258913317d449d487f8fa2133c3b846d190c6133c455420585b60ab42a7854b0152389c2718e1f097a15c414b891720420e2c1ad88ff042e081444c84b71d6a2fac1da891d017e1b447a4887e913324f444c89d71196297c5308a63061a17d463d489991321fea49ec93d18f6252c26189e692972004267894b0bea2532102c2db09c6387c25e8285040a284c03687cd8d46286450a84c5142d1a8e35187cc91ff0b6c2718e1f097a23fc142827f040a01b44b64a1385b608140308a2091ff02a416d82ad0a9e389c2718e1f097a23fc25b8a13123a0ed4510ceb517d5284e1418eb517d60ed43c448ff90ae0a0c47f8992934322142608880922f02ac05482db1c3e138c05185711c4e2ba40e488570506245c4ec88ff817e258c26084cf11fd258e4d088850622258a4ecc93d017d253e46984c310e1251e44b889d0bfe) (q (ReplayFast.packedGroup 6 0x18941cc4067815a014419780c70662019c0e48b7280cf0144190832f00ce031c069874501eb04145b340c785b6072c0bb80e700ce014419781cb02ee03d419082db052e02ac05182a7024a031c71b8745031f043c848412580d600fc09283770c6a063c6648092824b01ac1cc82c50fc903d603380eb8af6164c02882db052e13ac2d6838706ee039c81081e91d11019e028832f06620b6c033857b0b5a18cc0b440699e562e7a033c051065a0b6c03480670d4606fa033c06900ce0144196832f06420cc403680f502ee0f1c1f383c3014603ac035828901f624f442b81bb04e903ae16d839906920d641ad83571c6e0492034c0eb03960144196832f06420b6c0bb86a300da01a41e383e70786028c153882106e601ac14480fb127a215c0dd87b083970144197833102d1018e156806281d70144197833101d607260bb816881eb31bc07a81c9131d03d621d843912ed03ae12d806700a20cb4197832106620b6c073839901460a9c036834906b20d6c1ab80f5039603ac0b481e1078e0f9c10686a10e7d083621d819b0fb6132c3eb41e18efe09743d341cb82d2096c1f381258f261e543b484d10249019e028832f06620b6c1c380e700da019c0b441c9886e25fa0dfc78d0f2a107c3c5406780a20e1c1bb863500a20cb40df82a7122e215c628832f0642034c03341bf89e60a4447f418f89f6069c27841258f021e5c3c287950eb21e643b4856b0bea0492075c77d0ff603ac0c78bde83772b0c5778a9315622bec5048aa08357087441041a982ee39ea0d1c2a703162faa033c0670337066c5b2810f17a9067e1648fbe833704140848b7082e32c6c5c681d916f105a61068c7281d71d4c3da80eb0ec9019e39d874d031e1cf2031c8cf115e10d4460405180a206fc16d806300a215c414b806702d2381c05580a305820e440b58171030e0e4c311817705920074026819b08c638dc0e5419b888e1fdc0e1416980ce0b6c031805105820e440bb80ad041902a61a582ee80cf019c031805105b60b041c8817102ee02b4225874a80cf019c16d806300a20b041c9839102e206e4164857109c605a4318862b031a061c27580a917d6023c0cd86650eaa1cfc3ab874d092a1d3a0cdc4f51d9206a2054c1870bad019e25e84eb00ce0b6c031805105820e440b8844880cf12f416d806300a20b041c9839102e205ac0bb8571015a387c0d18ec90356028c2758e3100ce189c31681bb17d6073c054846318e902a625485d080cf12f427581c9029d014618e84bd09d60c7405480a303c2018c16d806700a231542244051833e078405180a9063a018c0338359033611942b980510621119616d857103c202a418e84650b0a387c76481a907c615620d4c1a9017d019e25e82db040233e403380611cd115ce2b9894f119915ce2b9886b098221b22b9c4c9099e232a232c06308c9156625e81a51a22053a18ec2db063a16042ac862b0b591566031831d08cb156423280a903c202b43a5841f0e8d15660bb862f072d11960f080a9118a078405480ad089711943a3431d863a018c11841bb888e1fdc42a4125852616340dd82d30b461c1c38f86430bbe3bf4092812904762f4218ec0a903c2066c1da80630ae202fc2b986d1089605dc18e83970be61d7c2ac8959171d156644488830a120d443928530889702b42ac8573089610d43afc89f0416221a368c0bf04360784054873c8d43097439d466589ca13aa2e8c89d11ba0c3c44245739116224418788768a1f15b42b988dc898b13442d14465883e1d4a227c60b0bf2237a226c8dd117a105445b444b912e1fac46344498e9a1d4c267873a86fb02fc10d8b8e863b05dc7fd43118da222920f0c19f06b215c407f8e3703c205dc5ac41e181fe067c1ac857103c221fa156c2ad086e10e451642ad944e10ec525420d81fe143c3ef41e18ae20ed40cf835906fa391c056846301fe38dc0e581c3196615442af85d103c21f5421d87f283c30784226880d083e1f820f0c75f083e1d920e1c44f03861d9c22487608397339c63a41c3889611343f4419f85b6018c1c890210ae205ac0b88e3702ee0ed405687fd201a164c2cc831c83370ed40318571015a0b6c1ab8391204205dc0b581710b32164c8068e370ffa0c72083c2230419040e0b5835902a5023e1ab81cb2041018e3ff80a902060c4404782db0336018c37680e706f2041c13f81c3183616642a586a103de0ab2083c31101521ffc0cd83e305b6018c073838f1c8e0de437680ab020e028c081808f0ae202b40cf81e11d921ec42cc85951ab20c763b1885508ca0bb455741e18dda13141da902108c6166442a8664833f0a5c70f82ad0a96408402681cf0639066e18880a305b631545f581e1055a066c0cf818707c60ed41448357127a09d428f8599052209641df806b07910786155854b05b6028c055831103c2039c1bc83e304661ec20f0c5710152041c05182db052e152c6d980c70156040c04780df199a0782063c16b018d1ffe1f083108fd70c3c43e47b38bfe2382102c8c5118e17d446441e180d60784748820517251de60278ff886f70dec30485f511b509d605180ab04ea0d5c3d84763912a227420f88968d430ed43b18464840b08145b8466585222c120cdc19b17d5131605180ab1c62072418ec4f30791041e2b882db014602a471b816b063a) (ReplayFast.packedGroup 6 0x2a5c5868a7b154608e4674406780ce01b629e8ad880cf14d42938a9700ce29ec15882bd04b6081c5868af1014e33a456982371e0a3fa2033cb0d1b762bc411b80291c7e33ac32a8ad31a9200bc13681d31fd101863d2880480a300a469283a8801f01441978331001e02b40b4400f80ce0b6c0bb800f00da069405580a303520184047848d0039023e16081e5073101b60bb806d00a20c84069818f01ea2dca036c06d00a20cbc075875280db014419782db02ee003c054808f06ae0e64056806d10ca1054433859904e901b60288331065e03ac0bb80ad01820b6c00780a9011e24f40a7806d064203a444f88d902060dec47085a3055a1c1a081ccfb089903a60288331065e03ac0bb80ad01820b6c00783570732023c19082ff052e03a42ca8cfb20da17ac2d981030c1222cc20a88ba82070bfc09285a281d303041bd85a3041a1b8c38440a980a20cbc39f806d00a20cbc19080a88183143c2b588b68153082c3a0406d80a20cb4197806d0e79023e1ab827d073101b6028832d06621e5c21d800f02ee02b40758051065a0c8417f88fb12fa258416985b700da26042fa808f1aa604140848b76811f1a5c391882f088e1212036c0ad00a20c841968961052603ac4be858d001e0bfc1da8cfb00da06e44ba88e3069602a406082ae80db0d6c22d85ed05e6040a007c0ad01d6014419683210be60e14314812901d2023c21d806d02f6165c0d188fb130225f44b0897b001e0d342838d8f0e0d068e21d832105fe06ec56d417b80da04a4047843b01d218a40288377070a17cc0bb80ad01d60cb419082ff204206e40d48053034606ec0de817b1216273400782d309a21a320bdc1bf0ad628f40bd8d5314621a5c49e872306a226a20dfc5b70b8e23a438d834d0e1628f4007892c837b041469c41bb84d2097c494892d1216240c2b5893d178e141c49241a391f626044be800f0b6a15ac092ceb90e1101b616d805106ee0a5c0d38129011e10ec05687d900a2028c05582db00da0ddc094808f01d218a42f98177015a0c8417f812515d24082092c43b024a1f844e1817b869a141c6a986991df904960828109150d023e0288377070a02b4033833105b6023c092892b034a02ac0518ae9204207fc2ab80610345049602882ff066205dc05685f30252023c19089cf0c5228fc092867901d628ec196897f01d20ddc16d826905a61344073805303be06e40de90210b2e28ca047c0e90c5218d402883770be603ac196832106620b6c047896513be27840bd81cb121905ee02883310642023c16d806d1391023e314805106ee03ac198817b14e6023c8108599082a2912047c2c900a20cc419689a505b602ac051808f039105ee07481290c5218d402883770be605dc17f834d0b7605ec38381bb0bba1c8c34b8d53020a04240df8a8720420b2405180ab0c5218d40bb82db011e14945ba41bf80a20ddc48b41bb81d6014419885090a0e06fc0dd89ad127a29aa0dfc05106620b6c4018297127a069c483417b8d2a1c7c0df40e9825218a431a85f3015a03ac028832106620bfc0f0817b0e0e1a5438f80e9087629c40df89dc81d328e44e585bb1aa620bc05480e9088e040c47741e194da10ec51a417b825218d402880ad06620b6c0bd81e10876249c0368a0483c318d44a8806d143d05ee0288331015a18d40bd812906ee17cc2d184c903c210ec48b8a2e83c318d402883770be602b419881bb146d05ee2b6856b146d04a6314863500a217cc05680eb065a0cbc190833105fe0b6c10681e1110604a4105888c8253014417f832f0be60e141bb863505b60cc4190832d01d602b4314820d03c2235c44188db11b216dc09487070ad624f40bd886f00da22a20bdc17b0b4504a61a6858d05261a5438f820b1aa620bc2ee888d01d2111c281810304a221640dc81c1025221bc169864283c30b6c02882ff06620c84197832d01d602b42f986350c5208340f08885110e22242b585b7069a0a44383871f0bba0d442838877127a2202148c885098a2174036887883c3078416d805105fe0cc4190832f01d602b42f986350c52083414888e1055a1c1c177887300da22b2156c5bb069a1c7c10585dd1122141c49e88d4852316dc2e3850f0ad622d20f0c2db00a20bfc1988321065e0cb407580ad0be618d4314820d0e361c7438586fb03c2074c14882ef001e082c447893d029e0ab2177c63500a20ddc2f980ad01d60cbc19888dd037622da156c269001e234c46f85070a610a46442800f110d078638a871f052e0b6c02882ff06620c84197832d01d602b42f983770c6a18a4106829103c2222442e834d1dfa069c2838880852321cc47081a7069a16ec2ee850711a9078638a871f05b6014417f833106420cbc07580ad0be618d4314820d052221d40f0834d1dfa24f4283886c85230b6c028832f00da1d12106c89b113e228444a889d0b6a143c2e3871b0e16003c430806d11250786105885e839709a426882d303761c3c33d86fb0396269c49e89db037a077c02986a28397134413485090a61072610589ae837f014419882ff069a16ec0548d53105e17740748447020623ac47a893d0a0e23ca0ddc051066215b426285a30992245c53441258b761a5438f80a91aa620bc09288f080db01b4351412581d2111c08140eb80ce1994075408f86ae023c78840c786b6))))) (q (q (q (ReplayFast.packedGroup 6 0x422c04b45ad845a33f22d5cfff017d168e153811b1449168641380928b3b044c084882b18e9004e0098f4e836f16842ce81b68adb15b459b458d9e063b9a2c2c11b017d160678e82d08af714dc12485310dbd15ce7778bd88ae3044c6b4456d80d62f02105c0250415156625285588a8315047734569a022247a2b3cf83029605247464565876231ac1b780be8ac317ec40442db82220b6a1d8c36b0761156601c855886e7091c144828d06e608ca0e8c2d103a10786327867f03c1156611f850106ed003e0078df48aa740cc38241f983f2419a298c5972091003e06d800e8a4b14742b7450f822a38da095c12b07ba042465e45098b0615a227dc5fb0c02202a27ac03907b219a40018e7c866b0cd411844f386ca422a267c7f9099e2012273c39f085e36d2271c10f1a722f5a26fc2b71afd0ae615c82c5072513262178e9e898b0ad416c849889830ae416283908977124c633417782ee331a254c2b7058e081a18dc053079106a629d81a883230e7c0c8431986320c6a063c2e3018d126e0709012801732dc005449989f212ea24ac1051051123e2c98fe4832f00ac0cb448d82223f4a245c45902a50c9e1938cf688db15d42de85cc8427084c62e4221973e088462444659e2a33c405c43cf879e08fc11d8bc288833f1c220444d82122fa2225cd171ad911260108d3a8877087c629443983b6083221bc029074a1abc32b8c1e882315f424b43eb87ee077a1e9ce831ae90f4605b901501650eee01a8830876f0edc1dd89910bfa26321e7cc5f04722f321ddc6030c2a268a1dbc99d133e17fc4c5433f867e1e4a1dac7930ed2098c3c0438589361b940d9437b89d624c405c437787ae375a15dc2e505750d461b4852704d609921a6c81d084210944be434b82ae305a1a4cf6307a50cc626f866a865f0d641ab8094865b033c684427f85be09fc1c940979d1e025a190c2d7065a0e4a18ec7211fa90c4628f81cd0a450bbe247801c85b711e45e742d38cb22902167cf49091506ae0d586f517010b061fb8f6c857707040de41fd83fa0ea2157ca5314aa18344f541cf8972342c0e78092855b125c42b42a18b32165c1db429385ae0b7c0d942918afe0fea142c1d500460832141c42f0d210a060f5828c80cf36f433086f70cba008401a8501047e0f7c03386a90a2501d602283c500e9055e10e8b72819b03340ab427b8f92054a13bc04f09620eea13ac6f919a5083601a8a410cb2335a105c1d907d507f672986ac83d3054c1b3852283cb0e7482c41e1843a364c71f41df805204242188f1e83971cec3a8826b0e85072617185aa837f0a9c0188ff2837b0d8c7f341bb83f640c205ac0b501720a9c08e41b987a211ac79c41af835e010c02081fc835f01c403981e9197106a61c78ddc834b2bc40d1ca9702522b6415e82bb05620afc53d81a301ce368c06b873307c211dc39a41a3831200a400f855305620a6414b8e77156a0fdc772810908621abc22189bd1e3e195c2e18b1308d202041c78217068218fc1478acf09ce16ba0c8c50107ae1b0a0c1c5fd107105ee1108dd282d308fc01382210e2104a65788ad902522a5a0a7c3c30eb904a60358188824b0a6414e8f60820700d41108e3519b503d610c86b28183035c39c40ab878e4112053c49311f9007e0538ad91ca2007a053ca97003e029c0c68dd0814f150c2a985450ac2007c10b8299052e2b4c54b80a7050a088c05f85cd0681029e2b28553052e125c0d74067804a36f432d865d0d4e16c405583a6803f030400f80670aca15842a982bb05620a5c2a185450ab62c3458985eb0b56029c57e8eff04f609dc24b8125035e03d42608992814f007c2a182b10aa615142d582bb0ac2019c2f58103017e2c4c586855b018201ac53d80a70aca12940928283050208b424c8ad3123607641f38911129a18044a4412592de266c4cc83e70bfe2622081c01f018201ac53d80a70a4e0af415d82b1057e040c57e85430a8a2c345898a971f6a1294359864f1dd2368c28089710de22c2411b8eec82070bfc060801f05320a5c77f827d04ee255c2b085530a8a173a07ac9951202256c4cc84c3032103ae11b80e98e263572060c01f00aa062454b40a780ce0aec15f82bd05622c4200fc0a700ce149c2b082bb0ace0afc587801f018214fc2f58b1301d203ac09f847f1ac21182075cafd0ace0afc58484110bb610043f440e980963d9477f83c1069e2c2411b89f51eaa2ad421985db09460ff423686f281832b6454b80a7003e03a453d8067161e2c3406080eb15f903a615e82bb05620afc01f8d570dfa28741e38ee10401007e54b8067161e2b640538527003e2bf40748b0d01d629ec6dd82371fa233ac56940eb80420f3a074c067161e2b6454b82bb057e0af41588da30a4e14fc589837100aa00a4074401f95b22a5c15d82bf057a0ac46d18067161e029c2938ced003e030429f8b1306e203a6345807c81832a5c56c80a700ce149c2ad8b0d198a060c53d40ad88de3e42055c4c31481029e1f1806705760af412b80a70f3902a61178780814f2a9456e823f153d028e19e8180811f00e476c406d859e0a82033c53d15b201b429c80670a6a149c54b8b0d15462c4c11c8ceb15a6023c56280a303a609b43438cbb1ace3b8a051c02f1fd1023e11c83711e5e047c0908e2480db019c29a852700da) (q (ReplayFast.packedGroup 6 0x2042438c7a8b6711fc223838f0a8a40fc81e85e70b1a1a8408d8e1b0b66035410b8d3516891a862ce87ed1689191e0c48c488b1b00542c6463d88a2086436c45058c7a15bc31f443f89060e3c3418ee68047096c0d28022884b124c280834882770f7c37784011505008e5c086a10276008c5d68b2303ca2e7a011ceef08fe25ac5d883df16462e7c5b38035004607641ce83f71e5610c435483490c8e1ba402d80d51c3602fc0858f1f084a136c28284d6827704ec5918ba700462eb43148b9e827711fc3518bb10a862e9c6ac86a90d6610fc7a6823707fa118409d814119624102354c6a716463b945cf443f8cb61acc21f46a388fe12f41cd83c9207641145db8f4908ea283a350cd6720862e0434fcba7176200e47088b9e8d3707945cc422b974a08ac5cd439f87be0e7c76986ee8117047c04544878a52167c70543f9897a06b460343f587ea0fe42434699985e302c6118e5f182d06160c28c668d2f035408f8695804234f2348cd0f1e2a02da106cae50419085635886ee830b31741158c6081170f7c280823f030a0854045468787be1a1a2d2c54303de00bc7cd8f81078e33347c983e9008611f424c907b0b4a3e32343c0350d0d1a362a283e88d17049c0908b628d0f335471646859ee229320fec1d7092607f226ac49303ae13541d446839a0220ca33dcfb9151d062e0c5801c8b670e3c773903f0b6519e60158de08b5b04642d645b99ef62eb22c6c729051910a61fb8428877304641dc458184b604a401683830486046c06f81410b0228420d4c2330b19028e29d8383035218b405185cb0941163e0909028814716341c181a90902028a2c0c0170b01163629d838f0bc612042c643cd82120f3228bcd1f08c1117e1d9845e8a2b0ecc7004513895637ec514840a868f170c1a3449b8122004424d42d389461bca12fc25f04d20b4c6b644878a2e3dd435e85150a2616e424386be8a2f163c2c885168cd7052438b45378a6e3712161c2c304f514ce2f185330a3d19a61228f068ccf30042498bde85fb050417e44f38b2a13ca332cf5704b117867198c388ae3178431d4223a0360efa0e6c2c300963ee412882b5039a0efc6a1908a801b0424218800c8437193c3338feb1de10036280822305da0034342415f8436057a0b4c50102d10f4e57387008483012c77f87170482050c6ec4279804e09e471e43b9854e0ee21acc11108de0f4a1aac35506b219121e9c12707a62bb2226c42f0431078e01781e300dd07162ed81c486fb25641be43ff8ef2350c71843cf879e15c2179c5d305e6173207ac0f50ddd06de04786a4822f045c0be412f87ee113a096c451025e04b41ff81b683c308f41ef8501043a0784388865b0cc90fc6089844c84530fc4715410d9936397c626407d8052049c114836b021a01f432986731ac9033655680cc8ccb000466b465981ba2ff2321c0dd16cd18a61fb8e151b850fc631f835b0c6d03ee1f880fa8c37012c798901b200e38c2098caad0261103e757840e8a4b18fc292863c8bff03d473845dd885e17721b1c52106c6341a2b0c1211fbd0f161e2876e80eb00bc0fa80df00e907162808561038915c612987a28ac31be428a43518b8a186a1a6c08d19be15c2132c34d0ac1098e4f8862904c618643038a6e84c718a44f889fb0bfe27da130c26504c20d4413142618f7e09843d1462f8a563f5a262c2dd098914260878c1c858f1664284419f857a067a05ac0310169067e163819e849f0b24162824f0a61098e131879a8c37044c70b45f5843a2e8a2b0cf5d103d0ed652985f514a90c5e307861a861b366482f8e090c32203212ec3b5061a1dec12e87a2861b09a412f876a8613274c18489ba86171e5c3c1830b0f090c163df8561100d0c0e1818305062e0c343d743058f0a0c143c343038e821cf418187428beb17d452b46018c5e180430b86051019180640286011011013613b804c8bcb18ec31f85e51aed186e30a861b13f918d667b8ce305e90abe157863514b2185c4f746358c22183c30489ec89f73e7c27d8e870f8118ce4a98899126d117622e83be889f00a468c4205840a113c3d988dc8c6300c404e8e311b710c5682f8f9e86030c5418089d4862b18c418a830b137d18c64d98307136d18be3df87c10bfa1f12265c4cb099f133c26884cd0ff50d8e1b383630a4518b62f184810c7918ae2bf8fb68c5327c46818a530c0227aa18cc31312ae0c644dc830913810c4e1b4831312ad0ee604e8031149e02ea026c295009a0ee22ebc239006a0f7452086590111013e02785d6895b12b4487462386ce3bea256c9390bf624ea246c5c50c450c7e2e2848d06de047c595831e879b3bbc596427b84f60242056c65319ba19cc32686c1021e049c1ee80ad1c31086e338866f0cce32ec65a40ad9d4a02b20e8c2ed03a1036601882a70236036451141d18436042c1e690270d3504d6574820081bb12b408a8de9026a377a03cc1fb199e01e46d584f901ba039465c906d03a1189e6b4869f0799143e099850e88f30dc423c81608c4b0764800462388ea3f122efc3d5080211ac7c845dd821e25722ecc5d913c9175e34185208ba3076461f406180c213444004569806202e4623856889971dec3bb84cb0ef9173e2f1847d08c5171e6538eef180516ee0848b2c8b6f087459f45b382fa060415d828a812f) (ReplayFast.packedGroup 6 0x96c0d18503078e07ec01681bb00ee13e403980d51d12010c24c859b01060fdc033847700ea00ac2168de080eb12545ad807506aa37ba098cb9f16462ec4795839b005a0fdc28183a30d4a1ac43778ba7078633143de8a0314ba2932075c02316e5023e08281211bb63f7203ac1191559015e36a8df88047023c0988e6100ae023c0418023031a03ac098807502ba079459f415d811e04c404181888263023c0758057164603d60f28bac80eb020c5a58b0700ea062463240eb8106008c04780570a0604c41fb80eb005203d40ae846b0c52077c32c415d98ca05ec64c40f5805e0f1407a40eb8106008c0b48057175a020c011802f0a0603d407541318106008c04780571f3606245d680eb974e198c32140e981b202741788630811f2e7c04781e118b9023e0418b9f01d22d14010805500ae321c01183df085e11ac04781ef205a03ac05f83511925023e0418057190e2e7c0748b45004200d40958bf7013a008c018846b085e2bc45798c8d011e31fc718813081d70e3c2a0828d042e03aa074c083004603a462e80df1ace05c41e38f9281eb0f0c022908f198a1ef4342807081d3020c01180570a063e6c0748c8718fe323421780f481d307b47cd802f01620f1c6668f810a8635cc021907b093101d6014839d047a0f7c6f8843901d2097c32d86610d4e1bdc1d383f51b8d015e0ac808300ea0784041815900ea05740c2818907ee00a40338dc70d5e192c59f80351b02347402b8d5501fe044c10b80d503a616aa0c2c15d02b2020c033818500e905760ac808302b908562988362841b0364204420b87aa13720feccf10d21071612d8966836f096c1be41af87ae18ba0cfc2b5033d069e088831e832f0f542734131822a04c20c2c18516720084777843f17c1061623f8b45030a3bbc11683832072046c5f785bf05fa05f20c2c3df09a616720aec07503c205720bdc1b71bc505c66468cd918fd05760338169034a019c01780750a0605c40c4815d03120fdc0148eef074a3d9c3528be3042a2f920b8ceef1ace05c462d8be118ae10c407a417181be11fc28181ed1cb2010c3328af300aa41320aec04502e101d6033815d00ea08345cf407582d2140c0bd80750ab633120bdcbb119b22e9a0aec15d1dde0f7c5cf839d16462d9c77284311c7105760d2806702ba01d603a8045005e140c7cd81718786423c66287bd1f56411420381a70bce151a0aec06702ba05a60fa84d882bb2e3c23f850303da037c72c8043097219945d38bb1094a1bbc35986a7047e156441189ab120a2e7c21084cd0745050611f8448827704540be408f87be04ea033c0230282019c13c83f9011d050601180670d3204b60c48c22811f0784602406796e6008e011808f025a078403383df02820574225839d09da1324590415d87be05741ce84c917590576058823d07be2e6c5d1852d0389050611e83df16fe2dec217846b09da2c640588b85181214b40a0908f05a633120a0cb4116f904b6011808f00ce12f41ef8b8f025a05040bd8e331671050661c8b33159a2b2c1fb8f6f1dc904b60338b8f025a05ec0588c6b08ea316421785db02d218f462c412d830a30e2033c067025a0784142412d80ce04b40a0822705f605743268cbb19ca3ec46b38c7c828305041fb8dc70d4a32ec139811f1ace37a431241418a223112096cb9f07ee2e040a0842f08d62ec4015839d07be075c2958493032e0ea41a484d503fa1a9427e84ff0b22129c28586c1025a11520a0c02b07ee2eac115852b198a128c26a4067828205c40d78067041610bc1cf83f7073a0f7c212420b98c6368459d406798a2019c599417184062e2c0b88b8d16f22e1c58d83f708d6124c77286ad0c82082c2418e5718d5082e499849d124505065c7814102f606160148c3d0c5214320b4cd6718ad05060c28c38811f023c0a081690416398411e83df1892089c2d9420b841608362768b228417112c5bd4169847a0f1c00a879c8283023c01183df034a05045c781af02d215ca0d7c5e11671050623f83c71ab200b406f81af0282118c1ad817e811f082c0478285041a3984113823d07be0bec0748b42841b083459a83cd1b010a161dd828516450eee5bd83f70775112e1428b1e87772dec62883bb1631023e2258eef1ace18941138fb102ba0bec326808f18f918966288cd918863d9c5ee444b9702359c34f420b8046112c10586471dde18947b38b271b422f92312cb3918b618945f04647987215ce6c081090ae5082e5c68b79170e082c58d444b8896191c0c2cd670309191e61c8c5100520fdc1d286a50d621bbc286cd671875112e5c68b79170e19e435286b10dde359c5c4439f9c662cf209dc39f02761bbc286844a8c7b0f7c200863c85a70ff41694487847a0874074443f9c5e01ea106c0210419008e12d81a5004610fc25e81ad208631247198b44887f121c21f451188d610bc6b38c430cc6383c7ca8bda887f191c0c48c8d190e144421f805519262d14294859f03b21aea21fc3df0a06120c1c78545087e1a0c10b828d046e16ce0748b448a2311ac2178d670b6631fc288813a8b67359c06f846b085e120c6f6811f1c1e31fa2cec23f01d1121e3238189191a11fc22383df0b66356424383830236160470d817d01aa047c34a8b44890f16743508d6718fe009c37784a50d661ae43278641011a))) (q (ReplayFast.packedGroup 6 0x2ed203ec08f1ef201a403e8042811f046404e80690086096c041808f1ea62b9c12b812701ee05143768d4504c211dc1f28130824f020c034804304b6023c7a98ae704ae04647cc8239000a1d6c39f812702b62ebc03b8b4c811f036c04e81191e3a00b40418fb300d2010c12d808f14b6094c55683b905a20b341178ae900e60f8c12e408f80d2010c7d3807d84b6020c11c808e80d3010c12d808300d201f40a083970bc611f40ae831d08c5057612d839708fa178c29c84c106aa38046b58391056a0b5c17186370c56096c2b481c5046a09920a0c04300d201f40a0814f8a7211f41f4814f0a72178c23e8e0108c635bc0678de682830ec412d8164822314e423e814f07d102b608e8b590e8501f60218069015a31d41b5807d1d5a01dc5cd40ad80fa010c06b806908e6049c73f865f0ce6058c043c36b017d01f603480bf0086021c5a58b4500fa2c8a043c08700d202fc021811102822e9c64c80ad1b11050676581931759021e03480bf00860f0c23b8087175a3c8c6434087824e39cc3378f8a80d3010c0348087028211dc0ae808901d50506087847704b608740a041518a6a05c20a0c09d023203dc39e811f045e41840a0408780d2021a0a7c5390bc611f428a851e810f057c5cf4069810e01a40a8810f1b0231fc27a814e82a3010c0348119021e096c1dc81ab019b08bc39e406980d22e7c24a8b6680d300b4021825b0106027408c8fb31e3a01a429a80cd01ee2ab40a2824f21160852066c06901060f1c08c802d019a41ca034c04304b60ee40d5839b045e01a43c7408788ee010c662908f07860a842578169030a043c0438403029e048410d867108f205841b483eb00aa324c2f1847d0c762bc46a8414f9e462fda094c5390251021e84783fd07860614043808302d205445ff8121029d06160b4818508ee0f0c84787cb08b21d740908b66830b020c0b481510d16053a0bdcecd173905a604e81191f663c740b44171878212ac6fd905107d105a60168cc5211e165c2588405155a0b320b2c231036e1e1a098c2390f3d03460568270815311ec6c1408588fa178c104808508c5022e200808a8087010c0548b8e808702a40028bb5026202a40d183f702be14f40218165175a049c7658ba71f360f0c847839b1e560fa450180d111d905960218bb1092a2d9c54d853d005a0fdc23b812902ca2edc5d38da502d202fc08882db06de171436986cb088a1b5c3588bbf0c3905a604e802d023241cc5568f1d028a0b4483682ef0a41059629e83c3211e0a843de83e9080e115c0fb906d0a45057e7568b22826302a45cf41298bc611f423183e9062238041e1851f019e0892054c0a91e463172054c083031204c4054815f025205940b484f518fd04c6054815f0252059429e8bf7021e05a463f8ecb190e04c40f6809d0b5a02fc269807f0caa1934329869d0e3219cc0d3847d192504c6624802702623bc20b4cc8d15e614f47cd83c3211e0e6c1f483fd010e321c203845708fa148c50d82470e52132a0b2c005192102a6002815f02523244021c0430151057e55e8b4482bb2af459640898202035c01090630b1d0116002847709ea022464080d50786011473741419a2a01fa098c26f0c99010e29e81ed078e32fc7c980430082038c0f340a98a7a0f1c0fd84f706e63a22045c3af0d6e1b2421540898242086c338858e804704641194005800a022401181e116e5022601180050115003e1ce8ed0800b0504044847707ee04c40028e6116cd00160548005001e0ee405f400f81120fdc23b8141047a003c011850301060bfc1b5835902ba2eb4129879f0f3611f41cb40a98106140c00780a9028105760888d20800b050404480051cc22c8a0a0c00f171e3c8c044cb9f03c20222098c1211fba3adc13940a9847a023e12981ab015102260078c5c800b022427680048113008c044808b801e305a044c687000b008c002808916dd001606b8089001e140c0418b8708ee08f46f8865b0cba19fc2d88e7900ba0014129879f0f3a334c1f38269079d0226007802307be02242438c0e80cf14fc838400f801e023c033808b01d73c8c5a2408f80ce022c044c0d707be050203bc0d708ee2bd2007c05300ee019c045825b0106140c01781291f36043c044808f0b4a150c1e38ccd001e3e4c019822d01aa3a1405f8df3190d023e0c48c8c8113019c0418189036a31fa03bc0670106023c03b81ad01d501de033808b07be043c23b81310a8607ec1e3807701aa05740138ef10c9a194c65d867302ca0da41468237011200cc83a415d80ce020c0d68c488263019c13c8c5081d709e459a408f897a019c045802307be020c2818189168a00b4047804507861e847378d4101aa2fdc0c78477024210c40af408f8106019c0c4808b189231fc01386ef20ca3bc2007c03103da003a045c0670106008c096406780ce008c5b98ead173d01d669f864480cf019c591400f851e0a241ab8edb04b20b240078f3280cf019c7cd81ed005e03ac12d8b9f0346008c28180750a8616941e38ccd1f2638a41f484f90086010407184851d120e2c14681bd06ba03f45d38ecb092a2d8a03ac0671f362e9c0da8bb080cf04c45cf83df0106019c23b83f700ea2c640ae8b1d0a02023c58b8119013a034c07b82eb011505765cf813100ea0fdc58c802b043e1a046f240758a86) (q (ReplayFast.packedGroup 6 0x10041ea83f708d610bc35286ab0d621b043648cdd16be0eb41058451084e10a421e8007007600f41a985b50ad60b5475f83a10d2612242a440dd859232aa06cc53b0492372404a86c7008e051c1404005800a15b2068c005164902ae0028bca814700145e2408f800a2eea044c00516ad0216155801281071df4133879480733bcc3298673007101f600b8011016501ee2a2804b0f921c5c0cf83c11eaa033c2058295071632c42a8855f0b4e0a3c31c8fe3045a175203cc3e71419018610e8275035d013e1e0901c808b11f43464043885e12ca020c4cf0662018201cc4770c91000e11d80f10006041a01ac979130e10d44cb40158b9215c2002c03500aa00e400a8043000a00a41fb8045193e18a40208d20808b00540028043010606246348d67017a2d4201ac005002a00d401c8c91002a010c0028029193e18a474580418212171a01ac035002a001401c8c91008a0054002808303120102022c3c307d100d601a80150086001423f8039192200a400a8005194e18a464f4039802a023a01ac005002a00d401c80d1176a015400a800500832d4405e8c68807300540028083176a062402a4035806a0014021801508fe0f8464880d1000a00545da802916a2329c63483f707ba347412f87ce806b001400a8083176a0624648402b8aa2413a00ac043002a01e4015847f007201145a28021006a324c23a804118ba020c0278e4118fd01066498c5d00aa32340ee859f03b6010201ac021006a04dc5fb807b0c9a32ec04240458072010c015847f00f200540228b451926008423a8eef17ee0424218874b06a21612022c53d08fe0fa41c780f70146053a01cc043005611fc00a8089015600e40ee8055008a324a01cc0430056022423f8079002a14f41f48d59078601f42518c7f19263c3c35986cd1dde16045fb848d017d00ae01580150072321c62e855318fd00e601580150a7a321c63f83dd085e11ac2008039075e1adc36e85d908a101d61e483e8805701e400a8043010600ac03a804e8057323401580d1168a321c06c8c5c8057034429e80dd191a010c6438c9308e200aa06ec043071e034406e8b45190e00d401083dd02562fdc08a8de90d2e060206ecc8d0086120c234853d0057096c0d28af3168a321c6498021085e0d4405f802b0206312206cc1db0042175a03cc015173d011623a87ee808324d46798a5280570e0c11680d90089005600a802b017a010401580830312010c7778f6717cd010600a802b0082114c0418189004a0372020c015005602f40418015005606240298079187e36840208c6680f3010c0d2808303122b6c6c0810902262f9c07480be805700540158079008611fc5d38719202d03de1c7853309c218b203cc02b002a016e5d380599fb22eb2015c01500562e0402c83cb171d01660158b81002a009401a80430a7a01d45d88f2b07360fdc77281d90d5a1a9435586af0c821b0466e864b00b6035402c847f1dde386c5b380bf035210c408589b5176d01661fb8bb100862eb42dc83dd08d610bc07f8f6d0b8603dc5db81fd1b4a171426d80bf0c220e0c4f94041878201e40588512805700540208025006a2ec40158b8f03b636dc02c402b952e010c29e83f7021a11fc01580bf02222edc2e98da508ea17145158f1514b1043677286ab19ba1a94360839d00862eb42dc83dd08d610bc14181b901fe170c07b8bb70b8a40e405f40f789060e3c31d8faf02f901060a883c11bf6144c1f683f70f8d00ae23f853d1ab20e0c116903d008900560208015024200aa058c5511bf901e61e08277095614d45718ccb09e100ae0208b23002b010c015802901a203dc0588535078e02ac1f4801508d2148c3478079024e0fac72d8bfc80f3010c05581a500f2037207bc0430106062407b810d024e11fc044812d044e3ec2096cc5118a63a2c23a859f01fe07f43f8412780523ec41138629189d03de014804301ba11fc04480f68057010c5c0802b1ace2e9c09380ab0c522eb2093c0431ace2e9c5c08127171e00ac5d88f2b03ae378431486ad175a19040448bb71b4a14bc26d4127952e010c29e80791762384c35286b11ace2e9c78784a300fb005429040798a7a01e2020c04100fa0486041818908a62cfa03ec07d008103de014804318c231ac1ec803907ee378423a86a503be1ac43818be681bb31843148c64815714d4055407d8086020c0c4807d01ba2564458812e81a3359c02140419646010c6b38041174e2e3c11c80dd00fa2d9c05f866303a22eb45db8089816204a203ec0df0062046c06c82a70b46399405b83d1002e296c2bf81e306ea0d7c12140758a7a0f040a8903b20a5010612d81a50a7a410c0f68e591b5601d46d780410b1901e61e3807880eb165c2a585570b260ab45494043808601d4611404f8a6a12ac027868880eb01d403e83f70086371c35786571f0a305a03ec04316e501d60218083025a2dca034c45f0a3d0116145828f048e07aa021c04500d2010c0028075011e01f460184770242086c338856080fb2fc423b83eb18e101d602280690086001403e809d176a087428480bf08ee09c432a86530d3a19cc0d38d75195e047c23e807480fb01a40218005176a08740688ca6808b01a403e8005008a11dc04780f701120fac5a340f7800a300a022c47700d201f4002808f18060fac022408f800a) (ReplayFast.packedGroup 6 0x11404880f11c761212015c089005605240998143028e01140cf806b090a0fa41e48fb9059a07ac0448ad50ba60114099848507d201ac1e48fb901e2051c2f7819f013a0a9401884650ad202ec1c28d410dda03cc1478f73034232a463d8857060211cc619402b811205240998143008a067c0358151015e12141f4839b079204b40158063023208cc63d843b006900ae179802b0a9e102c2e04151811204cc022814b890a03c60448fcf07d102be0448151013a05240998143028e01142f7819f00d6121423d83e907360f247dc8241059a00740ae80f3023202bc2e9823301e233cc67a828e81e308cc1318589076a0edc16f80f1017e052c268830882bb07f4131837f072a408405b4151811204cc0228151090a0e6c36784751491054661785291869052e628821f017d0526044814300d6067c02281331c3a02242428a5d07d212d41e48fcf077d051e0448245028e02520a2c021088103f602280fc825b32b40a88c52822702241248112803302240cf82491b9214f4095828d002200641f48f41052504ae04482490a7a1482093c04501da03f2092c3e7024a1b8420987dc824b105420c87d48243104c40941158e6e1cc4135872c81fb3b5404440ed811201140a480ed20e60df2076c08901f203b40938045011e3e0c1cb82310aca1e1a07cc66b011103b604480ed049a052407c80cb01fa3e0c17b855f1dae358207cc089008a05240478bf908ce0f840a58b6d064e0d2c3c440ed8112052404a40ab9f060222022c08901d6011c024804b0022005c03581491ab60494047812b012a422c12480450a8632c407680ab19461264262856704663c042bc8568808b02240a48095049203ac00b80fd008e012c7e7804506c2403c04480eb008e012c0a48095049203e46b085631f9e154424b80170cfa03f409582f7064a0cac811812d0bd616a41f287cd1ee632b207cc08902922fe4233847d020503b604481491ab603ac0248047024a04ac166804b01561c346588543051e0b8c24c40eb9f5a0222055c0890292356c092808f002e011c2a1812b1962328c1f080f881470f0c00140898112057c05583f71a3a087405140d1831e3602066c5750b5d025e0878038800b047c01c400381a22c8c00280030242057404b8119046205143c540998f923c440494097800602740ae8099191202ec14b809681332c8c002800314fe010c598810f0242026204bc00302ba29fc04b814702862c8c00280431662043c04e81211b4e01240498f11013300c40664097813a024404a8e370022011c14c835d1912025a021c17d1cee04cc08a849b12d1000e53f8002801f046c241874a80072c8c2dd8121008600140078231167e2d2c59680bf05da000c3138b5116a614e431a8784801f010c4168b230b76057400280eb023605a401882a7017602dc00b8099053a03843e48091012625a408f81cd165a2d445a4800f01d905a608d8b230242001406640eb966203ac59141178266045a0a7c42f029d057659183f3168a3474090c0050b6d000600380011bc10446087812e80d301d41f48fcf0792024c04880690a3a117203ac47d0a72044403a4043968a023c59884771646034475583eb169219ac59640059646034453d8a7f000a2d3c5a280431696023c598812107ee11dc22781df042e2cb4386818480872c8c0688005169e2d141ce8a7d14f210bc0218b5107b601842358b49078239344f44043964603440028b4f168a057453d857b172e2cc2002c0d1000a2d2c0478b3100862d2438b866b023e05a2021c0051696023c59880d10086092404a811f029205a65968ecd1689010e1d5816901a1003e3368190800b034453e8a79164600145a88621001e2d22002c42f000a17fc5a4400f80c22d12002c3db085e2c8c068819f14fe29ec38b8eff023e08dc2808b4502ba0e7464286bd1c9202fc36c800500862d4c2a28ad51576369c59885bb001d008e011807c800300040cb407b8a860fa47dc86210e2e3d5403d832d0abe041a0c2c66b02d305a40cf8189030a2d4c23e807483133b5c095819f14f629fc166808f164604846588b4507ee10dc22780bf042e3e920c2cb51169212e47be8b4e82d3150c0e7816907ce2d245a88edf169d05a6591808f166215140968b2d086211dc0b48b4481f305247588cf701f10026295800882fb04cc04a8cc11fc2143a0b4c0290b763c8209fcc0f1b022daa047ceef027e05a40474171821204ba0b4c13f0156022408483f701563484044415f831202aa0aec02900422d1209fced708fe3d940af815d027e118c2308de70205059657285d082bf04fc240900d02be3d946608ed71f1e3dac2f38dc082bf12044b9415d9dd601240258011002e04fc7e1815d08fe3c24230840d02fe402c05c415d88fe3bac023804b027e145a04fc563013e062a0adc5750b9905462498c92829f11ac790414d80961c5c7aa87c9019e122a0a2c3f71689050678489691b5204de1c0811b1b8204c4241818082630e0408d8dc1054639ac05b807d1076024c5058d30825b052c1b08eb0825705347de41278292173a030c0071bc50026252823b0a0201840048376820717ac0a68102824303fc5b6818e822714f4146410d8586024a083cef70be2040e1b2809481ef012c11140f18c66072425640e987aa022a01ec5511fe100ee08c80b6800f)))) (q (q (ReplayFast.packedGroup 6 0x3042094c00515ad04960028200824300141034117800a07fa01fc03f0111044e0028202820f001461f4095812a0222048c0910111024e0498088820304cc04440fb82720222077c13d011103a60028b8a81a300145c4407b800a2daa025c04b011101e641e8577094201e403d80d11245039e09287e30fa6107c3f340d982363d1a068c417125d02b60028397076202b2057c08900fa02cc7fb809080930224002804881330014572816518cd01e603c881480f7108420d892080f304844084075800a257a035c099011101260d887ab0b41011e04480490382024a022c2cb058a054a011c005045d00360948074800b022403c800500d6000c02380230e2e047c5fb800d1846040401c400d8112011c011800517ee012c6e48c910f92067c7dc807904b6023c0d28c87008a0f6c0068483017e370470d40458112096c0d280231576023c02587c91b92067c7dc804700f200146488bf7190e0f6c0068131017d008e0118047008a023c64340458112011c035800300f2008403d86510b62011437f8c7e80f7022403d806b000601e401080ef008b011c6114023888e02bc0118044815f011c648804718fe022403580031d321acc03d8433043101ee023800517ed011e002807901a2022402380af06f20e2403c8109011e096c0d1807b033e2c2c33b40478112023c12d81a300d6000c03c8021000a2adc55c8ab317fe0184023814f17fa067c4588137157502be0448079021210c4047825b034601ac0018021008e067c03d8b0b1dca0fdc79084430cee3704352844f08d204dc65b817f017e047c187872680f70224035800300f200840a740458a7a011203cc089000a2d9c035800308622e7c77286ab19ba01e479a8b7280f302240358003000a2d9c5cf8ee50d56337454d8a97033e023c0238677175a04dc7bd810b017d011e3348088804702246e4825b034a14f4784857b0c42023c0cf812b008e12dc2ae80230bd9011e023808880c72dc40bd8b64808f09242914045811200141248dc9012a011c0f4403b856e3a5201ac2af062e00d4309860b13ed00d618b89f90c3229b2015c2a30075008e24180f08033008c00c8819099a211a011c84b1036130c4244019897e131c40b400581120014022808b0032008c025802b078200d47a5855b077d00d6044802301160114002801900560f047dc8545028e067c1c5803507c220ca01ac0890046012c77f808b008a001400c802b006a0efc0cf8fb90716051c1668a670aba29742a2828f07c2022408385450a0a35bc31d82dd05d20cf405b403788d610bc0a240358112022c002819f1f720e2c022802b07823bfc2a281470816157c08383e1106635bc31d828f067a0a7c07d402b8112067c7aa89f51e96102c03d8d4e8047022400c804500d6000c011802b175a00dc74c844d0d6500ae5d480351749008e044804500d6008c0018f230259008e0448019000a1514022808b028e067c12d81a500560d3c0998483071e025401180f0806f3f645d04035811201ac34d8002805730b4615808900d6000c74c86b30d4e0524044806b1dca000a011c505207e364200cc089000a15140458147033e01ac6e482490a6200d41c580d90a6e044c1458f2711ce008a002c25b034a0224022800504920254099802b0a7a14c4310808b028e067c166870d196207e42428019046500ae0448dc90a7a052a002c02b0a86051c02285ef000a02bc03c854b0aaa173407380e90112103c2a1806b000600dc03140e9890a2c140748c2c81cf0224099809504fa164c27d40798112022c0cf802b003e051c1668045015e103c00285430bde01ac00180e7006e38ec031c471090a30d42ed807900c630a42cf8d9c80c703542388150806f0224238806b0006056406b848500c6167c01b8d9d0bb6327a031c15908e2018c7018c9c80c70224207806b0006290c03140e7811200ac2a180af000a0114035800301ce121461680e9192e3a6c5d540e9811211ec035800301ae067c25c859f01d2326474d84a5175d03a63c8883e81cf00ac1c48543008a00140a385ef07ca0224099811702fe174c6788314815f02240158543008a022c0cf80ae800b02240158543008a022c0cf8005015f039c20580ae81cf02242b184b507c627d2057c08907c63d52002cbb70112011420781470bde01ac0018005028630da002cca902b212140e1810f000901e62ed840100f2290a031cca5176630c44c18c9c806f00dc074402b805601140a385ef015e0224022808b00d6050c24280e705d20b84131402b811202bc02281470bde00ac035800300c6050c2428f5b12d6103c0a48151185a3c8c5d641518bb6290c42280d718550526611812d990e31fc4c18b9e80c7022402280af00c6051c2f78e3b011201ac0018485186a035c23d812d108a17f4302884305c620920a1ce3b011104b60ac80d708f6121442040af811201ac001802b008a32a40448caf192610bc772846b1fb20f6c3528ca10d820f044f440638112051c01a808b033e0b3458a80890116067c0a38c4100c6368c1a78133002e362a031c0630117022402381430121018e0448147006a067c62082cd0112164c2cc8147008a17bc035800301ae11ec0318b0b01123ee42cc85db160200dc1ea84010306022a031c84d106a213c3048a0b10a100d612d81a48057096c0d2802b0112) (q (ReplayFast.packedGroup 6 0x36542748f0a826b0ba44d840c9856e03240618dff00de066409a412b8116064c16641298b2616547b98b14824309ac3dc40ad824e02b208bc2e905ba02e2056c0ad0227023c5b94075822600c403a4113816e02cc1e88583010a01d609980750e79041e17089b0815b11dc0478b59023a05f43a5847d015903f615a82b30291037e01780df01a201ca07dc03f012503e601f802d0122024c07bc0730576000a029c053024103a6029811680e3014c089400380e2000a039c073000501be037800281cb039400140db81b6000a071c0e30005039e0f8800281bf07d400140d1878e000a067c0df000500b60168002805f00bc001403f807e000a056c159015902d61f380e6816307140e640a78bea05ea00bc09d002d026e72881a48133187c236404f8346013a038c03f00e101ce01f807280df00fc037407b836a2bfa034c1b5160500f60da8aaa8073076c002402b9a42015200cc2df02710016002804b00a600f404d8069005603ac03d83c102260e6c04c83b30072215c780801901ae059201cc09b000a00ac034804b01d601ec1e08197023e0574031819b007101ee0a683e8805701a404d807b007a001402581c3034e065c0298099019e054c02780cf081602c42b1855f0aa23da40898f1302d2215c2758f010b5e0b8c01580b7017e175417c812d06310266002807b01ed01a6002807b00d2013c0b44069807a05ec25e809900d2029a04cc4bd007a0262053c03d02f612f41cd80530226026c002819701f6012c047807b034e009448c83a70d5a190405380b50b36135c25183bf081615442af85a90b5e3bdc241838d0c7502d64a1893f097a215c4a08f130c120f842ae822903ad029e0bd8025013612f403d8053007a044c1cd893f074e1ab43208919000a065c07d808f034e06d40d2856f128a0f84499860303ae029c42b8d870a09029e2cd84d70a0e062204dc00501a201ec100800480f700f40118005007a012c34481ab02f60e6c029811302d2041c04c80a680d307bc083404d806207fa01ec005009600f4344804e807b01340458053000a01ec03480b507c206e4205803d1c3a065c0da81a7034a074404d8031054a03e47d38d45042502d6002819700f606d40d381a5009a0744045809b01d2014c0348193009602d4018809d054a409407c8c251a8a0ba42f2852508220efc1098e1d1f4d03e6002819700f606d40d381a5009a0744152809d006205ec7bc80b30172086c07f83f3089e05f205ac1d7000a065c03d81b5034e069402681d10116026c074805300d2012c0e18031013a0a9423280b5184a098c77d8034816b00140cb807b036a069c0d2804d03a20a9404e80311ef202cc099821b01e603e2026c09b000a01ec074805300d2065c02581c3034e06d40d281f90076261406781e90192013405a83bf07c23acc28e80fd03ae04e413140fd8a4a18dc0f5833704323ffa04dc00500f6064c0cb804b038606d40d281dd01f600c40a0809b1b8202fc17a8133043603e46a683191ae2104480c8d7a81f302fc2e9830a81d303a40d34069834e01a4074c51901a30f8c0e44069809603ac047806907c2053203dc0050096070c0d381a500f603e4068407b800a012c0e181a7034a01ec068c031039901ee00281b1030e0ad402581c3034e078c07b8197036a05ec0128053034a023c1e9804909220e9c357865701a201ec52e883b058d034605f8133027a047417a830280f705ec01282a71f1202dc10b80ff010205f2024c031009206cc1538132800b00140bd80d100f63f64074407b800a023c03d817b01fa03b409440fd800a023c03d817b01fa04a60fb8ffd028d00160028129011e057a094c00502f600947ec817b0252010c0a78109030500160958e9b02f600140a8412b82f63c8c0954005800a03fc0c8818e82a33f640a8421f940e358c04a41a38782068a0fbc15903ee04140a3413f868a0d0c15380228137071404783ff054a062a00bc017013607e2002c005027d086e002837c811300141a54043811200140214131826202220a6c14d01110436002810d011103de00280f70111040e08180888433001419a406980d20222027c005009e022210ac0050b4202220a0c1410111084e0028bd284173ea40444209881e0222103c67b0111073600281cd011104d60028134840700147364201800a406c04441ff8112001430d41fd800a0ae20fdc969011107e613d808883ef001427141ef800a12ea0f6c005042507ae00284de83d300142544177800a05da0f3c0050981078e0028d78835700140d541e1800a0c820efc32f0111031e00280c683bb0d3c04441d9998202220ebc00518d507461258088839f107404440c5818a02220e4c9f501110716676808883871f2404441bd9dae02220ddcea3011106e67aa8088836f3aa404441b59f7202220d8c0051e6202220d7c677011106b66d3808883533f3c04441a79dfe02220d1cf870111068600289548017002c044419f9e1202220cbc7170111064e6d4808883232db4044418b9a8e02220c4c00518d106160028546830700145f1417d800a2e3a0bdc00518b905a60028c6682cb001460b415f800a31920aec005182905460028c128297001456d4149800a09420a3c00516b905161268088827b00141c84139800a0e6209bc005072504ce0028230825b001411a412b800a) (ReplayFast.packedGroup 6 0xb401f80910906004429c848f03160224173809f0dd60a4431f403580a200cc2418369016100ce028848300ea001c0bd836900fa00cc077803700be01740e9803904d6099c01a848303020384003817b0022023c29f8065207e09843c98dc103f6071c0118e2309ca012203dc46b190d0176241818101aa008402e80010dcd017e028848306d200dc0c080d500ea372c03d805e806f0da4028800700ea120c019811f00fa05ec04780ff0236372c10e864d196e321c5fb80bf0e4e0c1c01b403380fa00840bd80d902fe024410e80c701aa00cc699808080fb040409d407b80a2001c0bd836903a601540e5407580a2001c5cf405198462dcc22981648033000400c403582122fd200fc0390ee1006600f80830be6077c0f08019000e00d47bb805100ea0c8c72d807b0b2616545468aa90212081203dc38103be00440d7804703b205ac01180b7041a00c42c183d080eb078409b81fd04fe0b8402180c700e901461998132806b077c0ba816f02ee01f4048401f8032001c0bd808f002217cc00f807b06da01441f28143017e04a45cf8bf70282046c084821f006a1d52028c0830032007c04780110be601442ca821f028204ca03dc01f01a61eec3e1860f0f7e0f8c3db4035860a18442fb87c4803f006400885f3003e164c66882b3056a04c42e9401f803217cc00f808f010a0f94186401f8be6023c04286008033020c09980190106025401a807b01ce007c00283710151039e00280e706e2007e00f8c2281cf1f0c30787bb01a70f843db407b8be60cf419d807b1a5202dc41d815a80f717cc04a807b061a0f94300407b86760cf40de80110b2a16f408185cd032617a42bf857d059a008c05b82e5037d00d60de80110be600fc07d80910386039c03d859508b603e41f1803501a6095203dc5f301ce03ec0de801100f613ec069c02d01e2008c03081b680f717cc073802d01a60c5403d8f7281cf00b4008859301ce03b606880f880f700fc0e180fb07ce01ea069c02d0be60cf419d80d301da004407883e101f103c62a585550b9903b600885f304c606140688d5901f1034e2ba8d2907a1025604a85f3090a0c3402885751a52391c668833d06520adc05b807d03f20fbc1fd4099807e00b400e81c70429025600b85f3090a087c34780850132034c09f8023067200c407685ed107602e40628d9b1362025408b851b006903b61b381450129026601f80fb03860262042c9e30c460252028c0510f8a1f0c2fc87ba80a3014440786130fe901462fd86070fe500662f980830342006402882e103be078405b80ed07a202cc2c18085004503b604180310045039e69582e905ce01ba04cc5f3090a087c4f185ed0a3615341f480990069031e1f88b6102162e4204cc0d10b51020e04180e70f31020e041879307c61e22041c0830f0e185c308879501321e5a041c083018e1e543c4861507c21e32041c0110be6023c003817b01ce1e642ca868f043e067c0fd8efb0f2e0ef41c083410f0e0b6416e860d0105039e07384750f19039e073879307ce1e22073c5f70bfa18143cb87951baa1e1a061c0d716e502f60e38d40813700fc1cd819d005e01ba02cc0c3136101460ef81388033077c00c404f805a026a01ec02d00dd001e0ac808f002200f40128a99175a2a5454d803f038600b4067800300de0344051804717622e9c0d780070112384c5c0403d80a2013c02c803f03ba00040b8803d0ccd013e1fb81590002013a028c3f70002014205dc3870163033c0c0403d805e0224014803f03ba070c1fb808f0022033c0378047074a113c0d781090b162abc01e8a75000d01660688002809f34740124003805a033c001404b84da355411b80330125009600f800516e603d4027805b004a2ecc02581c3034e065405880311705009602581dd036a00940088bad029e2d9c0858141017d013e02c804f174e068c5da404f83ca01640278ba4803f007c08940ab815602b200fc0bd0009004600f8011017603fc4ff80e707c21f52073c0e71a4211ac23b8aeb011e2b02073ca9108ee023c542401f93fe1f1c008c011007e00b46a54011817627fc00f82b105360afc14b829d002200c400e80b91362046c0b983e901e204cc09e401193fe0ac415f8297053a039c4d880b90022024408f83f71516025c56040e78176046c04782b1057a03a40d283f715162bac5688adf08d60d340ea877509062bda05dc9ff057a0ac414b80bb1cca02dc0088031005a035404880e902d6039c1fb81a5003e1f6c0908772817727fc15882bf052e0a7405b80bb136200b2073c1a5151640ac56840e583be0e340d74053808e014a04dc0cf00dd022601780e5009901ee0f1807280c3038c026c0e700dd0006026821b0356085c000803f01f608540e08bbc8003000410e8004809b07b4000804d00c2023c791808880c308740af404d800207b4217804d1d9e0222026c1ed0002013404d8141043501362c58a7700c201ea000c1ed043606ac04d8a9b009a02240478141175a2a6454a8bb50a0219d400086a5174e3b9401781fe809b06ac0f68a99152a086c08280ed16ce2ed40558501175a00040268ba681db11dc0ac8a9b03da086c0d58217020a2d9c0768bad011610bc01882a71ef2046404e8147004a041c1a382c0828f00fc071806a820b10c47668105023e3b7401f8090827b))) (q (ReplayFast.packedGroup 6 0x164009800701a20194033804500bd001e0098003001a001c241800901fe02ec0634009801a00240098003000e023c03d800f009e033c0238203006d0036005800d031e0024002c2211846002c0318477000a01fa006c00107ee34740054009800200240088c8c8013002c0048af3000e04445634009801600240bd800702220592004c05900aa004c005802f00a6028c0088bf718fe04240308009192201340068c230246321a008c00b000e063c097400b973e00fc00880eb011e002c5b9400d8026000c23e853907d203440064011975a2e7c009802d0022028c5d380630bbe1b6436d86a70d6a083c6f0401180aa004c02c83f700a616641038a5b1401001668980048007015c00180111e46004c00180070086005c00e805f032a0082008c055002600b400180070086018400a8017043a0fdc008818f089d005602a8013005a018402e801100a1000e00a80590026015401c80430006006c06f802f004a014c051803b004e0104044804d001200c2013c063005611dc00286710c9e00cc138400380c600ac0218027044e020432986730006010400cc4770009000e03180130086089c013802b01021934360808f0032177c00180a3007500ae01f810f021201040ee802a80c7047c02c405b807e070a02cc03f0121015600980fa807f004c01f40218042001c0124011802201d2029c01101ed006600c8ca8809b00440fd404b802213ca024c0112115010e00c81d6800b00140b040418032309a01dc019190500e600c8af88063006464a402b80322fea012c019191d008600c8c32803b0064606401b8032312a00bc0191591005600c8ba2802700040098fb1003200140088015191a00e40098c9315e601dc611808f090601ec3dd8775008e039200ac0191926015400a8c23011e120c81a8c8700f60f0463f82090d89005600280770027004c0028b9f004a2eb423780d700b63b940cb86ab023e19cc0b14013973e0094055800b820a2d9a002c00b02b2004c002801506d605ec016803f0296006c00e80171e4602b200dc01b000a00b4009801f007a00ac01080b28057001400d801f007a03ec0e3800b02b2004c00a803f0122070c0168011023a03cc04581ad11ce013405c812d1076244c1894023803602bc010c58702f1007e01680db028d005600980be800b002c00980870009004e0058013002a0014010807115ca007c293839b0eee0b3c779810f0caa19446a485b100960b3c11083f70055007e00a8013004201c400f40218042006425e800b002a004c17f8049008e03a42d382a305ca008c0368db080470054009804701d20b94060800a8043004c00a80490a7e007e002800100460cfa00ac0130092005429f805f01a2165c24f4015807e02440e1802d01f6004c024800b02b2007c00a8119006201bc01080a0806300fc04881c301f6011c0f180310249007e07d80110546007c01d803d008e049201dc03f0122070c07d8beb0043366c0e3800d0429005600a803f038600b407d801300220da41e880e3003e008c143401f805a00fc6a080dd00e90056016854b0552005404e81190116051c0594015855201242e5854d007e004c1b4820b00460d02009c019054e063417f800b02b2008400980c3002a1ea439980c5026a26c43e882e5003e055200ac01900160564010801301860014153818d05fe01241b48015097a14fc01d80c5026a26c40f9804102aa1db413587ac808300143be826b100900ee00c84bd0e5e04540aa84ef0e71005600581590042004c06180490352024c0e18091023e00547bc806300721cb402981e30063003401d401583520244009831b036a024c002800b009200440ac82bb00b203f429c847707c2010a009c02106d2012400082a7006200440058159007e03ec06f806100e601a40e180910146047c03a806300fa052408681e30132071c23e806f0026032c05080a500f2084423e80b5002a01040668d3080fb00fc04881c301f60124008800b02b214e400681b7002e366c064809b007a0dec6704075807e070c03e402180920a9c018801100160564010803f01f601840e18073014601a403a807d825600d203ac10f007e02440e1803100c2037c07d801100ea11f40de800d037601ac0f181c7019601bc05080a50e961d1c209874880eb043c01f8091038600040ac80171b3602e41f9844f0bba321a034c03f0122037c1648a5b00d20852039c03f0122070c06f80fb0062004407b807314b6078c034cfa7001a0112010c00b1de619442d88021012e047c79b809080bf0044076405d80322a740348eab15f1015e00c8bb680a3006402840498032002c0248bb680a301245d1810516d1012600c8f231925010e3ba826b0fdd00d601f80bd042900ce00c80a68017014403a8033001600640038af9011e32a40218bfb0212012435886c100ae00fc0018091014600d202bc019011e32a42358af900862fec08480211d321d2c02b8c8307e6065c0b680b70e56391c2118752809319343658df907e6372c01f80cf009e024405b8047039d002e00c8051000e00cc57c8075002203fc08d8043210631ec005864d011a3a84625803f009e022404880470315002e00c800717f631ec841800a806b047c2ef8c82806701441b48033006a00fc0488167023600de027803f038603ec0f1808f0006028c104804f008e) (q (ReplayFast.packedGroup 2 0x79c31c4001800203fc0098007007e00b46a080dd000e003c01f80130012016c006802d1a82027400f806b007a3c6c0114001800200240024001800204bc00540018012002c03180011e2e194c339801902ad0006000800b001a00a4040865319ba3dec0af400f8116001a006c127000d00260a180078006) (ReplayFast.packedGroup 1 0x16c007800700aa004c0048003000200bc04e80610092012c2a585550b2600d403485d50a72))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok22474 : (runProg 6 (evenMask 217) (s22474,get4 s22474 0) p22474).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012556.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H3_R1_H4_R1_H3_R1_H4_R1.H1 := by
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
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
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
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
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
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z324 := (m.lowC 6 0 [7, 4, 14, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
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
  have Z583 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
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
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z726 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z728 := (m.upC 14 0 [15, 12, 46] (by decide))
  have Z731 := (m.upC 14 0 [15, 10, 46] (by decide))
  have Z733 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z737 := (m.upC 14 0 [12, 10, 46] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z742 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z744 := (m.upC 14 0 [6, 30, 46] (by decide))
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
  have Z763 := (m.upC 14 1 [12, 10, 46] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z770 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z799 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z801 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z802 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z803 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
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
  have Z859 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z878 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z911 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z913 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z914 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z916 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z918 := (m.upC 17 1 [16, 25, 49] (by decide))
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
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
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
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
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
  have Z1097 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1098 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1100 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1103 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1106 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1109 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1112 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1132 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1152 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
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
  have Z1205 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1208 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1214 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1225 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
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
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1352 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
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
  have Z1389 := (m.upC 26 1 [30, 58] (by decide))
  have Z1390 := (m.upC 26 1 [18, 10] (by decide))
  have Z1391 := (m.upC 26 1 [18, 58] (by decide))
  have Z1392 := (m.upC 26 1 [10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [27, 24, 30, 18, 10, 58] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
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
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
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
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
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
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1621 := (m.upC 31 0 [29, 23, 63] (by decide))
  have Z1622 := (m.upC 31 0 [29, 15, 63] (by decide))
  have Z1626 := (m.upC 31 0 [23, 15, 63] (by decide))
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
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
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
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2131 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2171 := (m.upC 42 0 [43, 40, 46] (by decide))
  have Z2175 := (m.upC 42 0 [43, 46, 34] (by decide))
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
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2244 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2245 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2248 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2249 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2350 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2355 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2403 := (m.lowC 46 0 [47, 44, 42, 38, 62] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2436 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2438 := (m.upC 47 0 [46, 45, 63] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2441 := (m.upC 47 0 [46, 43, 63] (by decide))
  have Z2442 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2447 := (m.upC 47 0 [45, 43, 63] (by decide))
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2451 := (m.upC 47 0 [45, 63, 15] (by decide))
  have Z2454 := (m.upC 47 0 [43, 63, 15] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2601 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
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
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2714 := (m.upC 52 0 [54, 60, 36] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2827 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2831 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2864 := (m.upC 55 0 [54, 51, 63] (by decide))
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2868 := (m.upC 55 0 [54, 63, 23] (by decide))
  have Z2877 := (m.upC 55 0 [51, 63, 23] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2905 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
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
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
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
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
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
  have Z2999 := (m.sepC 58 (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3066 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3069 := (m.upC 59 0 [63, 51, 43] (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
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
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3174 := (m.upC 61 0 [63, 45, 29] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3188 := (m.upC 61 1 [60, 63, 29] (by decide))
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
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
  have Z3240 := (m.upC 62 1 [63, 60, 46] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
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
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3326 := (m.conC 4 (by decide))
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
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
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
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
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
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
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
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3891 := (m.bitC 63 4 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 49] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 50] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 50] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 49] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 50] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 22, 49] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 50] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 28, 35] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 28, 49] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 28, 59] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 50] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 41, 42] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 41, 49] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 41, 50] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 42, 50] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 42, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 47, 50] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 49, 50] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 49, 55] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 49, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 49, 62] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 50, 55] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 50, 59] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 50, 61] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 50] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 50] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 50, 55] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 49, 61] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 50, 61] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 35, 49] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 50, 61] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 50] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 41, 50] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [19, 49, 61] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 49, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 50, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 50, 62] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 49, 61] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 47, 50] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [28, 49, 61] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [28, 50, 61] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [41, 49, 61] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [41, 50, 61] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 61] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 61] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 55, 61] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 59, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5890 := (m.poolC false [12] [24, 58] 0 1 (by decide))
  have Z5942 := (m.poolC false [53] [24, 58] 0 1 (by decide))
  have Z6017 := (m.poolC false [3, 53] [24] 0 0 (by decide))
  have Z6018 := (m.poolC false [3, 53] [24] 1 0 (by decide))
  have Z6019 := (m.poolC false [3, 53] [58] 0 0 (by decide))
  have Z6020 := (m.poolC false [3, 53] [58] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 12] [24] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 12] [58] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 15] [24] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 15] [58] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 29] [58] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [24] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [58] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 34] [58] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 46] [24] 1 0 (by decide))
  have Z6088 := (m.poolC false [5, 51] [58] 0 1 (by decide))
  have Z6089 := (m.poolC false [5, 53] [24] 0 0 (by decide))
  have Z6090 := (m.poolC false [5, 53] [24] 1 0 (by decide))
  have Z6091 := (m.poolC false [5, 53] [58] 0 0 (by decide))
  have Z6092 := (m.poolC false [5, 53] [58] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 63] [58] 0 1 (by decide))
  have Z6122 := (m.poolC false [6, 23] [24] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 51] [58] 0 1 (by decide))
  have Z6158 := (m.poolC false [6, 53] [24] 1 0 (by decide))
  have Z6162 := (m.poolC false [6, 54] [24] 1 0 (by decide))
  have Z6252 := (m.poolC false [12, 29] [58] 0 1 (by decide))
  have Z6256 := (m.poolC false [12, 33] [58] 0 1 (by decide))
  have Z6260 := (m.poolC false [12, 34] [58] 0 1 (by decide))
  have Z6274 := (m.poolC false [12, 46] [24] 1 0 (by decide))
  have Z6276 := (m.poolC false [12, 46] [58] 0 1 (by decide))
  have Z6280 := (m.poolC false [12, 51] [58] 0 1 (by decide))
  have Z6281 := (m.poolC false [12, 53] [24] 0 0 (by decide))
  have Z6282 := (m.poolC false [12, 53] [24] 1 0 (by decide))
  have Z6283 := (m.poolC false [12, 53] [58] 0 0 (by decide))
  have Z6284 := (m.poolC false [12, 53] [58] 0 1 (by decide))
  have Z6294 := (m.poolC false [15, 17] [24] 1 0 (by decide))
  have Z6306 := (m.poolC false [15, 29] [24] 1 0 (by decide))
  have Z6308 := (m.poolC false [15, 29] [58] 0 1 (by decide))
  have Z6310 := (m.poolC false [15, 33] [24] 1 0 (by decide))
  have Z6336 := (m.poolC false [15, 51] [58] 0 1 (by decide))
  have Z6338 := (m.poolC false [15, 53] [24] 1 0 (by decide))
  have Z6340 := (m.poolC false [15, 53] [58] 0 1 (by decide))
  have Z6348 := (m.poolC false [15, 63] [58] 0 1 (by decide))
  have Z6353 := (m.poolC false [17, 23] [24] 0 0 (by decide))
  have Z6355 := (m.poolC false [17, 23] [58] 0 0 (by decide))
  have Z6358 := (m.poolC false [17, 29] [24] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 33] [24] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 53] [24] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 53] [58] 0 1 (by decide))
  have Z6460 := (m.poolC false [23, 34] [58] 0 1 (by decide))
  have Z6482 := (m.poolC false [23, 53] [24] 1 0 (by decide))
  have Z6484 := (m.poolC false [23, 53] [58] 0 1 (by decide))
  have Z6486 := (m.poolC false [23, 54] [24] 1 0 (by decide))
  have Z6494 := (m.poolC false [29, 33] [24] 1 0 (by decide))
  have Z6520 := (m.poolC false [29, 51] [58] 0 1 (by decide))
  have Z6521 := (m.poolC false [29, 53] [24] 0 0 (by decide))
  have Z6522 := (m.poolC false [29, 53] [24] 1 0 (by decide))
  have Z6523 := (m.poolC false [29, 53] [58] 0 0 (by decide))
  have Z6524 := (m.poolC false [29, 53] [58] 0 1 (by decide))
  have Z6550 := (m.poolC false [33, 46] [24] 1 0 (by decide))
  have Z6554 := (m.poolC false [33, 51] [24] 1 0 (by decide))
  have Z6556 := (m.poolC false [33, 51] [58] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 53] [24] 1 0 (by decide))
  have Z6560 := (m.poolC false [33, 53] [58] 0 1 (by decide))
  have Z6562 := (m.poolC false [33, 54] [24] 1 0 (by decide))
  have Z6566 := (m.poolC false [33, 63] [24] 1 0 (by decide))
  have Z6568 := (m.poolC false [33, 63] [58] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 51] [58] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 53] [24] 1 0 (by decide))
  have Z6592 := (m.poolC false [34, 53] [58] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 54] [58] 0 1 (by decide))
  have Z6600 := (m.poolC false [34, 63] [58] 0 1 (by decide))
  have Z6676 := (m.poolC false [46, 51] [58] 0 1 (by decide))
  have Z6677 := (m.poolC false [46, 53] [24] 0 0 (by decide))
  have Z6678 := (m.poolC false [46, 53] [24] 1 0 (by decide))
  have Z6680 := (m.poolC false [46, 53] [58] 0 1 (by decide))
  have Z6690 := (m.poolC false [51, 53] [24] 1 0 (by decide))
  have Z6702 := (m.poolC false [53, 54] [24] 1 0 (by decide))
  have Z6704 := (m.poolC false [53, 54] [58] 0 1 (by decide))
  have Z6706 := (m.poolC false [53, 63] [24] 1 0 (by decide))
  have Z6708 := (m.poolC false [53, 63] [58] 0 1 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 46] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 23] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 12, 29] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 46] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 12, 53] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 46] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 46, 53] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 46, 54] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 29] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 12, 53] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 63] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 46] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 29, 46] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 46] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 54] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 46, 51] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 46, 53] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 46, 54] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 53, 54] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 12, 29] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 12, 53] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 15, 53] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 23, 33] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 23, 53] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [6, 29, 53] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 33, 53] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 53] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [12, 17, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [12, 17, 53] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 23, 33] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 23, 34] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 23, 51] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 23, 53] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 29, 33] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [12, 29, 46] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 29, 51] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [12, 29, 53] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [12, 29, 54] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 33, 46] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 33, 53] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 33, 54] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 33, 63] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 34, 53] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [12, 46, 53] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 51, 53] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [12, 53, 54] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 29, 53] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 29, 54] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 33, 54] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 34, 53] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 46, 53] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 53, 54] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 53, 63] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 46] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 33, 46] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 46, 53] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 33, 46] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 33, 54] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 46, 51] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 46, 53] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 54] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 53] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [29, 46, 53] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 53, 54] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [29, 53, 63] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 46, 53] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 46, 54] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 46, 63] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 53, 54] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 54, 63] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 46, 53] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 53, 54] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 53, 63] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [46, 51, 53] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [46, 51, 54] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [46, 53, 54] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [46, 53, 63] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  intro h8 h21 h36 h38 h44 h46 h54 h72 h74 h85 h102 h104 h108
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u21 := posOk (f:=f) (i:=21) ((cell (p:=z) (x:=20) (s:=0) (by decide) (by decide)).mpr h21)
  have u36 := negOk (f:=f) (i:=36) (fun eq => h36 ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u46 := posOk (f:=f) (i:=46) ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mpr h46)
  have u54 := negOk (f:=f) (i:=54) (fun eq => h54 ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u74 := posOk (f:=f) (i:=74) ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mpr h74)
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u10 := (R u74 Z459 74)
  have u27 := Z1360
  have u91 := Z1361
  have u37 := Z1871
  have u101 := Z1872
  have u103 := (R u102 (R u101 Z1889 101) 102)
  have u97 := (R u102 (R u101 Z1890 101) 102)
  have u109 := (R u102 (R u101 Z1891 101) 102)
  have u117 := (R u102 (R u101 Z1892 101) 102)
  have u69 := (R u102 (R u101 Z1893 101) 102)
  have u98 := (R u104 (R u102 (R u101 Z1932 101) 102) 104)
  have u110 := (R u104 (R u102 (R u101 Z1933 101) 102) 104)
  have u118 := (R u104 (R u102 (R u101 Z1934 101) 102) 104)
  have u70 := (R u104 (R u102 (R u101 Z1935 101) 102) 104)
  have u57 := Z2912
  have u121 := Z2913
  have u5 := (R u37 (R u21 (R u1 Z213 1) 21) 37)
  have good : Claims4 f s22474 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R (R Z4895 u8 8) u72 72),(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z1037,(R Z5753 u36 36),Z1037,Z1037⟩,⟨(R u44 Z2175 44),(R (R Z7392 u54 54) u118 118),(R u44 Z2175 44),(R u44 Z2175 44)⟩,Z3271⟩,⟨⟨(R (R Z272 u5 5) u38 38),Z5097,(R (R Z272 u5 5) u38 38),(R (R Z272 u5 5) u38 38)⟩,⟨Z1240,(R Z6038 u70 70),Z1240,Z1240⟩,⟨Z2471,(R Z7739 u98 98),Z2471,Z2471⟩,Z3521⟩,⟨⟨Z673,Z5324,Z673,Z673⟩,⟨Z1501,Z6596,Z1501,Z1501⟩,(R u37 (R u21 Z2716 21) 37),Z3839⟩,⟨⟨(R Z829 u72 72),Z5480,(R Z829 u72 72),(R Z829 u72 72)⟩,⟨Z1644,(R (R (R Z6956 u54 54) u70 70) u118 118),Z1644,Z1644⟩,(R u121 Z2979 121),(R (R Z4799 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u1 Z36 1),Z4963,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u21 Z1101 21),(R Z5786 u36 36),(R u21 Z1101 21),(R u21 Z1101 21)⟩,⟨(R u44 Z2236 44),(R Z7449 u98 98),(R u44 Z2236 44),(R u44 Z2236 44)⟩,Z3292⟩,⟨⟨(R u74 Z486 74),Z5137,(R u74 Z486 74),(R u74 Z486 74)⟩,⟨(R Z1330 u10 10),Z6156,(R Z1330 u10 10),(R Z1330 u10 10)⟩,⟨(R (R Z2593 u98 98) u118 118),(R (R Z7795 u54 54) u118 118),(R (R Z2593 u98 98) u118 118),(R (R Z2593 u98 98) u118 118)⟩,Z3613⟩,⟨⟨Z726,Z5382,Z726,Z726⟩,⟨Z1527,(R Z6726 u70 70),Z1527,Z1527⟩,(R (R Z2855 u103 103) u117 117),Z3881⟩,⟨⟨Z916,Z5506,Z916,Z916⟩,⟨(R u37 (R u1 Z1677 1) 37),(R (R Z6999 u70 70) u98 98),(R u37 (R u1 Z1677 1) 37),(R u37 (R u1 Z1677 1) 37)⟩,(R u44 Z3072 44),(R (R Z4820 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u65 Z116 65),Z5038,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1180,Z5820,Z1180,Z1180⟩,⟨(R u46 (R Z2353 u38 38) 46),(R (R Z7519 u54 54) u118 118),(R u46 (R Z2353 u38 38) 46),(R u46 (R Z2353 u38 38) 46)⟩,Z3326⟩,⟨⟨(R u27 Z531 27),Z5172,(R u27 Z531 27),(R u27 Z531 27)⟩,⟨(R u91 Z1387 91),(R Z6310 u98 98),(R u91 Z1387 91),(R u91 Z1387 91)⟩,Z2649,Z3665⟩,⟨⟨Z760,Z5405,Z760,Z760⟩,⟨Z1548,(R (R Z6836 u54 54) u118 118),Z1548,Z1548⟩,Z2903,(R (R Z4756 u8 8) u72 72)⟩,⟨⟨(R u91 Z967 91),Z5661,(R u91 Z967 91),(R u91 Z967 91)⟩,⟨(R u104 Z1850 104),(R (R Z7092 u54 54) u118 118),(R u104 Z1850 104),(R u104 Z1850 104)⟩,(R u121 Z3144 121),(R (R Z4856 u8 8) u72 72)⟩⟩,⟨⟨⟨Z175,Z5076,Z175,Z175⟩,⟨Z1206,Z5855,Z1206,Z1206⟩,⟨(R (R Z2430 u103 103) u109 109),(R (R Z7657 u54 54) u118 118),(R (R Z2430 u103 103) u109 109),(R (R Z2430 u103 103) u109 109)⟩,Z3388⟩,⟨⟨(R u74 Z603 74),Z5192,(R u74 Z603 74),(R u74 Z603 74)⟩,⟨(R u91 Z1426 91),Z6520,(R u91 Z1426 91),(R u91 Z1426 91)⟩,Z2681,Z3757⟩,⟨⟨(R Z801 u8 8),Z5445,(R Z801 u8 8),(R Z801 u8 8)⟩,⟨(R u91 Z1592 91),(R (R Z6922 u70 70) u98 98),(R u91 Z1592 91),(R u91 Z1592 91)⟩,(R u121 Z2941 121),(R (R Z4776 u8 8) u72 72)⟩,⟨⟨Z1016,Z5707,Z1016,Z1016⟩,⟨(R u104 (R u102 Z2048 102) 104),(R Z7333 u98 98),(R u104 (R u102 Z2048 102) 104),(R u104 (R u102 Z2048 102) 104)⟩,Z3240,(R (R Z4875 u8 8) u72 72)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),(R (R Z4900 u8 8) u72 72),(R u1 Z10 1),(R u1 Z10 1)⟩,⟨Z1041,(R Z5764 u36 36),Z1041,Z1041⟩,⟨(R Z2217 u108 108),Z7407,(R Z2217 u108 108),(R Z2217 u108 108)⟩,Z3275⟩,⟨⟨(R (R Z323 u5 5) u8 8),Z5101,(R (R Z323 u5 5) u8 8),(R (R Z323 u5 5) u8 8)⟩,⟨(R Z1250 u72 72),(R Z6060 u70 70),(R Z1250 u72 72),(R Z1250 u72 72)⟩,⟨(R u57 Z2499 57),(R Z7761 u98 98),(R u57 Z2499 57),(R u57 Z2499 57)⟩,Z3546⟩,⟨⟨(R u46 Z680 46),(R Z5353 u36 36),(R u46 Z680 46),(R u46 Z680 46)⟩,⟨Z1505,(R (R Z6678 u54 54) u118 118),Z1505,Z1505⟩,Z2815,Z3859⟩,⟨⟨(R u65 Z866 65),Z5489,(R u65 Z866 65),(R u65 Z866 65)⟩,⟨Z1649,(R Z6973 u70 70),Z1649,Z1649⟩,Z2998,(R (R (R Z4803 u8 8) u36 36) u72 72)⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z5014 u36 36),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1109,Z5799,Z1109,Z1109⟩,⟨(R u44 (R Z2245 u36 36) 44),Z7457,(R u44 (R Z2245 u36 36) 44),(R u44 (R Z2245 u36 36) 44)⟩,Z3300⟩,⟨⟨(R u74 Z497 74),(R Z5153 u36 36),(R u74 Z497 74),(R u74 Z497 74)⟩,⟨(R u74 Z1352 74),(R Z6256 u98 98),(R u74 Z1352 74),(R u74 Z1352 74)⟩,⟨Z2616,(R (R Z7847 u54 54) u118 118),Z2616,Z2616⟩,Z3635⟩,⟨⟨Z737,Z5387,Z737,Z737⟩,⟨Z1535,Z6768,Z1535,Z1535⟩,Z2864,Z3891⟩,⟨⟨Z927,Z5556,Z927,Z927⟩,⟨(R Z1737 u38 38),(R Z7007 u70 70),(R Z1737 u38 38),(R Z1737 u38 38)⟩,(R Z3099 u108 108),(R (R (R Z4828 u8 8) u36 36) u72 72)⟩⟩,⟨⟨⟨(R u65 Z126 65),Z5043,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1184,Z5839,Z1184,Z1184⟩,⟨Z2388,(R (R (R Z7528 u54 54) u98 98) u118 118),Z2388,Z2388⟩,Z3353⟩,⟨⟨(R u91 Z550 91),Z5177,(R u91 Z550 91),(R u91 Z550 91)⟩,⟨(R u91 Z1391 91),Z6348,(R u91 Z1391 91),(R u91 Z1391 91)⟩,Z2656,Z3729⟩,⟨⟨Z765,Z5409,Z765,Z765⟩,⟨Z1553,(R (R Z6853 u54 54) u118 118),Z1553,Z1553⟩,(R u57 Z2929 57),(R (R Z4760 u8 8) u72 72)⟩,⟨⟨(R u91 Z977 91),(R Z5670 u36 36),(R u91 Z977 91),(R u91 Z977 91)⟩,⟨(R (R Z1868 u98 98) u108 108),(R Z7133 u98 98),(R (R Z1868 u98 98) u108 108),(R (R Z1868 u98 98) u108 108)⟩,Z3188,(R (R (R Z4860 u8 8) u36 36) u72 72)⟩⟩,⟨⟨⟨Z182,Z5081,Z182,Z182⟩,⟨Z1214,Z5864,Z1214,Z1214⟩,⟨Z2435,(R (R Z7685 u54 54) u118 118),Z2435,Z2435⟩,Z3446⟩,⟨⟨Z618,Z5221,Z618,Z618⟩,⟨(R u91 Z1430 91),(R (R Z6524 u54 54) u118 118),(R u91 Z1430 91),(R u91 Z1430 91)⟩,Z2689,Z3794⟩,⟨⟨Z807,(R Z5464 u36 36),Z807,Z807⟩,⟨Z1606,(R Z6931 u70 70),Z1606,Z1606⟩,(R u121 Z2945 121),(R (R Z4784 u8 8) u72 72)⟩,⟨⟨Z1025,Z5733,Z1025,Z1025⟩,⟨(R u104 (R (R Z2062 u72 72) u103 103) 104),(R Z7343 u98 98),(R u104 (R (R Z2062 u72 72) u103 103) 104),(R u104 (R (R Z2062 u72 72) u103 103) 104)⟩,Z3257,(R (R Z4882 u8 8) u72 72)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z4943,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u21 (R Z1066 u5 5) 21),(R Z5769 u36 36),(R u21 (R Z1066 u5 5) 21),(R u21 (R Z1066 u5 5) 21)⟩,⟨Z2222,Z7425,Z2222,Z2222⟩,Z3279⟩,⟨⟨(R (R (R Z348 u69 69) u72 72) u103 103),Z5113,(R (R (R Z348 u69 69) u72 72) u103 103),(R (R (R Z348 u69 69) u72 72) u103 103)⟩,⟨(R u57 (R u27 Z1258 27) 57),(R Z6082 u70 70),(R u57 (R u27 Z1258 27) 57),(R u57 (R u27 Z1258 27) 57)⟩,⟨Z2541,(R (R (R Z7766 u54 54) u98 98) u118 118),Z2541,Z2541⟩,Z3574⟩,⟨⟨(R u46 Z687 46),Z5370,(R u46 Z687 46),(R u46 Z687 46)⟩,⟨Z1510,(R (R Z6704 u54 54) u118 118),Z1510,Z1510⟩,Z2827,Z3866⟩,⟨⟨Z898,Z5493,Z898,Z898⟩,⟨Z1653,(R (R Z6982 u70 70) u98 98),Z1653,Z1653⟩,(R u57 (R u27 Z3014 27) 57),(R (R Z4808 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u74 (R u65 Z69 65) 74),Z5022,(R u74 (R u65 Z69 65) 74),(R u74 (R u65 Z69 65) 74)⟩,⟨(R (R (R Z1145 u70 70) u85 85) u118 118),Z5808,(R (R (R Z1145 u70 70) u85 85) u118 118),(R (R (R Z1145 u70 70) u85 85) u118 118)⟩,⟨(R u46 (R u37 Z2285 37) 46),Z7484,(R u46 (R u37 Z2285 37) 46),(R u46 (R u37 Z2285 37) 46)⟩,Z3308⟩,⟨⟨(R u74 Z504 74),Z5160,(R u74 Z504 74),(R u74 Z504 74)⟩,⟨(R u91 Z1378 91),Z6280,(R u91 Z1378 91),(R u91 Z1378 91)⟩,Z2639,Z3642⟩,⟨⟨Z751,Z5394,Z751,Z751⟩,⟨Z1539,(R (R Z6790 u54 54) u118 118),Z1539,Z1539⟩,(R Z2881 u54 54),(R (R Z4740 u8 8) u72 72)⟩,⟨⟨Z932,Z5587,Z932,Z932⟩,⟨(R Z1788 u36 36),(R (R (R Z7031 u54 54) u70 70) u118 118),(R Z1788 u36 36),(R Z1788 u36 36)⟩,(R Z3103 u108 108),(R (R (R Z4839 u8 8) u36 36) u72 72)⟩⟩,⟨⟨⟨Z139,Z5056,Z139,Z139⟩,⟨(R Z1196 u85 85),Z5845,(R Z1196 u85 85),(R Z1196 u85 85)⟩,⟨Z2403,(R (R Z7561 u54 54) u118 118),Z2403,Z2403⟩,Z3375⟩,⟨⟨(R u91 Z558 91),Z5183,(R u91 Z558 91),(R u91 Z558 91)⟩,⟨(R u27 Z1402 27),(R Z6362 u98 98),(R u27 Z1402 27),(R u27 Z1402 27)⟩,Z2665,Z3746⟩,⟨⟨Z772,Z5413,Z772,Z772⟩,⟨(R u27 Z1571 27),(R (R Z6881 u54 54) u118 118),(R u27 Z1571 27),(R u27 Z1571 27)⟩,(R u121 Z2933 121),(R (R Z4764 u8 8) u72 72)⟩,⟨⟨Z985,Z5688,Z985,Z985⟩,⟨(R u37 Z1885 37),Z7295,(R u37 Z1885 37),(R u37 Z1885 37)⟩,(R Z3207 u110 110),(R (R (R Z4865 u8 8) u36 36) u72 72)⟩⟩,⟨⟨⟨(R Z189 u72 72),Z5085,(R Z189 u72 72),(R Z189 u72 72)⟩,⟨(R Z1227 u8 8),Z5871,(R Z1227 u8 8),(R Z1227 u8 8)⟩,⟨(R u44 Z2441 44),(R Z7695 u98 98),(R u44 Z2441 44),(R u44 Z2441 44)⟩,Z3470⟩,⟨⟨(R Z643 u5 5),Z5283,(R Z643 u5 5),(R Z643 u5 5)⟩,⟨Z1476,(R (R (R Z6558 u54 54) u98 98) u118 118),Z1476,Z1476⟩,Z2694,Z3821⟩,⟨⟨Z815,(R Z5469 u36 36),Z815,Z815⟩,⟨Z1626,(R Z6942 u70 70),Z1626,Z1626⟩,(R u57 Z2951 57),(R (R (R Z4789 u8 8) u36 36) u72 72)⟩,⟨⟨Z1029,Z5737,Z1029,Z1029⟩,⟨(R u121 Z2106 121),Z7351,(R u121 Z2106 121),(R u121 Z2106 121)⟩,Z3263,(R (R Z4886 u8 8) u72 72)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4947,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u21 Z1096 21),(R Z5776 u36 36),(R u21 Z1096 21),(R u21 Z1096 21)⟩,⟨(R u44 Z2229 44),Z7440,(R u44 Z2229 44),(R u44 Z2229 44)⟩,Z3283⟩,⟨⟨Z406,Z5132,Z406,Z406⟩,⟨(R u121 (R u91 Z1293 91) 121),(R (R (R Z6091 u54 54) u70 70) u118 118),(R u121 (R u91 Z1293 91) 121),(R u121 (R u91 Z1293 91) 121)⟩,⟨(R Z2589 u118 118),(R (R Z7788 u54 54) u118 118),(R Z2589 u118 118),(R Z2589 u118 118)⟩,Z3596⟩,⟨⟨(R u74 Z703 74),(R Z5376 u36 36),(R u74 Z703 74),(R u74 Z703 74)⟩,⟨Z1515,(R Z6717 u70 70),Z1515,Z1515⟩,Z2839,Z3875⟩,⟨⟨Z910,Z5500,Z910,Z910⟩,⟨Z1657,(R (R Z6992 u70 70) u98 98),Z1657,Z1657⟩,(R u121 (R u91 Z3041 91) 121),(R (R Z4812 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u1 Z101 1),Z5032,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨(R u21 Z1151 21),Z5813,(R u21 Z1151 21),(R u21 Z1151 21)⟩,⟨(R u46 Z2345 46),(R Z7502 u98 98),(R u46 Z2345 46),(R u46 Z2345 46)⟩,Z3312⟩,⟨⟨(R u74 Z509 74),Z5165,(R u74 Z509 74),(R u74 Z509 74)⟩,⟨(R u91 Z1382 91),(R (R Z6284 u54 54) u118 118),(R u91 Z1382 91),(R u91 Z1382 91)⟩,Z2645,Z3649⟩,⟨⟨Z755,Z5401,Z755,Z755⟩,⟨Z1543,(R Z6819 u98 98),Z1543,Z1543⟩,(R u104 Z2893 104),(R (R Z4748 u8 8) u72 72)⟩,⟨⟨Z936,Z5606,Z936,Z936⟩,⟨(R (R Z1813 u97 97) u103 103),Z7057,(R (R Z1813 u97 97) u103 103),(R (R Z1813 u97 97) u103 103)⟩,(R u57 Z3117 57),(R (R Z4850 u8 8) u72 72)⟩⟩,⟨⟨⟨(R (R Z164 u8 8) u36 36),Z5069,(R (R Z164 u8 8) u36 36),(R (R Z164 u8 8) u36 36)⟩,⟨(R Z1200 u85 85),Z5850,(R Z1200 u85 85),(R Z1200 u85 85)⟩,⟨Z2415,(R Z7647 u98 98),Z2415,Z2415⟩,Z3382⟩,⟨⟨(R u74 Z592 74),Z5188,(R u74 Z592 74),(R u74 Z592 74)⟩,⟨(R u91 Z1422 91),(R (R Z6482 u54 54) u118 118),(R u91 Z1422 91),(R u91 Z1422 91)⟩,(R Z2672 u36 36),Z3752⟩,⟨⟨Z777,Z5432,Z777,Z777⟩,⟨(R u91 Z1585 91),(R Z6917 u70 70),(R u91 Z1585 91),(R u91 Z1585 91)⟩,(R u121 Z2937 121),(R (R Z4769 u8 8) u72 72)⟩,⟨⟨Z1005,Z5696,Z1005,Z1005⟩,⟨(R u37 Z1971 37),Z7308,(R u37 Z1971 37),(R u37 Z1971 37)⟩,Z3211,(R (R Z4871 u8 8) u72 72)⟩⟩,⟨⟨⟨(R Z193 u72 72),(R Z5092 u36 36),(R Z193 u72 72),(R Z193 u72 72)⟩,⟨Z1232,(R (R Z6017 u54 54) u118 118),Z1232,Z1232⟩,⟨(R u46 Z2451 46),(R (R Z7730 u54 54) u118 118),(R u46 Z2451 46),(R u46 Z2451 46)⟩,Z3508⟩,⟨⟨(R (R Z668 u69 69) u109 109),(R Z5317 u36 36),(R (R Z668 u69 69) u109 109),(R (R Z668 u69 69) u109 109)⟩,⟨Z1496,(R Z6568 u98 98),Z1496,Z1496⟩,Z2698,Z3825⟩,⟨⟨(R Z824 u72 72),Z5475,(R Z824 u72 72),(R Z824 u72 72)⟩,⟨Z1640,(R Z6947 u70 70),Z1640,Z1640⟩,(R u121 Z2975 121),(R (R Z4794 u8 8) u72 72)⟩,⟨⟨Z1033,Z5748,Z1033,Z1033⟩,⟨(R u44 Z2131 44),(R Z7360 u98 98),(R u44 Z2131 44),(R u44 Z2131 44)⟩,Z3267,(R (R Z4890 u8 8) u72 72)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R (R Z4896 u8 8) u72 72),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z1038,(R Z5755 u36 36),Z1038,Z1038⟩,⟨Z2207,(R (R Z7395 u54 54) u118 118),Z2207,Z2207⟩,Z3272⟩,⟨⟨Z300,Z5098,Z300,Z300⟩,⟨Z1242,(R Z6040 u70 70),Z1242,Z1242⟩,⟨(R u104 Z2481 104),(R Z7740 u98 98),(R u104 Z2481 104),(R u104 Z2481 104)⟩,Z3524⟩,⟨⟨Z674,Z5331,Z674,Z674⟩,⟨Z1502,Z6600,Z1502,Z1502⟩,Z2806,Z3841⟩,⟨⟨Z830,Z5481,Z830,Z830⟩,⟨Z1646,(R Z6957 u70 70),Z1646,Z1646⟩,(R u121 Z2980 121),(R (R Z4800 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4974,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u21 Z1103 21),Z5789,(R u21 Z1103 21),(R u21 Z1103 21)⟩,⟨(R u44 Z2239 44),(R (R (R Z7450 u54 54) u98 98) u118 118),(R u44 Z2239 44),(R u44 Z2239 44)⟩,Z3294⟩,⟨⟨(R u74 Z488 74),(R Z5149 u36 36),(R u74 Z488 74),(R u74 Z488 74)⟩,⟨(R u74 Z1345 74),(R (R Z6158 u54 54) u118 118),(R u74 Z1345 74),(R u74 Z1345 74)⟩,⟨Z2594,(R (R Z7843 u54 54) u118 118),Z2594,Z2594⟩,Z3620⟩,⟨⟨Z728,Z5383,Z728,Z728⟩,⟨Z1528,(R (R (R Z6728 u54 54) u70 70) u118 118),Z1528,Z1528⟩,(R (R Z2856 u103 103) u117 117),Z3882⟩,⟨⟨Z918,Z5507,Z918,Z918⟩,⟨(R (R Z1733 u36 36) u38 38),(R (R Z7000 u70 70) u98 98),(R (R Z1733 u36 36) u38 38),(R (R Z1733 u36 36) u38 38)⟩,Z3074,(R (R Z4822 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u65 Z117 65),Z5039,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1181,Z5822,Z1181,Z1181⟩,⟨(R u46 (R Z2354 u38 38) 46),(R Z7522 u98 98),(R u46 (R Z2354 u38 38) 46),(R u46 (R Z2354 u38 38) 46)⟩,Z3341⟩,⟨⟨(R u91 Z544 91),Z5173,(R u91 Z544 91),(R u91 Z544 91)⟩,⟨(R u91 Z1388 91),Z6336,(R u91 Z1388 91),(R u91 Z1388 91)⟩,Z2651,Z3670⟩,⟨⟨Z761,Z5406,Z761,Z761⟩,⟨Z1549,(R Z6844 u98 98),Z1549,Z1549⟩,(R u104 Z2904 104),(R (R Z4757 u8 8) u72 72)⟩,⟨⟨(R u91 Z970 91),(R Z5663 u36 36),(R u91 Z970 91),(R u91 Z970 91)⟩,⟨(R u104 Z1851 104),(R Z7108 u98 98),(R u104 Z1851 104),(R u104 Z1851 104)⟩,Z3158,(R (R Z4857 u8 8) u72 72)⟩⟩,⟨⟨⟨Z176,(R Z5078 u36 36),Z176,Z176⟩,⟨Z1208,Z5856,Z1208,Z1208⟩,⟨(R (R Z2432 u103 103) u109 109),Z7678,(R (R Z2432 u103 103) u109 109),(R (R Z2432 u103 103) u109 109)⟩,Z3390⟩,⟨⟨(R u74 Z605 74),Z5213,(R u74 Z605 74),(R u74 Z605 74)⟩,⟨(R u91 Z1427 91),(R (R Z6521 u54 54) u118 118),(R u91 Z1427 91),(R u91 Z1427 91)⟩,Z2685,Z3776⟩,⟨⟨(R Z802 u8 8),Z5451,(R Z802 u8 8),(R Z802 u8 8)⟩,⟨(R u91 Z1596 91),(R Z6927 u70 70),(R u91 Z1596 91),(R u91 Z1596 91)⟩,(R u121 Z2942 121),(R (R Z4777 u8 8) u72 72)⟩,⟨⟨Z1018,(R Z5712 u36 36),Z1018,Z1018⟩,⟨(R u104 (R u102 Z2049 102) 104),Z7334,(R u104 (R u102 Z2049 102) 104),(R u104 (R u102 Z2049 102) 104)⟩,Z3245,(R (R Z4876 u8 8) u72 72)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R (R Z4901 u8 8) u72 72),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u21 Z1044 21),(R Z5765 u36 36),(R u21 Z1044 21),(R u21 Z1044 21)⟩,⟨(R Z2219 u108 108),(R (R Z7408 u54 54) u118 118),(R Z2219 u108 108),(R Z2219 u108 108)⟩,Z3276⟩,⟨⟨(R (R Z324 u5 5) u8 8),Z5103,(R (R Z324 u5 5) u8 8),(R (R Z324 u5 5) u8 8)⟩,⟨(R Z1251 u72 72),(R (R Z6062 u70 70) u98 98),(R Z1251 u72 72),(R Z1251 u72 72)⟩,⟨(R u121 Z2516 121),(R Z7762 u98 98),(R u121 Z2516 121),(R u121 Z2516 121)⟩,Z3550⟩,⟨⟨(R u46 Z681 46),Z5354,(R u46 Z681 46),(R u46 Z681 46)⟩,⟨Z1507,(R (R Z6680 u54 54) u118 118),Z1507,Z1507⟩,Z2817,Z3860⟩,⟨⟨(R Z878 u85 85),Z5490,(R Z878 u85 85),(R Z878 u85 85)⟩,⟨Z1650,(R Z6977 u70 70),Z1650,Z1650⟩,Z2999,(R (R Z4804 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z5017 u36 36),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1112,Z5800,Z1112,Z1112⟩,⟨(R u44 (R Z2248 u36 36) 44),(R (R Z7458 u54 54) u118 118),(R u44 (R Z2248 u36 36) 44),(R u44 (R Z2248 u36 36) 44)⟩,Z3303⟩,⟨⟨(R u74 Z499 74),(R Z5154 u36 36),(R u74 Z499 74),(R u74 Z499 74)⟩,⟨(R u74 Z1353 74),Z6260,(R u74 Z1353 74),(R u74 Z1353 74)⟩,⟨Z2626,(R (R Z7849 u54 54) u118 118),Z2626,Z2626⟩,Z3637⟩,⟨⟨Z739,Z5388,Z739,Z739⟩,⟨Z1536,Z6774,Z1536,Z1536⟩,Z2866,(R (R Z4733 u8 8) u72 72)⟩,⟨⟨Z929,Z5567,Z929,Z929⟩,⟨Z1765,(R Z7027 u70 70),Z1765,Z1765⟩,Z3100,(R (R Z4833 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u65 Z127 65),Z5047,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1193,Z5841,Z1193,Z1193⟩,⟨Z2389,(R Z7530 u98 98),Z2389,Z2389⟩,Z3359⟩,⟨⟨(R u91 Z554 91),Z5178,(R u91 Z554 91),(R u91 Z554 91)⟩,⟨(R u91 Z1392 91),Z6353,(R u91 Z1392 91),(R u91 Z1392 91)⟩,Z2658,Z3742⟩,⟨⟨Z768,Z5410,Z768,Z768⟩,⟨(R u27 Z1565 27),(R (R Z6875 u54 54) u118 118),(R u27 Z1565 27),(R u27 Z1565 27)⟩,(R u121 Z2930 121),(R (R Z4761 u8 8) u72 72)⟩,⟨⟨(R u91 Z979 91),Z5676,(R u91 Z979 91),(R u91 Z979 91)⟩,⟨(R u37 Z1880 37),(R (R (R Z7134 u54 54) u98 98) u118 118),(R u37 Z1880 37),(R u37 Z1880 37)⟩,Z3197,(R (R (R Z4861 u8 8) u36 36) u72 72)⟩⟩,⟨⟨⟨Z183,Z5082,Z183,Z183⟩,⟨Z1219,Z5866,Z1219,Z1219⟩,⟨(R u46 (R u44 Z2436 44) 46),(R (R Z7686 u54 54) u118 118),(R u46 (R u44 Z2436 44) 46),(R u46 (R u44 Z2436 44) 46)⟩,Z3447⟩,⟨⟨Z621,Z5233,Z621,Z621⟩,⟨Z1447,(R Z6550 u98 98),Z1447,Z1447⟩,Z2690,Z3795⟩,⟨⟨Z809,(R Z5465 u36 36),Z809,Z809⟩,⟨Z1620,(R Z6934 u70 70),Z1620,Z1620⟩,(R u57 Z2947 57),(R (R Z4785 u8 8) u72 72)⟩,⟨⟨Z1026,Z5734,Z1026,Z1026⟩,⟨Z2086,Z7348,Z2086,Z2086⟩,Z3259,(R (R Z4883 u8 8) u72 72)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4944,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u21 (R Z1067 u5 5) 21),(R Z5771 u36 36),(R u21 (R Z1067 u5 5) 21),(R u21 (R Z1067 u5 5) 21)⟩,⟨(R u44 Z2224 44),Z7429,(R u44 Z2224 44),(R u44 Z2224 44)⟩,Z3280⟩,⟨⟨(R (R (R Z349 u69 69) u72 72) u103 103),(R Z5128 u36 36),(R (R (R Z349 u69 69) u72 72) u103 103),(R (R (R Z349 u69 69) u72 72) u103 103)⟩,⟨(R u57 (R u27 Z1267 27) 57),(R Z6088 u70 70),(R u57 (R u27 Z1267 27) 57),(R u57 (R u27 Z1267 27) 57)⟩,⟨Z2557,(R (R (R Z7767 u54 54) u98 98) u118 118),Z2557,Z2557⟩,Z3579⟩,⟨⟨(R u46 Z691 46),Z5372,(R u46 Z691 46),(R u46 Z691 46)⟩,⟨Z1511,(R (R Z6706 u54 54) u118 118),Z1511,Z1511⟩,Z2829,Z3868⟩,⟨⟨Z901,Z5494,Z901,Z901⟩,⟨Z1654,(R Z6987 u70 70),Z1654,Z1654⟩,(R u121 (R u91 Z3029 91) 121),(R (R Z4809 u8 8) u72 72)⟩⟩,⟨⟨⟨Z88,Z5026,Z88,Z88⟩,⟨(R (R (R Z1146 u70 70) u85 85) u118 118),Z5809,(R (R (R Z1146 u70 70) u85 85) u118 118),(R (R (R Z1146 u70 70) u85 85) u118 118)⟩,⟨(R u37 Z2291 37),Z7485,(R u37 Z2291 37),(R u37 Z2291 37)⟩,Z3309⟩,⟨⟨(R u74 Z506 74),Z5161,(R u74 Z506 74),(R u74 Z506 74)⟩,⟨(R u91 Z1379 91),(R (R Z6281 u54 54) u118 118),(R u91 Z1379 91),(R u91 Z1379 91)⟩,Z2641,Z3644⟩,⟨⟨Z752,Z5397,Z752,Z752⟩,⟨Z1540,Z6794,Z1540,Z1540⟩,Z2890,(R (R (R Z4741 u8 8) u36 36) u72 72)⟩,⟨⟨Z933,Z5591,Z933,Z933⟩,⟨Z1799,(R Z7032 u70 70),Z1799,Z1799⟩,Z3105,(R (R Z4843 u8 8) u72 72)⟩⟩,⟨⟨⟨Z141,Z5061,Z141,Z141⟩,⟨(R Z1197 u85 85),Z5847,(R Z1197 u85 85),(R Z1197 u85 85)⟩,⟨Z2404,(R (R Z7565 u54 54) u118 118),Z2404,Z2404⟩,Z3376⟩,⟨⟨Z560,Z5184,Z560,Z560⟩,⟨(R u27 Z1403 27),(R (R Z6390 u54 54) u118 118),(R u27 Z1403 27),(R u27 Z1403 27)⟩,(R Z2668 u36 36),Z3747⟩,⟨⟨Z773,Z5415,Z773,Z773⟩,⟨(R u27 Z1572 27),(R (R Z6882 u54 54) u118 118),(R u27 Z1572 27),(R u27 Z1572 27)⟩,(R u121 Z2934 121),(R (R Z4765 u8 8) u72 72)⟩,⟨⟨Z989,Z5690,Z989,Z989⟩,⟨(R (R u37 (R Z1888 u5 5) 37) u38 38),Z7296,(R (R u37 (R Z1888 u5 5) 37) u38 38),(R (R u37 (R Z1888 u5 5) 37) u38 38)⟩,(R (R Z3208 u110 110) u118 118),(R (R Z4868 u8 8) u72 72)⟩⟩,⟨⟨⟨(R Z190 u72 72),Z5086,(R Z190 u72 72),(R Z190 u72 72)⟩,⟨Z1228,Z5872,Z1228,Z1228⟩,⟨(R u44 Z2442 44),(R (R Z7702 u54 54) u118 118),(R u44 Z2442 44),(R u44 Z2442 44)⟩,Z3472⟩,⟨⟨Z647,Z5305,Z647,Z647⟩,⟨Z1483,(R (R (R Z6560 u54 54) u98 98) u118 118),Z1483,Z1483⟩,Z2695,Z3822⟩,⟨⟨Z816,(R Z5470 u36 36),Z816,Z816⟩,⟨Z1634,(R (R (R Z6943 u54 54) u70 70) u118 118),Z1634,Z1634⟩,(R u57 Z2952 57),(R (R Z4790 u8 8) u72 72)⟩,⟨⟨Z1030,Z5740,Z1030,Z1030⟩,⟨Z2117,(R Z7357 u98 98),Z2117,Z2117⟩,Z3264,(R (R Z4887 u8 8) u72 72)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4948,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u21 Z1097 21),(R Z5780 u36 36),(R u21 Z1097 21),(R u21 Z1097 21)⟩,⟨(R u44 Z2230 44),(R (R Z7441 u54 54) u118 118),(R u44 Z2230 44),(R u44 Z2230 44)⟩,Z3284⟩,⟨⟨(R u74 (R u65 Z434 65) 74),Z5134,(R u74 (R u65 Z434 65) 74),(R u74 (R u65 Z434 65) 74)⟩,⟨(R u121 (R u91 Z1295 91) 121),(R (R (R Z6092 u54 54) u70 70) u118 118),(R u121 (R u91 Z1295 91) 121),(R u121 (R u91 Z1295 91) 121)⟩,⟨(R (R Z2590 u98 98) u118 118),(R (R Z7791 u54 54) u118 118),(R (R Z2590 u98 98) u118 118),(R (R Z2590 u98 98) u118 118)⟩,Z3598⟩,⟨⟨(R u74 Z709 74),(R Z5377 u36 36),(R u74 Z709 74),(R u74 Z709 74)⟩,⟨Z1518,(R Z6719 u70 70),Z1518,Z1518⟩,Z2841,Z3876⟩,⟨⟨Z911,Z5502,Z911,Z911⟩,⟨Z1658,(R (R Z6996 u70 70) u98 98),Z1658,Z1658⟩,Z3052,(R (R Z4815 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u1 Z103 1),Z5033,(R u1 Z103 1),(R u1 Z103 1)⟩,⟨(R u21 Z1152 21),Z5814,(R u21 Z1152 21),(R u21 Z1152 21)⟩,⟨(R u46 Z2348 46),Z7503,(R u46 Z2348 46),(R u46 Z2348 46)⟩,Z3314⟩,⟨⟨(R u74 Z510 74),Z5168,(R u74 Z510 74),(R u74 Z510 74)⟩,⟨(R u91 Z1383 91),Z6294,(R u91 Z1383 91),(R u91 Z1383 91)⟩,Z2646,Z3651⟩,⟨⟨Z757,Z5402,Z757,Z757⟩,⟨Z1544,Z6824,Z1544,Z1544⟩,Z2894,(R (R Z4752 u8 8) u72 72)⟩,⟨⟨(R u27 Z941 27),Z5635,(R u27 Z941 27),(R u27 Z941 27)⟩,⟨(R (R Z1814 u97 97) u103 103),(R (R Z7065 u54 54) u118 118),(R (R Z1814 u97 97) u103 103),(R (R Z1814 u97 97) u103 103)⟩,(R u57 Z3118 57),(R (R Z4852 u8 8) u72 72)⟩⟩,⟨⟨⟨(R Z165 u36 36),Z5072,(R Z165 u36 36),(R Z165 u36 36)⟩,⟨Z1201,Z5851,Z1201,Z1201⟩,⟨Z2418,(R Z7648 u98 98),Z2418,Z2418⟩,Z3384⟩,⟨⟨(R u74 Z593 74),Z5189,(R u74 Z593 74),(R u74 Z593 74)⟩,⟨(R u91 Z1423 91),(R (R Z6484 u54 54) u118 118),(R u91 Z1423 91),(R u91 Z1423 91)⟩,(R Z2673 u36 36),Z3753⟩,⟨⟨Z780,Z5440,Z780,Z780⟩,⟨(R u91 Z1586 91),(R Z6918 u70 70),(R u91 Z1586 91),(R u91 Z1586 91)⟩,(R u121 Z2938 121),(R (R Z4770 u8 8) u72 72)⟩,⟨⟨Z1008,Z5700,Z1008,Z1008⟩,⟨(R u37 Z1972 37),(R Z7310 u98 98),(R u37 Z1972 37),(R u37 Z1972 37)⟩,Z3219,(R (R Z4872 u8 8) u72 72)⟩⟩,⟨⟨⟨(R (R (R Z269 u5 5) u8 8) u38 38),Z5093,(R (R (R Z269 u5 5) u8 8) u38 38),(R (R (R Z269 u5 5) u8 8) u38 38)⟩,⟨Z1234,(R (R Z6018 u54 54) u118 118),Z1234,Z1234⟩,⟨(R u44 Z2454 44),(R (R Z7731 u54 54) u118 118),(R u44 Z2454 44),(R u44 Z2454 44)⟩,Z3512⟩,⟨⟨(R (R Z669 u69 69) u109 109),Z5318,(R (R Z669 u69 69) u109 109),(R (R Z669 u69 69) u109 109)⟩,⟨(R Z1498 u85 85),Z6588,(R Z1498 u85 85),(R Z1498 u85 85)⟩,Z2699,Z3829⟩,⟨⟨(R Z825 u72 72),Z5476,(R Z825 u72 72),(R Z825 u72 72)⟩,⟨Z1641,(R (R Z6949 u70 70) u98 98),Z1641,Z1641⟩,(R u121 Z2976 121),(R (R Z4795 u8 8) u72 72)⟩,⟨⟨Z1034,Z5749,Z1034,Z1034⟩,⟨(R (R (R Z2164 u98 98) u108 108) u110 110),(R Z7361 u98 98),(R (R (R Z2164 u98 98) u108 108) u110 110),(R (R (R Z2164 u98 98) u108 108) u110 110)⟩,Z3268,(R (R Z4891 u8 8) u72 72)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R (R Z4898 u8 8) u72 72),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z1039,(R Z5757 u36 36),Z1039,Z1039⟩,⟨Z2211,Z7399,Z2211,Z2211⟩,Z3273⟩,⟨⟨(R (R Z321 u5 5) u8 8),Z5099,(R (R Z321 u5 5) u8 8),(R (R Z321 u5 5) u8 8)⟩,⟨Z1245,(R Z6042 u70 70),Z1245,Z1245⟩,⟨(R (R Z2484 u108 108) u110 110),(R Z7759 u98 98),(R (R Z2484 u108 108) u110 110),(R (R Z2484 u108 108) u110 110)⟩,Z3525⟩,⟨⟨(R u46 Z675 46),Z5335,(R u46 Z675 46),(R u46 Z675 46)⟩,⟨Z1503,Z6676,Z1503,Z1503⟩,Z2807,Z3854⟩,⟨⟨(R u21 (R u1 Z836 1) 21),Z5487,(R u21 (R u1 Z836 1) 21),(R u21 (R u1 Z836 1) 21)⟩,⟨Z1647,(R Z6958 u70 70),Z1647,Z1647⟩,(R u121 Z2981 121),(R (R Z4801 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u1 Z39 1),Z5005,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1106,Z5793,Z1106,Z1106⟩,⟨(R u44 Z2242 44),(R Z7451 u98 98),(R u44 Z2242 44),(R u44 Z2242 44)⟩,Z3297⟩,⟨⟨(R u74 Z489 74),(R Z5151 u36 36),(R u74 Z489 74),(R u74 Z489 74)⟩,⟨(R u74 Z1347 74),Z6162,(R u74 Z1347 74),(R u74 Z1347 74)⟩,⟨Z2600,Z7844,Z2600,Z2600⟩,Z3632⟩,⟨⟨Z731,Z5385,Z731,Z731⟩,⟨Z1529,(R (R Z6745 u54 54) u118 118),Z1529,Z1529⟩,(R Z2857 u103 103),Z3884⟩,⟨⟨Z924,Z5508,Z924,Z924⟩,⟨(R (R Z1734 u36 36) u38 38),(R Z7004 u70 70),(R (R Z1734 u36 36) u38 38),(R (R Z1734 u36 36) u38 38)⟩,Z3093,(R (R Z4823 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u65 Z118 65),Z5041,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1182,Z5837,Z1182,Z1182⟩,⟨(R u46 (R Z2355 u38 38) 46),(R Z7526 u98 98),(R u46 (R Z2355 u38 38) 46),(R u46 (R Z2355 u38 38) 46)⟩,Z3351⟩,⟨⟨(R u91 Z546 91),Z5175,(R u91 Z546 91),(R u91 Z546 91)⟩,⟨(R u91 Z1389 91),(R (R Z6338 u54 54) u118 118),(R u91 Z1389 91),(R u91 Z1389 91)⟩,Z2652,Z3697⟩,⟨⟨Z763,Z5407,Z763,Z763⟩,⟨Z1550,(R (R (R Z6845 u54 54) u98 98) u118 118),Z1550,Z1550⟩,(R u104 Z2905 104),(R (R (R Z4758 u8 8) u36 36) u72 72)⟩,⟨⟨(R u91 Z971 91),(R Z5664 u36 36),(R u91 Z971 91),(R u91 Z971 91)⟩,⟨Z1854,(R (R Z7115 u54 54) u118 118),Z1854,Z1854⟩,(R u46 Z3174 46),(R (R Z4858 u8 8) u72 72)⟩⟩,⟨⟨⟨Z177,Z5079,Z177,Z177⟩,⟨Z1210,Z5857,Z1210,Z1210⟩,⟨(R Z2433 u103 103),(R (R Z7679 u54 54) u118 118),(R Z2433 u103 103),(R Z2433 u103 103)⟩,Z3441⟩,⟨⟨Z608,Z5214,Z608,Z608⟩,⟨(R u91 Z1428 91),(R (R Z6522 u54 54) u118 118),(R u91 Z1428 91),(R u91 Z1428 91)⟩,Z2687,Z3780⟩,⟨⟨(R Z803 u8 8),Z5452,(R Z803 u8 8),(R Z803 u8 8)⟩,⟨(R u91 Z1597 91),(R Z6928 u70 70),(R u91 Z1597 91),(R u91 Z1597 91)⟩,(R u121 Z2943 121),(R (R Z4781 u8 8) u72 72)⟩,⟨⟨Z1021,(R Z5716 u36 36),Z1021,Z1021⟩,⟨(R u104 (R u102 Z2051 102) 104),Z7339,(R u104 (R u102 Z2051 102) 104),(R u104 (R u102 Z2051 102) 104)⟩,Z3246,(R (R Z4878 u8 8) u72 72)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R (R Z4902 u8 8) u72 72),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u21 (R Z1063 u5 5) 21),(R Z5767 u36 36),(R u21 (R Z1063 u5 5) 21),(R u21 (R Z1063 u5 5) 21)⟩,⟨(R Z2220 u108 108),Z7410,(R Z2220 u108 108),(R Z2220 u108 108)⟩,Z3277⟩,⟨⟨(R Z326 u5 5),Z5111,(R Z326 u5 5),(R Z326 u5 5)⟩,⟨(R Z1252 u72 72),(R (R Z6064 u70 70) u98 98),(R Z1252 u72 72),(R Z1252 u72 72)⟩,⟨(R u121 Z2523 121),(R (R (R Z7763 u54 54) u98 98) u118 118),(R u121 Z2523 121),(R u121 Z2523 121)⟩,Z3564⟩,⟨⟨Z685,Z5361,Z685,Z685⟩,⟨Z1508,(R (R Z6690 u54 54) u118 118),Z1508,Z1508⟩,Z2821,Z3861⟩,⟨⟨Z883,Z5491,Z883,Z883⟩,⟨Z1651,(R Z6978 u70 70),Z1651,Z1651⟩,(R u57 (R u27 Z3003 27) 57),(R (R Z4806 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u74 (R u65 Z63 65) 74),(R Z5018 u36 36),(R u74 (R u65 Z63 65) 74),(R u74 (R u65 Z63 65) 74)⟩,⟨Z1132,Z5805,Z1132,Z1132⟩,⟨(R u44 (R Z2249 u36 36) 44),(R (R Z7480 u54 54) u118 118),(R u44 (R Z2249 u36 36) 44),(R u44 (R Z2249 u36 36) 44)⟩,Z3305⟩,⟨⟨(R u74 Z501 74),(R Z5155 u36 36),(R u74 Z501 74),(R u74 Z501 74)⟩,⟨Z1355,Z6274,Z1355,Z1355⟩,⟨Z2627,(R (R Z7850 u54 54) u118 118),Z2627,Z2627⟩,Z3639⟩,⟨⟨Z742,Z5389,Z742,Z742⟩,⟨Z1537,(R (R Z6776 u54 54) u118 118),Z1537,Z1537⟩,Z2868,(R (R Z4735 u8 8) u72 72)⟩,⟨⟨Z930,Z5584,Z930,Z930⟩,⟨(R Z1786 u36 36),(R (R (R Z7028 u54 54) u70 70) u118 118),(R Z1786 u36 36),(R Z1786 u36 36)⟩,(R Z3101 u108 108),(R (R Z4834 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u65 Z129 65),Z5053,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z1194,Z5843,Z1194,Z1194⟩,⟨Z2392,(R (R Z7536 u54 54) u118 118),Z2392,Z2392⟩,Z3372⟩,⟨⟨(R u91 Z555 91),Z5180,(R u91 Z555 91),(R u91 Z555 91)⟩,⟨(R u91 Z1393 91),Z6355,(R u91 Z1393 91),(R u91 Z1393 91)⟩,Z2660,Z3743⟩,⟨⟨Z770,Z5411,Z770,Z770⟩,⟨(R u27 Z1566 27),Z6876,(R u27 Z1566 27),(R u27 Z1566 27)⟩,(R u121 Z2931 121),(R (R Z4762 u8 8) u72 72)⟩,⟨⟨(R u91 Z980 91),Z5677,(R u91 Z980 91),(R u91 Z980 91)⟩,⟨(R u37 Z1882 37),(R Z7135 u98 98),(R u37 Z1882 37),(R u37 Z1882 37)⟩,(R (R Z3205 u110 110) u118 118),(R (R (R Z4863 u8 8) u36 36) u72 72)⟩⟩,⟨⟨⟨Z187,Z5083,Z187,Z187⟩,⟨(R Z1224 u8 8),Z5869,(R Z1224 u8 8),(R Z1224 u8 8)⟩,⟨(R u46 Z2438 46),(R Z7693 u98 98),(R u46 Z2438 46),(R u46 Z2438 46)⟩,Z3449⟩,⟨⟨(R Z640 u5 5),(R Z5271 u36 36),(R Z640 u5 5),(R Z640 u5 5)⟩,⟨(R u21 Z1455 21),(R Z6554 u98 98),(R u21 Z1455 21),(R u21 Z1455 21)⟩,Z2691,Z3799⟩,⟨⟨Z810,(R Z5467 u36 36),Z810,Z810⟩,⟨Z1621,(R Z6935 u70 70),Z1621,Z1621⟩,(R u57 Z2949 57),(R (R Z4786 u8 8) u72 72)⟩,⟨⟨Z1027,Z5735,Z1027,Z1027⟩,⟨(R u121 Z2093 121),Z7349,(R u121 Z2093 121),(R u121 Z2093 121)⟩,Z3260,(R (R Z4884 u8 8) u72 72)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4945,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u21 (R Z1068 u5 5) 21),(R Z5774 u36 36),(R u21 (R Z1068 u5 5) 21),(R u21 (R Z1068 u5 5) 21)⟩,⟨(R u44 Z2226 44),Z7430,(R u44 Z2226 44),(R u44 Z2226 44)⟩,Z3281⟩,⟨⟨(R (R (R Z350 u69 69) u72 72) u103 103),Z5129,(R (R (R Z350 u69 69) u72 72) u103 103),(R (R (R Z350 u69 69) u72 72) u103 103)⟩,⟨(R u57 (R u27 Z1269 27) 57),(R (R (R Z6089 u54 54) u70 70) u118 118),(R u57 (R u27 Z1269 27) 57),(R u57 (R u27 Z1269 27) 57)⟩,⟨(R Z2563 u54 54),(R Z7768 u98 98),(R Z2563 u54 54),(R Z2563 u54 54)⟩,Z3589⟩,⟨⟨(R u74 Z698 74),(R Z5373 u36 36),(R u74 Z698 74),(R u74 Z698 74)⟩,⟨Z1513,(R (R Z6708 u54 54) u118 118),Z1513,Z1513⟩,Z2830,Z3873⟩,⟨⟨Z906,Z5496,Z906,Z906⟩,⟨Z1655,(R Z6988 u70 70),Z1655,Z1655⟩,(R u121 (R u91 Z3038 91) 121),(R (R Z4810 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u1 Z89 1),Z5028,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R (R Z1147 u70 70) u118 118),Z5811,(R (R Z1147 u70 70) u118 118),(R (R Z1147 u70 70) u118 118)⟩,⟨(R u46 Z2341 46),(R (R Z7486 u54 54) u118 118),(R u46 Z2341 46),(R u46 Z2341 46)⟩,Z3310⟩,⟨⟨(R u74 Z507 74),Z5162,(R u74 Z507 74),(R u74 Z507 74)⟩,⟨(R u91 Z1380 91),(R (R Z6282 u54 54) u118 118),(R u91 Z1380 91),(R u91 Z1380 91)⟩,Z2642,Z3645⟩,⟨⟨Z753,Z5399,Z753,Z753⟩,⟨Z1541,(R Z6796 u98 98),Z1541,Z1541⟩,(R u104 Z2891 104),(R (R Z4744 u8 8) u72 72)⟩,⟨⟨Z934,Z5596,Z934,Z934⟩,⟨Z1801,(R (R (R Z7034 u54 54) u70 70) u118 118),Z1801,Z1801⟩,(R u57 Z3106 57),(R (R Z4846 u8 8) u72 72)⟩⟩,⟨⟨⟨(R Z162 u8 8),Z5065,(R Z162 u8 8),(R Z162 u8 8)⟩,⟨(R Z1198 u85 85),Z5848,(R Z1198 u85 85),(R Z1198 u85 85)⟩,⟨Z2406,(R (R Z7640 u54 54) u118 118),Z2406,Z2406⟩,Z3378⟩,⟨⟨Z565,Z5185,Z565,Z565⟩,⟨(R u27 Z1404 27),(R (R Z6392 u54 54) u118 118),(R u27 Z1404 27),(R u27 Z1404 27)⟩,(R Z2670 u36 36),Z3749⟩,⟨⟨Z774,Z5417,Z774,Z774⟩,⟨(R u91 Z1580 91),(R Z6897 u70 70),(R u91 Z1580 91),(R u91 Z1580 91)⟩,(R u121 Z2935 121),(R (R Z4766 u8 8) u72 72)⟩,⟨⟨Z1001,Z5691,Z1001,Z1001⟩,⟨(R u37 Z1969 37),Z7303,(R u37 Z1969 37),(R u37 Z1969 37)⟩,(R (R Z3209 u110 110) u118 118),(R (R Z4869 u8 8) u72 72)⟩⟩,⟨⟨⟨Z191,Z5087,Z191,Z191⟩,⟨Z1229,Z5890,Z1229,Z1229⟩,⟨(R u46 (R u44 Z2447 44) 46),(R (R Z7724 u54 54) u118 118),(R u46 (R u44 Z2447 44) 46),(R u46 (R u44 Z2447 44) 46)⟩,Z3491⟩,⟨⟨(R Z665 u69 69),Z5308,(R Z665 u69 69),(R Z665 u69 69)⟩,⟨(R Z1494 u85 85),(R Z6562 u98 98),(R Z1494 u85 85),(R Z1494 u85 85)⟩,Z2696,Z3823⟩,⟨⟨Z819,Z5473,Z819,Z819⟩,⟨Z1635,(R Z6944 u70 70),Z1635,Z1635⟩,(R u121 Z2973 121),(R (R Z4792 u8 8) u72 72)⟩,⟨⟨Z1031,Z5744,Z1031,Z1031⟩,⟨(R u44 Z2119 44),(R Z7358 u98 98),(R u44 Z2119 44),(R u44 Z2119 44)⟩,Z3265,(R (R Z4888 u8 8) u72 72)⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u69 69) u97 97),Z4957,(R (R (R u65 Z34 65) u69 69) u97 97),(R (R (R u65 Z34 65) u69 69) u97 97)⟩,⟨(R u21 Z1098 21),(R Z5783 u36 36),(R u21 Z1098 21),(R u21 Z1098 21)⟩,⟨(R u44 Z2233 44),Z7442,(R u44 Z2233 44),(R u44 Z2233 44)⟩,Z3290⟩,⟨⟨(R u74 (R u65 Z437 65) 74),Z5135,(R u74 (R u65 Z437 65) 74),(R u74 (R u65 Z437 65) 74)⟩,⟨(R u121 (R u91 Z1296 91) 121),(R Z6100 u70 70),(R u121 (R u91 Z1296 91) 121),(R u121 (R u91 Z1296 91) 121)⟩,⟨(R Z2591 u98 98),Z7792,(R Z2591 u98 98),(R Z2591 u98 98)⟩,Z3603⟩,⟨⟨(R (R Z721 u70 70) u110 110),(R Z5378 u36 36),(R (R Z721 u70 70) u110 110),(R (R Z721 u70 70) u110 110)⟩,⟨Z1520,(R Z6720 u70 70),Z1520,Z1520⟩,Z2850,Z3877⟩,⟨⟨Z913,Z5503,Z913,Z913⟩,⟨(R u37 (R u1 Z1666 1) 37),(R (R Z6997 u70 70) u98 98),(R u37 (R u1 Z1666 1) 37),(R u37 (R u1 Z1666 1) 37)⟩,(R u44 Z3066 44),(R (R (R Z4816 u8 8) u36 36) u72 72)⟩⟩,⟨⟨⟨(R u1 Z104 1),Z5035,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z1158,Z5815,Z1158,Z1158⟩,⟨(R u46 (R Z2350 u38 38) 46),Z7507,(R u46 (R Z2350 u38 38) 46),(R u46 (R Z2350 u38 38) 46)⟩,Z3315⟩,⟨⟨(R u74 Z511 74),Z5170,(R u74 Z511 74),(R u74 Z511 74)⟩,⟨(R u91 Z1384 91),Z6306,(R u91 Z1384 91),(R u91 Z1384 91)⟩,Z2647,Z3661⟩,⟨⟨Z758,Z5403,Z758,Z758⟩,⟨Z1546,Z6825,Z1546,Z1546⟩,(R u104 Z2895 104),(R (R Z4753 u8 8) u72 72)⟩,⟨⟨(R u27 Z945 27),Z5636,(R u27 Z945 27),(R u27 Z945 27)⟩,⟨(R Z1815 u97 97),Z7078,(R Z1815 u97 97),(R Z1815 u97 97)⟩,(R u121 Z3132 121),(R (R Z4854 u8 8) u72 72)⟩⟩,⟨⟨⟨(R (R Z166 u8 8) u36 36),Z5073,(R (R Z166 u8 8) u36 36),(R (R Z166 u8 8) u36 36)⟩,⟨Z1202,Z5853,Z1202,Z1202⟩,⟨Z2427,(R (R (R Z7649 u54 54) u98 98) u118 118),Z2427,Z2427⟩,Z3385⟩,⟨⟨Z596,Z5190,Z596,Z596⟩,⟨(R u91 Z1424 91),Z6486,(R u91 Z1424 91),(R u91 Z1424 91)⟩,Z2674,Z3754⟩,⟨⟨Z796,Z5441,Z796,Z796⟩,⟨(R u91 Z1590 91),(R Z6920 u70 70),(R u91 Z1590 91),(R u91 Z1590 91)⟩,(R u121 Z2939 121),(R (R (R Z4774 u8 8) u36 36) u72 72)⟩,⟨⟨Z1011,Z5703,Z1011,Z1011⟩,⟨(R u37 Z1973 37),Z7311,(R u37 Z1973 37),(R u37 Z1973 37)⟩,Z3233,(R (R Z4873 u8 8) u72 72)⟩⟩,⟨⟨⟨(R (R (R Z270 u5 5) u8 8) u38 38),Z5095,(R (R (R Z270 u5 5) u8 8) u38 38),(R (R (R Z270 u5 5) u8 8) u38 38)⟩,⟨Z1236,(R (R Z6019 u54 54) u118 118),Z1236,Z1236⟩,⟨(R u104 Z2469 104),(R Z7737 u98 98),(R u104 Z2469 104),(R u104 Z2469 104)⟩,Z3517⟩,⟨⟨(R (R Z670 u69 69) u109 109),Z5321,(R (R Z670 u69 69) u109 109),(R (R Z670 u69 69) u109 109)⟩,⟨(R Z1499 u85 85),(R (R Z6590 u54 54) u118 118),(R Z1499 u85 85),(R Z1499 u85 85)⟩,(R u37 Z2712 37),Z3830⟩,⟨⟨(R Z827 u72 72),Z5478,(R Z827 u72 72),(R Z827 u72 72)⟩,⟨Z1642,(R Z6950 u70 70),Z1642,Z1642⟩,(R u121 Z2977 121),(R (R Z4796 u8 8) u72 72)⟩,⟨⟨Z1035,Z5750,Z1035,Z1035⟩,⟨Z2170,(R (R Z7367 u54 54) u118 118),Z2170,Z2170⟩,Z3269,(R (R Z4893 u8 8) u72 72)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),(R (R Z4899 u8 8) u72 72),(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z1040,(R Z5761 u36 36),Z1040,Z1040⟩,⟨Z2214,(R Z7401 u98 98),Z2214,Z2214⟩,Z3274⟩,⟨⟨(R (R Z322 u5 5) u8 8),Z5100,(R (R Z322 u5 5) u8 8),(R (R Z322 u5 5) u8 8)⟩,⟨(R Z1248 u72 72),(R Z6044 u70 70),(R Z1248 u72 72),(R Z1248 u72 72)⟩,⟨(R u57 Z2490 57),(R (R (R Z7760 u54 54) u98 98) u118 118),(R u57 Z2490 57),(R u57 Z2490 57)⟩,Z3545⟩,⟨⟨Z679,Z5338,Z679,Z679⟩,⟨Z1504,(R (R Z6677 u54 54) u118 118),Z1504,Z1504⟩,Z2811,Z3858⟩,⟨⟨(R u65 Z859 65),Z5488,(R u65 Z859 65),(R u65 Z859 65)⟩,⟨Z1648,(R (R Z6972 u70 70) u98 98),Z1648,Z1648⟩,(R u121 Z2982 121),(R (R Z4802 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z5013 u36 36),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1107,Z5796,Z1107,Z1107⟩,⟨(R u44 (R Z2244 u36 36) 44),(R Z7452 u98 98),(R u44 (R Z2244 u36 36) 44),(R u44 (R Z2244 u36 36) 44)⟩,Z3299⟩,⟨⟨(R u74 Z496 74),(R Z5152 u36 36),(R u74 Z496 74),(R u74 Z496 74)⟩,⟨(R u74 Z1350 74),Z6252,(R u74 Z1350 74),(R u74 Z1350 74)⟩,⟨Z2601,(R (R Z7846 u54 54) u118 118),Z2601,Z2601⟩,Z3633⟩,⟨⟨Z733,Z5386,Z733,Z733⟩,⟨Z1534,Z6767,Z1534,Z1534⟩,Z2859,Z3886⟩,⟨⟨Z925,Z5530,Z925,Z925⟩,⟨(R (R Z1735 u36 36) u38 38),(R (R (R Z7006 u54 54) u70 70) u118 118),(R (R Z1735 u36 36) u38 38),(R (R Z1735 u36 36) u38 38)⟩,Z3096,(R (R Z4824 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u65 Z125 65),Z5042,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z1183,Z5838,Z1183,Z1183⟩,⟨Z2382,(R Z7527 u98 98),Z2382,Z2382⟩,Z3352⟩,⟨⟨(R u91 Z548 91),Z5176,(R u91 Z548 91),(R u91 Z548 91)⟩,⟨(R u91 Z1390 91),(R (R Z6340 u54 54) u118 118),(R u91 Z1390 91),(R u91 Z1390 91)⟩,Z2654,Z3726⟩,⟨⟨Z764,Z5408,Z764,Z764⟩,⟨Z1552,(R Z6846 u98 98),Z1552,Z1552⟩,(R Z2907 u118 118),(R (R Z4759 u8 8) u72 72)⟩,⟨⟨(R u91 Z973 91),(R Z5667 u36 36),(R u91 Z973 91),(R u91 Z973 91)⟩,⟨(R u104 Z1863 104),(R (R Z7125 u54 54) u118 118),(R u104 Z1863 104),(R u104 Z1863 104)⟩,(R Z3180 u54 54),(R (R (R Z4859 u8 8) u36 36) u72 72)⟩⟩,⟨⟨⟨Z181,Z5080,Z181,Z181⟩,⟨Z1212,Z5863,Z1212,Z1212⟩,⟨(R (R Z2434 u103 103) u109 109),(R (R Z7682 u54 54) u118 118),(R (R Z2434 u103 103) u109 109),(R (R Z2434 u103 103) u109 109)⟩,Z3443⟩,⟨⟨(R Z616 u108 108),Z5215,(R Z616 u108 108),(R Z616 u108 108)⟩,⟨(R u91 Z1429 91),(R (R Z6523 u54 54) u118 118),(R u91 Z1429 91),(R u91 Z1429 91)⟩,Z2688,Z3786⟩,⟨⟨Z804,Z5462,Z804,Z804⟩,⟨(R u91 Z1598 91),(R (R (R Z6929 u54 54) u70 70) u118 118),(R u91 Z1598 91),(R u91 Z1598 91)⟩,(R u121 Z2944 121),(R (R Z4783 u8 8) u72 72)⟩,⟨⟨Z1022,Z5732,Z1022,Z1022⟩,⟨(R u104 Z2054 104),(R (R Z7340 u54 54) u118 118),(R u104 Z2054 104),(R u104 Z2054 104)⟩,Z3247,(R (R Z4880 u8 8) u72 72)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R (R Z4903 u8 8) u72 72),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R u21 (R Z1065 u5 5) 21),(R Z5768 u36 36),(R u21 (R Z1065 u5 5) 21),(R u21 (R Z1065 u5 5) 21)⟩,⟨(R Z2221 u108 108),(R Z7424 u98 98),(R Z2221 u108 108),(R Z2221 u108 108)⟩,Z3278⟩,⟨⟨(R (R Z347 u69 69) u72 72),Z5112,(R (R Z347 u69 69) u72 72),(R (R Z347 u69 69) u72 72)⟩,⟨(R Z1253 u72 72),(R Z6068 u70 70),(R Z1253 u72 72),(R Z1253 u72 72)⟩,⟨(R u121 Z2529 121),(R Z7765 u98 98),(R u121 Z2529 121),(R u121 Z2529 121)⟩,Z3572⟩,⟨⟨(R u46 Z686 46),Z5366,(R u46 Z686 46),(R u46 Z686 46)⟩,⟨Z1509,(R (R Z6702 u54 54) u118 118),Z1509,Z1509⟩,Z2824,Z3862⟩,⟨⟨Z896,Z5492,Z896,Z896⟩,⟨Z1652,(R (R (R Z6979 u54 54) u70 70) u118 118),Z1652,Z1652⟩,(R u57 (R u27 Z3012 27) 57),(R (R Z4807 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u65 Z64 65),Z5021,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R (R (R Z1144 u70 70) u85 85) u118 118),Z5807,(R (R (R Z1144 u70 70) u85 85) u118 118),(R (R (R Z1144 u70 70) u85 85) u118 118)⟩,⟨(R u46 (R u37 Z2278 37) 46),(R (R Z7483 u54 54) u118 118),(R u46 (R u37 Z2278 37) 46),(R u46 (R u37 Z2278 37) 46)⟩,Z3306⟩,⟨⟨(R u74 Z502 74),Z5159,(R u74 Z502 74),(R u74 Z502 74)⟩,⟨(R u27 Z1377 27),Z6276,(R u27 Z1377 27),(R u27 Z1377 27)⟩,⟨Z2632,(R (R Z7852 u54 54) u118 118),Z2632,Z2632⟩,Z3641⟩,⟨⟨Z744,Z5390,Z744,Z744⟩,⟨Z1538,Z6789,Z1538,Z1538⟩,Z2877,(R (R Z4738 u8 8) u72 72)⟩,⟨⟨Z931,Z5586,Z931,Z931⟩,⟨(R Z1787 u36 36),(R Z7029 u70 70),(R Z1787 u36 36),(R Z1787 u36 36)⟩,(R Z3102 u108 108),(R (R Z4838 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u65 Z130 65),Z5055,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R Z1195 u85 85),Z5844,(R Z1195 u85 85),(R Z1195 u85 85)⟩,⟨Z2401,(R (R Z7558 u54 54) u118 118),Z2401,Z2401⟩,Z3373⟩,⟨⟨(R u91 Z557 91),Z5181,(R u91 Z557 91),(R u91 Z557 91)⟩,⟨(R u27 Z1398 27),Z6358,(R u27 Z1398 27),(R u27 Z1398 27)⟩,Z2662,Z3745⟩,⟨⟨Z771,Z5412,Z771,Z771⟩,⟨(R u27 Z1570 27),(R (R Z6878 u54 54) u118 118),(R u27 Z1570 27),(R u27 Z1570 27)⟩,(R u121 Z2932 121),(R (R Z4763 u8 8) u72 72)⟩,⟨⟨(R u91 Z982 91),Z5678,(R u91 Z982 91),(R u91 Z982 91)⟩,⟨(R u37 Z1883 37),(R (R Z7167 u54 54) u118 118),(R u37 Z1883 37),(R u37 Z1883 37)⟩,(R Z3206 u118 118),(R (R (R Z4864 u8 8) u36 36) u72 72)⟩⟩,⟨⟨⟨(R Z188 u72 72),Z5084,(R Z188 u72 72),(R Z188 u72 72)⟩,⟨(R Z1225 u8 8),Z5870,(R Z1225 u8 8),(R Z1225 u8 8)⟩,⟨(R u46 Z2439 46),(R (R (R Z7694 u54 54) u98 98) u118 118),(R u46 Z2439 46),(R u46 Z2439 46)⟩,Z3469⟩,⟨⟨(R Z642 u5 5),Z5281,(R Z642 u5 5),(R Z642 u5 5)⟩,⟨Z1470,(R Z6556 u98 98),Z1470,Z1470⟩,Z2693,Z3820⟩,⟨⟨Z813,(R Z5468 u36 36),Z813,Z813⟩,⟨Z1622,(R (R Z6936 u70 70) u98 98),Z1622,Z1622⟩,(R u57 Z2950 57),(R (R Z4788 u8 8) u72 72)⟩,⟨⟨Z1028,Z5736,Z1028,Z1028⟩,⟨(R u121 Z2100 121),(R (R Z7350 u54 54) u118 118),(R u121 Z2100 121),(R u121 Z2100 121)⟩,Z3262,(R (R Z4885 u8 8) u72 72)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4946,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1095,(R Z5775 u36 36),Z1095,Z1095⟩,⟨(R u44 Z2227 44),(R (R Z7431 u54 54) u118 118),(R u44 Z2227 44),(R u44 Z2227 44)⟩,Z3282⟩,⟨⟨(R (R Z352 u69 69) u103 103),Z5131,(R (R Z352 u69 69) u103 103),(R (R Z352 u69 69) u103 103)⟩,⟨(R u121 (R u91 Z1284 91) 121),(R (R (R Z6090 u54 54) u70 70) u118 118),(R u121 (R u91 Z1284 91) 121),(R u121 (R u91 Z1284 91) 121)⟩,⟨(R (R Z2588 u98 98) u118 118),Z7787,(R (R Z2588 u98 98) u118 118),(R (R Z2588 u98 98) u118 118)⟩,Z3591⟩,⟨⟨Z700,(R Z5375 u36 36),Z700,Z700⟩,⟨Z1514,(R Z6715 u70 70),Z1514,Z1514⟩,Z2831,Z3874⟩,⟨⟨Z907,Z5497,Z907,Z907⟩,⟨Z1656,(R (R (R Z6989 u54 54) u70 70) u118 118),Z1656,Z1656⟩,(R u121 (R u91 Z3040 91) 121),(R (R Z4811 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u1 Z92 1),Z5029,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z1148,Z5812,Z1148,Z1148⟩,⟨(R u46 Z2342 46),(R (R Z7487 u54 54) u118 118),(R u46 Z2342 46),(R u46 Z2342 46)⟩,Z3311⟩,⟨⟨(R u74 Z508 74),Z5163,(R u74 Z508 74),(R u74 Z508 74)⟩,⟨(R u91 Z1381 91),(R (R Z6283 u54 54) u118 118),(R u91 Z1381 91),(R u91 Z1381 91)⟩,Z2644,Z3647⟩,⟨⟨Z754,Z5400,Z754,Z754⟩,⟨Z1542,(R (R Z6803 u54 54) u118 118),Z1542,Z1542⟩,Z2892,(R (R Z4747 u8 8) u72 72)⟩,⟨⟨Z935,Z5601,Z935,Z935⟩,⟨(R (R Z1812 u97 97) u103 103),(R (R (R Z7035 u54 54) u70 70) u118 118),(R (R Z1812 u97 97) u103 103),(R (R Z1812 u97 97) u103 103)⟩,(R u57 Z3112 57),(R (R (R Z4849 u8 8) u36 36) u72 72)⟩⟩,⟨⟨⟨(R (R Z163 u8 8) u36 36),Z5066,(R (R Z163 u8 8) u36 36),(R (R Z163 u8 8) u36 36)⟩,⟨Z1199,Z5849,Z1199,Z1199⟩,⟨Z2414,(R Z7643 u98 98),Z2414,Z2414⟩,Z3380⟩,⟨⟨(R u44 Z583 44),Z5187,(R u44 Z583 44),(R u44 Z583 44)⟩,⟨(R u91 Z1421 91),Z6460,(R u91 Z1421 91),(R u91 Z1421 91)⟩,(R Z2671 u36 36),Z3750⟩,⟨⟨Z775,Z5431,Z775,Z775⟩,⟨(R u91 Z1584 91),(R (R (R Z6898 u54 54) u70 70) u118 118),(R u91 Z1584 91),(R u91 Z1584 91)⟩,(R u121 Z2936 121),(R (R Z4767 u8 8) u72 72)⟩,⟨⟨Z1002,Z5693,Z1002,Z1002⟩,⟨(R u37 Z1970 37),(R (R Z7304 u54 54) u118 118),(R u37 Z1970 37),(R u37 Z1970 37)⟩,(R (R Z3210 u110 110) u118 118),(R (R Z4870 u8 8) u72 72)⟩⟩,⟨⟨⟨(R Z192 u72 72),Z5088,(R Z192 u72 72),(R Z192 u72 72)⟩,⟨Z1231,(R (R Z5942 u54 54) u118 118),Z1231,Z1231⟩,⟨(R u46 (R u44 Z2448 44) 46),(R (R Z7727 u54 54) u118 118),(R u46 (R u44 Z2448 44) 46),(R u46 (R u44 Z2448 44) 46)⟩,Z3495⟩,⟨⟨(R (R Z666 u69 69) u109 109),Z5312,(R (R Z666 u69 69) u109 109),(R (R Z666 u69 69) u109 109)⟩,⟨(R Z1495 u85 85),(R Z6566 u98 98),(R Z1495 u85 85),(R Z1495 u85 85)⟩,Z2697,Z3824⟩,⟨⟨Z822,Z5474,Z822,Z822⟩,⟨Z1636,(R Z6945 u70 70),Z1636,Z1636⟩,(R u121 Z2974 121),(R (R Z4793 u8 8) u72 72)⟩,⟨⟨Z1032,Z5747,Z1032,Z1032⟩,⟨(R u46 (R u44 Z2128 44) 46),(R (R (R Z7359 u54 54) u98 98) u118 118),(R u46 (R u44 Z2128 44) 46),(R u46 (R u44 Z2128 44) 46)⟩,Z3266,(R (R Z4889 u8 8) u72 72)⟩⟩⟩,⟨⟨⟨⟨Z35,Z4959,Z35,Z35⟩,⟨(R u21 Z1100 21),(R Z5784 u36 36),(R u21 Z1100 21),(R u21 Z1100 21)⟩,⟨(R u44 Z2235 44),(R Z7448 u98 98),(R u44 Z2235 44),(R u44 Z2235 44)⟩,Z3291⟩,⟨⟨(R u74 (R u65 Z441 65) 74),Z5136,(R u74 (R u65 Z441 65) 74),(R u74 (R u65 Z441 65) 74)⟩,⟨Z1329,Z6122,Z1329,Z1329⟩,⟨(R (R Z2592 u98 98) u118 118),(R (R Z7794 u54 54) u118 118),(R (R Z2592 u98 98) u118 118),(R (R Z2592 u98 98) u118 118)⟩,Z3604⟩,⟨⟨Z724,(R Z5379 u36 36),Z724,Z724⟩,⟨Z1524,(R (R Z6721 u70 70) u98 98),Z1524,Z1524⟩,(R (R Z2853 u103 103) u117 117),Z3880⟩,⟨⟨Z914,Z5505,Z914,Z914⟩,⟨(R u37 (R u1 Z1672 1) 37),(R (R (R (R Z6998 u54 54) u70 70) u98 98) u118 118),(R u37 (R u1 Z1672 1) 37),(R u37 (R u1 Z1672 1) 37)⟩,(R u44 Z3069 44),(R (R Z4819 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u65 Z115 65),Z5037,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R u21 Z1164 21),Z5816,(R u21 Z1164 21),(R u21 Z1164 21)⟩,⟨(R u46 (R Z2351 u38 38) 46),(R (R Z7509 u54 54) u118 118),(R u46 (R Z2351 u38 38) 46),(R u46 (R Z2351 u38 38) 46)⟩,Z3316⟩,⟨⟨(R u27 Z518 27),Z5171,(R u27 Z518 27),(R u27 Z518 27)⟩,⟨(R u91 Z1385 91),Z6308,(R u91 Z1385 91),(R u91 Z1385 91)⟩,Z2648,Z3663⟩,⟨⟨Z759,Z5404,Z759,Z759⟩,⟨Z1547,(R (R Z6826 u54 54) u118 118),Z1547,Z1547⟩,(R u104 Z2902 104),(R (R Z4754 u8 8) u72 72)⟩,⟨⟨(R u91 Z964 91),Z5656,(R u91 Z964 91),(R u91 Z964 91)⟩,⟨(R (R Z1817 u97 97) u103 103),(R (R Z7079 u54 54) u118 118),(R (R Z1817 u97 97) u103 103),(R (R Z1817 u97 97) u103 103)⟩,(R u121 Z3138 121),(R (R Z4855 u8 8) u72 72)⟩⟩,⟨⟨⟨(R (R Z167 u8 8) u36 36),Z5074,(R (R Z167 u8 8) u36 36),(R (R Z167 u8 8) u36 36)⟩,⟨Z1205,Z5854,Z1205,Z1205⟩,⟨(R (R Z2429 u103 103) u109 109),(R Z7650 u98 98),(R (R Z2429 u103 103) u109 109),(R (R Z2429 u103 103) u109 109)⟩,Z3386⟩,⟨⟨(R u74 Z602 74),Z5191,(R u74 Z602 74),(R u74 Z602 74)⟩,⟨(R u91 Z1425 91),(R Z6494 u98 98),(R u91 Z1425 91),(R u91 Z1425 91)⟩,Z2676,Z3756⟩,⟨⟨(R Z799 u8 8),Z5443,(R Z799 u8 8),(R Z799 u8 8)⟩,⟨(R u91 Z1591 91),(R Z6921 u70 70),(R u91 Z1591 91),(R u91 Z1591 91)⟩,(R u121 Z2940 121),(R (R Z4775 u8 8) u72 72)⟩,⟨⟨Z1014,Z5705,Z1014,Z1014⟩,⟨(R u37 Z1974 37),(R (R Z7317 u54 54) u118 118),(R u37 Z1974 37),(R u37 Z1974 37)⟩,Z3234,(R (R Z4874 u8 8) u72 72)⟩⟩,⟨⟨⟨(R (R (R Z271 u5 5) u8 8) u38 38),Z5096,(R (R (R Z271 u5 5) u8 8) u38 38),(R (R (R Z271 u5 5) u8 8) u38 38)⟩,⟨Z1238,(R (R Z6020 u54 54) u118 118),Z1238,Z1238⟩,⟨(R u104 Z2470 104),(R (R (R Z7738 u54 54) u98 98) u118 118),(R u104 Z2470 104),(R u104 Z2470 104)⟩,Z3519⟩,⟨⟨Z671,Z5322,Z671,Z671⟩,⟨Z1500,(R (R Z6592 u54 54) u118 118),Z1500,Z1500⟩,(R u37 Z2714 37),Z3835⟩,⟨⟨(R Z828 u72 72),Z5479,(R Z828 u72 72),(R Z828 u72 72)⟩,⟨Z1643,(R Z6954 u70 70),Z1643,Z1643⟩,(R u121 Z2978 121),(R (R Z4797 u8 8) u72 72)⟩,⟨⟨Z1036,Z5751,Z1036,Z1036⟩,⟨(R u44 Z2171 44),(R (R Z7389 u54 54) u118 118),(R u44 Z2171 44),(R u44 Z2171 44)⟩,Z3270,(R (R Z4894 u8 8) u72 72)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p22474 ok22474)
