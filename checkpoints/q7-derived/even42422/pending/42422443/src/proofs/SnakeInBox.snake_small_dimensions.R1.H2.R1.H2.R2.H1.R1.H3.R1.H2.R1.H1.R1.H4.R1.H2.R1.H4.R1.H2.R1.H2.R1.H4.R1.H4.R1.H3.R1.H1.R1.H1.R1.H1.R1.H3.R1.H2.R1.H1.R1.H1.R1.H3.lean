import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1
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
private def s20196 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 131954281152576) (lf 57349) (lf 57349)) (node (lf 59926672416781) (lf 8781442889593360089100) (lf 59926672416781) (lf 59926672416781)) (lf 6376087579) (lf 9445872513900345131196)) (node (node (lf 1171471) (lf 954873082634993692) (lf 1171471) (lf 1171471)) (node (lf 103366442524836) (lf 108861986488346) (lf 103366442524836) (lf 103366442524836)) (lf 7181492323) (lf 3195149)) (node (node (lf 4093911069) (lf 954873084245606452) (lf 4093911069) (lf 4093911069)) (node (lf 106115557138605) (lf 122058407919676) (lf 106115557138605) (lf 106115557138605)) (lf 68727060930661) (lf 3244363)) (node (node (lf 1351717) (lf 87970057289736) (lf 1351717) (lf 1351717)) (node (lf 114362699792520) (lf 140752253354076) (lf 114362699792520) (lf 114362699792520)) (lf 141303419117745) (lf 1144050653250650179))) (node (node (node (lf 1335443) (lf 136353669906516) (lf 1335443) (lf 1335443)) (node (lf 846773498580074636) (lf 8707854071681992327180) (lf 846773498580074636) (lf 846773498580074636)) (lf 123160135106716) (lf 2105473)) (node (node (lf 10182981046451145162756) (lf 8264898036627138740254) (lf 10182981046451145162756) (lf 10182981046451145162756)) (node (lf 4362543145) (lf 96767761055776) (lf 4362543145) (lf 4362543145)) (lf 1099005867797004452) (lf 3244315)) (node (node (lf 121506840682637) (lf 9150593972437638709312) (lf 121506840682637) (lf 121506840682637)) (node (lf 12953575583) (lf 122059750096976) (lf 12953575583) (lf 12953575583)) (lf 1957999) (lf 3342685)) (node (node (lf 125906229502117) (lf 129751499767816) (lf 125906229502117) (lf 125906229502117)) (node (lf 1958031) (lf 8781650092559614853200) (lf 1958031) (lf 1958031)) (lf 8121131109) (lf 123155906297886))) (node (node (node (lf 4764852231) (lf 138554572243056) (lf 4764852231) (lf 4764852231)) (node (lf 1071953480082833550) (lf 130851414065166) (lf 1071953480082833550) (lf 1071953480082833550)) (lf 1843297) (lf 70926889394241)) (node (node (lf 3825410057) (lf 9150593959243499175976) (lf 3825410057) (lf 3825410057)) (node (lf 1414197357364871227) (lf 114360215797796) (lf 1414197357364871227) (lf 1414197357364871227)) (lf 1908841) (lf 3359023)) (node (node (lf 88521357582479) (lf 1117018065336205412) (lf 88521357582479) (lf 88521357582479)) (node (lf 96718788228421268288176160) (lf 127555160834096) (lf 96718788228421268288176160) (lf 96718788228421268288176160)) (lf 62129856946281) (lf 3285391)) (node (node (lf 15503515783) (lf 140746616209416) (lf 15503515783) (lf 15503515783)) (lf 14430134419) (lf 141303956283625) (lf 95669054717996))) (node (node (node (lf 900812293645844612) (lf 900812294920142876) (lf 900812293645844612) (lf 900812293645844612)) (node (lf 106114751783085) (lf 9445777878926756741134) (lf 106114751783085) (lf 106114751783085)) (lf 70925010313249) (lf 9482770506747171700928)) (node (node (lf 86871888846994) (lf 1026930677746794540) (lf 86871888846994) (lf 86871888846994)) (node (lf 33539064438813) (lf 130852890460196) (lf 33539064438813) (lf 33539064438813)) (lf 132506789388489) (lf 3309881)) (node (node (lf 106113677910169) (lf 9150621013826612281444) (lf 106113677910169) (lf 106113677910169)) (node (lf 9445602264933595480224) (lf 120959567364166) (lf 9445602264933595480224) (lf 9445602264933595480224)) (lf 70926084153425) (lf 3383707)) (node (node (lf 101716168319113) (lf 87970325725196) (lf 101716168319113) (lf 101716168319113)) (lf 6510272597) (lf 70926889492541) (lf 102266661453876)))) (node (node (node (node (lf 90119) (lf 14228717652) (lf 90119) (lf 90119)) (node (lf 59927477723149) (lf 108861046964236) (lf 59927477723149) (lf 59927477723149)) (lf 53332555767837) (lf 2089087)) (node (node (lf 9961448981879698046982) (lf 1080973872201596956) (lf 9961448981879698046982) (lf 9961448981879698046982)) (node (lf 134153036538020) (lf 127553684439066) (lf 134153036538020) (lf 134153036538020)) (lf 126459139874978) (lf 3326221)) (node (node (lf 51131384602653) (lf 9298239976024551850036) (lf 51131384602653) (lf 51131384602653)) (node (lf 139100905971869) (lf 1622086) (lf 139100905971869) (lf 139100905971869)) (lf 13429788193594314407980) (lf 3211601)) (node (node (lf 88253503491431971867082756) (lf 90169080578056) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 127557309112456) (lf 140752387571806) (lf 127557309112456) (lf 127557309112456)) (lf 9445818464107209818288) (lf 95667980976156))) (node (node (node (lf 73733) (lf 139652339056726) (lf 73733) (lf 73733)) (node (lf 8707709976289488437388) (lf 87970459942926) (lf 8707709976289488437388) (lf 8707709976289488437388)) (lf 1826911) (lf 70927023841345)) (node (node (lf 2080579607) (lf 900825489865179176) (lf 2080579607) (lf 2080579607)) (node (lf 12953526453) (lf 108862389141536) (lf 12953526453) (lf 12953526453)) (lf 57731273252903) (lf 3490079)) (node (node (lf 990895282853224588) (lf 9298239982621621616704) (lf 990895282853224588) (lf 990895282853224588)) (node (lf 17114325179) (lf 122060555403356) (lf 17114325179) (lf 17114325179)) (lf 62129856897071) (lf 3277151)) (node (node (lf 8412490009117514285188) (lf 8117360100739585015816) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 22549364817) (lf 9445732885811436437596) (lf 22549364817) (lf 22549364817)) (lf 16980582645) (lf 138549069316126))) (node (node (node (lf 13355786375) (lf 139654889193596) (lf 13355786375) (lf 13355786375)) (node (lf 26941189365801) (lf 103363622961166) (lf 26941189365801) (lf 26941189365801)) (lf 53332690051105) (lf 116061638510497148659695712)) (node (node (lf 101715631349897) (lf 8855473075661373751336) (lf 101715631349897) (lf 101715631349897)) (node (lf 137451705696443) (lf 129753378816036) (lf 137451705696443) (lf 137451705696443)) (lf 66528037642343) (lf 3178801)) (node (node (lf 8191210140077751713934) (lf 1135039060915486832) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 106115691323553) (lf 8781587024572645507120) (lf 106115691323553) (lf 106115691323553)) (lf 70926084202601) (lf 3391859)) (node (node (lf 57727649128485) (lf 8707863076682223829000) (lf 57727649128485) (lf 57727649128485)) (lf 14765695186) (lf 140754200461496) (lf 13423181868))) (node (node (node (lf 122891) (lf 6641602571436743295004) (lf 122891) (lf 122891)) (node (lf 106114751766697) (lf 90170288537626) (lf 106114751766697) (lf 106114751766697)) (lf 141302345490653) (lf 3162371)) (node (node (lf 1286173) (lf 8855301942174068244526) (lf 1286173) (lf 1286173)) (node (lf 35738221977629) (lf 103365904662576) (lf 35738221977629) (lf 35738221977629)) (lf 136905372803273) (lf 3350935)) (node (node (lf 123705863938201) (lf 9372063014101892137072) (lf 123705863938201) (lf 123705863938201)) (node (lf 1468229559387742274) (lf 130855172161606) (lf 1468229559387742274) (lf 1468229559387742274)) (lf 132507192107241) (lf 3277185)) (node (node (lf 128105521225897) (lf 8117306059743079727116) (lf 128105521225897) (lf 128105521225897)) (lf 6510272537) (lf 114852675792889672658419772) (lf 131953475846196)))) (node (node (node (node (lf 286739) (lf 15436677222) (lf 286739) (lf 286739)) (node (lf 130304007577765) (lf 127552744914956) (lf 130304007577765) (lf 130304007577765)) (lf 12839366271999406669852) (lf 141304358887647)) (node (node (lf 221203) (lf 8265105201110486532124) (lf 221203) (lf 221203)) (node (lf 1515687) (lf 8781587012478017601562) (lf 1515687) (lf 1515687)) (lf 130307766132963) (lf 3260687)) (node (node (lf 51131384569869) (lf 9150539925943575281722) (lf 51131384569869) (lf 51131384569869)) (node (lf 8523358271) (lf 1900648) (lf 8523358271) (lf 8523358271)) (lf 132507057823917) (lf 3342673)) (node (node (lf 88255274414894044227608580) (lf 96766150443016) (lf 88255274414894044227608580) (lf 88255274414894044227608580)) (node (lf 1827025) (lf 130857722298476) (lf 1827025) (lf 1827025)) (lf 2007267) (lf 123155772080156))) (node (node (node (lf 303109) (lf 138553498501216) (lf 303109) (lf 303109)) (node (lf 61026184060943) (lf 96766553096206) (lf 61026184060943) (lf 61026184060943)) (lf 12913288357932669026390) (lf 70927023743073)) (node (node (lf 14429659287) (lf 1035937876733116456) (lf 14429659287) (lf 14429659287)) (node (lf 12953526441) (lf 129753110380576) (lf 12953526441) (lf 12953526441)) (lf 128108608643271) (lf 3326241)) (node (node (lf 18144022421519) (lf 1026937276695609428) (lf 18144022421519) (lf 18144022421519)) (node (lf 9371810785588751483038) (lf 140752387571806) (lf 9371810785588751483038) (lf 9371810785588751483038)) (lf 69826438324271) (lf 3457383)) (node (node (lf 6912548903) (lf 8560136001704948105224) (lf 6912548903) (lf 6912548903)) (lf 184725470445649) (lf 16980549861) (lf 13423149096))) (node (node (node (lf 1188972292462395396) (lf 900818891721572376) (lf 1188972292462395396) (lf 1188972292462395396)) (node (lf 62126769446959) (lf 120955809267726) (lf 62126769446959) (lf 62126769446959)) (lf 70925010329681) (lf 141304359002361)) (node (node (lf 828750302635278472) (lf 7084360466799689891884) (lf 828750302635278472) (lf 828750302635278472)) (node (lf 1548349) (lf 8781442902787499622436) (lf 1548349) (lf 1548349)) (lf 62129454227497) (lf 3309873)) (node (node (lf 53328528793625) (lf 8855446079352376918102) (lf 53328528793625) (lf 53328528793625)) (node (lf 106115557105825) (lf 8781695110963702595632) (lf 106115557105825) (lf 106115557105825)) (lf 70926084202545) (lf 3449251)) (node (node (lf 89464347826477860678582308) (lf 9445795890026731372552) (lf 89464347826477860678582308) (lf 89464347826477860678582308)) (lf 5839151175) (lf 8389615675) (lf 136350985551916))) (node (node (node (lf 1206988890263601156) (lf 7895990175650529263644) (lf 1206988890263601156) (lf 1206988890263601156)) (node (lf 864788446912544936) (lf 120956614574106) (lf 864788446912544936) (lf 864788446912544936)) (lf 123709890896033) (lf 3383707)) (node (node (lf 51129505521691) (lf 8855401021365870575662) (lf 51129505521691) (lf 51129505521691)) (node (lf 33538661785629) (lf 122057602613296) (lf 33538661785629) (lf 33538661785629)) (lf 9150666052578913616040) (lf 3162439)) (node (node (lf 1008894837821505688) (lf 78074452492296) (lf 1008894837821505688) (lf 1008894837821505688)) (node (lf 127008023060679) (lf 127557308317776) (lf 127008023060679) (lf 127008023060679)) (lf 132507057856721) (lf 109961363521547)) (node (node (lf 8560118009301034123400) (lf 120955675049996) (lf 8560118009301034123400) (lf 8560118009301034123400)) (lf 8120967193) (lf 139105067180221) (lf 116560715481146)))) (node (node (node (node (lf 1204357) (lf 17047289982) (lf 1204357) (lf 1204357)) (node (lf 103915460010125) (lf 8117504218126684389388) (lf 103915460010125) (lf 103915460010125)) (lf 139103322218709) (lf 1153061709118554302)) (node (node (lf 5704491033) (lf 9150666010240467468316) (lf 5704491033) (lf 5704491033)) (node (lf 1368215) (lf 1310752) (lf 1368215) (lf 1368215)) (lf 130307766132901) (lf 3227925)) (node (node (lf 103914386186381) (lf 1008916280579457088) (lf 103914386186381) (lf 103914386186381)) (node (lf 8523341871) (lf 127556637229126) (lf 8523341871) (lf 8523341871)) (lf 1135039063399366828) (lf 3195229)) (node (node (lf 125905692598437) (lf 114358336749576) (lf 125905692598437) (lf 125905692598437)) (node (lf 1958087) (lf 8781695123058330501190) (lf 1958087) (lf 1958087)) (lf 1859795) (lf 138548935098396))) (node (node (node (lf 1006706695) (lf 136354743648356) (lf 1006706695) (lf 1006706695)) (node (lf 97318524477583) (lf 114358739402766) (lf 97318524477583) (lf 97318524477583)) (lf 15101321375) (lf 70926889590881)) (node (node (lf 7895918115861830975622) (lf 8265096200508301541416) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 16711622825) (lf 96768029491236) (lf 16711622825) (lf 16711622825)) (lf 1071984270166999206) (lf 3309861)) (node (node (lf 88521357615255) (lf 1117010368754810966) (lf 88521357615255) (lf 88521357615255)) (node (lf 35738221944865) (lf 108863462883376) (lf 35738221944865) (lf 35738221944865)) (lf 13503584177088541540398) (lf 3195245)) (node (node (lf 11745419427) (lf 122054918258696) (lf 11745419427) (lf 11745419427)) (lf 131956429430984) (lf 16443547829) (lf 131952670539816))) (node (node (node (lf 110511187370117) (lf 1080973871933161496) (lf 110511187370117) (lf 110511187370117)) (node (lf 11216124826914795126824) (lf 130851414065166) (lf 11216124826914795126824) (lf 11216124826914795126824)) (lf 8657838173) (lf 141304224686305)) (node (node (lf 85232590831888008332066826) (lf 9298023798844391161900) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 68723839311931) (lf 114360215797796) (lf 68723839311931) (lf 68723839311931)) (lf 13282196226605860044840) (lf 3408183)) (node (node (lf 10625756967207516209176) (lf 9372026976508780085344) (lf 10625756967207516209176) (lf 10625756967207516209176)) (node (lf 141300197695649) (lf 127555966140476) (lf 141300197695649) (lf 141300197695649)) (lf 62129722695729) (lf 3391869)) (node (node (lf 128104447402149) (lf 8117261023746805940236) (lf 128104447402149) (lf 128104447402149)) (lf 122060220809414) (lf 17114816699) (lf 116559910174766))) (node (node (node (lf 10470137988) (lf 7896017197248293535772) (lf 10470137988) (lf 10470137988)) (node (lf 1080969475564880040) (lf 8117360110635189665818) (lf 1080969475564880040) (lf 1080969475564880040)) (lf 1013431976714698912) (lf 3260681)) (node (node (lf 33537051025421) (lf 8855274923874838855732) (lf 33537051025421) (lf 33537051025421)) (node (lf 106115557187765) (lf 140749300564016) (lf 106115557187765) (lf 106115557187765)) (lf 1941613) (lf 3293511)) (node (node (lf 1008911880453062808) (lf 84671522357256) (lf 1008911880453062808) (lf 1008911880453062808)) (node (lf 114912455614601) (lf 122060555403356) (lf 114912455614601) (lf 114912455614601)) (lf 132507057660081) (lf 1080987063388209219)) (node (node (lf 26941055082509) (lf 130851279847436) (lf 26941055082509) (lf 26941055082509)) (lf 8255152219) (lf 141304224522429) (lf 136351925076026))))) (node (node (node (node (node (lf 155653) (lf 136352327729216) (lf 155653) (lf 155653)) (node (lf 33538124849165) (lf 103363488743436) (lf 33538124849165) (lf 33538124849165)) (lf 1810525) (lf 9445872513900345000124)) (node (node (lf 1215988393071165446) (lf 963880281889751068) (lf 1215988393071165446) (lf 1215988393071165446)) (node (lf 1098981675520925860) (lf 114359544709146) (lf 1098981675520925860) (lf 1098981675520925860)) (lf 6913024035) (lf 3244301)) (node (node (lf 6241394717) (lf 1008916279774150708) (lf 6241394717) (lf 6241394717)) (node (lf 106115557138589) (lf 129754989428796) (lf 106115557138589) (lf 106115557138589)) (lf 68727060930605) (lf 3260747)) (node (node (lf 29140078338083) (lf 90169080578056) (lf 29140078338083) (lf 29140078338083)) (node (lf 1044949476249747592) (lf 127558247841886) (lf 1044949476249747592) (lf 1044949476249747592)) (lf 9445818464107210014928) (lf 92369177608216))) (node (node (node (lf 89070240841860) (lf 138552693194836) (lf 89070240841860) (lf 89070240841860)) (node (lf 1062952877965025444) (lf 8781650055176219508748) (lf 1062952877965025444) (lf 1062952877965025444)) (lf 1135030266232471708) (lf 70927023841401)) (node (node (lf 10182981059645553180690) (lf 9150539910550412492830) (lf 10182981059645553180690) (lf 10182981059645553180690)) (node (lf 3825541145) (lf 103364830920736) (lf 3825541145) (lf 3825541145)) (lf 1099008067021611172) (lf 3277083)) (node (node (lf 121508719763613) (lf 9298167925027583557696) (lf 121508719763613) (lf 121508719763613)) (node (lf 17114341567) (lf 127557308317776) (lf 17114341567) (lf 17114341567)) (lf 62129856929895) (lf 3162463)) (node (node (lf 125906229436549) (lf 130851011411976) (lf 125906229436549) (lf 125906229436549)) (node (lf 1071978771065127054) (lf 9445732879214366670928) (lf 1071978771065127054) (lf 1071978771065127054)) (lf 8121131061) (lf 125354929586206))) (node (node (node (lf 9597689991) (lf 139654083887216) (lf 9597689991) (lf 9597689991)) (node (lf 1071961176731410574) (lf 140747018862606) (lf 1071961176731410574) (lf 1071961176731410574)) (lf 6510338141) (lf 70926621089889)) (node (node (lf 204809) (lf 8486529186987256873000) (lf 204809) (lf 204809)) (node (lf 11585104751533025091610) (lf 120957285662756) (lf 11585104751533025091610) (lf 11585104751533025091610)) (lf 62129454243941) (lf 3440943)) (node (node (lf 105014166282383) (lf 1080990367828803686) (lf 105014166282383) (lf 105014166282383)) (node (lf 96718788228421268019740704) (lf 129754184122416) (lf 96718788228421268019740704) (lf 96718788228421268019740704)) (lf 70926084202605) (lf 3309935)) (node (node (lf 8486285992611741450374) (lf 8707754990291166740488) (lf 8486285992611741450374) (lf 8486285992611741450374)) (lf 117661972979858) (lf 141303956185273) (lf 98967589650476))) (node (node (node (lf 900812294652502150) (lf 8486258964412544385052) (lf 900812294652502150) (lf 900812294652502150)) (node (lf 132503030849709) (lf 87971265249306) (lf 132503030849709) (lf 132503030849709)) (lf 8657838161) (lf 9482770506746634698944)) (node (node (lf 102265185861787) (lf 1117002670294368300) (lf 102265185861787) (lf 102265185861787)) (node (lf 68723570860077) (lf 140748495257636) (lf 68723570860077) (lf 68723570860077)) (lf 136904835899593) (lf 3359035)) (node (node (lf 123705863954585) (lf 9150666049822886068324) (lf 123705863954585) (lf 123705863954585)) (node (lf 9445602263833815416992) (lf 122059079008326) (lf 9445602263833815416992) (lf 9445602263833815416992)) (lf 70926084153393) (lf 3441023)) (node (node (lf 128105521160357) (lf 8117288045344570212364) (lf 128105521160357) (lf 128105521160357)) (lf 8120885333) (lf 70926889361469) (lf 105565196386356)))) (node (node (node (node (lf 155655) (lf 14362935382) (lf 155655) (lf 155655)) (node (lf 11068532865974057410596) (lf 114358605185036) (lf 11068532865974057410596) (lf 11068532865974057410596)) (lf 68725987057693) (lf 70927023726687)) (node (node (lf 11745353871) (lf 1117002669220626460) (lf 11745353871) (lf 11745353871)) (node (lf 516153) (lf 129752707727386) (lf 516153) (lf 516153)) (lf 1876069) (lf 3162383)) (node (node (lf 4093878285) (lf 8855301948771138011194) (lf 4093878285) (lf 4093878285)) (node (lf 9298023808194401632412) (lf 1704016) (lf 9298023808194401632412) (lf 9298023808194401632412)) (lf 13429788191944845590572) (lf 3244369)) (node (node (lf 88255274414894044227608610) (lf 8191093033839028895752) (lf 88255274414894044227608610) (lf 88255274414894044227608610)) (node (lf 876635) (lf 129757942218856) (lf 876635) (lf 876635)) (lf 9445818464106941382832) (lf 105563585773596))) (node (node (node (lf 2483101701) (lf 125359358771296) (lf 2483101701) (lf 2483101701)) (node (lf 1433647) (lf 87970459942926) (lf 1433647) (lf 1433647)) (lf 53332690034775) (lf 70927023808625)) (node (node (lf 5838675991) (lf 954873083440300072) (lf 5838675991) (lf 5838675991)) (node (lf 12416622761) (lf 120957017227296) (lf 12416622761) (lf 12416622761)) (lf 61029808365639) (lf 3178785)) (node (node (lf 1302559) (lf 9298276011418640646208) (lf 1302559) (lf 1302559)) (node (lf 12819226783) (lf 129757136912476) (lf 12819226783) (lf 12819226783)) (lf 69826572574767) (lf 3318163)) (node (node (lf 8412526037914533249156) (lf 8781442887394336833544) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 22549495889) (lf 9445804950002544263272) (lf 22549495889) (lf 22549495889)) (lf 16712114405) (lf 94569274638376))) (node (node (node (lf 1122313) (lf 900805697581842456) (lf 1122313) (lf 1122313)) (node (lf 62125695688749) (lf 8560136005003482988558) (lf 62125695688749) (lf 62125695688749)) (lf 6510338129) (lf 116061638510497148122693696)) (node (node (lf 87971199107208) (lf 9150620980841263448104) (lf 87971199107208) (lf 87971199107208)) (node (lf 1126004373065261210) (lf 130852890460196) (lf 1126004373065261210) (lf 1126004373065261210)) (lf 62129454243881) (lf 3211569)) (node (node (lf 1318945) (lf 8855446078252865290324) (lf 1318945) (lf 1318945)) (node (lf 141300197744817) (lf 8560280138883256778800) (lf 141300197744817) (lf 141300197744817)) (lf 62129856913489) (lf 3252619)) (node (node (lf 31338833158153) (lf 8781650052977196253192) (lf 31338833158153) (lf 31338833158153)) (lf 16376307922) (lf 136905574121656) (lf 116559775957036))) (node (node (node (lf 221195) (lf 6862963500321660567580) (lf 221195) (lf 221195)) (node (lf 132503030833321) (lf 1261594) (lf 132503030833321) (lf 132503030833321)) (lf 123710025212065) (lf 3195139)) (node (node (lf 2214830107) (lf 9298023799943902789678) (lf 2214830107) (lf 2214830107)) (node (lf 68723839311925) (lf 1441840) (lf 68723839311925) (lf 68723839311925)) (lf 9150666052579048063144) (lf 3375425)) (node (node (lf 123708011454621) (lf 9372081028500401651824) (lf 123708011454621) (lf 123708011454621)) (node (lf 1468220762288046086) (lf 140750776959046) (lf 1468220762288046086) (lf 1468220762288046086)) (lf 141303419363565) (lf 3309953)) (node (node (lf 128104984289417) (lf 96766418878476) (lf 128104984289417) (lf 128104984289417)) (lf 8120885273) (lf 114852675792889672658288700) (lf 138550545711156)))) (node (node (node (node (lf 548883) (lf 16107765872) (lf 548883) (lf 548883)) (node (lf 103915728511117) (lf 129751768203276) (lf 103915728511117) (lf 103915728511117)) (lf 12839492374438441861148) (lf 141304358887615)) (node (node (lf 10403111059) (lf 9150593952646429409308) (lf 10403111059) (lf 10403111059)) (node (lf 1515671) (lf 8560280126788628873242) (lf 1515671) (lf 1515671)) (lf 128108474425509) (lf 3293455)) (node (node (lf 88521223397517) (lf 9298239979323086733370) (lf 88521223397517) (lf 88521223397517)) (node (lf 4228341791) (lf 1933420) (lf 4228341791) (lf 4228341791)) (lf 139104396091565) (lf 3539287)) (node (node (lf 99517413499043) (lf 103363220307976) (lf 99517413499043) (lf 99517413499043)) (node (lf 1958097) (lf 140753327095916) (lf 1958097) (lf 1958097)) (lf 2007251) (lf 125354795368476))) (node (node (node (lf 9463472261) (lf 139653010145376) (lf 9463472261) (lf 9463472261)) (node (lf 61026049777679) (lf 103363622961166) (lf 61026049777679) (lf 61026049777679)) (lf 12913153249393756520478) (lf 70927023743041)) (node (node (lf 14429642899) (lf 1080973873006903336) (lf 14429642899) (lf 14429642899)) (node (lf 12953526425) (lf 130852622024736) (lf 12953526425) (lf 12953526425)) (lf 128108608413863) (lf 3457315)) (node (node (lf 52229017165839) (lf 1080980472224153684) (lf 52229017165839) (lf 52229017165839)) (node (lf 1581121) (lf 140753058660456) (lf 1581121) (lf 1581121)) (lf 69826438291503) (lf 3539303)) (node (node (lf 6912598055) (lf 108860778528776) (lf 6912598055) (lf 6912598055)) (lf 15101206729) (lf 16980549845) (lf 123156577386536))) (node (node (node (lf 9740061028098481635332) (lf 900825488791437336) (lf 9740061028098481635332) (lf 9740061028098481635332)) (node (lf 35737416605737) (lf 122055320911886) (lf 35737416605737) (lf 35737416605737)) (lf 53332689952801) (lf 141304359002305)) (node (node (lf 101165808427144) (lf 9297969755648862617644) (lf 101165808427144) (lf 101165808427144)) (node (lf 35738222026805) (lf 103365099356196) (lf 35738222026805) (lf 35738222026805)) (lf 66527500738601) (lf 3391797)) (node (node (lf 53328528777241) (lf 9371954913417183887446) (lf 53328528777241) (lf 53328528777241)) (node (lf 141300197728433) (lf 108864268189756) (lf 141300197728433) (lf 141300197728433)) (lf 62129856716849) (lf 3187075)) (node (node (lf 89464347826477860678582280) (lf 78074720927756) (lf 89464347826477860678582280) (lf 89464347826477860678582280)) (lf 6376054855) (lf 8523833403) (lf 138550008840236))) (node (node (node (lf 1206988891270258698) (lf 6862999529118679597084) (lf 1206988891270258698) (lf 1206988891270258698)) (node (lf 8855301943827497320616) (lf 129752707727386) (lf 8855301943827497320616) (lf 8855301943827497320616)) (lf 141302345474209) (lf 3178761)) (node (node (lf 1946378253) (lf 8855446057362144362542) (lf 1946378253) (lf 1946378253)) (node (lf 68723570810925) (lf 127555160834096) (lf 68723570810925) (lf 68723570810925)) (lf 7449976939) (lf 3211591)) (node (node (lf 8265006124671624773784) (lf 8190993954647226564616) (lf 8265006124671624773784) (lf 8265006124671624773784)) (node (lf 15503909063) (lf 129756331606096) (lf 15503909063) (lf 15503909063)) (lf 132507057856689) (lf 954848888547205148)) (node (node (lf 8560118009301034107016) (lf 122055186694156) (lf 8560118009301034107016) (lf 8560118009301034107016)) (lf 1549291054145634328) (lf 141304224719069) (lf 123157785346106)))) (node (node (node (node (lf 1335429) (lf 123159530176596) (lf 1335429) (lf 1335429)) (node (lf 130304812884133) (lf 8781587004781436207116) (lf 130304812884133) (lf 130304812884133)) (lf 139103322218653) (lf 1153061709118423230)) (node (node (lf 5704687641) (lf 9298239962830412316700) (lf 5704687641) (lf 5704687641)) (node (lf 104465954029718) (lf 114359947362336) (lf 104465954029718) (lf 104465954029718)) (lf 134705812644005) (lf 3326229)) (node (node (lf 121506572230797) (lf 1080973874617516096) (lf 121506572230797) (lf 121506572230797)) (node (lf 8523341855) (lf 129755660517446) (lf 8523341855) (lf 8523341855)) (lf 131957302001836) (lf 3244381)) (node (node (lf 125906229469349) (lf 120955406614536) (lf 125906229469349) (lf 125906229469349)) (node (lf 1630351) (lf 8191345275000580702288) (lf 1630351) (lf 1630351)) (lf 137455329886418) (lf 139648446742556))) (node (node (node (lf 4764803079) (lf 131956831289446) (lf 4764803079) (lf 4764803079)) (node (lf 131403519221927) (lf 120955809267726) (lf 131403519221927) (lf 131403519221927)) (lf 140202833862815) (lf 70926889590849)) (node (node (lf 1253401) (lf 9150539916047970631720) (lf 1253401) (lf 1253401)) (node (lf 16711622809) (lf 103365099356196) (lf 16711622809) (lf 16711622809)) (lf 1044962122311188646) (lf 3375401)) (node (node (lf 88521357615247) (lf 1117015866312949856) (lf 88521357615247) (lf 88521357615247)) (node (lf 70922862567473) (lf 114361021104176) (lf 70922862567473) (lf 70922862567473)) (lf 17114718439) (lf 3260781)) (node (node (lf 15503515811) (lf 127552476479496) (lf 15503515811) (lf 15503515811)) (lf 6107619411) (lf 16443416757) (lf 136350717116456))) (node (node (node (lf 110512261243017) (lf 1117002668952191000) (lf 110512261243017) (lf 110512261243017)) (node (lf 11216124835161333678124) (lf 8707754993589701623822) (lf 11216124835161333678124) (lf 11216124835161333678124)) (lf 6510321697) (lf 141303956250849)) (node (node (lf 85232590957989897477251082) (lf 954873083708735532) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 33539064504365) (lf 120957285662756) (lf 33539064504365) (lf 33539064504365)) (lf 13282196226605860028456) (lf 3424567)) (node (node (lf 88521357631641) (lf 9298276029010826690656) (lf 88521357631641) (lf 88521357631641)) (node (lf 141300197630113) (lf 130854501072956) (lf 141300197630113) (lf 141300197630113)) (lf 70926084186193) (lf 3416479)) (node (node (lf 97318121824393) (lf 8559982881516640485388) (lf 97318121824393) (lf 97318121824393)) (lf 122060220809366) (lf 139654890217658) (lf 123156980039726))) (node (node (node (lf 11543879812) (lf 8855247889082935050268) (lf 11543879812) (lf 11543879812)) (node (lf 1080969475564863656) (lf 103364428267546) (lf 1080969475564863656) (lf 1080969475564863656)) (lf 9445746397716005126304) (lf 3293449)) (node (node (lf 51129237069837) (lf 9297996781644673400884) (lf 51129237069837) (lf 51129237069837)) (node (lf 139101174472891) (lf 1540156) (lf 139101174472891) (lf 139101174472891)) (lf 68727060930667) (lf 3342663)) (node (node (lf 1306097770557636643) (lf 8707556831907562078216) (lf 1306097770557636643) (lf 1306097770557636643)) (node (lf 128106595147913) (lf 127558113624156) (lf 128106595147913) (lf 128106595147913)) (lf 141303419314385) (lf 1135030259721961539)) (node (node (lf 59926672416805) (lf 140746884644876) (lf 59926672416805) (lf 59926672416805)) (lf 6241869851) (lf 139104664527069) (lf 138550948364346))))) (node (node (node (node (node (lf 286725) (lf 138551351017536) (lf 286725) (lf 286725)) (node (lf 59927477723173) (lf 8117414146134136815628) (lf 59927477723173) (lf 59927477723173)) (lf 68725987057755) (lf 9445872513899808129212)) (node (node (lf 1215997189164187654) (lf 1008916278163537948) (lf 1215997189164187654) (lf 1215997189164187654)) (node (lf 134153036562613) (lf 120956614574106) (lf 134153036562613) (lf 134153036562613)) (lf 15504023779) (lf 3260685)) (node (node (lf 33537319477261) (lf 1026930678283665460) (lf 33537319477261) (lf 33537319477261)) (node (lf 139101174472885) (lf 130854501072956) (lf 139101174472885) (lf 139101174472885)) (lf 68726792429613) (lf 3342667)) (node (node (lf 55528357437477) (lf 6493992579054663139336) (lf 55528357437477) (lf 55528357437477)) (node (lf 127556839325832) (lf 129757271130206) (lf 127556839325832) (lf 127556839325832)) (lf 9445818464107210014896) (lf 13423018008))) (node (node (node (lf 1089541) (lf 131955757547606) (lf 1089541) (lf 1089541)) (node (lf 1062946280693858444) (lf 9445732841830971326476) (lf 1062946280693858444) (lf 1062946280693858444)) (lf 138553499295900) (lf 70927023841393)) (node (node (lf 10182981059645553131524) (lf 8412724190796216795166) (lf 10182981059645553131524) (lf 10182981059645553131524)) (node (lf 8120639529) (lf 8117414157129253093408) (lf 8120639529) (lf 8120639529)) (lf 1892455) (lf 3326235)) (node (node (lf 121508719730829) (lf 9371954901322555981888) (lf 121508719730829) (lf 121508719730829)) (node (lf 12819325103) (lf 130855843250256) (lf 12819325103) (lf 12819325103)) (lf 69826572574827) (lf 3211615)) (node (node (lf 6641602578041397330052) (lf 140746616209416) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 1712209) (lf 9445777915210640457808) (lf 1712209) (lf 1712209)) (lf 8389566549) (lf 131951999451166))) (node (node (node (lf 10134560903) (lf 138555109113976) (lf 10134560903) (lf 10134560903)) (node (lf 1071961176664227982) (lf 96766553096206) (lf 1071961176664227982) (lf 1071961176664227982)) (lf 53332690051153) (lf 70926621089857)) (node (node (lf 2214797321) (lf 8855464068462118993960) (lf 2214797321) (lf 2214797321)) (node (lf 105016045559963) (lf 122056797306916) (lf 105016045559963) (lf 105016045559963)) (lf 66527500755045) (lf 3457327)) (node (node (lf 8191075032088930599054) (lf 1117019164847833190) (lf 8191075032088930599054) (lf 8191075032088930599054)) (node (lf 96718788228420168508112928) (lf 130853695766576) (lf 96718788228420168508112928) (lf 96718788228420168508112928)) (lf 62129856946257) (lf 3482023)) (node (node (lf 1384489) (lf 8560280116893024223240) (lf 1384489) (lf 1384489)) (lf 1744981) (lf 140754200461544) (lf 102266124582956))) (node (node (node (lf 900812294652502148) (lf 8855193845887406506012) (lf 900812294652502148) (lf 900812294652502148)) (node (lf 132503030849705) (lf 8560009910810986151962) (lf 132503030849705) (lf 132503030849705)) (lf 6510223393) (lf 9482770504547611443392)) (node (node (lf 102265051635858) (lf 7896017207143898185774) (lf 102265051635858) (lf 102265051635858)) (node (lf 68723570860061) (lf 8707854084876131860516) (lf 68723570860061) (lf 68723570860061)) (lf 136904835899561) (lf 3522875)) (node (node (lf 123708011454623) (lf 9150666050922397696102) (lf 123708011454623) (lf 123708011454623)) (node (lf 581699) (lf 127556637229126) (lf 581699) (lf 581699)) (lf 62129454063665) (lf 3539327)) (node (node (lf 128104447385737) (lf 8560009903114404757516) (lf 128104447385737) (lf 128104447385737)) (lf 5839167513) (lf 68727329235005) (lf 13423247412)))) (node (node (node (node (lf 286727) (lf 15034024032) (lf 286727) (lf 286727)) (node (lf 103915728511141) (lf 120955675049996) (lf 103915728511141) (lf 103915728511141)) (lf 68725718556701) (lf 14093889002893577404478)) (node (node (lf 95668115988614) (lf 1144024266984898588) (lf 95668115988614) (lf 95668115988614)) (node (lf 1396149973103722518) (lf 130852219371546) (lf 1396149973103722518) (lf 1396149973103722518)) (lf 59930162520101) (lf 3211535)) (node (node (lf 6241361933) (lf 9298023806540972556346) (lf 6241361933) (lf 6241361933)) (node (lf 9298023808193998979228) (lf 1802332) (lf 9298023808193998979228) (lf 9298023808193998979228)) (lf 13429788193594314358828) (lf 3260753)) (node (node (lf 88255274378863047984037892) (lf 8707601867903835865096) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 1486246157188874250) (lf 130857453863016) (lf 1486246157188874250) (lf 1486246157188874250)) (lf 1666398940121808978) (lf 13423050780))) (node (node (node (lf 106501) (lf 131956428636256) (lf 106501) (lf 106501)) (node (lf 26941189316623) (lf 90169483231246) (lf 26941189316623) (lf 26941189316623)) (lf 53332690001951) (lf 70927023808609)) (node (node (lf 5838725143) (lf 1008916278968844328) (lf 5838725143) (lf 5838725143)) (node (lf 12416622745) (lf 122056528871456) (lf 12416622745) (lf 12416622745)) (lf 13208364209916567371814) (lf 3211553)) (node (node (lf 18144022454287) (lf 9372062987713613070400) (lf 18144022454287) (lf 18144022454287)) (node (lf 17114325167) (lf 130856648556636) (lf 17114325167) (lf 17114325167)) (lf 69826438324327) (lf 3342687)) (node (node (lf 8412526040113757855876) (lf 103363220307976) (lf 8412526040113757855876) (lf 8412526040113757855876)) (lf 184725470445649) (lf 16712114389) (lf 95668786282536))) (node (node (node (lf 9740061028098481635332) (lf 900812294651707416) (lf 9740061028098481635332) (lf 9740061028098481635332)) (node (lf 35737416622121) (lf 108861181181966) (lf 35737416622121) (lf 35737416622121)) (lf 8657838175) (lf 116061638510494949099438144)) (node (node (lf 101165808427158) (lf 9150666016837537234984) (lf 101165808427158) (lf 101165808427158)) (node (lf 137451571470490) (lf 96768029491236) (lf 137451571470490) (lf 137451571470490)) (lf 66527500754985) (lf 3244337)) (node (node (lf 18144022470681) (lf 9150666041026793046100) (lf 18144022470681) (lf 18144022470681)) (node (lf 141300197744801) (lf 8781641067768174051376) (lf 141300197744801) (lf 141300197744801)) (lf 62129856913457) (lf 3408249)) (node (node (lf 57727112224777) (lf 9445732839631948070920) (lf 57727112224777) (lf 57727112224777)) (lf 16376365269) (lf 140754200363192) (lf 123156845821996))) (node (node (node (lf 1155085) (lf 7084324429206577840156) (lf 1155085) (lf 1155085)) (node (lf 132504104607917) (lf 108861986488346) (lf 132504104607917) (lf 132504104607917)) (lf 141302345490593) (lf 3318163)) (node (node (lf 18143888236557) (lf 9371810776238875213870) (lf 18143888236557) (lf 18143888236557)) (node (lf 35738221912093) (lf 114361021104176) (lf 35738221912093) (lf 35738221912093)) (lf 8855486620552901755048) (lf 3440961)) (node (node (lf 123708011454617) (lf 76974940848136) (lf 123708011454617) (lf 123708011454617)) (node (lf 1468229558381068294) (lf 120960238452816) (lf 1468229558381068294) (lf 1468229558381068294)) (lf 132507192107185) (lf 15033171979)) (node (node (lf 6789194545579406164104) (lf 1146892) (lf 6789194545579406164104) (lf 6789194545579406164104)) (lf 8120967253) (lf 141304224768237) (lf 105565599039546)))) (node (node (node (node (lf 77978150488493595035746308) (lf 16644636792) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 130304812916909) (lf 130851279847436) (lf 130304812916909) (lf 130304812916909)) (lf 12839492372788973043740) (lf 140203773386943)) (node (node (lf 14161240211) (lf 8855473069064303984668) (lf 14161240211) (lf 14161240211)) (node (lf 1564839) (lf 9445723842328297963546) (lf 1564839) (lf 1564839)) (lf 130307497681061) (lf 3326223)) (node (node (lf 103914654638235) (lf 954873085050912832) (lf 103914654638235) (lf 103914654638235)) (node (lf 8523341883) (lf 1949806) (lf 8523341883) (lf 8523341883)) (lf 139104127590573) (lf 3227993)) (node (node (lf 125906229436579) (lf 1114120) (lf 125906229436579) (lf 125906229436579)) (node (lf 1712271) (lf 140753461313646) (lf 1712271) (lf 1712271)) (lf 2056419) (lf 131951865233436))) (node (node (node (lf 11074084997) (lf 126459138850916) (lf 11074084997) (lf 11074084997)) (node (lf 61027123585039) (lf 1163278) (lf 61027123585039) (lf 61027123585039)) (lf 12913288357932669026334) (lf 70927023611969)) (node (node (lf 14429708439) (lf 1117002670025932840) (lf 14429708439) (lf 14429708439)) (node (lf 16711688377) (lf 8191345248612301635616) (lf 16711688377) (lf 16711688377)) (lf 131407143297191) (lf 3195173)) (node (node (lf 52228882915343) (lf 1117009269243183188) (lf 52228882915343) (lf 52228882915343)) (node (lf 35738356162593) (lf 130857722298476) (lf 35738356162593) (lf 35738356162593)) (lf 13503521126143666995246) (lf 3309929)) (node (node (lf 11745435815) (lf 114358336749576) (lf 11745435815) (lf 11745435815)) (lf 16174948553) (lf 16980549813) (lf 125355600674856))) (node (node (node (lf 1188972293469052932) (lf 963880281621315608) (lf 1188972293469052932) (lf 1188972293469052932)) (node (lf 62125695672361) (lf 127552879132686) (lf 62125695672361) (lf 62125695672361)) (lf 70925010329633) (lf 141304224751841)) (node (node (lf 17044376608787) (lf 7084387488397454164012) (lf 17044376608787) (lf 17044376608787)) (node (lf 35738222026797) (lf 8117414159328276348964) (lf 35738222026797) (lf 35738222026797)) (lf 66528037642281) (lf 3522869)) (node (node (lf 10625756950164884652056) (lf 9150666047623862812768) (lf 10625756950164884652056) (lf 10625756950164884652056)) (node (lf 141300197728417) (lf 120958896275516) (lf 141300197728417) (lf 141300197728417)) (lf 70926084186217) (lf 3219847)) (node (node (lf 97318121824421) (lf 6936669403027247153164) (lf 97318121824421) (lf 97318121824421)) (lf 5839052823) (lf 17114833147) (lf 105564793733166))) (node (node (node (lf 9887652997285959254020) (lf 7084360458003596869660) (lf 9887652997285959254020) (lf 9887652997285959254020)) (node (lf 1080961229026328744) (lf 96767358402586) (lf 1080961229026328744) (lf 1080961229026328744)) (lf 141302345375905) (lf 3211529)) (node (node (lf 4093878299) (lf 9298239972726016966702) (lf 4093878299) (lf 4093878299)) (node (lf 68723570745373) (lf 129754184122416) (lf 68723570745373) (lf 68723570745373)) (lf 8255283307) (lf 3227975)) (node (node (lf 1008911880453079196) (lf 8707502788712033533960) (lf 1008911880453079196) (lf 1008911880453079196)) (node (lf 1035945575462789254) (lf 130855843250256) (lf 1035945575462789254) (lf 1035945575462789254)) (lf 141303419347153) (lf 138551887888451)) (node (node (lf 1417261) (lf 127552744914956) (lf 1417261) (lf 1417261)) (lf 1549304248956256280) (lf 141304224653533) (lf 125356808634426)))) (node (node (node (node (lf 1204359) (lf 125358553464916) (lf 1204359) (lf 1204359)) (node (lf 130303739076749) (lf 9445669791436188024844) (lf 130303739076749) (lf 130303739076749)) (lf 139103053717661) (lf 1153061708313116862)) (node (node (lf 5704687645) (lf 9298275991627431346204) (lf 5704687645) (lf 5704687645)) (node (lf 4362543157) (lf 127554087092256) (lf 4362543157) (lf 4362543157)) (lf 134706081079461) (lf 3162395)) (node (node (lf 121508719730843) (lf 1117002671636545600) (lf 121508719730843) (lf 121508719730843)) (node (lf 12953575611) (lf 130855172161606) (lf 12953575611) (lf 12953575611)) (lf 138554573168812) (lf 3277149)) (node (node (lf 125905424130181) (lf 122054918258696) (lf 125905424130181) (lf 125905424130181)) (node (lf 1958111) (lf 8781641085360360095824) (lf 1958111) (lf 1958111)) (lf 2007157) (lf 92369580261406))) (node (node (node (lf 1543626759) (lf 136354877866086) (lf 1543626759) (lf 1543626759)) (node (lf 105015240155279) (lf 122055320911886) (lf 105015240155279) (lf 105015240155279)) (lf 17114587351) (lf 70926889525345)) (node (node (lf 2214797321) (lf 8265105207707556298792) (lf 2214797321) (lf 2214797321)) (node (lf 9150449853405299277976) (lf 1343524) (lf 9150449853405299277976) (lf 9150449853405299277976)) (lf 1071984270166769830) (lf 3424553)) (node (node (lf 105014166282395) (lf 1035953272043389028) (lf 105014166282395) (lf 105014166282395)) (node (lf 70922862567457) (lf 120958090969136) (lf 70922862567457) (lf 70922862567457)) (lf 1144046262788341934) (lf 3309933)) (node (node (lf 11745419399) (lf 129751499767816) (lf 11745419399) (lf 11745419399)) (lf 14430150867) (lf 8658034793) (lf 138549740404776))) (node (node (node (lf 756688309476966532) (lf 1135017067461705752) (lf 756688309476966532) (lf 756688309476966532)) (node (lf 11216124835161333661736) (lf 8560280120191559106574) (lf 11216124835161333661736) (lf 11216124835161333661736)) (lf 70925010313297) (lf 141303956119745)) (node (node (lf 85232590957988797898440714) (lf 963880282963492908) (lf 85232590957988797898440714) (lf 85232590957988797898440714)) (node (lf 33539064504349) (lf 122056797306916) (lf 33539064504349) (lf 33539064504349)) (lf 128108608659625) (lf 3473719)) (node (node (lf 106113677910173) (lf 9372063005305799114848) (lf 106113677910173) (lf 106113677910173)) (node (lf 7121298999747529801888) (lf 140750105870396) (lf 7121298999747529801888) (lf 7121298999747529801888)) (lf 70926084186161) (lf 3441021)) (node (node (lf 97318121808009) (lf 87970325725196) (lf 97318121808009) (lf 97318121808009)) (lf 118211594469526) (lf 2072701) (lf 126455514972206))) (node (node (node (lf 11544002701) (lf 9371756723147742019612) (lf 11544002701) (lf 11544002701)) (node (lf 4094074917) (lf 8117414153830718210074) (lf 4094074917) (lf 4094074917)) (lf 1153045214564843680) (lf 3326217)) (node (node (lf 51131384569883) (lf 8855301945472603127860) (lf 51131384569883) (lf 51131384569883)) (node (lf 139100906021045) (lf 108864268189756) (lf 139100906021045) (lf 139100906021045)) (lf 62129722712109) (lf 3162443)) (node (node (lf 11208532131) (lf 6051252706886319079432) (lf 11208532131) (lf 11208532131)) (node (lf 128107132035209) (lf 129757136912476) (lf 128107132035209) (lf 128107132035209)) (lf 141303419314353) (lf 1135039055815114819)) (node (node (lf 33538393350157) (lf 96766418878476) (lf 33538393350157) (lf 33538393350157)) (lf 6376087635) (lf 139104664395965) (lf 13423345728))))) (node (node (node (node (node (lf 548869) (lf 139650862661696) (lf 548869) (lf 548869)) (node (lf 59926403915789) (lf 8560136003903971360780) (lf 59926403915789) (lf 59926403915789)) (lf 68725987057749) (lf 9445872510601273245884)) (node (node (lf 1215997190170861578) (lf 1026930676673052700) (lf 1215997190170861578) (lf 1215997190170861578)) (node (lf 134152768102564) (lf 122056126218266) (lf 134152768102564) (lf 134152768102564)) (lf 15504007331) (lf 3293453)) (node (node (lf 51129505521677) (lf 8265105214304626065460) (lf 51129505521677) (lf 51129505521677)) (node (lf 139100905971885) (lf 140750105870396) (lf 139100905971885) (lf 139100905971885)) (lf 13429734148749317144620) (lf 3178833)) (node (node (lf 55528894308389) (lf 6936714436824497684488) (lf 55528894308389) (lf 55528894308389)) (node (lf 1044949476249747592) (lf 130856782774366) (lf 1044949476249747592) (lf 1044949476249747592)) (lf 8892402629997261095088) (lf 116558433779736))) (node (node (node (lf 872488965) (lf 136353804124246) (lf 872488965) (lf 872488965)) (node (lf 1062952877763625100) (lf 84671925010446) (lf 1062952877763625100) (lf 1062952877763625100)) (lf 138553297895580) (lf 70927023841377)) (node (node (lf 10182981059645553180676) (lf 7822257249148155150376) (lf 10182981059645553180676) (lf 10182981059645553180676)) (node (lf 94300641436780481642561560) (lf 8560136014899087638560) (lf 94300641436780481642561560) (lf 94300641436780481642561560)) (lf 61029942616135) (lf 3440927)) (node (node (lf 990895282651873420) (lf 9150666030031676768320) (lf 990895282651873420) (lf 990895282651873420)) (node (lf 12819325087) (lf 140751448047696) (lf 12819325087) (lf 12819325087)) (lf 62129856929839) (lf 3244383)) (node (node (lf 8412526040113757855906) (lf 96766150443016) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 184725470445649) (lf 8560289170271767347292) (lf 184725470445649) (lf 184725470445649)) (lf 8389566517) (lf 136350046027806))) (node (node (node (lf 11208302727) (lf 139654620758136) (lf 11208302727) (lf 11208302727)) (node (lf 1450033) (lf 8781442890692871716878) (lf 1450033) (lf 1450033)) (lf 70925010329693) (lf 70926084087873)) (node (node (lf 88520954929289) (lf 9150611973642008690728) (lf 88520954929289) (lf 88520954929289)) (node (lf 104466222637210) (lf 127554355527716) (lf 104466222637210) (lf 104466222637210)) (lf 57731273498665) (lf 3506479)) (node (node (lf 8191210140627843104910) (lf 1117024662405972080) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 106115691421857) (lf 140749300564016) (lf 106115691421857) (lf 106115691421857)) (lf 62129856946225) (lf 3359091)) (node (node (lf 26940786647049) (lf 8781641045777941495816) (lf 26940786647049) (lf 26940786647049)) (lf 761941) (lf 1153058410180968632) (lf 105564659515436))) (node (node (node (lf 106507) (lf 9150341751067296202780) (lf 106507) (lf 106507)) (node (lf 132504104607919) (lf 90170288537626) (lf 132504104607919) (lf 132504104607919)) (lf 70925010214945) (lf 9482761497348356702400)) (node (node (lf 102265185853586) (lf 8265006131814288850990) (lf 102265185853586) (lf 102265185853586)) (node (lf 35738221977645) (lf 8781650068370359042084) (lf 35738221977645) (lf 35738221977645)) (lf 128108474212521) (lf 3195197)) (node (node (lf 106113677893785) (lf 9298276037806919712880) (lf 106113677893785) (lf 106113677893785)) (node (lf 1630279) (lf 129755660517446) (lf 1630279) (lf 1630279)) (lf 70926083956785) (lf 3211649)) (node (node (lf 101716705222793) (lf 90169349013516) (lf 101716705222793) (lf 101716705222793)) (lf 8120967255) (lf 68726792364093) (lf 123157382692916)))) (node (node (node (node (lf 548871) (lf 15302459492) (lf 548871) (lf 548871)) (node (lf 97318390243469) (lf 122055186694156) (lf 97318390243469) (lf 97318390243469)) (lf 12839492374438441861204) (lf 14093889002893577273406)) (node (node (lf 1204243) (lf 8265096193911231774748) (lf 1204243) (lf 1204243)) (node (lf 1564857) (lf 140747824168986) (lf 1564857) (lf 1564857)) (lf 59930430971941) (lf 3244303)) (node (node (lf 6241624093) (lf 8412670162993851039802) (lf 6241624093) (lf 6241624093)) (node (lf 4362592303) (lf 1818718) (lf 4362592303) (lf 4362592303)) (lf 139104396091621) (lf 3293521)) (node (node (lf 88255274414894044026257412) (lf 9445471630853560107016) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 1712327) (lf 140753058660456) (lf 1712327) (lf 1712327)) (lf 2056437) (lf 116558702215196))) (node (node (node (lf 2483134469) (lf 136354475212896) (lf 2483134469) (lf 2483134469)) (node (lf 34637904994319) (lf 90169483231246) (lf 34637904994319) (lf 34637904994319)) (lf 69825364451359) (lf 70927023808577)) (node (node (lf 10671562903) (lf 1026930677478359080) (lf 10671562903) (lf 10671562903)) (node (lf 16711622837) (lf 127554087092256) (lf 16711622837) (lf 16711622837)) (lf 13208337187768711561254) (lf 3277089)) (node (node (lf 52229017165851) (lf 1008922878186094676) (lf 52229017165851) (lf 52229017165851)) (node (lf 17114325151) (lf 129757271130206) (lf 17114325151) (lf 17114325151)) (lf 61030076833839) (lf 3514795)) (node (node (lf 3154452519) (lf 8117414143935113560072) (lf 3154452519) (lf 3154452519)) (lf 184725470445649) (lf 16712114357) (lf 105564391079976))) (node (node (node (lf 1188963496369373188) (lf 900814493674995736) (lf 1188963496369373188) (lf 1188963496369373188)) (node (lf 62125695688745) (lf 114358739402766) (lf 62125695688745) (lf 62125695688745)) (lf 6510338081) (lf 116061638501487749844697152)) (node (node (lf 101165338640520) (lf 6862999537914772619308) (lf 101165338640520) (lf 101165338640520)) (node (lf 137451705688218) (lf 8117360116132747804708) (lf 137451705688218) (lf 137451705688218)) (lf 66528037642341) (lf 3260721)) (node (node (lf 53328528793629) (lf 8412724221582542372950) (lf 53328528793629) (lf 53328528793629)) (node (lf 106115557171377) (lf 8781650074967428808752) (lf 106115557171377) (lf 106115557171377)) (lf 70926084202577) (lf 3424633)) (node (node (lf 57727649128457) (lf 8781713103371979554824) (lf 57727649128457) (lf 57727649128457)) (lf 1761367) (lf 8523849851) (lf 131952938975276))) (node (node (node (lf 1206980094170578948) (lf 6641611578635998052380) (lf 1206980094170578948) (lf 1206980094170578948)) (node (lf 132504104607913) (lf 114359544709146) (lf 132504104607913) (lf 132504104607913)) (lf 141302345474257) (lf 3547567)) (node (node (lf 33537319477275) (lf 1080973873409556526) (lf 33537319477275) (lf 33537319477275)) (node (lf 68723839311917) (lf 120958090969136) (lf 68723839311917) (lf 68723839311917)) (lf 9150666052579047833768) (lf 3547567)) (node (node (lf 864779649745649816) (lf 78074452492296) (lf 864779649745649816) (lf 864779649745649816)) (node (lf 12027736550504384708614) (lf 122059750096976) (lf 12027736550504384708614) (lf 12027736550504384708614)) (lf 141303419347177) (lf 15033172035)) (node (node (lf 8560081976655523119240) (lf 114358605185036) (lf 8560081976655523119240) (lf 8560081976655523119240)) (lf 6510256153) (lf 139105067180253) (lf 13423296570)))) (node (node (node (node (lf 1106053) (lf 16913072252) (lf 1106053) (lf 1106053)) (node (lf 130304007577741) (lf 140746884644876) (lf 130304007577741) (lf 130304007577741)) (lf 12839492374438441811996) (lf 1153061709118554334)) (node (node (lf 115459056910483) (lf 9150620974244193681436) (lf 115459056910483) (lf 115459056910483)) (node (lf 1564823) (lf 90170691190816) (lf 1564823) (lf 1564823)) (lf 134706081112293) (lf 3195157)) (node (node (lf 121506840682651) (lf 963880284305670208) (lf 121506840682651) (lf 121506840682651)) (node (lf 4228243487) (lf 2097280) (lf 4228243487) (lf 4228243487)) (lf 138554573168868) (lf 3178845)) (node (node (lf 99517413531813) (lf 108860778528776) (lf 99517413531813) (lf 99517413531813)) (node (lf 1827015) (lf 8560280150977884684358) (lf 1827015) (lf 1827015)) (lf 2056403) (lf 136349911810076))) (node (node (node (lf 11074117765) (lf 131956697071716) (lf 11074117765) (lf 11074117765)) (node (lf 11142328850567662002214) (lf 108861181181966) (lf 11142328850567662002214) (lf 11142328850567662002214)) (lf 17114603743) (lf 70926889590897)) (node (node (lf 14429642887) (lf 7896161319033439420456) (lf 14429642887) (lf 14429642887)) (node (lf 12416524441) (lf 8707854082677108604960) (lf 12416524441) (lf 12416524441)) (lf 1071984270166999238) (lf 3227941)) (node (node (lf 86441664369572614550798358) (lf 1008923977697722454) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (node (lf 35738222010401) (lf 103365904662576) (lf 35738222010401) (lf 35738222010401)) (lf 13503584177088541573166) (lf 3178861)) (node (node (lf 15503532199) (lf 120955406614536) (lf 15503532199) (lf 15503532199)) (lf 132506252353737) (lf 16443547861) (lf 126455112319016))) (node (node (node (lf 110511187370119) (lf 1008916277895102488) (lf 110511187370119) (lf 110511187370119)) (node (lf 62126769446953) (lf 129751902421006) (lf 62126769446953) (lf 62126769446953)) (lf 6510321745) (lf 141304224751809)) (node (node (lf 32437673631771) (lf 9297996777246626889772) (lf 32437673631771) (lf 32437673631771)) (node (lf 35738222026781) (lf 108862657576996) (lf 35738222026781) (lf 35738222026781)) (lf 13282196226605860044900) (lf 3359031)) (node (node (lf 10625756967207516225564) (lf 9298240000213807661152) (lf 10625756967207516225564) (lf 10625756967207516225564)) (node (lf 106115288670369) (lf 122058407919676) (lf 106115288670369) (lf 106115288670369)) (lf 62129722695761) (lf 3375485)) (node (node (lf 92919941079177) (lf 84671790792716) (lf 92919941079177) (lf 92919941079177)) (lf 12617996332616565440534) (lf 16980598971) (lf 13423198254))) (node (node (node (lf 94568470126724) (lf 900818891990007836) (lf 94568470126724) (lf 94568470126724)) (node (lf 1080969475564880044) (lf 7674638252865355120666) (lf 1080969475564880044) (lf 1080969475564880044)) (lf 1153045214564942032) (lf 3227913)) (node (node (lf 6241361947) (lf 7084387492795500675124) (lf 6241361947) (lf 6241361947)) (node (lf 95507501207548606221221916) (lf 130853695766576) (lf 95507501207548606221221916) (lf 95507501207548606221221916)) (lf 8255299691) (lf 3260743)) (node (node (lf 1008911880453079192) (lf 6051225685288554807304) (lf 1008911880453079192) (lf 1008911880453079192)) (node (lf 128107132035271) (lf 140751448047696) (lf 128107132035271) (lf 128107132035271)) (lf 141303419347121) (lf 1008923970718318603)) (node (node (lf 33538393350181) (lf 129751768203276) (lf 33538393350181) (lf 33538393350181)) (lf 6376104027) (lf 141304224653501) (lf 131953878499386)))) (node (node (node (node (lf 1335431) (lf 131955623329876) (lf 1335431) (lf 1335431)) (node (lf 130304812884109) (lf 8560280119092047478796) (lf 130304812884109) (lf 130304812884109)) (lf 138553499295956) (lf 1148555359906676926)) (node (node (lf 10182836931263069306884) (lf 7822176178857304195102) (lf 10182836931263069306884) (lf 10182836931263069306884)) (node (lf 8120639541) (lf 129753110380576) (lf 8120639541) (lf 8120639541)) (lf 1062977070778040484) (lf 3195163)) (node (node (lf 103914654638221) (lf 8855446067257749012544) (lf 103914654638221) (lf 103914654638221)) (node (lf 12953575599) (lf 120960238452816) (lf 12953575599) (lf 12953575599)) (lf 138554371768492) (lf 3293533)) (node (node (lf 99517413499013) (lf 127552476479496) (lf 99517413499013) (lf 99517413499013)) (node (lf 1826959) (lf 9445723872015111913552) (lf 1826959) (lf 1826959)) (lf 8389599349) (lf 116558836432926))) (node (node (node (lf 2617368583) (lf 136355548954736) (lf 2617368583) (lf 2617368583)) (node (lf 131404458762415) (lf 129751902421006) (lf 131404458762415) (lf 131404458762415)) (lf 1144037465621446814) (lf 70926889525313)) (node (node (lf 270361) (lf 9150548923247225389096) (lf 270361) (lf 270361)) (node (lf 1531963) (lf 108862657576996) (lf 1531963) (lf 1531963)) (lf 1071983720075411622) (lf 3440941)) (node (node (lf 122606352326811) (lf 1080989268317175908) (lf 122606352326811) (lf 122606352326811)) (node (lf 70922862469153) (lf 122057602613296) (lf 70922862469153) (lf 70922862469153)) (lf 1974385) (lf 3342701)) (node (node (lf 15503581351) (lf 130851011411976) (lf 15503581351) (lf 15503581351)) (lf 14295916691) (lf 13872528070710125199416) (lf 139649252048936))) (node (node (node (lf 900803497552822404) (lf 6420223628153316507676) (lf 900803497552822404) (lf 900803497552822404)) (node (lf 97318524526761) (lf 8707863079980758712334) (lf 97318524526761) (lf 97318524526761)) (lf 53332555735073) (lf 141303419248833)) (node (node (lf 837756402579759250) (lf 1008916279237279788) (lf 837756402579759250) (lf 837756402579759250)) (node (lf 68723570860085) (lf 129753378816036) (lf 68723570860085) (lf 68723570860085)) (lf 132506789404873) (lf 3522871)) (node (node (lf 123705863954589) (lf 8855473108646722584676) (lf 123705863954589) (lf 123705863954589)) (node (lf 9445602264933595545776) (lf 8560280145480326545468) (lf 9445602264933595545776) (lf 9445602264933595545776)) (lf 62129722499121) (lf 3539325)) (node (node (lf 128104984289445) (lf 6936696424625011425292) (lf 128104984289445) (lf 128104984289445)) (lf 122060220711062) (lf 70926889492573) (lf 131953073193006))) (node (node (node (lf 94568470126724) (lf 7084387479601361141788) (lf 94568470126724) (lf 94568470126724)) (node (lf 11363716799950966136868) (lf 8560136011600552755226) (lf 11363716799950966136868) (lf 11363716799950966136868)) (lf 6913040483) (lf 3178765)) (node (node (lf 2214830093) (lf 9298023803242437673012) (lf 2214830093) (lf 2214830093)) (node (lf 139100906021037) (lf 114361826410556) (lf 139100906021037) (lf 139100906021037)) (lf 68726792478765) (lf 3195211)) (node (node (lf 15235063971) (lf 87970057289736) (lf 15235063971) (lf 15235063971)) (node (lf 127557309112518) (lf 130856648556636) (lf 127557309112518) (lf 127557309112518)) (lf 132506789224625) (lf 1135043453861691459)) (node (node (lf 59927477755949) (lf 8117360102938608271372) (lf 59927477755949) (lf 59927477755949)) (lf 8255168603) (lf 139104127525053) (lf 123158187999296))))))
set_option maxRecDepth 524288 in
private def p20196 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x2efe10087608ed700e45e547698d021d8601680708eb701c43acc001179505ee0bd828c8eab176419482c88ea704d437787518016020a3a5c4f3046214da3a2c1db03ce0a6a3a0c04106d51cae01c867f17722f2a0e8c02703a11c8e0338c1c8e2b00b45fc46ef80d62ff2374c5bb07950dbe1b2836e81bb01ac06e40db80d6036a1b4c36506d10db61b2836c81b301ac06c408780d2021a044c0690111020e034808286d70d941b5406f80ce01ba039c06700e501d603380748dcb1bbc37246b38ea21aca352c6e90d491a6e374869a8d2b1ba434a46db8eaa1b6a00ac75500291ad63aa86b482f71d140bd458d8eb61632381c75b0eb11b063b086c0854f1cac15347018e561daa37fc7410ed11bf63a587148deb1d2c37a46d98ea61b62334c7530cd11b863a98722871b1c0c1c646dd8e020e3236dc6ff07191b6637e838c854f1b84153428d8dba0a32359c6db051919ae36c828c82f71acc0bd40158cd60052334c66900291aee089807889cb01a45df42b985721aea1b1c4e506c51ca63a0872897f3019c079809117f201d24b4c60b12d1128e0f381db0945323e1e9838d06d61bfc3aa86f2991b08e40e14c8b827603840ba801d01260d241ab808d04720a6a3a1c72b0e85322630585368157123c2864085808201a41b286750d1a1bcc0278051010602141b580ab062e06bc0e8417180d219d4346804f010602ec0958170990b01146424c87869208fc13c4c7f80ce31fa642c0470535074661a804f0546074263ec02918f9320e0908c4a87cb0f940274c7f804e31fa640c0c30e22013c33ec6e90cf931fe03786898d121ba438883aa98fb030c0274c7b840e2aea032c1eb00c7018c00b806498f3179c2094c77807630d263ac03b18cd06b60f1829a834f06b400d81a68dbf0a3437786de8d3f1d5434f4c7389e213bc24284be8b83170433346818eaa1a02638c33f160d31be0148bce98db00ec635c02918cd2d765aa85df16b931a62f3850898cf03140274c65900e1ffc316880298c70ce412d4a198216043c50c4749839e2f3a2c6c7490b19318600f81a88e5f007c0d246a98e5e1aa262fc3c70821308e0578c2298bb02fc0ac4c5b8822316638c87088e731ce43aa87088d2f1d5434b4c57817e028234cc74b0d31315606180558052015234ec69d0ea61aaa629c04300660182628c7110d631ba43584c4f806a03240f08064989b175c1644c4b806601e2373c7550dcd0ace159835c9893111c2094c478dd21a22357c7410d5d1c663aa8718988b11941d84c4388ce0ec2620c5b30c0130fe23183b0987b048403c4c3b804e01c261cc6d10e1d30de0918178986b009c02846a38e821a8a619c46513c130c62328aaa97bb07245ee4c2f975201c2616c20d04e130ae2f38209022214245d88072985314241acc73d0e3d0d361a6835905352ea65d88508956b115c2328ab49747115c52846d18e561b425cfc71107512e6e5cd8b9f0896115c5d44b9f97362e7c2218ba29737113423184591735309e00c807e984b019c01680ff00dd308e030805f056e0332610c14102860a6a60fc45f0761307601680751762141a39ec72b0e791bb619486ec98370ab41424c19809e1a2e34587530ce5305e149828f029130562358424982700e4608c071181f1a043aa8675009d1c16382838c981b01c4605c3a918131a2437487108cef1d2c33b4c078b1e1722602c7550e71300e15d8bcc9803035c1614bff8572171a5fec401026a03625fdc6f10e6d2fe606c8bf7976a19fa5fac6f50e961a3a5f9c7230ea61c1a371c7610dc527662d882b1060a066c14144918922166a36bc2b917d91aee27285c683a3074414686d70d751b5608789d88cdf19bc36a4bf18baa185a5f7c30505521d3e2da82848da71d443a741478da61d320a2c145052e051a398c7450e611d1e2d782af0b8d19c633887470b191b4e3ad86d28ddb176430d46bd8dda1d4435e4bed8b52171a5f5c5b9050d27ae57a820713d522f61048ae88c0f175430c4243840e2682120c241052a090a0e1c17d038518161de83ca894704f409c829a893f181c2c78604859b175c1664487877a0f6a1b1c5ab117906ee0dd84870971034e24f85910945032e069829301950d861b1828f06c12fa62fa8667083e0ae42d685ca92cf24944ac864512b9249e49389670c5225a239ac3230c3519b6336873497cf087401b807a97cb0ac40f888c1852a0d7a45fc2b50b990f3615c85cc87930f242c983cc8d8b083c03d41f38e8a1b120dbc1b7097907be0f7829103e522f615c85ca91770aec2e648b98576172a45bc8b7117e23041f088ba916f22dc45e83e3117122de1f383ed116d2f8e0df8be1890a12e25efc5ab0b892f7601781f900e22f6e12c86cb8d021d543654bd98d0a1c763a0871c97af00ac0e6805083db0ac40f646b98e561ae25eac04117a708c45e5407180ce01c25e8c1c7179f00ec0284bcd8b5217225e5c06901092f2600f801b178f07ac03046f18ea61bc25e2c5470a0d1b5e3b086d697870c7c1224bc183ba01825dfc04101092ef60f28060977719fc5dcc7530d152ede063829a976b1d4c34e4bb38d3e1d543464bb18e7a1cac34346b78d061d2c35b4baf891e141a4b2c1b705350b2e19485d90595233629481b3046d232e466896509a2232a466c4c3098e23325d6c1b70971) (ReplayFast.packedGroup 6 0x1ca344c02d0d1201ba6e3c11b084137162bf84f09b8703e43a94dc19a960eb2605cc0b00dd36fe2b383b080ab34f402a4d61807235840274d0b802e342a6dec553075536ee01c8c11804e30426dcc79707da1e426a0cd4106d9340e0728d0301c136de23283a89b5300840d5494588a60ea246cc2d50fc5235e09a8bf891a3042c436c20300e910ee21d832f0c3921a65178a57091e29521eec12500fd0f6e1ee839707b50bc63f4880105a61fda170c2ed05e20b8447b42e985d20b5c43482d310d90b5e17482d705ba234246ac945116a132445848cf84221472435c039197601422f9c44b07510ba643588cf05d223522e0c5f30b81234e6d488d911a60b4c46b4da99b52235416f88d09b530b6417588ce983303d453a493b807230645e549398f6a135441b4937824617e42114753976a2ee43a946a38d461c322b5c56b0a3921566768da90d1a000c66843f18166008a187c5bb050d074e187824d035e074a1f5c3f107d6215c1f3885a87d70fac1f4893a87e324dc42a83f11271022602080889b6b112c1d74d0f8b46343a6d9c66f0ebd225626688949b631b8c3ab494589aa132c4a24daf807201426d6c0f900e536ae0488da999da369e5d986ee9283369c4a0893f09a6251a4a0c4d109aa25026d3c8b3116a133c4574da58032005c05c4d9f878e367a6d1c4f30db136862af83ac9b3f04346c28d9d97b210426cdc3f70db53666020836c9b2f115c1d44d21806634826cac60b0869364e0928d91842601f25d4cba900e9363e08b80e0997b0fec65e4669878e19a2604cc09075932de65b80e09b1b009c01c876b010630d40278317015209240d781d09b170d440ba4d8987521c246c3c6811b0b00b4086806e9b0700ec1b541d38542074a603c61d0c2e0a3c6034d81837e12e235ec29909750d0e01181b90535074e0e986bd068535fe18c860c976300bc2478bb09afb35f445a88b1098a22ba6becd7d09a6133449e4d7d928a131c4a04d7b8abe0eaa6bcc3ab1a962f2a30dc5d50c3531261fb8c489aef00bc10380709aeb152c1d54d4786ca351a6b9cd4b09c935c601d8d6f9932152c6a0cd430755041e0838d411a9135b6197861e9ad7046c03e4d698db21cdc28446c5806e1b12645c1171915359e08b842099f733ec3844d65820e01ba6a8c0271aa1358e0148c7588ca31d46b0cd3d0751357e0908cf49abb19dc63e4d5b807631f265dccbb0ce535661c6871d081d355e0ef821104f5355601680f3012201bc33f86830de21a646aa4d53822e354a6aac36b1a360fa40504d1d8cd20fdc68e4d53827e05d26a8c0711a9f1a046a787090751353e01d867f0d061bc433b8d4e990300a46404d4f809e0fa41b54d4d86b609ea6a5c6950e21352622f83a89a7f155c69f4d47993213cc36e4d458e0e0e9a69fc02b19fe0eac69ec67d0e2134e669f8c7e99cb009c69c8ce51a79350e37a870a9a8330240374d3d807619d43798d3c9a7f00ec037867f0d061bc433b8d3d86da132c63b4d3b8e720eaa5d8c507176201c269cc0271a6f0eac60480709a6b0fec36d4cf9805233e23b4c3ab0ed21c22699c029098e2f3a364cbb90d9134c623484249a5f0ab40664d2d838a09d2695c04101051b7637a86dc9a531a546824d278462021a680c0e51a020382692c0331a4511862ef8461082d343e14f85be8bb3024468743298bb20ca430c4d23823601e2690c21700f5347e01d8029193233046334d1d8e3a0e32683c0290072319c3398bb91a0d308e611805e9a370f841b546a18dea1a8205ac0b507bd2f162798bc49a331a6c3904d178086324a68ac03500862f02689c3c107b93446016806e995b31d401d83d3195933f60138cfd18e9343e0978d0d8802036234ec69d02a91a461fd812d0d220362685c01f0355315e1e38c569a1304cc0aa4d07825a020a682c1330105340e19382c89777020c5dd806e9a030c9c6264cff839a2f3a068c2ad01a133f633a8cfb8d02309267cc67718cd33de10e803700fd33d610b807c99e707e40384cdb8b5e336a38ac1350e2933c62d7828499df0f4c6734ced826a021a675c3d30cd2337c6734ce988e61092673c4a706d13396340807092d316f44b44ce3812203cc3774ce1834a06a424e828499bf1bd438d4cdd87a60daa026cca90d160132244c17f0962122266dc2af0b91336601081a899af0abc1424cb981e632e2607c027021a030c607806e99ab04d40414cd397b601d2668c68100e9333e2fa851680a7071c0618052892f0ca42ec861e8923125c24847318e620a3262ac67718a933362b6851a999700cc03d4cc98d460e32663c5690a3532c62dd8c1a976f03245db466987ee32c20c1c1830cd13316623806e89b315cc24c851a89af10cc39486f6830b13640c284d6998716cc3014cc18de219ca65fc037041e01da65ec09101ee036265dcbb901051a463518691010532e604880d8996f04f407282c9189a32d62cb858f0796109a659c12100f932c62218410995f2ecc0444cad8ce61bc41b54cab990a0172654c03917a5329e30f8660994b0d6c0bb4ca383d609e23b2c6e50ec9328628484b58716104a0e1c4b50385327e0638744993b04340394c9b8d661d8a64cc4a706d9325e3a186f8992700d46494c958072013a649c1dd00b93246013806e983b0f4c3a04bfd88021c525fcc0390105)) (q (ReplayFast.packedGroup 6 0x3aee17587c29d730e244094eb789e61514284450789e615142834eb588ea0ee2759c2910489382e1bd8e0a9d632edc6554eaf841a09ea69cc1111a71126e24d85b5034d0746054831704660742756c291019d3aae08e84249d5303cc0374ea78a8a34da1f2cd8300760f925d4c11701c50bee18e82fb189913de08685df17510ffe27b83ff0db10db6005836c97b72f6c6e74ea38246108a154c2a905352ef601a8bbc959307e45644def806e37ba35dcea30d753a9627985349d47006409d811301c135162a28d449d43350c66e4def843237ba07ec5e701fa104a74fc13b1b1d3a763858db49d3716e41424e9999620a142da84229d2f112c41641e1806a03240f0450d8e72143274ac65f06c139fe19c8d69817e39fa0ffc1ff0bce35a2367c6af0d9d0c8e191861c9d270fa46c14e9181de0562746c06b1d193a3e2798508994307fc2f3810919413a361fd8da29d171a6404f4e898066312c03d81250445395e2a58e569d0f0a6414880cc98470dfc6114e85815e0a6a741c1ff18d110461fd84109ad313cc2a38d689d030044052441181e2104222ac33f08aa055a0eccda30e0d06b60ec81ac8127024c0734e7f82020562219c12f080210ca614cdd50bce30a2738c06b1ce1336600c8cd8906b20d441b84c9107139f61a8830c954b04340858aa49cf7153c61f423d847a050c0464e7986a20d6c5834e77842a17fc28c4e7586fe0182739c2151c5139c620086d89cdf15cc6e54c998076326206dc401025e036a594c45f08a62ca20f0c1e100b90ebe22983ae9cdb1c246f24e6b8b7a0fd243ecc0900dd21ee67d8d74850716e414145958b1e1654250486f8a9e33e2295c87d10f614ac4374e698bfe048c60a4e418c16210a6f0c37f1a2934e61048de08d2303c434842e197e2390216bc2e105ad1c5620087149857009c69c4bb1840e2ec23a5c5470e952f1e0338c2a853f0df45e34147853e051a6d6c2091b5922f610088bc98f7082463d4d578ae6355a26cc21109b12f261be8bc88b470a7c2d141a5806a069223fc4c708fd24de23989369ccf1954601430f855a0c3a15cc5ab0571212642388070c762122732c35104f5398e14281a69cc301241bc8bc09cbf045c2124e5d82c6363a71dc7091b6d327e2ff8c9e97e7079403145318256039a293c3f7088a149c2988de517e610d271bc0351c752eb61be80650afe07ac71b83b889bb04f41a48174890b121426e8bac80ef00cc03b4c9f823a109a02fce5d00be327c0304e5d808e01145db874500c52fd60208bf517a92f0601a8bc09cb717242c885ab097e13b272cc7091b2d395e253883a82ab11940aa4e55928a1a8e35185d89ca7368c6a24315862a10d20b8c03902e1394622283a88ce319c43ab85ea8bb303ac2ec4e4f813a2142726c5ad0b89392e38c8c0508220e2c2834e498a8a0eaa696c22b1a59391e1b28d0e9c8b19dc3858d968f07032c3c14d89807633726aec4571b111c160e6802b1bed14ce01c8d5d17a50e362bf83b886df0f4c020836509e601a41fb84430e0a0e3436d86950e521bcc218836f0a662f2a6a3c0690082351a721c3bd07b1343e1fb86d88ecb13cc2a085068ddf155c1d5460d84621bba2e9c397073a12da18ac3150ba60b043b2860c828f168c0a38d0e9c8318743768323061516fe2e885ea8b43168426982a5854a16fa2d1c5a304fd38fe2da82829c7b195c15a8bcc9c7707740d44e398b52171271bc16d04f50cb6196861c9c6b2ee400780828d6f352c676418f8d6e063a719c5f90849233e2b688ce9c630aac2dc819b050d0abe2d782ae9c5f00f401f86b2855f0abc2e54e2d8aee38ae2fb851c9c5317fc28e4e278aa60ec2712c25b0d9601d2711c5bd105d38862d688b897eb2fd464c4e1f91760f3403146ef826a1bbc5d980889c3b0cec2f1864a9c3700cc6f742a184b20a8412d4c6383ee318a708c1251c21386608d807e99e700bc6794e1780e21a043848dbc9c2b042c03a4dd983ee3762709cca904621b226aecd5d0d1d1b2636482589c2300dc10c807e9c1f34f41d84cf9807633e2706c2ad0501055605f81548a6f14dc5e54e0b80920182704c0411931381e0218c4b02b60232702c3c70fb1316662c84129c07165c2c783ca9c0333ec1d8492f88ae0f1c4974131807a04c40414dff8b5e306a65dccbb009d05ce01c802707561c24383870b0d022ee433b8c910106013c074812b017605ca6fec03918d5318630588188d27005c63045378d261d0c29b4cff805633fa6fdc3b7105d37e624284b69b9b04ac3408dcd02dd37de01c8cf9875634f40284c77875634f463b4cc187562f3e67c870a83cf00ec5e78cc11931076e02181e703b630840464d879b0e1a3261bc351186d37d608f821300ed37ce049813901c137c615582809bdf047c03b41a583ae05f40d24ded97b201ca6f5c1dd04f537a624e84950b35379e6048d849bcb11141d74de387120e3c1c24de18bce13cc5d444af855a033a23fc1b108fe12ba6efc545075937762b283b08ec711940628d608c1f1d8c3074ddb843e01f26ecc33904b934a660e80411a521bea26bc03b07a6135c1b54dd787f603c406c4dd5821211241fb8c789ba7118c1d44dd180760db26e7c20100e13736074806e9b97126428c4cc588263314390405588ca031402a83b09b9317dc28c4d9d9b3a) (ReplayFast.packedGroup 6 0x30c6084727804e31d2392cc7d1a7a3922391c5f50a311b762a789c08ce30f4c6c4860b0dee1ca421841e78056079a31ac36701960e043c245919db22e220f3c1cd03cd14ae1b283f70dba3622140c10f047b179c20b40b9932a022e0ed82810116345c1cd8043047a077401a8bb701720e5473a44bd97ce2c4a140c28101161b144f6428185020e9404584bd0686279455844bd953218d4140c28101162c2c7308b08866f0cdc64d428186ce0a0426083951bc2022a140cb11011600d4021829f1615099608c8b5a8117022c0ed4263821a327411ccc410d09076e1d08b14828300bc436408b80861c9411e808b0066076c140805c81170e54045839b1611022e0a0808b0e46056e1cf85b515b90506560808b81161c941b3837f0e460e7c02182630b22056c0a0808c82b7129c1b38043047a0e8411c8bb7097a018c13289430a962c2a0a0c0430e4a08f40a0874500c62edc0b0815b04722c4c13882151c1a14aa2c8ca0f0b6a282a295cafb02163bf2131c4a706ce010c1d084f90a8214ac24780d3127e238449e826b04c612f425b8063011a0a442cc859102b60f2c14388868a470da42918db4891b12343384725872a022c3928033184629f2392c3950e4a27b2352c6a50e591c963918b0b10f62a62391c08b162116d62a585b519dd1a8e71d80708b6b1bd474e4597957a14ae10389ec89d30f4c03a8ee519cd137e2cb860082bb123c391408b808607ac045803300ba057411e8281976e08e4703415d811600cc0ae81f500f505760458d2102ba2c4a0c3c0310202061a0aec08b00660574109807a82bb022c1cf804300660a7c0f58e0b18a601747068b0b017602c4587854509e607ac0198e0b02ba349403c80e905022aa454086a31b690a061b28db50e121c1c34b86f11ce233745348a7b00020986005818784fa027a0aec479079236d4384815d15522d4c6148b6082bb112c1b283d302ba1ddc2be84e109d2366c56d8b9b07a6061c4a7415d88960f4c4a840b181620f7a045c9ed0e4a141c0458ea7040e2af2045c4df162627b41ca8b0b00863bcc2b983a1073e0e6c11e850703d6057411c8bb70116017413085b506d62bec08580750d021c2473d8b1684c3010c11e8239176e0dac2838c21053609846d2848b079e0a020aec57303d609e41ab815c86d72bec1018abc85032bec08580750cfe1bc4584836b001a063c55e415d9de60a042b98043047a0e7c0f583a1011a09d413c8ee3025604ec0fa815d0c3a1c9c08580750a561a0413e87091cf62b8a393cb5717fa29ea26fc4df0e4b0e545854507805a00c44f344df93da10ce54c834399f636da0c7c10b04fa063c03a425f8e72141a0c3c3d3116e061c48340ef87a604bc219840101de1c94393869f0dea0d0c06c41db8066076c12f807a8173077468b8d150086323411c84df0171310638e8668984700cc021839b06fe01ec12f806094fb010c1cd8c23011916d61ad85b48117010c09d808d011601924f2c4d91d563452482ce0d00c5170e50380ef13c9138e0798a7c87b331047018420857b04ec77042619e06146a05cc043011a058413c408b847207ac021805d003215cc779837b09b208f41cf813b0116241462685970b1e147428b83d90512098427180b9057a0a6a2dac5c3057a0a242c785b5194d3c161ad847302f13c0e28b826102de05dc20d81269d570e6c1bf4327842a0c9a045c08b01cd24c62a58688920b039c07081150591221e4828887013a24c2193c57706a50b3e19382ce910b17fc75548839106222c1f388848e47081c27985410e453c0660480709883108462084249dff23544a38943099a22ca3c5c7950f1618cc3cd4e6b88c639aa17ec1a719b20bf26ebc13d058a2ea23a8c12d0ea2375a186c12306a208542ff830d1cee38c47324dc58ae6145c7338dc49dfb09f443b4343801633720dec343037a0a6a77dc2731def0a4477b4ef9842a3bb2601cc031c7a05e277bc28f04893bd635a81889de707ac2b982151cc93bc66f183b89ddf178c6244e5b9cee313428b495387a6113430589529b9308546e4446f863a09e20a9c3b908de0e4c72d8c72829f053c0a98cba9a5b0eac29f8daf1a5a1daa6cac401026a3652776c5ff0a3d3bae15d80cc8357336c2e485ab035508fe1f08740847708ec11f4e3b8d0238ea1a9c35304f508fe11f829a9dd313942948d98982702542cd434f869e09e25fcc67d1929054603886810e1219fc5dc8c1317f205441d44ee7841a047466c80e09dcb1bc433f4c658afa0d4c139463599f639220a6c7090e0e1c2c3408bb90cee32445fc814d192918263048c650c5e18d44174ee386b615f46514227844e328a770c11502dd3b7e3788d829dbb39c43834edb86b6160413b4e8f8bc23a3a616c35118593b662ef8e8e9daf08341394ed58e3a1052664c067080233246714ed383be00d47054ed180920dd2198c13d066114de30585369d9f11c42124ecd82162d7a65dc0391975103e1fb840e83b307647244ecb977219dc6c642fd85fa0392764c5430bbe2102763c3ab1a96021a762c543108134e62a18d389d83150c2798ec09d87156c69b4ec18bc230ba747c5431d1d089e13a8351044d3afe11582709d5f0d4475741d1807219fc3418bb90cee020c5e581d1009d02be0578178838708ec0e140af815e05d275ec5811d69))) (q (q (ReplayFast.packedGroup 6 0x3341a481c10327064c011448b855a0334164816102ce038a137c16d019905f60be81a884db122c136810d09c509b624589d481a3306c06885b904de09b41568e0d0d262f0406741bf940e04345af40d19c1a034460d85af1622077c27884ef034206fc13a40ed81da170c4ed40ed81da29fc0828a6481db03e40768aa690772a245ac80f914211ede24c84f08bc317845ae8b028bc3178c2f08b7c8537082458942679112222c446862b1665034626082af01a1067e0cf826710c61324432426789aa22520cfc8671132132c44b40d1855a3a6c15680cf055a03441368e0d1c6e05f41548349019903461338e0d01a209d40cf81a112720a6a133c29b01a2099c0df87b709aa1336266883a8f6f1edc3dc41bf863e06fc1544835899620f214dc19f183616e441c40d19c1a07740688e0d033609bc0cf82ad0692259441a419f9c1a067c0ea88b106920a6a458c19f1c1a0774068419f833e34ba36ac20915f5122e08580f50da9070615680cf176e05f471b419f9c1a0d2424582ad033e09b4154817d1c6e033a0cfc16702c20d242458e0d05920ab423782a9037e05f40e08275033e008c07184c5850a164c04b446f88de232c4b184c512c122be206840b1035130e26188af099624f2457c8af0987130c26888b085930ab418e82850b1e0b22203c4090f22101c3c744098f32208c204883096772dd45a2854516752dd62af854716e934b601b807899bf03a46884bf788022fda640c02f181931262ef8c4892bf00ec64048c99b4a2c02463cd551a5923160208d6e8d2317145ef85a90a2d13ee08d82170ada309c680851c868b04b4348808300261a345dc870709f506460998d268317065c1a24005832200140c548c3891e2dea192c325155d12d638c8c0509691cee76a873a898b132c463446f88de230c46284c51191230e26984cd12bd11be26a84c9099e230a192cab1091e2a5a163c2c7064a11ba5d9c13510d5235e6d18d449097338c5d988d684bf337c334409b84be377a04cc09b0132393a04dc84b013621da4f5c3bf01c923de6d882c2868b0aac71f429b85560a6a1a0c65117e10a2e1a2828b06810b8e17982e311ed23ee4f58ab885ab0b5417782e711f53b7e0208945928a352c6824ed99a0a352c1d74bd180562f42754c1c7039e2b1a34ec12f0d3934560fc8d149cdf00b47544dc98aee3722689c2111cdd02ce0598d129d6b02fc1fa4c5f88ae317a477c24111dd3586014845701863582756c0271a9e324221fc755087d08fe378823e9d57112c5804ea588023aa45fb867f085a3b7a65cc03b089632e21c6c37707193a8e0348bb90db2003c682469d8bb2114c07580bd0d393a861b28da28ea31c243a8870680a700ac0294c99839e326274ec0271a9d3a66353813680ab071c02a4e8f846235e2738c3ab1a7a32526cfc2010abe34da202c709080a377a64cc56500a930460e38c10831b07ec0c64bdd8a9a2e4e1188bdc968f01046074ac99b3e32622aec37d0af63ad22acc201159115562aa8b8b1726158c5a145558ab22d042aa8b468ab315742ac8b8e828304440a04e6d878e207a64bce09192e15042538ea49c0f0f1c59e4ae594ea2cfc09a8a44803f006400e80608037007c00d806092d704340ae492b83f208045724927878e28320bbc31f065605da312c8490c4a249c4b58e068c4b18ac3198625125525ae322862f12d5381e3158623125125ae31d896a9c07282402089d29bc3081c1008acc9b0b07ec4f346c98d922f2a65ec135197a2ecc69542399b0a043411c4da5807636246cfc6fb0cfa31f269dc3f70896367a696c0f3178d32e675083a897ef00b465c8bf71d51345e22583a919d3350c60e4ca18bea33a24aec0010206002c62b492d843e0f723a8c69f17721d420e8c67f177232a40e8487f89e6151c7414875827e363a439c45f0abe307c3848719180a3282285c12d1a5512d625a850a8cbb0ad42d5865d0b910ba617481fd03f22b4a174cb3704062b3216bc2e905ae21fc43982d510e921fe17382db10fd2496492892d124218cc4ae4d1584062ba2496c6310c8e24b2492c6450c8618ac49249d5940a03dc4ea4cef8c4620123d7c2991d5915ae2a98dc117a505462fa856a829b009c0a681f502a10f061e080b3012d0fbe3dc87af04a21eb204fc0a507de027a673c557005e081c69b4cdd8c8a051a660c21103be12640d34ca78bfe3a8a64dcdbd1a9632a2646c11f1bb51f9e3f987e705be20c2629c113189531060e482588f6f132426a87b684e309141384c298e121c1c3408bb90eb5308e6bc80011a6d308623487da9823157c67c4c0b80522ff62b281cf19f11f8e3f187ed05be201247cc2eb05b223e20a6c027029a2ff41d4814f19212ed65da87071a9113ee38c806908be03c41fd8c1f0db613ec209415581d605525dacbb9176a1d425fec0270cfe1a0c3408bb90cee1c246964bcf820619a25e3c02d18152d5e01d8bcf1a9129f623287fe93cb1fcc3f382d30ffd254610f807e861308540ef84991cde0c240d340098012003c6d1423d821208f24a7c541178d250e1048e8e890f121c213493f82062832483c02f1a6d238669d8eb6836f06dc6fc81bb0351221e1038ea68c9f193c37fc6ff0e1918d631a8a9890f7366c736486d8a8a1dde01d8cc08c6b02e405e808b0c691ce61568e988e5b) (ReplayFast.packedGroup 6 0x1bb439a8295051e12ec5f68eff0fca1fbc40a87fd0f92204c16d8cdc8c33186c1ce861887db22d445583ed115912e614a8613097119be6c48bf90df5025e2a38201012e08c40008bda836b0adc0da441d883a330a12bc3330a7e095c1f7435d954a0c1c08789e2860f0c1c07f810314090c1e55289de856719bc389418b860e062a158c167056509a6158826906b916b62d682b48dcb00bc46846e38ea20eb2369cb7d11862b6a364c56f0e451ade1188b14880f07d4665817d82fa101c4fb417d880e05f2306c0910c190cae35b8de4836b06d4195468b92aa255c31d891e8ce311cc2be86668c7311cc719460f981233ca2f5cbb909e61b640078bd28ba305d405785bf982e033a2dcc37d0ae20ee22d7c80b07ce20522d2c1f91a6d16862b6851c81e703cc535459d81e604345384559838e00ac25741f1852a0a3c0f84539867607dc12d43cf8c16322429c838b094a10c41e78ed08a5b0fdc6ac407f842e01fa292c02b18e9148e01d80510996374228fce470e2d0f8627983e08a0b08045e287370e7e2ee46238bd30002373a278cbdd15d1108e0e3842289c734ac6a586ee89c3316c1d344cd806a079470544af807236bc3458bd28847151c709440d88ae3032205c45102162f1a1f8c0390e490f862a08bb087b7132c1d542b5856a171a195c32b1d0909fe2d382eb04fd0f062d78cd6816f02dc1f84369917622e42d48662868f0ef41ed431197e21472182c5e71d6d0c0e0f58e0a860304946ed42f987a60e2c22582f90e5210c4292852d1b6a350c1b442f987a61bdc38685228583113433842ad899e2052152c3f7088a3312142c039181d07063bc86da832b150c61741618456035e3958c3a81a3182c1e98828812f08c43644009977208c43a58bd3010e096c15085cf062200242178e2f0c1d01861608db10bd501660618e7080af1fac16987fa804712bc0e0809706060c1421283c9055a025c17c83031a5e05841a3805917d606540d182a503820d441aa83011c36008c718830501ae015c57c828513fe321403083e1078203442708b4b0b7a1e5a1f0c0f301c629e21e0c88f11220f8c44940d7855a025c17c83031a5e05841a3805917d606540d182a50382008c71888b6804732140114057812e0c040e082a50816025c02c82a5038234bc1aa82ad17d606540d18e31068e058418182f9060a0a1406b80570e71035e642806080af015c1e0879f103e208406b87f087830f0441787f3105a1e8406bc4e101ae038c27843c187c20fb441380238046038c1e0440b84aa102a18fc4cd107d0c4e445886109aa2222172caeb040227b2068c0d1113a18f444c40d18c860342164c51d01a50b0e31187be83270b0c49f89e080b312bc04b830100b20c3c15682e5019b00d41894059855a033404b8303060a05b4142805882fb361447d4059812e0d440c9817d059201644f88def063d016604b805906021f220c9c2c90326025c697816d06060c141428b2a863f2bbc0fd8ac28587043407f8aaa82fb07040be42a986420c7c046417d854a025c180840b012e0c0c1828285054a01641648193012e0c0c182880d0f1a205c1548161058614140be883885870b240c980ff156d0aa617c82d10552141459542a990721fd43d186390b3e17441618db10b7d0a962d78097055a0a9202cc097055a01642d782a58846172202dc3970705016602c81c100b60b2457782ad054905f61f6881c80b7025c18183050509016615680cf012e34bc1a3830100b60164206817d0551103604b83011a5e386c0b682c903260c0c182840b050a24ac206442386aa0332206ca2103f627a2205c7cd0fa20fb43e5440980660f72164c1c10591101e2ac88fa859312bc04b8303060a108c1878301006a0b24189c1d702f90b2604b82c91a5d0b9606682c9868e2eda152c09706a20332142c409080d09be22c84431449064e04b83050602147a04bc2ad04de025c70681d7019d025e5f782ad19e2064c14282c90ff20ab404b826f052a0d740b682c907da1fca142c193055a025c137829506ba05b43c8835f0c420584152840d0b4a0b942e885bf0eba1d5c36986e3050a16e4161831307da22842d088a48627025c156826f052a0d740b087a685870c4c60042a5855a025c137829506ba05b441884e3032732c441182ad012e09bc14a835d02ce05b4658842310361e44156809704de0a541af862106ba05841648cb10816064c45189110626035c17285d105861b943af82850b3a16fa0c9c79108160ab404b826f052a0d7c310835d02c205b41648cb10b3e1e6415284d30e060b9457481c9039e2b544d78c85006a064a381ccb1055a3a6c48742a58c42102c2cf82a50e9a1c0c3f885bf85ca16fa3ccc89f114e0c4c06b82e50ba223dc2df47919bfe025c13782ad052a0d740b3816d19621ce639c8790811b010c04647398e721e3a1a6c7990f36188c3cb426f84de025c658834d06c205b40b3878f19b636e239cc3ed0f2d0d36156834d019909be156826f1079122e2258ab4832703a439c8e0d01c6122c136819300fd20f607482a906420b2407180e90e723834696826c881303a445784088b87042c57444f1952616f454a44e387da2112262cb071602114457f448b855a13120e0c2ad04dd034631c889a812f0ab4067848b055a0a142c980970b720344706805900ae)) (q (ReplayFast.packedGroup 6 0x692325c2110932344c66c8d008c73077404582110ae612646ab8275019a2f0a30fcdf11209186e2ab8bae8c33154c74746159b4e3352309c22b0a7e35e2286c5570dde123c286461188a214e4303cc39075917b638c80f6869f09f41a745e98ea61c1a11fc3ab0e121c1c38c8415047e104a297c3f7088a104a1a7c1c91b7a35bc384800d1de907a60f4834e895b1a6400143dd84260f72240c06900560d94384870717721bc41b484e51a5637446c18cf9046614bc11a80ad03961b6c68785e8836701a4015803b06ca1c24383870b17721bc433b84e51a5637446c1805103660c5c05681cb0d661b7c3538733095a120436d8d9b07f604da2f4c6b307f63a62291c7070e161bc433b85228bb7054457c45d580562ff22e9ce4517a112260888c7887cf152c38242218912088216ec6991d010aae2b08c4281f704d407d8bba814f247448c83e7122d028e314862f1089000e0538003014506466a5819085071fdc3ca82dd0fd1066e155819b050516c677f8be3128116be41b84d3107d165e07980748b270d941fb8c8e8a7707244c443db87b6366213fc2eb04fd143e2a58b8a83cf079c5c844f781162ce226fc7010c9509fe2d3827f1b6617a225dc11912a112e657682311471124e50185e71419063e018818e8923048c31c42ef842a38b2171c2ef05c5113e310844e883b00b420e448989261222076c5a901d90216013808483a3009c0e8418f8406063a236c02d09ed113e1d28b9a8873040c62b4437805e221a20ec2091d81102e09a8a6287db03cc50180f513ad0fae2cb8b12877b27b414dc29b15f50ece1728b1286eb176c2484373946a1adc575433f86e62cdc19f8aa286e70cec19e8aa0853b0a44460427f853a09fa174c2e9140627f40fb89e686d32ee43788ee886bb009c49d418988be1b8a008c01103110d060e280bb00b90c4e2b2855317550c1e0e784ae85af047c03c42b599c61a8460e429599d236d2149c8df11ba0f9c47142678b26137a07bc3fb01ee317a0cec3c9078504e60498d0281df113c077409597aa352c6de4093812a37a202dc1390125005e01a84990a1e016c77880168253158457c4017802e00d424c838880b7005c01a849907660e2200bc50f006e067400b805b04ce0a4c094849905ae0ad2094c5f708da195409442938a1e0674133805b0526195404c412982520c4c1ae8101060d0a4e14a803705260d045054293852a016c2208017004a177414983418a1e0674133849509320e3c1c984b705690a4e5b6829316dd0ad63488efe852b143c2d885150932067402d826710261ec42b0856509aa205432a80ed04f62be2133c26709320a541c88b70852b016c00b8035006e009424c85dd16e226ec14a8ba7071e36945cb4295888228445c1829387ee0434662405b8932143c02d829307722dc2149c05b04cf005c01b84991422068e6ae8b7a81db195c15a405b802e068c24c85150b62143c1e480ed0b961a4471e82930bee17b46f4805b04ce2bfc14a83c716d90a5646d890105ce2452133c01907220e3c1ef83c280b7143c28a80350346016c00b80ed1c7a126434883690bee099c1e4892e84cf26dc5aa80c3109e2144173885281db005c1e481a3033a00dc24c850f1dfe03b414a8267078e283416b8b790896240c04e8bc685af125424c85d284cf099c455429587922db41f683c704cf24cc26a893481331ec421c8812802f143c0ce8341052a005c77f84950932174c133809881db0e3c1c98df88133143c0ce8341052a005c77f8099006a125424c837505ae12ea00bc29501320d042f785f50bfe00d401b8499002e0e441ce8de916e203b420e83bd110628440858b5881db10840748a1113762e3c5c6854f18fd005e0768017052a02641a0803509320dcc1bac39917c20b5e3d783ea81db005c2fa85ff006e12646fc83930815005e24c8017006a2e0c4dd8da516c9005e04c8437068217bc01a8037004a005c24c818106ea0e646f483bd084203a45088a5513762e340e88c90813317d424c850f0d22143c24c8495033a17d41a0809901da10642f782d71dfd10e626a881485af006424a849904ce0f0c6f4426786e61af41ef40ed8ba62f7c77f409988360d042fa85ff00b600dc00c84990a1e026421c846b17be038407640998832106c21b83410bea17fc02d81a3006a00dc24c85150b62143c13382cd09720b5c04c82b501d9026625c82d702da27d40798099110112e65808a7f1496281c42589b084cf006425c40ed81da099a25cc41b0bfe340221bc3950bea12645ef83410bfe067428783a1073e0e6c6fc8eff086d10f658381fd15f110de24c8037081728445c78b8316e2102c5ac4341893200d46f142958bea12642878690833f1f3c3d5824f0f81016e14a81a3006a067424a84990a2a143c02d819f07320e4c1c1419f8baa00dc00c834117e235b430f84970bee17d432980e70972049c13682d7033e2d6202dc39100b50a5621b81a3033a125424c85150a1e0a5221bc5d5086e18543088618886f10dc24c8341087a16bc40643418ca22fb41478606852b175401b801903020a541a08bf11ada187c24b86210bee17d432980e70972049c1368eff0ded0a560c08399052a18842fb86130ca214ec30d46f791160b5c0a388768c373bfc0c08c4d0fca1fbc40a87c905b6051a14ac5d50c32) (q (ReplayFast.packedGroup 6 0x2f9c5394341844625e4545803308aa0d9c036809b15321ce4496848d144e010c62580e914f60d04229839f150d0d062b28ddd0e1e1c4436886b10682299a246c04117ea1b74543839d15190d3e05f8465188a314438142238e72115424684bd048e28d4111836700da026c4ca803319960e8449681f5157a2bec58a8031069d123622a821f1531115622a873f0e72320c4ca445594d61ce4090845519ee2c4a22acb130e720484641848d073e0e844ca8abd00762c545878ca108aa114458b4659937239a44d6448d8e720484641874d091a28b4520896f0cb200c40e3886e891b1d3439c8c83091a0254565448d962a12344ca474d8e72320c51a839d157a00c45878995038e2eca39fc95f1af51ce6586872b8bda29aa391c97108ce295a11fc10f0bce3a0c1c5823e8bdb17b472c45e98bd23942386c57d1a991b9e52e808b13891a4e3498e748c2b010430a46df88a2104236ecd0508a62ee43838ddc8cb33284521405380da0d9c0a385d3132a00ec0ed8aeb1b7a1c2c33b80531579174e32c8971148a174c517465982962af44ca8aeb0ab2196458a46bd94ae25c469f8a2e8a770e0c0f787b1039e14ea35bc5650e1e1b440e48dd915f51ab61d2836703de0e0c353c6ad153215943538ad313120ce40e788a911663a5445646ad959a33fc4d346a78aca33fc0e48dd9135917565178a450baa25c234dc39d15e1196629086590cbf39442cf465983662af22cfc39d161d14c62f08b808a4b2bbc2408d9689cf12d45688b4d148e06cc6cb44b595962f4433b870b1b2e2cb2246c55914690fd6080833907e911864de8a8b0d3a2e121fac7110d62119462e423d98d626b20a3c3ff13da2a6458684bd03020f1c23283a90e121c6411e870b0dfa040c05f84610d36051c1fa43ff93da026e04d83fd873a2a6415f83459a522c3a17bc28910f10afe1d08a34830f1ca44de40db94a61a7451340cb873a2b1204dc0db15320bdc04d8abd0a4a36dc3838bb90a1614c44ca409b857e0d1454c8525074a026c2328ddf0e121a5c05f80cb07fa139c31a80911b26061c52443fd948a12d46258091024a061c57440cb88ca377c38886b10e1e1b442a28a3508ca00cc6928c4b008603a40928341073e29ec72a8b008137151427c840306ca2a641d289710702032c31a84650d4e02fc3b88857134e377c2c4865f1ca611a432c865b03f61c1c31088531372217442d809b06720ffc1fe859f09190d1615f8a9909f221b41d283450d573a244c4421f843e36da2b5c0bf030d0afe54c8ae10a4a268c2328d2518960ea454681250e1202fc04882bf16b514c66928a6a89cf00cc25a8d23144d12d631a8d2514e9119e0158c1085ef03bc58942bf8d2e061a077c0db01de2a6415f84b505ee348406583a513760e042b984651a5202fc4dc885710b211a436e42f7808211942b58aea857f2a6425a82bf1a4226fa15fcae1168a26fc2328033125a2d6c0fb8339017e09f40808d690d5a1aac34b86e71772061c17b850b1a56023c15f85311519087e6a5850a81df03bc10f872314ae0e9431a822388ce088c0928c4b1341119e66589bc843f2b7c077ca99157a119c2fa86b7042e087c39186bd006628d46928043073e1b7c588856f0a2e2c3c1e984e70aa62ba40778a7489cf204c41284e70162017236fc6df16b51af64df89bb042e2a642b780cb0d4f0e944d383810aa61a9a35bcccb132a2a6435b802b195a2c3a35bc0cb153211a41d2838108ca031442b446795320e9435b8217043e0d8451a839f08fa119a19ec6bd15f20cf457444678e1a2be45748467067a1ffa386c6bd14f91ade25a8ccb132912d602580cb15320e941c080bf0f0909a6154826888ab014c2a98e0e88231adc02943458c6a28ba06dc41101b627b218ac2050bce042425a42659dd631ca06dcb1315322c3438680db062a2af413283450e562bea1a2c73315d5099654c826501b50c5654c845f10e6368438487070d2e2ee4695812b157a0c5457d811901c2023c0188438862b2a64132c041068a29aa06dc0db146a022c57540db81b603c451a845f1b421c1c4398033062a0e841328078862b0fdc214845f074a3a8423c876c81e32c3c1cf8a3481b703c406d8a6a81e3117c6d087090e3203dc543839f144d036e1b2845f1b421c241fb87110d621c1c370869f10e603c4746812f01b6115418a472b82061caa39ac7090e221c6434b86b1082e000c17581588e67084c03bc11900ed0d0619c8dd906820562395c27d0d351ca652b808b16851c8e2928a988d37117c1e380bf173e1a6c001470d95321c34389cb5713290c1610283048e1b2b0c54c852513351c0e19c8e908d4318d44ba441188221a84371cd2113d91a9e05f88588d432a646b1899488232c344f68a990d4e00cc22f8d490e121c6455e86a10dc62ba44a88e0702321042371c7090d2e042470386e28d431a846a487110d62117c37bce7f15f51b7e5c380ef15191a9e54c86df0d4e14944c846e384fa02fc00146df9532352438586770d4e356c4c246a795321a9c6a446bd867231c235bcd3d1b7d10462088a748d4f2a6435b870b0cee1a9a35bc70b0cee31b44c446a797a22652350c21f1995195e0358d3486a708341a9465588963032329c45719011016279854500ce00bc1038d77185e19fc34084051d41194612282990046) (ReplayFast.packedGroup 6 0x35bc5a240bd816602b402980050236005467b84f900da0e941b380bd1532032c07740bd86ce014c0028015015a02f459f809b823639a404d40bd816602041d2836708520e8a059c0ad0d36014c0598c83017902ce0568053000a046c00a8cf700da0e941b380b315320ffc065c30109822ba41c181010f1902ce00a800500a60e74056811b19ee01041d2836719422be405984c10ac207bc1c183ab0e0e2ee4378808317963664095822b094a03840718c270dda14f42898511084e39346be40b380a6001408d801519420e7405680b3167e014c08d8ca115f211441d440b380821c1c5dc86f101062f2c6cc812b0456129407186ed0a7a15a457940ad80a6001408d801519ee13e40368367015a02cc64180ef17ea2c52059c0ad002a014c002811b19ee02ca060c553172902ce58a8abd0ab22652056c05300820e7405680b319062a6436e8b0e816702b400a800500a60e7408d8cf700822c3c36e80b319422a62059c041132a2af436f8b16815b014c002811b002a33dc1b3806d07fe3284641839d008202cc2b380ad1b4a2692059c053000a046c67b836700da0ffc6508c83073a010414a80ad933a032c59884630821005602980051a4a005204ac4e30256023e07080191a4500560298005023634b400a8b43011e02544e7839d1a2e2722047c08f1722156456f408f873a36945c24015808200544d3808f0e4a2d12047c39d1b4a2cfa00ac04100a6001408d855f0c320eac3838bb9010604ac070808f002a268c0298005023601042af83ab0e0e2ee4041812b01c2023c00a839d1a2e26e200ac0410abe0eac3838bb901061bc43a080ad1b321c2c33b87091af208b4117836508ce005204dc87508d604fc07180b3087d00560348029192a0054060848302f501de0898cbe80a72c3403b86c500a501de07580dd00a6026c54c872b15d621cc57d821900ed026e0298def0e561aec51a8aeb01362bea075c4bd00a5037606e87131531037639586bb146a35844ca406187ee111462c8de480a72c34029800500c203c407584c101ba2a6422f8d490e121c2c33b8cff017225c4690873310d2295c18a8a4881bb014c06e800481e30184029800502322a64517808b01e1046635d8a2e80c3014c00280eb157a046406e8a991a9201845758033162612ec35b406180c22baa08ccabd098200141d28367070607bc2ea86bb1532117c6a4870f0e161b4433b8cff0d4e269c08c810303922182078cb57131103ae029800500da0d9c0a380dd8d7628d206dc4f90e450186247845f0dde1c242ab81fb0206018205ecedf1531014e036836700a6051c54c80411ade2514587839d162901861e38e4a80a70104002805300c202f4002811319ea130406985571a820374002811319ea13040698b0d000a2af42478793132a043c06d40dd8dde1c2c33b84c1074a0d9c02583831a66203a030c06100a6001405ec11319ea2c4a030cb0d00c2014c6b080bd000a2c547248709180a0c144ca80db8e662bea05ec053000a358405e4061957a018406d839d1b4a2de206dc521029606cc32f40bd8226262439983c915760f1c087878e8137157c1d58709180a08fa029c053013602f46058d7115ed02f604d80530082001405e8c531ade26aa05ec00517ea314c4d1409b80a6052c04d80bd0102139c2928d61159d02f602086190969026e00280bd18a6026a05ec053008202040028c530c32174c4e3405380a601841ce8c0b00522b343828b3d167e148c7284061800a314c4ca405380c22c3402580528137014c4d44061800a314c02989b6800b29ac0308d63000901f60a5806d06ce026c2ab8776800b1ce41118d93044601f403080050d8a052c036836701361bbc3848697017a022c0488a2d0ad628ca05ec14b074a18d44b7407d843e01860028061057e03c403583650802076458a406184462a6439c812100fa07d46c9800500c2036c60a85dd017a2c5206dc0db161d018639c83671532320c1118d930242036c1d2839d160203d403040db8122185407a8afa817b15144704005817a001411180db012203ac06e808b147e142c30a868f0dea382459a839d165d037606d8223000a02f40a583a501ba0aac3508d1f17210aae05e80db073a118206ec0eb0122142c68386150d1e272437a8e09073a273a06dc223042e348400280bd02961ce41d280dd01b618d4690821701ba0aac19acd1f14b10aae690821701ba25c206dcd2107420e7406d897081bb03ac048850b1a0e18543478bb90dea1c1c70482ab137e0e740a889cc800b02f4002814b06ce01b436283fe800b02f40a5836700da0ffc0028be7168502f654c80050e7202f406e8ae9191a2d0a111c00515d503766c98d5f160502f654c80f50e72048464183a506ce01861c0878c800b29ac39c8455017a157c1d587090e0e2ee40028e110d3e2a642ec850b00c22c041cf8e111491018605e855f08aa0d3c54c4005817a157c22a8a990eee11541b3806d013602f454c873914d6157c1d5870f0cda1b4438486b50d3e301427c82470806024407586ab03f6123c0e4861b0a1a376400284db04ba0e2c27a85a70c760cd403080dc82b31304123853a817b115454c873904460d047088be716060ce439c8e11160600ec54c80bd18d6040433c86af08ca05621a0c36704461154036809b19322a62111c3410446))))) (q (q (q (ReplayFast.packedGroup 6 0x231404f8acb073a027c56240eb81d60e8404f8a2c81d7027c05c8a2d02b62b2a06ac7090d022efa04fc0b9013e33fc33b870b1b2e02e404f81cd18ee33fc33986f11ba2132425486770e160ea46c185610076019c0178365177219ec6158ce50406041c3938cb907aa0fa4075886b09ca0c5c46686c30d8e1b0435986a90dd604dc14580d503060a9a075c367013e02e46738ce5039a33fc3398c770ac219dc38583a9074a012c26083870de2360c6e884a5028e32e429f80eb029a0e8408c8a3a829b35c458a4147898207bc46a84c30b5622e41f4884c813f357404f413f81fe2a6208cc1f5040604fa04fc0b9028e053429f854b0ac2027c07480ff02162a6408c815116fe26dc045839d14a2345c5bc415199420c34583409f817205342b0854b0a7e051c083802f00de2f1c33f86810de21c240a8817b086600bc037867f0de22f1c26083a506ce0dfc04f89b70792022c4048d1b0082294204fc02f00de1a0438484c1074a0d9c1bf8e73030e068c048809f135a231c04580411491027e017806f0d061a645e3827d013d068e2f9839d150d061e08b878c82f7110426083a506ce0dfc4df8b7f172a11940458a9914b20d6c1ed8be90f6105465a285f30d3505360a380b909820e941b3837f020e00bc69b8689040603fc54c8aeb029a15b4409414d829a26dc5bf808b118a28d20a6cb15118a16d451a808b0cb1051e05c8ce7162504fe0a88e73160d046605c8aeb020f00bc2b285a4820333cc57540db8c562062065cda5141d02f623b882c817301f455e80cb034602e406580bd161a04040a680db1b2d04060658b0d005e041c05e80cb02022a6408c836b1de6265208cc0cb01720404103817b137904063298b0c80a71a8c0298a9881b712040d940b9819600bc05e80b908ca0ea438486811aca2c3205cca99020202e406d81db074a0d9c02583810ae6204c2a785731aa207d41018b171c562bea06dcd5d14a102e605c802f14a225c422b8ef301b63032080c147005e091c0c38101040e022c5d18c0c820326dc4b889bd080a0402065c4331622046405e8573019604fc6a881f51c520daa09fc573005e014c0fa8203132a07ac77981d904ea2c1c1158d731ba5014e0388c0d1a6e19fc1b48bb90de213946958741045610b40298ee308c62e541ce8b8880a73034038867f177234ac3788741085a34dc1b48053137d0466065800502f604fc08c417b82f6081c589417b817a07ac017800500e234dc33f853f177213941158226823300bc4de82071aee10dc606867f137e2ee4378839d1a561d0421689b8819702f40658a350742022c2b983a506ce046401d8381102635440fa81d903ce05ec1d4880d0e0e1c2c37886771ba230d425281c509da13bc32e827a83cf39a41b5417b82f632e45c441d98ae60d6c2fa84730d9235341b1866682b305ec645815882f7153c2288b8682b32e247528a8e82330e840458573074a26fc1c088130a9e27041ad8ca10bea11cc2e087fd0246205c14489ad05d61f9206dc2031465032e05e80cb0232354465c820701b5051e002813f87d6354208cc1190742022c09f89cf0a9e27442398c8b12f6051c1cf89c8828f0d9422582f91dba0ea209fc08b005e081c21b8c0d08960e7c4e54119811600bc1218d3682030e844df40cb817a032c08c8d50819725bc123802f0e52040410380ca8233081c51f410194b210dc52b40f188e63a5a077c0910c2902f6575807d157a02f401781f91c2d03ae52b80db873e2e1205ec07d157a33cc340870903f200bc05e80eb0caa374c6cf8c0d170e2e545c88465153232841cf811714b2036c54640eb80fa2af40fc802f017a10345bf40dd86e62f2a06dc041118d02f657583a1017a0254517802f03f2032e32a839d14a502f604a80050742274a059c55b188502b60138d9e812b345c2cf407f8abe08043b4407d800a27b2029c39d137100de0fa8e2905d100960888eee802b07e4017856708ba3c02002c053002a001401b807c800b02cc0568015074a18d403f8053002a02cc04a8367015a2a6403683ff18960014012833512e101fe0298015016602541b380ad153201b41ff8c4b000a00941d086bd09f6085c06540259896009405e868f1a5604ac070801900fe2af40f389bc817b19dc37a8e091bfa26fa012c041189602f410983dd00320094070812b1a561a3c33b80cb18ce26f2065c5ff0b4102f627d8b128167014c08d8004812b0d9c03680ad07fe13e404a801518960e9431a86bc812b014c04a8004815b00540298005013730f400c8d93196d01f61078e190009005602980051a4a02f404d8053000a046c036836700fa33dc00a86bb15320ffc4d38d1f1689005604d8015146101f604d8053000a046c4d38b43015a2a64696807c815b005404d80050d76291204dc053000a34940298005023634b405e801500a6001408d806d074a0d9c056809b07fe13040f780b30b1617d42128d3108823774387870b0da219dc35684bb004a1d244df85b5137102ce1d2836709820e0c2b288b303923aa44c4409b80a60d9c35d809b016502b6002806d074a0d9c05686bb02b20ffa05ec053000a349400280bd0d760ff205ec015073a02ce0598a52815b005405640b39b4a25c2056ca5701b628ba00ac053000a046c03683670082005427c8cf7015a02cc05e8c8301de) (ReplayFast.packedGroup 6 0x1f3c12987b885572bfc5748b07098a159c15589550c46256213bc27705b30b643228633108d0b6e50c8afe85b320fc317884285ab0a6c3e38ebb0fa50ab657f8ae9160e159c145c841107e18ec400422f845e2dda10cc28b0431097e40982ad101d06fe12f890b11fa0b7c4944187830e06fa169cb3d022227f20c3c187021e287a161caff1b7e2ba215fcaff15d2181c12e42bd8d160af44ad864512450af631f863d0c6e2482155caff15d213142b38956814721240518cef10050a9e3de82c30f750a6e21e89fa851b205c40a862310310a2e14582db11b10a2e3f082e70fd909de40088030c56201a029c0530b5e1354268883884bf23e448482d31225015e3f1805705b20bac3f0423f87123bfa11ec5e914f508de492896712aa18bc48f422d845a234c17188ff05b62432117ca17171234ec5c0422d86660b54469422787121f243f282f305b6205c62687ee81eb03d453b4223984e363a10fc10b19a108663e187c505a61f1a109c0c31b7507ce6c3876a83cf20b431b882e83b70e6458441d983f23c020dac0bf07e506ce19383630cc106be1018c0c835300cc25d401d803a2ce20d1ca9908f22ca440641298aca04a20c7c39902b105fe11c8adc802309f4085801082b30074584414f84062bf20a3c3f7021e138209dc3d3137104e613e86e5031e0b743414105822e32da05bc147016d004600880a4816f045c05b851681f7045c09c40858082001454189b5010a2dba068cbb700c90336099840a816f17ec2f78c131a0102ce0168e14815b2214079409f816e0f7a042c02701f501f612f8c1c80cf0c7c26a883480a71ee43da84cf0f750076585800580fa0014059808509f2033461d83bd06ce0e9400e8053016601f404280ad019a30ec1048067020a1bbc1d5853f0ab6140c0138c910752053c54c80d1013e0d4409d867317721394588822b03be3b5a09dc367074a007402980b300fa021405680cd187608240338105075614fc2ad8503004e0ea406881f5007630d402781c504e608ac272868f0dea3a4a068cae915f217e41c08816819b01f474e80b280cf01f4059808500ce0d9461d80cd0cea19cc33b86f10e16360c1d58e49075213f436d842b057e29641cf8b86819b01f404280b3187613e400283bd019a001403e80b3010a324461d803b004e013c05d82e5146a0d4415e80f2819b10cc03e40858166034404280cd1625021603e803b013e060433f86830d022ee437886770e1213946e88c350756093c2658084819b014c068807d0166009c04f8005192230ec07481f5020a0eac1d4814f153232840bf813b019a05640d181a903be03a432583ec83532e3c73d8b8c834703a466688cf09b217bc09c883a82b3158458b413b8756027c09d815882ff14fc0fa856703fa38a4583415996822be424c8e7b198e2d1209dc07d0166009c0298d7117fa15842ed8b44820b01f461d80270076027c0c087070e162ee433b84e51a5630d40278249035e02a418b8d8d05460a346b881f3046d034603e80b3004e353c059807d000a324461d80d102fe0ef40fa810507560ea4220805301d202cc03e809f000a0fb421285f5034633f454c81a90882009c1cf8158820b07d43858677016600ec03e8027009e02ec61a81c501d2014c04f800507da041454c813b0353042c524413b9d3e04ec00c802102de0d5c67041a3999a233c2f78138820b02cc01d801d00fa041411e417f96260336059807d192203a402985ff019a19dc38583a908821092068c0b300fa324406885c3016601f40ad8c3a81a302cc03e8c3b00a6001406686770e160eac29f81f51c520eca066cd5b016700744ca4053961a01f4059810d00a502ce00e81b3136d02560ba8179036a09da029cead00f9007606880b3019a01f400e809509f2012c016829b00a502ce0688041013e025410681dd02fe034404f8095041a033403e801d03ba309433f868117721c2427280b30456319458b417f95323994309813f83ba30b2066c07d01a204fc066817f02162bea066c0cd027d05fe04a8041013e07741068e650c2630b209fcb1100fa00742ab868881a3068c04ac01d09f201f400283a501a202540168d17167e0ecc69b839d1675034600e84f900fa00141d28095148a00b41d083b3167634da066c13f00f9025600e807f00f900765898095035203441b3809f0a42033404581dd006a01f41d2817f01fe03cc54c8e75003a21d41d1417f8a4207640bf40d183520254290807d013e076c074810b01fe03cc54c8df31942079c5748af9043617fc7348b3f090e0b8406841e780fa00b404a807d013e36f470b870703ea2ee45ea81e703ca126466c8e9f1469079e290809f006a0e941b3858b036e395c58841a9835201f40868b0c83530254290804b00fa027c1b381d903b60334016868900de19fc1b48d5d0dcd05fe1b3809f16220336108808b03ba00d424c85731982344c0d480cd09362fbc0bf8273097e0914275828f078237242e441db80fa00b403786810e122bac6de809483b324c403e41b39aba01f20d1c08b1469061e0868ecc830711dc05c417b968a0e84522415b83fa2bea0a8c1fd160902560a880951629054615f8b14829b114c73f414784363bb209bc445081d03f61fd80fc823300646d441078ac230fa075c3c71d6902e62318e22813f01f407580b91a2e)) (q (ReplayFast.packedGroup 6 0xbc413682e908362f3460b833480b7014c24c802300ae17fc00b818f17e2039c5f782fb034e078c1af832117520ce4172841b07da0b0a029c02300ae17fc00b818f04822fc402d851501322be45938b07062603040768be500a62cca060c119031607c462682f08133063c5f880c10131016e2ff805b15f20a6c0cf87cf0f822f9412887c680b717ec2ff805b04aa09dc5f78be5034d016e2ff80fb00b60306076838901b5016e13b86d70e8e092410c8ae880af008c071821b03ea015c24c8017031e09040cc8bf100b60b9416c8277088205ac0b28bef05f60b0c16d80df038a03042b38283057d03061698ae880b709045f885a90c06175c71e812700b60cc40d681190181038e02b8017031e0904071802281cf0ce413b40e38932063c5f8847717360ce441682e504950266348827680af005c0c7802300ae086c28a824117e2026415682770b521b5c30181190bae03060738ae880af005c0c7805700450266120819880af09045f880e3013203b402b80c081c709045b88b770252068204cc241013203060608af881332fc416f8276810b045407140178046063c00b8cc1010a2fbc10884990bfe077c24d822c810b008c00b821103be33040c78bef04e63bdc3a7818f0046084400b849919822fbc04c81df19b2126c31c85f106120bf40428b6b067213ac3db84b106e206742cd4085800a021450e4099802e084424c818f00462fc419c8236810b293c0428b6c802f084428d8023002e08bc04c85ff0422063c0cd80ed032e2e3c1c481bb090a0c7a0ddc35704223bfc0dd8ce08337008c11780fb0bfe02645838211031e0a345c781d7033608620ebc2111bd6063c139838906c502660118211054e03b404c81d7044e2dc41c4825e844f08440eb82568133008c15380ed069208bc2ff8211002e065c12b8aff01322764113409996e20e2404c42d5943603e45484257831e095c75c42a7804608440c78bf1051a09da116c2731dee398a07dc5ff0bde03ec16641d783ba08b40eb419786920d5c0cb422f854e08ba156c47701da0b92153c023054e063c15642c38f2e1e54315879a855b03b4155cbf100ad0a9e011818f17e2084411b828d8dae3bec5f6427f973a111c5d04237973611dc11b42578ac2153c5c640238586008a126c54f168906861b987de83332be459380c1972a03043ef82311485061e0028b3882330fbc0c382570231061e400824d0fbd008e0d0802304fe16b40c78199030e0c8c18a41998342063c1918023117e14740cc828d162d06660248035033201740b3816d084906660cc8516851b0e24146427f883e05ac213422d869201241868c928343068458b41e783a230ea0d0c1a10515074e39781e0832f07741b4418796ee00145b5405788ee0b92011c02300ad04a62a485631691019e2b381290a9e2d4202bc18f0745008e5f38383031e015c19188bf00ce012428e821103c22e6c23b835f05560a5c18e8023032e1f9a011c03500ba008c3f34067831e0e0c02b88bf0a3a08445f2818700ce014a0c3c3231666079c0c3834c80cf1474108805707062f9414e818f048222fc1918be100ce0e2477f87d7102620442948baa80cf0a9c0f3834d00ce061a02bc517031e08b402b81a100960844120814b03322e6c23b82bd0fb61ffc3d982e303a506865ef851680af08b4108838300ae065c1e682ad05162e3c5bb8129047e210202bc22d0422063c120805703420a2c0298af9174a2eac530855304621f7a0d0c181031e13e40d082538c3a185c147858f0b8d06863a3825280af08b4108818f0706060427c81a1073a0ab402b832904a70e2413f423f90020bac3f4422d845a146424e838304a608fc5ff819b05160b5211fc519093a08fc2e2828a847f08b40c78af90482067a116c519093a0e0c0c7823f17fe066c1178625092e08b42628477057908fe6f58519093a12540c78273065a3604180828f0b8e189411f8b8e8603063c28c8273065a12741c3830083cf05ac0f3439d893a17121c3ceb30b8d0e0e10d851c86d30c34655436782162d4a172c36705ca20fc316884286cf20cc417862b1059036e40980db102903ae22d80ea8137044c04d4363898216c216fcbdf05bd00262a38008869f01a42f543418c421782127c35b0ce1057e0b480628233093c3ea40e787820464178812701ca039c0af89e504db191c3188806824f09b4093878a8673336c5e681e3034d0cd60b78e6702e90c9e01a874717da342c15d805c863f204c40a84c910210c5e68581e085330f0402b40df8232037a0ebc0350d25069601a82990522075c0d2802319550c561bf828c81bf037c136427f902e1f9440c87fd0b9e18a413f42c38932145a039c4c505861c243408a0307da01ca097c8eb0c4e23b2066c0cd14a62ab40968a86819b0334515812f144d092e1258af8861b031c01181a5176d0b9e11c8b8285170a2c173863f0c8a2112173c8030c6e201216fc747079a069a125c7cd04961f6a12ac74717fe069a0cfc2df033d09261f7819f049209543ef42df85be1ee412487de83cf0b9c0f34305907e210c31188408603189411742f392b2255c314891e85d31ffc416863310650b9e17288430c4e2102172c6430c62211a171c82d105e13543d942df84aa092c3d641e783ce20c216eceab15fd094e57f8ae9160e0ab42b382b91002) (ReplayFast.packedGroup 6 0x29645c38715151904c6086810b16a9042637d86950111015602a8aea807f11241fb8dd5007e1c5c2798ea2807f04cc1fb8dd502121c5c3908bb90dc23a8c3588d050262021c21a84f502ae00fc6bf8319066d051e1038262824f155c078c02d1e0103561e3814680ab015458940998aa60e645c84055824e026406a80f116160594708855f153201544ca4165961603c40b2418b95ae29342118b6881e32c2c09380f1161d052609184730bf20d540ba80af0cc60cbc0a440f18abe03c458b416b8da21d0c5dc809681332c2c09380d5190602647088165961e112c6d087110d621bdc54c40d596162c3c22580d513d904f65268b5302722a0204cc1271d122c2c2af813d0131050e0a280cd0f4904f60fd820113cd04e66e1867f1b5904be229812e826f320c4f74127824e2c4a097c1911c4d049e0938b0c825303f4535405580aa2af2093cb0b000a049c584839b1469049e5858b0f0abe379438383f7069e04660028b0907322c52003c68d000e1b6a080c34f0e9610bc69340fb8392123c0c640f588e620b206ac0d51b4103b66c486fb0cfa31ba046c1cf0119039e0888ded0911021609e82c50109038e15482b081bf0f1c4a540dd821604e206dcb83091e2b72060cc630d9e39fa004c6870e861b4433f8a5300122e1a05ec02f08ca076204bc2010a8e13cc1188505012e2f4c3a58bd51a4e0a8429a81b108fe00f418d8730816f03f468d8414813b029468c8414813308943e7408d84b2315436640678c1611340334073889a20b2033c62112b20c8c5f882530579008e58780231615015e38787070e861b841e74023802a008c2b3805680b7210c19687de8047005401180578c4211f402d402380ae008c00a818f0a9e28545598b451a42085c4df869d1ad62a3202bc0150c4211ec02b805b88a220b2011c05708a200547008a98802b2c3c5858023002a18840c7854f00ce0c8c5f8805b0736301c1c08947129218ec48d40678132008a02dc61d065a050c04640538c4202f2011c18f1629007637286cb0a7100565858015147a008c0c7801d002a2e1c2a78231006f09043ef4023803a2cfc00ac0150c42005c2288023006e320c646805300b628cc19d854f075a1c3c3688a2d03ee09740e3896e80b7323464181210a9e1144118805b075a1c3c38386d11772349c676812b00ce0cec308825b12ee07d411140679906264a02dcdc1195100de01180150c42005c01b805b191a182c2a78451075a1c3c3808a331c3a28ea02dcc8d0462182c2a7805b0c2208c45aa832b1bca29ec3838c53177232a44d6405b88a22b6c5698de50dfe387201bc01d1462007400a8023031e153c2288b3d1bca1c1c5dc86e11b2a29d462989a700720372011c0150c42005c00e818f168a2b842b38c8d16b60dcc3084015804627cc00e8621002e0054011818f006e2bc451e854f0c42063c1188ac503f233cc30786870da214e412d84c50c8217fc12088f4806f2d3c5738a230ace118c30740238c42005c00e818f004600dc02984510a9e183c4f64053803a2baa01bc18f003a188400b801500462b344f38a2d0a9e11441d6870717721c243408231006e1d6a011cacb08a22d142b3860f13f10056227818f003a188400b80150a9e0eb43848681157a007408089ec802b2d1450a8b7f002a2b8200ecb0b003a18840c7821706222c3c04c8b14803b27b45858b0f031e00747398621002e1144011805b00a600bc0d78b5a80471144033854f0c16008c017854f08a20dac7804067937e2b845ad802b035d016e57080538a9e182c029402395a6262401383ab10fa3c0438782f505da137a00ec02313de008c00e8b6e80a701cc421401d8046188400b8b6d15b2007402d8afe8047008c0c7805300e6283c04c8a1480a7008c3108017031e00740398067170e153c2278b7915ba0434029406780ce02662a78e4080e71884191861717e20cb4651858f05162ffc13c406796fe2b845ad805b8dca2f64012401d80461884779801c80472c2c3108017031e113c02d80670a9e0eb4384870f0e0e1c6438086e1004601cc5018a0d141e178c1fb860b026e19241f1843080e70eb43848681005e0dac0384067970e2d6c5bf89bf142a2b842f1811100560a9202dc9ed031e188400b844f00ae2af410a802f10fa03a4170844f0c422c54587860b08ee256202bc18f0a9e2c52029c02f10f9008e5698add15b600944f3401d803a008c1a8818f17e208da011c351042a00740c7828c803b005c00e818f00460a2c19180530609008e45f818f002e00740298253004611dc179402380a60904227827f097223d4320812e803b063c10a83510a32165430b8bdf0c49005e5f38b17003a00d40c7801703ca382c1d140178046019c00e8057002e063c5f8805b17de063c172841908360b0c02987e9013a207a033c023003a015c0c782aa80b7063c0118bf1003a09dc02bc05700b607945e68cdb062d016e36b832680af00d424c851505722fb43a381d280a7019c0948b22803b005c0c782410332008c02b85ff002e063c5f8805b03ea00745f782fb1c7a0b9420d816505862ea402980730506159c2a882d480a72ba407a82830a9e03cc500401d80b6014c01180570bfe005c0c7824117e209dc1e0801d0232078c5e6401d831e008c5f8801704ee126402b85ff15d2007411080b7059a))) (q (q (ReplayFast.packedGroup 6 0x115c2258b7880f72bac0118c8300660e940458c4b0d8a349403d80d3028a03343d1832508ca1e8423e841b0f5214040a1826b0cb61e7458884d30f4d02960cc81d702f602941d2837f0346008c0bd80a5006637d40028b6316ca2d845a9855701a905ee0d781d3167e2ce42da829502f502960118c831532022c69280a483af008c4fe8a111412283c0458557052a274a0e9c00516c907461d280230253002454c40eb874e1c2438c812881bb0ea4384871901b902ae2ab85e7180a02ac55e40dd878e0a02001ca0d08ae27844938193017e03ac06e800309c2168c1dd82b307ad029600280a48153008c0198e19015229d208dc11b0849070e024803503ba07840e18eb0836b11ac6a94011878e004206ec3c70369029658d80a50aae2c62052ca3708ca0eb438886b1015229b2008c6e50d061a6433f86f10d0e1ae4085827d040600bc06e8011014a131c1b641cf8bea11cc20f41519cbe0542081c1030e0e2ee405f83c703a21cd400081ce83a3040c3838bb90e121a5c05f83c708721cd400581cf97a62ba20e2ccfb1bbd06ce035897282032ee4080405380a601520d6c18d1469069e2f2858c8047055c011899482ef073c0bb4197815e05d42df81788047008c1cd83a5031e2c5464d8a3482ef00a4257408f8236023a0b9c5ff0ae614720aac123042a17fc73e8c37061e329a083c215037617dc2bb81b31b9103c60c7821504e1038e2b98d130bea005a06cc245052e033c0bb40c582ee0912011c02315d502ce76c80011e01008e0118994815304b40aa4083841202ca02ec091026a03643528d9480b304d4200844b0a8a01a46da88d71c6a1c1a011c05902ae0e6c01180f100ba2c3451a808300522a640628cbb025a04ac535811b035a2c4a041cd5f1625017651a83f11629008e0118059874a063a011c18d004628d44f68027034d008e58a802301e22c344f68a35074a05cc27c80270072038c02e82d11cd2048c0cb8ca100b2005c29f83ab1ce237dc38382a317721dac0418233046a02a410586b30d7d01760b980e3074a066402c805d192203a461d8ca1002e14fc5888afb162e0bb417a810680b3009c02c8ac6833300140cc41bf9dee172a0cbc027187634dc2a581d082e728d40cb83ab0e0e2ee40138d3703ea0e946fb81c50ed608ac0df835102e609cc2398582837f065c1de8d36832f1514287402381e22c5458689ed037e28d42b983a503a6075c01181970bea344c55e41d78ae639a455e821103be33046898bef1df61d3a0e9c0390ae60e940c081d300462c5c2fa84731cbe29ac4258b0e83a739a41b5872c837f28d44f681bf09822c4c0138ea71c921c1c765870a837f10dc58941bd98660ec202cc54b00b106ee24b82e10bee0c2a0d7c3a50a7e156c02a415997720562055c2050155056609981af02b106c677b81bc835f149c04340e78412039a0d6c217184e03820d3c763153103c6078899482b30fdc75140f1831a358451a40e387ce2c4202ec6810e1235d45884043808609a4071805c8133112c078406b81322efa004c00915d5005609a80911b2a1a94686400980120e6c0ac4009801200545858057800a1334584401580d6320c4f68b0b00d600540b2853f031e12441b98a3502b6308a00eced1068e1082004c06b190627b40ac839b146a00540ac806b16160e641b9853f0012069c1bd856f162a2af458b8057003a2c3c7348afa834f2c5455e8b931621002600a815900d6320c5858399162605f42c48621190614fc28380711e020e5c33f8bb90d0e1d0c39e819f069e3adc3a58d27085e00220cfc44b170d066e031801f1cb901ae586819b033e1aec1cf8b0b07420e6c0358b14833f063c1e4824106e61f641e38b0c83372c344f68015161614fc0cd405788a2015a0b5c201013201c20b2c18f0b150266343816b0cfd00560cf8165031e026400a839f035a11ac576824d034d06b604c819f031e381c1e48aed049a207a0d3c24106e6118c479419f8132067c2b38165002a0e7c0c78036834307f4016810b1c49067e0b28099002a0e7c0c7824114722c9411885510fbd061e1188c9682cb2bac585809902ca061c2b38c830c4228d41cf8b9b08ee067c08f8c4a833f18841a0849f12ad03f652480fd144d061e2b3808102ae0e6401bc373006d05965758b1313da2c2c04c8201005a3b0a02bc0570759041e23185bd0c9e041a07bc10d0bbe3274236868507163b5204cc0f7072e2c2c04c8c8318a6001454085ed16c1026658b8aeb01ee0e5c585800514122c2c0028099031e03dc1cf8165149a00140ce8dbd046230a40fa81fd03f22d4c2fb8dcb157d0596002818f06fe061c5268165033b00145b441878aa615945cc409981322c2c07b8397030d066e22b8de681332c2c0cd8a13000a2d9c0168099076634da0cdc9ed00fe2c2a0ccc39716110546331866705960abc0df40b78bce0d941fd86570db21bcc38b80b681ef063c0a88c8316162c341e48aeb162a154c73640d588ae0352035cb0914d62c3c03580f705f2147a0a8c9ed161605440c6c39b02af0014584415180aa06340a88af908e617d472f8b3f15ca2fdc53a4151961e2c2c02a818f031a05442a9819882a32e5423985f51942397c091815102ad06662258db50c1e1c24340819719be32820cbc01715c5063658782391619059611888ee82af) (ReplayFast.packedGroup 6 0x2c34029855315d601840068053003a119455e802f00ee01c410a817280e30dac60640618086014c2a98aea80a701c40298061074a063c0458b4480e3014c030807100f6014c030801d01020e94006818f00462dfc50a8ae10312307c0198a8d0e1e12ec3688b5b06e6318a03dc07f00f6022e029801d074a063c05e8ae080ff014c030807080f70074030805300e2020400683a5031e008c50a8ae106e61194019892d01822d6a038c3a5031e2d12029c07100a601ea038c05313da0074011803300c200342328b0d0312307c53584bb0205014e0298061003a052c04083a5001a063c011807100fe022c1cb80a5006624b4232824106e602ac1b0833d08fa239a055c3a5001a063c2b78036814b27f40978a0e8117022c2328081074a00340c78023012200cc49683b10e1e1b441b98afb18c62baa04cc7070e222ee43588d27015102460a589fd037a0644507408b88ca02041d2818f04820dcc4f6814b001a008c1d28033125a30840b28361067a23a203fc005001a008c5048b39006624b4232823101822d4a038c061003a279c5668c45001a008c019892d15a60fd400e40618086014e1a1801c8087010c011401d95320e94011800900a60184045800d1de600140c78abd003a01c45b48b7f16b60dec372811100ca1a0c05d83c704fa12b2038c01d0a7e153c58b802f074a008c00481eb001a3bcc0028ee31a9a08ac0fa8071161a2c2457d867f0d060dec0888bb90d3201945e580bb04c1007601783a5004600240068ef3000a01b40c7807f16d22d6c00e837b0dca0fb454680650d06024405d827d1d1501fe29f854f162e00341d2802300123bcc1ad85f508e6093c331807f15f502561ad80951a99022e1d2818f00ee2c5203fc755053101de2a58b1080c3014c030800d074a008c00485731de62af40178005004634dc409820306f62d4a030c11900a601dc03083a5019a01fc23b808b005e3c0443e81f501d20e9423b80cd00460024006818f02620d440dd8179106622ec3048b1681170e940c78add158e2b8c30580b9180e20ca03fc0cd00fe00bc55e407f874a008c004835b001a063c43e80e9020e04c2030c08b005e01fc04c887d01d23c040fa83a500460024006818f00c22c5c1a885ff037639f415780a2813300bc1d28023001200342208155098a080c69b407f801a0e94011800900fe112c587408b801a0e940118009031e2b74563844b1b6a1c3c383870b0e021b8437e807f15c6182c2de8d950c92193453485dd0666045c72f8427078a39347358847017610ec0b7407f8aee03d203bc05300ee01ee03d8de7161901ee22b8b0c80ef014c0068e6900c32af41b5890680b30e94011800506fe387c02ac81516ca16f45b540539532008c1d2800900871b8c006cb13001a01fc0118053001a0e94021808b00122a842328399038a2d12021c0431469014e0218005004613dc52640438086015403040438046003402183a500120d0c55040438086055c0298ed30045014e029805586860032029c04302ae00340298b151532008c02481dd03c2324c063823b038630b464386d50a7e1da2029c1991532003472487090d021d840fa80230086055c0248c93018e003429081dd006a020403683a5161e0ef422580590472399409f8bc714d62c342c180e9126e17e46eb8e7d03620efc3744043874a008c021800902ae00345508acd1bc200bc1cc8b3b08ca3c02021c157001a066402a807700f6014c0028add0086114c2a280b280f701ec6bb86810e121a1c39e802f073202047618099014a377c58a40a58046112c0668b89155a00742be814881333b0c606802306f60e641d284410896033416e819f17122ab42a28eb70afa0d6c2e08065183608fa03dc00515ba010c2a2809880ef00340cc805500ee00bc6bb86810e121bbc32a8b8280ef2b74563844b024d0156006806d07d5014e71d8d76801b00340d6404395ae0e64570400d808602040cc800d035e00140298133075e1c1c5dc808703b60dca029c00d03a1010e0cc8b0e801b27b40068005004600cc1818b08803b0dec03280c703d6045c0cd801d09ba12cc068403f96aa3124583400d833200fc4f6800d161e0e9401182470012122c0308da10e121c645e78b0c801b00347088b0f00c22bec2af83af0e221ac40a6400d874a008c12380090abe010c245800d00a60e842c3400d874a008c12380090086122c23c8055161e2c446d087090d6a003202ac0d3074a008c1238009064a20aa021c02300660e9412380090abe01dc6658c4b07420494021858700aa0cfc4004077961e157c6da87090d6a0184588800d8abe28d476c800d000203ec55e406180460e941238128807f066405289ed15d601ec0118049074a022c03b848b08f21db43b7803f197e083c64980e90f9a02ec1d487090e221c6435880ab01aa0184281852e80c321ec27f806081ab008c0458aad14a62ed4543873301ba2c02055ca5116f23424555403f874a11e4011848b0116034c41586d3064a21a406d81330f42051405587330aae156c01f8b5881570eb438487070d2e2ee44ae8d0480ef008c045807b006601246fa80ab197e083c03b8c9301d2059c6f5853f07561c1c06a845707561c2438c80eb01fa08f458040d594a22de43a98a8481572c442ab80cd004600cc6fa83a70e122c340558afa819b)) (q (ReplayFast.packedGroup 6 0xd446f981b500f20164238838f1d9e12445b283df17e22e3c4a98b8280f30d4408e8521001a11c41c78ecf1ace05d424885fd1c72128c1e58599096e35f41da846e80df014c55e8403000a01bc03c8aaf002e0e441c78aa30406042c0178aad09d22aa203cc00d022e11c42bc8ecf1ace13742fd80a7079501be201800500f22abc551806f156101e629080ab00f20162055c11708e23b3c6b385b307960efc4f5826710ea125c1ad85811e0a3884332407980f601dc037c10b02b9014e55e8403000a02d4055806f14c603cc0298017072201e2037c2150bfe0d440918e7d061632d4167816f01922fac77c401580c2015c00a806e8157100c00280a900b22e2c5448207015502d655e8403000a02d4531801707220e3c55180f900f102d6290800d08e20e3c05a83910af202fc05c8b6515120ad45c140b98af202e405e8b00817f17d41ad81cf17d2333c33382790b6e06fa05ec691160e15242de844d12a902e6079802f040602e454384e9150102e658482b5161d02d605480b397162d641028a8901571c541c88b82815303cc0ae8b12814f16644f584a11cb502961c9818e813f00ac575404d8a662b32015c02b0072071c026409b81222ba204ccbf51611024e5668bf5157d00de1888036811727f45098a0f0116285a047ce6103ba00d41be857f053e2fcc023808d98e60aec0a94087800a2c32022c559136d00662bf8c4b06fa07ac0af83b8800b001400c804500a70e3c00b404593ba01145148053002e0e446258d2501d2298c5548aa10c1a2ab203cc0791551014e5508533130101164ee80170722148404380530afe00cc0f58045053d021e1c8837d00a501e60778aac80a72aa45568da5130101160318047008a099200cc0050a42014c0438121001a11c403c8d2d071e0e446598019011a15c46af8ca1191a04142108ecf0b66145460183cb0b32065c14e84bf03da13aa046ccb303ea04841c8838f1a5a02340478971148a28bc0e3809314be03b452d4093838e148452980ed0315023e0498533012608c4290812107220234659807900320e3c69684711312026404780e50236371c05a82410bae0bfc2d982890c0215ec04d89c913862c0c1e9827d11c9026e118854711e204ec4d94099936626e44bc8c1d026a0422049c391011a2baa048cb3f14ea30640778b38811b11c40908d9301360f64090835b0ba23c12043c0050006014c1c8896d071e021a045c23109e614da043c0cb141101fe1a88123186e02bc3d780cf051e09140f44001800212e203dc00115fd01de0008b7280df0004537406180022c8202cc0011645015e0008b2680ab0004560405380aa0df423883b90ae215fc1c8838f0aba320c290805703ca00d45f98c4f0036027c0d5805302460164767405387b2059c0538a1700a627f202bc4710722015c0918ecf0a4201665f88a1718c2283a02bc229142e283c0be844d11bd01560008136800b2c3454c800d13da04846968c8300aa2b1c0028a550ab226ea002c0051681015600280550a9a320c65981f50a4226541b9808c80ab2bac002cd5f071e0012029c33b140500ee01d8ac880871134406403d8002266201bc2df004715244b4401d80022c7a00bc001153500360008b0a8017284c0c389d2800b320c1c2812108e2364c75e83d8800727bc000c18d146a008c00e8003000a00041d2818f099a2c72001c00b074a008c0018247001200040c78ab28007000c005c34300c1000e011800300920e940c7800100c200745598b45171a078403d85cd172a357405c8dd316fe11ac3848707170e1a0403b4003874a063c0ce80018046007402b80810086005c1d28001031e0dcc02c80ff00a900060218017006e000c5a08a1116f6154c0008c1e8007005c00580010005002e2a5803d076100060408043074a00340c78373002e00f401187090e0e1a5c5dc8bcb010e0004005812d00a606a421c8a8480a71c4435887090d2e10e459e8e7f16a900f60a5845f1861000e2a58043002e00140a5801d030227f40488c33037a28340c98429124e1c2438580bf0c321cd434b86fd007a000a01bcb1100de01fc2a5804301020e940c7805302ca00da03fc54b0086005c011801d006a102470c846507621c4404c86b1025a02a473f8a7a80a7152c0218017029602040488c3300a501be00e800d043a27b202ccdb7002d015638487070d022ee43ac806e8087010c1a18017953201846ae800d074a008c004801d04220774038818f0c72016400b8b7b17020b7c0c14017874a020400680230012007410881dd00e2005c29f818f0c720b7c02a8049192602ec1d587090e0e1c2c34086fd00ee01fc5c1407797720e940118009003a00340c786390422077403882df00aa01240f08081002e14fc045813f06a2048c2ff81bb0456028c7638ced196a04ac54780771b1d022e006801d074a008c004821103ba01b401a8ce1004204141f68d1080ff00345c4802d1cde39ac0378a87078a042c64f8b0080ab00141d2837f00a9016600683a50046002400e821103ba01c40c78639072e016203dc023003a324c006821103ba02041d2818f0aee09d413d834b0ca101de0498ee680e315dc6a64061801a00745f389ec80a70e940c7846904820dcc3ed401d874a063c58a80530aa62bac0cc8043003a2af401780611aca19fc0ac8b0e80c3) (q (ReplayFast.packedGroup 6 0x116006805900f2052c04080011cc2013402283f700fa01fe5a98d4716b101f61048262808b2c045b18b831c122fec022407989e6052c04080011cc201340348a0f1412380c2c94077853e2f242bf8c4f008e06ac63940599626052c040808700b201ac575407594f61074547405f9682351c59c40599626052c0408001001a398404384f30062016409f820d04562eb4007806503ba3abc01a8085076a017a032ca81192e2a2202cc081029600340008e610a4201645aa8b53011e2d640328d4680b301640a58081010e00c409c8a6a80cb00c42008a6b00b302040a58087001a148402c8b0d0aba02aa018c04d161d004e22183f7078e043c018827d0a5a004c04e400f826a3324671800f195d018e0dc824480bb21fc2f3873a80b7009c18380928083010405b4059962e107457d40538b023b6c1a981d51dee0362022c4f30a820824634402f88ea160404a401f878e030c2f3810f082a1c5c38d86d90d32004c050401193ba0006006800100220134029801f13da00bc0bf8cf30cfe2ee45ea8239071e2d8a017cadb005e08c40b58b7d0ae201145bc85210aba2e042a8860b00b5014e57589ed00a601645ee82e680b305fc029cb7b17ba2b6a022c04515b501361c8800c803f2bac008c00d000227b40088391161a1484029838f003e016458789951612110c1fb802f009a362433782c109ae1bcc05d8e791b99016656e898915ae0fdc22180270582135c3378ae3025602ec23a8ca4803f0e3c2bf837d175a157477981eb00ca007c1e483b902be05b40b18dc50162328c070851507860cb4163837480a7014c1e4823913722d1c08683c701862d8c3c7878702d20e32029c57f06fa2eb42ae81eb00ca007c01683b903ea057c0b180e10b3a01d4343873d04c616445c240179bc63af2008c391161a014c0bf80111622005c1c78b08802f0f1c0868e09094e33ac37986f917121a04336801680230e3c177813100222e0c03e8b6480230f1c008826319d6053a008cb6300222c02029cb0d079201e402e807700c6014c03f8077079215242de83c7129a0a1470f805880a714fc029405d80d22b8c56e8adf08b2177c20e83f709e604341e38d5915a601743b9811514d101e623a85811d7a01e4031c06300ff2e2c0a38b8280c701fc1bc806280ff04341e3815d170a33ac5b3407995ba2b1c56f84430a82037a029c053162501de589896b171d018e14289bb12d626f202cc3c700b2090c131405993922734103854301ed015641f8e391081014e279820708d90146061835c809f0d942ef852c809b00bc0a0867f00821a1438e86830cee1bc45dc820302221dac6c18dd100a20f940278233046a0f441ea83e90956072c6ce84170cd60fe40d3402b801200f200bcc9d0a9216f40c24005934e05ac4de400180020014061809f009900162018005001a000400b8981005a260c238899100562684029838f132d014e0fc8bd50d1a1a043728075015a26b2015cdcf0d0e19fc3a18101072206ca000c0170002100c0028521001a2a642bf8471071a0e4403f802b007231f433a868100a61b944648b5280a72b5c6d28adc805726e44d989ad13120ad41e9810b04fa25e408b8df31cbe359c1ef85b305ed005e20180050002005c0948a9906fa11c42ae8391077215c4015805302463b3c21085fd0c0a11c41be81230aba3b3c60183b90ae20152029c053005a3454114861f07b203a408b809b00ea1f0c343867f04fa1b443a18bb9012e2c0a015c37d08e20ee42b8802d005501561128407052500ae566816b15bd005e0008521001a07ac1be857f071e018c1dc808d08e23a1a000c01700aa0004563899f018600ac5794001802e01540f78403000a00b4000805900ee00e4061817718fa32ec33a8681157207343728ae90f0611c4734888515c901de2018005002e0154000805900ee25fc0f7852108e201e4091888501e6269c11881c90482217a03cc4f11a2a1b9434386d1132208c42a68c4080ef26144be82310a9a11c403b8e69110a262c0798dab12ed01de238898703420ccc19d898f0bea15d40a8405980b205dc55c83e115e90166016805907c2268202cc98502d62632000c03d018600041ae405580ee005c02a805901122a7202ac077002e01542018005001a01e401c8bd70cea1a043728a990af21484238839102aa2c0405f80bc80f302244bf4077802e0154201800500ee01e454e80a708e20d440918175025630dc05d802f1976267a053c521015602ca03cc05500ee100c002807907c22a7a03cc02f08e201e40918351186e05d405d812b1976265203cc521015602a203bc403000a01641f0807680ab01e402a8a97011311c42bc8ef080f3100c002802d00aa262454b8adf08e2030c65d8dbb025631ec0918d8a80df11c40918351186e05d405780cf02560adc75f8088802f100c002801700de2a64017800900a611c403c8b4103f2029c58c8bd50d1a024c34088850b2d029e0fc802f16ca02665ea8b59043e1a32049c16b171501e604c80790246024c5a185ff1d9d024e103848f0eca1cdc59c86f11c1101e60178d1515d608c42a68bf503920d9c669406f958e024c54b8053871e002200bc05300de01e42ff8215014e005c2bc82c91ced029e10a8c9f0bfe04741a88df3010a3b3c73e87450b7603c4148828680f3034c54c811d0a42) (ReplayFast.packedGroup 6 0x1a0e5451a80a5162a00041c7800c800300341c88b09068a2a6400480810006001c290837303e626540a58081000601b4004802b000200141c7801900162c245fa8b1080172bac004c00900060a1400340098a420014001814b010201b4000800d00162652001c5210006020400384030792003a001c005009a1484001804b001a15e400486c50422136400b82df0622283c5088023142d0026002800d000e01340a58081002233d4089838f161e2c2465e8a6a8007000c002808100121b14009896c801300140a58081002234844ca4003800a000c690803c800f148404080050296021c0368001009a001c006801500120dcc028899480131484108857909b2002400b8b7b006e2e0200ac00d000e052c040808700da0004002804d16f226e40048533167d002626c8088800f00140a58081010e01b400080090032001c0098521071e00d400a821b036e006c11882410fba2c242538b1080372cf459c8471056a221453a40198aba0df42b8849903ca313c3db8bcd0a2d00562908081009a00140a5808700da00040038009002609041c780150462056c00c801d005a006a00ecb6106ce045c3c4401b97ea026200cc23100da0fb442a8a8117ea2a2200ac38f01022cf459c8ae908e20f4c0858091022e359c12083731c8621c2009c521001708442bc81dd1bd63abc13a835706920774108803500c63382004c00702960204043806d000200140268521003a002410881dd01c601c416f8057089a002c02481e1002617fc1a8812305c2028a009c00903ba0844038803500f633840858021020a0052005c0810745001e0a58081010e01b40008005009a14840308b79071e11c45b18007167e2fd42dc8b82800f11c4108857903ba09ec13a8349061a06940624005962602040a5800500da021c201800d001614841e48007001f09041b98e04800f0e3c00786c50102052c036808709e601340348007005200c41fb852b003e2d4a007c11f1b21001e27989b9135a26242f38012800b2c4c00280070016265457582310402035a002c007000a13cc0a58081001600340268069010e283c4b689fd07ee110c01c8ca90a8e022c34684750af60702003c00502960204000800b001a01340ef857f1d5e001c00784030032009c017849f00360fdc22180e71d922c1a00dcb011a722e2200cc04d1372009423a836f071a26ca007c007001a052c0408001000a077c2bf8eaf098213cc0c0800b009a003c00c8027005e006c5aa8b810a6208240ca401b8afe11c41c7803300362c1c2a1807280670204379803b1b12045c09e402f86b61c3413c81f502c10066026814b010200040c084c10afe077c757800f135a0e3c4d98c1d0de61a04041400f93722c0410481e6800f00340a58081000200140ef857f1d5e13cc005804d00d2021c507896d1406100c29585e714120ddc75e8a17093e3b12002c4f300160134002800f000e265402d8aea800f01a4507896d13fa28441fb8ca9000e0c1a007c00502960204000800b001a0134290800f0032083401782df04722e0c5c485410bbe11642de88151bf60152017c20d08ea014a00cc00f000a013400c83f70886039c57d4025938226b40128359128500662798b83129e2c02007c00509e6052c0408001001a01340348521141e28441fb84430a82003c1068019142e0b7c2ef860b0b7a19243b386db0efe2fc43c040198886100c23a8581005e1de407489271a39003e2a0804d141e110c1fb840309e6003403484931406003c50b849f0c1616f432487670db61dec3ba83b70ef9003e1fb84f308ea0d6c2c0891f0ef2343c39b87170a120bb4209400582960204005800d009a14840438031001e00642388005092216142aa80331382016c57c40338a42019a002c00b02960204043800f117a001200cc9b700b62cf2002c213005a0012007c00d071e00340188081029600040058019041a003c1c28ebd16c200cc5b5400f983a1bec34a806f001d00ee0138170806711c4021401b980a1a0410489431876270200cc00d00160e1475e80810296021c00c8b53083a2daa00cc00d0102052c04384f3001601a42908365183a1bcc36d840100ea02ac007c9b700762dea005c00f001600346298081029601b4043804d071e2e145458cbd16cd003e006800b189603a401982d718a602040a5806d010e320c026806909e6003c2ae838f0032006c1fb8443009e00fc5a983c700b900fe1fb84f300d20d9472381ff0e2e00fa00dc06916c62a1c0208b00801f02040a5800b00da021c006803305ae01341c784f3199607d462580e900d22c3c1fb844300fe179c209871f0e2e1cf472385090a822c62005c04d00b2002c50982391709002e0078059029602040008035001a0134034852109e6002c0f2855d06fa13345de801b189e011c0d58c730a7e011402f844300d6013e27984031672381c0278af880bf2cfc5c4820108d901162798403141e28244938a1704de013a005c00d071e01640078081009a002c58783f700d6017a005ca091422002c4fe400f82960204000800d0a4201140078b12808b077473080350aba0df403b400f801a016403c84f3029602040008e61080601340348045027e08ac1e483c7021a01f4007866900ca1c5c08a87731a1d01f65b18c971705))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok20196 : (runProg 6 (evenMask 217) (s20196,get4 s20196 0) p20196).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012556.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1.H3 := by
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
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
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
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z324 := (m.lowC 6 0 [7, 4, 14, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z578 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z583 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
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
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z726 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z728 := (m.upC 14 0 [15, 12, 46] (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z733 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z754 := (m.upC 14 1 [15, 12, 46] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z799 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z801 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z803 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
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
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z852 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z859 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z888 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z909 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z914 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z918 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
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
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1003 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1032 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1033 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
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
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1156 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1168 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1182 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1183 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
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
  have Z1324 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.pinC 26 0 (by decide))
  have Z1361 := (m.pinC 26 1 (by decide))
  have Z1363 := (m.upC 26 0 [27, 30] (by decide))
  have Z1377 := (m.lowC 26 0 [27, 24, 30, 18, 10, 58] (by decide))
  have Z1379 := (m.upC 26 1 [27, 30] (by decide))
  have Z1380 := (m.upC 26 1 [27, 18] (by decide))
  have Z1381 := (m.upC 26 1 [27, 10] (by decide))
  have Z1387 := (m.upC 26 1 [30, 18] (by decide))
  have Z1388 := (m.upC 26 1 [30, 10] (by decide))
  have Z1390 := (m.upC 26 1 [18, 10] (by decide))
  have Z1393 := (m.lowC 26 1 [27, 24, 30, 18, 10, 58] (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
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
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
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
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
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
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1621 := (m.upC 31 0 [29, 23, 63] (by decide))
  have Z1622 := (m.upC 31 0 [29, 15, 63] (by decide))
  have Z1626 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1885 := (m.upC 36 0 [44, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1894 := (m.upC 36 1 [38, 32] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1896 := (m.upC 36 1 [38, 52] (by decide))
  have Z1897 := (m.upC 36 1 [38, 4] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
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
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2032 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2036 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2037 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2130 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2172 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2175 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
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
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2245 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2249 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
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
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2403 := (m.lowC 46 0 [47, 44, 42, 38, 62] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2417 := (m.upC 46 1 [47, 38, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2431 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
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
  have Z2455 := (m.upC 47 0 [39, 63, 15] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2503 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2578 := (m.upC 49 1 [51, 53, 57] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2582 := (m.upC 49 1 [51, 57, 17] (by decide))
  have Z2585 := (m.upC 49 1 [53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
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
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2708 := (m.upC 52 0 [53, 60, 36] (by decide))
  have Z2714 := (m.upC 52 0 [54, 60, 36] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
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
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2810 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2831 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2854 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2861 := (m.upC 55 0 [54, 53, 63] (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2864 := (m.upC 55 0 [54, 51, 63] (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2867 := (m.upC 55 0 [54, 63, 39] (by decide))
  have Z2868 := (m.upC 55 0 [54, 63, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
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
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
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
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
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
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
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
  have Z3069 := (m.upC 59 0 [63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3174 := (m.upC 61 0 [63, 45, 29] (by decide))
  have Z3177 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3196 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3203 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3219 := (m.upC 62 0 [63, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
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
  have Z3284 := (m.upC 63 0 [55, 47, 31] (by decide))
  have Z3285 := (m.lowC 63 0 [62, 61, 59, 55, 47] (by decide))
  have Z3288 := (m.lowC 63 0 [62, 61, 55, 47, 31] (by decide))
  have Z3289 := (m.lowC 63 0 [62, 59, 55, 47, 31] (by decide))
  have Z3290 := (m.lowC 63 0 [61, 59, 55, 47, 31] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3326 := (m.conC 4 (by decide))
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
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3483 := (m.bitC 16 3 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3620 := (m.conC 11 (by decide))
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
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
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
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3888 := (m.bitC 63 1 (by decide))
  have Z3890 := (m.bitC 63 3 (by decide))
  have Z3891 := (m.bitC 63 4 (by decide))
  have Z4021 := (m.poolC true [7, 47] [4] 0 0 (by decide))
  have Z4023 := (m.poolC true [7, 47] [32] 0 0 (by decide))
  have Z4081 := (m.poolC true [11, 35] [4] 0 0 (by decide))
  have Z4155 := (m.poolC true [13, 41] [32] 0 0 (by decide))
  have Z4583 := (m.poolC true [35, 61] [32] 0 0 (by decide))
  have Z4621 := (m.poolC true [42, 47] [4] 0 0 (by decide))
  have Z4659 := (m.poolC true [47, 55] [32] 0 0 (by decide))
  have Z4667 := (m.poolC true [47, 61] [32] 0 0 (by decide))
  have Z4715 := (m.poolC true [55, 61] [32] 0 0 (by decide))
  have Z4723 := (m.poolC true [59, 61] [32] 0 0 (by decide))
  have Z4727 := (m.poolC true [59, 62] [32] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 49] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 49] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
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
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 50] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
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
  have Z4860 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 41, 49] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 42, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 47, 49] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 49, 50] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 49, 55] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 49, 59] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 50, 55] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 50, 59] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 47, 49] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z6409 := (m.poolC false [20, 33] [24] 0 0 (by decide))
  have Z6410 := (m.poolC false [20, 33] [24] 1 0 (by decide))
  have Z6411 := (m.poolC false [20, 33] [58] 0 0 (by decide))
  have Z6412 := (m.poolC false [20, 33] [58] 0 1 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 20] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 46] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 12, 53] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 20] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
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
  have Z6827 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 45, 54] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 46, 53] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 46, 54] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 46, 63] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 33] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 29] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 20, 45] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 20, 46] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 20, 63] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 46] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 54] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 46, 54] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 46, 63] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 15, 20] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 20] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [6, 20, 23] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [6, 20, 29] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [6, 20, 33] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 20, 34] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 20, 39] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 20, 45] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [6, 20, 46] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [6, 20, 53] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [6, 20, 54] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 20, 63] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 23, 33] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 23, 54] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 29, 33] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [6, 29, 51] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 45] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [6, 33, 46] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 33, 53] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 34, 53] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 45, 51] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [6, 46, 53] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [12, 17, 33] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 20, 33] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [12, 20, 34] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [12, 20, 39] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [12, 20, 45] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [12, 20, 53] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 23, 33] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 23, 45] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 29, 33] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 29, 45] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 29, 51] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 33, 39] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 33, 45] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 33, 46] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 33, 53] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 33, 54] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 33, 63] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 39, 54] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 45, 51] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 45, 63] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 20, 33] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 20, 39] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 20, 51] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 20, 53] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 29, 33] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 33, 45] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 33, 54] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 45, 53] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 20, 45] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 20, 46] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 20, 54] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 33, 46] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 46, 54] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [20, 23, 45] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [20, 23, 46] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [20, 23, 54] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [20, 23, 63] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [20, 29, 34] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [20, 29, 46] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [20, 29, 54] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [20, 29, 63] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [20, 33, 45] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [20, 33, 46] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [20, 33, 54] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [20, 33, 63] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [20, 34, 53] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [20, 34, 54] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [20, 39, 45] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [20, 39, 46] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [20, 39, 54] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [20, 39, 63] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [20, 45, 46] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [20, 45, 53] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [20, 45, 54] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [20, 46, 53] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [20, 46, 63] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [20, 51, 63] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [20, 53, 54] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 33, 46] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 33, 54] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 45, 51] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 45, 54] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 46, 54] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [29, 33, 46] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 54] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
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
  have Z7762 := (m.poolC false [33, 46, 63] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 53, 54] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 54, 63] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 45, 51] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 45, 46] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [39, 45, 54] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 45, 63] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 46, 54] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 46, 63] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [45, 46, 51] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [45, 46, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [51, 54, 63] [] 0 0 (by decide))
  intro h8 h10 h21 h34 h36 h38 h44 h72 h74 h85 h98 h103 h108
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u10 := posOk (f:=f) (i:=10) ((cell (p:=z) (x:=9) (s:=0) (by decide) (by decide)).mpr h10)
  have u21 := negOk (f:=f) (i:=21) (fun eq => h21 ((cell (p:=z) (x:=20) (s:=0) (by decide) (by decide)).mp eq))
  have u34 := negOk (f:=f) (i:=34) (fun eq => h34 ((cell (p:=z) (x:=33) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := negOk (f:=f) (i:=36) (fun eq => h36 ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u98 := negOk (f:=f) (i:=98) (fun eq => h98 ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u27 := Z1360
  have u91 := Z1361
  have u37 := Z1871
  have u101 := Z1872
  have u102 := (R u103 (R u101 Z1889 101) 103)
  have u97 := (R u103 (R u101 Z1894 101) 103)
  have u109 := (R u103 (R u101 Z1895 101) 103)
  have u117 := (R u103 (R u101 Z1896 101) 103)
  have u69 := (R u103 (R u101 Z1897 101) 103)
  have u39 := (R u103 Z1958 103)
  have u57 := Z2912
  have u121 := Z2913
  have u25 := (R (R (R (R Z6409 u21 21) u34 34) u85 85) u98 98)
  have u89 := (R (R (R (R Z6410 u21 21) u34 34) u85 85) u98 98)
  have u59 := (R (R (R (R Z6411 u21 21) u34 34) u85 85) u98 98)
  have u123 := (R (R (R (R Z6412 u21 21) u34 34) u85 85) u98 98)
  have good : Claims4 f s20196 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R (R Z4855 u8 8) u72 72),(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z1111,Z6980,Z1111,Z1111⟩,(R u37 Z2291 37),Z3206⟩,⟨⟨Z300,(R Z5148 u36 36),Z300,Z300⟩,⟨(R (R Z1354 u74 74) u89 89),(R (R Z7353 u34 34) u98 98),(R (R Z1354 u74 74) u89 89),(R (R Z1354 u74 74) u89 89)⟩,(R u57 Z2499 57),Z3373⟩,⟨⟨(R u10 Z683 10),(R Z5608 u36 36),(R u10 Z683 10),(R u10 Z683 10)⟩,⟨Z1537,(R (R Z7583 u21 21) u85 85),Z1537,Z1537⟩,Z2764,Z3665⟩,⟨⟨Z883,(R (R Z6783 u34 34) u98 98),Z883,Z883⟩,⟨(R (R Z1866 u98 98) u108 108),(R (R Z7758 u34 34) u98 98),(R (R Z1866 u98 98) u108 108),(R (R Z1866 u98 98) u108 108)⟩,Z2905,Z4727⟩⟩,⟨⟨⟨(R u65 Z31 65),(R (R Z4873 u8 8) u72 72),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R Z1142 u85 85),Z7024,(R Z1142 u85 85),(R Z1142 u85 85)⟩,(R (R Z2377 u102 102) u109 109),Z3264⟩,⟨⟨(R u10 Z481 10),Z5201,(R u10 Z481 10),(R u10 Z481 10)⟩,⟨(R u27 Z1399 27),(R (R Z7424 u34 34) u98 98),(R u27 Z1399 27),(R u27 Z1399 27)⟩,(R Z2591 u98 98),Z3445⟩,⟨⟨Z712,Z5735,Z712,Z712⟩,⟨(R u91 Z1585 91),(R (R Z7607 u21 21) u85 85),(R u91 Z1585 91),(R u91 Z1585 91)⟩,Z2806,Z3749⟩,⟨⟨Z927,(R (R Z6815 u21 21) u85 85),Z927,Z927⟩,⟨(R u103 (R u101 Z2000 101) 103),Z7810,(R u103 (R u101 Z2000 101) 103),(R u103 (R u101 Z2000 101) 103)⟩,(R u57 Z2948 57),(R (R Z4777 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u1 Z101 1),(R (R Z4899 u8 8) u72 72),(R u1 Z101 1),(R u1 Z101 1)⟩,⟨(R Z1197 u85 85),(R (R Z7105 u21 21) u85 85),(R Z1197 u85 85),(R Z1197 u85 85)⟩,Z2435,Z3280⟩,⟨⟨(R u10 Z579 10),Z5400,(R u10 Z579 10),(R u10 Z579 10)⟩,⟨(R (R Z1469 u21 21) u25 25),(R (R Z7493 u21 21) u85 85),(R (R Z1469 u21 21) u25 25),(R (R Z1469 u21 21) u25 25)⟩,Z2647,Z3536⟩,⟨⟨Z755,(R Z5776 u36 36),Z755,Z755⟩,⟨Z1630,(R (R Z7648 u34 34) u98 98),Z1630,Z1630⟩,Z2860,Z3823⟩,⟨⟨(R u91 Z982 91),(R (R Z6847 u34 34) u98 98),(R u91 Z982 91),(R u91 Z982 91)⟩,(R u121 Z2106 121),Z3089,(R (R Z4799 u8 8) u72 72)⟩⟩,⟨⟨⟨(R Z190 u72 72),(R Z5078 u36 36),(R Z190 u72 72),(R Z190 u72 72)⟩,⟨Z1229,Z7169,Z1229,Z1229⟩,Z2451,Z3312⟩,⟨⟨(R (R Z666 u69 69) u109 109),(R Z5467 u36 36),(R (R Z666 u69 69) u109 109),(R (R Z666 u69 69) u109 109)⟩,⟨Z1508,(R (R Z7529 u34 34) u98 98),Z1508,Z1508⟩,Z2685,Z3586⟩,⟨⟨Z809,Z5854,Z809,Z809⟩,⟨Z1656,(R (R Z7735 u34 34) u98 98),Z1656,Z1656⟩,Z2876,Z3881⟩,⟨⟨Z1029,(R (R Z6936 u34 34) u98 98),Z1029,Z1029⟩,(R u44 Z2224 44),Z3173,(R (R Z4826 u8 8) u72 72)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),(R (R (R Z4859 u8 8) u36 36) u72 72),(R u1 Z8 1),(R u1 Z8 1)⟩,⟨Z1115,(R (R Z6992 u34 34) u98 98),Z1115,Z1115⟩,Z2342,Z3211⟩,⟨⟨(R Z326 u39 39),(R Z5153 u36 36),(R Z326 u39 39),(R Z326 u39 39)⟩,⟨(R (R Z1358 u74 74) u89 89),(R (R Z7358 u34 34) u98 98),(R (R Z1358 u74 74) u89 89),(R (R Z1358 u74 74) u89 89)⟩,(R (R Z2537 u97 97) u117 117),Z3380⟩,⟨⟨Z687,Z5648,Z687,Z687⟩,⟨Z1545,(R (R (R (R Z7588 u21 21) u34 34) u85 85) u98 98),Z1545,Z1545⟩,(R Z2777 u38 38),Z3690⟩,⟨⟨Z904,(R (R Z6796 u34 34) u98 98),Z904,Z904⟩,⟨(R (R Z1870 u98 98) u108 108),(R (R Z7762 u34 34) u98 98),(R (R Z1870 u98 98) u108 108),(R (R Z1870 u98 98) u108 108)⟩,Z2909,(R (R Z4754 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u10 (R u1 Z37 1) 10),(R (R Z4882 u8 8) u72 72),(R u10 (R u1 Z37 1) 10),(R u10 (R u1 Z37 1) 10)⟩,⟨Z1147,(R (R Z7069 u21 21) u85 85),Z1147,Z1147⟩,Z2382,Z3268⟩,⟨⟨(R u27 Z518 27),(R Z5363 u36 36),(R u27 Z518 27),(R u27 Z518 27)⟩,⟨(R u91 Z1421 91),(R (R Z7444 u34 34) u98 98),(R u91 Z1421 91),(R u91 Z1421 91)⟩,Z2604,Z3465⟩,⟨⟨(R Z723 u74 74),Z5748,(R Z723 u74 74),(R Z723 u74 74)⟩,⟨(R u91 Z1592 91),(R (R Z7618 u21 21) u85 85),(R u91 Z1592 91),(R u91 Z1592 91)⟩,Z2813,Z3754⟩,⟨⟨Z932,Z6823,Z932,Z932⟩,⟨(R (R (R (R Z2033 u8 8) u36 36) u38 38) u39 39),Z7836,(R (R (R (R Z2033 u8 8) u36 36) u38 38) u39 39),(R (R (R (R Z2033 u8 8) u36 36) u38 38) u39 39)⟩,(R u121 Z2973 121),(R (R Z4782 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u65 Z118 65),(R (R Z4903 u8 8) u72 72),(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1202,(R (R Z7118 u34 34) u98 98),Z1202,Z1202⟩,Z2439,Z3285⟩,⟨⟨Z608,Z5408,Z608,Z608⟩,⟨(R (R Z1495 u85 85) u89 89),(R (R Z7498 u21 21) u85 85),(R (R Z1495 u85 85) u89 89),(R (R Z1495 u85 85) u89 89)⟩,Z2652,Z3545⟩,⟨⟨Z776,(R Z5784 u36 36),Z776,Z776⟩,⟨Z1640,Z7665,Z1640,Z1640⟩,Z2864,Z3835⟩,⟨⟨Z1002,Z6875,Z1002,Z1002⟩,(R (R (R Z2165 u74 74) u98 98) u108 108),(R (R Z3101 u108 108) u123 123),(R (R (R Z4803 u8 8) u36 36) u72 72)⟩⟩,⟨⟨⟨(R u37 (R u1 Z207 1) 37),Z5089,(R u37 (R u1 Z207 1) 37),(R u37 (R u1 Z207 1) 37)⟩,⟨Z1238,(R (R Z7310 u34 34) u98 98),Z1238,Z1238⟩,Z2464,Z3317⟩,⟨⟨Z671,Z5538,Z671,Z671⟩,⟨Z1512,(R (R Z7567 u21 21) u85 85),Z1512,Z1512⟩,Z2690,Z3613⟩,⟨⟨Z816,Z5870,Z816,Z816⟩,⟨(R (R Z1786 u36 36) u39 39),(R (R Z7739 u34 34) u98 98),(R (R Z1786 u36 36) u39 39),(R (R Z1786 u36 36) u39 39)⟩,Z2886,Z3890⟩,⟨⟨Z1033,Z6953,Z1033,Z1033⟩,(R u44 Z2230 44),Z3180,(R (R Z4834 u8 8) u72 72)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R (R (R Z4863 u8 8) u36 36) u72 72),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z1134,(R (R Z6997 u34 34) u98 98),Z1134,Z1134⟩,(R Z2351 u38 38),Z3245⟩,⟨⟨(R u10 (R u1 Z411 1) 10),Z5165,(R u10 (R u1 Z411 1) 10),(R u10 (R u1 Z411 1) 10)⟩,⟨(R u91 Z1380 91),Z7375,(R u91 Z1380 91),(R u91 Z1380 91)⟩,Z2568,Z3386⟩,⟨⟨Z691,Z5677,Z691,Z691⟩,⟨(R u27 Z1560 27),(R (R (R (R Z7593 u21 21) u34 34) u85 85) u98 98),(R u27 Z1560 27),(R u27 Z1560 27)⟩,Z2792,Z3696⟩,⟨⟨Z909,(R (R Z6806 u21 21) u85 85),Z909,Z909⟩,⟨(R u103 (R u101 Z1986 101) 103),(R (R Z7766 u34 34) u98 98),(R u103 (R u101 Z1986 101) 103),(R u103 (R u101 Z1986 101) 103)⟩,(R u121 Z2932 121),(R (R Z4761 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u10 (R u1 Z43 1) 10),(R (R Z4887 u8 8) u72 72),(R u10 (R u1 Z43 1) 10),(R u10 (R u1 Z43 1) 10)⟩,⟨Z1158,(R (R Z7095 u21 21) u85 85),Z1158,Z1158⟩,(R Z2403 u39 39),Z3272⟩,⟨⟨(R u91 Z548 91),(R Z5377 u36 36),(R u91 Z548 91),(R u91 Z548 91)⟩,⟨(R u91 Z1425 91),(R (R Z7450 u34 34) u98 98),(R u91 Z1425 91),(R u91 Z1425 91)⟩,Z2623,Z3475⟩,⟨⟨Z729,(R Z5755 u36 36),Z729,Z729⟩,⟨Z1603,(R (R Z7626 u21 21) u85 85),Z1603,Z1603⟩,Z2821,Z3789⟩,⟨⟨(R u27 Z945 27),Z6835,(R u27 Z945 27),(R u27 Z945 27)⟩,(R (R (R Z2037 u8 8) u36 36) u38 38),(R u121 Z2977 121),(R (R (R Z4789 u8 8) u36 36) u72 72)⟩⟩,⟨⟨⟨(R (R Z164 u8 8) u36 36),(R Z4981 u36 36),(R (R Z164 u8 8) u36 36),(R (R Z164 u8 8) u36 36)⟩,⟨Z1210,(R (R Z7131 u34 34) u98 98),Z1210,Z1210⟩,Z2443,Z3291⟩,⟨⟨(R Z616 u108 108),Z5432,(R Z616 u108 108),(R Z616 u108 108)⟩,⟨Z1500,Z7510,Z1500,Z1500⟩,Z2660,Z3550⟩,⟨⟨Z784,Z5819,Z784,Z784⟩,⟨Z1646,Z7683,Z1646,Z1646⟩,Z2868,Z3861⟩,⟨⟨Z1011,Z6882,Z1011,Z1011⟩,(R u44 Z2172 44),(R u57 Z3112 57),(R (R Z4810 u8 8) u72 72)⟩⟩,⟨⟨⟨(R (R Z270 u8 8) u38 38),Z5107,(R (R Z270 u8 8) u38 38),(R (R Z270 u8 8) u38 38)⟩,⟨(R Z1248 u72 72),(R (R Z7326 u21 21) u85 85),(R Z1248 u72 72),(R Z1248 u72 72)⟩,Z2476,Z3341⟩,⟨⟨Z675,Z5562,Z675,Z675⟩,⟨Z1517,(R (R Z7573 u21 21) u85 85),Z1517,Z1517⟩,Z2699,Z3642⟩,⟨⟨(R Z825 u72 72),(R (R Z6738 u34 34) u98 98),(R Z825 u72 72),(R Z825 u72 72)⟩,⟨Z1799,(R (R Z7744 u34 34) u98 98),Z1799,Z1799⟩,Z2897,(R Z4081 u36 36)⟩,⟨⟨Z1040,(R (R Z6965 u21 21) u85 85),Z1040,Z1040⟩,(R u44 Z2242 44),Z3193,(R (R Z4840 u8 8) u72 72)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R (R Z4867 u8 8) u36 36) u72 72),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1138,Z7010,Z1138,Z1138⟩,Z2367,(R Z3259 u123 123)⟩,⟨⟨(R u10 Z472 10),Z5187,(R u10 Z472 10),(R u10 Z472 10)⟩,⟨(R u91 Z1390 91),(R (R (R (R Z7413 u21 21) u34 34) u85 85) u98 98),(R u91 Z1390 91),(R u91 Z1390 91)⟩,Z2580,Z3415⟩,⟨⟨Z705,(R Z5710 u36 36),Z705,Z705⟩,⟨(R u27 Z1571 27),(R (R Z7601 u21 21) u85 85),(R u27 Z1571 27),(R u27 Z1571 27)⟩,(R Z2801 u117 117),Z3743⟩,⟨⟨Z922,(R (R Z6810 u21 21) u85 85),Z922,Z922⟩,⟨(R u103 (R u101 Z1996 101) 103),Z7792,(R u103 (R u101 Z1996 101) 103),(R u103 (R u101 Z1996 101) 103)⟩,(R u121 Z2942 121),(R (R Z4766 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u1 Z89 1),(R (R Z4891 u8 8) u72 72),(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z1180,(R (R Z7099 u21 21) u85 85),Z1180,Z1180⟩,(R u103 Z2417 103),Z3276⟩,⟨⟨Z560,Z5383,Z560,Z560⟩,⟨(R u91 Z1429 91),(R (R Z7489 u21 21) u85 85),(R u91 Z1429 91),(R u91 Z1429 91)⟩,(R Z2642 u123 123),Z3495⟩,⟨⟨Z751,(R Z5765 u36 36),Z751,Z751⟩,⟨Z1620,(R (R Z7643 u34 34) u98 98),Z1620,Z1620⟩,(R Z2831 u39 39),Z3811⟩,⟨⟨(R u91 Z973 91),(R (R Z6843 u34 34) u98 98),(R u91 Z973 91),(R u91 Z973 91)⟩,(R (R Z2063 u72 72) u102 102),(R u121 Z2981 121),(R (R Z4795 u8 8) u72 72)⟩⟩,⟨⟨⟨Z182,(R Z5017 u36 36),Z182,Z182⟩,⟨(R Z1224 u8 8),(R (R Z7135 u34 34) u98 98),(R Z1224 u8 8),(R Z1224 u8 8)⟩,(R u44 Z2447 44),Z3304⟩,⟨⟨Z640,Z5462,Z640,Z640⟩,⟨Z1504,(R (R Z7523 u34 34) u98 98),Z1504,Z1504⟩,(R Z2672 u36 36),Z3574⟩,⟨⟨(R Z803 u8 8),Z5849,(R Z803 u8 8),(R Z803 u8 8)⟩,⟨Z1651,(R (R Z7693 u34 34) u98 98),Z1651,Z1651⟩,Z2872,Z3874⟩,⟨⟨Z1019,Z6926,Z1019,Z1019⟩,(R (R Z2217 u108 108) u123 123),(R u121 Z3144 121),(R (R Z4817 u8 8) u72 72)⟩⟩,⟨⟨⟨(R (R (R Z295 u69 69) u72 72) u102 102),Z5119,(R (R (R Z295 u69 69) u72 72) u102 102),(R (R (R Z295 u69 69) u72 72) u102 102)⟩,⟨(R Z1252 u72 72),Z7337,(R Z1252 u72 72),(R Z1252 u72 72)⟩,(R Z2483 u108 108),Z3355⟩,⟨⟨Z679,Z5594,Z679,Z679⟩,⟨Z1527,(R (R Z7577 u21 21) u85 85),Z1527,Z1527⟩,Z2753,Z3649⟩,⟨⟨(R Z829 u72 72),(R (R Z6769 u34 34) u98 98),(R Z829 u72 72),(R Z829 u72 72)⟩,⟨Z1851,(R (R Z7754 u34 34) u98 98),Z1851,Z1851⟩,Z2901,Z4659⟩,⟨⟨Z1107,(R (R Z6969 u21 21) u85 85),Z1107,Z1107⟩,(R u37 Z2284 37),Z3200,(R (R Z4846 u8 8) u72 72)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R (R Z4856 u8 8) u72 72),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z1112,(R (R Z6982 u34 34) u98 98),Z1112,Z1112⟩,Z2329,Z3207⟩,⟨⟨(R (R Z322 u8 8) u39 39),(R Z5149 u36 36),(R (R Z322 u8 8) u39 39),(R (R Z322 u8 8) u39 39)⟩,⟨(R Z1355 u89 89),(R (R Z7354 u34 34) u98 98),(R Z1355 u89 89),(R Z1355 u89 89)⟩,(R u57 Z2503 57),Z3375⟩,⟨⟨(R u10 Z684 10),(R Z5610 u36 36),(R u10 Z684 10),(R u10 Z684 10)⟩,⟨Z1538,(R (R Z7585 u21 21) u85 85),Z1538,Z1538⟩,Z2768,Z3666⟩,⟨⟨Z888,(R (R Z6793 u21 21) u85 85),Z888,Z888⟩,⟨(R Z1867 u98 98),(R (R Z7759 u34 34) u98 98),(R Z1867 u98 98),(R Z1867 u98 98)⟩,Z2906,(R (R Z4735 u8 8) u72 72)⟩⟩,⟨⟨⟨(R (R (R u65 Z34 65) u69 69) u97 97),(R (R Z4874 u8 8) u72 72),(R (R (R u65 Z34 65) u69 69) u97 97),(R (R (R u65 Z34 65) u69 69) u97 97)⟩,⟨(R Z1143 u85 85),Z7029,(R Z1143 u85 85),(R Z1143 u85 85)⟩,(R Z2378 u109 109),Z3265⟩,⟨⟨(R u10 Z482 10),Z5282,(R u10 Z482 10),(R u10 Z482 10)⟩,⟨(R u27 Z1402 27),(R (R Z7434 u34 34) u98 98),(R u27 Z1402 27),(R u27 Z1402 27)⟩,(R Z2593 u98 98),Z3446⟩,⟨⟨Z713,Z5736,Z713,Z713⟩,⟨(R u91 Z1586 91),(R (R Z7608 u21 21) u85 85),(R u91 Z1586 91),(R u91 Z1586 91)⟩,Z2807,Z3750⟩,⟨⟨Z929,(R (R Z6816 u21 21) u85 85),Z929,Z929⟩,⟨(R u103 Z2009 103),Z7811,(R u103 Z2009 103),(R u103 Z2009 103)⟩,(R u57 Z2950 57),(R (R Z4778 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u65 Z115 65),(R (R Z4900 u8 8) u72 72),(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R Z1198 u85 85),(R (R Z7106 u21 21) u85 85),(R Z1198 u85 85),(R Z1198 u85 85)⟩,(R u44 Z2436 44),Z3281⟩,⟨⟨(R u44 (R u10 Z580 10) 44),Z5403,(R u44 (R u10 Z580 10) 44),(R u44 (R u10 Z580 10) 44)⟩,⟨(R Z1470 u25 25),(R (R Z7495 u21 21) u85 85),(R Z1470 u25 25),(R Z1470 u25 25)⟩,Z2648,Z3539⟩,⟨⟨Z758,(R Z5779 u36 36),Z758,Z758⟩,⟨Z1631,(R (R Z7649 u34 34) u98 98),Z1631,Z1631⟩,Z2861,Z3824⟩,⟨⟨Z985,Z6853,Z985,Z985⟩,(R (R Z2112 u97 97) u109 109),Z3096,(R (R Z4800 u8 8) u72 72)⟩⟩,⟨⟨⟨(R Z192 u72 72),Z5083,(R Z192 u72 72),(R Z192 u72 72)⟩,⟨Z1231,(R (R Z7294 u21 21) u85 85),Z1231,Z1231⟩,(R u44 Z2452 44),Z3314⟩,⟨⟨(R (R Z668 u69 69) u109 109),(R Z5470 u36 36),(R (R Z668 u69 69) u109 109),(R (R Z668 u69 69) u109 109)⟩,⟨Z1509,(R (R Z7530 u34 34) u98 98),Z1509,Z1509⟩,Z2687,Z3589⟩,⟨⟨Z810,Z5857,Z810,Z810⟩,⟨Z1658,(R (R Z7736 u34 34) u98 98),Z1658,Z1658⟩,Z2877,Z3883⟩,⟨⟨Z1030,Z6940,Z1030,Z1030⟩,(R u44 Z2226 44),Z3174,(R (R Z4827 u8 8) u72 72)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),(R (R (R Z4860 u8 8) u36 36) u72 72),(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R Z1117 u21 21),(R (R Z6993 u34 34) u98 98),(R Z1117 u21 21),(R Z1117 u21 21)⟩,Z2345,Z3219⟩,⟨⟨(R u103 Z346 103),(R Z5154 u36 36),(R u103 Z346 103),(R u103 Z346 103)⟩,⟨(R u27 Z1363 27),(R (R Z7359 u34 34) u98 98),(R u27 Z1363 27),(R u27 Z1363 27)⟩,Z2541,Z3382⟩,⟨⟨(R u10 Z688 10),Z5659,(R u10 Z688 10),(R u10 Z688 10)⟩,⟨Z1550,(R (R (R (R Z7589 u21 21) u34 34) u85 85) u98 98),Z1550,Z1550⟩,(R Z2778 u38 38),Z3691⟩,⟨⟨Z905,Z6801,Z905,Z905⟩,⟨(R u37 Z1885 37),(R (R Z7763 u34 34) u98 98),(R u37 Z1885 37),(R u37 Z1885 37)⟩,Z2910,(R (R Z4757 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u1 Z38 1),(R (R Z4883 u8 8) u72 72),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1148,(R (R Z7072 u34 34) u98 98),Z1148,Z1148⟩,Z2383,Z3269⟩,⟨⟨(R u27 Z522 27),(R Z5373 u36 36),(R u27 Z522 27),(R u27 Z522 27)⟩,⟨(R u91 Z1422 91),(R (R Z7447 u34 34) u98 98),(R u91 Z1422 91),(R u91 Z1422 91)⟩,Z2606,Z3469⟩,⟨⟨Z724,Z5750,Z724,Z724⟩,⟨(R u91 Z1596 91),(R (R Z7620 u21 21) u85 85),(R u91 Z1596 91),(R u91 Z1596 91)⟩,Z2815,Z3756⟩,⟨⟨Z933,Z6827,Z933,Z933⟩,⟨(R (R (R (R Z2034 u8 8) u36 36) u38 38) u39 39),Z7851,(R (R (R (R Z2034 u8 8) u36 36) u38 38) u39 39),(R (R (R (R Z2034 u8 8) u36 36) u38 38) u39 39)⟩,(R u121 Z2974 121),(R (R Z4784 u8 8) u72 72)⟩⟩,⟨⟨⟨Z141,(R Z4911 u36 36),Z141,Z141⟩,⟨Z1205,Z7124,Z1205,Z1205⟩,(R u44 Z2440 44),Z3288⟩,⟨⟨(R (R Z613 u74 74) u108 108),Z5409,(R (R Z613 u74 74) u108 108),(R (R Z613 u74 74) u108 108)⟩,⟨(R Z1496 u89 89),(R (R Z7499 u21 21) u85 85),(R Z1496 u89 89),(R Z1496 u89 89)⟩,Z2654,Z3546⟩,⟨⟨Z777,Z5798,Z777,Z777⟩,⟨Z1641,Z7674,Z1641,Z1641⟩,Z2865,Z3854⟩,⟨⟨Z1003,Z6876,Z1003,Z1003⟩,(R (R (R Z2167 u74 74) u98 98) u108 108),(R (R Z3102 u108 108) u123 123),(R (R Z4804 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u37 (R u1 Z212 1) 37),Z5090,(R u37 (R u1 Z212 1) 37),(R u37 (R u1 Z212 1) 37)⟩,⟨Z1240,(R (R (R (R Z7322 u21 21) u34 34) u85 85) u98 98),Z1240,Z1240⟩,Z2465,Z3319⟩,⟨⟨(R u10 Z672 10),Z5540,(R u10 Z672 10),(R u10 Z672 10)⟩,⟨Z1513,(R (R (R (R Z7568 u21 21) u34 34) u85 85) u98 98),Z1513,Z1513⟩,Z2695,Z3614⟩,⟨⟨Z819,Z5871,Z819,Z819⟩,⟨(R (R Z1787 u36 36) u39 39),(R (R Z7740 u34 34) u98 98),(R (R Z1787 u36 36) u39 39),(R (R Z1787 u36 36) u39 39)⟩,Z2887,Z3891⟩,⟨⟨Z1034,(R (R Z6959 u21 21) u85 85),Z1034,Z1034⟩,(R u44 Z2233 44),Z3181,(R (R Z4836 u8 8) u72 72)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R (R (R Z4864 u8 8) u36 36) u72 72),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z1135,(R (R Z6998 u34 34) u98 98),Z1135,Z1135⟩,(R Z2353 u38 38),Z3246⟩,⟨⟨(R u65 Z443 65),Z5175,(R u65 Z443 65),(R u65 Z443 65)⟩,⟨(R u91 Z1381 91),Z7384,(R u91 Z1381 91),(R u91 Z1381 91)⟩,Z2571,Z3388⟩,⟨⟨Z699,Z5703,Z699,Z699⟩,⟨(R u27 Z1565 27),(R (R (R (R Z7594 u21 21) u34 34) u85 85) u98 98),(R u27 Z1565 27),(R u27 Z1565 27)⟩,Z2794,Z3724⟩,⟨⟨Z914,(R (R Z6807 u21 21) u85 85),Z914,Z914⟩,⟨(R u103 (R u101 Z1987 101) 103),(R (R Z7767 u34 34) u98 98),(R u103 (R u101 Z1987 101) 103),(R u103 (R u101 Z1987 101) 103)⟩,(R u121 Z2933 121),(R (R Z4762 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u65 Z62 65),(R (R Z4888 u8 8) u72 72),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1167,(R (R Z7096 u21 21) u85 85),Z1167,Z1167⟩,(R Z2404 u39 39),Z3273⟩,⟨⟨(R u91 Z554 91),(R Z5378 u36 36),(R u91 Z554 91),(R u91 Z554 91)⟩,⟨(R u91 Z1426 91),(R (R Z7451 u34 34) u98 98),(R u91 Z1426 91),(R u91 Z1426 91)⟩,Z2630,Z3483⟩,⟨⟨Z733,(R Z5757 u36 36),Z733,Z733⟩,⟨Z1606,(R (R Z7629 u21 21) u85 85),Z1606,Z1606⟩,Z2824,Z3792⟩,⟨⟨(R u27 Z954 27),(R (R Z6839 u34 34) u98 98),(R u27 Z954 27),(R u27 Z954 27)⟩,(R u103 Z2042 103),(R u121 Z2978 121),(R (R Z4792 u8 8) u72 72)⟩⟩,⟨⟨⟨(R Z165 u36 36),(R Z5002 u36 36),(R Z165 u36 36),(R Z165 u36 36)⟩,⟨Z1212,(R (R Z7132 u34 34) u98 98),Z1212,Z1212⟩,Z2444,Z3294⟩,⟨⟨(R (R Z617 u74 74) u108 108),Z5441,(R (R Z617 u74 74) u108 108),(R (R Z617 u74 74) u108 108)⟩,⟨Z1501,(R (R Z7512 u34 34) u98 98),Z1501,Z1501⟩,Z2662,Z3564⟩,⟨⟨Z790,Z5822,Z790,Z790⟩,⟨Z1647,(R (R Z7688 u34 34) u98 98),Z1647,Z1647⟩,Z2869,Z3866⟩,⟨⟨Z1014,(R (R Z6891 u34 34) u98 98),Z1014,Z1014⟩,(R u44 Z2175 44),(R u57 Z3118 57),(R (R Z4811 u8 8) u72 72)⟩⟩,⟨⟨⟨(R (R Z271 u8 8) u38 38),Z5115,(R (R Z271 u8 8) u38 38),(R (R Z271 u8 8) u38 38)⟩,⟨Z1249,(R (R Z7329 u21 21) u85 85),Z1249,Z1249⟩,Z2477,Z3351⟩,⟨⟨(R u10 Z676 10),Z5568,(R u10 Z676 10),(R u10 Z676 10)⟩,⟨Z1518,(R (R Z7574 u21 21) u85 85),Z1518,Z1518⟩,(R u37 Z2703 37),Z3644⟩,⟨⟨Z826,Z6743,Z826,Z826⟩,⟨(R u103 Z1808 103),(R (R Z7745 u34 34) u98 98),(R u103 Z1808 103),(R u103 Z1808 103)⟩,Z2898,Z4155⟩,⟨⟨Z1041,(R (R Z6966 u21 21) u85 85),Z1041,Z1041⟩,(R u44 (R Z2245 u36 36) 44),Z3196,(R (R Z4842 u8 8) u72 72)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R Z4869 u8 8) u72 72),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1139,Z7014,Z1139,Z1139⟩,Z2371,(R Z3260 u123 123)⟩,⟨⟨(R u10 Z475 10),Z5188,(R u10 Z475 10),(R u10 Z475 10)⟩,⟨(R (R u91 (R Z1393 u89 89) 91) u123 123),(R (R Z7415 u21 21) u85 85),(R (R u91 (R Z1393 u89 89) 91) u123 123),(R (R u91 (R Z1393 u89 89) 91) u123 123)⟩,Z2582,Z3420⟩,⟨⟨Z706,(R Z5713 u36 36),Z706,Z706⟩,⟨(R u27 Z1572 27),(R (R Z7602 u21 21) u85 85),(R u27 Z1572 27),(R u27 Z1572 27)⟩,(R (R Z2802 u102 102) u117 117),Z3745⟩,⟨⟨Z924,(R (R Z6812 u21 21) u85 85),Z924,Z924⟩,⟨(R u103 (R u101 Z1997 101) 103),Z7803,(R u103 (R u101 Z1997 101) 103),(R u103 (R u101 Z1997 101) 103)⟩,(R (R u121 (R Z2945 u89 89) 121) u123 123),(R (R Z4767 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u1 Z92 1),(R (R Z4894 u8 8) u72 72),(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z1181,(R (R Z7101 u21 21) u85 85),Z1181,Z1181⟩,Z2418,Z3277⟩,⟨⟨Z565,Z5387,Z565,Z565⟩,⟨(R u91 Z1430 91),(R (R Z7490 u21 21) u85 85),(R u91 Z1430 91),(R u91 Z1430 91)⟩,(R Z2644 u123 123),Z3508⟩,⟨⟨Z752,(R Z5771 u36 36),Z752,Z752⟩,⟨Z1621,(R (R Z7644 u34 34) u98 98),Z1621,Z1621⟩,(R u103 Z2849 103),Z3814⟩,⟨⟨(R u91 Z977 91),(R (R Z6844 u34 34) u98 98),(R u91 Z977 91),(R u91 Z977 91)⟩,(R u57 Z2076 57),(R u121 Z2982 121),(R (R Z4796 u8 8) u72 72)⟩⟩,⟨⟨⟨Z187,(R Z5018 u36 36),Z187,Z187⟩,⟨(R Z1225 u8 8),Z7142,(R Z1225 u8 8),(R Z1225 u8 8)⟩,(R u44 Z2448 44),Z3307⟩,⟨⟨Z642,(R Z5464 u36 36),Z642,Z642⟩,⟨Z1505,(R (R Z7525 u34 34) u98 98),Z1505,Z1505⟩,(R Z2673 u36 36),Z3575⟩,⟨⟨Z804,Z5850,Z804,Z804⟩,⟨Z1652,(R (R Z7695 u34 34) u98 98),Z1652,Z1652⟩,Z2873,Z3875⟩,⟨⟨Z1021,Z6928,Z1021,Z1021⟩,(R (R Z2219 u108 108) u123 123),(R (R Z3155 u109 109) u117 117),(R (R Z4819 u8 8) u72 72)⟩⟩,⟨⟨⟨(R (R (R Z296 u69 69) u72 72) u102 102),Z5123,(R (R (R Z296 u69 69) u72 72) u102 102),(R (R (R Z296 u69 69) u72 72) u102 102)⟩,⟨(R Z1253 u72 72),(R (R Z7343 u34 34) u98 98),(R Z1253 u72 72),(R Z1253 u72 72)⟩,Z2485,Z3357⟩,⟨⟨Z680,Z5596,Z680,Z680⟩,⟨Z1530,(R (R (R (R Z7578 u21 21) u34 34) u85 85) u98 98),Z1530,Z1530⟩,Z2755,Z3651⟩,⟨⟨(R (R Z852 u21 21) u25 25),Z6776,(R (R Z852 u21 21) u25 25),(R (R Z852 u21 21) u25 25)⟩,⟨Z1854,(R (R Z7755 u34 34) u98 98),Z1854,Z1854⟩,Z2902,Z4667⟩,⟨⟨Z1108,(R (R Z6970 u21 21) u85 85),Z1108,Z1108⟩,(R u37 Z2285 37),Z3201,(R (R Z4847 u8 8) u72 72)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R (R Z4857 u8 8) u72 72),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z1113,Z6986,Z1113,Z1113⟩,Z2332,Z3208⟩,⟨⟨(R (R Z323 u8 8) u39 39),(R Z5150 u36 36),(R (R Z323 u8 8) u39 39),(R (R Z323 u8 8) u39 39)⟩,⟨(R (R Z1356 u74 74) u89 89),(R (R Z7356 u34 34) u98 98),(R (R Z1356 u74 74) u89 89),(R (R Z1356 u74 74) u89 89)⟩,(R u121 Z2516 121),Z3376⟩,⟨⟨Z685,(R Z5611 u36 36),Z685,Z685⟩,⟨Z1539,(R (R Z7586 u21 21) u85 85),Z1539,Z1539⟩,Z2771,Z3670⟩,⟨⟨Z896,Z6794,Z896,Z896⟩,⟨(R (R Z1868 u98 98) u108 108),(R (R Z7760 u34 34) u98 98),(R (R Z1868 u98 98) u108 108),(R (R Z1868 u98 98) u108 108)⟩,Z2907,(R (R (R Z4741 u8 8) u36 36) u72 72)⟩⟩,⟨⟨⟨Z35,(R (R Z4879 u8 8) u72 72),Z35,Z35⟩,⟨(R Z1144 u85 85),Z7030,(R Z1144 u85 85),(R Z1144 u85 85)⟩,(R (R Z2379 u102 102) u109 109),Z3266⟩,⟨⟨(R u10 Z484 10),Z5292,(R u10 Z484 10),(R u10 Z484 10)⟩,⟨(R u27 Z1403 27),Z7438,(R u27 Z1403 27),(R u27 Z1403 27)⟩,Z2594,Z3449⟩,⟨⟨Z717,Z5737,Z717,Z717⟩,⟨(R u91 Z1590 91),(R (R Z7610 u21 21) u85 85),(R u91 Z1590 91),(R u91 Z1590 91)⟩,Z2808,Z3752⟩,⟨⟨Z930,(R (R Z6817 u21 21) u85 85),Z930,Z930⟩,⟨Z2011,Z7814,Z2011,Z2011⟩,(R u57 Z2952 57),(R (R Z4780 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u65 Z116 65),(R (R Z4901 u8 8) u72 72),(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R Z1200 u85 85),(R (R Z7108 u34 34) u98 98),(R Z1200 u85 85),(R Z1200 u85 85)⟩,Z2437,Z3282⟩,⟨⟨(R u44 Z583 44),Z5404,(R u44 Z583 44),(R u44 Z583 44)⟩,⟨Z1476,(R (R Z7496 u21 21) u85 85),Z1476,Z1476⟩,Z2649,Z3540⟩,⟨⟨Z772,(R Z5780 u36 36),Z772,Z772⟩,⟨Z1632,(R (R Z7650 u34 34) u98 98),Z1632,Z1632⟩,Z2862,Z3830⟩,⟨⟨Z989,Z6870,Z989,Z989⟩,Z2117,(R (R Z3099 u108 108) u123 123),(R (R Z4801 u8 8) u72 72)⟩⟩,⟨⟨⟨(R Z193 u72 72),Z5084,(R Z193 u72 72),(R Z193 u72 72)⟩,⟨Z1234,Z7303,Z1234,Z1234⟩,(R u44 Z2453 44),Z3315⟩,⟨⟨(R (R Z669 u69 69) u109 109),Z5513,(R (R Z669 u69 69) u109 109),(R (R Z669 u69 69) u109 109)⟩,⟨Z1510,Z7554,Z1510,Z1510⟩,Z2688,Z3596⟩,⟨⟨Z813,Z5863,Z813,Z813⟩,⟨(R u37 (R u1 Z1672 1) 37),(R (R Z7737 u34 34) u98 98),(R u37 (R u1 Z1672 1) 37),(R u37 (R u1 Z1672 1) 37)⟩,Z2878,Z3886⟩,⟨⟨Z1031,Z6942,Z1031,Z1031⟩,(R u44 Z2227 44),Z3177,(R (R (R Z4828 u8 8) u36 36) u72 72)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),(R (R (R Z4861 u8 8) u36 36) u72 72),(R u1 Z10 1),(R u1 Z10 1)⟩,⟨Z1132,(R (R Z6995 u34 34) u98 98),Z1132,Z1132⟩,Z2348,(R Z3233 u59 59)⟩,⟨⟨(R (R Z347 u69 69) u72 72),(R Z5156 u36 36),(R (R Z347 u69 69) u72 72),(R (R Z347 u69 69) u72 72)⟩,⟨(R (R u27 (R Z1377 u25 25) 27) u59 59),(R (R Z7360 u34 34) u98 98),(R (R u27 (R Z1377 u25 25) 27) u59 59),(R (R u27 (R Z1377 u25 25) 27) u59 59)⟩,Z2548,Z3384⟩,⟨⟨(R u10 Z689 10),Z5661,(R u10 Z689 10),(R u10 Z689 10)⟩,⟨Z1552,(R (R (R (R Z7591 u21 21) u34 34) u85 85) u98 98),Z1552,Z1552⟩,(R Z2779 u38 38),Z3692⟩,⟨⟨Z906,Z6803,Z906,Z906⟩,⟨(R (R (R u37 Z1888 37) u38 38) u39 39),(R (R Z7764 u34 34) u98 98),(R (R (R u37 Z1888 37) u38 38) u39 39),(R (R (R u37 Z1888 37) u38 38) u39 39)⟩,(R (R u57 (R Z2929 u25 25) 57) u59 59),(R (R (R Z4758 u8 8) u36 36) u72 72)⟩⟩,⟨⟨⟨(R u10 (R u1 Z40 1) 10),(R (R Z4885 u8 8) u72 72),(R u10 (R u1 Z40 1) 10),(R u10 (R u1 Z40 1) 10)⟩,⟨Z1154,(R (R Z7082 u21 21) u85 85),Z1154,Z1154⟩,Z2389,Z3270⟩,⟨⟨(R u27 Z531 27),(R Z5375 u36 36),(R u27 Z531 27),(R u27 Z531 27)⟩,⟨(R u91 Z1423 91),(R (R Z7448 u34 34) u98 98),(R u91 Z1423 91),(R u91 Z1423 91)⟩,(R Z2616 u59 59),Z3470⟩,⟨⟨Z726,Z5751,Z726,Z726⟩,⟨(R u91 Z1597 91),(R (R Z7621 u21 21) u85 85),(R u91 Z1597 91),(R u91 Z1597 91)⟩,Z2817,Z3757⟩,⟨⟨Z935,(R (R Z6829 u34 34) u98 98),Z935,Z935⟩,(R (R (R Z2035 u8 8) u38 38) u39 39),(R u121 Z2975 121),(R (R Z4785 u8 8) u72 72)⟩⟩,⟨⟨⟨(R Z162 u8 8),(R Z4942 u36 36),(R Z162 u8 8),(R Z162 u8 8)⟩,⟨Z1206,(R (R Z7128 u34 34) u98 98),Z1206,Z1206⟩,(R u44 Z2441 44),Z3289⟩,⟨⟨(R (R Z614 u74 74) u108 108),Z5412,(R (R Z614 u74 74) u108 108),(R (R Z614 u74 74) u108 108)⟩,⟨(R (R Z1498 u85 85) u89 89),(R (R Z7502 u34 34) u98 98),(R (R Z1498 u85 85) u89 89),(R (R Z1498 u85 85) u89 89)⟩,Z2656,Z3547⟩,⟨⟨Z778,Z5811,Z778,Z778⟩,⟨Z1642,Z7676,Z1642,Z1642⟩,Z2866,Z3859⟩,⟨⟨Z1005,Z6877,Z1005,Z1005⟩,(R (R (R Z2169 u74 74) u98 98) u108 108),(R (R Z3103 u108 108) u123 123),(R (R Z4806 u8 8) u72 72)⟩⟩,⟨⟨⟨Z247,Z5091,Z247,Z247⟩,⟨Z1242,(R (R Z7323 u21 21) u85 85),Z1242,Z1242⟩,Z2471,Z3326⟩,⟨⟨Z673,Z5541,Z673,Z673⟩,⟨Z1514,(R (R Z7570 u21 21) u85 85),Z1514,Z1514⟩,Z2696,Z3616⟩,⟨⟨Z822,(R (R Z6721 u34 34) u98 98),Z822,Z822⟩,⟨(R (R Z1788 u36 36) u39 39),(R (R Z7742 u34 34) u98 98),(R (R Z1788 u36 36) u39 39),(R (R Z1788 u36 36) u39 39)⟩,Z2889,(R (R Z4021 u8 8) u72 72)⟩,⟨⟨Z1036,(R (R (R (R Z6961 u21 21) u34 34) u85 85) u98 98),Z1036,Z1036⟩,(R u44 Z2235 44),Z3186,(R (R Z4838 u8 8) u72 72)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R (R (R Z4865 u8 8) u36 36) u72 72),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z1136,(R (R Z6999 u34 34) u98 98),Z1136,Z1136⟩,(R Z2354 u38 38),Z3257⟩,⟨⟨(R u65 Z450 65),Z5183,(R u65 Z450 65),(R u65 Z450 65)⟩,⟨(R u91 Z1387 91),Z7387,(R u91 Z1387 91),(R u91 Z1387 91)⟩,Z2574,Z3390⟩,⟨⟨Z700,(R Z5708 u36 36),Z700,Z700⟩,⟨(R u27 Z1566 27),(R (R (R (R Z7595 u21 21) u34 34) u85 85) u98 98),(R u27 Z1566 27),(R u27 Z1566 27)⟩,Z2797,Z3727⟩,⟨⟨Z918,(R (R (R (R Z6808 u21 21) u34 34) u85 85) u98 98),Z918,Z918⟩,⟨(R u103 (R u101 Z1988 101) 103),(R (R Z7768 u34 34) u98 98),(R u103 (R u101 Z1988 101) 103),(R u103 (R u101 Z1988 101) 103)⟩,(R u121 Z2939 121),(R (R Z4764 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u65 Z64 65),(R (R Z4889 u8 8) u72 72),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1168,(R (R (R (R Z7097 u21 21) u34 34) u85 85) u98 98),Z1168,Z1168⟩,(R Z2406 u39 39),Z3274⟩,⟨⟨(R u91 Z557 91),(R Z5379 u36 36),(R u91 Z557 91),(R u91 Z557 91)⟩,⟨(R u91 Z1427 91),Z7474,(R u91 Z1427 91),(R u91 Z1427 91)⟩,Z2639,Z3489⟩,⟨⟨Z739,(R Z5758 u36 36),Z739,Z739⟩,⟨Z1614,(R (R Z7630 u21 21) u85 85),Z1614,Z1614⟩,(R Z2829 u39 39),Z3799⟩,⟨⟨(R u91 Z967 91),(R (R Z6840 u34 34) u98 98),(R u91 Z967 91),(R u91 Z967 91)⟩,(R u103 Z2043 103),(R u121 Z2979 121),(R (R Z4793 u8 8) u72 72)⟩⟩,⟨⟨⟨(R (R Z167 u8 8) u36 36),(R Z5013 u36 36),(R (R Z167 u8 8) u36 36),(R (R Z167 u8 8) u36 36)⟩,⟨Z1214,(R (R Z7133 u34 34) u98 98),Z1214,Z1214⟩,Z2445,Z3302⟩,⟨⟨Z619,Z5443,Z619,Z619⟩,⟨Z1502,Z7516,Z1502,Z1502⟩,Z2665,Z3570⟩,⟨⟨(R Z799 u8 8),Z5847,(R Z799 u8 8),(R Z799 u8 8)⟩,⟨Z1648,(R (R Z7691 u34 34) u98 98),Z1648,Z1648⟩,Z2870,Z3868⟩,⟨⟨Z1016,Z6921,Z1016,Z1016⟩,(R u44 Z2179 44),(R u121 Z3132 121),(R (R Z4815 u8 8) u72 72)⟩⟩,⟨⟨⟨(R Z272 u38 38),Z5116,(R Z272 u38 38),(R Z272 u38 38)⟩,⟨(R Z1250 u72 72),(R (R Z7333 u34 34) u98 98),(R Z1250 u72 72),(R Z1250 u72 72)⟩,Z2481,Z3352⟩,⟨⟨(R u10 Z677 10),Z5582,(R u10 Z677 10),(R u10 Z677 10)⟩,⟨Z1520,(R (R Z7575 u21 21) u85 85),Z1520,Z1520⟩,(R u37 Z2708 37),Z3645⟩,⟨⟨(R Z827 u72 72),Z6745,(R Z827 u72 72),(R Z827 u72 72)⟩,⟨(R Z1815 u97 97),(R (R Z7746 u34 34) u98 98),(R Z1815 u97 97),(R Z1815 u97 97)⟩,Z2899,(R Z4583 u36 36)⟩,⟨⟨Z1095,(R (R Z6967 u21 21) u85 85),Z1095,Z1095⟩,(R u44 (R Z2249 u36 36) 44),Z3198,(R (R Z4843 u8 8) u72 72)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R Z4870 u8 8) u72 72),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1140,Z7015,Z1140,Z1140⟩,Z2374,(R Z3262 u123 123)⟩,⟨⟨(R u10 Z478 10),Z5190,(R u10 Z478 10),(R u10 Z478 10)⟩,⟨(R u27 Z1395 27),(R (R Z7419 u21 21) u85 85),(R u27 Z1395 27),(R u27 Z1395 27)⟩,Z2585,Z3441⟩,⟨⟨Z707,(R Z5714 u36 36),Z707,Z707⟩,⟨(R u91 Z1580 91),(R (R Z7603 u21 21) u85 85),(R u91 Z1580 91),(R u91 Z1580 91)⟩,(R (R Z2803 u102 102) u117 117),Z3746⟩,⟨⟨Z925,(R (R Z6813 u21 21) u85 85),Z925,Z925⟩,⟨(R u103 (R u101 Z1998 101) 103),Z7806,(R u103 (R u101 Z1998 101) 103),(R u103 (R u101 Z1998 101) 103)⟩,Z2946,(R (R Z4768 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u1 Z99 1),(R (R Z4895 u8 8) u72 72),(R u1 Z99 1),(R u1 Z99 1)⟩,⟨Z1182,(R (R Z7102 u21 21) u85 85),Z1182,Z1182⟩,(R u103 Z2425 103),Z3278⟩,⟨⟨(R u10 Z576 10),Z5390,(R u10 Z576 10),(R u10 Z576 10)⟩,⟨Z1446,(R (R (R (R Z7491 u21 21) u34 34) u85 85) u98 98),Z1446,Z1446⟩,(R Z2645 u123 123),Z3510⟩,⟨⟨Z753,(R Z5774 u36 36),Z753,Z753⟩,⟨Z1622,(R (R Z7646 u34 34) u98 98),Z1622,Z1622⟩,(R Z2854 u117 117),Z3816⟩,⟨⟨(R u91 Z979 91),(R (R Z6845 u34 34) u98 98),(R u91 Z979 91),(R u91 Z979 91)⟩,(R u121 Z2093 121),(R u44 Z3069 44),(R (R Z4797 u8 8) u72 72)⟩⟩,⟨⟨⟨(R Z188 u72 72),(R Z5019 u36 36),(R Z188 u72 72),(R Z188 u72 72)⟩,⟨(R Z1227 u8 8),Z7159,(R Z1227 u8 8),(R Z1227 u8 8)⟩,Z2449,Z3309⟩,⟨⟨Z643,(R Z5465 u36 36),Z643,Z643⟩,⟨Z1506,(R (R Z7526 u34 34) u98 98),Z1506,Z1506⟩,Z2677,Z3577⟩,⟨⟨Z806,Z5851,Z806,Z806⟩,⟨Z1653,(R (R Z7696 u34 34) u98 98),Z1653,Z1653⟩,Z2874,Z3876⟩,⟨⟨Z1027,(R (R Z6933 u21 21) u85 85),Z1027,Z1027⟩,(R (R Z2220 u108 108) u123 123),Z3158,(R (R Z4821 u8 8) u72 72)⟩⟩,⟨⟨⟨(R (R (R Z297 u69 69) u72 72) u102 102),Z5126,(R (R (R Z297 u69 69) u72 72) u102 102),(R (R (R Z297 u69 69) u72 72) u102 102)⟩,⟨(R u10 Z1324 10),Z7347,(R u10 Z1324 10),(R u10 Z1324 10)⟩,(R Z2486 u108 108),Z3359⟩,⟨⟨Z681,Z5604,Z681,Z681⟩,⟨Z1533,(R (R Z7579 u21 21) u85 85),Z1533,Z1533⟩,Z2757,Z3661⟩,⟨⟨(R u65 Z859 65),Z6779,(R u65 Z859 65),(R u65 Z859 65)⟩,⟨Z1863,(R (R Z7756 u34 34) u98 98),Z1863,Z1863⟩,Z2903,Z4715⟩,⟨⟨Z1109,(R (R Z6972 u34 34) u98 98),Z1109,Z1109⟩,(R u37 Z2287 37),Z3203,(R (R (R Z4849 u8 8) u36 36) u72 72)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R (R Z4858 u8 8) u72 72),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z1114,Z6988,Z1114,Z1114⟩,Z2341,Z3210⟩,⟨⟨(R (R Z324 u8 8) u39 39),(R Z5151 u36 36),(R (R Z324 u8 8) u39 39),(R (R Z324 u8 8) u39 39)⟩,⟨(R (R Z1357 u74 74) u89 89),(R (R Z7357 u34 34) u98 98),(R (R Z1357 u74 74) u89 89),(R (R Z1357 u74 74) u89 89)⟩,(R u121 Z2529 121),Z3378⟩,⟨⟨Z686,Z5625,Z686,Z686⟩,⟨Z1544,(R (R Z7587 u21 21) u85 85),Z1544,Z1544⟩,(R Z2776 u38 38),Z3689⟩,⟨⟨Z898,Z6795,Z898,Z898⟩,⟨(R Z1869 u108 108),(R (R Z7761 u34 34) u98 98),(R Z1869 u108 108),(R Z1869 u108 108)⟩,Z2908,(R (R Z4742 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u1 Z36 1),(R (R Z4880 u8 8) u72 72),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R Z1146 u85 85),(R (R Z7058 u34 34) u98 98),(R Z1146 u85 85),(R Z1146 u85 85)⟩,(R (R Z2380 u102 102) u109 109),Z3267⟩,⟨⟨(R u10 Z485 10),Z5354,(R u10 Z485 10),(R u10 Z485 10)⟩,⟨Z1420,Z7440,Z1420,Z1420⟩,Z2600,Z3463⟩,⟨⟨(R Z722 u74 74),Z5747,(R Z722 u74 74),(R Z722 u74 74)⟩,⟨(R u91 Z1591 91),(R (R Z7611 u21 21) u85 85),(R u91 Z1591 91),(R u91 Z1591 91)⟩,Z2810,Z3753⟩,⟨⟨Z931,(R (R Z6819 u34 34) u98 98),Z931,Z931⟩,⟨(R (R (R Z2032 u36 36) u38 38) u39 39),Z7833,(R (R (R Z2032 u36 36) u38 38) u39 39),(R (R (R Z2032 u36 36) u38 38) u39 39)⟩,(R u57 Z2953 57),(R (R Z4781 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u65 Z117 65),(R (R Z4902 u8 8) u72 72),(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1201,Z7116,Z1201,Z1201⟩,Z2438,Z3284⟩,⟨⟨Z596,Z5405,Z596,Z596⟩,⟨(R (R Z1494 u85 85) u89 89),(R (R Z7497 u21 21) u85 85),(R (R Z1494 u85 85) u89 89),(R (R Z1494 u85 85) u89 89)⟩,Z2651,Z3542⟩,⟨⟨Z774,(R Z5783 u36 36),Z774,Z774⟩,⟨Z1635,(R (R Z7651 u34 34) u98 98),Z1635,Z1635⟩,Z2863,Z3833⟩,⟨⟨Z1001,Z6872,Z1001,Z1001⟩,(R u44 (R u10 Z2130 10) 44),(R Z3100 u123 123),(R (R Z4802 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u37 (R u1 Z201 1) 37),Z5085,(R u37 (R u1 Z201 1) 37),(R u37 (R u1 Z201 1) 37)⟩,⟨Z1236,(R (R Z7307 u21 21) u85 85),Z1236,Z1236⟩,Z2455,Z3316⟩,⟨⟨(R (R Z670 u69 69) u109 109),Z5535,(R (R Z670 u69 69) u109 109),(R (R Z670 u69 69) u109 109)⟩,⟨Z1511,Z7559,Z1511,Z1511⟩,Z2689,Z3599⟩,⟨⟨Z815,Z5869,Z815,Z815⟩,⟨Z1765,(R (R Z7738 u34 34) u98 98),Z1765,Z1765⟩,Z2879,Z3888⟩,⟨⟨Z1032,(R (R Z6949 u34 34) u98 98),Z1032,Z1032⟩,(R u44 Z2229 44),Z3178,(R (R Z4831 u8 8) u72 72)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),(R (R (R Z4862 u8 8) u36 36) u72 72),(R u1 Z11 1),(R u1 Z11 1)⟩,⟨Z1133,(R (R Z6996 u34 34) u98 98),Z1133,Z1133⟩,(R Z2350 u38 38),(R Z3234 u59 59)⟩,⟨⟨Z406,Z5158,Z406,Z406⟩,⟨(R u91 Z1379 91),(R (R Z7361 u34 34) u98 98),(R u91 Z1379 91),(R u91 Z1379 91)⟩,Z2554,Z3385⟩,⟨⟨(R u10 Z690 10),Z5674,(R u10 Z690 10),(R u10 Z690 10)⟩,⟨(R u27 Z1558 27),(R (R (R (R Z7592 u21 21) u34 34) u85 85) u98 98),(R u27 Z1558 27),(R u27 Z1558 27)⟩,Z2790,Z3694⟩,⟨⟨Z908,Z6805,Z908,Z908⟩,⟨(R u103 (R u101 Z1985 101) 103),(R (R Z7765 u34 34) u98 98),(R u103 (R u101 Z1985 101) 103),(R u103 (R u101 Z1985 101) 103)⟩,(R u121 Z2931 121),(R (R Z4759 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u1 Z41 1),(R (R Z4886 u8 8) u72 72),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1156,(R (R Z7085 u34 34) u98 98),Z1156,Z1156⟩,Z2398,Z3271⟩,⟨⟨(R u91 Z544 91),(R Z5376 u36 36),(R u91 Z544 91),(R u91 Z544 91)⟩,⟨(R u91 Z1424 91),(R (R Z7449 u34 34) u98 98),(R u91 Z1424 91),(R u91 Z1424 91)⟩,(R Z2618 u59 59),Z3472⟩,⟨⟨Z728,(R Z5754 u36 36),Z728,Z728⟩,⟨(R u91 Z1598 91),(R (R Z7624 u21 21) u85 85),(R u91 Z1598 91),(R u91 Z1598 91)⟩,Z2819,Z3763⟩,⟨⟨(R u27 Z941 27),Z6833,(R u27 Z941 27),(R u27 Z941 27)⟩,(R (R (R Z2036 u8 8) u36 36) u39 39),(R u121 Z2976 121),(R (R Z4788 u8 8) u72 72)⟩⟩,⟨⟨⟨(R (R Z163 u8 8) u36 36),(R Z4956 u36 36),(R (R Z163 u8 8) u36 36),(R (R Z163 u8 8) u36 36)⟩,⟨Z1208,(R (R Z7129 u34 34) u98 98),Z1208,Z1208⟩,(R u44 Z2442 44),Z3290⟩,⟨⟨(R (R Z615 u74 74) u108 108),Z5431,(R (R Z615 u74 74) u108 108),(R (R Z615 u74 74) u108 108)⟩,⟨(R (R Z1499 u85 85) u89 89),Z7506,(R (R Z1499 u85 85) u89 89),(R (R Z1499 u85 85) u89 89)⟩,Z2658,Z3548⟩,⟨⟨Z781,Z5817,Z781,Z781⟩,⟨Z1643,Z7680,Z1643,Z1643⟩,Z2867,Z3860⟩,⟨⟨Z1008,Z6881,Z1008,Z1008⟩,Z2170,(R u57 Z3106 57),(R (R Z4809 u8 8) u72 72)⟩⟩,⟨⟨⟨(R (R Z269 u8 8) u38 38),Z5102,(R (R Z269 u8 8) u38 38),(R (R Z269 u8 8) u38 38)⟩,⟨Z1245,(R (R Z7324 u21 21) u85 85),Z1245,Z1245⟩,Z2475,Z3339⟩,⟨⟨Z674,(R Z5547 u36 36),Z674,Z674⟩,⟨Z1515,(R (R Z7572 u21 21) u85 85),Z1515,Z1515⟩,Z2698,Z3620⟩,⟨⟨(R Z824 u72 72),(R (R Z6735 u21 21) u85 85),(R Z824 u72 72),(R Z824 u72 72)⟩,⟨(R Z1791 u39 39),(R (R Z7743 u34 34) u98 98),(R Z1791 u39 39),(R Z1791 u39 39)⟩,Z2896,(R (R Z4023 u8 8) u72 72)⟩,⟨⟨Z1038,(R (R Z6963 u21 21) u85 85),Z1038,Z1038⟩,(R u44 Z2236 44),Z3192,(R (R (R Z4839 u8 8) u36 36) u72 72)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R (R (R Z4866 u8 8) u36 36) u72 72),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z1137,(R (R Z7000 u34 34) u98 98),Z1137,Z1137⟩,(R Z2355 u38 38),(R Z3258 u123 123)⟩,⟨⟨(R (R Z455 u74 74) u89 89),Z5184,(R (R Z455 u74 74) u89 89),(R (R Z455 u74 74) u89 89)⟩,⟨(R u91 Z1388 91),(R (R Z7401 u34 34) u98 98),(R u91 Z1388 91),(R u91 Z1388 91)⟩,Z2578,Z3413⟩,⟨⟨Z701,(R Z5709 u36 36),Z701,Z701⟩,⟨(R u27 Z1570 27),(R (R (R (R Z7596 u21 21) u34 34) u85 85) u98 98),(R u27 Z1570 27),(R u27 Z1570 27)⟩,(R (R Z2800 u102 102) u117 117),Z3742⟩,⟨⟨Z920,(R (R Z6809 u21 21) u85 85),Z920,Z920⟩,⟨(R u103 (R u101 Z1995 101) 103),Z7783,(R u103 (R u101 Z1995 101) 103),(R u103 (R u101 Z1995 101) 103)⟩,(R u121 Z2940 121),(R (R Z4765 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u65 Z67 65),(R (R Z4890 u8 8) u72 72),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R Z1170 u21 21),(R (R Z7098 u21 21) u85 85),(R Z1170 u21 21),(R Z1170 u21 21)⟩,(R u103 Z2416 103),Z3275⟩,⟨⟨(R u91 Z558 91),Z5382,(R u91 Z558 91),(R u91 Z558 91)⟩,⟨(R u91 Z1428 91),Z7476,(R u91 Z1428 91),(R u91 Z1428 91)⟩,(R Z2641 u123 123),Z3491⟩,⟨⟨Z747,(R Z5761 u36 36),Z747,Z747⟩,⟨Z1618,(R (R Z7633 u34 34) u98 98),Z1618,Z1618⟩,(R Z2830 u39 39),Z3810⟩,⟨⟨(R u91 Z971 91),(R (R Z6842 u34 34) u98 98),(R u91 Z971 91),(R u91 Z971 91)⟩,Z2054,(R u121 Z2980 121),(R (R Z4794 u8 8) u72 72)⟩⟩,⟨⟨⟨Z176,(R Z5014 u36 36),Z176,Z176⟩,⟨Z1219,(R (R Z7134 u34 34) u98 98),Z1219,Z1219⟩,(R u44 Z2446 44),Z3303⟩,⟨⟨Z621,Z5452,Z621,Z621⟩,⟨Z1503,(R (R Z7522 u34 34) u98 98),Z1503,Z1503⟩,(R Z2668 u36 36),Z3572⟩,⟨⟨(R Z801 u8 8),Z5848,(R Z801 u8 8),(R Z801 u8 8)⟩,⟨Z1649,(R (R Z7692 u34 34) u98 98),Z1649,Z1649⟩,Z2871,Z3873⟩,⟨⟨Z1018,(R (R Z6922 u34 34) u98 98),Z1018,Z1018⟩,(R Z2196 u59 59),(R u121 Z3138 121),(R (R (R Z4816 u8 8) u36 36) u72 72)⟩⟩,⟨⟨⟨(R (R Z294 u69 69) u72 72),(R Z5117 u36 36),(R (R Z294 u69 69) u72 72),(R (R Z294 u69 69) u72 72)⟩,⟨(R Z1251 u72 72),Z7335,(R Z1251 u72 72),(R Z1251 u72 72)⟩,(R Z2482 u108 108),Z3353⟩,⟨⟨(R u10 Z678 10),Z5587,(R u10 Z678 10),(R u10 Z678 10)⟩,⟨Z1521,(R (R Z7576 u21 21) u85 85),Z1521,Z1521⟩,(R u37 Z2714 37),Z3647⟩,⟨⟨(R Z828 u72 72),Z6765,(R Z828 u72 72),(R Z828 u72 72)⟩,⟨Z1850,(R (R Z7747 u34 34) u98 98),Z1850,Z1850⟩,Z2900,Z4621⟩,⟨⟨Z1106,(R (R Z6968 u21 21) u85 85),Z1106,Z1106⟩,(R u37 Z2278 37),Z3199,(R (R Z4845 u8 8) u72 72)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R (R Z4872 u8 8) u72 72),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1141,Z7023,Z1141,Z1141⟩,(R (R Z2376 u102 102) u109 109),(R Z3263 u123 123)⟩,⟨⟨(R u10 Z480 10),Z5199,(R u10 Z480 10),(R u10 Z480 10)⟩,⟨(R u27 Z1398 27),(R (R Z7420 u21 21) u85 85),(R u27 Z1398 27),(R u27 Z1398 27)⟩,(R Z2590 u98 98),Z3443⟩,⟨⟨Z711,Z5734,Z711,Z711⟩,⟨(R u91 Z1584 91),(R (R Z7606 u21 21) u85 85),(R u91 Z1584 91),(R u91 Z1584 91)⟩,(R (R Z2804 u102 102) u117 117),Z3747⟩,⟨⟨Z926,(R (R Z6814 u21 21) u85 85),Z926,Z926⟩,⟨(R u103 (R u101 Z1999 101) 103),Z7807,(R u103 (R u101 Z1999 101) 103),(R u103 (R u101 Z1999 101) 103)⟩,(R u57 Z2947 57),(R (R Z4775 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u1 Z100 1),(R (R Z4898 u8 8) u72 72),(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z1183,(R (R Z7104 u21 21) u85 85),Z1183,Z1183⟩,(R Z2431 u109 109),Z3279⟩,⟨⟨(R u44 (R u10 Z578 10) 44),Z5394,(R u44 (R u10 Z578 10) 44),(R u44 (R u10 Z578 10) 44)⟩,⟨Z1447,(R (R Z7492 u21 21) u85 85),Z1447,Z1447⟩,(R Z2646 u123 123),Z3530⟩,⟨⟨Z754,(R Z5775 u36 36),Z754,Z754⟩,⟨Z1626,(R (R Z7647 u34 34) u98 98),Z1626,Z1626⟩,Z2859,Z3817⟩,⟨⟨(R u91 Z980 91),(R (R Z6846 u34 34) u98 98),(R u91 Z980 91),(R u91 Z980 91)⟩,(R u121 Z2100 121),(R Z3074 u59 59),(R (R Z4798 u8 8) u72 72)⟩⟩,⟨⟨⟨(R Z189 u72 72),Z5074,(R Z189 u72 72),(R Z189 u72 72)⟩,⟨Z1228,Z7164,Z1228,Z1228⟩,Z2450,Z3310⟩,⟨⟨(R Z665 u69 69),(R Z5466 u36 36),(R Z665 u69 69),(R Z665 u69 69)⟩,⟨Z1507,(R (R Z7528 u34 34) u98 98),Z1507,Z1507⟩,Z2679,Z3579⟩,⟨⟨Z807,Z5853,Z807,Z807⟩,⟨Z1654,Z7719,Z1654,Z1654⟩,Z2875,Z3879⟩,⟨⟨Z1028,Z6935,Z1028,Z1028⟩,(R (R Z2221 u108 108) u123 123),Z3172,(R (R Z4822 u8 8) u72 72)⟩⟩,⟨⟨⟨(R (R Z298 u69 69) u102 102),Z5127,(R (R Z298 u69 69) u102 102),(R (R Z298 u69 69) u102 102)⟩,⟨(R Z1329 u25 25),Z7349,(R Z1329 u25 25),(R Z1329 u25 25)⟩,(R u57 Z2490 57),Z3372⟩,⟨⟨(R u10 Z682 10),Z5606,(R u10 Z682 10),(R u10 Z682 10)⟩,⟨Z1535,(R (R Z7580 u21 21) u85 85),Z1535,Z1535⟩,Z2762,Z3663⟩,⟨⟨(R u65 Z866 65),(R (R Z6780 u21 21) u85 85),(R u65 Z866 65),(R u65 Z866 65)⟩,⟨(R (R Z1865 u98 98) u108 108),(R (R Z7757 u34 34) u98 98),(R (R Z1865 u98 98) u108 108),(R (R Z1865 u98 98) u108 108)⟩,Z2904,Z4723⟩,⟨⟨Z1110,Z6976,Z1110,Z1110⟩,(R u37 Z2290 37),Z3204,(R (R Z4852 u8 8) u72 72)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p20196 ok20196)
