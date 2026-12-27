import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H3_R1_H1_R1_H3_R1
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
private def s39774 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 9445881521099733975230) (lf 8191237152325639897102) (lf 57349)) (node (lf 8412490009117514285188) (lf 139651064234110) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 4228243487) (lf 92369446633512) (lf 4228243487) (lf 4228243487)) (node (lf 17248821471) (lf 1062927585371848718) (lf 17248821471) (lf 17248821471))) (node (node (lf 1122313) (lf 3162383) (lf 8707863083279293595668) (lf 1122313)) (node (lf 892973) (lf 878307492533633076) (lf 892973) (lf 892973)) (node (lf 127008023044231) (lf 1026913080728682536) (lf 127008023044231) (lf 127008023044231)) (node (lf 8121098313) (lf 891811144321777712) (lf 8121098313) (lf 8121098313))) (node (node (lf 99516339658901) (lf 3342661) (lf 9445723847825856102436) (lf 99516339658901)) (node (lf 864788446912544936) (lf 1026937272601968724) (lf 864788446912544936) (lf 864788446912544936)) (node (lf 64327135043605) (lf 1035933474257174592) (lf 64327135043605) (lf 64327135043605)) (node (lf 9372022478413690945710) (lf 1112518865231642718) (lf 9372022478413690945710) (lf 9372022478413690945710))) (node (node (lf 2080595983) (lf 3441023) (lf 8781650085962545086532) (lf 2080595983)) (node (lf 12953526441) (lf 123155772473440) (lf 12953526441) (lf 12953526441)) (node (lf 14698569883) (lf 1144052852273938544) (lf 14698569883) (lf 14698569883)) (node (lf 17249018041) (lf 7305793433487435923464) (lf 17249018041) (lf 17249018041)))) (node (node (node (lf 1204359) (lf 70926889590849) (lf 8781713106670514438158) (lf 1204359)) (node (lf 15503581351) (lf 878296496611885096) (lf 15503581351) (lf 15503581351)) (node (lf 4362575921) (lf 1008911880117026880) (lf 4362575921) (lf 4362575921)) (node (lf 6778806341) (lf 891811142442729492) (lf 6778806341) (lf 6778806341))) (node (node (lf 756688309946753158) (lf 3277083) (lf 9445525683944693301274) (lf 756688309946753158)) (node (lf 129754989961380) (lf 878307492936286266) (lf 129754989961380) (lf 129754989961380)) (node (lf 1695939) (lf 9371981909726180720680) (lf 1695939) (lf 1695939)) (node (lf 876643) (lf 891816085010481203) (lf 876643) (lf 876643))) (node (node (lf 10268893331) (lf 3408215) (lf 8191237171017337569328) (lf 10268893331)) (node (lf 64325255864341) (lf 1144031966183538774) (lf 64325255864341) (lf 64325255864341)) (node (lf 16443416725) (lf 1144019866925006912) (lf 16443416725) (lf 16443416725)) (node (lf 111830139851395718072385586) (lf 7305550239107557474312) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 999886538786652302) (lf 9664815216) (lf 8781650099156684619868) (lf 999886538786652302)) (node (lf 855787295844221082) (lf 94567664255020) (lf 855787295844221082) (lf 855787295844221082)) (node (lf 123709890928797) (lf 738665109102297096) (lf 123709890928797) (lf 123709890928797)) (node (lf 16846119099) (lf 8781650052977196253192) (lf 16846119099) (lf 16846119099)))) (node (node (node (lf 303109) (lf 141304358969537) (lf 8707601874500905631764) (lf 303109)) (node (lf 97318121824421) (lf 1116985075893731368) (lf 97318121824421) (lf 97318121824421)) (node (lf 1153027620231151792) (lf 7895981169550786134046) (lf 1153027620231151792) (lf 1153027620231151792)) (node (lf 1099008066820260004) (lf 882803943590625306) (lf 1099008066820260004) (lf 1099008066820260004))) (node (node (lf 96216999387271) (lf 3359023) (lf 8707863086577828479002) (lf 96216999387271)) (node (lf 131404458762415) (lf 1008911878976176192) (lf 131404458762415) (lf 131404458762415)) (node (lf 7449731087) (lf 9371909854331165917228) (lf 7449731087) (lf 7449731087)) (node (lf 13429788193594314358828) (lf 990899682174271556) (lf 13429788193594314358828) (lf 13429788193594314358828))) (node (node (lf 10268893321) (lf 3178861) (lf 8781713125362212110384) (lf 10268893321)) (node (lf 9002857884217955877012) (lf 1117018065000661092) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 9076798001593970114710) (lf 1144039658134208584) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 8121131109) (lf 6051225685288554807304) (lf 8121131109) (lf 8121131109))) (node (node (lf 303139) (lf 1008889888743620632) (lf 303139) (lf 303139)) (node (lf 11658630518499585720364) (lf 1008922874427998292) (lf 11658630518499585720364) (lf 11658630518499585720364)) (node (lf 69825364418591) (lf 1112511162878771208) (lf 69825364418591) (lf 69825364418591)) (node (lf 114852675792886373586534460) (lf 6493947546356924235790) (lf 114852675792886373586534460) (lf 114852675792886373586534460)))) (node (node (node (lf 4764803079) (lf 3326211) (lf 9445579723841686962196) (lf 4764803079)) (node (lf 7181131823) (lf 107213927350316) (lf 7181131823) (lf 7181131823)) (node (lf 11953940559313576148996) (lf 1035914783230836766) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 7584145509) (lf 990882085961695268) (lf 7584145509) (lf 7584145509))) (node (node (lf 82814444134824463330082835) (lf 3359035) (lf 8781496945983028166692) (lf 82814444134824463330082835)) (node (lf 62126769446957) (lf 125353654517832) (lf 62126769446957) (lf 62126769446957)) (node (lf 1835152) (lf 1008901981559586862) (lf 1835152) (lf 1835152)) (node (lf 110621361578709332567834670) (lf 1062958371697426502) (lf 110621361578709332567834670) (lf 110621361578709332567834670))) (node (node (lf 120409073868947) (lf 3539315) (lf 8707863105269526151228) (lf 120409073868947)) (node (lf 2023575) (lf 139646433361987) (lf 2023575) (lf 2023575)) (node (lf 1794139) (lf 1026943867859796064) (lf 1794139) (lf 1794139)) (node (lf 16443547861) (lf 9445471630853560107016) (lf 16443547861) (lf 16443547861))) (node (node (lf 88255274414894044227608580) (lf 107215269888064) (lf 88255274414894044227608580) (lf 88255274414894044227608580)) (node (lf 139101174472861) (lf 9371702677753190219800) (lf 139101174472861) (lf 139101174472861)) (node (lf 9371954918371161194702) (lf 738668407637180430) (lf 9371954918371161194702) (lf 9371954918371161194702)) (node (lf 9445872513900345000124) (lf 7231916388498450808846) (lf 9445872513900345000124) (lf 9445872513900345000124))))) (node (node (node (node (lf 286727) (lf 70927023841401) (lf 8117459183229922230286) (lf 286727)) (node (lf 1368103) (lf 837756401438113822) (lf 1368103) (lf 1368103)) (node (lf 17114341567) (lf 864785696924631084) (lf 17114341567) (lf 17114341567)) (node (lf 2105569) (lf 1071934784626606094) (lf 2105569) (lf 2105569))) (node (node (lf 9740205143286557491204) (lf 3293455) (lf 9445795896623801139220) (lf 9740205143286557491204)) (node (lf 59927477755949) (lf 963869285632622644) (lf 59927477755949) (lf 59927477755949)) (node (lf 1035945575395639430) (lf 1144006672785145896) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 13282196226605658701896) (lf 990888683031461936) (lf 13282196226605658701896) (lf 13282196226605658701896))) (node (node (lf 117110136348821) (lf 3342663) (lf 8781713118765142343716) (lf 117110136348821)) (node (lf 864788446778294416) (lf 1135023663659057236) (lf 864788446778294416) (lf 864788446778294416)) (node (lf 12544308438262509764628) (lf 954868681635692608) (lf 12544308438262509764628) (lf 12544308438262509764628)) (node (lf 8657969263) (lf 1153043558988234803) (lf 8657969263) (lf 8657969263))) (node (node (lf 4228112399) (lf 10470162499) (lf 9445804930211334963268) (lf 4228112399)) (node (lf 16711622825) (lf 139648446890110) (lf 16711622825) (lf 16711622825)) (node (lf 68725718605909) (lf 135804450734131) (lf 68725718605909) (lf 68725718605909)) (node (lf 8389615723) (lf 8781532959386884407304) (lf 8389615723) (lf 8389615723)))) (node (node (node (lf 1335435) (lf 70926621089889) (lf 7231817312605183361044) (lf 1335435)) (node (lf 22542605918217) (lf 864783496760524840) (lf 22542605918217) (lf 22542605918217)) (node (lf 8657575985) (lf 116558702215240) (lf 8657575985) (lf 8657575985)) (node (lf 7315693605) (lf 999880487445356564) (lf 7315693605) (lf 7315693605))) (node (node (lf 2195460) (lf 3277089) (lf 8117450182627737239578) (lf 2195460)) (node (lf 4228259887) (lf 1026922978950807610) (lf 4228259887) (lf 4228259887)) (node (lf 1794243) (lf 8486285994806401679404) (lf 1794243) (lf 1794243)) (node (lf 16040943843) (lf 999902477677985843) (lf 16040943843) (lf 16040943843))) (node (node (lf 14429708439) (lf 3195229) (lf 8117459201921619902512) (lf 14429708439)) (node (lf 93091568007182266614972436) (lf 123158389456992) (lf 93091568007182266614972436) (lf 93091568007182266614972436)) (node (lf 134704470204565) (lf 116555749425224) (lf 134704470204565) (lf 134704470204565)) (node (lf 2007219) (lf 8781289765007005958152) (lf 2007219) (lf 2007219))) (node (node (lf 8191210140077751713934) (lf 139647641436227) (lf 9445804943405474496604) (lf 8191210140077751713934)) (node (lf 1126004372998078618) (lf 1135001673762045996) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 1008927827197329564) (lf 1112485874110955528) (lf 1008927827197329564) (lf 1008927827197329564)) (node (lf 68727732019293) (lf 9445804897225986129928) (lf 68727732019293) (lf 68727732019293)))) (node (node (node (lf 4630814725) (lf 141304224555201) (lf 7231916391796985692180) (lf 4630814725)) (node (lf 97318121808009) (lf 1144006673658003496) (lf 97318121808009) (lf 97318121808009)) (node (lf 565315) (lf 7084333437505344225310) (lf 565315) (lf 565315)) (node (lf 1099008066820014244) (lf 999897533902471194) (lf 1099008066820014244) (lf 1099008066820014244))) (node (node (lf 7600842271574581174410) (lf 3244337) (lf 9445795899922336022554) (lf 7600842271574581174410)) (node (lf 855780697969049742) (lf 1035935129564659776) (lf 855780697969049742) (lf 855780697969049742)) (node (lf 1695887) (lf 9371954890327439704108) (lf 1695887) (lf 1695887)) (node (lf 138554371817700) (lf 1062957276212330564) (lf 138554371817700) (lf 138554371817700))) (node (node (lf 12416393353) (lf 3342701) (lf 8191237177614407335996) (lf 12416393353)) (node (lf 1515699) (lf 1144039662764933220) (lf 1515699) (lf 1515699)) (node (lf 16711950551) (lf 136347495825480) (lf 16711950551) (lf 16711950551)) (node (lf 8389566549) (lf 8117261021547782684680) (lf 8389566549) (lf 8389566549))) (node (node (lf 1017911383462019235) (lf 107212585173016) (lf 1017911383462019235) (lf 1017911383462019235)) (node (lf 106115557187765) (lf 126453501788262) (lf 106115557187765) (lf 106115557187765)) (node (lf 105785658228184424664186910) (lf 1112518859460280328) (lf 105785658228184424664186910) (lf 105785658228184424664186910)) (node (lf 139105067180221) (lf 8707556835206096961550) (lf 139105067180221) (lf 139105067180221)))) (node (node (node (lf 4764917767) (lf 3383707) (lf 8707745989688981749780) (lf 4764917767)) (node (lf 1342130966965354530) (lf 1144021519279570988) (lf 1342130966965354530) (lf 1342130966965354530)) (node (lf 125358554259650) (lf 8412490009113151242280) (lf 125358554259650) (lf 125358554259650)) (node (lf 8121098343) (lf 1062939679999754276) (lf 8121098343) (lf 8121098343))) (node (node (lf 14161240211) (lf 3350935) (lf 8191237164420267802660) (lf 14161240211)) (node (lf 11216124835161333678124) (lf 9329049672) (lf 11216124835161333678124) (lf 11216124835161333678124)) (node (lf 14430150867) (lf 8486367063997741006900) (lf 14430150867) (lf 14430150867)) (node (lf 110621361574202983892762670) (lf 1153030368271532102) (lf 110621361574202983892762670) (lf 110621361574202983892762670))) (node (node (lf 8043618171440365453450) (lf 3539321) (lf 9445795918614033694780) (lf 8043618171440365453450)) (node (lf 3825639465) (lf 1144050654123114616) (lf 3825639465) (lf 3825639465)) (node (lf 6241869851) (lf 1144037459111051360) (lf 6241869851) (lf 6241869851)) (node (lf 991351) (lf 8117360100739585015816) (lf 991351) (lf 991351))) (node (node (lf 125905692565667) (lf 123158389817440) (lf 125905692565667) (lf 125905692565667)) (node (lf 139100905906333) (lf 1116976278525575192) (lf 139100905906333) (lf 139100905906333)) (node (lf 9371954918370892693662) (lf 846775145766289422) (lf 9371954918370892693662) (lf 9371954918370892693662)) (node (lf 2089087) (lf 8707655914397899292686) (lf 2089087) (lf 2089087))))) (node (node (node (node (lf 548899) (lf 70927023808625) (lf 9445624756539425865742) (lf 548899)) (node (lf 6912598055) (lf 963857191004717086) (lf 6912598055) (lf 6912598055)) (node (lf 12819226783) (lf 864786796436258862) (lf 12819226783) (lf 12819226783)) (node (lf 15504023779) (lf 1153057303823384590) (lf 15504023779) (lf 15504023779))) (node (node (lf 9740205152083657170948) (lf 3227925) (lf 8781388854094412939290) (lf 9740205152083657170948)) (node (lf 7315365933) (lf 1035926879670681652) (lf 7315365933) (lf 7315365933)) (node (lf 4899528713) (lf 963862686750916648) (lf 4899528713) (lf 4899528713)) (node (lf 1925227) (lf 1112518862144634928) (lf 1925227) (lf 1925227))) (node (node (lf 7822230218758660702340) (lf 3195211) (lf 7305757426680649449520) (lf 7822230218758660702340)) (node (lf 417827) (lf 1008923973604081750) (lf 417827) (lf 417827)) (node (lf 121510330785989) (lf 1008911877164236864) (lf 121510330785989) (lf 121510330785989)) (node (lf 7584194609) (lf 1153052358504087662) (lf 7584194609) (lf 7584194609))) (node (node (lf 87421577519247) (lf 95667176431662) (lf 9445723866517553774662) (lf 87421577519247)) (node (lf 4228358203) (lf 1026907586123563038) (lf 4228358203) (lf 4228358203)) (node (lf 1567320846489067610) (lf 1112467182413004808) (lf 1567320846489067610) (lf 1567320846489067610)) (node (lf 17114833147) (lf 8707754990291166740488) (lf 17114833147) (lf 17114833147)))) (node (node (node (lf 1597603) (lf 116061638510497148659695712) (lf 8781343814799604269076) (lf 1597603)) (node (lf 26940786647049) (lf 954855489308098600) (lf 26940786647049) (lf 26940786647049)) (node (lf 141300197744817) (lf 136349911810120) (lf 141300197744817) (lf 141300197744817)) (node (lf 130307497681093) (lf 1071955127537877012) (lf 130307497681093) (lf 130307497681093))) (node (node (lf 1171471) (lf 3326245) (lf 8117459189826991996954) (lf 1171471)) (node (lf 34637904994319) (lf 1116999922454822970) (lf 34637904994319) (lf 34637904994319)) (node (lf 1925259) (lf 8486367059599694495788) (lf 1925259) (lf 1925259)) (node (lf 68727060930661) (lf 1062952874139287612) (lf 68727060930661) (lf 68727060930661))) (node (node (lf 1677910037) (lf 3342685) (lf 9445624775231123537968) (lf 1677910037)) (node (lf 103915996881045) (lf 1135030264486920288) (lf 103915996881045) (lf 103915996881045)) (node (lf 12618104422856248672326) (lf 1035951066443415624) (lf 12618104422856248672326) (lf 12618104422856248672326)) (node (lf 2056403) (lf 6493920521460625080328) (lf 2056403) (lf 2056403))) (node (node (lf 6510092313) (lf 711652313336627224) (lf 9445804952201567518828) (lf 6510092313)) (node (lf 68723839311931) (lf 105562780860480) (lf 68723839311931) (lf 68723839311931)) (node (lf 1826911) (lf 891787497708085256) (lf 1826911) (lf 1826911)) (node (lf 70926889361469) (lf 6936642382528994508814) (lf 70926889361469) (lf 70926889361469)))) (node (node (node (lf 11074183301) (lf 9482770506747171569856) (lf 8707655917696434176020) (lf 11074183301)) (node (lf 828759099802173604) (lf 878304193461829676) (lf 828759099802173604) (lf 828759099802173604)) (node (lf 1614019) (lf 8412526032412612132894) (lf 1614019) (lf 1614019)) (node (lf 131407143526599) (lf 1153019921233346586) (lf 131407143526599) (lf 131407143526599))) (node (node (lf 11879456911) (lf 3424565) (lf 8117360116132747804708) (lf 11879456911)) (node (lf 8781505959783715618958) (lf 1116999922857476160) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 16040845519) (lf 1116987273641852972) (lf 16040845519) (lf 16040845519)) (node (lf 138554371768492) (lf 1153029265336860723) (lf 138554371768492) (lf 138554371768492))) (node (node (lf 1270064574955216914) (lf 3309935) (lf 8117459208518689669180) (lf 1270064574955216914)) (node (lf 2023609) (lf 1117019164512288870) (lf 2023609) (lf 2023609)) (node (lf 15101239449) (lf 1144050653250650184) (lf 15101239449) (lf 15101239449)) (node (lf 7852433461) (lf 9445426594857286320136) (lf 7852433461) (lf 7852433461))) (node (node (lf 55528357437477) (lf 1144021517937393688) (lf 55528357437477) (lf 55528357437477)) (node (lf 139100906021045) (lf 1144050654458658936) (lf 139100906021045) (lf 139100906021045)) (node (lf 140202833862875) (lf 1153019920025387016) (lf 140202833862875) (lf 140202833862875)) (node (lf 141304224653533) (lf 7231862345302922264590) (lf 141304224653533) (lf 141304224653533)))) (node (node (node (lf 11208302727) (lf 3260681) (lf 8191246162823429537812) (lf 11208302727)) (node (lf 4094042157) (lf 963865987097739310) (lf 4094042157) (lf 4094042157)) (node (lf 1026937276495052932) (lf 810740296735686696) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 8121016361) (lf 846775148047990832) (lf 8121016361) (lf 8121016361))) (node (node (lf 46732801155093) (lf 3473729) (lf 8117459195324550135844) (lf 46732801155093)) (node (lf 97318524526737) (lf 138547794247752) (lf 97318524526737) (lf 97318524526737)) (node (lf 14698569875) (lf 1144013269854912564) (lf 14698569875) (lf 14698569875)) (node (lf 140203773452495) (lf 1112511168515915868) (lf 140203773452495) (lf 140203773452495))) (node (node (lf 121508719730843) (lf 3391869) (lf 8707755023276515573828) (lf 121508719730843)) (node (lf 4362543129) (lf 85772108693528) (lf 4362543129) (lf 4362543129)) (node (lf 8255135771) (lf 9150621013826612281444) (lf 8255135771) (lf 8255135771)) (node (lf 2040055) (lf 9445525674049088651272) (lf 2040055) (lf 2040055))) (node (node (lf 125905692598437) (lf 10470121584) (lf 125905692598437) (lf 125905692598437)) (node (lf 9298023808194401632412) (lf 1008893188419354654) (lf 9298023808194401632412) (lf 9298023808194401632412)) (node (lf 6510338141) (lf 891811142040076302) (lf 6510338141) (lf 6510338141)) (node (lf 115457138711704186634616894) (lf 7305757407988951777294) (lf 115457138711704186634616894) (lf 115457138711704186634616894))))) (node (node (node (node (lf 1204357) (lf 70927023743041) (lf 9445723835731228196878) (lf 1204357)) (node (lf 15503532199) (lf 86870747643934) (lf 15503532199) (lf 15503532199)) (node (lf 1581121) (lf 98966516072500) (lf 1581121) (lf 1581121)) (node (lf 15504007331) (lf 1112485874916261908) (lf 15504007331) (lf 15504007331))) (node (node (lf 6198790635083801870468) (lf 3408153) (lf 8117360110635189665818) (lf 6198790635083801870468)) (node (lf 130304812884133) (lf 1135014320561684532) (lf 130304812884133) (lf 130304812884133)) (node (lf 876623) (lf 1026913081534218280) (lf 876623) (lf 876623)) (node (lf 893035) (lf 1153019922709741616) (lf 893035) (lf 893035))) (node (node (lf 1677910023) (lf 3375445) (lf 8781496952580097933360) (lf 1677910023)) (node (lf 1466531) (lf 117660831318102) (lf 1466531) (lf 1466531)) (node (lf 16443482325) (lf 1026926275673751616) (lf 16443482325) (lf 16443482325)) (node (lf 1007733) (lf 6051171642093026263048) (lf 1007733) (lf 1007733))) (node (node (lf 122608365592731) (lf 117660831580246) (lf 8781713137456840015942) (lf 122608365592731)) (node (lf 8254873627) (lf 864783497096069160) (lf 8254873627) (lf 8254873627)) (node (lf 123709890977949) (lf 693629112828510216) (lf 123709890977949) (lf 123709890977949)) (node (lf 17114816747) (lf 8707854069482969071624) (lf 17114816747) (lf 17114816747)))) (node (node (node (lf 1409359877) (lf 141304359002361) (lf 7231862348601457147924) (lf 1409359877)) (node (lf 3825606697) (lf 1026927928699289640) (lf 3825606697) (lf 3825606697)) (node (lf 141300197695665) (lf 125354795466852) (lf 141300197695665) (lf 141300197695665)) (node (lf 134706081079461) (lf 738675004706947098) (lf 134706081079461) (lf 134706081079461))) (node (node (lf 1216014782356905990) (lf 3195179) (lf 9445624763136495632410) (lf 1216014782356905990)) (node (lf 91277957943850287122137102) (lf 954868683447631936) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 7449731143) (lf 1035922479140896812) (lf 7449731143) (lf 7449731143)) (node (lf 13429788193594314408036) (lf 1153024870713393212) (lf 13429788193594314408036) (lf 13429788193594314408036))) (node (node (lf 3825410057) (lf 3318163) (lf 9445723854422925869104) (lf 3825410057)) (node (lf 6936804533563976614036) (lf 1035953271707844708) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 14430134471) (lf 1144037459110920264) (lf 14430134471) (lf 14430134471)) (node (lf 1728691) (lf 8191020976244990836744) (lf 1728691) (lf 1728691))) (node (node (lf 1297089473536049176) (lf 878307490654584856) (lf 1297089473536049176) (lf 1297089473536049176)) (node (lf 35738221977645) (lf 126453501706312) (lf 35738221977645) (lf 35738221977645)) (node (lf 69825498701855) (lf 990890333439754248) (lf 69825498701855) (lf 69825498701855)) (node (lf 114852675792889672658419772) (lf 8191020979543525720078) (lf 114852675792889672658419772) (lf 114852675792889672658419772)))) (node (node (node (lf 1105927) (lf 3162371) (lf 8117414150532183326740) (lf 1105927)) (node (lf 828759099802157192) (lf 1026915282369413164) (lf 828759099802157192) (lf 828759099802157192)) (node (lf 1613893) (lf 1116979577060130846) (lf 1613893) (lf 1613893)) (node (lf 1108016365720846502) (lf 846766893926080548) (lf 1108016365720846502) (lf 1108016365720846502))) (node (node (lf 1543675923) (lf 3408183) (lf 9445525689442251440164) (lf 1543675923)) (node (lf 62125695688745) (lf 116557561364552) (lf 62125695688745) (lf 62125695688745)) (node (lf 1835214) (lf 864786790799114286) (lf 1835214) (lf 1835214)) (node (lf 69826572574767) (lf 990900775847247923) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 102815008792731) (lf 3359091) (lf 9445624781828193304636) (lf 102815008792731)) (node (lf 1564839) (lf 136352529055856) (lf 1564839) (lf 1564839)) (node (lf 123159665344664) (lf 1144030862041284692) (lf 123159665344664) (lf 123159665344664)) (node (lf 16712114357) (lf 8117306057544056471560) (lf 16712114357) (lf 16712114357))) (node (node (lf 88255274414894044227608610) (lf 94568470110252) (lf 88255274414894044227608610) (lf 88255274414894044227608610)) (node (lf 106115557138589) (lf 85772108103704) (lf 106115557138589) (lf 106115557138589)) (node (lf 140202833862815) (lf 806225706689396750) (lf 140202833862815) (lf 140202833862815)) (node (lf 139104664527037) (lf 8707601871202370748430) (lf 139104664527037) (lf 139104664527037)))) (node (node (node (lf 13355835527) (lf 3244301) (lf 8191345242015231868948) (lf 13355835527)) (node (lf 368677) (lf 1116999921649516590) (lf 368677) (lf 368677)) (node (lf 98530627489893313900199942) (lf 8486367057400671240232) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 7584129065) (lf 882803945067020336) (lf 7584129065) (lf 7584129065))) (node (node (lf 10182981059645284720644) (lf 3195205) (lf 9445624768634053771300) (lf 10182981059645284720644)) (node (lf 106114751766697) (lf 139651063988296) (lf 106114751766697) (lf 106114751766697)) (node (lf 46734814781461) (lf 8265006138411358617658) (lf 46734814781461) (lf 46734814781461)) (node (lf 1144045712696983726) (lf 1071977669606621276) (lf 1144045712696983726) (lf 1144045712696983726))) (node (node (lf 120958896808090) (lf 3539325) (lf 8707854102468317904964) (lf 120958896808090)) (node (lf 12953526453) (lf 94568470151212) (lf 12953526453) (lf 12953526453)) (node (lf 14832853147) (lf 1117019159479058534) (lf 14832853147) (lf 14832853147)) (node (lf 2039929) (lf 8191201120230085984264) (lf 2039929) (lf 2039929))) (node (node (lf 125906229502117) (lf 136352529350776) (lf 125906229502117) (lf 125906229502117)) (node (lf 4362592303) (lf 783718704608559144) (lf 4362592303) (lf 4362592303)) (node (lf 15101321437) (lf 999897533097164814) (lf 15101321437) (lf 15101321437)) (node (lf 141304358887615) (lf 8781496933888400261134) (lf 141304358887615) (lf 141304358887615)))))) (node (node (node (node (node (lf 155653) (lf 9445881518900173848766) (lf 8707745986390446866446) (lf 155653)) (node (lf 8412526037914533249156) (lf 756691608145297438) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 12953575611) (lf 1116985077034582056) (lf 12953575611) (lf 12953575611)) (node (lf 1843421) (lf 1112518859862933518) (lf 1843421) (lf 1843421))) (node (node (lf 40134925950983) (lf 3211535) (lf 8781650059574266019860) (lf 40134925950983)) (node (lf 3288703013) (lf 98965375221812) (lf 3288703013) (lf 3288703013)) (node (lf 1035945575865442498) (lf 1035920280117641256) (lf 1035945575865442498) (lf 1035945575865442498)) (node (lf 8121098281) (lf 891809491229130800) (lf 8121098281) (lf 8121098281))) (node (node (lf 99516071190661) (lf 3162439) (lf 8707863092075386617892) (lf 99516071190661)) (node (lf 797232803100295312) (lf 116557561593940) (lf 797232803100295312) (lf 797232803100295312)) (node (lf 12544308438262509879364) (lf 105560633049152) (lf 12544308438262509879364) (lf 12544308438262509879364)) (node (lf 7584211053) (lf 1071978769118249054) (lf 7584211053) (lf 7584211053))) (node (node (lf 6375596059) (lf 3309953) (lf 9445732872617296904260) (lf 6375596059)) (node (lf 12953526425) (lf 126454307356774) (lf 12953526425) (lf 12953526425)) (node (lf 16846119067) (lf 9372081032898448162936) (lf 16846119067) (lf 16846119067)) (node (lf 1153058410315284664) (lf 8117450172732132589576) (lf 1153058410315284664) (lf 1153058410315284664)))) (node (node (node (lf 1335431) (lf 70926889525345) (lf 9445795893325266255886) (lf 1335431)) (node (lf 15503515783) (lf 878297596123529256) (lf 15503515783) (lf 15503515783)) (node (lf 70922862567473) (lf 105563586166848) (lf 70922862567473) (lf 70922862567473)) (node (lf 6778806309) (lf 990873288056397844) (lf 6778806309) (lf 6778806309))) (node (node (lf 756688309946753156) (lf 3293467) (lf 8191201130125690634266) (lf 756688309946753156)) (node (lf 1062952877965025444) (lf 102263910105146) (lf 1062952877965025444) (lf 1062952877965025444)) (node (lf 1794255) (lf 1116985074618597416) (lf 1794255) (lf 1794255)) (node (lf 16040960235) (lf 990895278289027123) (lf 16040960235) (lf 16040960235))) (node (node (lf 10671562903) (lf 3490135) (lf 8707746005082144538672) (lf 10671562903)) (node (lf 33538661720085) (lf 1026943869671735392) (lf 33538661720085) (lf 33538661720085)) (node (lf 134705007206597) (lf 9298276011418640646208) (lf 134705007206597) (lf 134705007206597)) (node (lf 2056437) (lf 8117206978352254140424) (lf 2056437) (lf 2056437))) (node (node (lf 999903581552459926) (lf 13087408240) (lf 9445732885811436437596) (lf 999903581552459926)) (node (lf 1126004373065261234) (lf 1008900884195442732) (lf 1126004373065261234) (lf 1126004373065261234)) (node (lf 139103322218653) (lf 806234502379896840) (lf 139103322218653) (lf 139103322218653)) (node (lf 9372081034554964132026) (lf 9445732839631948070920) (lf 9372081034554964132026) (lf 9372081034554964132026)))) (node (node (node (lf 565253) (lf 141304358772929) (lf 8781388850795878055956) (lf 565253)) (node (lf 92919941079177) (lf 1116999921246863400) (lf 92919941079177) (lf 92919941079177)) (node (lf 1153027620231119024) (lf 8412490003615593103390) (lf 1153027620231119024) (lf 1153027620231119024)) (node (lf 1062975421309026468) (lf 891797393312735258) (lf 1062975421309026468) (lf 1062975421309026468))) (node (node (lf 96217938927759) (lf 3408175) (lf 8781650062872800903194) (lf 96217938927759)) (node (lf 131403519221903) (lf 1008913531800387648) (lf 131403519221903) (lf 131403519221903)) (node (lf 1695943) (lf 8412724198492798189612) (lf 1695943) (lf 1695943)) (node (lf 139104127639781) (lf 999906875724562483) (lf 139104127639781) (lf 139104127639781))) (node (node (lf 101715094446217) (lf 3244397) (lf 9445795912016963928112) (lf 101715094446217)) (node (lf 516147) (lf 1135032459752079460) (lf 516147) (lf 516147)) (node (lf 15101255893) (lf 126451354222664) (lf 15101255893) (lf 15101255893)) (node (lf 8121131093) (lf 6493947543058389352456) (lf 8121131093) (lf 8121131093))) (node (node (lf 6644080675) (lf 1026904287253135384) (lf 6644080675) (lf 6644080675)) (node (lf 11658900736126696767532) (lf 1026943870007279712) (lf 11658900736126696767532) (lf 11658900736126696767532)) (node (lf 69825364353055) (lf 1062924286098300936) (lf 69825364353055) (lf 69825364353055)) (node (lf 141304224768221) (lf 7231817309306648477710) (lf 141304224768221) (lf 141304224768221)))) (node (node (node (lf 1543626759) (lf 3416479) (lf 7305793440084505690132) (lf 1543626759)) (node (lf 1342104577880981538) (lf 1116999921515298860) (lf 1342104577880981538) (lf 1342104577880981538)) (node (lf 97926681115941660810297348) (lf 1144001175227334686) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 8121016421) (lf 999889283538378788) (lf 8121016421) (lf 8121016421))) (node (node (lf 10134659219) (lf 3391803) (lf 9445579732637779984420) (lf 10134659219)) (node (lf 62126769446953) (lf 125357412614216) (lf 62126769446953) (lf 62126769446953)) (node (lf 1728595) (lf 1035923579323858990) (lf 1728595) (lf 1728595)) (node (lf 110620845065368920025317422) (lf 1112518863621029958) (lf 110620845065368920025317422) (lf 110620845065368920025317422))) (node (node (lf 6862900449933387776138) (lf 3252619) (lf 8781650081564498575420) (lf 6862900449933387776138)) (node (lf 9076653869361316282518) (lf 139651063988336) (lf 9076653869361316282518) (lf 9076653869361316282518)) (node (lf 6376104027) (lf 1035951067114553440) (lf 6376104027) (lf 6376104027)) (node (lf 16443547829) (lf 6936768480020026228744) (lf 16443547829) (lf 16443547829))) (node (node (lf 95119098552483) (lf 116561320050772) (lf 95119098552483) (lf 95119098552483)) (node (lf 103915996946589) (lf 864774698855563288) (lf 103915996946589) (lf 103915996946589)) (node (lf 8265145767599913156766) (lf 792711603165724686) (lf 8265145767599913156766) (lf 8265145767599913156766)) (node (lf 9445872513899808129212) (lf 7305703364793423233038) (lf 9445872513899808129212) (lf 9445872513899808129212))))) (node (node (node (node (lf 548871) (lf 70927023841393) (lf 8191246159524894654478) (lf 548871)) (node (lf 3154452519) (lf 864777999202385950) (lf 3154452519) (lf 3154452519)) (node (lf 12819325103) (lf 94568469561388) (lf 12819325103) (lf 12819325103)) (node (lf 1859683) (lf 1112519959374577678) (lf 1859683) (lf 1859683))) (node (node (lf 9740205152082650513412) (lf 3326223) (lf 9445804903823055896596) (lf 9740205152082650513412)) (node (lf 7315267629) (lf 1008905281906409524) (lf 7315267629) (lf 7315267629)) (node (lf 8486466157489704943750) (lf 8486457129393218813992) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 13282196226605658701864) (lf 999895880608145456) (lf 13282196226605658701864) (lf 13282196226605658701864))) (node (node (lf 6641530511650192507012) (lf 3375433) (lf 9445795905419894161444) (lf 6641530511650192507012)) (node (lf 1466419) (lf 1135023667417153620) (lf 1466419) (lf 1466419)) (node (lf 14832804051) (lf 9298113881832055013440) (lf 14832804051) (lf 14832804051)) (node (lf 7584210993) (lf 1153043562411065438) (lf 7584210993) (lf 7584210993))) (node (node (lf 6375596047) (lf 13087506576) (lf 8191345269503022563398) (lf 6375596047)) (node (lf 16711622809) (lf 864777999537930270) (lf 16711622809) (lf 16711622809)) (node (lf 68725987057749) (lf 135805658841139) (lf 68725987057749) (lf 68725987057749)) (node (lf 8389615675) (lf 9445615746041636225032) (lf 8389615675) (lf 8389615675)))) (node (node (node (lf 1597579) (lf 70926621089857) (lf 8117261028144852451348) (lf 1597579)) (node (lf 26940786663433) (lf 878307491728326696) (lf 26940786663433) (lf 26940786663433)) (node (lf 96718788228421268288241712) (lf 123155772080200) (lf 96718788228421268288241712) (lf 96718788228421268288241712)) (node (lf 7852564549) (lf 999897533499818004) (lf 7852564549) (lf 7852564549))) (node (node (lf 17985536004) (lf 3178789) (lf 8191237158922709663770) (lf 17985536004)) (node (lf 3288719375) (lf 1035935129162006586) (lf 3288719375) (lf 3288719375)) (node (lf 1925315) (lf 783720900679024684) (lf 1925315) (lf 1925315)) (node (lf 16846282987) (lf 999902483382517820) (lf 16846282987) (lf 16846282987))) (node (node (lf 14429642887) (lf 3244381) (lf 8191246178216592326704) (lf 14429642887)) (node (lf 103916265447589) (lf 1117015862219309152) (lf 103916265447589) (lf 103916265447589)) (node (lf 9003002017000365523092) (lf 1144030862041055304) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 2023651) (lf 9445372551661757775880) (lf 2023651) (lf 2023651))) (node (node (lf 4362330137) (lf 139651064135806) (lf 8781713150650979549278) (lf 4362330137)) (node (lf 1548349) (lf 98965711093812) (lf 1548349) (lf 1548349)) (node (lf 1135030266232520860) (lf 846751500763291656) (lf 1135030266232520860) (lf 1135030266232520860)) (node (lf 70926889558109) (lf 5682263785514463297550) (lf 70926889558109) (lf 70926889558109)))) (node (node (node (lf 10000343173) (lf 141303956119745) (lf 7305703368091958116372) (lf 10000343173)) (node (lf 101716168319113) (lf 1144021519011135528) (lf 101716168319113) (lf 101716168319113)) (node (lf 581699) (lf 8486285987109820284958) (lf 581699) (lf 581699)) (node (lf 1892455) (lf 1071941381091909658) (lf 1892455) (lf 1892455))) (node (node (lf 7600842271574514024582) (lf 3309873) (lf 6936768495413189017636) (lf 7600842271574514024582)) (node (lf 1071961176731410598) (lf 105562445316160) (lf 1071961176731410598) (lf 1071961176731410598)) (node (lf 14966972615) (lf 8486529189186280128556) (lf 14966972615) (lf 14966972615)) (node (lf 130307833233580) (lf 1071964470836232243) (lf 130307833233580) (lf 130307833233580))) (node (node (lf 828746454143238280) (lf 3211631) (lf 8707746011679214305340) (lf 828746454143238280)) (node (lf 1564857) (lf 126453166243942) (lf 1564857) (lf 1564857)) (node (lf 15101255833) (lf 138546787516488) (lf 15101255833) (lf 15101255833)) (node (lf 8389566517) (lf 8191047997842755108872) (lf 8389566517) (lf 8389566517))) (node (node (lf 1351717) (lf 1116976279800709144) (lf 1351717) (lf 1351717)) (node (lf 106115557187757) (lf 1144040758854008934) (lf 106115557187757) (lf 106115557187757)) (node (lf 105785658228184424664121374) (lf 1071931485487259656) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (node (lf 139105067049149) (lf 8781343811501069385742) (lf 139105067049149) (lf 139105067049149)))) (node (node (node (lf 4765048839) (lf 3178761) (lf 8781532965983954173972) (lf 4765048839)) (node (lf 1342130966965370914) (lf 878307492130979886) (lf 1342130966965370914) (lf 1342130966965370914)) (node (lf 116561454579844) (lf 8486276985408123666472) (lf 116561454579844) (lf 116561454579844)) (node (lf 7584145481) (lf 1071946878650048548) (lf 7584145481) (lf 7584145481))) (node (node (lf 7748434236364146507923) (lf 3375425) (lf 8707745998485074772004) (lf 7748434236364146507923)) (node (lf 11216124835161333678120) (lf 13087146056) (lf 11216124835161333678120) (lf 11216124835161333678120)) (node (lf 14698586323) (lf 864790092018352180) (lf 14698586323) (lf 14698586323)) (node (lf 140203773485287) (lf 1153030364848906310) (lf 140203773485287) (lf 140203773485287))) (node (node (lf 8043618172539877081226) (lf 3187075) (lf 9445804925813288452156) (lf 8043618172539877081226)) (node (lf 3825639449) (lf 1144050657881211000) (lf 3825639449) (lf 3825639449)) (node (lf 8255168603) (lf 9298276029010826690656) (lf 8255168603) (lf 8255168603)) (node (lf 1040503) (lf 8191147077034557440008) (lf 1040503) (lf 1040503))) (node (node (lf 125906229436579) (lf 125354795688036) (lf 125906229436579) (lf 125906229436579)) (node (lf 7084401006900703232156) (lf 837756402578964510) (lf 7084401006900703232156) (lf 7084401006900703232156)) (node (lf 9371950412022486253726) (lf 882803942785318926) (lf 9371950412022486253726) (lf 9371950412022486253726)) (node (lf 70927023726687) (lf 8781442890692871716878) (lf 70927023726687) (lf 70927023726687))))) (node (node (node (node (lf 9518817198302440767492) (lf 70927023808609) (lf 8191345238716696985614) (lf 9518817198302440767492)) (node (lf 11342766243) (lf 1008893187278503966) (lf 11342766243) (lf 11342766243)) (node (lf 17114325167) (lf 95667981516846) (lf 17114325167) (lf 17114325167)) (node (lf 15772459235) (lf 738671706172063764) (lf 15772459235) (lf 15772459235))) (node (node (lf 92918464454791) (lf 3277077) (lf 6936768489915630878746) (lf 92918464454791)) (node (lf 103915728511141) (lf 98965375549492) (lf 103915728511141) (lf 103915728511141)) (node (lf 4899512329) (lf 8486511172588747358248) (lf 4899512329) (lf 4899512329)) (node (lf 7449976939) (lf 1071953475719815216) (lf 7449976939) (lf 7449976939))) (node (node (lf 7822230220957683957892) (lf 3244363) (lf 8117414165925346115632) (lf 7822230220957683957892)) (node (lf 417811) (lf 1026938372113596502) (lf 417811) (lf 417811)) (node (lf 121510330785941) (lf 9150593972437638709312) (lf 121510330785941) (lf 121510330785941)) (node (lf 70926084186161) (lf 1153057310265835630) (lf 70926084186161) (lf 70926084186161))) (node (node (lf 122606218076311) (lf 102264246198330) (lf 8707863110767084290118) (lf 122606218076311)) (node (lf 4094124059) (lf 1035914785378320414) (lf 4094124059) (lf 4094124059)) (node (lf 1567320846287716436) (lf 666607515064238088) (lf 1567320846287716436) (lf 1567320846287716436)) (node (lf 16980599019) (lf 8781541966586139164680) (lf 16980599019) (lf 16980599019)))) (node (node (node (lf 7158066364012550996100) (lf 116061638510497148122693696) (lf 9445426601454356086804) (lf 7158066364012550996100)) (node (lf 3288670245) (lf 963862688562855976) (lf 3288670245) (lf 3288670245)) (node (lf 106115557171377) (lf 139648446742600) (lf 106115557171377) (lf 106115557171377)) (node (lf 130307497681061) (lf 1071938083161489428) (lf 130307497681061) (lf 130307497681061))) (node (node (lf 25840603750407) (lf 3375401) (lf 8191246166121964421146) (lf 25840603750407)) (node (lf 61027123601455) (lf 1135009370007896122) (lf 61027123601455) (lf 61027123601455)) (node (lf 1053962173398139018) (lf 864785693971841068) (lf 1053962173398139018) (lf 1053962173398139018)) (node (lf 62129722662957) (lf 1112518862949941308) (lf 62129722662957) (lf 62129722662957))) (node (node (lf 1677910025) (lf 3162463) (lf 8191345257408394657840) (lf 1677910025)) (node (lf 134702859460773) (lf 1144037459983581280) (lf 134702859460773) (lf 134702859460773)) (node (lf 12618104422856248672278) (lf 123152819290184) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 2056371) (lf 7231790284410349322248) (lf 2056371) (lf 2056371))) (node (node (lf 158333969612824) (lf 774702708119928856) (lf 158333969612824) (lf 158333969612824)) (node (lf 33539064504365) (lf 1116998270368809024) (lf 33539064504365) (lf 33539064504365)) (node (lf 69825498701915) (lf 891811141637423112) (lf 69825498701915) (lf 69825498701915)) (node (lf 68727329366109) (lf 7231790287708884205582) (lf 68727329366109) (lf 68727329366109)))) (node (node (node (lf 13221666949) (lf 1157564759124213952) (lf 8781442893991406600212) (lf 13221666949)) (node (lf 792726454291169416) (lf 878307491996762156) (lf 792726454291169416) (lf 792726454291169416)) (node (lf 1630403) (lf 8264979101420431556638) (lf 1630403) (lf 1630403)) (node (lf 131407143526567) (lf 1153057304628690970) (lf 131407143526567) (lf 131407143526567))) (node (node (lf 11879456905) (lf 3506485) (lf 8191147092427720228900) (lf 11879456905)) (node (lf 1071961176664227982) (lf 1135012668542779456) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 14966972559) (lf 1135001672419770412) (lf 14966972559) (lf 14966972559)) (node (lf 1957999) (lf 1153029268759904324) (lf 1957999) (lf 1957999))) (node (node (lf 1270064576834289691) (lf 3342703) (lf 8191246184813662093372) (lf 1270064576834289691)) (node (lf 1564851) (lf 1135033563021803622) (lf 1564851) (lf 1564851)) (node (lf 16711852185) (lf 1144052852273938504) (lf 16711852185) (lf 16711852185)) (node (lf 16980582645) (lf 6493992579054663139336) (lf 16980582645) (lf 16980582645))) (node (node (lf 55528894308389) (lf 86871888715806) (lf 55528894308389) (lf 55528894308389)) (node (lf 103916399599773) (lf 711654513232298008) (lf 103916399599773) (lf 103916399599773)) (node (lf 123710025195679) (lf 1152996279988445192) (lf 123710025195679) (lf 123710025195679)) (node (lf 141304224653501) (lf 7305649321597894688782) (lf 141304224653501) (lf 141304224653501)))) (node (node (node (lf 13355786375) (lf 3326217) (lf 8707754996888236507156) (lf 13355786375)) (node (lf 401453) (lf 1026916381881040942) (lf 401453) (lf 401453)) (node (lf 1630279) (lf 8486313014205142695976) (lf 1630279) (lf 1630279)) (node (lf 6912811049) (lf 846773494955343920) (lf 6912811049) (lf 6912811049))) (node (node (lf 10182836929063844724740) (lf 3522881) (lf 8191246171619522560036) (lf 10182836929063844724740)) (node (lf 106114751783081) (lf 138551552344136) (lf 106114751783081) (lf 106114751783081)) (node (lf 8043744303020015894674) (lf 9298167918430513791028) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 140203773452463) (lf 1062970470351863900) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 121508719730837) (lf 3416479) (lf 8781541999571487998020) (lf 121508719730837)) (node (lf 8120705081) (lf 756688309945958424) (lf 8120705081) (lf 8120705081)) (node (lf 14967087323) (lf 1117018059967430756) (lf 14967087323) (lf 14967087323)) (node (lf 2089207) (lf 7231970428395444469768) (lf 2089207) (lf 2089207))) (node (node (lf 125906229469349) (lf 10469900355) (lf 125906229469349) (lf 125906229469349)) (node (lf 9298010295745849426076) (lf 1026907586928869406) (lf 9298010295745849426076) (lf 9298010295745849426076)) (node (lf 8657838175) (lf 990869989521514510) (lf 8657838175) (lf 8657838175)) (node (lf 115457138711701987074490430) (lf 8117414147233648443406) (lf 115457138711701987074490430) (lf 115457138711701987074490430))))) (node (node (node (node (lf 1335429) (lf 70927023611969) (lf 8707863079980758712334) (lf 1335429)) (node (lf 11745419427) (lf 1116979578335592478) (lf 11745419427) (lf 11745419427)) (node (lf 4362592317) (lf 864793393506025530) (lf 4362592317) (lf 4362592317)) (node (lf 8634112179769926238370) (lf 846758097833058324) (lf 8634112179769926238370) (lf 8634112179769926238370))) (node (node (lf 684626317392527492) (lf 3490073) (lf 8191147086930162090010) (lf 684626317392527492)) (node (lf 103365905588388) (lf 1144013270727770164) (lf 103365905588388) (lf 103365905588388)) (node (lf 745539) (lf 9150611973642008690728) (lf 745539) (lf 745539)) (node (lf 7449960547) (lf 1153018270221000752) (lf 7449960547) (lf 7449960547))) (node (node (lf 5838675991) (lf 3391829) (lf 9445579739234849751088) (lf 5838675991)) (node (lf 1466515) (lf 1135024763170685014) (lf 1466515) (lf 1466515)) (node (lf 14832803989) (lf 1035933474928508992) (lf 14832803989) (lf 14832803989)) (node (lf 958515) (lf 6493893499862860808200) (lf 958515) (lf 958515))) (node (node (lf 122606218043535) (lf 123154967126112) (lf 9445795924111591833670) (lf 122606218043535)) (node (lf 94905178124558541550665754) (lf 92368640999464) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 139103053766869) (lf 806229004821676040) (lf 139103053766869) (lf 139103053766869)) (node (lf 17114816731) (lf 8781641045777941495816) (lf 17114816731) (lf 17114816731)))) (node (node (node (lf 2483101701) (lf 141304359002337) (lf 7305649324896429572116) (lf 2483101701)) (node (lf 3288670217) (lf 1035935127954047016) (lf 3288670217) (lf 3288670217)) (node (lf 869299194305118384) (lf 136349911810160) (lf 869299194305118384) (lf 869299194305118384)) (node (lf 130307497435301) (lf 792718200235491354) (lf 130307497435301) (lf 130307497435301))) (node (node (lf 1216014783430647814) (lf 3244331) (lf 8191345245313766752282) (lf 1216014783430647814)) (node (lf 97318524477583) (lf 954870336271843392) (lf 97318524477583) (lf 97318524477583)) (node (lf 5302181903) (lf 94565516771372) (lf 5302181903) (lf 5302181903)) (node (lf 13429734148749317144620) (lf 1153057306910392380) (lf 13429734148749317144620) (lf 13429734148749317144620))) (node (node (lf 10330428896601853558792) (lf 3342687) (lf 8707863098672456384560) (lf 10330428896601853558792)) (node (lf 9002857885867424759972) (lf 125353654616164) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 14967038151) (lf 1035953265466703944) (lf 14967038151) (lf 14967038151)) (node (lf 9224480056518695862450) (lf 8707529810309797806088) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 158336117375000) (lf 83572212432920) (lf 158336117375000) (lf 158336117375000)) (node (lf 68723839311925) (lf 9664593992) (lf 68723839311925) (lf 68723839311925)) (node (lf 69825364451415) (lf 1112510063367127048) (lf 69825364451415) (lf 69825364451415)) (node (lf 114852675792889672658288700) (lf 8707529813608332689422) (lf 114852675792889672658288700) (lf 114852675792889672658288700)))) (node (node (node (lf 1006706695) (lf 3227907) (lf 8191201126827155750932) (lf 1006706695)) (node (lf 3959808045) (lf 1026927928967725100) (lf 3959808045) (lf 3959808045)) (node (lf 55531042054213) (lf 1144001175227007006) (lf 55531042054213) (lf 55531042054213)) (node (lf 1108012517094375590) (lf 891802890870874148) (lf 1108012517094375590) (lf 1108012517094375590))) (node (node (lf 1812111379) (lf 3424567) (lf 7305757420083579682852) (lf 1812111379)) (node (lf 62126769446959) (lf 117657073008712) (lf 62126769446959) (lf 62126769446959)) (node (lf 15034073232) (lf 7822284274044454305838) (lf 15034073232) (lf 15034073232)) (node (lf 69826438324271) (lf 999907975236206643) (lf 69826438324271) (lf 69826438324271))) (node (node (lf 120407194837147) (lf 3391859) (lf 8191345264005464424508) (lf 120407194837147)) (node (lf 1564823) (lf 138547794247792) (lf 1564823) (lf 1564823)) (node (lf 136353804877976) (lf 9372081013107238862932) (lf 136353804877976) (lf 136353804877976)) (node (lf 16980549861) (lf 8191093033839028895752) (lf 16980549861) (lf 16980549861))) (node (node (lf 88255274378863047984037892) (lf 107214464581684) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 139101174472885) (lf 1008892088639291416) (lf 139101174472885) (lf 139101174472885)) (node (lf 140202699612375) (lf 1112470481350590478) (lf 140202699612375) (lf 140202699612375)) (node (lf 139104664395965) (lf 8781388847497343172622) (lf 139104664395965) (lf 139104664395965)))) (node (node (node (lf 13355901063) (lf 3260685) (lf 8707854076080038838292) (lf 13355901063)) (node (lf 7315234853) (lf 1135002772938129454) (lf 7315234853) (lf 7315234853)) (node (lf 98531217785703672605851654) (lf 864783494948585512) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 8121000009) (lf 882802291974373424) (lf 8121000009) (lf 8121000009))) (node (node (lf 99516071190675) (lf 3227973) (lf 8191345250811324891172) (lf 99516071190675)) (node (lf 97318390276241) (lf 963886877818667092) (lf 97318390276241) (lf 97318390276241)) (node (lf 64327672045637) (lf 1144016568389795898) (lf 64327672045637) (lf 64327672045637)) (node (lf 1076488969238724782) (lf 1153042462899437660) (lf 1076488969238724782) (lf 1076488969238724782))) (node (node (lf 990895282651873428) (lf 3359103) (lf 8781641078763290329156) (lf 990895282651873428)) (node (lf 12416622761) (lf 105563586428992) (lf 12416622761) (lf 12416622761)) (node (lf 14967070931) (lf 1144040757645934694) (lf 14967070931) (lf 14967070931)) (node (lf 13872528070710259515448) (lf 8707709954294892953608) (lf 13872528070710259515448) (lf 13872528070710259515448))) (node (node (lf 125906229436549) (lf 138548935221372) (lf 125906229436549) (lf 125906229436549)) (node (lf 4362592287) (lf 864783497901375528) (lf 4362592287) (lf 4362592287)) (node (lf 141302345490653) (lf 1112511163281424398) (lf 141302345490653) (lf 141302345490653)) (node (lf 140203773386943) (lf 9445579720543152078862) (lf 140203773386943) (lf 140203773386943)))))) (node (node (node (node (node (lf 286725) (lf 9408965512754617893054) (lf 8781532962685419290638) (lf 286725)) (node (lf 8412526040113556504708) (lf 783713205909569566) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 12953575599) (lf 810742501396086828) (lf 12953575599) (lf 12953575599)) (node (lf 17248821469) (lf 1071934784022142990) (lf 17248821469) (lf 17248821469))) (node (node (lf 40134926082057) (lf 3244303) (lf 9445732846229017837588) (lf 40134926082057)) (node (lf 59926672416805) (lf 954862086377865268) (lf 59926672416805) (lf 59926672416805)) (node (lf 963883583311200390) (lf 92366493515816) (lf 963883583311200390) (lf 963883583311200390)) (node (lf 7583899689) (lf 990888681219186736) (lf 7583899689) (lf 7583899689))) (node (node (lf 117110136316053) (lf 3211591) (lf 8781650068370359042084) (lf 117110136316053)) (node (lf 864788446912544912) (lf 116561319690324) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 12544308438262509879316) (lf 1116998268757803072) (lf 12544308438262509879316) (lf 12544308438262509879316)) (node (lf 70926084202605) (lf 1071978765091717214) (lf 70926084202605) (lf 70926084202605))) (node (node (lf 2080563215) (lf 125353654517827) (lf 8781713136357328388164) (lf 2080563215)) (node (lf 16711688377) (lf 10470162544) (lf 16711688377) (lf 16711688377)) (node (lf 9224371956933029675162) (lf 135801497608240) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 2056315) (lf 8191237149027105013768) (lf 2056315) (lf 2056315)))) (node (node (node (lf 1597575) (lf 70926889525313) (lf 9445804900524521013262) (lf 1597575)) (node (lf 8486285992611741450374) (lf 810740301231980584) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 8657575997) (lf 1116998271174115392) (lf 8657575997) (lf 8657575997)) (node (lf 7852630117) (lf 990890334245060628) (lf 7852630117) (lf 7852630117))) (node (node (lf 1171595) (lf 3178785) (lf 8707709964190497603610) (lf 1171595)) (node (lf 1433647) (lf 954870335869190202) (lf 1433647) (lf 1433647)) (node (lf 1925327) (lf 1144006672785473576) (lf 1925327) (lf 1925327)) (node (lf 15906726115) (lf 990895284127760444) (lf 15906726115) (lf 15906726115))) (node (node (lf 10268893319) (lf 3539287) (lf 8781532981377116962864) (lf 10268893319)) (node (lf 93091568025198314593337380) (lf 1026943873429831776) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 121510330671253) (lf 9372062987713613070400) (lf 121510330671253) (lf 121510330671253)) (node (lf 2007267) (lf 8190993954647226564616) (lf 2007267) (lf 2007267))) (node (node (lf 999903581552459918) (lf 136349106659448) (lf 8781713149551467921500) (lf 999903581552459918)) (node (lf 9224227824150620029082) (lf 94567664582700) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 139103053717661) (lf 792708304630841352) (lf 139103053717661) (lf 139103053717661)) (node (lf 2072701) (lf 8781713103371979554824) (lf 2072701) (lf 2072701)))) (node (node (node (lf 2483200005) (lf 141304224751841) (lf 9445471637450629873684) (lf 2483200005)) (node (lf 97318121824393) (lf 1134999474403246120) (lf 97318121824393) (lf 97318121824393)) (node (lf 1153027620096901296) (lf 774706004842872862) (lf 1153027620096901296) (lf 1153027620096901296)) (node (lf 1099004218327990436) (lf 990876586591281178) (lf 1099004218327990436) (lf 1099004218327990436))) (node (node (lf 7600770206283894702214) (lf 3178801) (lf 9445732849527552720922) (lf 7600770206283894702214)) (node (lf 131403384938639) (lf 1026926277485690944) (lf 131403384938639) (lf 131403384938639)) (node (lf 1827023) (lf 1008900882047959084) (lf 1827023) (lf 1827023)) (node (lf 139104127639725) (lf 999906881429028932) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 10268876937) (lf 3260781) (lf 9445804919216218685488) (lf 10268876937)) (node (lf 417831) (lf 1135032463510175844) (lf 417831) (lf 417831)) (node (lf 16711868629) (lf 1117019159478976584) (lf 16711868629) (lf 16711868629)) (node (lf 8121131061) (lf 7231817306008113594376) (lf 8121131061) (lf 8121131061))) (node (node (lf 11208532131) (lf 1035911486507892760) (lf 11208532131) (lf 11208532131)) (node (lf 11658900734477227950124) (lf 1144037460319125600) (lf 11658900734477227950124) (lf 11658900734477227950124)) (node (lf 105785658228184424664186958) (lf 1062947927477813256) (lf 105785658228184424664186958) (lf 105785658228184424664186958)) (node (lf 141304224768189) (lf 7305604285601620901902) (lf 141304224768189) (lf 141304224768189)))) (node (node (node (lf 2617368583) (lf 3514795) (lf 8117450179329202356244) (lf 2617368583)) (node (lf 1342130966160048162) (lf 1135001673426501676) (lf 1342130966160048162) (lf 1342130966160048162)) (node (lf 11953940565910645915652) (lf 7084324435803647606824) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 6913040457) (lf 999897534573559844) (lf 6913040457) (lf 6913040457))) (node (node (lf 10403094675) (lf 3277117) (lf 7305793448880598712356) (lf 10403094675)) (node (lf 11215908654132681343016) (lf 126453166161992) (lf 11215908654132681343016) (lf 11215908654132681343016)) (node (lf 5839167571) (lf 8264979113515059462196) (lf 5839167571) (lf 5839167571)) (node (lf 110621361578709332567638062) (lf 1071965570347876403) (lf 110621361578709332567638062) (lf 110621361578709332567638062))) (node (node (lf 8043492070650799079562) (lf 3408249) (lf 9445732868219250393148) (lf 8043492070650799079562)) (node (lf 1515577) (lf 1135043454868357240) (lf 1515577) (lf 1515577)) (node (lf 6241869907) (lf 1117015860944175200) (lf 6241869907) (lf 6241869907)) (node (lf 16443416757) (lf 7231916385199915925512) (lf 16443416757) (lf 16443416757))) (node (node (lf 99517145063587) (lf 123155772432480) (lf 99517145063587) (lf 99517145063587)) (node (lf 139100905971885) (lf 1143997876692123672) (lf 139100905971885) (lf 139100905971885)) (node (lf 9371954918371161194654) (lf 806241099852414990) (lf 9371954918371161194654) (lf 9371954918371161194654)) (node (lf 9335178535360133824700) (lf 8117360104038119899150) (lf 9335178535360133824700) (lf 9335178535360133824700))))) (node (node (node (node (lf 286739) (lf 70927023841377) (lf 8707754993589701623822) (lf 286739)) (node (lf 6912548903) (lf 86870747316254) (lf 6912548903) (lf 6912548903)) (node (lf 12819325087) (lf 1008900885000749100) (lf 12819325087) (lf 12819325087)) (node (lf 7181475939) (lf 1152999578522771470) (lf 7181475939) (lf 7181475939))) (node (node (lf 79791760605869319544422404) (lf 3391763) (lf 8191093043734633545754) (lf 79791760605869319544422404)) (node (lf 4094009381) (lf 1026919680415924276) (lf 4094009381) (lf 4094009381)) (node (lf 4899528773) (lf 954855487496159272) (lf 4899528773) (lf 4899528773)) (node (lf 13282160192310947151912) (lf 999897535378866224) (lf 13282160192310947151912) (lf 13282160192310947151912))) (node (node (lf 7822122132367603810436) (lf 3490121) (lf 9445804912619148918820) (lf 7822122132367603810436)) (node (lf 434227) (lf 1144030862913814612) (lf 434227) (lf 434227)) (node (lf 14295916741) (lf 9371900858127027437632) (lf 14295916741) (lf 14295916741)) (node (lf 70926084202545) (lf 1153043558988439646) (lf 70926084202545) (lf 70926084202545))) (node (node (lf 6375858207) (lf 94567664803884) (lf 8707854103567829532742) (lf 6375858207)) (node (lf 9150449853405299277976) (lf 86871082860574) (lf 9150449853405299277976) (lf 9150449853405299277976)) (node (lf 12839492374438441861204) (lf 639585917299965960) (lf 12839492374438441861204) (lf 12839492374438441861204)) (node (lf 8523833451) (lf 8117459179931387346952) (lf 8523833451) (lf 8523833451)))) (node (node (node (lf 1335443) (lf 70926620958785) (lf 8191048004439824875540) (lf 1335443)) (node (lf 3288670247) (lf 92368305455144) (lf 3288670247) (lf 3288670247)) (node (lf 106115691421873) (lf 125354795368520) (lf 106115691421873) (lf 106115691421873)) (node (lf 6778560549) (lf 1062930883168067604) (lf 6778560549) (lf 6778560549))) (node (node (lf 2195500) (lf 3227941) (lf 8781532969282489057306) (lf 2195500)) (node (lf 7449485359) (lf 102263910432826) (lf 7449485359) (lf 7449485359)) (node (lf 1925339) (lf 810742498443296812) (lf 1925339) (lf 1925339)) (node (lf 1126030764565946594) (lf 1112511166368432188) (lf 1126030764565946594) (lf 1126030764565946594))) (node (node (lf 7895918115861830975622) (lf 3277149) (lf 8707755012281399296048) (lf 7895918115861830975622)) (node (lf 103916265447573) (lf 1117015865977405536) (lf 103916265447573) (lf 103916265447573)) (node (lf 1761367) (lf 1144031961552699464) (lf 1761367) (lf 1761367)) (node (lf 2023603) (lf 5682263782215928414216) (lf 2023603) (lf 2023603))) (node (node (lf 6509813785) (lf 85772108652568) (lf 9445795937305731367006) (lf 6509813785)) (node (lf 35738222026805) (lf 105562780532800) (lf 35738222026805) (lf 35738222026805)) (node (lf 1135028616763703452) (lf 882803942382665736) (lf 1135028616763703452) (lf 1135028616763703452)) (node (lf 70926889492573) (lf 6051198666989325418510) (lf 70926889492573) (lf 70926889492573)))) (node (node (node (lf 11074084997) (lf 1157564759124410592) (lf 8117360107336654782484) (lf 11074084997)) (node (lf 101716705222793) (lf 878300894926897196) (lf 101716705222793) (lf 101716705222793)) (node (lf 680003) (lf 783713204097630238) (lf 680003) (lf 680003)) (node (lf 7449927751) (lf 1071955127940530202) (lf 7449927751) (lf 7449927751))) (node (node (lf 97316511015049) (lf 3375413) (lf 7231916400593078714404) (lf 97316511015049)) (node (lf 1071953480082833550) (lf 107215269527616) (lf 1071953480082833550) (lf 1071953480082833550)) (node (lf 16040714439) (lf 1026915280557473836) (lf 16040714439) (lf 16040714439)) (node (lf 138554371817644) (lf 1071964475467087940) (lf 138554371817644) (lf 138554371817644))) (node (node (lf 1269787) (lf 3260783) (lf 8781532987974186729532) (lf 1269787)) (node (lf 1515687) (lf 126456924340326) (lf 1515687) (lf 1515687)) (node (lf 16711868569) (lf 139646433361992) (lf 16711868569) (lf 16711868569)) (node (lf 7852564565) (lf 8707556831907562078216) (lf 7852564565) (lf 7852564565))) (node (node (lf 29139809902627) (lf 1134990678310223896) (lf 29139809902627) (lf 29139809902627)) (node (lf 106115557187741) (lf 136349106503792) (lf 106115557187741) (lf 106115557187741)) (node (lf 105785658228184424395685918) (lf 1071955126732570632) (lf 105785658228184424395685918) (lf 105785658228184424395685918)) (node (lf 141304224719069) (lf 6493992582353198022670) (lf 141304224719069) (lf 141304224719069)))) (node (node (node (lf 9597689991) (lf 3211529) (lf 9445615752638705991700) (lf 9597689991)) (node (lf 1417261) (lf 107214061240366) (lf 1417261) (lf 1417261)) (node (lf 125357547602052) (lf 774711502401011752) (lf 125357547602052) (lf 125357547602052)) (node (lf 7584145449) (lf 1153019921904435236) (lf 7584145449) (lf 7584145449))) (node (node (lf 1220629) (lf 3408193) (lf 8781532974780047196196) (lf 1220629)) (node (lf 11216124835161333661736) (lf 136348770959432) (lf 11216124835161333661736) (lf 11216124835161333661736)) (node (lf 14698602707) (lf 1035926877187407924) (lf 14698602707) (lf 14698602707)) (node (lf 131407411994799) (lf 1153057307581481030) (lf 131407411994799) (lf 131407411994799))) (node (node (lf 103914386186389) (lf 3219847) (lf 8117459212916736180292) (lf 103914386186389)) (node (lf 8120639541) (lf 1144052853146370172) (lf 8120639541) (lf 8120639541)) (node (lf 6376087579) (lf 9372063005305799114848) (lf 6376087579) (lf 6376087579)) (node (lf 974951) (lf 8707655911099364409352) (lf 974951) (lf 974951))) (node (node (lf 99517413531813) (lf 125357413072996) (lf 99517413531813) (lf 99517413531813)) (node (lf 9298023808194401697964) (lf 864778000343236638) (lf 9298023808194401697964) (lf 9298023808194401697964)) (node (lf 1843297) (lf 1112496869630050318) (lf 1843297) (lf 1843297)) (node (lf 69826438225983) (lf 9445525677347623534606) (lf 69826438225983) (lf 69826438225983))))) (node (node (node (node (lf 1106053) (lf 70927023808577) (lf 8707854072781503954958) (lf 1106053)) (node (lf 11745435815) (lf 1026907585788018718) (lf 11745435815) (lf 11745435815)) (node (lf 17114325151) (lf 837768497206870068) (lf 17114325151) (lf 17114325151)) (node (lf 15369789603) (lf 792714901700608020) (lf 15369789603) (lf 15369789603))) (node (node (lf 92918464454789) (lf 3227927) (lf 7231916395095520575514) (lf 92918464454789)) (node (lf 130304007577765) (lf 107214464221236) (lf 130304007577765) (lf 130304007577765)) (node (lf 1477220814650114056) (lf 1008898683024703528) (lf 1477220814650114056) (lf 1477220814650114056)) (node (lf 7315742819) (lf 1071955129416925232) (lf 7315742819) (lf 7315742819))) (node (node (lf 7822230220957885309060) (lf 3260747) (lf 8191201142220318539824) (lf 7822230220957885309060)) (node (lf 1482931) (lf 1035945571368353878) (lf 1482931) (lf 1482931)) (node (lf 117112149942421) (lf 9298167925027583557696) (lf 117112149942421) (lf 117112149942421)) (node (lf 8657969201) (lf 5460875831733246869512) (lf 8657969201) (lf 8657969201))) (node (node (lf 105014032031887) (lf 107215269789760) (lf 8781650087062056714310) (lf 105014032031887)) (node (lf 4228341787) (lf 86871083188254) (lf 4228341787) (lf 4228341787)) (node (lf 1567320846489067604) (lf 806225706286743560) (lf 1567320846489067604) (lf 1567320846489067604)) (node (lf 16980599003) (lf 9445624753240890982408) (lf 16980599003) (lf 16980599003)))) (node (node (node (lf 1089541) (lf 116061638510494949099438144) (lf 6493992585651732906004) (lf 1089541)) (node (lf 31338833158153) (lf 1008898684836642856) (lf 31338833158153) (lf 31338833158153)) (node (lf 141300197728441) (lf 123155772211296) (lf 141300197728441) (lf 141300197728441)) (node (lf 125909316706469) (lf 1153019920830693396) (lf 125909316706469) (lf 125909316706469))) (node (node (lf 43433863667727) (lf 3424553) (lf 8707755000186771390490) (lf 43433863667727)) (node (lf 61026184060943) (lf 105562444988480) (lf 61026184060943) (lf 61026184060943)) (node (lf 1695823) (lf 1008900880974020652) (lf 1695823) (lf 1695823)) (node (lf 68727060930605) (lf 1071960072789655603) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 1677893641) (lf 3211615) (lf 8707854091473201627184) (lf 1677893641)) (node (lf 134702859460757) (lf 1144037463741677664) (lf 134702859460757) (lf 134702859460757)) (node (lf 12618104419007622332438) (lf 1117015860944044104) (lf 12618104419007622332438) (lf 12618104419007622332438)) (node (lf 1859795) (lf 7305577260705321746440) (lf 1859795) (lf 1859795))) (node (node (lf 158336117096472) (lf 810731505138958360) (lf 158336117096472) (lf 158336117096472)) (node (lf 68723570860085) (lf 1144019868133081152) (lf 68723570860085) (lf 68723570860085)) (node (lf 69825498701911) (lf 1112497968739041288) (lf 69825498701911) (lf 69825498701911)) (node (lf 68726792364093) (lf 7305577264003856629774) (lf 68726792364093) (lf 68726792364093)))) (node (node (node (lf 13221798021) (lf 1157564758855778496) (lf 9445525680646158417940) (lf 13221798021)) (node (lf 828755251310133384) (lf 107213927022636) (lf 828755251310133384) (lf 828755251310133384)) (node (lf 1728707) (lf 864777997390446622) (lf 1728707) (lf 1728707)) (node (lf 131407143297191) (lf 792723697793630244) (lf 131407143297191) (lf 131407143297191))) (node (node (lf 96766755192968) (lf 3522869) (lf 8707655926492527198244) (lf 96766755192968)) (node (lf 1450033) (lf 1135014321366990912) (lf 1450033) (lf 1450033)) (node (lf 16040714383) (lf 1144008871808729132) (lf 16040714383) (lf 16040714383)) (node (lf 69826572574827) (lf 1153029265337278532) (lf 69826572574827) (lf 69826572574827))) (node (node (lf 1270064576834265106) (lf 3457393) (lf 8707755018878469062716) (lf 1270064576834265106)) (node (lf 1466535) (lf 1144040762276560998) (lf 1466535) (lf 1466535)) (node (lf 16711950489) (lf 1035944470044786772) (lf 16711950489) (lf 16711950489)) (node (lf 16712114405) (lf 7231862342004387381256) (lf 16712114405) (lf 16712114405))) (node (node (lf 55528894341157) (lf 92369446854696) (lf 55528894341157) (lf 55528894341157)) (node (lf 139100906021037) (lf 756690509506084888) (lf 139100906021037) (lf 139100906021037)) (node (lf 140202833862871) (lf 1153057303420731400) (lf 140202833862871) (lf 140202833862871)) (node (lf 141304224522429) (lf 8117306060842591354894) (lf 141304224522429) (lf 141304224522429)))) (node (node (node (lf 10134610055) (lf 3178765) (lf 8781541973183208931348) (lf 10134610055)) (node (lf 7315267629) (lf 95666840666158) (lf 7315267629) (lf 7315267629)) (node (lf 56630687899719) (lf 810740299420041256) (lf 56630687899719) (lf 56630687899719)) (node (lf 8121098341) (lf 1112492473865175088) (lf 8121098341) (lf 8121098341))) (node (node (lf 10182981044251920580612) (lf 3547567) (lf 8707755005684329529380) (lf 10182981044251920580612)) (node (lf 97318524493969) (lf 139647305891912) (lf 97318524493969) (lf 97318524493969)) (node (lf 1744981) (lf 1035926877858742324) (lf 1744981) (lf 1744981)) (node (lf 140203773255855) (lf 1112518865097424988) (lf 140203773255855) (lf 140203773255855))) (node (node (lf 103364630364308) (lf 3441021) (lf 9445624786226239815748) (lf 103364630364308)) (node (lf 3825541145) (lf 86871888756766) (lf 3825541145) (lf 3825541145)) (node (lf 14832853203) (lf 1135032458745348196) (lf 14832853203) (lf 14832853203)) (node (lf 2023655) (lf 7305757404690416893960) (lf 2023655) (lf 2023655))) (node (node (lf 125905424130181) (lf 13087506544) (lf 125905424130181) (lf 125905424130181)) (node (lf 1564735) (lf 86871888494622) (lf 1564735) (lf 1564735)) (node (lf 8657838173) (lf 990890333842407438) (lf 8657838173) (lf 8657838173)) (node (lf 141304358985967) (lf 8191201123528620867598) (lf 141304358985967) (lf 141304358985967))))) (node (node (node (node (lf 1597573) (lf 70926889590897) (lf 8781650056275731136526) (lf 1597573)) (node (lf 15503515811) (lf 1134993976845107230) (lf 15503515811) (lf 15503515811)) (node (lf 4362592305) (lf 1008908581582143546) (lf 4362592305) (lf 4362592305)) (node (lf 1876069) (lf 882803943187972116) (lf 1876069) (lf 1876069))) (node (node (lf 756683911430455428) (lf 3162395) (lf 8707655920994969059354) (lf 756683911430455428)) (node (lf 129754184655012) (lf 1144021519816441908) (lf 129754184655012) (lf 129754184655012)) (node (lf 876635) (lf 1035920280788975656) (lf 876635) (lf 876635)) (node (lf 8255299691) (lf 1153057306105086000) (lf 8255299691) (lf 8255299691))) (node (node (lf 5838725143) (lf 3490133) (lf 7305793455477668479024) (lf 5838725143)) (node (lf 1482805) (lf 1135024766928781398) (lf 1482805) (lf 1482805)) (node (lf 16443416773) (lf 1116998268758130752) (lf 16443416773) (lf 16443416773)) (node (lf 1007699) (lf 6936615357632695353352) (lf 1007699) (lf 1007699))) (node (node (lf 122608365592719) (lf 125353990381668) (lf 9445804931310846591046) (lf 122608365592719)) (node (lf 105016045559963) (lf 1116985076229275688) (lf 105016045559963) (lf 105016045559963)) (node (lf 139103053766813) (lf 693629117391912968) (lf 139103053766813) (lf 139103053766813)) (node (lf 17114816699) (lf 9445723832432693313544) (lf 17114816699) (lf 17114816699)))) (node (node (node (lf 4630585349) (lf 141304359002305) (lf 8117306064141126238228) (lf 4630585349)) (node (lf 3825541129) (lf 92368305782824) (lf 3825541129) (lf 3825541129)) (node (lf 9445602264933595545776) (lf 138548935098480) (lf 9445602264933595545776) (lf 9445602264933595545776)) (node (lf 134705543946405) (lf 806241100657721370) (lf 134705543946405) (lf 134705543946405))) (node (node (lf 1216014783430770703) (lf 3309867) (lf 8707854079378573721626) (lf 1216014783430770703)) (node (lf 131403519221927) (lf 963875882702389312) (lf 131403519221927) (lf 131403519221927)) (node (lf 7449862223) (lf 1116987273641525292) (lf 7449862223) (lf 7449862223)) (node (lf 13429788193594314407980) (lf 891820490371940420) (lf 13429788193594314407980) (lf 13429788193594314407980))) (node (node (lf 84122774184073) (lf 3514795) (lf 8781650074967428808752) (lf 84122774184073)) (node (lf 9002857885867424759956) (lf 125357412712548) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 14967038103) (lf 125351842578504) (lf 14967038103) (lf 14967038103)) (node (lf 2007157) (lf 8781316786604770230280) (lf 2007157) (lf 2007157))) (node (node (lf 1335331) (lf 954846693215076376) (lf 1335331) (lf 1335331)) (node (lf 68723839311917) (lf 136349106503752) (lf 68723839311917) (lf 68723839311917)) (node (lf 52232909938719) (lf 999873890375589896) (lf 52232909938719) (lf 52232909938719)) (node (lf 114852675792889672121417788) (lf 8781316789903305113614) (lf 114852675792889672121417788) (lf 114852675792889672121417788)))) (node (node (node (lf 1543577607) (lf 3252619) (lf 8707709960891962720276) (lf 1543577607)) (node (lf 3959808035) (lf 1035935128222482476) (lf 3959808035) (lf 3959808035)) (node (lf 11953940565910847266882) (lf 1008893185466564638) (lf 11953940565910847266882) (lf 11953940565910847266882)) (node (lf 1108016365720617126) (lf 891811143516471332) (lf 1108016365720617126) (lf 1108016365720617126))) (node (node (lf 1812127763) (lf 3506487) (lf 8191201135623248773156) (lf 1812127763)) (node (lf 35737416605737) (lf 123154631229512) (lf 35737416605737) (lf 35737416605737)) (node (lf 1687696) (lf 1116988373153153070) (lf 1687696) (lf 1687696)) (node (lf 69826438291503) (lf 999907980940656710) (lf 69826438291503) (lf 69826438291503))) (node (node (lf 120407060603027) (lf 3424627) (lf 8707854098070271393852) (lf 120407060603027)) (node (lf 1368215) (lf 138551552344176) (lf 1368215) (lf 1368215)) (node (lf 136354475983000) (lf 1008923971792142422) (lf 136354475983000) (lf 136354475983000)) (node (lf 16980549845) (lf 8707601867903835865096) (lf 16980549845) (lf 16980549845))) (node (node (lf 88255274414891845003001860) (lf 102265051504698) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 106115557073053) (lf 1116978479696379928) (lf 106115557073053) (lf 106115557073053)) (node (lf 140202699612319) (lf 693632411363393550) (lf 140202699612319) (lf 140202699612319)) (node (lf 139104127525053) (lf 9445471634152094990350) (lf 139104127525053) (lf 139104127525053)))) (node (node (node (lf 13356032135) (lf 3293453) (lf 8781641052375011262484) (lf 13356032135)) (node (lf 499757) (lf 878304193998700596) (lf 499757) (lf 499757)) (node (lf 98531217821732469624815622) (lf 954855485617012776) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 8120999977) (lf 1112496871911751728) (lf 8120999977) (lf 8120999977))) (node (node (lf 99516339626131) (lf 3260741) (lf 8707854084876131860516) (lf 99516339626131)) (node (lf 106114751766673) (lf 1008922874092453972) (lf 106114751766673) (lf 106114751766673)) (node (lf 51132995510293) (lf 9298167921729048674362) (lf 51132995510293) (lf 51132995510293)) (node (lf 1144045712696787118) (lf 1153057309057876060) (lf 1144045712696787118) (lf 1144045712696787118))) (node (node (lf 120958896808084) (lf 3383707) (lf 9445723865418042146884) (lf 120958896808084)) (node (lf 12416622745) (lf 10470162504) (lf 12416622745) (lf 12416622745)) (node (lf 16846151899) (lf 1135043453861691504) (lf 16846151899) (lf 16846151899)) (node (lf 17249018101) (lf 8781496930589865377800) (lf 17249018101) (lf 17249018101))) (node (node (lf 6641602578041397330052) (lf 138551552606332) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 8523358271) (lf 92369446305832) (lf 8523358271) (lf 8523358271)) (node (lf 1843423) (lf 1062927584633184270) (lf 1843423) (lf 1843423)) (node (lf 9445881521099734106334) (lf 7305793436785970806798) (lf 9445881521099734106334) (lf 9445881521099734106334)))))) (node (node (node (node (node (lf 155655) (lf 2105473) (lf 9445615749340171108366) (lf 155655)) (node (lf 8412526040113757855876) (lf 810734803673841694) (lf 8412526040113757855876) (lf 8412526040113757855876)) (node (lf 12953575583) (lf 837764099160358956) (lf 12953575583) (lf 12953575583)) (node (lf 17248821469) (lf 1071955127135223822) (lf 17248821469) (lf 17248821469))) (node (node (lf 9740061028098481635332) (lf 3260687) (lf 8781713109969049321492) (lf 9740061028098481635332)) (node (lf 4094042157) (lf 954870335466537012) (lf 4094042157) (lf 4094042157)) (node (lf 1035941177349128326) (lf 1116985074618269736) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 8120770601) (lf 990890336124108848) (lf 8120770601) (lf 8120770601))) (node (node (lf 99516339626117) (lf 3227975) (lf 9445732855025110859812) (lf 99516339626117)) (node (lf 864788446912512144) (lf 1117009268907638868) (lf 864788446912512144) (lf 864788446912512144)) (node (lf 12544308434414017740820) (lf 1144019866924679232) (lf 12544308434414017740820) (lf 12544308434414017740820)) (node (lf 62129856946225) (lf 1112519964743286878) (lf 62129856946225) (lf 62129856946225))) (node (node (lf 6375596055) (lf 10470162571) (lf 9445795923012080205892) (lf 6375596055)) (node (lf 12416524441) (lf 138548935262332) (lf 12416524441) (lf 12416524441)) (node (lf 1810525) (lf 135802302988339) (lf 1810525) (lf 1810525)) (node (lf 8523849851) (lf 8707745983091911983112) (lf 8523849851) (lf 8523849851)))) (node (node (node (lf 1204363) (lf 70926889394241) (lf 6493947549655459119124) (lf 1204363)) (node (lf 1384489) (lf 878304193193394216) (lf 1384489) (lf 1384489)) (node (lf 4362543153) (lf 1144019868938387520) (lf 4362543153) (lf 4362543153)) (node (lf 7315693637) (lf 1112510064172433428) (lf 7315693637) (lf 7315693637))) (node (node (lf 1269899) (lf 3211553) (lf 9445579727140221845530) (lf 1269899)) (node (lf 3288719399) (lf 963872584167505978) (lf 3288719399) (lf 3288719399)) (node (lf 1695883) (lf 7084333445201925619756) (lf 1695883) (lf 1695883)) (node (lf 16846266603) (lf 1112510066856788028) (lf 16846266603) (lf 16846266603))) (node (node (lf 14429642899) (lf 3178845) (lf 9445615768031868780592) (lf 14429642899)) (node (lf 93091568025198314593337364) (lf 123154631360608) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 134705007206549) (lf 1035944469373550664) (lf 134705007206549) (lf 134705007206549)) (node (lf 2007251) (lf 8707502788712033533960) (lf 2007251) (lf 2007251))) (node (node (lf 999903581552427150) (lf 138551552508028) (lf 9445795936206219739228) (lf 999903581552427150)) (node (lf 1126003273486450842) (lf 1116987275252531244) (lf 1126003273486450842) (lf 1126003273486450842)) (node (lf 1135030266232520916) (lf 806241099449761800) (lf 1135030266232520916) (lf 1135030266232520916)) (node (lf 70926889607261) (lf 9445795890026731372552) (lf 70926889607261) (lf 70926889607261)))) (node (node (node (lf 4630683653) (lf 141304224751809) (lf 6936768486617095995412) (lf 4630683653)) (node (lf 101716705222821) (lf 1135014319756378152) (lf 101716705222821) (lf 101716705222821)) (node (lf 1597507) (lf 9371720695450234617886) (lf 1597507) (lf 1597507)) (node (lf 9003074083391570215076) (lf 999883785980239898) (lf 9003074083391570215076) (lf 9003074083391570215076))) (node (node (lf 7600842263877932630150) (lf 3211569) (lf 8781713113267584204826) (lf 7600842263877932630150)) (node (lf 131404458745999) (lf 1026927930309902400) (lf 131404458745999) (lf 131404458745999)) (node (lf 1958095) (lf 9150593961442522431532) (lf 1958095) (lf 1958095)) (node (lf 139104127590573) (lf 999906877402497092) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 12416393365) (lf 3309933) (lf 8117450201319434911804) (lf 12416393365)) (node (lf 93696104730989123072213014) (lf 1144039659006836836) (lf 93696104730989123072213014) (lf 93696104730989123072213014)) (node (lf 14430150809) (lf 1144040757645852744) (lf 14430150809) (lf 14430150809)) (node (lf 8389566565) (lf 7305604282303086018568) (lf 8389566565) (lf 8389566565))) (node (node (lf 15235063971) (lf 83572212760600) (lf 15235063971) (lf 15235063971)) (node (lf 11658900736126696718380) (lf 1035953268285292644) (lf 11658900736126696718380) (lf 11658900736126696718380)) (node (lf 105784551419033653416149022) (lf 1062924286836965384) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (node (lf 139105067180253) (lf 8117261024846317568014) (lf 139105067180253) (lf 139105067180253)))) (node (node (node (lf 4764852231) (lf 3547567) (lf 8191237155624174780436) (lf 4764852231)) (node (lf 1342130966965370924) (lf 1135014320024813612) (lf 1342130966965370924) (lf 1342130966965370924)) (node (lf 125908377182341) (lf 774711499716657192) (lf 125908377182341) (lf 125908377182341)) (node (lf 6913040425) (lf 1062939679261089828) (lf 6913040425) (lf 6913040425))) (node (node (lf 14161191059) (lf 3309885) (lf 8117450188125295378468) (lf 14161191059)) (node (lf 11216124826914795126824) (lf 126456924258376) (lf 11216124826914795126824) (lf 11216124826914795126824)) (node (lf 5704933395) (lf 8265006135112823734324) (lf 5704933395) (lf 5704933395)) (node (lf 110621361578709332299202606) (lf 1112519963132674118) (lf 110621361578709332299202606) (lf 110621361578709332299202606))) (node (node (lf 8043618172539944263818) (lf 3449251) (lf 8781713131959281877052) (lf 8043618172539944263818)) (node (lf 4362543157) (lf 1135043458626453624) (lf 4362543157) (lf 4362543157)) (node (lf 8255152219) (lf 1135030259722092640) (lf 8255152219) (lf 8255152219)) (node (lf 9298276040562678857908) (lf 7305703361494888349704) (lf 9298276040562678857908) (lf 9298276040562678857908))) (node (node (lf 99517413499043) (lf 123155772080195) (lf 99517413499043) (lf 99517413499043)) (node (lf 139100905971869) (lf 1035911484695953432) (lf 139100905971869) (lf 139100905971869)) (node (lf 9371954918371161129118) (lf 846754799298174990) (lf 9371954918371161129118) (lf 9371954918371161129118)) (node (lf 9445872510601273245884) (lf 8191147080333092323342) (lf 9445872510601273245884) (lf 9445872510601273245884))))) (node (node (node (node (lf 548883) (lf 70927023841345) (lf 8781541969884674048014) (lf 548883)) (node (lf 3154436131) (lf 954849991749959710) (lf 3154436131) (lf 3154436131)) (node (lf 17114325179) (lf 94568469889068) (lf 17114325179) (lf 17114325179)) (node (lf 7181492323) (lf 1153019920428040206) (lf 7181492323) (lf 7181492323))) (node (node (lf 9740205152083657170950) (lf 3178773) (lf 8707601877799440515098) (lf 9740205152083657170950)) (node (lf 7315234853) (lf 1026927929504596020) (lf 7315234853) (lf 7315234853)) (node (lf 40136939708425) (lf 8486466136592473571368) (lf 40136939708425) (lf 40136939708425)) (node (lf 13282196226605658472488) (lf 1062947930162167856) (lf 13282196226605658472488) (lf 13282196226605658472488))) (node (node (lf 7822230220957885309074) (lf 3162443) (lf 7231970450385677025328) (lf 7822230220957885309074)) (node (lf 483379) (lf 1144030866671910996) (lf 483379) (lf 483379)) (node (lf 14295916693) (lf 963875880890449984) (lf 14295916693) (lf 14295916693)) (node (lf 8657969261) (lf 1153057309192093790) (lf 8657969261) (lf 8657969261))) (node (node (lf 52228882915343) (lf 107213927612460) (lf 8781641079862801956934) (lf 52228882915343)) (node (lf 1531963) (lf 1008893187614048286) (lf 1531963) (lf 1531963)) (node (lf 1567305453124927572) (lf 806222407751811080) (lf 1567305453124927572) (lf 1567305453124927572)) (node (lf 8255266875) (lf 8191246156226359771144) (lf 8255266875) (lf 8255266875)))) (node (node (node (lf 1597587) (lf 70926084087873) (lf 8707556838504631844884) (lf 1597587)) (node (lf 2751782921) (lf 107213658587176) (lf 2751782921) (lf 2751782921)) (node (lf 141300197744829) (lf 10469900360) (lf 141300197744829) (lf 141300197744829)) (node (lf 59930162274341) (lf 1071938082557026324) (lf 59930162274341) (lf 59930162274341))) (node (node (lf 17985536004) (lf 3309861) (lf 9445615755937240875034) (lf 17985536004)) (node (lf 26941189316623) (lf 107214866874426) (lf 26941189316623) (lf 26941189316623)) (node (lf 1794187) (lf 8265006130714777223212) (lf 1794187) (lf 1794187)) (node (lf 1941613) (lf 1062952878165819452) (lf 1941613) (lf 1941613))) (node (node (lf 1253401) (lf 3293533) (lf 8781541988576371720240) (lf 1253401)) (node (lf 101716973625493) (lf 1135030260728823904) (lf 101716973625493) (lf 101716973625493)) (node (lf 52232641372183) (lf 1026943867054456904) (lf 52232641372183) (lf 52232641372183)) (node (lf 2056419) (lf 6051198663690790535176) (lf 2056419) (lf 2056419))) (node (node (lf 6510092319) (lf 107212853936152) (lf 9445804944504986124382) (lf 6510092319)) (node (lf 35738222026797) (lf 1008911879311720512) (lf 35738222026797) (lf 35738222026797)) (node (lf 1135030266232471708) (lf 1112496869227397128) (lf 1135030266232471708) (lf 1135030266232471708)) (node (lf 70926889492541) (lf 6493920524759159963662) (lf 70926889492541) (lf 70926889492541)))) (node (node (node (lf 13221568645) (lf 1157564759124410560) (lf 8191147083631627206676) (lf 13221568645)) (node (lf 6789194545579406164104) (lf 837764098019508268) (lf 6789194545579406164104) (lf 6789194545579406164104)) (node (lf 811075) (lf 9371729702649489375262) (lf 811075) (lf 811075)) (node (lf 61029808136231) (lf 1112519960179884058) (lf 61029808136231) (lf 61029808136231))) (node (node (lf 9731956873) (lf 3391797) (lf 7305703376888051138596) (lf 9731956873)) (node (lf 1071961176731410574) (lf 1116998270033264704) (lf 1071961176731410574) (lf 1071961176731410574)) (node (lf 13893165199) (lf 1035922479812231212) (lf 13893165199) (lf 13893165199)) (node (lf 1135037413930598572) (lf 1112519962998456388) (lf 1135037413930598572) (lf 1135037413930598572))) (node (node (lf 1270046982769172498) (lf 3285391) (lf 9445615774628938547260) (lf 1270046982769172498)) (node (lf 1515671) (lf 1117019160754192486) (lf 1515671) (lf 1515671)) (node (lf 16711950549) (lf 1135043453861691464) (lf 16711950549) (lf 16711950549)) (node (lf 7852564533) (lf 8781343808202534502408) (lf 7852564533) (lf 7852564533))) (node (node (lf 29140078370853) (lf 1135014318682636312) (lf 29140078370853) (lf 29140078370853)) (node (lf 103916399665309) (lf 139647641436272) (lf 103916399665309) (lf 103916399665309)) (node (lf 123710025195735) (lf 1152996279987888136) (lf 123710025195735) (lf 123710025195735)) (node (lf 141304224719037) (lf 6936714440123032567822) (lf 141304224719037) (lf 141304224719037)))) (node (node (node (lf 10134560903) (lf 3227913) (lf 8117459186528457113620) (lf 10134560903)) (node (lf 3288703013) (lf 954870335063883822) (lf 3288703013) (lf 3288703013)) (node (lf 1026937276495052932) (lf 7084333443002902364200) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 8121016393) (lf 846773490995847216) (lf 8121016393) (lf 8121016393))) (node (node (lf 46732801122323) (lf 3440961) (lf 9445615761434799013924) (lf 46732801122323)) (node (lf 97318524526761) (lf 136352529055816) (lf 97318524526761) (lf 97318524526761)) (node (lf 14430134419) (lf 98963563282484) (lf 14430134419) (lf 14430134419)) (node (lf 140203773485231) (lf 999920075568562268) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 121506572230805) (lf 3375485) (lf 8191246189211708604484) (lf 121506572230805)) (node (lf 4362543145) (lf 1144052856904466556) (lf 4362543145) (lf 4362543145)) (node (lf 6107586587) (lf 1035953266137808996) (lf 6107586587) (lf 6107586587)) (node (lf 974935) (lf 8781442887394336833544) (lf 974935) (lf 974935))) (node (node (lf 95119098552453) (lf 126456924700774) (lf 95119098552453) (lf 95119098552453)) (node (lf 9298023808194401697948) (lf 86871888166942) (lf 9298023808194401697948) (lf 9298023808194401697948)) (node (lf 70925010329693) (lf 891790796242968590) (lf 70925010329693) (lf 70925010329693)) (node (lf 115457138711704186634747966) (lf 7231970431693979353102) (lf 115457138711704186634747966) (lf 115457138711704186634747966))))) (node (node (node (node (lf 1138821) (lf 70927023743073) (lf 8781641049076476379150) (lf 1138821)) (node (lf 11342766215) (lf 1035914785042776094) (lf 11342766215) (lf 11342766215)) (node (lf 9371810785588751483038) (lf 864790094971142196) (lf 9371810785588751483038) (lf 9371810785588751483038)) (node (lf 15772475619) (lf 806241100255068180) (lf 15772475619) (lf 15772475619))) (node (node (lf 92919001391241) (lf 3375385) (lf 7305703371390492999706) (lf 92919001391241)) (node (lf 130304812916909) (lf 1135006071473012788) (lf 130304812916909) (lf 130304812916909)) (node (lf 745551) (lf 8486529186987256873000) (lf 745551) (lf 745551)) (node (lf 8255283307) (lf 1153018270220443696) (lf 8255283307) (lf 8255283307))) (node (node (lf 2080579607) (lf 3342667) (lf 8707709976285125509168) (lf 2080579607)) (node (lf 1532083) (lf 117657073221718) (lf 1532083) (lf 1532083)) (node (lf 14832804037) (lf 9371954901322555981888) (lf 14832804037) (lf 14832804037)) (node (lf 13577380161132323242032) (lf 5682236760618164142088) (lf 13577380161132323242032) (lf 13577380161132323242032))) (node (node (lf 122606218076303) (lf 13087408200) (lf 9445732873716808532038) (lf 122606218076303)) (node (lf 67624193450011) (lf 810740301567524904) (lf 67624193450011) (lf 67624193450011)) (node (lf 139103322218715) (lf 666607519627640840) (lf 139103322218715) (lf 139103322218715)) (node (lf 16980598971) (lf 8191345235418162102280) (lf 16980598971) (lf 16980598971)))) (node (node (node (lf 73733) (lf 116061638501487749844697152) (lf 6936714443421567451156) (lf 73733)) (node (lf 2751766537) (lf 1026913083346157608) (lf 2751766537) (lf 2751766537)) (node (lf 141300197728433) (lf 1144037461124431968) (lf 141300197728433) (lf 141300197728433)) (node (lf 134706081079493) (lf 1153002877058211860) (lf 134706081079493) (lf 134706081079493))) (node (node (lf 1215997190170861574) (lf 3162411) (lf 8781541976481743814682) (lf 1215997190170861574)) (node (lf 7449468943) (lf 107215269199936) (lf 7449468943) (lf 7449468943)) (node (lf 6375989319) (lf 1026915279751938092) (lf 6375989319) (lf 6375989319)) (node (lf 68726792429613) (lf 1071960077420576828) (lf 68726792429613) (lf 68726792429613))) (node (node (lf 3825410069) (lf 3277151) (lf 8781641067768174051376) (lf 3825410069)) (node (lf 134702322458773) (lf 1035953267949748324) (lf 134702322458773) (lf 134702322458773)) (node (lf 14967038163) (lf 1135030259721961544) (lf 14967038163) (lf 14967038163)) (node (lf 1859763) (lf 8117233999950018412552) (lf 1859763) (lf 1859763))) (node (node (lf 158336117375006) (lf 864774700667502616) (lf 158336117375006) (lf 158336117375006)) (node (lf 68723570860077) (lf 123154966773832) (lf 68723570860077) (lf 68723570860077)) (node (lf 53332690001951) (lf 990866690986631176) (lf 53332690001951) (lf 53332690001951)) (node (lf 114852675792889672658419804) (lf 8117234003248553295886) (lf 114852675792889672658419804) (lf 114852675792889672658419804)))) (node (node (node (lf 882795696851320965) (lf 1157563659344150720) (lf 7231970434992514236436) (lf 882795696851320965)) (node (lf 828759099802173576) (lf 1008900883859898412) (lf 828759099802173576) (lf 828759099802173576)) (node (lf 1859779) (lf 1008893184392626206) (lf 1859779) (lf 1859779)) (node (lf 1108016365720846534) (lf 806241101328810020) (lf 1108016365720846534) (lf 1108016365720846534))) (node (node (lf 1204243) (lf 3359031) (lf 8781442902787499622436) (lf 1204243)) (node (lf 35737416622121) (lf 1144021520621748288) (lf 35737416622121) (lf 35737416622121)) (node (lf 15101190289) (lf 9372062976718496792620) (lf 15101190289) (lf 15101190289)) (node (lf 69826572574823) (lf 1153057307447263300) (lf 69826572574823) (lf 69826572574823))) (node (node (lf 10404369013426501148690) (lf 3482023) (lf 8781541995173441486908) (lf 10404369013426501148690)) (node (lf 1466519) (lf 136348770959472) (lf 1466519) (lf 1466519)) (node (lf 136354475983060) (lf 1135023662652325972) (lf 136354475983060) (lf 136354475983060)) (node (lf 16712114389) (lf 7305649318299359805448) (lf 16712114389) (lf 16712114389))) (node (node (lf 88253503491431971867082756) (lf 107213659275304) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 106115557138605) (lf 864776900563173400) (lf 106115557138605) (lf 106115557138605)) (node (lf 140202833862863) (lf 666610813599121422) (lf 140202833862863) (lf 140202833862863)) (node (lf 139104664527069) (lf 8191093037137563779086) (lf 139104664527069) (lf 139104664527069)))) (node (node (node (lf 11208351879) (lf 3195149) (lf 9445624759837960749076) (lf 11208351879)) (node (lf 4094009381) (lf 107214061568046) (lf 4094009381) (lf 4094009381)) (node (lf 98531217821735768226848834) (lf 864783492264230952) (lf 98531217821735768226848834) (lf 98531217821735768226848834)) (node (lf 7584129097) (lf 882802288551682096) (lf 7584129097) (lf 7584129097))) (node (node (lf 10182981059645083369476) (lf 3178821) (lf 8781541981979301953572) (lf 10182981059645083369476)) (node (lf 106114751783057) (lf 139646433034307) (lf 106114751783057) (lf 106114751783057)) (node (lf 51132995625029) (lf 1144013269855240244) (lf 51132995625029) (lf 51132995625029)) (node (lf 1144045712696983758) (lf 1071977664975962163) (lf 1144045712696983758) (lf 1144045712696983758))) (node (node (lf 120956816408724) (lf 3506557) (lf 8191345268403510935620) (lf 120956816408724)) (node (lf 8120639529) (lf 92369446895656) (lf 8120639529) (lf 8120639529)) (node (lf 16846135515) (lf 1144039658134306916) (lf 16846135515) (lf 16846135515)) (node (lf 2023639) (lf 8117414143935113560072) (lf 2023639) (lf 2023639))) (node (node (lf 99517413499013) (lf 136349911965816) (lf 99517413499013) (lf 99517413499013)) (node (lf 4362592315) (lf 1116979579476443166) (lf 4362592315) (lf 4362592315)) (node (lf 15101321437) (lf 1112510063769780238) (lf 15101321437) (lf 15101321437)) (node (lf 141304358887647) (lf 8707709957593427836942) (lf 141304358887647) (lf 141304358887647))))) (node (node (node (node (lf 1138823) (lf 70926889590881) (lf 9445732842930482954254) (lf 1138823)) (node (lf 11745419399) (lf 1144001176099864606) (lf 11745419399) (lf 11745419399)) (node (lf 4362575929) (lf 105563585839168) (lf 4362575929) (lf 4362575929)) (node (lf 7315693667) (lf 891794094777851924) (lf 7315693667) (lf 7315693667))) (node (node (lf 756688309476966532) (lf 3195163) (lf 8781442897289941483546) (lf 756688309476966532)) (node (lf 129754989985965) (lf 864793392365174842) (lf 129754989985965) (lf 129754989985965)) (node (lf 1486246157188972610) (lf 9150620980841263448104) (lf 1486246157188972610) (lf 1486246157188972610)) (node (lf 909419) (lf 882808893070671932) (lf 909419) (lf 909419))) (node (node (lf 84023517438318590189256710) (lf 3359063) (lf 8117450194722365145136) (lf 84023517438318590189256710)) (node (lf 33538930286613) (lf 1144031962425442390) (lf 33538930286613) (lf 33538930286613)) (node (lf 14295802005) (lf 1135012667536048192) (lf 14295802005) (lf 14295802005)) (node (lf 1007667) (lf 7231763262812585050120) (lf 1007667) (lf 1007667))) (node (node (lf 855771350710796430) (lf 126456924602470) (lf 8707863122861712195676) (lf 855771350710796430)) (node (lf 138001394393243) (lf 864785696119324716) (lf 138001394393243) (lf 138001394393243)) (node (lf 139103322218709) (lf 1112473779482869768) (lf 139103322218709) (lf 139103322218709)) (node (lf 16846250171) (lf 8707863076682223829000) (lf 16846250171) (lf 16846250171)))) (node (node (node (lf 172037) (lf 141304358969569) (lf 8191093040436098662420) (lf 172037)) (node (lf 89462576903014139050622984) (lf 107213658914856) (lf 89462576903014139050622984) (lf 89462576903014139050622984)) (node (lf 1153027620231151800) (lf 139648446742640) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 1099008066820260036) (lf 846761396367941658) (lf 1099008066820260036) (lf 1099008066820260036))) (node (node (lf 87420906365063) (lf 3326251) (lf 9445723842328297963546) (lf 87420906365063)) (node (lf 105015240155279) (lf 963877535526600768) (lf 105015240155279) (lf 105015240155279)) (node (lf 6375989263) (lf 1144008871808401452) (lf 6375989263) (lf 6375989263)) (node (lf 13429788191944845590572) (lf 1112497972765573188) (lf 13429788191944845590572) (lf 13429788191944845590572))) (node (node (lf 10268893333) (lf 3309929) (lf 9445732861622180626480) (lf 10268893333)) (node (lf 9002839869819446395028) (lf 1117018061242564708) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 14430036119) (lf 1117018059967332424) (lf 14430036119) (lf 14430036119)) (node (lf 8389599349) (lf 9445399573259522048008) (lf 8389599349) (lf 8389599349))) (node (node (lf 2617548835) (lf 963853892469833752) (lf 2617548835) (lf 2617548835)) (node (lf 68723570810925) (lf 139647641436232) (lf 68723570810925) (lf 68723570810925)) (node (lf 52232641437727) (lf 999897532694511624) (lf 52232641437727) (lf 52232641437727)) (node (lf 114852565098911132447113276) (lf 9445399576558056931342) (lf 114852565098911132447113276) (lf 114852565098911132447113276)))) (node (node (node (lf 2617319431) (lf 3318163) (lf 8781496937186935144468) (lf 2617319431)) (node (lf 7181033507) (lf 94567329038380) (lf 7181033507) (lf 7181033507)) (node (lf 11953868501719538221060) (lf 9371954882630858309662) (lf 11953868501719538221060) (lf 11953868501719538221060)) (node (lf 9076870067985174806694) (lf 990882084149420068) (lf 9076870067985174806694) (lf 9076870067985174806694))) (node (node (lf 5570256915) (lf 3522871) (lf 8707709969688055742500) (lf 5570256915)) (node (lf 62125695672361) (lf 123158389325896) (lf 62125695672361) (lf 62125695672361)) (node (lf 15034073232) (lf 1144009971320029230) (lf 15034073232) (lf 15034073232)) (node (lf 110621361578709332567834702) (lf 1062958375723958342) (lf 110621361578709332567834702) (lf 110621361578709332567834702))) (node (node (lf 120407194820755) (lf 3506547) (lf 9445723861019995635772) (lf 120407194820755)) (node (lf 2023591) (lf 139647305891952) (lf 2023591) (lf 2023591)) (node (lf 136354475966616) (lf 1035945569556414550) (lf 136354475966616) (lf 136354475966616)) (node (lf 16980549813) (lf 8781388844198808289288) (lf 16980549813) (lf 16980549813))) (node (node (lf 88255274414894044026257412) (lf 105563586388032) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 139101174472877) (lf 756688307798474776) (lf 139101174472877) (lf 139101174472877)) (node (lf 140202699579551) (lf 806229005224329230) (lf 140202699579551) (lf 140202699579551)) (node (lf 9445872513900345131228) (lf 6936768483318561112078) (lf 9445872513900345131228) (lf 9445872513900345131228)))) (node (node (node (lf 7305658333200028598407) (lf 3326221) (lf 9445723839029763080212) (lf 7305658333200028598407)) (node (lf 7315365933) (lf 864790093830291508) (lf 7315365933) (lf 7315365933)) (node (lf 98531217821735768159698950) (lf 1008898681950765096) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 6778593321) (lf 891809487940640816) (lf 6778593321) (lf 6778593321))) (node (node (lf 117110136283283) (lf 3293509) (lf 8781641061171104284708) (lf 117110136283283)) (node (lf 106114751733905) (lf 1008922877850550356) (lf 106114751733905) (lf 106114751733905)) (node (lf 64327672045589) (lf 1008911876090298432) (lf 64327672045589) (lf 64327672045589)) (node (lf 1144045712428351662) (lf 1062971569863491678) (lf 1144045712428351662) (lf 1144045712428351662))) (node (node (lf 1302559) (lf 3408255) (lf 8707863109667572662340) (lf 1302559)) (node (lf 16711622837) (lf 117658214334550) (lf 16711622837) (lf 16711622837)) (node (lf 14967070875) (lf 1144050653250650224) (lf 14967070875) (lf 14967070875)) (node (lf 16712114361) (lf 9445579717244617195528) (lf 16712114361) (lf 16712114361))) (node (node (lf 8412526040113757855906) (lf 139648446849150) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 4228341791) (lf 1026913084487008296) (lf 4228341791) (lf 4228341791)) (node (lf 17248821471) (lf 1062947927880466446) (lf 17248821471) (lf 17248821471)) (node (lf 9445881521099734106302) (lf 8117450176030667472910) (lf 9445881521099734106302) (lf 9445881521099734106302)))))))
set_option maxRecDepth 524288 in
private def p39774 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x192607892548bbf1dc416787830c920e2c1c28a41003e005c04f85df0a8a2af4588882f162d22d64b388b48bbf1dc43c1837f07160d3c1a580a7014a00ac01380170222156423585df15162bf44e08add01e2045c0428f331376284a2efc7710f060e2c2ac837f070a0d3c1a580a7014a26cc2ef8a7f136a206c08b8a9b248e281a2efc017005611ac01387710f060dfc1c58111070a0d3c1a580a7014a177c55c89b7156a03c408b8085137a282a4ddc9bb0351177e00b802b08d6009c3b8878306fe0e2c088834f0696029c052882f10362a9c08b85df141e491c58645df814e029408b80f10bbe2bd450f8085137b06a479989bb8a76494a2efc7911002177c50c49b3804e005c08884af014e029492085a7022e26cc4dd80f1137a2b4c50e881b0352177c5b649bd904e162c4de8ab493772c244138ab893672a5c4138a7e859f29043aa8759059e2a3433f8a82859f00a43ac80170eaa080c3ab8753148212bc013801f136615242a6809f0b4e044416789bb138b2c0433f8ad8937726ec0e989c316862b84078858b137b021479b49bb937a270c33f89ba937b03c481e8f2f0b16021457849b38ea6290458d89b31622208c58b49b38eaa2c4c0e9875715f600a43ac80170406009c00f8555022226fc04f8adb01e202147974649870a0e2c32485450a9e2af44df81b1162119264d9838b070a19244de8afb157215240d88afc93670dfc1c58385136a29fc544854903622a2a324c027002e0dfc1c58111070a290400f8649154e03c44d98549013e365c0428ab515ba20bc57449b3869e0d2c05380a5157a06ac0cf8a108c930e141a6834b148202944d989c5157a285c324820b14e20b4c3798b1710322c7a4e2ca41070a271455a86851595271600b801f0716027c2a48a4113662a9c078802706fe04441a7834d06961dc425380a7014a00ac572872f0cb624fc0d481b115ba493450949b39366009c00b837f071604441a7834b014e029458a81a913892b962a48aa715ca06c45998819164d2b961a58349014e0ea400b801f0716027c2a4837f0efe1dc452080290ffe200437985370e76184410182cf105e2ab453a820b0c912a9e1c58385136e26fc2a48aa3938220bc4e349b3841a26cc3248aa3142f0d2c1a480a7154e0ea43ce8797163e203c58d49c5803e005c4e28a1701e2027c572924d810a493258ac027002e0dfc1c581110056007c92889c5162a03c429d809f08d62b9492ac0851e66494e2468f34a4a308344d9864915460d3c1a58349095e129c05380a5154e0ea43ce819f0bd52a8e1a58349014e15243398add1546206c1d4879d15e926ce1c28673156919263a8830d07161dfc1c283650056005c1fb83ad068e235c43488cd064e0c9407881cb039e074c4df89b31386152423592410d8e1922520ca41147a1dc49288a350bfa494c51483850f061c8c3a99227148a202c52452538ee2209440c8a4514921d4c3c8878306962002928c771105e208c5148a45070a255e3a9878292ab255c4aa412182422002927c3e102f1048625784a7014e02940158029003e005c2f18121033d493605380a51e2a3ce40c78f2c859f005c015846d13822bf45918a8b15ba116c0e982cea4972b3c4178b2aa49311d483a489b90ca226a923c5df0351491618b87730f3a1cea921c2b71f250cee18a833a867f0c5419f52419382273441389b6a47f448c3d6911ea47b051404f523b8502435291cc2810d321af291bc97d123d48d63c887fe859f02147aa42cd859a0d641675233a46603d2112c1c5044948ce47e8893929e224a3f3c57902c90ce618a83388fc71f9c39187e2a4630c5c3cb83a6a45f1cbc320522d862e0e828efc34723be23aa321c775043a186432c44458c861c943244441888a0d2c22051d7801600042b1849f015e475c487522b9a2e35a44158d6ca4530d2c1ac82549afb34746be880f1afd489e4218409100148961c38256927f14ec242468d91fe1a3442fc85f127d250e4a188fb92c623ea243c453090d488e3fb86010dfa12b42f0425984321972129c253069a0962090c1230242178c2578032a4430294063521f8442184432c521d80820a0c90dc0ab24330b9c90bc87712da231a90ac0a5018a031c04e809b025210441c391bca3df12448f752138e224832908c96b116d483e2248627007a118242ec0ab10f2217447d8460a41b189c35d520b815a1644904c87b240f253c49652058eb61cea45ec85f1179480e0188029098e480635184b2a3ff0124224846103be47f647f88af927222ba8fdc57b0e7547e635186ca917325b445c51f7856a02ea8fac0bb2397472c45c51f3899213728f8c57f0965471e02091c7015547be030808aa3db1a7c1568264a3d70124119862d03b547a629987211242479e4b9895a920725ac48151e58e0e1aea8f1c6990d7547861a388cd23bf25f446b51dd849202728edc1350369476645b91d792d621d28eac0670175474e26384dca37f10543c891bea3a321d4440c96b1101473e4b5889ca39b227c8e5c96d110547264a3893910f9471e0ed91c590f222b64b188aca387132406351c189ca14ca8dfc7730bb220ec40051bd8eea08641b151bb89aa032a8dcc2210cbd46de8db8d790cf2327a8dbc6610cce328a8dac6610cca35228d9c2190cb107be1b383ad0855078e0f181ef0065) (ReplayFast.packedGroup 6 0x268653f89f091ab10144d043db82420f6c1c0837714fe2354204844305fe261a46ac12107b60ddc5188a7f13ee20444ff43db87b6235409049cb823a139429a48d594622b3c3408ab487b70ddc090882b07b61dcc51688d5043223545768773094e00ac00f8a7114362794242854b0356272a4f2ca0f0cee2cfa4d2c3e90d952356576866b169d0f6e40c882b024228c45b4437782420ddc5188a0286ef23541f089f102420e041bb875b0bbe23541f083da9343085417982c887b7279441489f686ef235409083df002e0f6c01482050702295c12882ff13420ddc4abc77112ad0dde1bb89a494af12c4253835906be085410c86fb246a2a9c4ab8b5716d2205c5954a3d8a76178a519c50b0e75235609088d514631dc4516c38912ad289620986fa9407280c5938a8b16ad280e9258a0310522b0246ac121145a2894595881711aa2da2512c121154e280c4148a25158128b60908b2716ae20b45538acb144b0e04204843e940720ac4168b2693bf0d641a582569337051408848d596ae492c1c08409087a0bfc4d247838ee20e243c145df8ee21e0a1bbc829133504860908377105229d451e437786ee2b64090437793be04840538aa306ee177a467c40f14ad0dde05380a50bfa06842a5855101da04040a283770e861d14542437786ee005c015846b0ed2029c53a8a31145a28cc5128a0309ca047419388631242470429a8491091a060c7a24327861a029c467891b064e14141d5858702f1219e43388d486ef0ddc1b68a24955b0c341934aa38242275657d89d495371dcc3c887fc946b25cc48d4a298b4205da4efc12113be28a451a8b6d103a2d7a51ac121145220444048b5a9453048451a89df145229fc4ff881113e129fe2d180a7249d29d63418a7e94931dd45074a2993be0484514881514921a1c57a4a29957a28a252fc0a7004e005c086811107ce05e2522c5fd0341277e51a81210ee629143c88a5f0bee168c53892271536277c4158a7494bf048451a8a450bfa297a53ac1ab138d297e3c88773244e2004207841314be28a44158a3c94bf2a8c3ad87df0d8e2af44158aad14be29d255ec68315952a8e341867d16752a6e505882b1431297e12d8a5e952f2a5c410881d15952a5e5ad882b15a52a46221834d059129160908a91103a1a0c5224a91947a048453fc68715d1264e12d899294e3029c05285d90341295e05383170f3a0ea251ac12114fe28d45488a7114ae2af43c88a9707be1f8c3f0875f15462a6a548c1211052204c5af812114e22a440908829146a29fc0538a5f07be2bc40bd89f0946b048451a8a9715232a440904ab384b62aca51ac121146a29c6538881d10522cba51ac12114fe2b741f08a3515f71a0c4f84a35824228d44148a3c95bb09b456c8829103e204c56e4af1804e005c3c887e10eba2b963af811095bb12c45af8b5b0fc61e443658adb8eb61f8256cca350d062c9a553caa7157b2ccc4088b26954f20a44098b5e94ff048453f8aa6957306b45054aa78ef2157a1a0c315068129fe090851b0a2e29fa551c2fd13352a6e014801705361b1c1014a89862a0de419e4a7f814e29fc0ba8a89105227c2544c0a702ea279253fca7f0b4a1f744ea8a8913ca20b44ef83df13b12a2654483db15222a5e560882b164d2a464148a8b905a2b2a544c26d0052005c0fe867d088a27aa53fca7f146a207c5224a839376259253fc68314e32d6c40f8b26834b146c4e241a183420d6c0d24a41836a0b3e43b896d114d048609082cf15d9285e43388f2940f102422142cf82420b3c52049cd8c0616a24e2c6030b4d247e5678b65104a2d5a434c6110c7d0b3e3428b56824304841678a41035214b4253802b003e121454186731522192433f8a8c8c931dc43aa8a0f069a1e0a0d4c7710eb20dfc3c14121859e14b43b88a41094e00ac013801f002e0c740d487830eaa1d5c23881210aaa044404f8485138a21a44e1864915c121a633f867915d104863b881a90f061d543ab87531482285c0908b0910462c0a090ca41059e1dc40d487830e7a1d543a9875700520c7400b8203142e281c39181211686208c59d4121895e169c29687710cfe21a4578880d15ea1024090486983a60da418e8027002e044443489cd1046271a434c30d0ede046c0788329207a23342f78869123d281e5038a17964619fc56e4a07940e209c5a1867f15e128464b98898940f12bc2d3802b002e11c455c8ac1158a2b4c0e9858b21ce116c55a495990d22564390491f923e47024dfd237112d26b64dd889883530e2c1c282cf0a5a1dc452081a90a9e26b44df8673094e007c0158485069a281a507c6110cb5281e3428b4b0cb6184433f8b3a937f2ad40d88adc935b2a8c4db41a9859e14b400f80170716027c1c28a41063a009c0888559035226b24dec8ed137725cc46749ad935a029c2efc60302ed06a600b802b08d606a42ef8ab8936b1e7440045df869e0d2c05380a50356067c50741a9823614b4253801f005612141a7834b06d21dbc05380a50ea203c492a8ab50bbe17f40d48a0d07f626ce1b4830d046e08bc8f0832891af21a446b83468bbf046c1a7834b0ede029c052813b1e2a3cb444b8869123e47042d8818f03522832167c7711482129c0158027003e005c167878307160dfc2ef854f0a9204442358afb151226fc2428adb013e)) (q (ReplayFast.packedGroup 6 0x24de37285cb129a253c49b4a8581b62a14057452391f221b2238c0550a4618f423852bd899a12ca94fc577253d4abe22492ae947b132c51e52bb894616a215dc2bb06c5254649c8950a573187495bc6990502287295ac7eb0dc907360e680f2a5670b0c37d446b809e114428b846aa563112c24792af85020242956c06f00e20d8a955c281015d4aa6230894392861aea439c8e910e540de01f8041206d251e43b80a8814702a443e8939128e0a0436040a18142005405152a788a2145c02a846aa54b181c26f52a38f6a16428f3c0611605081e1a3872123ce23620ffc207003607fa063c0a500ee0b1406347e58eb61f92950c19106c54a7e2ba873a913b22744b5929d914a06da47ac8bd1145237e1a388f511bd227e4b6889ea53700b4088529988a211aa943c0a50afe065c94352978476023a753c86d10ef25b443b4ea59d4a3a9c1b1529583e2094a949c5fd09bd4a4622a84b2a51f17f426c528d88a20154236528ba28e1eb48a75289806e49aa937d26f01512c9e0538b26925b24b44a788fca50f059401080c4a50b1e6c40052838f6a1af2940c037047602ac90b82ec961300dc584527fa42e0ba293ec06d0096026293dc7f9058e1bf2939c40724e6069a5ccc23b17310e9618b840d074949e624b87b124ef17d42c85275862e0e92939c34f087549c618e8110911f227407a896b111d49be43b896d10da49aa936c4e90e7549ae11d91ee92b7256c390526982aa0034134526780460802932c61d0d750246021862710b9023e0488001011d498e1ad843aa4c321ec92fc8a90375497607b889192c6224292dc89d12d623da92cc21505950e8e18b83a2a4af029403680cf018949560d9889d12d62292599c7f71665494e30285aaa4a312cc927c6ab0d521cea926c421036d492e228804f08d92846101832f06c5246e508891aa48f00bc2595241825e043290ec7f70df9486e3cb83a2a3ff12cc8a2c4570e7544261c1843a9b2f17bc2c84b6d870210f25b4c32f02212d9624b8a8a96bf180426f4945928a0f0c472c94f11c92d6e1c983c290ff23a443f4afb892e2bea5a7c5170b5122a64a788a89697231c17448b7916e25ac462492992da24a2599c5ff0bcd2cbe05380e50fcd2cae21482e8964f03942bf8164963f00dc05545eb8eee1dcc2f54b1b8eee1dcc2f04b178c4e18b48844b1586aa1cdc32c4b118496027a586c03d0c5a08dc346c68d08c12c26054887510ee25ac4b6889d10da0544003808a960700dc0454afd943e036c54248a1929e228257dc39302a51f3e027809e8f8b1f143e7873a95e308cc90e4add85162ad256cc7b505221af4560d1c901592af62f4892e95730c6c18c8032956b02a48e486bc956708c40eb4a97851629ea548c939128e1af253dc0370476486a53ac12f0362027c11382ec919724e44654a65808629d2522c0530a4a11aa50fc03f0151287601f8a13815e472435d45e99272251a2f2c5e909461792505c4a5095a178a4dac773081e26d2400c7731001281e072803293bb0e2412b49d3862a04041be833c87430c5c1d0491f952e247a4e0c62d23fd26de0e091c6932718b40ef4917922e127a1d0c40d0741264643c898d811621be4b1886e930f27741db89d89093264c4c38a0f109226424c3ca0f131a26dc4c984b1094e18042208a91130e281c37e498d936e02944c9898d059a29ec5078601088227ec1ee83cd156629924dbc98d014e02940d089c09327264c5074327900e0c9a4c9ca4513a6264c4e985d5136e12bc25385e7156a284c505881b143d274e3048a0e937b26f455649b7941e29c44c689b7107618044e0cab5143926de5078a71132726344c88abd1439264619385d490c705dc4e943db90c62b041ed89c090c7264443189b6932306c455c498d941e2af456c498787020e0c56e8991130e0f741e6899313192b7600b801f014a027c06a4ad995ba17545228ad914162864405881d143e286c204838508852a46052840515212b765228ad915ba282c3008ab495bb29144258601156a286450d868114190e6e187839a948b029c0528a4495b318242ea8825101e2b645388b5e95b318242ea8825157a2862569c8eb12f725f44bd4acf937a10aa55ec5fd156b029c0528ab5213606047f34ab5814e02940c1818b1f812a9e2b6818f02a12a8e1ad84428bab17545074a8b81b605424ffca57015517562ea86032271175605390a10ad202947f68181154625b444185d50002001c54545d5814a3fb4015801f094e02e405b84bb097e0a94898913f13fe17542424aa38ad221dc44f80a90006054247cc96d11f128b605380a514592a4e43a80a8951702a4542c15114ff473c43a4a758152117c52bc87f11d22402516c41105920d740cf4a0f894e1362501c90712c622124ffc0a51fda12c425384c10dfa45124f2c281138f12ec03380ad1363474405c48f391e623d44bc49a1828a026a468c96711a123860788aac90cb25f44704863835e26c21edc1ab0362284a1bbc2190cb50c9e1bb83db13422b2c193854f0aa22d5c4e3881516be46fc0d58a18864f0f6c1bb83270b4627c2193c0a713ca05dc4f283db06ee268456580ed1606029c0bc8a5f07560f9c2aa854b15262d5c5748b1706ce1d445568769102a139419388d316be218c43291bf1242247450c89cb091a141a4f2c3db13e1) (q (ReplayFast.packedGroup 6 0x654950456f8ade15c4282891d121d28d69c484b28a6713942998505146a24829e9c29504014bf62b4818125fa05429e8c023040547c692791f0987b1eb461e53cf828e04fc1b153cd8d320a0413491d901594f2e8e580bca743114c9d053c9a77e4f1e0da88879152221a9e2c881277d48f6025923ca78701f41b153bf897e4efa5b2c18116ca02e29e0c0db01e94efe0c580b8a77b0394025851b028a04329adc45726b54eee29b84f2a773123495753b780ce12ec9dac181276702e49d8d1d101514ebe3eb85270b594eb635191f1814e47c249cc40d12714eae31d9352a75308dc8f753a780b602229d2d38b01514e8e09a8088872b0e541cc8206a7431a8c95e539f94ae4b4a9cec89310f54e6e14180aaa7330e04128418f897e063c05e5397814e039408581e500654e56085876502194e4e1418233136d4e461bd833a88ef12e43268476a71f010c141938d8c5a02ac9c5ca5708c14e2635393878d4a1cea9c2c04326c70aac9b191d4a7071d8c1a0538183fa080431c833ca6ff11ec152864b0df54df613c92e0a6f709e496c52e18d3e0704970537984e61a7c58f937790fe245a9bad29f0e761a9c259537391b224d29b8c45109654dbe34f88d8a6af4d5c944536d8a7213ca9b5c22701154da62498522a6cf039c2794a038c764a3208ac4bb0c9a0adc23d8a0323a9043e08a8019021d4d967538b02a6c7220c43b936184e602aa291c037046e4c442918b02a6bf1b0c259535d8b021cea9abc86d10ee4d5a9adc6c925231f5c3e3929f25221cea9acc28326a34d44944535784e62c7a9aacea701514d4e35182950d954d467538b1ea69f13f4532497d92fa21d29a6c4fd01e94d2e246933aa69347448ea534790ee02ba9a2c1c123d54d0e3e886c8930721f443a88bd1102260a9a0c00901754cfe02081c1015e4cf68ec91eca67718b4230533989fa117a4b9c973110621dc05653378f4a1b2299ac875015d4cce02a863b08dd4cc68e880aea65f215c42a879110094cb6207879d10094cae156870b14f54ca63088658a64f20e43f052578982495a965c4b925954c9625286caa647476413248ad915a21e405752e589824b92990c61d0d954c7e35386a5263b143428e873aa63715a40aa53198ac6163a98bc901262b21fc0545313920623da988c62d261f124c230530d809e4c2e28f9298928f251c48253098eba1f82983c12f09ea03d2982c90310d5496e92d8a8aa60701cc04d53018fee178297fc88101714bf6450888701714bee3b0852aa5f31eb438986c0a4b7496c96952f78042026a97ac1c104c947c626891f0a5e71d8432052f180e600ca977c7ad0e261af2976c53b09054bae0088264a5d322544a052e7924e163a972c05b23ed4b8e33b867901154b8615b8264a5bf158c48b52dd838a00ca96dc56902a54b6601f80aea5af014c23752d5893a164231ec6350c7a1cea969c4fd08c94b463aa92cf8c221902966d1cf0ad205440078894a597193423d52c9809a092404c52c781ca0592962c03701514b0e34c8894a58315b44b352bf80b602e2943c28b163d49ee2668484a4af016c911c2b70175487602d80baa437133c03c80caa42b21d444082ab017947062f391b58f3a103c1d14b0d856a4752542c18f154e093600380b8848b091412683629397133c03c80c4930702ec004826492fb22044b9c2ab23a925c615580ba8d1b1124346496d80da48524b5c49316192176021885c92cf00fc5424091889202424b1c4d12445258626a927a92bf134490e495d8ede272a49fc4cb127d117e224845e88c7112423144658892119222ec44908b9118622484608a631dbc29845338ede14ca4adc76f23811dee3b4877a8a6b1dbc29a47f18ed61fc23f9c76b0fe51fbe3b587ee88ff112c23f4477889611da23ec44b08f911ee225847a927b198c8da4325861a0c92194c30d065111e6225847883df0fdc0f74939862e486a474c4d3250d23764b388dc911b259c446401391d2004a45fc8e9117d22c647488b0911723a444548d992da2362491c93d1245247649e891c921b24f4486493392e6256a070c97301c124564b9897091c725cc47148c192fa2302489c9391305239e49c88e6823f258c08f485b92c6216a483c963120d22564b5889490b325ac42c491192d624ca390c9610e41243e4af872091bb2574390449f922a127a46dc913093d2366488849e912b243c24f434791ba0d1a446c8db068d218646c8346823f225408f40e1911a0382009c8610025216e42d801290b321640095235814e02940d051d5897647521bbc77506ed489e3b99234a43f1dcc91347e7814e1f9a907c775243d09663ba825882cf029c0b34163814e058a0b4c0a702d105ae053816aa387124c907448b88a6122a241c453090546ee05291ba8197029406547fd8ee61ff21d4c31707510e9e18b83a6900b1dcc40247ff8ee61ffa0b2c0a702c913ce22a84f290071dcc40140eb863603aa19ec3150679196e3ba865aa3731dd48dc465f8eea197a32bc7750cad46ce3ba91b28cb31dd432c465d8eea1972244c4530911121622984848c37115c30d446988a211a2237c45108dd11b6228846c83930c640e440c9814a0322062c0a501892c5605291c28a831ddc2a0447188a211c2063c4d5018d29163968b14929f1144522494d8992495a090c8070241) (ReplayFast.packedGroup 6 0xbec14f55558c5a4e92aa9c02d0036044294dc05125360812aa8c53b0aad553e2728504aa93101caa4554d8852445a95ec4532579552e03c84cf090955261c1843ea48f491c0b453d1802a4f42aa3c4c509b5551617e8440aa8706040a7554190f223eca9fc049262154f60288111005a080aa9dc441071954e60c092bf092e0542a9bc4bb08f154d615582e497870a340574bc1976e2f0422d8bc2aa6705cc08755318e861deaa97c59f0eba1f7aa96c5d92a5710544015529aa523f443138fd8aa5318b43149002aa4f18f4a82c05508dd30266038c05075a3022643d505190e19a46415525852a529297fc05b25fe022a65eccbb196e19d465e551581b600fca8a8154aa470a04a8855218b6e14caa8fc0430155547602d80611be1546e3ea85aeaa3308cc64c4a85a39e220425f8a84831f063c553888300064d1a9d2c0432749545e093803292d711244b555159142544e43d80aeaa23544488b828d21a95446143828321bd543e02d80b6a9ef219c3904d2f9a5e31fc33c8d32a9eb53dca7a550d847608cc7ae550b895a1b22a84c86712f1541e432896eaa0b1a0c3368d44993f19ac3408685193d540e02189ff93fe117aa80c7750ee61bdaa7fc06700b63d9aa7ec05b011553ee03d8486a9f30144085485d889221728e6c4a9095e0d5c03f8ab8954f063c8e68aa69dbf37fc8ea8edea8c30144087810d062a5182a7bd4f729f21a1433b8c9aa9f353dc651867f1ae553de34086870cf63262a7ad4f529ee34f433e8d48a9ef19e43418d3ea9eb32146438675190153ce2299437127e01e406a54f1898e13624d8c05b136153be1e283c306ce0ca2a76c28b0e0e1af2a75c17f0bc553a61268150a9cf15a40a854e5943e538e904858ea9c301cc24254df80ce11eaa6ec4110595536e14580ac874b1e5c1d254d98136027410a8140a9af481c2ca54d58992136aa69c7eb0b9511e60338478951715a454554d1925a163a93ec195032249f20a1c143299f0cb408554cd8d3209a2a65c06108f1532602180a8a98f135491054c5813e153424249ad865226b409d54c3835207f2a60c2210cb152fe10a8250843700cc55c821b06c552f63c98795096552ee32294b980a64c2aa5bc01500460812a5ac2e501160a9402c80caa9670ab413354b1808218a450954af8f2220ec3ef54ad87b210faa55c079099e4882a54c7870fdd529e3a48371077623824e9c3e713a50e960ac83a4a94b1a8c36654a38f2220026cbc5631b2d52862b9949f89a212caa4ec04129370a3c0555499800202a2a4bc0ab00124d92a4ac28f292718a48e3548188965202a3bc60528ed52463d285a694171a443d286cc8bc3282c2f084150ffd523e0998532a91b1a8c364535b8d464d6c2595423a8464b1aa45c4ad0d954e8e01c93a2a913142c28c9388a603134498052ffa5fe21aa2c6c49f240e16329c3c6d10d961e4c9c3548790b621e2a42c2a50191520e8e89256916322c44a45481a5961a4c46d40e181c22182a3fc7f70bc926de13c89b6a8fb0704a3dc23704f2471aa3cc06126ab00dc9aa54778fa2169aa3ac63b052a11bc98f86caa8e721f443a88af120611ec336866103b551c601b8a12a8df4724055546d91022312588c143162151ae25f818b017949462299250a55311243138711255151a6010809ea8cf15fc0d35465897e15b49df888b122d2c9e0cb8b26a8831d8ca2054638382076aa30c0e306c54f7e15293dea8bf04bc08851fda3fa076aa2ec03301fa0812a2dc27527f94dbe25c936ea8b321cc0455457a6261182a2ac007010d514e308873aa8a315f42bd941aa5d34ba435d544f8e22478aa26c57d0965512e024862f08c9512603384bb0171236e48388daa88f14fc2425241807a117c04484f5248151162f881b6a88724ec44593bea88307e419d543f8b8e14b42425251899a4942a1ec2b5017950ee1558262a8731a64132496d899e01cc243896d090950de039943588a624fa8fbc4c123ed50ce15a91d5110a241c96554318f5a17d42ca542f910250b615b91d4a85723f4480889310e6509ea1380f4a8531e4c39d5427800e0222375c5730a7617dc24586eb0bc1004e009890108c1509606d93d68f3b1e74207c40f0ffd508e2068168a673011c99c542180fa1964241541f831617c49e4541d8b061604a0dc6310c6e1ceaa0cc061007212449d1941790d6505648192caa8274c649df888b126150464a88888a81f12eca06c181257d03be07781dea817087430c81c8a4fb01b406682bb048a49f2a04c5f70b4d4fa630e91c6a4fb050c93e51e58d2647920a4c04f08a2492c94c8631263e4fa498e4141829205041b1540790ee287a8ffc7c7271247faa02c87f143d500e3ad8640a803287c43e85e927f94ffe25e8894a7fb1a6490942bb818a0aec91053fb86fa0cf29fcc45b158d4fde01680d704060c7407953f5835a03d29f9c2c5058e0d8a9f8c51327114fbe43a890310fa22f4965800923d94fb62b985f70b514fae0cd819d06c50aee20882baa63317c498c53e98b0612ca9f3c16f01ca05a29f2c4b302d21e7c1d153e390da4f8643b92c4a7bf05fc06553dd839a021a9edc0a910f221bc9d453d9806e02a443c88fb238507ae0f58032a7af060c2b68150839b073442c5355a6aa4e8a5b4c14716d14f5634f8264a54301d403b83628ae3)))) (q (q (ReplayFast.packedGroup 6 0x12c44f583e307d2579c5468b43158a0d9c3a584af055629cc38b832503961b2414e471787a62aa41fb88cd10ca1d9438b44af93d6097c0538017004e02944ce80d508da401c02194c910f223ec23284f5095e266c0bb44af895e271245ac25f0baa029c0528ffb214e0aac53987658302285212fca2d14b2097c14a8b3b133a0becaab9619146d097e5168a5904be22d45629231151a0eac5168a590eca586a45aca2d116a296212fca2d14b2097c56288b585fa267212fc25f07ee0ff4b0b425f945a296412f8a8d13d60f8c8718041038247123f9c87d0155097e16a8a2d14b2029c1b3842b11d6219412f90a713d61c5e1e983e91552583c5a1425f85aa0d9c21588ed122a23c44aa88eb118225ec43288ef116a23445168a59014a267417d82f1146e29cc59d820b0e2e097c7fd82b9052e1c0c8114717806e010411f425f856e26140578875150a1fcc5a388cf1552097c38b561b946e2cecb0cc68303522cfa516c26d09621b2c1368029002e09e4516820504020a04139827d0baa45a44ce89eb05ea0f3c539825b155128b6140910a942b28b450a5231875a48c2b0bcaa9119e2d1ab0ac75f067548c61dd8aa924622d0a1b6c74506d9584e1248200ac230924150560f8f160e6ab06c4131005582e20583a8ac13102c37e425f8d320a04055887d10ea17a48e786bf0f161d2c1cd87bb155a15a454580db04bd555e01480172aae0a4c10255578052005c10295570405581e24993a4936326c49625231814e0f54918549ba422473c1338263093a00340aa53cb89824f2c970544b8086526c52b944aa38b02ac8e281dea90f521c055425f816602d442c825f112958162b4815114fe02b29f1c03700b64f8c045433f86f61d8c0f9833eac0718749d256018cf24e92afcd5f902a157fe203843e87b748d41ed555986fe0cf208cc1192ab157f61bf8759067557ee25d937e91cb0e4c05783c511ca21ea4e0c2791381556608b95592bf3125c05c476589620dec0f682a106761d8c3af86c882131d940848a88abef1f4c36655f590de021aaf9c2970d9957c63ee86ccabdf002c05d497384e625caaf6c41129b157ae28d85589343012c4d055e985da485c05655ab8eaa1e0aacad5ab0b8d52ce445893a91eb15a41c9959511ea52caaf3c3dd088151b605e946d05d1579613692e0abc707048f655e180824e6aaefc7db0e7557562b984c52ba9577604281ad19fd576e55687510e96164aaacc0dd022e054202ec05d2ab1576602e8133010d575e03c8032abab17e42f355d38a7e19541b155d192e251b417355cf8e76493c22b94a0a90b15a41c99595001a5212ae6c135084206eaa59c69f2965572e2678079139612140bf852d0b8d57261ae824eab8f0aac17355c586fa0ce2588c04d16214bb626592ecab87019c96555c18ad25652adfc4ab006556f616194aaab77018c0c280b8ab73051405054c78586531aadbc27d229556d69f08882a4cf005493355b38046190c24353a980764ea24a9c6e3117f22fc4a955b1898656be0398486ab5b184432b55ab9276222c05c55a990fa22f49be55a784f24df48ec92d8a60b130c26d408da60a0232ad2c5690302054aad1c279015556860368b14ab3f2204911541780c21244a0b91eeab3b0ad4acdd2190159566620a86fcab2f22f4134559587260552ac9c37b0671564619881fcab1f05b4593558da41202b2aafc69f2abd1a3e31c86330e751a263bc81a90d1e1a24113861d03fd24de062922102fe0a9449b558b8f6a1a4c55a48df861e0ffc46f52ff83164bfaac4c189257d491e26a80790ca2121a1cfc0a70b060e7c92354eb897653aa9bfc0671102240c9bf80baab0f17f4aa355858be2158c9515485a39e48440a9826302fe5212a1fc563122222042f893bf03160164a1f54eb920622040338479017214b4a7545238926016c2915583898655f630184da88f7018423d5293851602aa0dfc4b5037e38ce30184d8837f06fc83a84bb1f7a38cc06780d11e7a4d5c8294e33896a06fc83a84b72526420a0dfd57d1c6606faa5ac60909c138ce84184bf1f7a033cac141bf837e3cf401b957f09ea55f4841931920f91e1e392852a837f3cf4abe9083097e3ef403c907d096a125c24384850a5a560c0689053258a17c443e887510f221ec465891110de23ec45492070b1e16443a481bf20d613dc3d28037097e3ef425a84971c5e38cc8e184930476421c9d2808f1606187431081390266017c3c3817f035652d413686d08f0f17240db83fd0f0e081a0dfc4970be24b1443d92070b22163c454887910de21d4488887d115e00dc25f8fbd096a38bc71984692532187402a9043050608c48e381e1001206fc04381390266483c065817f0b9206dc1fe91e1294d560e25a84dcab031644abfd315126155f622984b50a7624fc241801500fa55f432c87350e4a1844236852aaafb114c49f807b0a7617f4a1b95510ab255ee1c5814aaaf3180426c5577a9c602baabaca7f015155ce03c9434aae31f4c368556f8866091c184556da9c602b2ab5c11d12b514262c587490a110db61b6877aa78701ec9e15569812e0e1cab3d56506ba095aab2c097070e052aaa6d56508465532ab2c425222d558e5428874aac3130c2628540aabf1fac36f4b6d85fe2db2aaec1450abd556e030848f0111556602f88d6aaaf) (q (ReplayFast.packedGroup 6 0x169c3a99428ac3715e42618313061a586471780f709ea2732b0cc04b08a6029cb0bc0e52b6600caaf6c61123654976af6925d1b9557b61898311061a00dca5c8e2f143e21f443c88af112203dc27a84692532187402a8e6b046e0772adac8592b2321d4a64554380860c4c1868a1f09fa4772a43c0512b214e7e021939f143d513e188830d0082077a92ec04f24ba4a62a1dc87d281322f44c2c27313094976189830d09ea147c7178a1f007e477692e8878a2cb1124532515faa86392a8a7c313061a446e09a80f2965f05bc59750e3917a1fca559c311061a2aca830c311061a01040eb499b861e0c344cd4f7f80ce521a75cc7110d75266e21083c0930b0c3c188943a92ab180ca6a48f18ae65022476c57902e216b22cbc8ed229e165c7bf8eb901a6446c4aa924b0c3a23c443e85e9115e2614871804113353ae6ac38eb89183033c4604eb98b2e3dfc476914f1d724c348304eb99d72457c8b285971efe23b48a7916b809e45a694c84f522b317c47fdc56329c93ae6476944f229d23b602180a91d723fec021887510f2220448188fb11da456424684bb00ce475423094df277e4b2c15286270c9645948b59169098a23be35186fa91db165c7bf88ed21c6013403988ef22363aee06991dc91df21d42618eb91ff6165c7bf943722ca12fca1f88ef22bd23b643c88fb10ea220475c8ffb0086165c7bf934b22b2130ca1b9165097e50fc9df915f11da446c06995829d73010c2cb8f7f1d763ae4067806d129a5684af6804d0096438c830862d2b6a4564b0b887911f64b4cac1915eac2f165c7bf806d1d723aec4a680cf2b4257b40258a1f20c156d62cb8f7f00da3ae475d894d019e5684af6804d21c618b4acac48d274950ce0339432a9bb033c4a694dd2b41558e0be8b78aaaf295c96c41418282027a346c64d0d1951660219360a89f165c2358f7ea617130c2424a8d9d4e023a07dc0fb0065270e02d93be8b2f165c98591688f27158c2c845978b2e270c8a7803d2792438ca27861d151a02ac43a888124ae3fec995911b052a034436886cb28b22e943c987e10cea1d4c5d35481855a29ea546d44f0c3a09b436584a529022a32a4ac16f24815206a27861d04da1b2c2528273223651ee06884dca8b3513c30e86cb094a55f2a27c9c32c0e453a9e4c1c10c5a51ea9e2c95912de1eea988c493228b0a2c0484a5988aa45122cbd16b261645a426391d309b2296498889010b2d4c4643f92c48b2f1a8c4e1914f007a020423093110c3a438c36586c926a609b488d80d5015608ec052887910de47bc045808f22b2016409a8453090a4e8483094bd0a7614e42a485970b0a53d407281e2a617270c9ec914ea5bb17f42ac5231892648c2924c66708f548c611d8a2d238529664e18a58a14f016c24993a2968f01649204b0192b225ba570c4c309b9270e570916913862c04388911a9603429c8ac84c316022d1a569c61d2519270e5a389c315a6429ca79915895a703445698ffa9387429c8ac84c313862a3290ac0ab24234f1443a49c3a2ca429c8ac84c3168e2b848b4803701a201e488d828b252621ec45489c314f6438c152805501964a9c985817f22be41842f891daa14f429c88d8061168e03447fd8ad322ca47f6ada93bea14f2b845a19168968f474c4e190e300aa4a649468635168e130c26d90a70cb201f42a18484a14f130c26d90378a86120a5a3d16b22b2124432b864d17712d0e01b92891d4e4a4a4e1cae122d208dc4e14b3f8896158c25b889496771244a404b378c3a11a2288c63b08e2541414a8511270d2c4e26285f909b12b8657094b920c12b8650f8ae122b221e44378a032752438a570cae122be130c50190e31626136426e85ed04f22cec59b8017014e4a6485384f50ad255b259dc1c100761b44a52861d22d608dca3188ab242247b4970911b01a23fea59bc4c308a252f43f093090eb611a2591c4bf287d2c4e2618b1314060a6a589c4dd16030344546ca8d1ff52b8628b846915c23aec75c86370c624e2494f84c32532005c9b84ae18a2215d494c801926d92b4e2628a8c958b47f42304479891e11e2554c18b097e17c42b19594951b016c962887511024efc947916494e714ec2ac4a598926453a51bc4bf017128b6a2c89009453158c9ff4a1589224b2a4f5c6930e061aea4e1c1c12929267603680cd298d266e1199462930b1874501944f22d12556145828322d2280c87148f1a9924b14056914f1efe0a2c141924b22d218ec87148ef91da4efc44188772992453c953894f21c640dc9cd48ed8c06000402d8f7f11da418428d81450abe06a4087816f0152558c85348ed831612fc90a8a1e91d7062c9e448c180da2534af695a08dff132c26886568df31bfc25286f8916b03940b1486588a601f496e46f58dde1bd425947f18f161eea358c7470f161ac43dc47658e9e2ab238bc0a714511c062db956a895f0efc0ea8324803f283c304801e84bf2b4c3f8401f8962005c00f84a7004e029412f8121064e2d0c2578b47101e20244068ac5167e2c8c46a8381035215542a7854914e62a342ef89c315c22c040888b13090a1c940788377166e1c0436e9248895f097c09084af07021024221825f024212bc17f899c895f097c1938b43158a209459d425f895e0eac12f85d50882108456244af916a097c2ea8a2d14b2) (ReplayFast.packedGroup 6 0xdac4d6525b808e496a9e5c2b7279523d613888f4a5ff12fc97f54ad897a557aa1dc07329894cfe14794b08dd709cc99f44cb89961baa8a7c039229d2ace01d8ab288f312ec23c44af8e8e12ba9ddc5fd2aa1327e14880ac990f327c64341438096050a8e6c35523994d3e1bc94aca6970e24a5f52d380924d2a7bfc449269d391602392d29c3f034c8e94e058976537a4e9c4c52af1264e2bd93ba9287250c230485b819e5682084c3d902111fce3af89d283cb372c70240b3894a1b32009c7f30086112418983110166004c13682970156079443a805b10b1004e05987f300861124009943b0fba079402d8f7f294a372a0f2ce1f1b49004e05987f303ca010c187831110b6187400987dd2c3a3912009c44906260c440098db690b702cc0f28043089247e46e584c1132636dc15b805b10b5264eb0f87f281671fcc05996210532387c4c98e54ac431fcc059943b0fba0c3c18886cd2c3b5294348961cac3f1f7436840b3861e0c440598e450d221a8cb0ecdcb2c423b6e45e887d299139163f98d898fba57ca059c1e50086112405986a31b961304b0f40b383ca587430e8edb1cbe36243f982970086112418586cd0f921a3c05984551c8a029c2c084b3096a131c6e5961f856e216c06980672c3d58763f99613852e1b2aacbc30f06224af634f82689eff130415b885a9db7010c188830d04f24712009c05b0926004a72dc62d1177010c76d47f39c3e1fcc72d961d257a22ec05980431c76029c2bc827d27423dfa95ece1f1cfd396e3f988bb03ca010c6d8ce8515270a1c055887d11ce266a3f9c7f32c3a22ec54980b300861124189831104fa02ac43e8875117a21644c2942900b61a446e58d99257a36c23f9c8bb0086565c13682952c2658743f988bb016622bc45e8e5b1b9650a634f89849cb71a8ca148e391cb64af605385792579584e0f28e5f2c2650a2b16c48d2595565e45d962d2b2d58ce187831104fa1a7cb18c0ab23b34764134562f80e63aeab16c043061e0c44186827d015621f445e88e704c60adc6e595250f4a0f1242dc3130622216c44280baab2f58b4b0e88bb0166010c18783112c56396c71c80a70af209f49d080ab1b9621f434f9596ac5b22ec0f28043061e0c44186962b1cbe092413e80ab10fa22f44738263054a0c0420c83c0ac5718b47234a9383ca010c2248313062236dc02d8859152558a626194089eff02ac6e5887d0d3e22f44c24e4780860a3472380aa930b0c3c188827d04d122ee05981e500863a8c71f80a70af2387c73788bb04da0a5472c89851d424e846e590e326f9261645d826d0622010c22483131efd22ee70f8e6f03ca3a8c0598e3f0af2029c021844906260c3c18896291d424e846e5869f056e09ac45d885b00b636ac4c293bd82de4ef2b14c44906260c44033885910b623dc45d96290c3a5894230848f1b5558a618783110d9647e434896211b95589e09181a6ac4b180cb11c0d309c1587e5708ed881671124189830f0622457ca64887d10ea22f48e7814f02aa02cc24e826aa877079470f8e84a3bb010c189830d23ba53224c2c98503ca130c71694091d0a50ec50f540981a61372711c18b0be61fac2e64e1f8086502443e9360930b079471189851c3e38b62618e32930b010c22483130622019c42d88bb110a216443a81e51c4638b44c98e130156261413e942d1c2a386c6e587dd2a4938b6716828100860c3c18880ab2c3721f445e94ccac2f1c1c371499380860c4418682791326584e02188ac9db74e6c1418e4790fa22bca274e2992821afa49fc5630b8d079649f8dcb09821124b118a7f2c26391c7149617028a012c22494c910fa21d443d915f115e22f4903805900ce48f404d8edb044e034c26181e51d16586c1419060ac2738a4b0b814500961124a1b94c910fa457c45e805900ce026c06996129c53550cb0b84492c4a38a4a1b961f1c3d589649f8dcb09821124b11c563299217c40c588751102244444a80bd0db6172ab10c2b704d5587e033915eac2f24fc6e5804308920c4c188961700b6216c4429256ac2f585c6d8961d80ce56d6021844906260c44ada54d38bde534ab0bc4c3127e372c26084d90bfa36f4a64943f10e9533e147944ea637051ca67493fa99221ec903887d11ce22f445788750892457c02d806700b229fcaa184c7263650a449f96172c37396ca1b8b231cc5585e4cd8ebb2c2e385275dc04d1d75585e91e8249133639fc0f28e3a93370a1c4cd41e581ca029c1248145009a114ca1b803303ca044427a9319130a3a2aa14c04306220c34316828d03bd4c6ea6488750892457c02d806700b2131c98d893f9b62114c49f8b231b794c6ea64887d117a21d4224915f00ce016453f9543098e50a40a2804b0136034c98d9613930a39fa98dc04b0136034c04f84c708a656c4a1b86551646012c7238ea901ca05b40a1931aa853387ca1b8b231c514e5e14c86caa6374e5c1284a7fa99229fc92ec313061e4c6a8afc3130622010cada4ee5891a39da512ca250ded3b2e02696129b970c4c187925d1d96532443a91cf22be4974765844900860c4c18894c910ea21640338ee50986016c6e58059014e114c43c889128523bdcaa18e2f0096585aa14c0a709861214ad884531b160c4c185830d0af212cc30b961b02de38bc07b80f309ea04bc301855f0a72))) (q (ReplayFast.packedGroup 6 0x4f60218311010609b4055887d11ce22f4066858700261c7c1a283430e360c3c18686af03ca098cacb8d930572230c48a813c83cb22f4457826d061e0c4414b82990fba3954134944f0d221874364413d878a0f0421287b6819b033416a804308920c44189808304da02ac43a885900b2244443e88e7117a132418781e5027a29fc6d891ed04c6126424e8691054a032c0bf899b1c7e065c75a88bb1d5107a64cd8daa83cb0334021844906220c4c041826d015621d442c805910f622a4488887d117a22bc264830f053207a453f8db123da098c24c849d0d220a9442d80cb02fe1fd40cb81e5156636623fac2a50fea2acc7358e63117717c459386fc8feb36846de90610be20b5c0db41e99b0a0336021844906220c4c041826d015621d442c805910fa239c45e84c9014a004c187830d019a22ec6c983c50f4a1ec46d28e150536261474b80512852098c74982a50dfa1b244b087f503d207e41d18a7d140e438a6d2c04308920c44189808304da02ac43a885900b221f445e830f01a2476458a4d93808611241888313010609b4055887510b20164737829501a2531c6f74d859cb6397a593c7e90b9522ee47388bd04da1c7c1a283430e360c3c188830d0d5e3a8c1e283c12852098c21282b90f6e245446140cd81060a5c14c95dd0c5a3952041c013010603346f18a931bce22ec5938df29177004c04180cd1bc62a4c6f3830d14fe550c6ee8dd702da09ccad08c050662378445d861d2b152a4e0218a92964f033400980831bc60c4c18780430fba2c9c6ee80a910ea473cb1a4b2791da13d428d91dd1bad25b601080c4915b010c14188ad23d5079672f8a7f1c71020e26480a50086020c4b68b2703ca187445d80a9274a21f44738d850c7218cc4cd830b1b0e557c94f848d0966114c75041e581060792593c96d010603340218e6f015221f445e89850d96187493e93a492db020c0668043027a550c59380a910fa239cb18861d274a22ec6c2899b0616386c0288493091a36ac4b68ea09b0b266c72c4b27819a020c18584591cde3854a64887d117a58ac72a8051130a1b2c30e93a51dca124c73f896d1b49020e0668e85164e020c6d886912be107763ee81710af258e2041c7dd0c3a0c2c6c280831caa18e4319929f03ba38ec96493a502fe124c4a68da483bb1f74b1d408386220c3402184491b2638ec96480a922be4e940bf887d129a22bc6d2808303b9364e188830d008623b427a846511fe22bc13c81de964f3a1430e80cd0616577445d8b27274a124c2468d9314fe38e46cc96371c85364e1858e5f1b6e58dc76c4b279d0a187406695dd09920294187804328b221f443c887b117a23ec903846108ca13d4b1e9543164e364c0b68e2f04e636c40ad81590d2229442594d93ac3a09cc2498b79019e364a593d5431d0a187445d8e1302da2c9c73185630be216443d28db10d221b32b1ec30f0622124c13982631b6e0a9442d55dd86220c34021844921c63854a6480e502da457c9d2887d10f222bc47d846509ea58f40ee95dd1ca958f602c8227010648f46d2563b82e258e630185aa9d0b58c47425637809a25b6067896cac6b055424e8db0ac670a9417556319b621a44365562181ca05b4aee561d81ca5776028833102255686187830d180a0f44603558b8d9e557e3488db09d0b587c742527d89263694745c0cf12a93a160668e8521c63854a64816d164e21ec74592070ac617c493e8590a6bb160c9ae49858d2226128ecc2a504c538be189830f0622010c224827326c236c443e88750d3e22f442c8e2f04c6016415291ba9c2b3854aa18e84a1c738ec53f8e849b630c3c188804304e647649b04d8d895a1b3a0f2c0cd061e0c4402186cb0d2258c4139827d1cdd04f60218db11d45033676d8013027a379c0f280cd1b1a1b2c706c61d2c0d0796021869104fa438c4c2413d819a004c76d8d8d0926580c0098edb019a3634249813d1bc20c3436893530fba1f4c0f28df31c1a550c3848dd7066233baaa8c01d006207f2964c313061e010caba814e86570cac0ff52b581ca05aa36dc6db26ed0cee3b1833a9def1c8c39786449db703448f94e2f9dee550c7174e478fa6528a6f7c30f0622010c75a8e590d3e09e4b184d8b897a4ad25d5c48d08c1270632687090fd635ea135c75b0c8904f6188830d1381033600980cd29be04f41358de10492034cb178303061237bc202848d133a07943268bab094a1b2c366920f0fa22f243848e0c97570c349528e0d087e1c241bc8baa933b580c9a9426b8026537c0668e471bcd033609e87dd00260c3c18886cd294a1a4476d95b500b203340f2959704d609e41528de10492034c18140cd8fba1b3434884a5061e0c440669221054a09aa09ec99d2a8604f400984491b16379c6eb915f1c8e01646f080d3028a4b226c5cd8b133b04f4009899c827b5544aa18a7f0026362c6eb8ddd02da039402594090946129496381690d9a0e741e8810b027a13140d34d8b8992362aaa8c0131be6537e26494089c8f010c054887d11ce0c3c186828d1c8e0f14a62c61d24fb1e94368499d80863a8c6f9899d2c663bda725c33103fd362eaa18a7f061e0c4403680cd1b16488434f82a51db609aa6c5c0cd00da03144ce830b1b1638bc93e8e4a958b012456248e584fa2392a5fc1ab2bb952c6148958a935b) (q (ReplayFast.packedGroup 6 0x1bf215ec2bd058158fe18d963ea58f05b4963442d885a4ab2b36c0432cd95a860b885a8ad3f0c5418c81fcad3b134c0cb80c485830b041b149678302259ab4dc31d078928460288e7f004601d45084939965e29fc49c8daa94e717f45394b478a7650d42ac8101168d52560729494ad33182426f562b862a58aab4bc29304c5079609a81e4ad2b21942b85655826a287c9d288790c3a21bc44881e5811e59540f25693920621d2b48c0e516d15a3e21b8300ad1b124c2468f9492871a4c313870312855a2e0f4933494af4b6452b8e44ad130adc6c55671ace21b02727ce4d1c9e0d8ab43c4bf1129163625e858cacef1eb4b3b48fd91fa224c07c4e939d2621f224fc49f240e164a2c6c7ad0d2611242f78563145216344a0845b2d0b1a4c38286b8ad0700b400d8112ad03128c26e567f8ae653aab3ec7050d2659ee3d78ab4acf3010c55a56778e0a3b92b3acb1f1d4e4e9ab39c2931c9521563b8877310a959c6021946eaba7133442b88530f021fe49e184852ba6121ab37c28110b959b6260966b856e260e4c180aaa68302ac43e8875117a22049a09438a9370e4ca4d9334acd3128426f56678b4e28ce28c8a32accb181ca785663830636f293bc7ad24ed3a8e9eb81831d4527fe02185a709ea27fab30c57902e216aab2fcf3d09fa3e6ab2ec04b1181596e245807908a602940258ab9118136861988da09b5705bc6d55659815e18749c54b4780422d1a546c231151a57822e3c4bd0b8d595e18e83c08f2717c43c945af82e616bab2ac227063a07faa8dc1732a35594e3498703241915be2b4856e9757010c3138baa8b1316242b756518f5a2ad2b27c48f23cd2da60288b68857312dc15c564d8476505a937c04324dd38e671c887caaeb55d49eb564b90fe5782b24c28b0c4e591e246885cac8b17ccb21c4290375590622b81c7006506e62f98429037158fe18a811096571c4c595547f8bfe51fab1ec0431bbb4a4c34ecddd10f915ae34e856b112958ee110865cac7315e40b5563789d2150290cd219252558d60a287ccac67051428d855eac630a0c87a562b86f20d8ab0ec87911f6398a92dc56924b5577625e82b8ab9f0a7c65d55a1957a1b02acbc5692b1713f42c7556b865e043a954c69904ea4aa2aafc2890f6a1b02aabc8d91295550e41e9226aa671dc42ae54d7846e518aa68c6931451513e71f88a7113e4b9a92ac18324aa5092a15c69309722252a14c693097223629ffc9232ad547a627d84f723d14f9e01e8135267213f4a1553d5855a2316138870b11894dae2048802a5930224045812f044e54f270ac50f25911f3628d8e148f871f0c3e695cea6b74ce427e933ba9ae23f2987c79f074d4bd62d3854510994b9e1c9813ca593039c4c951dd82fe06ac8ee48df91be249295ac8f92a7d49f61f2810ea3c7071c30d44cb88a6132a8eed633243547661138202a1c714dc98050e18726306a830c2a504da0ba24a2c423128920ce21487eb10653b9634986bc9db3080c01681129d6b1084156827105d1132e26594a09d530cbca9e4ea3836a035ca2f4ea187c6080a749c5e90d813a1645c94389cff0c5418c82029cd7000ca73433983da0dec1f183389cc7012499d4e5b862a0c6439487370c7e080a154c64d1b090a9e125824306c5047e15382a910c101a606c8069026214bc08f4e598d320ae272ac61d1bc5390e09183629c7f060c9264e3b82e616a271cc9511b092a0e541836c9c5f102c1654d858d3e361270dc02d03f9385619895329c270b1c90d4df388261014428448b899e122a6f7c2850bd21a646f08de29bcf0a24941496d89a6065c4b6816a9bc709d48f14de1917a22bca3182d925e937762f4945a9baf0ab4372494585121c4c3d789450d7903de00680f69b7b10a42f981b69b6f03940b6810c9b63158c2f884fd25cd36ae2bc85ac911f04d4a1280db111d171e0c1856d0b8d2316210839305d2526c4624da58fd634826d0c0e502da53e26c9c4fd2631361e2bf92b49b0b0ab43714b2788520bb2559ca930b521f6c94f4a938b5616bc28c929e94ff15e49f34a078bea266e21281b6930b0294036804d15710afe15f80c9080e0c120f5c1fb03d5230ea5b875f296e499c123833c917701649b5926681d305ac18d80e927111fd60be92b502f11ede90480ae8e3f15a42c8471b895a1b3215dc0770575122e3ba877700f2122a29ec4fd29a24ce21f9c27904fa43820cdc5690ac63d2a096d5572671038e03a819b0a7a038c09f812c868b18b40e08ac486871dd4245431183824f52185c6c9095a169a15cc56d1129098e198929b03fe04bc113808e83d3158c34f93fe83cb04d49d1800701e505a643c886f10ea240c25b924923cd055e030962c827b15b40c18152819b0c5418b83f281070c6c18b8168802704f4066808304da004c1888043152602ac6f3887d053222bc8f58de0827b004c06680831bc60a546f082972c56379a066c4c9019a020c1368313061e0c440218449015621f443a8879117a239c8e7885911f6016409e8db104c6565c24e82a510b6032c0bf815703ca07a415c861d261d0ae626480a513360c2c6c38e3f1d6a15e49ad41e5861e04f46d8849d010609b402180ab10ea473c18984490622216402c84c910fa22f413182a5019605fc0ab885b115e0a640f28d99156638e20f2c1dd0199) (ReplayFast.packedGroup 6 0x187443d920710de21d448191cf1102540c27a844900b659d4a7e92c922be0dd411e822f062a0c741978337023215bc9df8481232646347708ee3098a38542bf966d09ee466492780e124f2466c599895f03260af2070c13300b621d4440887d11ce010c224921d257e03840d5885904ba0f02240c0e5014e010c055887911f6118430e805110de53f4113950309ea016c96486672cea04bc971845329ea32ec6a181a903ce182401984810ab115be0bc841a8233016c759915502324efc0cc916088f3132c0288043015621f4473950309ea4abc2b78f7b08f23d340b780e514fe36ac089838f0f4a5a6a23cc0ab10ea473c440887d117a060423c456f80a203b402180ab10f223ec230862b0c42187443788751206473c440950309ea4abc224805b2cea53f49649495047a08bc3338e0522be04642b790b5277e43043018b468adf473c440940d03022bea08cd0a5023254e4273856e8997010c055887911f6398c437887512062204a8192af14e5107e02d93a288372df460582fb04c730bc33c8bfc80bb0264957804308b201740698263202a04b47dd80af10f223ec23096cd2a51098e02e80d3255e02640218459015e21d443c9583120623ec8e9900d08c24084a9492cb02af016475d405da55e07947fb80990086116479380ab10ea21e443d93a5239e240c43788fb240e54a402e9015025a3eec02882631f92106c806806123ce055c0b486672042406c23d847d0bfa15fc93c852d2602408a20dc41b255e0264a81805d202a04b47dd84f508b207947fb93a52a523c9c02180ab10ea473c43c886f11f601441318fc901ca2da430e887b240e380c6ff8199203617c4b5c90230c122edc17d8d2e833315fc51e943503324f0a20dd2af0132017480a812d1f7607947fb8f27008602ac43a91cf10f221bc47d8459274a54a402882631f92039405395030c42187448184f51bfa380c7008dff1176590420d900d00c2479c0b480892592199c80d8133066e11f44c9873b0f0a47a220dc4c3090a50d480d85f1197a152465a4263829a57040bc80d7000e490202ed2af1e4e01747dd935500c238b4806405da55e07947fb93a50c561164a94862d0c3a026402180ab10f221bc43a91cf10fa239ca8184f51e4e017449c8fc880bb03b46fe8e0125ce0e4c80d88f10f4a2394a7783c3063a233420f841b00ba4b220f2c09909960a4c0f280d3174107960f284cb052602649578043211e02aca81887509ea22048e782631cce5b14aaa86031d61098e9578e671e75079626582930132010c0f28249015e21e447d84610c3a2e0a0f2c4cb0526026495780431e4e02aca81887909ea21bc44888fb08c2187413181e51f75132e04c804309964e3495780d32a0613d4b1290fd025a4104025814513422e845be8021158b0f8c08844cb81324abc02184cb0156540c43a88791102240c43788fb1cc629ce5398f5c89970264957804308b23c9c7ec9529046e525c5624247a8ae570a04cc09904da091c9d2862d0c3a4abc7658f7f2c4a132c87e4ecba55e132c8204b83a4ce3aea461d2692b21132e76580231d75091e04c826d255e010c2248b83048e4e940548a650c3a21d427a8881239e240c7338f3b2d8a180caaa93bf16ca3ac47cf8f4d24d215cc47880a71f22437c46184cb1f49555603394e79c5a3e42758d3bf16ca3e7c7a685732d41399e02180a910f221bc43a890311024e9430e92af00b64f8c45d86671c0a4d5402d9073277e50d484042479706026413692af00863eecb2a8f268483091c1208362970702649578b831cce55547ae4e678a46016c9aa904097071164a9493a48133399c028826d1d6209249d2861d1d96499c0ff81c7038a034cb1780990cb604045bb866717053ac6733967304da4abc8478eb12d85437e26093bf259602e47cf8f9102fe28f2126c181049a539a758c043015221e44378875120622049d2861d0892299413692af00b64e9c45d915f06ea09f402d9155277e50d48b0456f9d6242940c0856f072a054a847d2af0086112419893a50152299430e887510f213d4a5b886f2c425a5c7a693b7150a3e44a1a8f9e9ccf423c13c90de94e713d4733804300b64e9c9df812f06ea440c53990f4a11f555484756a98a36546a847d2af2ce65aa402180d313422df4039816d21ea4edc84756a984f2010c2248f5d00b64e940548a6527c621d443c84f50cce2204481886f1c0a4efc9d390f5220604bc53950dfa55e09f486f5673a55e5aa49d2861d2d9e3c9c12496732d815b3e957844914ca13d49d2861d299221e443796a904da098cb6056cd849256e2985c07326155b2e10d821f06c55aae13e96aaad9309f42cb56c7ac061b42b62cf3b1efe3e62b61c27d1ef55b0613e8ff6ad7f180c27056bd8ace1642b3fc073013e1e0c2af53ff89861362934c4c50bf259fa23cc39324d10dd602194fd06ea016c25d847908f651248ea876f023608342008347277e4ffa934d269049a053a934c497093249a2b5dc2970da21f649c347b780861edcb5cc7b11b2d5ade2fc9546aae30a5cab856b5895a16b2b36c69f2cd928f62fe8a3c81c35034ac480e0ad6734cc4128cfead631ec42ca56af8302539a1e8c3d102255ab60a28da0ad5709e47e746cf8fba1b3ab54c2791fb15a9e3f585c4ad4b092406995b8ad4701cc91e42c18812))))) (q (q (q (ReplayFast.packedGroup 6 0x5c046ad90a3129e452402196feadfb5c04b7e894f22915bf64aa80d1019e3de488a94c910f221bc94496fcae0359ac7fa905b007e356c85196ffa76e5bf67169152adf7019c44289072c594a5e2499296acd71324719563181a22c52a02c2812cd5356e71691531ab6452423592a71ef2437471984c71d62458a6adce330c06356cb77905b1c5a454c26484c71fea458c0338a1f10ea4bde481962c9ab7146c82d804709ea38b48a9848d08be50144804d59851658c26abc01925ed342e6ab8d0b1a1a20946ad4d0b901620646854d579aae34244078d58adf3348c6be8d06a9c713f4a7192d8adef5bdc8c3871522455bde388870f224d5bd63f485c49d433a84100401b8046006c04e4d8385060a2c87e4d81adae0b2a6becd811afa36046c14d239a4635f46c096f49a47204440c880b1a45360e4128d829b0320ac40a8d80adeb20444048d1e9b0320846c056f3903235f219bc043066e02baa95c28f0516433298bc043262e1192a03c18b146e2f16a038882971f17cc3f58b8f2a562f12b78c51b0c065bbe2bc816f0b514c5698c94131262000498a43d187a223b2929c7d124a55bb609a88ea8c27013c92592990ec2184c320534185160aac9a0569d9dee1b220a4c0a702914c0603984872bda027297ac2ad04e65b54214927e9c7717e471d4de7802a01f4994846c8f875a740cb896d00ee38bc06445fb8d261c1c6f345378bf615cc98087f70a6e1f0c97a56eb8fa65292b74c28b015a21f443d85e9240e4bbcb73c49d24ed5b9630094f0adc717b4a7856e1843a186432d56df8302512260dc0ad10fa21ec2f4920725aa1afa1e8c17301ca0f4453f432986d603c41944c158c76492a604cc09183630541d78c1698370ee41d98c1a9adb5b7cb708d13103235b2b70c817105e3492b6fc82b1052204468b56dd80a20cc4102412582460494062461b8d4a186a742ce8511055b6ea0d924aadb3132495256d7a442104406245d78bae174425956438fa25292093c5f52c8503ae277812701d528de02d8a36adab09cc05656d38d322b62b68c079099e121ab67c00523d95b3614a8644a3d700248f556c586320c540288202ad4308dcb5056c384e659b2aebc0a506320c6c22995d6ad371a8ca50555586aa0d24aaa969b052a095ab60c2331b455a861198da6ad370c6418a863b04055a5e3e9829a916f47b415688b705cd5a4e13982791cad5a2e34c933ea9df0294a775655855a5952b42c29907d959d6402884cace708cc17656558556381ab1fc6c70c8d58462108a52abbf2f5c0d68c20a8cf0c5c18d96388d1b011434640cd82e60332041c35306ae0c5c18d816328ce020aaeec825036d571613e966c88f30a5423c555586320c5431d8204aa730bfcb4f4e41862e0c6c0bf818103163904a568ec4a9cf539c6df4479849211e2066c7dd019923be16184d511dd4bc618c831b08a64bc2a7ec51b292d25b62bf896ca9df01b45c149bd86ce0eb44de81eea9cf05fca56c57f02d5525e02581452c7d1fc63a587f0a92b05340bb5491821a0df4089545784fa5a2aa0ad3870fae1b429d1c5631f054e3602180af10fa17a4b29537fa39e577400793d6a62719fc95b52c98c2e196295ec875255549e60b985ac9287250cb298001282a2502920c0411ea947fe12c95ad0c8608022fbc0a50bed47160728178a11f423c054515f8e061af22fbc4d30ae617dc58d85730a36385447887d723fd437e9898a148c6b2854b4992c48bc312942fb85370bc10cde19b887888e31eb42fa8595280a24c2237c47100aa11bc30e86350d724a7ca4850a58f4a1652185c6050fa20c2ca4486c8a11f21d44818a1580c2285220dc183284a15b420d4ffb871e05aa771c183258103ce96c88791122010419180f301f2003427a8b3709953b8624794789d9721e447d92d28f0b077c1da87849677018425c8b3a9d6300ec11b94169ccf1eb4b42408d8922018411b808d259537fe055887910de4ea26e1c7990c261ab265ac75f06811b3e9c486ce97875a7c14a8e5a974321fc49d4b8388a2013c55c4b7d83d221d25a3c04117852bee2da86de94e713d47fd4953ab5a358a188c69f12a60c4252dc6770d0a518a51ec04f1181239652681d314b5079631481e481e7011419180f28f970a94188478583824af2346c32303bd15be020803f2071132e19191c4890309eca31426b88ae12ac366826b0d9511e6026969e8837227c49a85ca86eb18b4346433791f61192197d5c501410af628d947684d319e4230425d8fba598211ec7092959079614786930e0628720ccc7d52cc1064e3e595de829f18b452b40e1990e35246a186711909026604c81e501c2017208cc14f02a6003424e826881c3034c02180ab10f223ec2308ba12c4a106c0be96112b71017602e81e50132010c055887911f61184070811902fa106a08cc0e1008602ac43a8881255e0464aaa93bf1f3e49a4a734119808602ac43c88fb08c221bc43a8903255e016ca7e86671c0a38b49aa907281c3010c055887911f61184310887512062204a8184f510fe4abc22484cb08f203846e18dc71f3204647a680e516d259b47d284c703263e4425d80672a6e4dfcadd93bf23d21a442b38916832737146e4819916463e7a08cc479008602ac43c88fb08c205342b740e1a55e03b402180ab10f223ec230862b0c42) (ReplayFast.packedGroup 6 0x4efc0339130a84f4f94a1b91311d16230c7f653e5a87a4f9489f9437284d50f6a1e9139293313f48ac545d8be25392a1ece2d284f123489854238a3223c29fbc2b70dc54f962498f7091e70b1c8dd46b1904a0ec421588f30d610e6e3c587b92a0e0e6a9b7c37b2c291ef63de87190f8148ee20381a6a2cf20e454d4cc189921362623c279247531066608c410b6a311a660c5b70b7233028aec34d06ba52e40a55155809e01cc04f4ead84fa3ab2691c7e91a45452e02a95548fe30ed43f84943891a250a135c45104d50ae622582b880d3061c034488f8072223a88bc2932add4456225936ea0bb09bcaf14f7b81ca508a194c75106513ace06896d89d5f53bc51e456f808615ba49bc4bd126d073602281cc97af029c9f24395861e0e525dbc039284d2e26028945c939700649fb48db8d3e236c50a41259712049476d9116824b2e242648e3302490a8e3cc84b2824b2e2409280cf1ef64b1443e8951287a2f5c8b38b892c9a1c2c8aa95732da2017432584bd1b0904968ae8bd722ce0b545c48eb31d5e0a8c7bd943d258a21ec45481252972452c4e58609092659345db91550be255cc02e49cb9712165c220954d0bea06dc5d6817f091e272a092ceaf1d662e2416a82a31ef6132482e817d026a2dc4092814b070e08ec5bb42a3acba23040be804d054654445bc4bd785aa2e247598eaf17ae3dec036885b019e2684163895529b2013415195232ac52f5e16a8b8929e2180c30491150b2e110424884932a9a45548a5954b2972152c82e813502fa2f5aa1ec03d0072452ca5c905ca22b0b5430485970882553488a4ff7892602625c4cff71712445ca70805d097e062ca4c887510f62204454943d1b7a459c2cb94ed8c1253c2a4cd4992992452aa4cd4b929315386ac38ff71712445ca79897322a9526650f905c97132e2402e928f898a4a3a5c4cff717123dec986c05b23f92e267fb84bf01a62e248aa84c300e6560c242915d0a5a456a5c4c0d323a62e24986943f22952e268b380d31fee588c301860902fa165c0c58b750fd654b45c4543f891a0262a15c6032bd54bb62fe93fea5ab143428e943525da01f43089329263a15f49285163846200dcaf09161a38e21e400495f4859f0b3ca64408d807602328add43f155221d4a4c4de184de37824e5c9cb22a9454e25f8881112a002c9df51498852445638a8d02a1bb158c96285f110ea2444ae5505b8d2612f4b0b4ff5889650aa7bcc4c103024b3443a80a90002000c97e4ead850209cc88b4eab90ea21e448188fb1c0a198423048b78e1622da586c6f7144a4a12572c0d514cb1524aa542a18a86552a02ec05d04e601741508f79163e21e4437928922a6130c85185970e2a10a4940494f8852165a150c05d1d5a3aac1508ae522c61c2c4a79161051630f43498941156a2204000804323ee452451e8ff4929f29948a4805d15ca458c38582a1129e456c7568eab299221f443a887910f6254444088fb240e416c86e804d11823fd415a84c1161a454c26195b12146192c2cb86e30bea4b5282dc94f22b601743858283046618b4969959d14ae454c7fa965b20b5299602e8ae522c61c2c7568eab147a30547fa8a6521b92b9626390a3129e456c26382a100ba0b542cb84412dd210a438a91610d462b2c68f8acd184652f4259817d02f2057498487e1009605145724c3d8d2653b2150c2a12292013c94c84f52496187402e8c3d22c230549c990dc987b253c8ad805d05161c44056887d0bd21aec8f2849d22c65b8cab64af18e16299615a8af0854330f488a844914ca12341505115987a165c02e871508920b544a7915b0bea10a42208a651a1234445d8848d09ae150ca709152987b010c4a7915b015221f446584fd20b6017461e91612e0612348a9827322295c0e3d293a50c3a5c0c8519707894a1b22b81c2d50b2e1c5421484411a05445602e84c32d46089c8518597164f1c5459350a38c12136261ec94f22b61eb49dc85970543454c05ac60927fd017688a80b50542034c7bc80d12146458c61e914909260172b80c61d183530f626380b522c20a844a7915b01a63de4962887910de00dc0688ff500b652e482d817d09b204d49aa8609010e165c3f186851879428e88a82a101a63de496288751102034492b8ff4816b0a840698f79258a21e447d8875110203447fa805b016a4d5482d94b922924e94a9f861d21ba4d4c85140b58542034c7bc92c510ea22040688ff5016a428e92b9162816b5c048a484510542253c8ad80d31ef24b1443d920710ea22040688ff51d5a3aac26386a309b217b4b8180b5281a428c05384b30ac2160c2c0858f28365c1627a8468816b0a844a7915b01a63de4962887b240e22a40688ff5092e02d42c791db09ea5bf482d570380b63ab475591d52a1e02ec8a98181092e428c2c780a709ea4e84a0e8468ae030a84069970085430a848a484dd23a6132426191631fea454cad3c043285f02a4a17887485430a848b094b920b613748e98a030992458c86e95a71fe90a8615090dd2e06452494691d30c3a458c38194b9256e416ab81d2af2e0612348a9570385424374957962f2e03124c7bc42a1a96a0a825d4c4c709bd0a8613d894f22b6165c3d686af0fc6072c1508ba8adff0a3c38286932ca14bde97b88f6adfb014c94c4d5b898250f24a7d6fd1fea)) (q (ReplayFast.packedGroup 6 0x2f062b185f1098612f49628875122217143f590a30b2d2c2602d8aa88ddf1bbcad3910e8ddf013c94c84f52b0e11ac889931500b908be0219214827b04f402e84c51626444c851822e872f53240b493a4827b53249d28169027a4442117c4410b2e08bc8889165299221e443788751206220427a8f7f208e4e9430e80430bea161c1cb8f6300c2479c04486ef02d20172377c5fd178230aca5f80d502f2065c62b43979cea39c4b2e81451fbe5124a9b818b0a5a4b7402e422f9efe411ca6488751cea39c4261813d1ec650dcb2e8e9b00b904f6261813d222645949d284f50c3a428c2cb822f0bea17f4a798bc0845f4b1443d9207115221d4488888100ba270c7ef822f0f2617c42cb84412d6508beaa5852d00ba1e4c3d285630be218242a48597088249dc092822f02fe486cb7c86c90dde5832117c1b7101e172209ecf71208e00f47398e6f0b0e180cac1851b29e65bbc02e9093030615b4a64957522ca4e94584887510f2001c06f80dd0e9a473c43780890a0a04f409c89190c4208bc4ac839711ad3dc69f38e2d22253a762bc88649d372c8c7ef4e99807a4e2c58f4e978d46031c16188ef1492032437e91bf0d91398e06894d49c5f49849624de38316356a3bdc1ed26dd1d063a0877a9b87084c01941eb844607aa679c5f1263206ec27a945e99371e643fe4c4b889207a25b4c4fd29c9078605284d5240107660f0800503b128d651a90d104763d6251ac233046e3da24aac60926091ab631f87230d59251e391922e8c2b18540e4493b99e60eb468a490f8e6a1cbc2c2403b8076535a46ec66d19352196229886491630adc6278c4b0dae313244dc89b116232643318c9c916319f43388d6e91371a0c3348675192d219626184b28f1f11d47c9464f80b600f49184481890222c46f1452f88a2514451a41498292370a294c57f1b0e4b1c8e04515806e251c70242b9898a014c228929908da1454294924f289a18f20a9c6fd0dee088432d414982a644c426182b92272052482a8e991d3a14bc7b880732cba12147f6860f8a5a175625f915a8a5f052482a94b9224e14bc9ec91428a5f1e3c30790a11d3a054c8988e99029241542978fed2cba3dc4a5c9127007a4b14aba887901ae23ec74e8e9902924154b2e8f712972449c01e849300f2130c24281292da21754731845f21b213d4028964116d22194327865906c61a8cacc478f8c1e428474e815322623a640a490550a5e3fb4b2e8f7100f2130c15c9139019600dc962957510f221ec06b88fb240e4c6427a864e8c1f3a740a991311d32052482a852f1fda59747b8807909860ae489c80e5258a21e443d88fb240e4c6427a860f0196193e74e8e9902924154b2e8f7100f2130c2ea94b9090a5b44893853f0442124c73190d900a259045b493f30cb1183e0a991310a5e3fb415c91391d3a3a640a490552cba3dc4962887b240e4c6427a887911f603942ea94b9224e124c73190d900a22da4b4a452f82a644c426182b92272114c0a490551d32175474e84bf0a5e3dc40258073090a14b42f8818b127e24d449d8877113e222c12690a101ca00ccad992030b061604b6d94c9224d14be0a9913109860ae489c847b9646103e43a92c48573054ca1e418d950a56420c3c183148253220a9c1532272052482a94b9224e010c25b8e9b1d2e532443a887910f6240c4888b3f10de22a4903879326321d243c484f7057205fc0c5818d030e3fb44a68f7100c2123c23d964f011204e4307820d040d0ae63c485f10ac612dc0a48e9b1d2e24fc2e581b5036e14bc1fe83710d42243c46e893311362604430813b2952123c327847a82a7052482a94b9224e010c74d8e970b0e146c30196ef214215b42078f71091e53240c1957522ca4e9443a80df0e9a14148e782b91232054c306878f12b1103e301814920aa146cb7790a12972449c0218e8b276e3fb20a4c40f22720524b5b913f081e44e4a91840f227205247b88a1f10ea22044e189551fd9103e9f291271c5e3dc4027840f22d244fa717c1491c5e561c89f4e2fa58a21ec90388a910ea22040a493e5224e17c498c89c323b613d47f6817f09920314572c01525311bb60279298881f561c0a4d50702923dc409a803922724f9489392d5143e21d443c887b239e21bc4489207081e4a6402a90d90dda428406d9425227e55cc898844b00c24f72376d3e5224e541c89c81491ee200e409a92d5143e21e4448887b240e103c94c8055002a006423488a90992114474c85d51d3a47c489f85f123b606ec0bf84190196544489896d12a96088429f853909b2152c572954d096605ac3768e2eaa9b18442c1873b04a6483c3b1838d27e554462489478a3e317f4660440f89924f9489384511d32175474e84f50a1a147498c80f5278244fc06b90a10bfa15fc8f881970966179c0b58799081d4b56a8381491ee204d489c8fed00b6507c6e1d28f227d052689c93e5224e114474c85d51d3a013c92580cf25323fb427a8761143e4c5443a913f110213142fe850d25aa44c4b6f9449214205fc2bf91f10292179c6e184b2aa0f4f9489395072a21548e9f2846b224d54462358f70aa0f0204a70d66b01a930665ec80f118315366b0e8b46a84f124c9f353e5a84e44e49f28f7ea84f509c7b88ee1287b38b48985427a84e44fc02380a910ea22047458fed1c5a) (q (ReplayFast.packedGroup 6 0x3b847168e8098d302045f08e57130a39e41aa8349299221e447d825709264ce49d28f631c2d26165f08e5706aa0d244c28da72296095c74791111cfe09b46548c689a7f150c26c4ca997c2395c4c28da700aa114465480a52bae2ae4740805909224d54a5c8e169953131c5f08e57130a0d5402a83530592338c4c28ca899c71cdc1aa831906ae0c6c32d807f1a7e1bea654c0d515c131a674a86930e0651c24c2cbe11cae30547478451130a015439b872906aa0d4c1a482c918d2131c8e984d910924bc45c1865b01261be4070883f0bbd31a61aa835305923a5452290470e0656c482a8ce297c32f846548c69148a56c2634cc69110632a41aa87370cbe3a045f081cb0e5238f4a7780cf1cf219143169055178d38f674a942d1bc931a66548e9517c231a413688b91c7a37943e5885a9c7b22e46548e952bca31a2654cbe118d209b40208ca929de013c6f2884917064bc402c8e812662332e25d831706364efc05c96df199532a60e584c71951332e71e817f295a3a32654c7370e520d541a482510c8a320e65b94f497c3072c63487370e525a8465486410d8e0d541a4824f1b4e320c26184d9196e1ca439b83550692093c6d3873306a60d5ca5d86090bfa385c0a488010886052c09a8d2317c132de39483492146177a641c7370e520d541a4865b1d02038424885df190653b482a4ca986aa072c1a4824f1b4e1ca4a7a85df0c1253b49ff8e951d623a02634cca91d1e18a40e587290e6e19041a4835504a20a3c6668c690d0a32da654c34903960d5412887370e525a4c88991192b6232a43228e790d9618b43519055199532a6ad8872906aa0d4c1a494ef059203842ef94ed1951446639b872906aa291432d86a300e61b2c32288491705444e0e5969303820d241aa82512d424fa463683550d9631a435192c90cc231aa888c7370e520c6418a81fd03fe015431f48db889612e446d50dd806e593286cc5f1127d432e0c190a18fd617cc62f5093806e3f7c0554e7f8c3a0d541a486290c4e395c73c924b04ae39fa82ace950c9a3a02823d6551d2a0adc6f24ca99d2a3794740864d056e32a27f6c2b5098257427efcea72c9d3dc62538ab89ec71874b624ead80ce12ec15a95d09cff015473f4c3184765b02601c401022e235a297c6370a5d176e2ed928497fb2ff46018c310d0a30ea5fecead17fa1a046004ead8d0e1a0c6174e9bad6a57c273ac40505ee110a738d2990c8939be20488009b87102442084429af3130ca1d48fd808e391427e88fc9ae7019cb164d718f3647ea100c04d040135be8bc862921cd03e601f80f89a8b092469d4d3f896256fa623c273188d080612182009a770134933809c85770d7c15d40f9943e4e7407c4c9997fe320464c8c009a4b19f46444c2d8cb6349432c4bff97fe30b43428c3897ef19dc33f8c0097e715e42d34bef97de2fdc33d8bf2947b24f469d49fb84fa526a4ecc4070345087e202821f2c5508060e28200930f27c44ec84b1130e1b3451e89fa9a7b1304349940499471dc43b9884c990f321c9458124990f1ec43d7917893ef114431f40e199460384643866f0d0e32724eac9d513ed261e4c389fa994703846438d790ce6328a692c4cd0dfa12b49b6924e927b24f46e18d450cea350a46ec61d1a4a23720bac17d2c7205d269dcd3b1a7a35bc3408d709a7b19bc3358d729a7734fc69d86691a79370e33b867b1af1349633e8675147d23765218b590cf22d0244dc89b236e35cc46e8d70992f320464b8c99193a19946424c998cce19fc6a14c979902326469e86731add32066928c810cda1a1469d4c819a4a32043358c969a4b198433c867719052f062ff884c96131b3431f4a3d8d6a0492081c2910f6a306a07dc10301f5085e10b8dc28de70e1cab280972b911bbe13c8a56827b1bbc889813d2d7d1bbe3778b0900b91bbe5e08f63147a3f7c3799111027a1bbc6924bc1947a4c347ef4a3d961228f47b192c510ea240c02e813d23a6446425e8a1521ba444251ecb0900ba39d47388a3d118259748878035009a411c86584fd1b2624ac47d862d08c92c2609e958685731aac259413d827a0ae488880cf0de50ae609e82b9019e3f7a15cc2b9221e010c03394c9276e21d48498881277e01742e1c4c50bfa11c62bf848d29d50ae6a5c813d057244645848c15024a1a4c381924b0c3a411c7568a1c857339bc88985c31fbe04f4027929909ea4c5402e8b09182a04944248e751ce20ae4b72904708e2165a584d0cb1092170c7ef813d009e39bc8898e751ce20104054924b10f64a6490384f50ec24c5402e84c5161214342974b09898a39bc8898125286255e42cb45c3819e04f609e910f1d36444406a954b0a5a3d8c01b8e6f222602a443d9207115252e4ab9904700ba04d42f8879316122f040da87a50b86446274dcf63027a443c03094b9208e12449aa4e738f5a365a737d4e108d639ba09ecf63092604f2737d10f019e3f7c02186f322224edc0339093277a411c50f887511024efc02e848d24d134968e991188de738b48898fdf25da0174692852d0de5349625f84c322b51bce02e84c3090a01cc23d8f628b875b440bf85c324361bcc66086090a92165c2208c57adf235f469286811a412c262968b091fbe158c2f892c510ea21ec48892070b8a16443d28cc10c1215242cb84411a45) (ReplayFast.packedGroup 6 0x39563ee8e549d3706f48ec46cf85321b3a72ad5f11caa3a6a893c3312d063d8a6b3cd651ace208468851198ca256ba889c48d2a05245e27a891695673d149538f4086eb08cc1ba4a9395262acc2858192a2231ddc3ba8482958b0a0c8b143d1958a0432029c0530a4a0f4282ac4c32601411e74a86cc9ee31a6413d86ba9ec70a64b6e4ed9891a4aa2752c48d271d3a5e3268ac89d2b1f243ec8a589d1f09e49e54e8d8d9209b4b2c47218c5a518a306c7470f121834390492b89fa11242c789271256225447d869126423912505c92911b2282c2c84e878ac65a1a70bc7ad2b4239ca4a4c6931c2d250614591e512822524440887f23ee00049494e818ac6560273fc16f0af22cbc7bd81a69ccb172c15287e90df939761ee843e8a27039c02881730662144c0894e5b898a15ec2594e5789da1a3a72ac4ad275e4fc2726c04328de516a71ec0431c79392625f82b50fd61b9a188c70b0621390e3888e5480fb01f432a84868623193415683109c7338e49b04e3dabf64cd247ec31d11f938863518d889bff01046ff4e178e064cfa6f8c4c71cc6034416194ab1d2d2dde3018e62860709ccb679360857f1ed4ac04241a44201d418182bf048125ee5bb8b8505c62dea1fdc30d07f647846d9478d92f61e344ac869b0fdd37a61c285de9bcb10249424167887e57fc20181669bbf0cc40288ed88e871d0c27289329b8b10447214db38e960eec1924d7d89ca03c4283471d8e321c74282484f8832213c6be85969b4f1d64aac43a182b20e82095c12b2a2d368e08083d90eb24fea665c2f92bcd32a608d813a937f046c27280f10a6a26fc09d47bb8e922ab44698867123a25e4282871d0f75326664d8a9b0d99320e00280ae98130434088833102f12f8636988070e121fac54d8d4d1af619bc3398d7f0f0632924eac7a52b012616b6686c8922f187419b43198d3e12e448b425597c2131426484c3063222c47fb898509ae275412a4985892600f44c388b106a60d5c18b831b130a3b7473180611dc2069c6fc93691c564edc7328e4900a247340b54985872e398ca8e8df127924d544e18e5d1c4201444c24be1863222c476d8ff7196e095624993a5130e22c41aa83490c3a24f4a7a8a4526a6095218cc987063213242618c991b650c664c3831908e62f82477cb2310e90c664c38c0911621cdc18c80430c3a0d546e284490cb636cc2468ca908c217f430188f7193236fc6dc88ef03d2373218cc34906aa261c6048dc511620c6418a8c8304aa0a54a5b9353040a1b449928a4500a21e946ca84871b66123465485ed0c064d6c6dc4ca9930e22c47318c989907261c4588ca901a232646d984c3190532a61aa873715c2196c4ea889a9933010c18b831b1b1e4edc0338d9b299221d444093bf29ce5122604d2af130e124c2468db309862f867168db917c2363ca64887516464a3c6df4be1930e36cc4588ccb2da20b0c5224b8d84f259b24eac729069252d42ef434584f20d124c3c9870da6291439b872900fe2e34322834913aa22c45cac0d32969261e4c388b11723034cac349879162261c70f8f02971b01fc45884790492013472d4987930e0d5c45894df06a6069c03f87370e52034c5f08deb1d7a062cb178b95171a191433b8b9097c3034c1ab94df06a6069c18b831b2d0205ac70f8e07031a39324c3c3571162537c1a981a700fe0c5c18d89871d8a37e40698043276e3924b40816a930f22c4a6f89871c3e381a4c3c07f00ce4efc4418877130e53f4a4b84f5262a5324760498780fe532450f8e1c80ff22c403f94b9130d27562ef8a3c930f013ca6f80d31c3e1374b4084e1253212d426285ed09ea5894a5a8be1130e27546ec8e25262a38aa4eac35301060d5c0d389d51c0e37e46348dde93ab27547778e490ad253924eac18b16e9261e7858efb262a383a38bc7170316060c6fa94671bbd1c5e6fc8eef0302519c7244467904a20845f44175a3a228da03fc8b1195211443998729062e52e42338055254e452c94c8c990c121f7c03f8ab9094e275438b84dd05f6368c4c3407f86ae0d4c228846700aa32642fe81a70e664a9c8a587290c121f7c94c854f09ea52e41aa83170636016403f8ae11b4605d46044da3862e0c54149953907d930261aa835306920d5c18b831517fa0bfc17d83ed181237a4752941300b932661aa835727fe369c26c446786ae0d24a5c814b08a21cdc1aa83530e720c5c18d825513aa368c9ff84d90cb6128cab084c50ab2069c28b816b02ee326403f84671571368e1aa834904aa27546d194b90e6e1ccc39483530bda180c30485fd0bbe200407094f50cb6291432084c315c24e8435185610dfa0bc436687a52b0237d46dc8e251dde016cb7649d5a972129c00b80a71c66136494c81770a9e27526d1c0370082368a6d3c07f1ee1332e6d980d1295532a676d88b098d31fac20d4be186a60d5c18b831b2972069c0b58176930b016c441888510ee21bc58f8b0304da089cb4f48b197c2395c39b873306aa0d4c1ab8c691b4e013442492f1130a131426484c71d1a069c6f28e95100a0b4432f818b1161261626e8c691b4e2f8472b804d10924bc474089851cf2033c6f2804300ce4ec46654c6997c2395c4c28e791952385ca64887910de31a4740848f23ce4e941138f6298d331a47168e86995331a474389851cf2)))) (q (q (ReplayFast.packedGroup 6 0x350433c8c8882b30f64544411d823a33c46d18c32823b155469c831f033e32241b4811d108e23446a9874b100e0da42a685531a5a34ac272858b0a0a1eec48c83b5186648dc67d870102b1047608e819f19120da418f85551a720e142a9843f0a9a34ac1d58d2d0ea22ab4469891d2a9e30cc2c583e11aa504760cf8c8906d2155469c8405080e100c66f8c5b19f6082c2a9854d023a34ac69687010ede237a0cfc19f0423048c6f4419f863e0e140cf8bbf012e0bfc4ef843a833f211c6a982110e96201c6a685551a7215342a98d2d1a5613942c58505123a25dc3e087f10d6a067c67d431f8aa6048c18f8339908e37a218fc0ed070a354c18f836919122efc04b82ff2acd0c7e61980ed063e0c8c5df81cb06721bcc64483a1039e0f7465f43a192ea04f219cc2ff05fa32240e78cbe863f35342aa8d39104634ac2c5875106720c94433897906e61fc467d86b508060f3418f8cbe86e71ef4a848324867f219c492433987560efc1da8cbf19f6100c18fc6b1221108461d583bf076a32fc67d82f9080644220f7c82505c610aa0cfc3cb197d048e3ac8cf10eae34ac3a98d530efa1dfc091819f1a0e08441d583b519f6100c21f419f8eb233c40918be506d61d5c69580f1061a1d546a087531aa606ac1dd94a7119a234c4339237123a0ce42a48d390b16209c3dd41238aaa34e40918c5b033e06bc683419f8eae34ac3ac8cf10246316c3a98d530efa155469c858b0a9a34b439e811d2a4230cc38089211376248c2db85e50ede0c343aa8d4103de337c200819f095e0d1c65f820b199632220cfc369063e322402e8ccb067d048e3be877f0eaa35043ac8cf10eae34ac3a98d53033e048c683840708860dcc1b4926086e712bc65f8e5d1865048e3ab8d2b033e048c3a98d530eb233c43aa8d4106ce0eec6d9876503a603b46449565177d067e091854d1a5a13943a98d530aaa34e42c5877f0eaa350439e87290ee2234c433891d12f2140c619819f06e6337c8fd8dc51a8e199c644437386e6067e3be875919e21d4c6a98407081a341c67d819f0fe10dce3bf877d0eaa35043ac8cf10ea6354c1b98d070776067c31387bc86e7552472e833f879a4a2c65f421183de337c3ac8cf1061a1d546a08d530e922f94078836b155a23344698867246e24744bc82110672152469c858b0a121c7431387be86732f943a484f515ee34b42ac876f09ca046c4ad85352a9e17b430684b70ac64dcc2e54211a46e1d64678836b061a1c9410881ad1a8e34e42a48d2d0ede257460184730412196a08ec117023a2f942a68d2c83df10141c28de90eaa07bc644827585e6110a0f7cd410cf235320cfc38b0aaa255c69c88271aa504066a8827519e230cc080810503de067c68383e91aa6208454183d319f60fa46a98c891a0e1d141b98aad01da0ce42d08d2a86731d146838373064a2ab402288210f160fdc186876911c22f942a5836d1a5a25944b489150e86285c3dc862308561c4424041ef8202341c0f78d5084eb30cc0808d071aa20f8c0f7cd4d109e19d40f7875b1a8107be34186750cd232246a08d4703e21b1c96741019866354468381050202354c1d585a303de1fcc67883ad19f61e5c13a8d410cea353213ac6c70fc907be6a88d070202354c5f2827519f60eb4678877b03dd04061d583bb076230cc6788cfb02022f9413ac3ab035605661d08c5a82030df40809441255234946a041059aa20564678833f06fa041465f8275075651046a08c3302020ce46924275820a32fc0ac8cf1067e0df46a882750ef60f949508c8884eb041465f8d5102b233c46838d39105a21442cb83e31865041619f8d5102b233c40828969142e259448a8d071a7220b41b983bd074a354c428873f0b2e30cc1e78cfb07ee1e2c21582750f710ef61de8d53074b1fcc619433f9a720cfc68341059a0e34e4082833f83622f92082cd39020a07be644819f8d063532082cd0706e620b4a988d2b020a0cfc3a08d4082b3354469c8d07105a0db46838d39186625a450b8d5103622f941d2882d06e6067c93481af085607bc66f8c5b07ea33ec0918158833f35441b98745074a25944dd8aad01da06c45f282d5177e55a464482e31a9905660ac819f01862efa1d2c3ab07760eb46198d5319f60e940d78c5a8ef70f943bd52a983da564a950d4410cfa35024bac3850876353420282d919bd1ac617e8bbe8b43341c6a68d5319f60fdc2d0833f0672350465f82e10a9e1ac41b98d508b43354c6838cfb0762353441285a119e21d2c2a78d51109e0fb433486751a8e350430881f125e60ec41fb86af292a0e6a468c437100e0eac4238d4d1aa61d2c9548cbf0d6a4a8466f8c33079a33ec3c587b912ea234419281cb039e4d2c64452a987ba30ca950cc33079a4a2e12d8cfaa4d30fe42155261991248c617f8bbea45f1d5c6f45203a542032a900c5d11bc908463b68211180547ee3ba822106c547c637b82210df934c66998c7f0cda34c28f0c42905d54766b70865b08ae00ca8e6d197031a42e28e5c5f52d6146fe3e8829506161b3438d86392712142ca3b51b7884257a24b8c28b05564d0434c8005000209948e58970a2d31314261916ea2c7216c10a94dc8e430124390515b8eee54ca8a1c6a309aa540452c929f03c144fe43e95e09b8b08546e2513985321b42898c0432525) (q (ReplayFast.packedGroup 6 0x3ccc70e84910642418a0bdc1fb076e05ec02686330d8618741e78493091a100419083f51f1d1006200825487eb1d6c1c586571f2a2f847c943cf83f605ec02686330c761b0c3ad83f50716195c1e784911f163e145f08f88879f0f3c8b743f5848e17b41db8035002e18ec36187a50642219476085612b010f3e3ad838b0cae45d45f0917283f7091c2f683b7006a18ec3d2960303f63b147408ec083f707d412f82470bda0edc0bd81fb00a2007401a80170c6618ec36187a506420e2c32b80e10b46153c2aa84d7096652f42b0868f2b02160483281770b410e2e263833fa3e2292437b4321802e0054361886509860f3a12fc7750a99091e0bd86c3048e12bc26386f6848f097c1db817b03f6014402681f5006a18ec0e586c727fe1d6c30e95ad01c20ce41238f8322f645b4660928f142a19342488fff22ee24246a38d31111616e451b42478642330426c928f096a0cfc7918f8d1f361234123433f892634c41fa850108c61ad447b852b09d22204481833f231640241c58a36867f2854a659017234216dc51b4321a0ca3cdc26c93ff098e124c230906f21be41f212fc17b00a2013431d825f0642158c19f8f3309b24ffc25784c7096a418c835844b0922285432689051a86351c36a88d8867f097c19083b702f607ec028804d03ea00d431d81cb0d8e1d6c30e8cc109b24ffc25784c701c20ce419f848d09263cd219fc4611a620fd447b84fb1102240c35a852b09d20e2c19f8f351e2a570c79e433f946e0cfa1c5c5b70b7234b219fcfb5142a3ef2190c051009a00d431d861d064213649ff928f098e41c479c9083091a437c2304321a51e419a12fc3b700a2013400e80170c761b0c3ad838b0a5613ac259825f06423dfc660928f098e45a47c290012302193428a432184be07d425785f11a61097e00b86c3003a01443ad863b076e0e2c29584eb0966138c274817b03f607d40e586c70c3a12bc07085e50e7a154c19c833f0e3213fc342866b0c1a31cc63c8ca1191e0c8441782e107fa16d412f842a89ff13fc3398d1b03622f9a27fcca5193a324423a85b5273e45a219fc6f10de618346528c9d18f631d4648836708ea16d4192833f0a610e2e1db817b03f601440fa81cb0d8e1d6c25780e10e02179438e84ff0e7a188c1c5473d8e7a358c3398c948e7b1a143358c928e3b1c74342866b19151c766aa867319190e2e37886f307163232378c6850cd618346398c7919420d9c41782e10de10e2e3798c0118ea03c45ef838b12ae1f4c0be46f38ce635ec67a86f31a351c0669886b509fe188c1fac3f519de32ec6428d4d1a061bce1b482dd10361bca1fac3f50cda32e46768d471a020b7c1b4870087eb319c6388c7707ea32241b38701905e1bce1dc86f187fa2b3c19246b59a4e31f43368d2889e7005400c853909e6128c24246238c460ce4358c17d17f9188e3e983e11bd22ff229ac775003a005c31986c30dfe12cca5e857b0d1d0f3e1e784848a0b15f434743b78c0607d41db80e1095f136426184c72b590ef625785051992204466343b78c0659ac3e387d102f607ec02681f5003a00d400b80190c6618ec36186c70eb618743b8895706920d341c5929f0d1e28cc2ac84b3132614e432d87d112ae0d346f487dd098e0ef42f283b70b2e017429a8be1091a455a1dbc60d0d0a19cc67a83b9076d1836306866b18f60ee463a460d98f20ee463945e588ee31b43358c6a88ef1a143398cce877b1f446f48957069a13841c585590a5a0ef49d284c7096a0354180847722d217cc8ba45d7a24a0aac80245a397722e6c3368bba8b433064614454d8ee2038229ac59700ba2f848a645098b2e0a1c0a44477854a11dc482890911f2222c2308509243a3e147c589c11f11142680090071382401223bc477299654dc7944505902e20a466b44af99a233544098cc4880314146dc43878be256020bdc1f50c6610040bd883b107a20e42578387265d14161398a56895f05ec41d94f082f710043c8877303ea18cc361875b10020d4c0bd868e8803007400b86c30bae100426884d888031b0c0fa86330eb61004070883912ae0d2c91344018ee6007400b8a450dfe35c4259417b8f2205ec8b38a9b100a0e1e1c380e082f7014400e8017095e10043e987d11072038437884b30b0205ec5fe44018f2210041ac834b0cb6255c070450386b2196c51244af802e0054266848509da4e82200d4a3003a005c3b987ff1ae2527a1facc8518ce0b8463b43cf8eee1e5472b43bf82220f44afe43bd9a5e292469843b79a32292468d43a58c8a0a5431f43a185fa0be4050438786b21fe432c437d803e0df433b867515d90df6574867b16ad0c7e383828b1fda0ad4000921884eb484450f4211870e37120f5c7550c7d006e125804d0142006c1be81fc833f101c20280c882471394654891b0a0d042609181091bd104762028274821304745f28c3302120f64678836b11a104264258d39023a2f940d68c5b080e2efc6a688471aa604241c2843b05fa32fc35a812501661362084c3ab070a08444238d53021233c41da83bf19f632fc20186b1087504261088d4d108e354c1d583852bfa042421d840319f60edc0cf4109a46232245df82f719be0eacafe8da7062a3534091877115f22bd415286790cda35046a386111866042407e81eb1859067e65f81f903da) (ReplayFast.packedGroup 6 0xeac223801d005e03b41e8812f2ab6075c19b89e307d20f8c1ee83d302e605145858a8715762a946ea8dd31b9e3e743a38367155a26f42b485eb027e051c4dd81af0daa581453780dd023d075e11f804304da547c43c886f0a62007401780b907a204bcaad84a908ae11540eb85cf1baa3e746e883948b9f007401780b9028a0f421cac19324f1075e11f804304da547c43c886f0a6204bcaad854d10f622a443f84f709f617ac2c58145047e09b4a8f887f10f622a42a68531008621e4437812f2ab617ac2f684a1095217c42e78b1b0ad221d48e7925d01da21f445e88af0bd202e41d58447004a374c6e8813f028e1b54065963102fe4fac0a492db2c0a06cc1048427001a037420e886113762ab41ca86a104ca0b5c16d81d724723d8414c8fa68dab374436a45eb8ad204bc2548447004a12840da818702fe032c2e785eb028a374409f81470dab4fcc18c8fa88b9f05147d1453188a608fc2a685311dda3ba400e88c12d1916b6acb93c1035a2a2a2d0c19702c914c62298eed1dd209b411f951f10ea473c05c84a908ae1154a8184f50a6246440c988ed0b5a23c485c8173232e509483b453188a614c40a4823f008609b4a8f887911f6118430e950309ea3bb4774854d10de02e4018801d005e4ce483b83d12cba04bc7ca808f151a089c87c8ea11bbd153622985a1202209b411f951f10f221bc02180b9003a00bc2a6950309ea173c8c8812d20ee0f440978145274e3e522e7c26d047e1534a8184f508a616848088eed1dd202e422b8455032623b447891cc8a9b114c2d0823f0a9a4044136951f10f6481c05c84a1251e38cc8cb9191031a364c85c89f502da41da2a6c5a108a609b411f951f10fa22bc02180b90a9a466c14c8a5b21f115362d085310e220522298c26d047e547c43a88810a9a14c22d0c23f0172168414b943e8b430524136823f2a3e21e447d80b90b42173c14c92d31fb9173e0a485a104da08fca8f887911f62eac81145a184da08fc4be951e82cb12a40b242698942137211fc26d015a114405c845322ea08fc803826908a2114c8ba887910de05249448f8b1dae3b4c00e88c084d309b414994df21de37fc7c5423f88a202e4229917504da12ec033823f02920a5c149918721de18a4a4e86990082070499f91c70d0a51ca11fc45308a225cc8ba420b92e6401a05cc45708a608fc05c820b04d20bbc8dc84fe84d302e4250940904d113fe22b84510daa28ec33c8683167213fc5a84269804a02e4b18823f0b4209b425084dd09b20bec2e7951f10f223ec379804304d228ba2e7c4a109b211442e7420b8172168413684ab08ae114401284a108a61bfcb1886fb06ee196c1a68359087e0c1c06984d90b9e168405c80250dfe58c425584a10df6115c22983770cb60d341ac843f060e034c16a848d145e2adc1058a6c8dff128417884dc8de7123c2fe8f2b1f461bc6033822e8b9f3e2c80385cf00c221d444085fd277e460a36ac45708a219a43368661148613fc51c46b58cd21ac63368a428c4712ac25086fb16a20bbc306c6831475179621f834d0cb513fe3aa83a4817311040a485a10b2e09b42508421132a13fc0678ab709b212342f681490b2e114480380b90bfa460a27fc4410292165c21089e1132a12a4228801d094200bc06a8ab709b217b42e7887d10f613fc47388a9240e49340dd817f010a59ac9478f9d02fa1fd47d1838f2cae33ca2e7cb1f2a3e3e2a27fc421004a128443e887b119622a417293df24990fe658f8ea723cd08fe2d0826d09fe05242e789a32a8a0bec17880d3159a28fc53b85e504171684136951f10f223ec43a888104160fe41b781490c1a374c6e78f2b097656ec46b88b325a608fa306c26d2a3e21e447d848f0132138c96982951fb9179622890071f162c7c43a88812892270c0d791830bfa2ca22d0c26d08a2114c8ba8043015e21d444085a10a6213fc0a445318a62173e06889a28b4309b4229845122ea010c2cb80af10ea22042a6814908421684808887d119654d4229845122ea16de34296008b4309b4229845122ea010c2cb80af10ea22042a68441029210844ca887d1196033c7ca85a10b6e0a9411d82e48b6f114c21084ab08ae128437d8a6b05b2168e1bb8a2a8b43114c385919c8a9b115c01284a108a614c40688b15018a531cb3491b92a5a467429ac99f0dae26aa298c45309424044a0484531f2a4a3c4e191968a2b4fe455d43b3967a28e43418b40875b0eb452983b315010eb61d783ad149913fe16a85970882108456642df85be294a231c4ab0942118a271d3e30a2a199c9d244af89560a5c8234463aa023c4a215d28902910c863ad863e8573003400491cf11020c820fbc4d3014a15f415c41e783ce07dc0194401869e2a8a0b5c5fd1cc50596017816507a605aa1fac6a3079f131c37e40b9896e019c0c580b9110e49321dbc2950d990e2ead594c286430604afc425f84e64caa123c23b27c507ee1c5865682f70edc02881f5003a005c00a86330d86091c0bd81fb04be0d241aa895701c21bfc52484b30b9e121212fc3210f9207d4123817b04be0064347853501c2153c4c9432183ea01441db824702f607ec00e80170eb61f8426294bc82f707d412383b700a205ec0fdc7d3108a1ac20bdc051009a07ec0bd83cf092612346ca83211e690f3e028804d0c76))) (q (ReplayFast.packedGroup 6 0x75e37f871908c602e422386ff0e3219c432582ef0956114425086b50e2a19a473c82f915a22d0451286fb070210f410a81d703e2094235ac6ff0e322d643378aea888f12ac2509501088d19c635a867116b11c663118719070a2b343368a2a8dff02e438e877103520ebc31187190efe1bfc39e873f0cda209451c86c7148d1cfe51f867315d51cf63308667147d1c7613584638cc619845ac426b88320bbc05c826b08c51c661c4862288c7114422a8b59027e2d0438a823f0d8e39e473e846284d7106405c84550ef220ac4168815027e2cf45948b630d8e1dcc3c8826b0d1e0d4c2fe88008de71dcc3c88a588dab0d9c6d946b181e240e227fc27322390be62288453224a193488e42f38eaa1912177c6d505de0be422984570cae12ac17986cb0d921ac427f8b3d0cc6199c5ac8a31147d13fe33084ff0cd228c45a046b189561b5417782f905e61b2c364845708a6195c5a68b3909fe19d45188b5085f3114c22b8657017211441a483531d3e3af4766843f084a3a5a179c4ab01720bbc17c86cd04d6111c36a84550d1e1c04179444788a6115c32b84511d7e1bcc76742f381720bbc17c826b05e60e2e018801d07150e96ad581fc85e712ac05c82ef05f21b343cb845308ae195c22383a5047e1c64179866916d50bce40886b115620bcc12d8a788e332d444088b548d63204435843a581720bbc17c844709561b343cb845308ae195c5ac8b4d16c62abc40a8acd04b629dc179867085f3114c22b865708a20e943638755027e0be427f8b59169a19c63388a3e85df0bbc25084ab2a02115c228845303520ebc311834d07121dfc32d8a590dfe1bdc3c889848dff115c22884552aa219149c346238956255c2ef87550d910ebe1a487290bbd0bbe25084ab2a021b5422886230c961bec95986f7236a1bfc33686690cc22d045218ab105de2354a528a63075e2b4237fc4a10c46192c36a84ab0dee46d495986fb2a0211445ac8aaf0cc619c459e8a3f05de2354a528a61159a0ebe38083af1d3d188e25084ab2a021b5405c845708a6188c5a683770cb623741aa871c8c4737c436a82d508ae114400e84a108a6188c18a831706920d4c1aa8e9f130e338c32d843f0dfe0eb45554623894212aca8080b908ae114c31183770cb623741a6835923e21cf438c8b408c47128425595010dee188ca52870123f11cf605c881d0d0628e43808a468e3b0d341ac91f1167a1c66380843f027d1c06255845700561284948879115b51b5605c84ab08a2128436a87012a023b3a380c45108a63afc3ba86f38c9a1c245a646d5852e0b54228801d08a609ac2578bc3130e36b475e822700c212449b292c48bd71e4411f413f827e2d745ac88211599173e2d08b2d1662207459445a18b422d744148b668b43208c40f8b588a9b2b7c579882315d514d63c8823f16c620545ac444794d229844088a62847f08fc40c882b16d510ae2158819104a2dba215cb63101e2d7211fcad710222b42105c085139d04fe09f8ad5103a2b4209fc82b104a2d9a05cc451088e082c7c5842b230e3b5c769823f017212ac22b845508a6124409f85970d961b34135868f0f2209f40fd8a6107f214c63368a5c827f04fc228842b088e461c76b8ed3095d04fe22884470856461c76b8ed3017212ac823813e88c709ac3c8868e888f082c22381490086114cb46823f017212ac23186cb0d9a1874230890110fe21cca8f926b0a1237546e88e9488c7082c2238149085608fc9378fa6888f114c105968d0856115c01284a1088e02640689631018a268ca6384df237246c4a968534888f08fc16a8255088e1534030804308a6082cb4680b909561b2c30e846111ee240c96584630a611536215820b1baa3e9c298c4af2d91111e229820b2d1a010c05c84ab088e0264b2c86ca888f02e4068898e8857082c229842b2d1a4aba215c23f041602e42288f8b09220a0452a43d383164eca11fc20b08a2114c8ba968d047e4abc8cd423f88a6082c22891752d1a02e425593212749082e229820b047e04fc7768ee901720f4c0eb919a87a7114c105823f02921144b1e9174841708fc0a483d308a200747698ed71182082a1e9c0b9029209cc2468a54872b12ec4b8423f894250220ebc4ab208d05961c98118827f14240a480b90b2e1104b08411d8702047208fc5ed09b102e605c811f027e11542a685a108a605940c885410a62115c00e8025019e266404e899708ea0ddc4cf413f827e02e42a6811f0b4209b411f951f10f6481c22b8dd51ba23e8c0eb93191f3a05c43018a9283af02e42a6811f0b4204fc7d18dd11baa05940bf826d047e547c43d88a9003a00bc27a83951f3a13f42f88f3f03ae06d21cac45708aa064c476413f8172153408f85a10a6209b411f951f10f223ec4378043003a00bc2478ee12ab6540c230812f09ea0f440b49084823f14c42a6823f04da007408f813f04d2540c06784f51ea2047c298826d047e547c43c886f008602e400e802f1dc2556c81981d7825e0f4209fce531ca2123c4608f50823f047c11f826d09ea444c298411f8a621534136823f2a3e21e4437811f027e075c25489cd017212a41f489c483af14c42a6823f02ee41fc4c58ee1019e3e7209fc58702ee278c4c584fd019e03442158f3e823f14c42a6826d047e547c43d88a910f221bc43f80430172) (q (ReplayFast.packedGroup 6 0x292c5aa8b2113a20da4194415983d600c46f487230bfa487a018c1eb245e02e42a681eb070a04fc1868dc30ee2102421f81cf05aa09542578031061e191c14995ab290e07543aa815908c627d2187c1cf01720e7c41183a515fd07ae08d80b903d62b0c4118acc83d707ac08d830f15022adc08d8549157e153c55d81cf08b62b1cad58623145615541b489b9010a26fa187c1a903d50c365b18823166904fe05c87e9027e14c4408880b16cd04fe3f480b9027e0c342a7830f041a0e2c54c83c9839e114c2a48555163a2bcc4e7845b06d62d14ad58649148e0ca45a9420d8a9e0c54106438b8172202c186854f061e073c2298a950a92155458c8aeb13920e7c1b595ab0c9228fc5a68329810a11d44df430f9616202c582430d861a202c4068b28861b2d7440b8b30841b1dc425584a9003a00bc2aa875914b21e8c20183c9269e04346d341d7861a18b431094f7065104fe08d838b0171046e09f811b08a6075cad58649148e2d4c3368b5c83af046c5798b45039e116c58587570f061c0208dc0b903ae04fc2a7811b017220940e7839f15d5046e05c882508ae115422995ab0eaa19242aa842b160a28fc4e48b4d0a9249143a4836f0eda083458c8aaf02360c3c1fb83b111ae233447081a915290f3657c8b4908b62c3a09fc0b9083204fa1d2c45b16490e7e59e845b16090e2e56a880b1599074e0e98ad7102e2b32135c1d31585082e3a98205875e1bca0ebc1d716ba20bc59841d7904a209c59441d383a620bc40c8b3483ab00c400e83a50409074e5b1881b1651073e0e784a11c65073e1cf81cf03ae02e4018801d03a6075456a87e307ce0fa410581fd040a1d6cad587df0bd62b32105c1cf03aa2b540eb87e307d20fac52941d5839e075c22881d5088a2b1c56686610cf209aa0eac20b0172075c2288c870352073c56681d708a200c400e96f705260e2c10241d3873e075c05c845103aa321c1e683e30416074c1498429247d074e22880b903ae179429a8827104a115c229864716522cf454a85491632074c51f8aeb06ee175a2f2d0eb0f5a439a2ebc475169914d6228845322e21eb48b643cd817220940eb867108a202e40eb8c87006200741e685d71d410f36018801d041656ac359420b81721e940e7813e83ab0e7c0e781d7017200c400e81d504161f8c1f383e9079a08143ad85350fbd0f360eb87e307d202e422883cd14c620ac530420b83aa073c0f5c13f017107561cf81d50bca07ac10583e32bf9082e0f5820b03ae191c5a2845708a60ddc579866516a5082e54c81d70c8e2d143a78451148e074c873820b017215542fa8b308417114422a89cf0d6215143ab852b163a03b408d820b13591ac64e78451003a00bc58583bf0d61191e22b84510c8d07ae0eb845708a207ac0e58b4503522a643a786b51662153c5858555139e0ca4469891d0a9235f458e46b5817220bc5ae45e5806200742f2838b0d6706a410246478eaa191a2f2c1d514ce075c1f541d5873e075c05c87e303aa20641f383e9006200743a985e5040a19c653083eb88a20f320eac39f03ae1f8c1f383e9006200743a985e5040a1f7c3c8845114d22a741f58b490d6607522f2c45713ed0fae3a981d70fbe1e445b1439f839e075c05c89e10bca19c44fc839f104e206c4fe8a010ea61e443ef439f8ce227e41cf81a913b50e7e4f4867113f217940e789e103ae02e42558451003a1154250802f063a1ad44d7810b0dfe27f43f187530a561f7ca5789e3073e1e5c50080f107d620648349065205209b42b48591125e1a6454846ff839e278405c882513e91ad6338855513f119c60e789e1017220ac4fa45e5839e278405c860313d220bc4fa453196b22d8c4048b5c88c7208c4f44405850209cc89143cd85020f32160c405058107560ea90ea87b30074017810b0aa2044a1e6c27921d5073e13481cf2a8a0f340e781d708ae114422983d905ee19c42038a2108c6195c29844638956115c250845308c6179437d467188a22984203c2812b6d0f660e78440879b073c17f8440839f075c05c8451004a128433883dd07c20f341ec81cf2dee1ad41c084068d6b075c22896f70172175caa886b50dfd1c065238af30cfe2d1237fc451224643ac1198a3e839f114417f82f70bae554435a90eb039e2884513825b14451ad63878a61167a1adc5ae43b391ba0eca2ebc45708a200c400e84450c7e0ccc0fe4407888639d420384630bae29da338c1d708a219c422882ff13ea275c33686790d0627bc4f689f90eaa21a2338d6f713e907463ae852a839f23940e781d1151d188e56a80b908a604fc566864910462b2456184750a922afa105c20b15e5175e06585a38bae0adc1568fe0888f447c1558ffe887b1094214910e85df0be41778a4685f328fc1c08acc85df2074521426b88ae114c2d18ac8847f110c56841d783ae0bbc05c84ab08ae11442508453088e0be438a87091cf2449411f8623069a0e143bf865b14b21bdc5648791104a2d4a11fc45105de02e417c87151cf2111c0eb845708a610f409f823f1d2a1c04306837711ba09ac563460d96a219d459c443d85de114405c82f90e2a1c24892846303ae115c229843d069a0e0432d860d16a1118e25584570942114c281443d85de110a17cc1d705de115c2298b4d06ee196c1a683590c46237413584431599) (ReplayFast.packedGroup 6 0x4ef488f473d9faa537c7ac47318a5a5a9a38cd2070e311c7653a81b28e33429436443ff8aea169a1cdc3ff03060e6a38bc8250375074e11d81d28e031fec37e46ff9fa24ce47d646f58d522a4a138c42104e22d6a379d24f08ad1b5e2b0845689a355aca30445189a2114235ec57d08ad1ad614c8e4a8d671a8c9a146b1913e5092339c4410cde33fa185c7d119460c2a338c6a50b9d19be3068149084a04f2336c57309a6115a335d4890b4d19863eb94228c93127435e4647ab0a04f223cc0e51ef611e2311c01928d11836210894e8bd7300c08b889702750efe025814501ce0efa0f3c4ab0b09007600e81e683ef00740fb45e5803a4d7a2f0c01d2d9504ae00e812a842f007410b40fb803a03ea0f0c01d03c1177600e93ac8baf0074b4d45cf803a4dd228ac01d0de912ce00e8ab889570074a5e44a1803a528210dc01d043511e600e8bd688c700745c44457803a12ca0f1c01d03c500ce00e803288ab21f445e905c87b321dc45c830284ef09dc970432fab260cba1bac62904660f62024c04906e9114e4a58d8488a31fdc19f442388460bb21ecc6c103b20eec17643cd8d3e0ab4aab8d8a87930f94b0a40f7912203da1dcc46b20010eceaef81af03562f6a1cfc76124d90dfe98595b124961bb4af6854722a90dde2b48afc86df17b426f433b807a119219cc5b103162e3a180c06709764bf400193b685e724e43ee8daa85bf00743ce969b13690b4e1bd81f306750a8e22d92ae83df0dbc0f7421d803a0874111803284d3038490794f4847f007494282a31001082ea7a8a4901c108163048d6083a708cc7af41cf8bba4a120acc4c3090a379c241413f847608dc869411b814a0b32084c711250102e601b8991163d00c601b83d2803b007401881ce8057182442b401d803a00ac08d80318942428a015c20b0062153c015408587ba05f2018c0850812007405c884300622c2c0848a99269e27f2084c843006200741e4802a8173021405c8841005502e6204801d0172173c23c8de902b2118a042c01d027e082c425802a804b0d3c931401d803a08fc012845708a6175c1bb83b2804b115c2288320803b0ce410284ab003a0094250845304d202e40e985550a9e152408482df0c9256ac37b809f05a60bcc51589b9159a2afc56480850dae1e3a179c819169a19cc51f42d3949619cc5aa4269908a082a11fc26909561284229820b00561dc43a98845077202e42a783cd0de63a54179834d06960dfc1c2838905be192436386f7047e0e7c09e830101a20b4a179c20b05e600aa11fc23f159a28fc16e8a60847f08fc525881914550f36105802b108a0eba1dcc3170f2e1dc43a98a58875b0f7caa2439f875a2a841dc8a7c840b1d4c41c820485bf042428a839f10320f3211fc2e305bd00ae11f8109005619bc5ac866b16a10b861a483530c4508fe105823f02121824330423f847e1dcc255845108aa1e442f0820b10760b843ae859f2a5e1f841ec852a85c3082c41d80b905c208fc084839f10561832170c67105c1178622b84550bc90b8611f860d15a21784204883d0692188a11fc1090cde19b4323825505aa0d4c1a48b590d6208fc3ad845708a20b8c1708a430bd6298a358c4a110761362338c1090cdf115c22986870cde1a043388a3e8cdb0424105866d0c12046a338c377169919b6421866180622d743408b668c8f1d6c379420b89421362084c4a109b22bac105810915de115c229866906ee2b9a084c20b0712042457982f3908a255a084c20b02122bac57387a505e61984571420b95d628bc3238aef04162bcc018883f005619b4573420b8c8e2bbc57588450172082c57c881906722ada323ca2f0d062baa311c25505aa110a306cb0715de116c5a045eb83e258fa1ecc9a507b1179618a875f0e750ee61dc8a5084d71e443a9932683a7074c13545e18eba1bca015c45708a600ac32b402f84fa04f2015c4ab003a00ac01284a1005e114c8f891d90ded175e2eb8b590bae2d343318b3c8baf183433086691681046e08d803115a904fe018813f16dd0bce255845708a20bcc3aa81f11611118e39187fe85e7115c22882f2865315d4194430f808a0c3a186c29106190bde23182f683a717b40e945a1807a556a2c4d4df22c515ae22a8e5a8a9b05fc38b4535852e57da18cc44b063114c62b98e3a841b00fc10644cb80861182257c4cd223112a6261848688f30e146e1446388f2452a19cc753067110fe421920080fb133403e442b8812550a018c7a50061100e42a95d287ef1d242c443eba39e52121d2c4192de50e2e2468eaa86d31c3497a43298e621782187c28d09950c3601f967a85ff00fcb2842f980ee28420b4c49102d10bde02a947485df00e488d420d852259f20f5c4bd0ad50756225942881d312b407441598062046c56a815905ee269a0acc0b900622cc42d08b5d0956128422986fb0c922d140848679148d042622b845306ed00c601881eb027e046c05c8109081205645778b5903aa110c1c0868505dd0756018815903d6128410681d514850836018815916b21a1457741598172207457581590d0e28fa0acc1eb0172207457581590942075617f84dc82b302e440e81eb027e00c408484090236110c34382f882132dac40e8b62806300c42a781eb027e073c2298159041a04241e68b0f153a56ac32485490aaa)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1ebc3d8913493db27b47fe49f59bde44fa4f7c28b066d27b64d69172863f4634949887d12a20c7c8c649e9ad8641d2372c7eb0dc9278e316939e8093123402449e1850e49fc05649db8f921b323a3c7471105275e13982ab1307125c24e8982931718a44c549d18fd630fa4e7d43722590c7e18f918e81d71214ad980ea939b1c44313898e919f12b4467924e87770cd41dd49ad856a130434f827307b2260c44189ac939319dc33f89a288131024b3a49c580e649ea3bad2e30d7d12263ba8488937f1c0ca5849bd8b722fd2153c28b25b10506153814093732a1443a8c9e936b060c78b42898e220a224d7c627066d26b600091f6909b19dc4d1455d8abe26b42ae440990ae102442649ad89d204aa181c8bd0605266e388899a86eb21f446589a285130a241ba49ab8c523c624d3d07501ca42da4d2c62913d5268e13995c68f8b1f14201499fab1a4a8a4cdc6292a3126662b185f12ad9265e033827485631c4495b424f842e093a103c2b1040d265601b9580924704d456244ef897e25c2016c02d09dd10d6314862721d110be21a842f1245264e113876a93230a2c11994928c0b1814b5449418faa0f7442b431f8e0e1a4c15a84c112820c7c33386e2931f010c1458e932525120631482330e220104240498b84661202288c2d500fe14424c2c54308d1210642096da91a3201c468497d855a09cc1ec8b4a82cb09f40b2466b8fba0a5c6c4871b0cd50b3e167966292f302bc625887492ef312cac849758086560248bcc9b0ffa1e6c22b4909888219bc68840cd852e0332479c2cf11a523466b4936b1536245c47946e5855a1b921e6c56308921c3425e83cc917f0a0c46846e58d3e1b9482e482d9ad24dac688417582ea2c7a372c8bf0dc9206e3d8958090272d1c90496b88b8335a462e85c11ab91d4e6b689090ea620b440d8d7e8ea724246b68d21102634720ffc75303fd20566818d49102a35324b4c4ad0aee15d434786c892bb35246a688091a952396472922d12b7029c22b491790061ff41a587230bbd233e2ff90e28e0313541638700903f4c3c48b47a789462c322b3c5670f4d0efe256881e856712f415942a98e160aa2185c50f077d05ce302830a819b03340b9431184de0c42277c01909dd0cce31c8332873f1ddc1cf42bb86aa0aea1d2c7e907490b7e46782de8ebf18cc3af45af8a3616ba2d6c0470b59255e0288c088f1b16c45f0476f8ede47a2271c49109c507ee30881fa86e71d2c1b9417382e639523b5c287236d0fee3b5878c86cf0d9c1fd494f8e1a392215dc35d05750e9640a83a4927739bc164426397fe2fdc131492f8a1e4d9a496c7250e5e1f82082cd3519fe205408247739962199c632466997762ef43348bb889d71dcc3cd873b09da13ac2ad44ef89de04aa492cd391a6e202469a412b82561502164c2c105910cce19987678fb21d9a2bdc57b20020604855457b8316060c7e14141899a01cc1a1807d02810d8e039834306c514162bd850486570e041954923899a01f4490d11106c507fe0d4878303fd0d8e9e1944706c5247619384aa9237006470d491589263a62415c915123620ac40c8bd092372f3440a8bce81d703ac01942e3899a104470942d985b2308c60082d718250b6617182db05b22fea171cbf905c6304248bd1b52c1248b2479cd6711e635ac4158d1491e72094411881d1a25105620a823e83af13ec27b81d68777148408743b5832a23ca1a1c77706850ec61d8893b19f90ec61d883bb076a33e21d8cce50762339a48acbb1176620445da42c9a3e20b2437e4411882a104437e49099ada48ac6b288151a2123e66918c5691df0cfca8548ed89264ce2472c7a1074523863ec873a91bf04d402d941e91bb18744db48d98c3a00ea46ac65126b90f0e3d88a07084a05fc7fd83c291a7062c41348d1aa822c7a018c05b006122ce47780a8911708cc5934873801208ba434c8a7114a227c44094e890cf01cc4d0485180961342414c4fd10524e7a427c041066e077c27a9270908f0aac0c5946c908b09e413e90da90873914496958a8f6f0a1c3db4841809e1dfa29ec5ef0ac614f241ecef70f2e200419f40f786462d1c18780f710f120ee316885c9073085c128432b85320caa418c5692aed20be2bc81e0905353142ca48278be6266a410c42924a9207e2518de50df91fee36489170b4d1fe613983368d6707842bb86b30c6618e48a147a78bea1e9c2c847f58cce11f23f9c61d266d1fc627c850112651fb621485f5036d1f9601f92148f8312347bf47bd85321ef23dfc42905d24f7c0db47bd86624a6a393cef7121e161439386448f67094410543c987921b22073c0e701ca16123d1c0e502da044a268c0a701ca00ca211c0a7283a115a17cc23721a9071e38a842281ff18245d440fb838e014405282f92c82080c07d80fd01fe13423cec03d145a11823cbc359149228923cac2731ed91e3e2f092028f174d2450f445387b2114a3bfc50d25311dc66c092208edb101405645278fba44e2292c52727e1014e2928053127118963d986250d7118ae11c842705d9117631584fb08b91d962b492a28d7b1a9c35e475f8d4a478a3aec69f1bad198e3d688310cc65b9c35c4759843a4762159c2b30fda1b9a3aad41b08d11d1e1368a0a8e871874265402f84e600ba3a0c41511e51cfe84a90491eca) (ReplayFast.packedGroup 6 0x2418791c703be16dc07896710d7606d434a86970be64f12103c627143e21f443a939f262e17a4465888121a2397c73090fb0a0213e41458eb90e2212fc13a946b0d2a1a5c31595bb00ca081a595c4fd13dd2ad60c58dbc93232dd44c84873851e21cc4c84aaf8e1e4ada1bac4cd1c650506557814106ea3e1c7b2928f16992726b748f8a86eb27247b68f3b1c5a3e649cf8f7f143e19dc33f8374939358f479886271c5a4e7c7b44141955e1334985852d139250dc2028141134745fc2ea83439c6645e20a0d30b286e14b45b5930b0a7e50dc2668073068601344b882ab097e419c762803f25b21c440a0887d156a4adcacd88cb0f4a19f41138b2b013e35e48c1854b1be6268a5b5c4cd22421754716911e93932abc021943716d62dbc4e4908105564d845c3d1d128d527265b794371c5a010c155936110ea2204a35804326c221f44658273233e04b44e48a5696eb002413a4b6fa86e4c2c29684cd22761754716913496d758f498594370a5a13345b584390baa413a5b5cb6b1c5a41325b5c627256e1c3ca76814896cf2c8c6d84aafac5e2abc5b38f871e661a641408b4529da3e2a5b3caaf2c5e2d9c79d8aab0d3221d4510928f1e712d9e27e962f08724c549478f9e955f58bc218c2d5155e1334719807d1f323e0c79b86990502010c31380ab10fa4adc2f4870f0d7e3e743d28609086110e6313939e8863100c21c843112412d8e3d288f896bb1e94af947918e5e1e440a9459b8fba166c999829a907b131c351833e8f2f37941ef892d02a50cfe19f8797047d04060808815103220446824503898e1a8c592883d23f20a5c2814a25898e1a8c37b8a251c8d140e49681530a06528a4d1c2ab13464adc33f8cdc96b312ec225889516af1a44afd4b5582fe059255ac69905022ad25a9c70f1c2d2d461ca814895af2b5c88f4b4d89de3e125a5c42304da47e25a4d45900b62d222f2c0a71532179235cc7ad0e1e1ae25a4c23b26c92b6601b87b50eea2b625a2c70f05fd2c36387830c953f09b458642fd85fa2a7a5a0c0a70af2115a59ec0bd10e92bb60c089b515d92ce65988178966b03545ba4b318d4647e41f486c895e7131c3518b29107a0a64a524681984a308c3408c1e87670ecc5e98af317d9079e0f38456965b2c843644b29867e1e5ca514b25898e1a8c1db883d0d912c8619f88010f4e0d645244b1d897e00c47c94b19a32a4c548c7452592e644f2179c579014e115c29282f2961f44dc9c2918e961b18748fc47b3809e1eca585c61d26a502f625f8881122202f42e582a50fd20fd23d9c0a7098e3054a048b0706920d5465b92f10f652c2635184c72a0214d414b96bb0f4e52943ad945283c7078c54c4b078d46131ca80842324952c16a24918e95ff06fc4b84afd89ea1bb257cc4c316452bde388926495eb431c8c2818d23552bce0d88bf095df06040c590c288f3131c23c4aed914e1fb2575d0c10602464a223c28b05aa02c485494db10fa21d445e82b9088e50e2573c8c705cd20e69568839013d2b8e0538e9c95bf15fca754ad7872a45b2184c293061109ee314827b00752af655e943095ab230c89e4ad1892e2bf2520ca4101592a968418aa522092b3e13c803a959b130c03996189593409c0c6904e958f42640c691329587049c7d34abf945e414255dc0f3027929462628a509573285c8694ab7945e448a558c28f0fc92abe12a8dac9557532450f8f32954b03cc02e49eba39227aa517c4c1056e34f41408005000228ba551ca9d22ed2a867c793b71e952a760c58e8e93b70a5c4ed4a998b02160c347948a8c7b18f49464a958afe47046c34a91a78e4afa547c6011f09215603392f68f8b21543e246638bea198a3d0c4c10f410ce64038338951b0104b7f48338be620ca3d3c4ad0f4d0aa625c82a885770d3415d402d804e00b2395c0a5014e15ea331c70f0cc50ce6369833881f71cac07d48338e1a20ca2d6c4fd0b59012638580488f372a6c3fe879b0b4d2a26349870305224a0a543cd632c763382541cabd1ccd2a0636496bb261103ce14680f294fb0a44057431189720c42243c4c3090e40dc5724a7995d2245c6a64a7786ba1964a7d41998c0e0662468c7eb11a10456033811494eb3ad47f94a6f9f6e50947e34a6d935a4482486c67f0ed51ebe841939f23410d1e4868346885b04f43d78148861310b41844a6b828620e2500c4fd140129a68b980672009299ea1b910294c750dc8094a618dd643c2216c433085929763758fd494b35b74af6948694ab09e44cc4a538d324bba528c57f08ad09be16a8f59146a070413788b6949b16cc3ae4a4b9b1a169a523c61d1d31290e3628cb288f315e40b78478947f1a649618e28947709e40e093232a3d134602884d086cf0d9c1774a3985224b6251bc69f2d1128be74280ba8eef06049e3940c89131ddc2444a2d89ea4cca3aac6a7263e1d524dac877113e39ac054427784ee01724cfc18b13691e8644082b72bde07a21bbc18106ed1e7e3cf87a091cb18dc4cf43a387461e7c4724a2b82fa2e1a513d31d09e61dfa511c4f504da55b24cfd389084517fe148899e8aaf14ec2ff85569443158c8a94a17808256a4ad14a1180b2488a3d0c7a108ad280606d80470ad2210c722925b035a48ca4fed33b08c90c7e18f900893f300fc4fbd2c3257903de01f80f68f5f)) (q (ReplayFast.packedGroup 6 0x1eca7884c72812050435180b110d6287c43a887b0a0622a489091830fda10a42bd872b08ae1c542c1893b1a0504c6485814100f621ac50f887d10ea21ec465850311523b0c76391212306049c3f68429026e04c40c488d70e2a0abc11682ea90c7050401f8863098e50240338141007e4d8c37a486b828201ec8bb911f22fa208e281882290c7019c25d83d31f09208e4528ab482834a3c0a0447185322a620a0c471010202c40a0877581aa474a0a0c471028201ec3ba84930a464e94585903e8fe7580c8fc4775a61a11c238cc295153105060a084708bc71e9414b94a488e34a3c23844f99c7a57ec13688f70e8647e2238c4f900f60a2423885e28e2f17c459e45e39e6e3ce42f8818b0ac62cf4a64447180f6131c85194f1281211c42f194c910f622a443a8ac90a0640b4842866383021fb22f1d079031a40aa238c07b29e2131ca0490a30d46029c22b85830b0211c42b085ed00861a8c26395012992560443e88750f4a232c28186c90e3638ac842904f0d1e09b4445903e88e301ec26390a3281253c42f684710d46029c22b85612a02389483c904d20fe41bc0c588f3261612bc05e90590a8615249ae88750666578481e4471808625cc238450189fa5b8ca7244f9a51e01ec26386a309f238cca7890a30bda1404a0485e30bda01ec35184c72a02287c43e887510f6232c454850322663bbc8d1918b08524c2c25781b70a92150c0c0871521760dd4053845726ba0ccc87d82831115140e44085ed098e1a8c0c5946b017a0a942b083f508ae029c53888628a03011c26386a30a02001c28184c70d463e5c50f818b2aea21d47a480bd014e1b5a27cc07b0512019c26386a329e217b4280940909f2178e27e939f143e187438c887a89f3019c13a84f88a031404281cb690ac2256c0cd450184ea3e5a277d5fb2b210d0e3f98594840b131c3518503164a2ca49a9407b840a13bc263906900f6178c46f834289df4a3c277820520ce4c3403d44ef80f610e601c805b026a4d5450f887910de021c3429312886b1dd491c420580f608142778435092602c421c803d00b6022c43588810bfa131c9769073281e53ac2bf902e89df081403d8435210200f424980b125fe10e6249823b0132414221ac14100f510c61409700840b4f6403d41b98d320a0495b86bf10461c5a0a0c05b09264d52096c1350316270c44381b880f705040968205028204b4799807b132e3e02096c14100f604b47c88431270a3db2218c14100f604b421a8f90825b010c6ee8431028201ec0968f35162610e47c6412d88620504058858b025a50fc798412d886a3da42468281025910c60a0807b086259242778f8e8863050403d84c708623cd47c78e330a023e32218c4351e62265c7b5414180f610c40a0906922e212ec033803f07a6178e947917e828301ec21881410512178c2f3d11d22da5ba4a7691748bc70a2443985e32dca2b5cb748b508bc717f403384bb098e412488f8a1f007e0c0443e887510f64ecc84a85e91226240c903817f0afe5b942f185e7029214b43f4866308fd21ce03383950deb412413a9120828301ec21880d3028241a48b8958700ce09d48bf414180f610c4263814101a6561ca5a86f520c645d434b916c8deb019c37a90670ed3062c4f246f584ea45dc8c186978d320a045a2443180f610c470f869720e658f482546c1897e062c2f885631cca51aa34bd3b9270a4142238c06709760f4c827443180f6387c2388431225a1a5ca76919a8d2f287c43d920710fa22a4144918d1b26464c2fe8875239e21e444885ad216a15fc9cf8f7f1226131c3f685f5085205fc2f387e90cee19ec41a4431851253b450f887b240e21f42f4945b225210c40a44695a3162ad48c8450189fa4c52238ce1f2772287c43a8043276e131c28085fd0b161f0423890bc8b171234461450180ce09d49c2913a89f34e148994435816250fa218c4fd28610dd60be844118450a262638e32829f2d040b886f48283034cabe407b8282053c1ba807b1f0e3ccc7aa8f83051e4b641448874861f3d947aa8f87088a094c4cd4289899a2c8c102d28f1f0901ee1ba814f028201ec79d8f5d13c63e6203dc375029e05042b7807b0c4e08147978f31051244c2102c627040a0a3c52b89f51ed10a266f7887c840b3d4c5958f5880f705040a78375099a08147978f371556512c43a84f516463ce429d85fd286a4eec2ac807b2af508160a7814106ea0814147862f14ae10c2102c4391eb1053e0a084cd261614b40a78205286e268a103d17f0baa45e2102d30b0a5a15bc26683751c3e54aca1b8b6b015e21f42f488cb040a41942ea9066840b13340e189911d8a45dc21a82330e224be417686c1230610643d286090805070e87485d521cd053e985852d0282133470f81c3286e2dbc1ba814f2102175483d414f840a0a0c103814f233d081e1418a1f10fa22bc8f58274840b43f45b38a668387050470f930b0a5a11142b7943703860dd431384cd040e512c144887320f25ba44e68711210a162c1024289a09e17548264207a07a175481f41c3a86e189cad8864b1c5a081ca2584f90a020a3c52b830f293a21f445794cf10be232c2f4828f115a3ae414489cd04661c440e18697164e1a2c3b493c4861f527443e88af299e21ec45485e9289613e4280828f14ae44cc744818b04ea) (q (ReplayFast.packedGroup 6 0x50dc06981411c5a050c0e3c17929da02c40d084410cde0ecc2a486808287010c018807b10ce0504b51814301a638b40e380a910f622a443a91cf138a14e40a2804b286e12cc4e285390a5a12bca1b84cd0baa078c77f842d0c9f18242c2c42f0f8912cea7885430966009c52f83d1294912ce35184cd03ce4e84a5286c90b0a0a6477b442da182198c8d641e3899a271429685d510ce034c29c8145009650dc5b7884921361a8ca7881e72d5e150ca5280d707a1071ea1b84cd158e428c05881a103c6468c85d919f08521c540c081c683c702c40d0818b031a42f485f84290e2a071e50c8c55274204741df41938c0653f40c985ae828300c426690a3006201ec4338143028210b4a2c887d11960514b5180d3082201cc42881bd0096029c25980e5138a14b4a1b80a7044e133488885d500ba22b414381c7235a441c0f193a0885b53b40a296a310ce034c2088141277a089ca1b842d2346017438a876a885b0514b51886701a610449de80a705d6049447991a688230394053804b082105069de80a710ce034c021943701622dbc05a93a129e205040a485610bda04f440d86b8828758f4a76864f116201ec0188e2d01621334ad7864b2d46089c0a29437029210b40a194c910fa21ec387862710be481c34593170ef213d42af85ed158e1eb46cb871f213510b60a486af0fc61104216866f0e1e347a35cc8f32265193e018807b01a6219a2f3d277093a1ae22ded09d031a44ea1c5c1450096146c3019633285606a4016811082eb3e0c7c285f109dd00c6947817501620a240188774840b1a8c57991f90d922cc493e40318062131c851820482eb00c494784c7281238cc851807b02ea0e2c88e916d22ea45bc214856301790e2e2638e33251e25cc1c544ef80ce12ec225818b0ac64efc3a389c68717131ca0490a300f602c488f81492242237c2b18141087a02f20bad28f098e502471986a30892010c0ba838b09de516443a887b115253c42f6928f098e428c35180b11046465c3f681812166029c0a0845700ba13e62b0881a89df131c85180b1231616f48c888f3028245421c5c6a3098e123427c4175889205d48959129048f208cac84175891a13ba018c03102ea091c75e8dad097639044d8424782ea00c412a82d50c9d05d6018807b130e525c27a81751d923af41458e41138d05d64c39317299221d4440862710e500c61c581750bce00c43b48f8722e2124412347698062131c05880d52afa1da4a5a886a8ed30a2c263844b16863e0c0568875251e208c7c24031a23a3d9425d8031251e44822f3c38b02ea179c8b889732245179e0ba84c71c660e2c2f3928f0ed20e2c0ba84c71c660a2c388876d0f22573c388828b015a271c43e818b0bd20174486955e8f2323ac8bb476d816205d41c5807b028615ec3b6476982ea0e2c947876922410e2e0ba838b0c9f02c406a84c72afa193c3c888631f222d248964791a51e019c25d804307a6138c7cf464f898e02c406a93b92b0e112438e864f22623e3c7c6882310e91c767b3930d22550e2e03d844902ea0a24263838b0e3a4634a64887510464a3c8c9471d87164a3c263804b01621e440a182812a3e21ec4548875110221f446584490e3a208c02e912b0f6a2732411c91111023a1c360c6910d811c76894918b22a21c440c593bf0842493402c871c8f23532443e88750bd222048e78911110e0a2c90984990d2216f4360824d216516f6858818d23150e2e26380430976019c9dc8791024a53249d9887512064a3c246838b274a2d64a9b8e050b7a199c3b5913a8f234a3c9dc80670976010c058814307a6208a0a1c4c7028a012c05380e50e2e05b40418143073a540441c441182da36845354175a51e05d2203c7ad0bea306a0bac2891c3e131c0ba841109761e444978407015a21f443a88790bd2220443794490316019c02e91771f0a242c5ab8ad8925f1044263807b01621da48bb8f8512164b1418088752156020cafd490b89223e12475c18b138d05d626380b101321234431828102e9218e2498f9082eb547c0ba88eb10f105d60c584bf10c608bc0ba869123ae3e32475c8fb11d5218ea8f887510f2220448888fb10c623ae8c991c31f1d237e84a8301223d221e84b8a85225521ce05882ab1dbd21ae88e916d2dd245d23b6d449110621dc3b6486393861b047c6482395d6467a3c8d17f00623e1a208d16f261a3e021cec39d0822058a395c4f5262d1c5e6d096210aa21362281c6a32a4a1e4428143c99752180c1e44503898e1a8ca80868f26a50f2607f8ae1040904a622492de810705b404184ad258e3dec0d3962706c204a41dd892f249d0bae35184c708ae158433780bda9e217b40c580bd253905060a2804b098e428c3519501014e03940b68da108ae4c6c9ca810b01061e9c9ae8611079247e209bc7e3088219bc2cb87ad0e26347a098c0d509bd01ee9478131028201ec986906680f70a24098805b028201ec26386a3026a04dc7629177258a21d443d8881239e22a4a7890a316ca17b48c190ab0376029c212845700ba16042c18b09024e448209bc13500b65b8c4754131a51e050403d84c702623ccc8338e332146502483694f110464122098c14100f6131c71981311f0a3e0c0c585630e2e287a098c8630282131c71990a3281253c40988495026d0abeb7a895c826f) (ReplayFast.packedGroup 6 0x6b637689c50327150c9ff4141828241fc81581ad2099050601f8275143e001c43d95751152426455a90be820702f405882890eea040c053803129da52e4263924b0dda020c286851d20f644d48d38ef51de6493c01f8ab508ae229c2c188770c7a360c0574103831612fc01894ed050226c405689c710ea21ec44088a9277e016408181411f3a2ad47b44141898e444405386ed1706143428e84af26ba4942081c695225102f601884c709b217b47198e1f29da52e40588103034205dc05e81410372064c0f78037258a21d443c887b1102473c43788a9240e091c81690c1140608a2123c1810e3e57745fa422980b604d45b28087046e42320f7cf3906ee3d2a0c9d4ed2972091c962887d10f617a490381930c3a179a0dcd0c506ee42120c9c4c709b217b416a807f29da11b4234801704c502f60818031098e13642f68e331c3e52e405e90bb20f23e5c0c0813515a21dda05ec1030062131c26c85ed1c66387ca7694b9097e062c12d8bf5136212fc79b8f9d1e923e6420d856d103202f2081c031098e13642f682d500fe387ca7694b9014e06e40a0810303de064c11a9081235a04d47178229258a4a6443d84f50a9e154490384670b2908a61148030846b1a8ca808422845300d4054887d115e015430e8acf2205064e6e081931f3d07be26384d90bda0b5403f846d08d200d427a850d0a3a02a443d92070b1e158422b86a31e02493a081c0310372050405384c709b217b416a807f29da52e412392c510fa21ec2f488a9240e098c94c846900aa1874081828118361eb48428f0d1e12441c09a91db136e3dc47178189030a08d411491df03dd098e27a850d0a3a163ca1885611e1e1bca123c4c709b217b470f8f391f46287c3d6887b240e50c427a843108d1050601884c7262a050427a8875253200d405441b9814e00c426384d90bda38cc16a807f29da52e40dc826305d63bc4123919e85d700c425f818b13862a44441813510ee389c83d8b1f0d462d2a131c0a705aa01fc70f84c71b76091c7cc41b98062131c7198e1f29da52e412d907923463e5c01f8a1f026a016c9aa887d10f221ec2f4886f1152021c33f81b884b71abc01884c709b217b47198e1f29da52e425f818b13623cdc7ce8a1f04ea21d443d805900ce24444548f8d036e121c328927b0a5a150c2a485cd253211a41d280552805091e3519371084616042c18a8108d1078e79c8fa31ed63d2c2fa84290302227454541c781622cd2098c46b0c0604c20d6cab5150a229203dcdbb00f5064e35184228283220448886c11441020e02780a7107a4bc4583407b91ca3e62018c03125da01ec0a081c680f7064c01880b103c600dc123807b0af6068405489b110ea21ec25f8881239e22a490390ab2a1e5694041917f016a53c48c185ed140e06dc38f825b00ba209414b8c448107078c123819300f602c42bd89b1097e125c01b80a910f6481c93b94ed230501ee123819303c600c401b807b01da02c405382631d8a3b1c041805d035a45fc05a94f12742460c2f684f8835b4b1443d920710f221bc43a888110fa239c2f4803700b60a443da8ad9093212744d895892b7617fc2c981af035a0f1c04387511365098e1238031073a078a041d4ed0105091e018819303c638b4986917683c705040c98031099a01ec0768f85031638b47c185f1262a175459188a5124e06dc0da81c98f260dc43a48122832705040c981c781621dd20c9c0b1006238b40e381931fee474c02180a910f223ec0e4829705f605e4249874304c5072670691f88327071c01892ed1c5a064c02181410392066c0f18f9f1e9602d4a788181136a3e8c2f688a7140e56042f1805c83c7050401892ed1c5a071c0e484cd0892091a0e3c07b0062071c0f182eb073b133423d42eb814e02c497682d504aa13348888ff729e24e842f685610e3202d402180b10106017440d8523220d020e07280a700fa1334888816d01060e749e7823f08ae0eec46a86f683c7071c01892ed1c5a064c266911103c6029c16a8255233e4e84291871921f5078e98681c780624bb40c98141038e029c16a825500861334a64887516463e7c05a94f127423e8c2f685610b06160440d8b0900b9071e0538e2d05aa09547cc8f97016a4e847ce85830b0223cc5848f7683270504018819327b20a242668449299221d443d92070392066c4119277038d07267cb818d1e91064e9ec8031099a11240a08193299221f443a887b0bd2208c90386270bce071ea768fa2832700c42668289028201ec0c994ed1f39064e7cb88f30e1e3ddc38b968b1eb105363be8556828300c4266807b286e012c0a28867138a14b429c8141032605340698e2d040e12cc0e3414d8326050401889c50a5a01ecb51822700fa12bc0398867286e02040a680a7277a21440a180d30062133403d80ed0392078c2ea805d016a1dac38a918283c700c48bc9177016a0baa0e4c73f0baa44820c9c14100622714296807b2d46089c4339437099a034c0c98e2d0391064e018807b02821334257807d138a14b40f1807b006212bc2669111138a14e40c9886701a614b4a1b83b30baa3b1489096e90c9e460a1d9c447223d078eb51822710ce01cca1b93bd10a2050c06981c983c6175489081c900b9078e88f914703931c443b54143828a36840e4414180f600c443389c5028a)))) (q (q (ReplayFast.packedGroup 6 0x4a9c235827704ea01741468f5a84ef4a9c235803f015e1f9443e8f5b117a09da0e6c0b701de07342bc8171063f180c5a741cd825a130421680bb251e03bc05b827508d63d2a05dc12d0982016c0e68bc50175073615b812c81df4a3c09684c101de02dc01f81cd076602a443a8879110222443d0922300b2001c02d831f1f1d0ece0e6918b031602dc09684c101de00fc50f8275136221e402c80071f1a224418fc0d30dda013c983809a839b00fca17812d81de02dc096928f039a019c041831f04ea468218fc03f00ce12ec16a807f01520f4c43d8f07240e54447d080d30dda52d427a91af2862472c8d5805d10824c7c4ed41cda51e04b405b8083039904b6589812d016e020c18f8b1d23290c7e041803f01da12ec03393b70a2e4a9c94c801904ea4ecc8618fa102fe04d43f38171154904b623580b781de02dc096831f006200fc9db90ad00ce12ec05483d310ea460426285fd0afe53ac5c884911f110c7e18f812c82af28bc8bf412d816e03bc01f80a910ea220443e88bd006245cc26082b726fa495c05d90e502ae3e02077c0b70162020c077812d076503be077812d825a0c7e01f942e81df04b401f928f01de02a425988750e3a22049728de31f1d03be0778083025a4a3c01f80b12252462c18f8de31406220c8788877273512ce37684f5025a4a3c98a89ad225504b604180ef016e04b48b9928f039b465458c8afd163904b6041803f0976019c1e9928f0a4903be04180b701de04b458981cd007e02c4223916f1bc6220c43b84ff015d111e3018446839b0ad43c5412d81de02dc058812d098a25cc0989172825b04b407781cd016e00fc058917314d246048c493b70fca42b414381992299073630180b1088d04b607780b712e645cc589846b232a04b47c940ef816e07340a480ef09664494897913d08d6019c2f996ed1edd12ce30180b7016212cc88e912b08d6035419c44b38c0600fc0588067276e09d4890909b026211ac28b92a71ed64aec869813502e22aea077c8490ae6131422b85f91636073445880b7016204c4194912501de2ada0e6c0b70162073425984c50262168c3c544b3839a019c05b80ed01621bd424bc607088f11ac20fc0d509c1073605b911d08d6145c9538b1329fe11ec867912b156244b205bc497162602da077c661271102de50f8875110203bc05b845900620734897849d2255073605b849701de287c43a84590062240c033827500ce58b42468ad481df125c50f88751206116401880ef00ce3b8413a962d091a230cb128fa081df125c5898a1f10f221bc85381cd01de21d44408459006246542608f8f14223aea0e6c0ef143e21d444084590062270c13a946b00b23aec92140ef892e589424b860301de073420f8b1309b212946c48a1f10fa22bc2498f571f1e3dd42238274883f287c43c886f083e4e943168f56839b03bc24b86030b16019c13a8a1f1dc2125c43e88bd08b200c401f8f5b15423e8412e827681df02c404c943f10c64a3c50f8879112221bc43a8881089200fc259805b026a270c04390f3039a18bc14780ee8967287c43e85e908b200c47ab8f93051e594a24bc497143e21d44818d730966125c26080b7143e21d4440928f2256495c15b8b8d1f1e02ec0ab90f28967125c50f88751102127615b946a892f287c43d920710ea220422c8031092e062c6c98b04892f1164018928f232a1f048d0447ba8ee119e2518e32816f0aac05b42678f4a2b7205bd6c3143e21d4440887d0bd2475405b84590062516c8cc40b7943e21d444091d508b200c4b61946b232a3b9c16a8879112221f445e803f04e6260c4b390b7014e2944348826704ca0e3c004800d016e05fc0748661161e13f49fa8b68888f0024146862d0d190cee15b84c1178a4872077c00d10f223ec43e88af01de0cea218d59f10e910b601f93b4878f130415b91f526f90eee02a877f0c790ece4f6911c874b19744e040bd850202f21ced2b925190dde2468f6685f721545d541fd8c3a23f40fe42eba54a128c15e4263851e18a44f580ae84b715844ea871a848f224c136951284530ab438385e9119622f48f282e723da187474d41e3814a1e3a0e3c23b038e001445b41c7855a1c2c11d82e7116e2324004898c837321bc4488bb680070ab447a800313f506061398037097a158c9bc936100224cf20a0c42908421ee2081c699086902f634c92e881074a3c01880bd29da52e40818141010606e42fa81c7007e287c0c0887510f213d444091cf10de1bb494c81e300aa08a20e3d04f15da40b20c0c03f29ca15a44eb909a8107050408180bd098e02c40418246823f04d42148e2e8107029c01894ed2972131c92586ed010613d4286851d023e42048d68f011dfe17d492786d729c9047e01894b9023e287c056828b209d047e01886ed09ea029ca7684c710f6481ca188f0b023e098a0a0c103016200c426380bd026253b4a5c913320f2468c214803f028206840bb90bb03024edc0e381ad2315050626381310282091e06a84dc8283029ca7691a3297241e477791331de2131c92586ed0106143428e919f249e0a04153871308ae21f42c188cb0c7a0bb411990fa820702f401894ed098e12fc081930d262a13d43769299006a0f4c054806710ea21ec59188a929fe2ad47ca4103816200c426380bd026253b4a5c81030281) (q (ReplayFast.packedGroup 6 0x2dc05882fb287e1234a198f6c816f019c02d815d110a241cb16815d1106227c09680b71b5e3e140af81752de203347a292e71ee5057e05b8f8502ba2214483888912a2016c7b2815f0c9a18244a78f8a82bf0ad4033847309821b4c326870b08fe1b9c2da8a8682bb50b402d412d816e019c02d80631e723cccb7d93be8237180c33540b780ce016c260806329723ce403194b914063cbc02083d280f71f742d7405b80f6020c01b805b00c602dc03d805b23fa046c03d808300b64604096805100f6020c08d918100b6532443c886f02ba46ac24984e3274a2c0c8ca861d044e08ec26195b327a644f20aec07b0106046c9ec9180825b4da4882411b80f6020c01b805b00c652e405bc1bf07a6420a03dc08300c63cf4a5c8f891f42063403d8f4f2de23e6a03dc0631e7a52e47c48043097e02a41e9887500ce2be47c94065839a02a2031c0b700c638b4947812d00ca020c096807b00c602dc9478e2d0236130c01f8f8311663e12096c063016e4a3c716811b0106130c01f8f9b11663e8208dd28f0236501c041813500b600fc19d80a926aa21e4249886f2302021c50182372209046ea038083143e21d444084390236495c8d5411ba5da02da031c08300c503ae31689b680c702dc716811b01d6046c031812d02ba43fa096c12d04ea002408d80b702ba22b4b14913682bb046c05b943700c64c2c2969629016a0822096c11b016e50dc03191a121f62bc4b149132823702dca1b8063261614b426185d5023606cc4f19104823700fc054887d119602dc261930b0a5a1754a1b837f00c658a405a811b1efe4e7c09690d3220e19dc33f82b523c104b605b943706fe58a44f1811b816e130c985852d0baa018c0e18af1224103ae05b943706fe130c031930b0a5a070c55181b280c7020c0758063016e58bc0538849023650dc91a8aef05562812075c0b72b62130cad9812d009a58bc03980b1006603ac30b92c92366027c04e812f04ee1ab40abc03f0402091c4e540eb816e4c2c26195b3009a01cc01980ed01d604b4031886514a22b8c0ae816102be055c0d981890a924ffa0d9c0b706fe4c2c29684c3230217548bd418980c603b40c487af0c4e46aa0c4c18b17dd055e05b837f025a018c026962f2b6201cc01f80ed0c3a1844af6863f0642027c3b1812f123609b414f80af07de21ec20c88a90366062c3d79180825b02dc98580ed00c6055c261812c82af58bc05895b1140600c4166804d00e6027caf691b30e4a50dc05a878302ae029c91a801f15de286c33d8a0c82af56c4039804d013e46cc3979437016a1ff452284c3049608641b186172bda56ccb1780eb006621940b0815f082e4e5c2204063816e1b4c0ab943703de018a0abc0b7286e1b4c05b962f007e02c41bf818902ae10142d18b87015d062605b962f143e21d4440818883df088c0f78206844702dc50f962f016a130443d920710fa2544ad8864b056e1a7cb61966d0dc61ba40a4826d102e20a2103ca1f10ea220405b962f093a5b0c8994189856e28bcb61946b2275018e0f780b72c5e018cad886110e4a1cdc39a807b098600fc10380af10ea22040c44207ac5e130c888826d270e10120c4c189164629b20c4d1771bc6447a031c0b7098606140c480732b6246cc031804d013e04b62a584d880c702dc261818500c60624ad894c103de081c32c8359069a287c43c889110ea22042968223016a110c1048b2309fa2ae415a91f71ab6336c00381ab0259082650f887512222204260820915e205247119132841343ec6f190d0840f58a405b418980c602dc716806586761a7c50f887911f621d4440818900ca3dfc33b8e448313287c43c88fb10ea220443e8951098201947bf8e450cca4fda032c49d1f2d018e19d807b00c628bc0324185a8421212032c0b709863e1c716930b0a5a081a031c33b00f602dc261818500b2121429680632c523e1471685d51f05018e05b80b5030a0164254865906b2200c2618a770162069c1a684850a7214b4a6091b3148a018c03280070676088c03d911108e6110c0c4818b0baa0ecc104917d0292180c2e782b50fae2a9c5f990ae8413062c2f987eb18be313c30182b5223d06267638ec32306448415a842919b2312463781890929061605b80b5098629dc19d807b08e602c422395b12c5246cca60865904120d341ac8443034e09d47638ec32306448415a842919b231246378495030a06260c48239068d111e13a8f84844702dc261807b099a111c32c822309661212223c0b7098640dc22344cd816e03b439a87251c5a14aa259c193016d111e9ff80b68767212408d82b5140907be71680b680f702dc0ac8193016e056429d837f0a7214b4261911101da4a6423480150952291499495ed069a457405a8e2d00f604d40f7863711ca177c0bb8bd917aa1a1c5ee41ef816e4a6400a84a900aa11a4968805b026a00fc054935510f221bc04386850d0e2fa203dc0b72532015423484c3222203b4716807b1f2e0ecc47281ee80f7130405b84c30baa3e7403d842d8be631a203dcf491eb2252403d43b39f3e3e5c7ad8a8d1f4509de1bf80d4839b1e8443a412d807e4d32077c6030cd6111a04cc58d013102ee75d82491a764f4444d82931b4d02de05d80b7039a019c94780ef025a4a9c2358f57153a3e3a0e6c0bb251e03bc09680b7039a) (ReplayFast.packedGroup 6 0xc40319075286e02d4261930b2106422c296818d0baa23cc818907d03ba417a08ad1c5021d04360b08145005205740868227025a10440c4848d03920454021845900624edc84841c9891a0d120c4c459006203ac87b89ad219d04b6086822702c200a40ae81892d8604b20c4c45900620fcca8f887d115e1c840c490d6821b057422c8031003e00a40b081c9028a012c91e86230046043407095fd0222073427a861d0c5a4594640848d219e062433f88452b3904360f6810d0c3a325a086c459039a4c5c19a84f50c8a0f4408683e70da107b6352861b0c3a073498b84f5021a0f9c1f186cc839b1cac08841c984b21974038923c8387070c9c4873b0f921b220e1c3350ecd058603980292b62502c428930b0a725a8c10c84c302ba11640188161003e1224a1b8145009609449cc8a4523664b241bd8725038605d44878457004e04442a183da83870a6c9c34029803e057422c8031016200a4039943703865a8c58882cd04862b3405a95b102c2130c32c81a1148a190c7b189210e5e11041d387fd082d070e014943702ba11640188063016a070c829904f02920adca358709282228da0e1c4590062018cb6181bf2116420c38a842904e6211a014c02902ba1164018806303864e144f441c388b200c403190532b4e412a014c15d00525b0c0c4c27308b200c49c281c3251e4652014c02902ba010c22c8031027a04b489784bb00ce09f49db81c32766427c89e817f031104b6096813c831313142fe8a94825b57140ae4029a51e00a400f815d028a1f346d08299025a13d43de89570c72188c016855b0ab218243c1412d825a5b7430e87f8825b008c91e82272992459498b887d11962132014c01f009a0a640ae8459006247fc3af81451b42261c0c48f630f7a00a427a850f0a424594a648875025a1234443412d898a17f435e812c831305146d087cd130e007c0ae861d0312385426285fd22b61a3c98b86bd09ea009c4ab4189958e565422c8031225e25dc895401f83120a0400f415fab62130cad98a58803f072400f815f02ba010c0e693bd226a0194a64913b10ea50dc440942d225907360e4815d008642742de93b7139d072600f818fad8605720c4c15d2cda007e00f827302ba1164018801f0502450200fc15d003e070ca8f887911f61164018818f0311070ea8f88751102116401886f128d60aac897418f803e05742fe84c52a3e21d402184590062063c8cc93b7091a2b7c863418faa3e21e447d887d0bd211640188bab27fa44ba0c4d195175646aa00fc15d2a3e21d48e7818908b200c46e5815f0096018c05896a300e650dcad8816109864c2c10c852d159a56cc32c8af503422bbc3058627066e007c01980d7031e44f478290c3139a0fdc0a8418f8c4e0cdc62182272a3e21f446584590062018c0c685d52122427c0f68711139a2c9c628876b0c561eea0c4c15d08b200c40e58b1702be0514025815d08b200c403181892a3e0cdc8e3887d10ea21e427a8009057222bc47d822f03b20c7408880e5218650dc96989a68313089c0af814500960574a8f887d115e188c0e0884e82bf057422c803100c6057cb6184590062018c57f908682bf2afc829415d80c605740af81892972492c376850d031e261c8278e19098a21242978abe83672544154418f935a057a0c4c15f02ba4a3c536415f8106018c0af81892972492c60a90530c3a4e4c8214189810605748c09125286e25cc8b9415f810605740af9181224a4614a1b839522e5057e0418063297206fc8298971210d0576041808100c606240c5815f297244940ae93150be201943d08001114a249c554941f039206da0aec5b102ba52e48918063031612fc05b911f0ada21a428d817508f604f44698148831316c4139805b02ba06240418063031e06cc98a80ad09ea21d437687a120d506ce041907b20ca41f460a837f207a41bc38582331d59063e0c4808300c611ac8359069056a06cc0ee818f205106ce031808308d641ac15a818b097e415c210870b28d906260c58083097e52e40c491850386453414381b322f64ef428d90ad08f615b443496632311070ea5c808302ea45ec13981b3831602b44e3887515f245ca0c4c2b51bc6220c43b88b90d3e09cc641826482eb180c03d415d897e016c4b8815c82c35a8caf695b082bb020c040815f29720574892856d13721a4c8a9813d1ef221d488f949d2c6a43320afc06320921bb423584f5262a41320aec08300c652e439f9095224a158c03293150be2010427a85ff219a588409e40b7a12a4124b78911e80b702dc02d9483258a02da096d15b0e7503362b194d2816f057402d84c1016e3e3c26180cd1c5a3e5ca6488751102473c1268f4b025a285cae28f5b0e2e01720aec12d019a010c05b805b031a01940ae8f491f1a02d42618f9d11e63ddc38b8a171eb104b60668043016e016c0318f391e6a018c096415d831a5bc430193ff1e8d033602d8a2f016e016c03180cd1e763ce47998f3514063cbc020812d9c5a019479b40cd816e016ca5c8f851f0202d47c587eb0982062c2f98e2d1f06158c03285cb0002510a05bc063016e03340968f8729723cea096c0cd00ce112c02d8693025a52e47c29465277e3d1444196f127460752096c05b019a018c79c8f3300ce018c9df888310ee0754a4e85631e5e4a9c79b40cd80b6))) (q (ReplayFast.packedGroup 6 0x1d72103c001096a1b4c12690070892081c54d87dd088219bc48485970a1234844f0951f0b661b6a126c6d308521fac2f9882c847311ac27080d3048e161c040822f02e6136425193ff16261b4c11c824d0b4e16ac2858251054e10a42f98d10854f0004811900704ef0a2c9c6425180021104200936b07ba150491d85c1188217cc1459022849b1b4c589823915361e942c38081045e05cc126805b0002400c81186ed0fd617cc2cf8d68849b1e94139824c8473161c040822f02e6181c11c424d8002547c43e85e912263b944199022848f00045898587010208bc0b982470f4a093402d901a849b00043ee87d1088219bc02e8d03050e308c65985a50d8e11ac6848d1908b64002123c00116261364123901b040e0ee2123c00116264ffc805828b015a21f42f491e50c3a492c9dc9000847313642518b130472091c26c84a30b4e13d458984b504724ffc126828b015a21f443a85e912a2479430e924b04de094466282751aba16ec3ae427589d215042a2834f06b6215c4a0843a84df00043498ff5112a11247fe425189b212d4526424d800209348b28250849b0004126825188d6400a126c00127fe1234806405b8516016a123c7a50b4a1f543768247049710844be4247800204947f782730d2659e211cd3ff0b5616a43ea8239000210840928ff1277211ac7f742398da6091c11c8c22848f34442159273004a58dc2e04239885649cc4de8c3e845f1c2c0b942238fa2081a0b9c0bb1d1605ca110c6070fa21364103c4a5094602cc13687fa82e72c4c1038149000211ac7f0898704123fa485180b50fa205cc0598fe30c3a09b4b23420985024e32103c0011fce12f436988070fd6180c2f9820703423f040c1842d18be3ebc28d879a840f180cb7881f31536200c99687fd26d659841a58723027a0cf41d841f3986e05c4220866f1a2d07262cc84568177072410380bb000207cc7f240bb80020724103898729be37dc0698b9501764054b1484dd2b0e5a0480484b52026006c39e82211fe60824a5c8fff091a5362104c00129be40647db8209085a3f1a110c001040e537c06980bb202a561c80984dd2c522e5480c86d3052e4c9405995ad0fb21e32104c00129be3edc80c80d31fe605f4197842506460a3460b8c0507420e0c0b3401b81a65a9475d8249009a0a54011830900364e0205dc001040e537c5ca901901a61b4c349870504125a9475d962f1f6e01c432e92b90175082600094df0e7a000414782091ffe492ca5c861d143a3eda104c041051e18bc509420780023c8c26481c928f63da20eac6d30b6217cc46841c9839207541398209040e0134369806d019e162404e420980020ab41ec894b05524024ad8864b20b6298a103c00114ba01b435782d50da61324067885b2dae0b2c1af82211d5e56c42228a61128619346b78bc68403000499f8fd483ab072413981d503e7033c8f941ef84661daa0eac0010e1640540ea8fff182a29720eac00105aa1b4c166869f055a32ac1ec8a3b118e3f5414c8a7483931c2c0e48f9903aa3d640f6c455293907560e48f9904e6075443e85e923ca187494686271f05075615391311e6e52e47c141c984e6072415682e9118e21dc45c905d1eb2547c5018f82839309bc13984211eee0a640e586af0da6109c2148f9d0fa61b44669861d0c760dcc1568f83195a32ac0f9920f18da11dc42e41bf8fa211020a5c36106a2052c8ad418f8e1a1b920c6c3290ad5062e51983ff14661a3c52541898d4e1f1c366416189864442039c0730a36051491e967f0e4a46ca0aec7350e4a18cc36741378b0e04da07ac13501e904b65419430821b15f43cc845681d719342b186930e061ed47fa81d5124e24144a5859115f611fa058c7eb1949020e3868da480cf1c2c3268a8680cb1c2c75a406381aa4c1202dc0ad239230f2018c2551d8100a612a8ecc803f14ec0ac400180024a3c02d4001803e589400f80d30106018c0008031005250dc43384c32616183c841402980620004014808300c6019483581bf20ea010c18094c900ce0f4c81888750b86420a032c01f01a656e411396a5000200a4041806522e603ac87b4065803e5a94018800100522e5404180b100ca50fc8c290ed23120a3c314840680cb007c06996a50062000401480832b0e13842f6806509de4412032c083008213bc0548ecb230100c60008029003e2e54069808300c645ec83e804b2d4a0514adc886721fe355c12c918f0c5a12340e681a90cd10006031801f01a60004018962920de5a944d090f100b20f1a018c0010052020c00f8063172a034c018906520fe12343848bba806319342398b9501a656e412c8bb9091a00c48be40018052007c5c880630002019483394c910ea240c00f80631ae658a48384065803e00045ca80d3010656e4433825900ca460c086916e80cb007c06989a100b2130421894c88003007c5ca806300ca00040218041025a41b4b5290ee825b13040c593bf29660332014c0832972007c06995870dda13d4014804f24964154ad68b9500c604b40c5931520de41fc32683390fd62e4ca968bca825b013c069924b20aa56b48389085021b1934018c709179100a6031907d262a420a00fc15d008600a4086801f26c611640188063025a414a00fc10d00520574031801f031e04b65c69034803f043400f815d08b2) (q (ReplayFast.packedGroup 6 0x5ee246817a823f0b5406a807f091a0d4421487150fe62e14af38d0280ff010c08f807e82f708ec9a88a9f09e1043e021810f023f12e4326870b1c71043e16a80d509be131c03fd3570b49015eb758af323f100ee9478028806b21e49b04031aa160782014c03500620b5401484c70e6e1ccc394835306921ce418b831b1c66474c26c94ed088617b440083af00760294067807f11f21f7c3f086a307ea054c06181e72bae058c0b6805702f62cc203fc35506920b5412b83af1ba23b4ca7a82730926291a01dc73306a620042d9856b06120c84021803a806b00c401484c7297253b471991d309b217b401a80cf0dda16cc29d8a73064100d616a803501a900ee2b18b632b0100d61aa834905aa095c1d7873306a6200439b8729041653d4aeb861d006a015461886412d260fd415280af10fa232c45782e70e2a374401d8e6c806300a439b835500fe22c412a856b01a20b0ca55865b116200a403f82550ad60b0c068873306a61be407f8800805300a4018807f11620954731856a806300a466082d500520d4c399880506aa0d5c2d9830105a2069c52280310e1617c42a68c4d18c21b74631403185aa0d4c1aa82d1060229143858d631ad21b74670402986a61ccc40283490c1200a42d9830106121fac30c856b00fe0b542148443010500a608f860906a61ccc40282e100523c443048ed30c0625dc77d40298c06043c01488b104aa261c01887eb01a236b496289a916f9043e30186090bda0d541a9834906ae0c5416a84290886020c7668ef90ac611d429584fd1c62525c6e6803d059e38bc40d8e4f025e043c75b452b9df23b342148d0d1a12202c4ba44759df23b342f6854f11f21e944ba42e1823e18241a98733100a1cdc1aa8ec51e063c2c12a82e10e1a10a42958d090a86153caa58d0f102a197c76e84751a3514ae301811f0c123b141708f0b04aa3c0c38684290a5613d4a4b8dbf0926340a295cec51dde1ca439c852b1c5613f4684411f8c0618242f683530e6620141a4872d1d5e52e403f8edb088619dc7158f0b023e36fa33bc07f0cee3bec6e88e3522b204d427a929908d2015430e8ac51cd919de21480831b9a38c4336c1351c5d186612a82e108521862148c181077103ae34985630cda127425f829123ae03aa336c037167626fc20046698986131c26484c50bea12d42f883c70ccb10ac1f18665172a18d41ed466587c6114e21583dd0e1619342294663891e3dfa32ec631144e506a31fc3951fea0d8a2efc61d2496177a31ec509134a0d8a188c3111f51104e209823e879b3ddc7be83cd1ee50ea6b0583a9081a032a31cc41301910c467ca83111ec118ce05d8f9a8c5f03fc496865b0f4d10fe1e98589088e20842cc42c9887e0b22311c4c11d62116230cc70d1a41071e24981c683fb008c0fe9266808b01141188505826a515407a44f180c21e72276d1c329a223da049c4c715c24bb406a809310a2079a0fac4c70d4607c41938457100e28c448e81f50d1e2b6c28284ed09e22bcc10b930b244a156a0f8c6a3294a07c436441d1a5f6074436445a98e6a1e1a0fdc1fb1381050e2d483e10b4d043e0b6810e801f003ca68410b8432012c0a280e510a24e54085861902864e4230dd57f2631173e55e96768a270574b0f85130c72173a0dfc6d1037e32ca30bc0a50cd9126e13c8b1e82a3003c24d81508c1f02a44c4937680030004b55460b800229ba2efc0011355175600086fe8b9b0004a9445c3800238222e0c0011c0116f60008dfc8b77000470145b5800237b22d9c0011bf116ae0008f268b4b0004794459f800240522ccc0011f8d164e000900c8b1b0004801458b80023fa22c4c0011fc915f60008f1a8ad700046f5455780023efa2a2c0011f7514ee0008dd88a5f00047db452980023ee2292c0011f55148e0008fae8a4300047d8450f8002376a284c001201d13fe0008ff889f300047e544ef80023f02274c0011e2d138e0008fc4899b00047f944c180023ed225fc0011e4112ee0009008896700047e644a980023c8a24ec0011e3912560008d90891300047e8447f80023f3a23bc0011e3111660008fac88ab00047e444478002406221cc0011f6510c60008fbc8857000480e441b80023faa20bc0012049101e0009016880300047f843ff80023fba1fbc001200d0fce000900487df000478f43e780023f821f1c00120150f760008fe687b7000479243d7800240021e9c00120250f46000901a878f000480f43b980023f8a1d9c0011ff90ec60009010874f000481043a180023c521cac0011fb50dee0008fd886e700047ee436380023f4a1b0c0011fa90d6e000902286a30004795434780023ffa1a2c0011fad0cf60008d8e867700046fb43398002382a19ac0011bf50cbe0008e10864300046fa43098002383a180c0011c0d0bee2f885c6859b27ec9ef8164831f12f40c742cb8bd23ae215cd1c92da90ade0dd8b7b025e0f5c08742b5973e212c5d342ab8e22262a153c70b12f909d63f584bd0be6106a128c021002a042a126c4f709f62562123c1970a5108e645188a1117a21ec64194cc84471df446740f5807203d2103c00109c2034c1238587010208bc0b984d9094a128c25a93ff16261b4c2358239040e088c3e893430d9a11ec15e925304ea3ff47d9826d007e193405795ad10fa358c6af89510b6a) (ReplayFast.packedGroup 6 0x17a446588a909d203447a1828b046a3d44a768f4f23ca252430e928d1e8108d627480d11e860a2c26496e90be61c4c7a487bf0a2e2b920d1c4e901a23d0c00c8f4f14061bac7a0416389920064245954b014a058c9b88cc10d4e5b4452285430cba11a20b1c0192a965b4426484ad028611a42a18cc08287122c318920f14ee1964522921b06b2108c0d140199be200640a18a032a9653c41298e2d297215240bb8bfc8287050ca7681e10d4637c4052883d23f2166c364414380321a8c26480a529da20f436484690a1a079a00cc6a30992474c00c801500f201dc06086fb149211b200cd1d3099200640148234803311b435186c923f20ed46f8801900aa0a6c8fc8b3107aa391c0b180c307e9016e13c8f52800b050c05f824b1f06016c7c483ef1be23d9435180051f0a09cc16882548497050c05f805b1f120fbc0f08df11eca1a8c6d78dad0fba1b244b4824a817f3e1c14080051f0a02fc7a2814303064b041338f3304fe3d94a6d887b1152598c3028f8a84ff2ddc1f74267817e3d147c380051f0a15b40a1805b1f120fbc264826701a20b0cade94c701923e0403a89d9089612dc18289f705264902133cf83000a3e1405f8f4503064b0479985f113322904b0284f5025e035c4ab830e817f3e1c05f82810d32050c0028f8500b63e241f784c91b5e36b406882c3057656f406485711f0210cc88b83071eaa55f41138041038218a47c181db167e22aa05fcf8705021a640a180051f0a016c7c48dad1eca02fc7c180ad2dd2095443a8f8b0f4a2cfc7c08609085e100a05fcf651f0e0a040a180051f0a016c7c483ef099236bc6d681990af22d047c586ab0d5210a42f980be8287016c7c483ef099236bc6d68f73028603447b2828704fe3e0c1668f8705e611e45a0841f1e661a4435586a90c0e00fc5198bf30e22099a179c3ef02863dcc0688f65050e02b443a91cf000a3e149738f44859b09fc7c183ef02863dcc0688f65000a3e1402d8f891b5a20bc7a2944f0be63e2cb2186b3053509fe1f781431ee603447b28287000a3e1402d8f891b5e36b42b185f104aa02b42ff87a510f63e1ca5288a903c2542c71f8f450b02160c347829a82a3078426480c70b061a8c31780ff1659050e8f983ee817f180c5198a930b4e050c1f48cae800b0fbc0a880d11eca36b46d7805b1f1200147b980bf1f0609fc7c5842905e63e1c38980a509421aa40fb828b146615cc2fc88f127da050c1f48cb284ff029429b40bf87de016c7c482f31f0e05440688f652dd25b947c5400587560bcc7c3805b1f120fbc264827f06923d1440f839306de034420f8f65053e1fdca6d8239279a301c43e800502f222f416680bf2ba90dbe1a48f4505e63e1c13f83ef09925adc7c183eb124e0dbc3b2434985e63e1c13f86990756016c7c483ef0992065c1a48f8b083e03244b682c3071e25147b2441f9f163e1c1f780d11eca0a7c21e84410e2632ca179c05b1f120fbc26480a50bba1af46f886a303c2175c7a28f650e0215847c182f31ee649d40bc8287015a21d48e78f651ee60a1c21083932b824384a8a8c0701ae442421d83791e6653e414d42f387de016c7c480a50bae3e0c35181e109920bcc2fa8f8b0fee1f4cab988ee85e7016c7c483ef014a175c7c18df11eca17747a286a32daa21ec903871f05a31e94a5286c90532092e30e93931ea9054602d8f8901b717f45d4405b85a23d9438582d11eca092c06d80bb05a23d941798f87051602b443e85e923ca22f44a888752dd23e2c02d87a50e0e1a4c15691ed12fa566c008841929a23e140a888530fd2199c37042f385e6036c05d8f7305a23d9420f80ad10fa21d445e84751f161bac8f68f5500221c2c14c81e9151e331223ac2d106d23d9220fc2d104e63d92179c3ef0bda33020a8c0db01760b447b286011391036e06d8f870d260b447b282f31e8a536c43a815126fe3e120a8c0db1f0e0b447b294db10fa25441f7957305523e0206dc2d11eca09cc1f784c9014a36bc6d6841f1ee61f741798f4502a21bac7aa829902ba144c799803f01b602bc43a91cf27ae3e1435e818a883f0b447b282ad05e623147a242f385a23d9413982f310fa4b64b788f3285e70bcc7c382d11eca1c1c465841e85e70b447b283ef099236bc6d682f31e6600fc057887d11961c2c20fc2d11eca0ab41748eb508523dcc0cc8f8a874b0d7403a877085a30fbc06882d12a8e17f4168c4750c12107c1f780d109920aec7c286d305a23e2c7c086d3074911d673183ee883f0fbc1d7c0d115c105460a88603017505462fe8f450ad217b47c284bd03060ebc7b286091f16033449a8929113e49dcb5c81511f0e3dcc14b8a0a875f060c4da88a70fda18247c543579982107a1a9d6c704da547c4ff8879095a23ec3a186c8869313242bf8197166506763ff819d0c710c6e3048e6285c34dcc2e242d18992029448b4255815a48243c941a78c0618242fe85ed0f4a069c16880ad10f6481c3c982550b210b46301860905aa131c3519501007612a47c18f9d1f1a52e4aa5871508522474b68865106ea14e447041a7a99221ec90388a910fa232c02184c7034e56043c982558ac207841ed41a789523e747c680790e2a1efa0a3d1491f39007602880fd0eb200743b9411f828e3aa2087c48d228a043c304811f24de16aa08fc07f023e))))) (q (q (q (ReplayFast.packedGroup 6 0x3da42b483192ae63d9a0f9c1f31e62016c002857d01d23d0ca6488750992029406e84570d2207847b7937f1ed622c42fb41f380b600142be80e91e86532443a84c9014a037422b869103c23dbc9bf8f6b0d4a1a9c43d920710f222448e788b11b5216b47b48165831a1f4412e40dd80b600140748f43299221ec9038879112221d48e780dd284a16b47b585731ed103762b084ad00b600142be80e91e86532443d920710f223ec43a91cf10fa239c45e887f1e6203747b585731ed255cc7b38319091a4b4c7b793a522ca3d4c30e84f529161b2459c912704da1e9409e859116b606bc0b240dd9e62016c00280e91e86532443a91cf25ce04f406e81751ed1037602d800501d23d0ca648875239e4b9c09e80432aea037400681830ac212b443d9207115221f44578c4b0f2617c47b787a5030e06dca5286c906e209b414c861d02763d4c44c81df1376576a074c05b000a15f44588da901d23da4a64887510f6481c0f984ad0afe160c2c08f6b18961e4c6c98f6f0f4a3cc4a5286c90c3a1a3c94a93a5053612340b683571ece29945fe41f38afa016c00280e91ed2532443d88a910fa239c26481e11ede25dc7b581f31e620394ac78247027a00bc30083c3029107ce2be805b000a0b7c0748f6903c23dbc4bb8f6b1efe53cc1bb40e981d215f42648b410d4a1a9c2bc882f05f21f440f942f9916236a412ec6032ccd03a62be84c91b522d040cb85f92baa09748da866101d1016e947805b1ed259ac2be405b8afa058c7b3844b00323dbc7b581e910ea249c0569319145a016a179c5dd0f8507ce2be8f6f029202942648f6b122e17cc3f5860303e50b7e8f9857c8597010c05789fb10fa21d415288bd239e2d5406442858d320a1416542d18c125352151c59505461afa156c273055a0b4216cc2370476433a168c3d915cd02fe0218037017d0b3626282df07461034aea418d8cc200ec262857308ae063433842bb86760c84136828323f21a3c1b040e1ab5a0382138c23b05f1090634c965083270d441ed87eb0b4904de09b908505763e8c1e38235029203440c99107046e00e4120887910de47bc570919684830aec7d181930936441a11ac2bb1f46064c8838137210a04d4161918303b708c409a80390506578443e8879115e21bc4488087008a002427a8b3703b5064e1388149048208d415d8fa3026e421409a82c3230601540ac819325310b0ea648ea7252d09c61e383af046b08d41668148846b0aec7d1823504830b448d18271235a04dc1e384c91e1e3c2c16c814901a20b0c12082930b2e1f8c3da8a2a85b309c48d6871105763e8c09b908526220e748c142d184e246b415d8fa31e1e3c2c16886ab05b221e447d91c30776460a16cc137210a0aec7d1803925550b4613891ad026e421415d8fa300720b4443c92aa85a30f1c2648b41218a029422b85770aea04dc84282bb1f4604d413891ad00723c3c785889111f64f0427a95272386460a138c2bb1f460f1c2648f0f1e1637c40f086a3029209cc58f887d11ce0b445a08969218a1e943ee82710b2d0b461e381e10ac204dc84291a30a02280c8c142bb85a2465c1e38f0f1d5e460ca6f8149019e3c2c46091d3009a0aec8d742d1878e033c5704137878e3c3c78581372cba3e8a09bc2d1235a04dc8cb94b92562460a168d4b923063c2c78783c72cba3e8c09b82cd0292465c0bd8234859b3b6c1e342bb8092441a09bc1371c5a468a09bc3c72cb63e8c15d92c510f223ec09b82d9235a0b34883953f05a10b661e3965b1f46470c168d4b923050b361e380d1029208ec962887910de21f446584c9014a4e843518a0305c64a1437e9183054a030c249929704e629ec17293a50356552c9ff86750a92316209bc2cd026e441a166c2bb078e03440a486eb235d04de8d783c72cb63e8c15d92c510fa04dc5019183078e596c7d180d10292071e13981c6826f01442f483c701a205248d6828b0bf604dc114c33104510aee8f983c6846b08d48d7408d86120cbc50194b906e6155c04683510dda492c42084f5263e187407b859713b64e4c0a4408da972155c5018373251e0f1c0468603088e456427a84690c3a51f2046d4b90aae280c1b9813529e2105c9ff808d076109d60218275076258a49ff928f06a217b41e392c50ac621e4ac088fb0f4a25dc20b952504ff54fc1b9427584ea50249478351072e0f1a13ac48f28120d42125c90110fe130c125814928124b141a8424b920221fc18188fe846b43748cb41a386a216941ed8275074100c627484c9006251ec7a1403183460014125803104fe3d347a482730469068e15d82cd2972068a166c2cd16263d22166c4e9057603440188f42857747cc274427f80623d2427482678c0e3302125c0311e920a2c38880ad10fa17a434c945b267e2aca018c0311e9a5ba41338f50806309cc0188f4f0dd6092c7a04031815a21f446582d509d2092c7a0823327262c9c30e8f5100625a5c8fc424b84ce280c7a8824b0009099e27484c92145092ea64887b1152049c3f681170bea10a443e88cb09d213246cc8d9d0e2a2c9c31582e90f7e08b403c8c031e8e225c3e0813a846b3d4421494c910fa232c27480a51b3e366c38a8b2704660ba41138f41054a25f47a781e10bae0efc16c859d12d1068e27480d11e863cb401f8f4b03463d34949887d10f6) (q (ReplayFast.packedGroup 6 0x1c0c07584bf017a193425486071ac656b432b8d610e5e0eec2ef40eb816a014a05ed28f07b6158c0a385a50e0612f406e8281097e03ac225864d017a177c02a829323fe333a0a3d4ed00a503761408053067a001406e93b901fe1e9425f84a90c121ed49c6849d0b4a10dc20140dda51e0f6c00c8005017e03fc74084a880a74a3c1ed801906a2014c25487ad0bde051c00280bf01b9051e1a88053095252e434b83a080a7014c0a384e9251e0f6ca5c92a7074211dc4cf828f2581051e07f800480a70d4407f8053000903fe9dc8e2d097d014e07f8053074103fe2bc80a7063e05c424e8b0d041a1a442d284c708ad037634c8281255621f443d85e9240e0a8a041c429010501960328ca4818f1fac6a640658d0e35fa02dc7b1050e051a00cc0c701fe03740b38295003218cc02d829904da0574b6a887d117a232c43a91ed002207a4032805c818f03740b3829513a6031a0b3c0dd02ce11dc11a8f5f0316016c1ec8189018d062e0b38edb08ed03760b380dd08ee3b6c06e816708ee08d47af805b06d20f647b0818992960aa405a8f5681bb4a3c06e412390ea5b5206ec1230032016c06e815d9406001407f86330b4a3e8413996d5099217c42b1956d10f613d4b2f88a9240e428c0288fa92d720b3c09383cd006204bc6db40dd81fe048c00c86331406001402d835712ee182406e412381fe048c319928f1406001476d85a512ee0f6a091c6a3098e08d4a8093ab26a6549419e84a9000a18742f287a5006215a450083a1024638549768502824708d40028043070e0f6a07fc16701fe048c30387d11d66328c19e91bf08ed048e07f8167007638b43018e63092a11dc1a884bf0a2219ac14a8005093a09f4246885d0c3a47e4a0a86cb0da24c9419484b103fe245c1de40ff80b600640c781230326068c214860d1ba237547d480ff0fba057430181890315068e02d8019031e048c0d18005032609cc021951f12fa21e447d8e2d1f261234230861d018e149c0df419382ce064a0d1c05b0032063c0918167254e064e7b092f51ebd063e303835682df09cc4bc416782ce274c0b741678346059c00c86330082016c14180af10fa22bc0e586eb1f42074c4cc93930e4213d430e84690009059e020816f02ce0c6c24e87d3052e55c4a52861d04f216944db80ab044e21f4b4788bd0f9505be0e4816f06a24a3c1ed8193031e016a0c9c16f06a2072494786d303261c240b3849d052e326413c8cd482df072476d816e8393072402d80410346059c0f7849d09520d442d28297294a1e94abf85f51b2e1c7c1ed85dd006107be0fc81c98082072c16a828300323ea40e982468347072c0d182350392016c0f781d300820a0c1338fa9048f2c9c9a388c683df05bc0e4cb770347059c24e81a30b4a38843ba41a382ce12743ee816f052e02cc719416f8dd6016a0b3c16729da4a3c0f785a502ce0a3402083db02de00140d18633168e21f443d920726321e4c27a8b37048d068e30387d109b2128c28b85a682df20ec24680b5097d059e0e484c703de0d4426283db102618cc0c984a3075610940d1829b1cfe29fc0b7834f265a059c613429b83de0d440e484c5084a131c2d284c3097e193438481930756072c1d08323053633dc9c18cb52e0d0a6e3fe936b0e461cbc1a0865719d1068e1ed85a506a200c40d0899f034606943018a9b214107260f78351051a0a6c351842505be12a45a08031059a0f6c0d085f3133e2d041d5881f0726314c5f58a0903910b363ba83ab2d6e175c166839305fa293a16fcb47102617d43d8887b07b6481c2ee871f00610a6e0f78351251e0f6c40986330b4a1c2430181d4848f22f445781c10f0908d66f8801883df07bc0fccedb00b507be26482d50032428c09181ee819b12f40664163975e579c5c041238e2a1c2c7d440c786ae17f406340e99a3a579c61d40c78032016c06380e902c610a40fc85a51f42029426485f30e2a245c6888d1f11f2180c681854f0a9215540d486331a12552c6878be319d61eac0918f9283f310a43868d1f15962ec406a84c9122e23e40418d21035220346758d110e96340c2a785490aaa3424aa58d0f17c63e3c091c0f106d6123409141638032016c1a8823506ae180c31981f9000a280c0b1831083f325dc7d440e9803203a47d4805b088203fe14c86eb1ec103a600c936b00b61104af3829904a603a40e98715180103a638689d101d1031e00c805b153603fc2d28351018e0f6a07fc6c50032029426484570ac203fc66041478bea482a07fc7a504da17b4301920b0c65031e214808307be110200cd4f10eea031c02d81e1014a00ec26386a32a0217f430186090032001407f847300fa491caa582e30a92152c29c85db12420fd41528147034e1b3494a82471dee0a640fc953a848f1874136951f10f223ec265887d11964a5426386a32a02016c39d8763071a1064174868505c9069e2559204828f1a8c8fc86c904da069a07fc5ed098e1a8c19f91f90d920eb43d282471f1a12340a340c78eea078405284c70d46016c5708ba9018e03fc2fe8603067e47e4364862f0f2e2cc414c825312f5097630387d106a5091ea64887b240e1e4c4ba83db0ac207ce05284c908ad03a67d080dd86d23e8a02dc57d014a132402d800501d23d0ca64887510fe037422b81e10d223dbc9bf8f6b03e6) (ReplayFast.packedGroup 6 0x3e7c2f8856302d6035c056887b115221f445e80e5014a0a7c092805b084249347d3817f01be03040188033037a00948f68fa48063014c0788019024a10840c4816b015a21f4465829f251e3e7c2b1805b1f4e17c443d88a9249a05fc06f82a505ca0144a86402580a6006414f812501be03c4001818902d602b443d88a9251e3e7c2f881bb025e03940948111006200940834031858a0b1c0298031031205ac94780191f3e17c414f962b020f182465740df81e2000c018818902d602b443d88a9251e00647cf85f1037604bc2b1887d11ce21fc43a80e5099204a490d80cb1f22005403b8075167e0c6408886911f4a0c741e0896104c258ac65340d7831203c4001816b09924a3c00c80d702da044c08380ad019221ec0bf88a901be3e7c09285f12499037e078800301ae05b406f811380a603c40c48129251e00647b58f6d027a158c2f882bf2dfa02fa083c053054a0064078800301ae05b414f818902d64a3c056887d1196037c7cf81250ac617c402d842117463e9c4f082e50d060ad206fc05301e2000c0b5801901ae05b414f87111749035e078800301ca04a406f949102260c5406b40df80a603c40b5801901bd035e0018129099203c401880d7032a064402980e502d6029400c857100ee2c5410d80df80a2059a06bc0e5018a032445a801500ea0c5c205949103c500c60c4928f00a600646e4848b1b8236a434c8db5167e048a001c1892cd605ac2648053003200c414f80d71eda3d34092839300063e9440f8179180d035e07894b90062062434c816b0032001405f80af10fa17a406b87b50c4e1afa06bc05328b604f2018c0f102d604a49478053003200c47cf8f6b0d325b5443e85e901ae001457b92d681af4a3c0298f6b003258f47cf403180620eac0c4928f033603c40b580a500a600642f88183030e0a740c796d51332482c43e887510f658143d28749117a473c45480d7001a0c4c06f81192cc606dc1c7839908320fb41f8832d020e093c0c9943904ca371c3dc86a11601064e16d82d718d9063e0298019053a06242f880f102d604a47b68f53293a21ec9038e732dfa052400284450c4e1824661418780620624078812900a600640288331031e3db40c38875255652e405f4187831217c401880f12cd604a48e793d701ae5bf44ab8005025e061a0c7c5f12daa062e43a887b239e22a47514189acd6014c00c8f691f3205c60b880050d3a05c4002816b2a3d05c6a5c80f1acd605ac0c48f3701e221f496c40f1acd6062479b803f01e21a640298f6902e200140b581290bd2062c7ac8af72a09062e02982ab1ed106260b8800500a606240c78f311e7a062c3758f2e831f03c40c4869902e200140b58129007e4b6443e929908d2015430e8a1d031e03c402987031edd063e2f491e51bc23d7a0c4c0f102d64a3c0298189031e4b6443e887b0bd2481c7398a531ed5063e0788171000a014c798818b09023cba0c4c18929da3cfa0c5c12900aa4a620c4d4ed01e205ac96c887d02e20014094805302924a6423480550c3a0a147b040f182e20014b35816b02524a3c02980191eda3e7c7cc8f3b25b200fc43e887b115e22a4903929908d24c6402a861d1eba1bac0e081df1f4a03c4a768ac282e359ac0b5801903123e6479d84fd02e106260c4816b25b221f42f4966b02d6014c313945b14ae3da20c4c16b00a63cc434c8189057248320c4c0530e223cc20b3c29d16f1057609496fc81d703ac23441478c0e546a094c12909ea062c002815d0516540c0c58147091a00120aec18b000a006405f814709ea0574246845e82bb00640ae851b1e76240443f816b25b1051e0ae8147025200640c481671f21062e28b815c831338b40ae416789ea189c4f7415d831605743198189000a04a427a928f02ce1a4c383828b133202b443e85e90d76187428f8f39251a00fc1318f5a82cf13d40b3418b82ba18cc09484f5251e00640c5418982ba18cc09484f5251e00640c4818b9f4a3e841458998831305ac0ae8633251e00640c48f9f09ea26620c4c2770253057427a928f00a600647b58f6d1ede0624319818b025200120c5c053251e3dac2b194b928ba3cc2094c563097a1a4c22480430252534424f887f11ee02bc35b84648313014c00c8f6d02ba3dbc28b800502d64e320aed4ed02b9059e0b5817082bb13d4029801902ba16ac2be83510516059c2548517031d059e00c85ab00a65ba42be415d89ea4a3c029816b02ba06247b589991ed105760b5803b098e13d400c85170a32142c00280bf066e059c9278b410062189c0ae418982d6131c27a81710312062c0c7c9af0009062e389928f2dd23e5c2f994b91e6e02b495b887d10f6187446588a908da00543df4189a51e04dc4cc8f9c82e34a3c00c8f9f13323e620b5c05300320a043ca41678916014c00c8dc91b6a3b646d4415da51e014c00c8f6d1f3e0b3c7d341478a2e0012075d20f2da103763d6870f0c9249da068c0d52b0d02f60d9887c80a7006402985ab017a2ddc7cc40bd80a6006405e8f9f0032014c0b585aa817b006402980bd1f4a006402985ab01a2474a05ec5630032014c2d580d1017a3e44326911512960b4411e8fa6817b006402983af0b55014e76d928f07b602f42f884a901fe001402994ed0b4a1a4c38192a7267e11da05ec053067a125406e81470b4a))) (q (ReplayFast.packedGroup 6 0xd341ac835d06aa0d7c122844301e246f4ad8821510b6090c038808109c2044c51887830a9e561c4d0872310021be406b80ff0092342c27e8529086227042604113842a216c121835906aa0d741a691bd06be091422195b123a61374262880301fe20ac024c1490762105c0248372820f111451e40ff87ce122437583f281e35afc1ac835506ba0d348de95b1042a216c121835f048a025c04a80f10c0e5994103850908360e542358ea507e503c658982130c06283c10b855d005a1e0c28c855881bf0fdcb74858c81070f8c04183b081af02ec20340d18766589400883e30006180c284849304ba0ec4058c70903a90046000800500062c4c97684bb142a5064482852f10ee52e4a648346800300440008003000a02c438193d9251e0d141eb94b9073a14a2060c281048102c600089490009007e2b2844d006e021c42c81b109ce55b200cc2d7084e576443040118006001400092c50022006443a84bd0ac609bc00f80b507ed007e43d92071ce5006643d92070ac621d47fa94b90032130405a92770aad006643a887b240e158c739915909ea4a6402a89490c7e02d41b94011889213b2000c0110006001400f8001016a0302000c0d10022000c0028019003e000425e85630162094c14c80c1098656cc06b85ef0fd606041f3869f0892124c29e82e10a4614b452c84828163037c14c80c1098656cca4380b107ee092c4768556816316c4090891701620f9c29184930a79037e25e85630b62030426180df0bde1fac07881210a5a245c2e280b1126a12cc95a83e681e31c2426185b109060614325872f0ffa02c4259896b07cd037e1fb824b04fd03460088003000a006400f8a032972094c06084c3016a056429680d101af06040a440d1897a158c2d885ef0fd604842e28917126a02c443b84b326f6148a060c56311b60a42008c01900020a5c0018005003e00ec25e85630b6200dc34f88db015217c44bb88752b02244444a87a501661b4436690a30d4e1a9464d801107621fac3848b60802312f4888865d030a1cc41fb4001803e158c00c8003006e161c00288db0002515c13e8449015e21ec90396b9018200441d894b90c1217c40be89e68023006400f80050006158c46d80370002515c224827d015e21ec90396b90182004434f887d117a09940ac852d000600dc0578875122212f42b1858727fe17b4ab685c509ea1b64b7e817d13e503061fb80b5076500062b188db0802000406083fe8003280c9ff800108fe17b411b89b70c3a5c14ab640b18e1208ec05840c19896103a029c3e705061222012c26d2aed007e00c80050006014c9478025016a04dc384801f06d20f7200fc037015221e447d8025098656cc9ff80c1003e08dca9f89b707ae18744c28158818300dc054887911f621bc14a8a0307ae124ca13846115d230bc294861d1176118a029c0030c6a0012012d28f07c5007e94783448033000c01b80050032162c01283d1015221d44818ff7142a163400f8592804b158c01288db0b2500967fb858d097a158c01b80b502b20d6c29685f50fd602a45d085c480330014139932b00050016002841b00060ce4180928f085600641d3802507e60bdca5c8395086204d407984ff046e046c203915909ea237423440258006001420d928f085600641d380250a1200c62498396804b124c01b93ff1c5a17b420393c90ac60e54ac093a5052a531200cc01908560094a5c8431016a130c20b8a1f10f6481c7398e33080d0096a5c84312a22142200cd3d907e50036403818d0ae60c9c0d2400585aa0014068842a800b000c00683a7000a105c5a180b50a11001600683a700064a1c43c88fb000a000c00683a7250e21ec45494b9086204d4b22400d801a13fc00182d5006e035400c84170be610a401283f3297219b42184025885217cc16784f903ba101c2b180a9293209cc43d84312ada22a40b684f5056e2de200cc2d501aa52d2006c00d003210c4143800329720fcca8f887911f60094018842b001a006421882d501aa17cc2f8841705d6101a018c2d501a1003614382d501aa1084006842b098a17f45d18b5f02c500968e183a6801b000c1438b1f10f622a4ae68431084252e41f981b702fe38fc27c8b2f080e1edc00684168033000c16a80d5026a006416183f280330b5400c9587085500662f985f1082e125c203400d816a043c2844005a3860fca001c019000616ac029857d0e22006400180050952009424e96d30b5500160018025093a00642d5869900a615f419e8495025200341d0803f147221f42f4803106a2181c06080050e220aac23784768183000c00c80ff0b5500c6389830c801b000c012849d003216ac029857d05164a3c1ed8129127213a42b6839302ba08e40aa80bf001a586c53e4025800600642d580530afa0a2c94783db025200942548031028e06641d08ee309d100c601880050006009425480530afa00642d583510e2610a44be85a5098e04c2018c00300a615f400c963d0b550096001805301aa00642d586990afa4a3c1ed96e92daa0d4443a8b3f12aa12fa001c129251e014c00c816b01e2062400180ad10f6481c0128f6b1eda044c2f88e732c4205b40a4829d0c123032012c17100a603c4001816b015a21f4457812900320094b10816d053a3d740208c0b14b6303a012c18900a603c4001928f0032) (q (ReplayFast.packedGroup 6 0x2043ba4039812e1304a7683b10be200e42b191592b0213d43d684692532164c00b883c812f00a40348097017a044c297850d0a3a0cec92794ed088e131c23985f30232162408d8003249618740908361182a167c38992b6824310a414195e11dc621f42cc88cb0f66167c38996728237111c2c484290676018401c8135087e029c22b858307760d84118808724be21c208cc50d0a3a0cec92794ed098e13d470f91d3000653c4447854f0b32029c22b87a726ba160c32983bb041648a417a823f0df9044e05e809701df13d40778107820e387c8ac8522820f000c078c0370c3503bea7684f501d303a48ac855681d3158c2f796e929ca15144cc8a030506116205ec0bd012d03862f6866909b502f627a8069017a038429780d72832101a070c44b0ac617c407094e50861038698c89270be2158ca6894e50a8902f6070846d09ea01a431d80bd01d2456422c40e989ea295205ec0d7017a101a070c069009e01540018001017a001204bc0690dda025c0018001080e4a6402a80bd9d620d8204bc097096e112c23980690a5e158ca76855708d24a6430e801700aa20f422c8545051e1eb451f40978dda01aea88800280d30a247168097000601ac034803b0c064a9c0a58623283204d41b180f303ca10040778592812f11ac034406b80d211ac0024069812e01a40358603017a4ffc26040bd8a460a2405e843080d75894001809700d238b4260848f16260e5c294406980d2589404b80e100d23fdc0014069812e03a40708097162638b408380f1299221e447d806905164e345d5850880d303c408380810b0e0f442de85c10b260e9c11794c910f201a4224887503d6240c43e895111961934b16848d056601ac9d291650c421fc4139862b10c1041e07886030076011c2639665015221f443a88790bd2473c47d810707a216ec2c9835b284a12342f98455029e19ca083c4c70516484c5d5869107c62d04a1284e281e3162c9dc83b881c3180c04b858705120384074810727fe03c2083c08102e6106a078d4c910fa254458980e901e20a2408382a90855041ea648875239e03a411080f10512180ca1280bd082e13e424685f303ba19ca05ec0bd299103c61448603040e1422074c0031c5a3b8409a82c3077103861448e2d2c4a034404fcee10005025e1448439012e38b41d9800328320fca04bc60329e2081c1f9409585520ec2046c4a3095a2c82042c13516e24b1443d88a9006e158c2f8860f1702476c2a585bf16fd01c62fa86a3143e21ec903807109fa0d0c9cf4071885217d426386a32a020b542c3807102ee1c5435184c713e2308c61a82c908ad01c650f887b1152049c09a8003007e17d405384570ac216042c194e52b0213d43d286ed0d9215ac30e868f27261222032c5632dd217d4a64949912ea0b3c43e887510f6151429288cb122624444549207014e049c98c812f0e2a1e9421480650ef220d43f487eb08620fd483094a480cb1c543d284290ab614b403884c12b62130c04188f912ba116c03288090fd603a4a52843080cb35dc03282192bda07c49cc40838e2a10a43f48917047e20d435194a5058209b46818687164d01c624684b7055d01261e3855729320fda019c0b501ce01c40248083009a027c0978085038a17c40a28609141e00cc04683b307ce0fcc21c870b0c9a254c0ab408d8be2158c5b4897708610216026804900e21bb492595ad013e08942a982688107012403880830dda492c3e7855301c1020e4038587009201c41ac834d011a1abc07385630be2014c91e8609214615bc054958110f61e943a488a901665c1c77b880510a6106421d83cb010a06dc1d5839b183901261ac835d06aa0d7c1228243042a216c1a691bd2b620124041808101e2035c4e9810700a613d430494b5141e025c04a8217005a1562029c0e7263224c443f94c900a6044a083c21510b60204078808301ae01244e9835906aa0d741a691bd2b62090c1af82450dda13d4a5c810682272664073410781ce158c2f8931929ca24c4291964b08b1039e21583e30972114a046c5cd01fe0234259858b1292106a046d4c9274a21f424685e90b26356431e4083809208541ac835506ba0d348de8243098e1bec37c86a329e2184c222883f147901261ac835506ba0d348de82150486012404184c70df61a8c309408380921bb492587612b560d341ac835d06aa0d7c122844301e2085442d82430106251c3ff87df11f2052420b837303da0d6a041c21510b6020407880d70092492cad5834d06b20d741aa835f048a110c046808310061ffc91384c5123e0432041c049249656ac37684f5069a0d641ae835506be0914221821510b6090c3a985ed11f21e942ca893110fe02a402096d5096501261ac835506ba0d348de95b1042a216c121835f048a046407f810701ce020c02440e78ffe489c353969c8107041c1ac835d06aa0d7c1228243042a216c1a691bd01e2044c08c8095012e110cad8808311f228f43a986c30eb63bdc26b8645251e1cd41ae8541064e156c10b845701ce16a2041c0ff008656c451887832b564a3c3ab86d11a16020c136845b0c5a02bc259836327de0e52083c21510b60d641ae835506be0914121834d237a046422185cd020e1e0c39187ff251e020e07f95b1274a12341dc80830a11046626386fb0df212c4947823e8227) (ReplayFast.packedGroup 6 0xe6589800d01aa005c28d86030f365bc40d094b900f611043378e2d175e2ed45c585b90af601fc1f1400d8c06005c025838b00e656c2002c0172de252e4002833907e60e9cb5f80d30442106c20b8039001a10aa02ec02b002e52e402e8289000a0fccb5f806501a613fc9dc841b0a121c444c996a280cb005c30185af0fb6146c298814700960514b3f838a80bb00ac00b828100ba1e9423381a480bb2b04349915e808f068427783dd2196052201cc41707e60b3c27c402b802e52e41a380390006035c02584c7008600ac851940929e21a8c22385890bda17f438a842907a60b3c2cc80a701ca115c3d385810b06087415d80ab10fa232c4898b2705d2089c11982a52d46082c1b086fd2d5a09ac041402b8072005c0018145009652e41a3859f0056034ca1f9303097500ae00b94b9068e189c01c804300061624145871125264514b38887d091a1e94465885f09765a8cad882270c962c9c176868b088e10643bc802a8073005ca5c834709260204023803923a603544ce805c808f124c2cf8ff7228a162201cc407008e130c01c83d3002e52e41a38493016a111c024c7eb0e1229e2023c081002e52e41a38493007a12ec023806126d2043c1b08589133a423c20340398102005ca5c83470076131470a801125da12ec023806102f64da42c4850306c1005e947801680530aa42c9402580d2163200bc017004a00e4014804907ae10e42b180650b1a1a8c01f80a910f6481ca7683f70bde206c6cb83ff0f4a2bcc3644065802e00e4024843907ae00a41d984b70896158c4fc4049804a474c03880030092010c01c8025098e034c30d84f521460192038c03900520124a4c80310981012601480390a520f8c02486630005012601291d3004a131c0698097214604da014c039004a005c04c8029016a474ca78804901aa4c2c2a18065087201c41f340658072009400b8049012e158c28080650a4500a604c8039004a005c014809f000612bc9858539017a031a04bc09707b9031e04c809f00064c2c29c8025095e00e400b80290a5210e429185450ac6010c2f896e9057e155c3278520817b287c43d9207017a4e7c313949907a102f61eb83e70b1a037cac286090b0a0ffa04fc039002e020406a94b50092027c50f887910f623ec90388ed07ae39cc2c6409f8872148c98885448133009470f8003013202d401b8039004a005c054887910f623ec903809f09264f242308b0b0ba9027e01c8025002e0f5c1fb96b90f26178c1ff4099804a00dc01c84c7002e3fdc1eb84d90b1a158c2f886092b0201a63d683f6807301a401c8017068e0f4c19d852f004a00a404c86a3016a474c50f887d10ea232c8e7860b014e4e842c087a70b060744328873b013e000c06a93c90e320d8204fc069016a111ca789629261616242a484290e2a0aec176837504660ccc1b04099802e01a41a3852f0b3e189c04c8ff700062e5455784468133189c15885888073005c03483470a5e009425d8039013d011e2cf943f1686162201cc48d00d2131c01c86a321465024223858908521c549c793a51a060dd41b0861d06560b04221403980d24ee42cf4025802e01a401c8025068e011c1a380d7080e071c2c4404780d2035c2978ff7008e01769e48360808f035c0238447016a3b8425d4047852a035c20388071932124c38480c6804b00e400b802900ba02640128001172a0fdc1f984bd0ac6006c2c6869324ee1c1417f8927051e09bcb178488803700045ca83f707e616d4b14801b28120ecc24484a5102602f41ff40258002158c073804709fa034ca0480e1096a009449540e78002034c2b180e7009a092475d80a1025e07f413685f129c5039e2b185f10b9a210a04cc05d0072005c014843900022e542ab84310a1e026400d94092c52116425284c11026148405ec9db052e1ff40fd9324813302642a2405d8072005c02e84390862148c021816e80bb52641f983e7143e21f443a88bd0b461a7c0f4827325d500e600b802900d20f4c294842b00720f7402e8369078d017605a80e6807310ac00083d709fa034c5ca83c700720f44a25812d0b9e0d1430e826d1a8900e600083d7066a006c1a2862d0dde0f5a00bc02900d2005c1e983350a5200e4000842b0dda492c27a861d017a2e541e3812d07a2280c420931f068a276c07b805c817b00041bf80e68073005c014803907c614a4a7683c7012e0f7470f806a812f14a403483d32dd201c41e84039a9da0f1c294806907a617d401c866d035a000a01cd4ed078e0cd4214842507ba017434b83d10d4602f200bc02900d2025c00b852f097600e403484c30a5e03a43768d3f261503a6a76844701d2167c3878699256e2b4c10040e9800604d419d8a030d46474c1b080d501e6133405ec9db052e19748fc40398976130c19d80d7080e02d409a84bd088e10b42cc80390b3e280c1b0815901e6076c29c84cd0b1223943aa961280731fac25e84bb09861a4c3828a1f10fa254436f864b090e136200bc097002e00041bf84c122d6000200bc017000603bc3764017805200e4a76801700aa4a6427a80e9020d005ea7884870ca253b42639111017a0b54570810709ea11a494c84f30c3a005400b8485034e15242a58113274218dca5284eb05e20fd2089c037015221ec903887d115e044ca3e837a822739cc13d8372817b)))) (q (q (ReplayFast.packedGroup 6 0xae76d8000805318ec1294027a1de4e7c82240258926124488e401b8002003430b86a509a61af42b985f9163600ec0b240179d160002008c00104fa0b2a006c0a50001001630e826d12290006002801729720044000801b0d5e003406996a510ce00941f9943f0a11009600b94b9004a252424440258d5e010ca1f826306c5003600680110036009400b94b907ce082420d40258d5e0a2c012938d000a005ca5c80de804b005ca5c8417005a0fca00dc0050022000400b8145001a52e401d8025004e00a4136802b01a62e44b52940901422684070801b264a02cc03780430c3a56ac3d2875b0c8a1cd4ab0855b09ea27f2015c011251e0f74002841b002e52e44bb83e6805300140088017297200a41f38043015e21d4947841b18960f72014c0050022000400b814500960034a5c803b01a62e44b5296290142355c070822704b200a400dc01b07ad00a60218017015e21f443c887b115e23ec903803909ea044418e81a9127a21740ec848d06c5009e00b94b90b16034c4338046804b00140088001002e52e416a8273004a00a42c64025802200340128043004e02bc43e88cb0056105c4458394805700ac119836906e500ae38582ac804f009402180130022003416a80050002005c057887d10f6232c4a888a9004e19bc214829902be025420b4027804e0a9c20b4027800a0004040801701da1c5459387ed024e18ac174822d022e04ec44b8c0312fa170a012c2d50022003400b94b907ee1c5421480ad0b4649fa008c011004a00cc2c582730056004401280330b161c542e085bd004e010c002801701da17d421480af250221f443d88cb11522c9c31582e90fda06ec11685ea806700ac013870f0c4e00143d68043014500b63878627000a1eb44c7402b804e010c0128011001a0d6c6ee8148804f0094008801729720f9c00280172972003406f40258022003400280172972009c2c683f70e1e009401585cc804b005ca5c800d07ee1634002802500575a9405f80c0804b001400b94b9001a00942c68587088a12246ba8c39051e1f8c1f48ccc804f005c006800529723fdca1f800301a62e44b52886707c617341b1859307620a3c5a94011898e003400b94b90d4600b4013802b01a6000c249803300224e9402180050c3a18b436483730f4a0c9c2fa80528067005ca5c802b01a6000c24980050d46131c97693c929924e9443d861d04ea481c36493530f4a365c1a24027805a00142c3801700662b849ff80d500960514b5184af2616150c020805b004e1d8c1988e70804f005c57080d5028a5a8c002858700964ffc985854300b6104430e8539251e1a8c26394b9039a554c013809308ae07c4393405b8c3a0b4c08a81cc80832b8406a930b0a724ffc2a48543002e5a8c0a286a3000a161c8fc86c906fa1decaa980928067474c947802d0086001435184c7001a161c00b94f10bda03540a28033299221e443d88fb240e00e427a8041091a4e9430e86c90f4a297c029c6d72b0101061dc83b107c61edc200403988be163c246856307c500ce00b81450bda00b402186a3001a0014a5c805715e6081413682990d922cc427a854f07ca2894a81883129ea0944085848d09c500b6006801729720fdc01683e70e2a00cc94791d3002e52e400683f7000a0f5c2f7856307ce03540a2805b07fe015c51182048067005ca5c83e7001a0fdc26386a32a0200142c3803b00fa2b8497693ff01aa0f5c214804b028a5a8c257930b0ac6150c2a4853900b60ffc6db81c30af606840fa939918a900b600b94b9001a0fdc00286a30056034c001802d258a4bb443d83d7240e5ae46cb8b5d07fd00b600b94b90056034c00183b30022122402093da8057561c1e440118d46131c006803b002e4d4c1db85031c2a2ca2006c60929e2005ca5c800d016a0ecc304800500020fcc5ca90a307ce19a42d18066801b00343048005002e0044a768001009605145ca8043299221d443d89031222481c01580b52146274c25a86690cca158cac0858f0f4a13d4b8380b32aba156430e8781005a51040e6402b800a000400b83a7024a162c015870b0b261dacb16822700b248f2008c01100062e5400b8145009600140068609297253b401489d321461f4c05a80b3094e5c1c01982991dee1854029840909ea0c2c09585588053162c1d3945910fa21d44a88911005200ae1d38005002e50dc9858acd07a214b417d8454802300340028081000200440028081000200f430484930056162c9ab80630b2500ae35187d31d1a1b32008cff70d4614d2006c011172a0032008c00d002e012c0028609297200441f3828b015a21f42f494f101fe0fcc2fd822907fd004614086270086003400b81450c12001401d80ab01220cdc43e887b091a13d42f492070ab2594c726841b07724bb4257853907ba1614323400d800a53b40004005805601741448005007201940068b910021019600b851b29722e540018e2d008e51dc3e880d1095a0edc2488eb104ba1222023c58d287e164a006c0390512001400b94b9001a000c0238ff70b19011e0068003002e180ca5c8e2d01a22854482887729920fdc05883d680730a2400280172de2146c3018b130072162c23d879b008d00e61448005002e5bc428d80390c0a11ec22a93d5024900e61448b13002e52e400680d50072560c2c6807f0b25) (q (ReplayFast.packedGroup 6 0xec34c8103167e1e9407f87f700d6088c5e040a781be01dc0598003258a21ec903803b25da05ac07f853902ae5614739813d0c9e052203bc0b30006018c481807701be029c07f807ba5da01ea053c071029217d4059800300c624444818563097a1fac2e2852d02d601ee50a80c080ef046c03881490bea02cc00192c510f6481c43e88af006e05f42b0825b10361644136813d0f4a0a64a4688d9014501c603e90a280d7055403e895f08a21fdc06980fb02a5018e43a8063016601aa031c07d00c601beb4c814880c7018c94780fe80c7018c06f807d0e1217d443a85630fd64b14001806d0d3e0562031c87500c601ae962800280c702cc8e940559222158c00591d301c2057425e80de80a701f40be81be809f020c0d8403580fa01bc04a81bf02de064c1af834d00e203f40c2402b818203b4a0c80de805318240a4400ba972013c001800b047600ac01a80c301ce00ec0148055006e4a9c1dd9299021613d405480f110ea03a4481818f142a039201ac02b009e000c005823b005201542399299015613d495380f1021500ae01480552532014c0148055009e000c005823b00564a6427a813500c618ec01b861d023202a443c81b90d0a4ada015c04f00d500a6015800b009e000c11d8237014e0644027800300165444014819c805701f471980630016013c0018073047608dc0539511033a05c43088641128e00ec0b5839f00f621ec90388a910fa17a430e817b0bce0524015814d027d00ae03c804f000604d403e85f1036a05fca7680eb0195002e0c88035297200ac0278003006e018c30e8077015221e4437889123de002c02a929909ea03c428280ab81864bb4074400b809e000c031861d005652e401a8077001626dc053400b809e000c01b80a910f221bc8f7887b240e21f42f48875006a00ac031861d026a021c00580ab015e027c2f392ed029202b4a7694d1014902ae01a804f000600dc031861d031a458203bc0370242042c09a8a1f10f221bc4488087000e03d427a929900aa02ac1479160806b013c0018037015200d443c886f0056013c0018037032247bc01480c8806b21e4437804f00c618ec0158003006e18742c391ef005226dc04f402b832200ac01a802982d605c40b080630c6e013c014807d007652e49768539271223940a1817700ed00d6a5c8063005618ec0278003006e187403e9357006a02a443e88cb024e40ec14190a3164e41da093c04f000600dc054887b1152018c31d861d00fa04d44918127214643e201ad06f124643c2015c02b2972013c001803700c618740b981c300aa4a6427a8035006e21bc44892890a0a41ca0e1c1c31246544487a41c3a0e64d648204173a97200ac0278003006e4bb40b9813520f6420405480f110fa13d4465929900aa410405a8283164e42220b9d2ed005652e40278003006e018c30e8ac502e6410487e91031cd202a42b185f110f221ecac0866d10de224445495d9010e476c003805f06cd05ce02a929900a7014c0b9402b809e000c943887d0bd2390c0314029805600a2012c02b0049067601582d8801b00343cf4001833a00020e0d1dd000103ae0758000837f00ac3b88000837b07cc000401d801a00720a8c151000106ee1d480008367185c0004143828600020d8c02b05e60002086c00d021902de01580b6835b003419f41a9801a079a0d3c02b0ce506960068916834700ac48441a18e820002017c02b005d067e171800081f703ec000419b8d6600020ccc02b0cdd065e006823e827f00ac09f4195805610120c9c02b24b10646b358000831f07dc000418d8056311a0c4c02b13bd061e0cf8000830b00342f0417d83c200020bdc02b146904f6015813c829300ac0a4417980565bda0b9ccc1000105c6b68800082df5b5c000416d801a175a0b5d54b0001059e9f9800081c7038c0004165a43600020b1c00d0a29057ea55800082bb572c0004159926e00020abd247000105564b08000829f23a4000414b929a00020a3c02b13b904ee9108000826300ac8a0412da3760002065c0cb000101d603a80008257135400041298056425a092c02b1d05048e0159050824300ac89a411b8056448a08cc02b2259045e015913a822b00ac7484113805639f2087c02b226d042e015904c820f00ac89e40ff8056448207bc02b1ced03ce0158e7a81df00ac88f40ed80564122074c02b209d039e0158e1881cb00ac82940df8056449206bc02b21290356015909c81a70b1400040d180561102067c02b088503260159128818f00ac89740c5805644aa061c02b20950306015911c817b00ac12b40b3819e0002036c06d000102c60158252815f00ac86a40ad8056434a055c02b21a1029e0159034814b00ac86b40a38056433204fc02b219d02660648000812f03140004095962a0002049c1970001024606180008107134c000407f899e000203ec4c9000101e603c800080f700aca4e8a1f206901dea78854917f901ce015827080e30004015820327a207143b8406f800200ac1d24069800201dc10a8b1480cf03c48d34065801a000420a84130191018e0008469099213642a794f500564a34925825280bb00ac14e404f8002013c03680cf0dda53542a8809a80b73f7c962405385420002023c95d0082354c4088d4e8083202c40e8d50807354448ba4033a9aa0002016d1f30001) (ReplayFast.packedGroup 6 0x1f435191f9291a428ca78819f0292528c1d685490201006e00892ed0036007400794c910f6481c249801100fa05ac8518149034a30cc0118107021e17cc3c98c2b10160082011c709185d007671680108037003c9e48493255e006ca6488751222004403e801d02624bb40b58171022e14b432180231c660482011c01100f2003c9f385f10246171c26880d4803b003c9e4801b001e532443d920709264e94008807d25da05ac0b890a30c9605240d2801d020e008c71693ff021e15240208792804701f48518149020e17cc0d2800f299221f442f8021034e0a64344892507c20412010c149020e003ca64887b240e01f43018549021e29e46a488090f250076008807d214605240b8816b0c3a003c24980810e1200742a494f5102a08641c080bc803b4ffc008401b801e124c008807d014a4bb485180ad0092052200bcae1002100060868000802b17442ec8163013100460088015002e03a400780310185005e00880150186007496288750bfa240c50a8ba901c9004600b801100360044030800f091e00540128011001e4b1443c886f2c9e007403e802100dd004600e800f007600a430e802b0232124c3169165013e13d40288011224e3d8c598802300690046064807d001e04f40088129009e03140a88977018d00ae9ec800e8053581c007401d801e005c00e802900364f6408c401b801e123c00d81210c4e59bc007401b801e00c400792c510f221bc2d081332c9e089c24793a50c3a459427a887b240e23ec43a890300c256d401d8bab0cce58b400d8073022e045423e81310ace047c071852d02ce258c0a44029803a005400780c32562048a00ec00f002e005400e80c3021600a4015803101d100ae00792c510f221bc2d0813310f6481c43a8903091e4e9403080130cce58b400d847d01ca159c296814912c60244a3f401d80fa428c00e402980b6003a012c025299245949d2887510f205a43a68667120621bc23e948f0b410096014800e803b003c00b801d044e00940648029891e424c278826d0c3a47e40144025803a089c0a4800f002600f404092c510fa21e443d88e710de23ec903964f2bb2159c09280b1092611749d2808b011e459430e862100be04bc09c81d709ea13dc49987bd10c204f401783910f620f1200ec00f004a016c00e4029801e00f4a0b810e803b4b1443c886f004a003c01e8493279245949d2808b011e027c27a861d00b204bc35a953d01a20664017801d17f500960a48017001e009406492c50bea124c0ce85b710fa4e94489861d0cfa1ad409e81990f6220da012c061001e123c0a48015299245949d2887510f21d34481886f0b4204cc010866702d214cc23e4021801e532443c886f0b4221ec90380130ace04cc00dd4c910ea240c24793a522ca0184310866702d21dbc23e4017802e0054061800f2de204a4a64887910f623ec45480250232006c0ba80c5027a060c249882700420522012d1c3001d005e00a800f007a123c030801710da2414044808b0266003c2478029004a4592014d3a5001d0096007848f004a12dc92440258e9a0184007848f0b0e14cc3fa401790ee53240074015802e00540648025018a003c50f8879003623ec8e18118804b005403e800f002e032409a8a1f10ea21e430191cf10de50940948b4109264abc8b293a5011e046427a8679004207745f9802f01a20664521402184ba003a00bcee1001d0056a13800f8016005401080b30006009400a80c1004202cc0018017017e046c225800f28f202dc0548875005203fc25b8e588053005c08d8021016602fc00780a910f221bc43e85e901de03b428d80150182000c03081b311e21a4414087a50869008600796bf01dd005e00780ef002e000c00a80c1022600ec01087d10052037c0158eb1057a25a405140298042005400780ef002e000c01280c10076590c0cd826d014608dc1fc40218042005400780ef0c0600a407f814901a206642f98c2103461c2406f817d0d4615dc046859d0d9100a6007801b01dd008600780ef004203fc00dc16d0035008600a800f01de005c0018025018201843ee8113007616c4010817d00ae25a413680b9046e028a010c00f01de07740ba80ed01ae005c00180150182037c50a86b1120900560078e2d01dd003e00a80a7002a018c010817f0126035c01480df0972003c2e981bd0d224b32007c00f006500a600a800f01b5008600a85fd0042003c5d440218296000c0318903142a037a00ac0ff0be2003c03e811300d6000c96280f100aa21ec27a8e2f0cda22a4903812f01da06dc0bf81830132025c06b8021002a01d46db8111027a087cb5c8029175d01ae0a5817f001e52d40a4800f00c6244406691d301bd01562f8856300c6244407b92c5006e03c44ca887910f621bc45480550182018459f84b700d606ac012808880d71d242f8856323b6172c49f83fd101e139428383fb12310156007805500c5003e03180f301ee02cc00192c510fa21e443d85e91122481c03b806b0d2625243818a890146189409e807b01fe17c498c8793001e4dfc51484f50f52035c227844d2c42256407688cd0cda1b54177407b80c6240c03580b300f6000a053d2ed018101ae06f80a700ee02cc00192c510fa17a443d92070d5e21e443780c12752028c0ca80dd029200dc8f782272a2203b403080630226))) (q (ReplayFast.packedGroup 6 0xd945b98b97008a1d144b289bb026a2ab2028c07d00e9000e001806e809f000c336402d805a04da026c1911259012603e8186808f00b40a4403b8076059a022c02d06d9010e00181b68083000c682403f800631da01cc0031759002e016800b22e900ce0058191005a45f2018c00b005a41b2014c02d00163b5a013c02d23390086016800b215d007e00182e4803700b483b4019805a06448c84015805a4432007c00b005a43ba006c077005a0034038919a801b000c008800d001e1c2c0268032801b064401680030022003400e8079016a469ca2c887d10f6232c45492ed00f604dc0bf9444801f0644016800d092600748d291b100824594304817125da04bc27a91ab0abe17c40318c7e801b0644001800b001e45e400e800d22e201e4976917f258a17c443e887b1c5e232c45481b702fe070403d870b230900360058195005d002600180231731001e0198003832200b40048419000601c40cc800700320144198801f00f205840b592ed0a72006c09b8037001a469c03380a9219217c427a818a801b064401d807d001a1f6400a400d86620034b42401f801201c40cc8019000600dc054887910de00ac009c02d000600dc054887b115221d48e7833100a2004c9478136803300b40048003006e001c038800b003202a443c886f003e00ac8ba401f805a00240018037015221e4437800700e2006400f802b21f1007e00f8008803300b497681370292000c00580190be2158c4ca87a5004243bc8c38231004e462446e948c804f00b40c08148804300b400192ed026e00642f88563132a1e940a4801f221600140c0910c800b523400294a4803f4f240014019805a06440a48003001645f445f91008027064401691910be2186c27a87a31d4642e2003c191005a01c40a487110012000c00e800b083a109c01b828b250e00a454b887d10ea21e443d82a50bd2244443788fb240e57648e1917d1daa3b448ba816b25da0594296813702fe17c42b1861b04aa436401380210b921d2424c80070fde3ae44bf89810c3e24cc446820f003d000e0278002801301c40094007851600dc054887910de21f445e85e9083a1084004800700be581400c88e32472583ca66402785161c44a4040218f525af2009c02d0042052420e8421084e010c0098137004e532443c886f112201b4018802d026e4bb40159076806313f409a803101ea0b74a2a4031805a0524a648879112221bc021914f09fa295c09a8ee1008a03d407c800701b21d3c04383250456233446b92ed1dd5009e0c8802d20fe17f497691911dc202eca7891a88027064401680210026009c8d38191005a0524145940120fd009e016814929325324844887d051617a4909802d0d324222009c02d0042010c0a481990d5e004c0189499299217c42b1861b1c6e21d443d897509f6481c3d28039004e422c3c4869b049a25bc0a04039805a0524a52948d0532187482289b70462013c8e94031805a06440108149033200ec83f8efd143e21f443a88af239e509485f803104e611c49a29100806300b40c8814902fa46a4139932b0175009e01684491b2628a48454021805a06640108027026e00d40184027805a002c8368021009e4bb401c4021805a0084ac3813680430644016807d008e05dc005917d20da052450f887d11963b5c01d85f1004e01240308021012e0a94877817f02b60a0c520812f00ae089c03482e700a605e2013c191005a002c8be85f120da06640a48a1f10f622a443c886f007e01f409a91db02fe025c02c808705ba009a023c02d001641b450f8875239e011c09b85fd25da45d402e8191005a45f45c0814f035e2a2c857405daa22013a023c02d001641b40cc8035008e00c60278027832200b4005917d20da052450f887b115217c48ed817f240e1e4c3d288750302462401391870d322cfc8ba8165054a05e40184027832200b40a4800b20da45f4a4694a50c3a0a644918026808f0644016800b22fa287c43d92070f261e9443a80350b6226245bc81e923120174570804680bb0644016800b22fa3b5c01d918700ba1a64042802080d7547c43c886f10fa232c249801d0e1601aa016c02d009e004400e871504e610a417693e1118d01ee09682a5009a0b9202dc3590696016a03bc04d005d01d60d081cf019501969ff854902d501561c280ce809709cc00b4015a71206a2000c00100fa0192001c0550096000a000c07d000200545d4407387c20342037c28b021101b6027802c808f1a8c023948c80d70b9c58182a500b20252026c273031a0a0401d81150022008603e8049009e01840268021012d003600681ba80c708641c4805a80c301f4024804f0275008601082110005016e04080bc8047020405840038046000a010c0210005015e050800280ab0514001404b8096000a027c0b3000501360268002809301b40014047825606b2020c2c3002100f60958152806b09cc0074033a5020042018ca7b0021000600081a4802b020c00a402fa6a20042015c01d23dd00a65a18010804b01fcad9402380da026a010c06d0139007611d8010803758842a38da08023006c00e800f299221ec9038493274a18749578011010201f4976816b02e2008432a8121022e1e4c2f887a5004618242a4814929ea011c0c4819680474e9469985b70cea31fc0a38d34804300440b592ed002e) (q (ReplayFast.packedGroup 3 0xa940098009001d0006023800d003a124c9c78017003200040118015007e0014032807317f900060238273003205ac2498001001a2454003861d0cea4ffc2a494f5197a010402d829916d9006600b800d008e49bc249801d004e51640be86a310fa21e4465886f04e6007c58182a500b201441e7401784be011a009c2310506578490b801e801305ac29f80792d22134401d802480030034a5a802f003a124c01a80090002005c93780190096509c48a806b003618740138013291a1a8c026803c806b057c5cd811d007100be01a94b5005e2b8400540098046005c11d94b5001203440248055019e0e0c1bc83ab173a) (ReplayFast.packedGroup 1 0x1b4008800300e2000401b92c510f221bc002802b001500160008033258a21ec4548029008e4bb401685f101e2013c02184f5006205fc0c181650042)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok39774 : (runProg 6 (evenMask 217) (s39774,get4 s39774 0) p39774).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012556.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H3_R1_H1_R1_H3_R1.H1 := by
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
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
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
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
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
  have Z151 := (m.upC 3 0 [2, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z324 := (m.lowC 6 0 [7, 4, 14, 22, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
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
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z566 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z570 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z577 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z582 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z726 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z728 := (m.upC 14 0 [15, 12, 46] (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z731 := (m.upC 14 0 [15, 10, 46] (by decide))
  have Z732 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z733 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z734 := (m.upC 14 0 [15, 30, 46] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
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
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z798 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z799 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z801 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z802 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z803 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z830 := (m.sepC 16 (by decide))
  have Z833 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z859 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z878 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z885 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z909 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z911 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z914 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z916 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z918 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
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
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z935 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z947 := (m.upC 18 0 [16, 22, 26] (by decide))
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
  have Z996 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1003 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1007 := (m.upC 19 0 [23, 27, 51] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1009 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1032 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 0 [22, 16, 28] (by decide))
  have Z1055 := (m.upC 20 0 [22, 16, 52] (by decide))
  have Z1057 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1066 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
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
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1109 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1110 := (m.upC 21 0 [23, 29, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1112 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1115 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1132 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1136 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1149 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1150 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1152 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1156 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1157 := (m.upC 22 0 [23, 30, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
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
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1208 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1214 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1225 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1226 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1230 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1233 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1235 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1239 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1241 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1244 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1249 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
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
  have Z1319 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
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
  have Z1367 := (m.upC 26 0 [24, 30] (by decide))
  have Z1368 := (m.upC 26 0 [24, 18] (by decide))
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
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1463 := (m.upC 28 0 [30, 12, 60] (by decide))
  have Z1467 := (m.upC 28 0 [20, 12, 60] (by decide))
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
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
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
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1570 := (m.upC 30 0 [26, 22, 14] (by decide))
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
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1621 := (m.upC 31 0 [29, 23, 63] (by decide))
  have Z1622 := (m.upC 31 0 [29, 15, 63] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1626 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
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
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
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
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
  have Z1882 := (m.upC 36 0 [32, 44] (by decide))
  have Z1885 := (m.upC 36 0 [44, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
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
  have Z1958 := (m.sepC 38 (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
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
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2136 := (m.upC 41 0 [45, 57, 9] (by decide))
  have Z2137 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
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
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2197 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2296 := (m.upC 44 0 [36, 60, 12] (by decide))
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
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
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
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2400 := (m.upC 46 0 [42, 38, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2402 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2403 := (m.lowC 46 0 [47, 44, 42, 38, 62] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2405 := (m.lowC 46 0 [47, 44, 42, 62, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2407 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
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
  have Z2438 := (m.upC 47 0 [46, 45, 63] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2445 := (m.upC 47 0 [46, 63, 15] (by decide))
  have Z2451 := (m.upC 47 0 [45, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2542 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2544 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2545 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2552 := (m.upC 49 0 [51, 53, 57] (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2555 := (m.upC 49 0 [51, 57, 33] (by decide))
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
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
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
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2669 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2708 := (m.upC 52 0 [53, 60, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2714 := (m.upC 52 0 [54, 60, 36] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2734 := (m.upC 52 1 [53, 60, 36] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2740 := (m.upC 52 1 [54, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2827 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2828 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2831 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2854 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2861 := (m.upC 55 0 [54, 53, 63] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2864 := (m.upC 55 0 [54, 51, 63] (by decide))
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2868 := (m.upC 55 0 [54, 63, 23] (by decide))
  have Z2870 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2874 := (m.upC 55 0 [53, 63, 23] (by decide))
  have Z2877 := (m.upC 55 0 [51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2915 := (m.upC 56 0 [57, 60] (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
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
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3090 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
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
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3170 := (m.upC 61 0 [63, 57, 45] (by decide))
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3174 := (m.upC 61 0 [63, 45, 29] (by decide))
  have Z3175 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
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
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3219 := (m.upC 62 0 [63, 54, 46] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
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
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
  have Z3284 := (m.upC 63 0 [55, 47, 31] (by decide))
  have Z3285 := (m.lowC 63 0 [62, 61, 59, 55, 47] (by decide))
  have Z3288 := (m.lowC 63 0 [62, 61, 55, 47, 31] (by decide))
  have Z3289 := (m.lowC 63 0 [62, 59, 55, 47, 31] (by decide))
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
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3337 := (m.conC 10 (by decide))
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
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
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
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3861 := (m.conC 8 (by decide))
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
  have Z3891 := (m.bitC 63 4 (by decide))
  have Z3951 := (m.poolC true [49] [4, 32] 1 0 (by decide))
  have Z3978 := (m.poolC true [7, 13] [4] 1 0 (by decide))
  have Z3979 := (m.poolC true [7, 13] [32] 0 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3990 := (m.poolC true [7, 21] [4] 1 0 (by decide))
  have Z3992 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3994 := (m.poolC true [7, 22] [4] 1 0 (by decide))
  have Z4002 := (m.poolC true [7, 28] [4] 1 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4020 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4022 := (m.poolC true [7, 47] [4] 1 0 (by decide))
  have Z4026 := (m.poolC true [7, 49] [4] 1 0 (by decide))
  have Z4032 := (m.poolC true [7, 50] [32] 0 1 (by decide))
  have Z4034 := (m.poolC true [7, 55] [4] 1 0 (by decide))
  have Z4036 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4038 := (m.poolC true [7, 59] [4] 1 0 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4047 := (m.poolC true [7, 62] [32] 0 0 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4050 := (m.poolC true [11, 13] [4] 1 0 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4054 := (m.poolC true [11, 14] [4] 1 0 (by decide))
  have Z4062 := (m.poolC true [11, 21] [4] 1 0 (by decide))
  have Z4070 := (m.poolC true [11, 25] [4] 1 0 (by decide))
  have Z4078 := (m.poolC true [11, 31] [4] 1 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4082 := (m.poolC true [11, 35] [4] 1 0 (by decide))
  have Z4086 := (m.poolC true [11, 41] [4] 1 0 (by decide))
  have Z4090 := (m.poolC true [11, 42] [4] 1 0 (by decide))
  have Z4094 := (m.poolC true [11, 47] [4] 1 0 (by decide))
  have Z4098 := (m.poolC true [11, 49] [4] 1 0 (by decide))
  have Z4102 := (m.poolC true [11, 50] [4] 1 0 (by decide))
  have Z4106 := (m.poolC true [11, 55] [4] 1 0 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4110 := (m.poolC true [11, 59] [4] 1 0 (by decide))
  have Z4114 := (m.poolC true [11, 61] [4] 1 0 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4122 := (m.poolC true [13, 14] [4] 1 0 (by decide))
  have Z4126 := (m.poolC true [13, 19] [4] 1 0 (by decide))
  have Z4128 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 21] [4] 1 0 (by decide))
  have Z4140 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 28] [4] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [4] 1 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4156 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4162 := (m.poolC true [13, 47] [4] 1 0 (by decide))
  have Z4163 := (m.poolC true [13, 47] [32] 0 0 (by decide))
  have Z4164 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4166 := (m.poolC true [13, 49] [4] 1 0 (by decide))
  have Z4168 := (m.poolC true [13, 49] [32] 0 1 (by decide))
  have Z4172 := (m.poolC true [13, 50] [32] 0 1 (by decide))
  have Z4174 := (m.poolC true [13, 55] [4] 1 0 (by decide))
  have Z4175 := (m.poolC true [13, 55] [32] 0 0 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4178 := (m.poolC true [13, 59] [4] 1 0 (by decide))
  have Z4180 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4182 := (m.poolC true [13, 61] [4] 1 0 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 62] [4] 1 0 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4190 := (m.poolC true [14, 19] [4] 1 0 (by decide))
  have Z4198 := (m.poolC true [14, 22] [4] 1 0 (by decide))
  have Z4202 := (m.poolC true [14, 25] [4] 1 0 (by decide))
  have Z4206 := (m.poolC true [14, 28] [4] 1 0 (by decide))
  have Z4210 := (m.poolC true [14, 31] [4] 1 0 (by decide))
  have Z4214 := (m.poolC true [14, 35] [4] 1 0 (by decide))
  have Z4218 := (m.poolC true [14, 41] [4] 1 0 (by decide))
  have Z4222 := (m.poolC true [14, 42] [4] 1 0 (by decide))
  have Z4226 := (m.poolC true [14, 47] [4] 1 0 (by decide))
  have Z4230 := (m.poolC true [14, 49] [4] 1 0 (by decide))
  have Z4234 := (m.poolC true [14, 50] [4] 1 0 (by decide))
  have Z4238 := (m.poolC true [14, 55] [4] 1 0 (by decide))
  have Z4242 := (m.poolC true [14, 59] [4] 1 0 (by decide))
  have Z4246 := (m.poolC true [14, 61] [4] 1 0 (by decide))
  have Z4250 := (m.poolC true [14, 62] [4] 1 0 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4260 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4262 := (m.poolC true [19, 25] [4] 1 0 (by decide))
  have Z4268 := (m.poolC true [19, 28] [32] 0 1 (by decide))
  have Z4270 := (m.poolC true [19, 31] [4] 1 0 (by decide))
  have Z4272 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4274 := (m.poolC true [19, 35] [4] 1 0 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4278 := (m.poolC true [19, 41] [4] 1 0 (by decide))
  have Z4282 := (m.poolC true [19, 42] [4] 1 0 (by decide))
  have Z4286 := (m.poolC true [19, 47] [4] 1 0 (by decide))
  have Z4290 := (m.poolC true [19, 49] [4] 1 0 (by decide))
  have Z4292 := (m.poolC true [19, 49] [32] 0 1 (by decide))
  have Z4296 := (m.poolC true [19, 50] [32] 0 1 (by decide))
  have Z4298 := (m.poolC true [19, 55] [4] 1 0 (by decide))
  have Z4300 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4302 := (m.poolC true [19, 59] [4] 1 0 (by decide))
  have Z4304 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4306 := (m.poolC true [19, 61] [4] 1 0 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4310 := (m.poolC true [19, 62] [4] 1 0 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4320 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4322 := (m.poolC true [21, 28] [4] 1 0 (by decide))
  have Z4324 := (m.poolC true [21, 28] [32] 0 1 (by decide))
  have Z4328 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4342 := (m.poolC true [21, 47] [4] 1 0 (by decide))
  have Z4346 := (m.poolC true [21, 49] [4] 1 0 (by decide))
  have Z4348 := (m.poolC true [21, 49] [32] 0 1 (by decide))
  have Z4352 := (m.poolC true [21, 50] [32] 0 1 (by decide))
  have Z4354 := (m.poolC true [21, 55] [4] 1 0 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4360 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [21, 61] [4] 1 0 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4380 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4388 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4390 := (m.poolC true [22, 42] [4] 1 0 (by decide))
  have Z4398 := (m.poolC true [22, 49] [4] 1 0 (by decide))
  have Z4406 := (m.poolC true [22, 55] [4] 1 0 (by decide))
  have Z4408 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4412 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4414 := (m.poolC true [22, 61] [4] 1 0 (by decide))
  have Z4424 := (m.poolC true [25, 28] [32] 0 1 (by decide))
  have Z4426 := (m.poolC true [25, 31] [4] 1 0 (by decide))
  have Z4428 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4430 := (m.poolC true [25, 35] [4] 1 0 (by decide))
  have Z4434 := (m.poolC true [25, 41] [4] 1 0 (by decide))
  have Z4436 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4438 := (m.poolC true [25, 42] [4] 1 0 (by decide))
  have Z4442 := (m.poolC true [25, 47] [4] 1 0 (by decide))
  have Z4446 := (m.poolC true [25, 49] [4] 1 0 (by decide))
  have Z4448 := (m.poolC true [25, 49] [32] 0 1 (by decide))
  have Z4450 := (m.poolC true [25, 50] [4] 1 0 (by decide))
  have Z4454 := (m.poolC true [25, 55] [4] 1 0 (by decide))
  have Z4456 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4462 := (m.poolC true [25, 61] [4] 1 0 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4466 := (m.poolC true [25, 62] [4] 1 0 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [28, 31] [4] 1 0 (by decide))
  have Z4472 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4474 := (m.poolC true [28, 35] [4] 1 0 (by decide))
  have Z4480 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4482 := (m.poolC true [28, 42] [4] 1 0 (by decide))
  have Z4490 := (m.poolC true [28, 49] [4] 1 0 (by decide))
  have Z4496 := (m.poolC true [28, 50] [32] 0 1 (by decide))
  have Z4498 := (m.poolC true [28, 55] [4] 1 0 (by decide))
  have Z4500 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4504 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4506 := (m.poolC true [28, 61] [4] 1 0 (by decide))
  have Z4514 := (m.poolC true [31, 35] [4] 1 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4518 := (m.poolC true [31, 41] [4] 1 0 (by decide))
  have Z4520 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4522 := (m.poolC true [31, 42] [4] 1 0 (by decide))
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
  have Z4552 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4554 := (m.poolC true [35, 41] [4] 1 0 (by decide))
  have Z4558 := (m.poolC true [35, 42] [4] 1 0 (by decide))
  have Z4562 := (m.poolC true [35, 47] [4] 1 0 (by decide))
  have Z4564 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4566 := (m.poolC true [35, 49] [4] 1 0 (by decide))
  have Z4568 := (m.poolC true [35, 49] [32] 0 1 (by decide))
  have Z4570 := (m.poolC true [35, 50] [4] 1 0 (by decide))
  have Z4572 := (m.poolC true [35, 50] [32] 0 1 (by decide))
  have Z4574 := (m.poolC true [35, 55] [4] 1 0 (by decide))
  have Z4576 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4578 := (m.poolC true [35, 59] [4] 1 0 (by decide))
  have Z4580 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4582 := (m.poolC true [35, 61] [4] 1 0 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4586 := (m.poolC true [35, 62] [4] 1 0 (by decide))
  have Z4587 := (m.poolC true [35, 62] [32] 0 0 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4590 := (m.poolC true [41, 42] [4] 1 0 (by decide))
  have Z4594 := (m.poolC true [41, 47] [4] 1 0 (by decide))
  have Z4596 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4598 := (m.poolC true [41, 49] [4] 1 0 (by decide))
  have Z4606 := (m.poolC true [41, 55] [4] 1 0 (by decide))
  have Z4608 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4612 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4614 := (m.poolC true [41, 61] [4] 1 0 (by decide))
  have Z4616 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4618 := (m.poolC true [41, 62] [4] 1 0 (by decide))
  have Z4620 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4622 := (m.poolC true [42, 47] [4] 1 0 (by decide))
  have Z4626 := (m.poolC true [42, 49] [4] 1 0 (by decide))
  have Z4630 := (m.poolC true [42, 50] [4] 1 0 (by decide))
  have Z4634 := (m.poolC true [42, 55] [4] 1 0 (by decide))
  have Z4636 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4642 := (m.poolC true [42, 61] [4] 1 0 (by decide))
  have Z4644 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4646 := (m.poolC true [42, 62] [4] 1 0 (by decide))
  have Z4648 := (m.poolC true [42, 62] [32] 0 1 (by decide))
  have Z4650 := (m.poolC true [47, 49] [4] 1 0 (by decide))
  have Z4652 := (m.poolC true [47, 49] [32] 0 1 (by decide))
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
  have Z4694 := (m.poolC true [50, 55] [4] 1 0 (by decide))
  have Z4696 := (m.poolC true [50, 55] [32] 0 1 (by decide))
  have Z4698 := (m.poolC true [50, 59] [4] 1 0 (by decide))
  have Z4700 := (m.poolC true [50, 59] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [50, 61] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [50, 62] [32] 0 1 (by decide))
  have Z4710 := (m.poolC true [55, 59] [4] 1 0 (by decide))
  have Z4712 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4714 := (m.poolC true [55, 61] [4] 1 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4718 := (m.poolC true [55, 62] [4] 1 0 (by decide))
  have Z4719 := (m.poolC true [55, 62] [32] 0 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4722 := (m.poolC true [59, 61] [4] 1 0 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4726 := (m.poolC true [59, 62] [4] 1 0 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4730 := (m.poolC true [61, 62] [4] 1 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 50] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 49] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 50] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 47, 49] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 49, 50] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 50, 55] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 50, 62] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 50, 55] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 49] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 49] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 50] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 49] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 50, 55] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 50] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 31, 50] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 41, 50] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [19, 42, 50] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 50, 62] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 50] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 50, 55] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 55, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5906 := (m.poolC false [23] [24, 58] 0 1 (by decide))
  have Z5910 := (m.poolC false [29] [24, 58] 0 1 (by decide))
  have Z5930 := (m.poolC false [45] [24, 58] 0 1 (by decide))
  have Z5946 := (m.poolC false [54] [24, 58] 0 1 (by decide))
  have Z5957 := (m.poolC false [3, 6] [24] 0 0 (by decide))
  have Z5958 := (m.poolC false [3, 6] [24] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 6] [58] 0 1 (by decide))
  have Z5961 := (m.poolC false [3, 9] [24] 0 0 (by decide))
  have Z5962 := (m.poolC false [3, 9] [24] 1 0 (by decide))
  have Z5963 := (m.poolC false [3, 9] [58] 0 0 (by decide))
  have Z5965 := (m.poolC false [3, 12] [24] 0 0 (by decide))
  have Z5966 := (m.poolC false [3, 12] [24] 1 0 (by decide))
  have Z5967 := (m.poolC false [3, 12] [58] 0 0 (by decide))
  have Z5968 := (m.poolC false [3, 12] [58] 0 1 (by decide))
  have Z5973 := (m.poolC false [3, 17] [24] 0 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [24] 1 0 (by decide))
  have Z5981 := (m.poolC false [3, 23] [24] 0 0 (by decide))
  have Z5982 := (m.poolC false [3, 23] [24] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 23] [58] 0 1 (by decide))
  have Z5985 := (m.poolC false [3, 29] [24] 0 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [24] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [58] 0 1 (by decide))
  have Z5993 := (m.poolC false [3, 34] [24] 0 0 (by decide))
  have Z5994 := (m.poolC false [3, 34] [24] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [58] 0 1 (by decide))
  have Z6005 := (m.poolC false [3, 45] [24] 0 0 (by decide))
  have Z6006 := (m.poolC false [3, 45] [24] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 45] [58] 0 1 (by decide))
  have Z6009 := (m.poolC false [3, 46] [24] 0 0 (by decide))
  have Z6010 := (m.poolC false [3, 46] [24] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 46] [58] 0 1 (by decide))
  have Z6017 := (m.poolC false [3, 53] [24] 0 0 (by decide))
  have Z6018 := (m.poolC false [3, 53] [24] 1 0 (by decide))
  have Z6019 := (m.poolC false [3, 53] [58] 0 0 (by decide))
  have Z6020 := (m.poolC false [3, 53] [58] 0 1 (by decide))
  have Z6021 := (m.poolC false [3, 54] [24] 0 0 (by decide))
  have Z6022 := (m.poolC false [3, 54] [24] 1 0 (by decide))
  have Z6025 := (m.poolC false [3, 63] [24] 0 0 (by decide))
  have Z6026 := (m.poolC false [3, 63] [24] 1 0 (by decide))
  have Z6027 := (m.poolC false [3, 63] [58] 0 0 (by decide))
  have Z6028 := (m.poolC false [3, 63] [58] 0 1 (by decide))
  have Z6101 := (m.poolC false [6, 9] [24] 0 0 (by decide))
  have Z6102 := (m.poolC false [6, 9] [24] 1 0 (by decide))
  have Z6104 := (m.poolC false [6, 9] [58] 0 1 (by decide))
  have Z6105 := (m.poolC false [6, 12] [24] 0 0 (by decide))
  have Z6106 := (m.poolC false [6, 12] [24] 1 0 (by decide))
  have Z6113 := (m.poolC false [6, 17] [24] 0 0 (by decide))
  have Z6121 := (m.poolC false [6, 23] [24] 0 0 (by decide))
  have Z6122 := (m.poolC false [6, 23] [24] 1 0 (by decide))
  have Z6125 := (m.poolC false [6, 29] [24] 0 0 (by decide))
  have Z6126 := (m.poolC false [6, 29] [24] 1 0 (by decide))
  have Z6130 := (m.poolC false [6, 33] [24] 1 0 (by decide))
  have Z6132 := (m.poolC false [6, 33] [58] 0 1 (by decide))
  have Z6133 := (m.poolC false [6, 34] [24] 0 0 (by decide))
  have Z6134 := (m.poolC false [6, 34] [24] 1 0 (by decide))
  have Z6145 := (m.poolC false [6, 45] [24] 0 0 (by decide))
  have Z6146 := (m.poolC false [6, 45] [24] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 45] [58] 0 1 (by decide))
  have Z6150 := (m.poolC false [6, 46] [24] 1 0 (by decide))
  have Z6152 := (m.poolC false [6, 46] [58] 0 1 (by decide))
  have Z6157 := (m.poolC false [6, 53] [24] 0 0 (by decide))
  have Z6158 := (m.poolC false [6, 53] [24] 1 0 (by decide))
  have Z6159 := (m.poolC false [6, 53] [58] 0 0 (by decide))
  have Z6160 := (m.poolC false [6, 53] [58] 0 1 (by decide))
  have Z6161 := (m.poolC false [6, 54] [24] 0 0 (by decide))
  have Z6162 := (m.poolC false [6, 54] [24] 1 0 (by decide))
  have Z6163 := (m.poolC false [6, 54] [58] 0 0 (by decide))
  have Z6164 := (m.poolC false [6, 54] [58] 0 1 (by decide))
  have Z6165 := (m.poolC false [6, 63] [24] 0 0 (by decide))
  have Z6166 := (m.poolC false [6, 63] [24] 1 0 (by decide))
  have Z6168 := (m.poolC false [6, 63] [58] 0 1 (by decide))
  have Z6177 := (m.poolC false [9, 17] [24] 0 0 (by decide))
  have Z6185 := (m.poolC false [9, 23] [24] 0 0 (by decide))
  have Z6186 := (m.poolC false [9, 23] [24] 1 0 (by decide))
  have Z6188 := (m.poolC false [9, 23] [58] 0 1 (by decide))
  have Z6189 := (m.poolC false [9, 29] [24] 0 0 (by decide))
  have Z6194 := (m.poolC false [9, 33] [24] 1 0 (by decide))
  have Z6197 := (m.poolC false [9, 34] [24] 0 0 (by decide))
  have Z6198 := (m.poolC false [9, 34] [24] 1 0 (by decide))
  have Z6209 := (m.poolC false [9, 45] [24] 0 0 (by decide))
  have Z6210 := (m.poolC false [9, 45] [24] 1 0 (by decide))
  have Z6212 := (m.poolC false [9, 45] [58] 0 1 (by decide))
  have Z6213 := (m.poolC false [9, 46] [24] 0 0 (by decide))
  have Z6214 := (m.poolC false [9, 46] [24] 1 0 (by decide))
  have Z6221 := (m.poolC false [9, 53] [24] 0 0 (by decide))
  have Z6225 := (m.poolC false [9, 54] [24] 0 0 (by decide))
  have Z6226 := (m.poolC false [9, 54] [24] 1 0 (by decide))
  have Z6227 := (m.poolC false [9, 54] [58] 0 0 (by decide))
  have Z6230 := (m.poolC false [9, 63] [24] 1 0 (by decide))
  have Z6231 := (m.poolC false [9, 63] [58] 0 0 (by decide))
  have Z6237 := (m.poolC false [12, 17] [24] 0 0 (by decide))
  have Z6245 := (m.poolC false [12, 23] [24] 0 0 (by decide))
  have Z6246 := (m.poolC false [12, 23] [24] 1 0 (by decide))
  have Z6249 := (m.poolC false [12, 29] [24] 0 0 (by decide))
  have Z6254 := (m.poolC false [12, 33] [24] 1 0 (by decide))
  have Z6257 := (m.poolC false [12, 34] [24] 0 0 (by decide))
  have Z6269 := (m.poolC false [12, 45] [24] 0 0 (by decide))
  have Z6273 := (m.poolC false [12, 46] [24] 0 0 (by decide))
  have Z6274 := (m.poolC false [12, 46] [24] 1 0 (by decide))
  have Z6285 := (m.poolC false [12, 54] [24] 0 0 (by decide))
  have Z6286 := (m.poolC false [12, 54] [24] 1 0 (by decide))
  have Z6288 := (m.poolC false [12, 54] [58] 0 1 (by decide))
  have Z6290 := (m.poolC false [12, 63] [24] 1 0 (by decide))
  have Z6292 := (m.poolC false [12, 63] [58] 0 1 (by decide))
  have Z6353 := (m.poolC false [17, 23] [24] 0 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [24] 1 0 (by decide))
  have Z6357 := (m.poolC false [17, 29] [24] 0 0 (by decide))
  have Z6365 := (m.poolC false [17, 34] [24] 0 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [24] 1 0 (by decide))
  have Z6377 := (m.poolC false [17, 45] [24] 0 0 (by decide))
  have Z6379 := (m.poolC false [17, 45] [58] 0 0 (by decide))
  have Z6381 := (m.poolC false [17, 46] [24] 0 0 (by decide))
  have Z6382 := (m.poolC false [17, 46] [24] 1 0 (by decide))
  have Z6389 := (m.poolC false [17, 53] [24] 0 0 (by decide))
  have Z6391 := (m.poolC false [17, 53] [58] 0 0 (by decide))
  have Z6393 := (m.poolC false [17, 54] [24] 0 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [24] 1 0 (by decide))
  have Z6449 := (m.poolC false [23, 29] [24] 0 0 (by decide))
  have Z6450 := (m.poolC false [23, 29] [24] 1 0 (by decide))
  have Z6451 := (m.poolC false [23, 29] [58] 0 0 (by decide))
  have Z6452 := (m.poolC false [23, 29] [58] 0 1 (by decide))
  have Z6453 := (m.poolC false [23, 33] [24] 0 0 (by decide))
  have Z6454 := (m.poolC false [23, 33] [24] 1 0 (by decide))
  have Z6455 := (m.poolC false [23, 33] [58] 0 0 (by decide))
  have Z6456 := (m.poolC false [23, 33] [58] 0 1 (by decide))
  have Z6457 := (m.poolC false [23, 34] [24] 0 0 (by decide))
  have Z6458 := (m.poolC false [23, 34] [24] 1 0 (by decide))
  have Z6459 := (m.poolC false [23, 34] [58] 0 0 (by decide))
  have Z6469 := (m.poolC false [23, 45] [24] 0 0 (by decide))
  have Z6470 := (m.poolC false [23, 45] [24] 1 0 (by decide))
  have Z6471 := (m.poolC false [23, 45] [58] 0 0 (by decide))
  have Z6473 := (m.poolC false [23, 46] [24] 0 0 (by decide))
  have Z6474 := (m.poolC false [23, 46] [24] 1 0 (by decide))
  have Z6482 := (m.poolC false [23, 53] [24] 1 0 (by decide))
  have Z6484 := (m.poolC false [23, 53] [58] 0 1 (by decide))
  have Z6485 := (m.poolC false [23, 54] [24] 0 0 (by decide))
  have Z6486 := (m.poolC false [23, 54] [24] 1 0 (by decide))
  have Z6489 := (m.poolC false [23, 63] [24] 0 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [24] 1 0 (by decide))
  have Z6491 := (m.poolC false [23, 63] [58] 0 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [58] 0 1 (by decide))
  have Z6494 := (m.poolC false [29, 33] [24] 1 0 (by decide))
  have Z6497 := (m.poolC false [29, 34] [24] 0 0 (by decide))
  have Z6509 := (m.poolC false [29, 45] [24] 0 0 (by decide))
  have Z6510 := (m.poolC false [29, 45] [24] 1 0 (by decide))
  have Z6512 := (m.poolC false [29, 45] [58] 0 1 (by decide))
  have Z6513 := (m.poolC false [29, 46] [24] 0 0 (by decide))
  have Z6514 := (m.poolC false [29, 46] [24] 1 0 (by decide))
  have Z6516 := (m.poolC false [29, 46] [58] 0 1 (by decide))
  have Z6522 := (m.poolC false [29, 53] [24] 1 0 (by decide))
  have Z6523 := (m.poolC false [29, 53] [58] 0 0 (by decide))
  have Z6524 := (m.poolC false [29, 53] [58] 0 1 (by decide))
  have Z6525 := (m.poolC false [29, 54] [24] 0 0 (by decide))
  have Z6526 := (m.poolC false [29, 54] [24] 1 0 (by decide))
  have Z6530 := (m.poolC false [29, 63] [24] 1 0 (by decide))
  have Z6532 := (m.poolC false [29, 63] [58] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [24] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [58] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 45] [24] 1 0 (by decide))
  have Z6549 := (m.poolC false [33, 46] [24] 0 0 (by decide))
  have Z6550 := (m.poolC false [33, 46] [24] 1 0 (by decide))
  have Z6551 := (m.poolC false [33, 46] [58] 0 0 (by decide))
  have Z6558 := (m.poolC false [33, 53] [24] 1 0 (by decide))
  have Z6561 := (m.poolC false [33, 54] [24] 0 0 (by decide))
  have Z6562 := (m.poolC false [33, 54] [24] 1 0 (by decide))
  have Z6564 := (m.poolC false [33, 54] [58] 0 1 (by decide))
  have Z6565 := (m.poolC false [33, 63] [24] 0 0 (by decide))
  have Z6566 := (m.poolC false [33, 63] [24] 1 0 (by decide))
  have Z6567 := (m.poolC false [33, 63] [58] 0 0 (by decide))
  have Z6568 := (m.poolC false [33, 63] [58] 0 1 (by decide))
  have Z6577 := (m.poolC false [34, 45] [24] 0 0 (by decide))
  have Z6581 := (m.poolC false [34, 46] [24] 0 0 (by decide))
  have Z6582 := (m.poolC false [34, 46] [24] 1 0 (by decide))
  have Z6590 := (m.poolC false [34, 53] [24] 1 0 (by decide))
  have Z6591 := (m.poolC false [34, 53] [58] 0 0 (by decide))
  have Z6592 := (m.poolC false [34, 53] [58] 0 1 (by decide))
  have Z6593 := (m.poolC false [34, 54] [24] 0 0 (by decide))
  have Z6596 := (m.poolC false [34, 54] [58] 0 1 (by decide))
  have Z6598 := (m.poolC false [34, 63] [24] 1 0 (by decide))
  have Z6599 := (m.poolC false [34, 63] [58] 0 0 (by decide))
  have Z6600 := (m.poolC false [34, 63] [58] 0 1 (by decide))
  have Z6654 := (m.poolC false [45, 46] [24] 1 0 (by decide))
  have Z6656 := (m.poolC false [45, 46] [58] 0 1 (by decide))
  have Z6662 := (m.poolC false [45, 53] [24] 1 0 (by decide))
  have Z6664 := (m.poolC false [45, 53] [58] 0 1 (by decide))
  have Z6665 := (m.poolC false [45, 54] [24] 0 0 (by decide))
  have Z6666 := (m.poolC false [45, 54] [24] 1 0 (by decide))
  have Z6670 := (m.poolC false [45, 63] [24] 1 0 (by decide))
  have Z6672 := (m.poolC false [45, 63] [58] 0 1 (by decide))
  have Z6678 := (m.poolC false [46, 53] [24] 1 0 (by decide))
  have Z6680 := (m.poolC false [46, 53] [58] 0 1 (by decide))
  have Z6682 := (m.poolC false [46, 54] [24] 1 0 (by decide))
  have Z6683 := (m.poolC false [46, 54] [58] 0 0 (by decide))
  have Z6684 := (m.poolC false [46, 54] [58] 0 1 (by decide))
  have Z6685 := (m.poolC false [46, 63] [24] 0 0 (by decide))
  have Z6686 := (m.poolC false [46, 63] [24] 1 0 (by decide))
  have Z6687 := (m.poolC false [46, 63] [58] 0 0 (by decide))
  have Z6688 := (m.poolC false [46, 63] [58] 0 1 (by decide))
  have Z6710 := (m.poolC false [54, 63] [24] 1 0 (by decide))
  have Z6712 := (m.poolC false [54, 63] [58] 0 1 (by decide))
  have Z6731 := (m.poolC false [3, 6, 9] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 12] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 29] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 45] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 46] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 63] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 23] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 45] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 46] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 12, 53] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 54] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 12, 63] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 45] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 46] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 29, 46] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 54] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 29, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 45] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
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
  have Z7037 := (m.poolC false [6, 9, 12] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [6, 9, 23] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [6, 9, 29] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [6, 9, 33] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [6, 9, 34] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [6, 9, 45] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [6, 9, 46] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [6, 9, 53] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [6, 9, 54] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 12, 23] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 12, 34] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 12, 45] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 12, 53] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 12, 54] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 45] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 17, 46] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 23, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 34] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 45] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 23, 46] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 23, 53] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 23, 54] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 29, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 29, 34] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 29, 45] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [6, 29, 46] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [6, 29, 53] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 29, 54] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 45] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [6, 33, 46] [] 0 0 (by decide))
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
  have Z7161 := (m.poolC false [6, 45, 54] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 45, 63] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [6, 46, 53] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 46, 54] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 46, 63] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [6, 53, 54] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [6, 53, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 54, 63] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 12, 45] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [9, 12, 46] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [9, 12, 53] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 12, 54] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 12, 63] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [9, 17, 46] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [9, 17, 54] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 23, 46] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [9, 23, 54] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [9, 29, 46] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 29, 54] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [9, 33, 46] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 33, 54] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 45] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 34, 54] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 34, 63] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 45, 46] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 45, 53] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [9, 45, 54] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 45, 63] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [9, 46, 53] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 46, 54] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [9, 46, 63] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [9, 53, 54] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 53, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [9, 54, 63] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [12, 17, 46] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [12, 17, 53] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [12, 17, 54] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 23, 29] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 23, 33] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 23, 34] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 23, 45] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 23, 46] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 23, 53] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [12, 23, 54] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 23, 63] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [12, 29, 46] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [12, 29, 53] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [12, 29, 63] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 33, 45] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 33, 46] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 33, 54] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 33, 63] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 34, 45] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [12, 34, 46] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 34, 53] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [12, 34, 54] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [12, 34, 63] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 45, 46] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 45, 53] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 45, 63] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [12, 46, 53] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 46, 54] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [12, 46, 63] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [12, 53, 54] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [12, 53, 63] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 46] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 29, 34] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 29, 46] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 29, 54] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 33, 46] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 45] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 46] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 63] [] 0 0 (by decide))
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
  have Z7633 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 29, 34] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 29, 46] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 29, 54] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 33, 46] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 33, 54] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 45] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 45, 46] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 45, 53] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 45, 54] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 45, 63] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 46, 53] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 46, 54] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 46, 63] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [29, 33, 46] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 54] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [29, 34, 46] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 53] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [29, 34, 54] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [29, 34, 63] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [29, 45, 46] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [29, 45, 53] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [29, 45, 63] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [29, 46, 53] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [29, 46, 54] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [29, 46, 63] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 53, 54] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [29, 53, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [29, 54, 63] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 45, 46] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 45, 54] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 45, 63] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 46, 53] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 46, 54] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 46, 63] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 53, 54] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 54, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 45, 46] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 45, 53] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 45, 54] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 45, 63] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 46, 53] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 46, 63] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 53, 54] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 53, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 54, 63] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [45, 46, 53] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [45, 46, 54] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [45, 46, 63] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [45, 53, 54] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [45, 53, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [45, 54, 63] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [46, 53, 54] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [46, 53, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [46, 54, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  intro h6 h8 h14 h16 h21 h38 h52 h70 h80 h85 h100 h102 h104 h108 h120
  have u6 := posOk (f:=f) (i:=6) ((cell (p:=z) (x:=5) (s:=0) (by decide) (by decide)).mpr h6)
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u14 := negOk (f:=f) (i:=14) (fun eq => h14 ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mp eq))
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u21 := posOk (f:=f) (i:=21) ((cell (p:=z) (x:=20) (s:=0) (by decide) (by decide)).mpr h21)
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := posOk (f:=f) (i:=52) ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mpr h52)
  have u70 := negOk (f:=f) (i:=70) (fun eq => h70 ((cell (p:=z) (x:=5) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u27 := Z1360
  have u91 := Z1361
  have u37 := Z1871
  have u101 := Z1872
  have u40 := (R u104 Z2011 104)
  have u44 := (R u108 Z2223 108)
  have u116 := (R u52 Z2647 52)
  have u57 := Z2912
  have u121 := Z2913
  have u5 := (R u37 (R u6 (R u1 Z201 1) 6) 37)
  have good : Claims4 f s39774 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3260,Z7132,(R u1 Z3 1)⟩,⟨Z932,(R Z4188 u14 14),Z932,Z932⟩,⟨(R u27 Z1570 27),(R (R Z5084 u14 14) u120 120),(R u27 Z1570 27),(R u27 Z1570 27)⟩,⟨(R u104 Z2469 104),Z6159,(R u104 Z2469 104),(R u104 Z2469 104)⟩⟩,⟨⟨Z141,Z3382,Z7284,Z141⟩,⟨(R u21 (R u6 Z1105 6) 21),Z4428,(R u21 (R u6 Z1105 6) 21),(R u21 (R u6 Z1105 6) 21)⟩,⟨Z1811,(R Z5376 u100 100),Z1811,Z1811⟩,⟨(R u52 Z2664 52),Z6458,(R u52 Z2664 52),(R u52 Z2664 52)⟩⟩,⟨⟨Z497,Z3641,Z7556,Z497⟩,⟨(R Z1249 u120 120),Z4598,(R Z1249 u120 120),(R Z1249 u120 120)⟩,⟨Z2137,(R Z5712 u100 100),Z2137,Z2137⟩,⟨Z2858,Z6680,Z2858,Z2858⟩⟩,⟨⟨(R u16 Z726 16),Z3883,Z7761,(R u16 Z726 16)⟩,⟨(R u91 Z1425 91),(R (R Z4761 u8 8) u14 14),(R u91 Z1425 91),(R u91 Z1425 91)⟩,⟨(R u101 Z2320 101),(R Z5871 u120 120),(R u101 Z2320 101),(R u101 Z2320 101)⟩,⟨(R u108 Z3097 108),Z6839,(R u108 Z3097 108),(R u108 Z3097 108)⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3277,Z7170,(R u65 Z25 65)⟩,⟨(R u91 Z980 91),Z4256,(R u91 Z980 91),(R u91 Z980 91)⟩,⟨(R u16 Z1620 16),(R Z5141 u14 14),(R u16 Z1620 16),(R u16 Z1620 16)⟩,⟨(R u52 Z2544 52),Z6198,(R u52 Z2544 52),(R u52 Z2544 52)⟩⟩,⟨⟨(R Z192 u100 100),Z3446,Z7342,(R Z192 u100 100)⟩,⟨(R (R Z1146 u70 70) u85 85),Z4472,(R (R Z1146 u70 70) u85 85),(R (R Z1146 u70 70) u85 85)⟩,⟨(R u101 Z1894 101),Z5411,(R u101 Z1894 101),(R u101 Z1894 101)⟩,⟨(R u37 (R u21 Z2719 21) 37),Z6497,(R u37 (R u21 Z2719 21) 37),(R u37 (R u21 Z2719 21) 37)⟩⟩,⟨⟨(R u91 Z541 91),Z3718,Z7647,(R u91 Z541 91)⟩,⟨Z1323,Z4648,Z1323,Z1323⟩,⟨(R u108 Z2159 108),(R Z5749 u120 120),(R u108 Z2159 108),(R u108 Z2159 108)⟩,⟨(R u57 Z2929 57),Z6739,(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨(R Z772 u80 80),(R (R Z4034 u8 8) u120 120),Z7835,(R Z772 u80 80)⟩,⟨(R Z1494 u85 85),(R (R Z4803 u8 8) u100 100),(R Z1494 u85 85),(R Z1494 u85 85)⟩,⟨Z2368,Z5973,Z2368,Z2368⟩,⟨(R u121 Z3150 121),Z6876,(R u121 Z3150 121),(R u121 Z3150 121)⟩⟩⟩,⟨⟨⟨(R u6 (R u1 Z41 1) 6),Z3297,Z7212,(R u6 (R u1 Z41 1) 6)⟩,⟨Z1016,Z4302,Z1016,Z1016⟩,⟨(R Z1656 u80 80),Z5214,(R Z1656 u80 80),(R Z1656 u80 80)⟩,⟨(R Z2589 u116 116),Z6254,(R Z2589 u116 116),(R Z2589 u116 116)⟩⟩,⟨⟨Z332,Z3536,Z7389,Z332⟩,⟨Z1183,Z4526,Z1183,Z1183⟩,⟨(R u37 Z1974 37),Z5487,(R u37 Z1974 37),(R u37 Z1974 37)⟩,⟨(R Z2779 u38 38),Z6546,(R Z2779 u38 38),(R Z2779 u38 38)⟩⟩,⟨⟨(R u108 Z600 108),Z3810,Z7685,(R u108 Z600 108)⟩,⟨Z1358,Z4684,Z1358,Z1358⟩,⟨Z2222,(R Z5778 u100 100),Z2222,Z2222⟩,⟨(R u57 Z2948 57),Z6765,(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨(R u21 (R u1 Z836 1) 21),Z4094,(R u21 (R u1 Z836 1) 21),(R u21 (R u1 Z836 1) 21)⟩,⟨(R Z1521 u14 14),(R Z4869 u8 8),(R Z1521 u14 14),(R Z1521 u14 14)⟩,⟨Z2401,Z6012,Z2401,Z2401⟩,⟨Z3184,Z7056,Z3184,Z3184⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3327,Z7247,(R u1 Z92 1)⟩,⟨(R u21 Z1057 21),(R Z4356 u120 120),(R u21 Z1057 21),(R u21 Z1057 21)⟩,⟨(R Z1735 u38 38),(R Z5303 u120 120),(R Z1735 u38 38),(R Z1735 u38 38)⟩,⟨(R u52 Z2648 52),Z6379,(R u52 Z2648 52),(R u52 Z2648 52)⟩⟩,⟨⟨Z429,Z3589,Z7520,Z429⟩,⟨Z1216,(R Z4566 u100 100),Z1216,Z1216⟩,⟨(R (R u104 (R (R Z2063 u100 100) u102 102) 104) u120 120),(R Z5568 u120 120),(R (R u104 (R (R Z2063 u100 100) u102 102) 104) u120 120),(R (R u104 (R (R Z2063 u100 100) u102 102) 104) u120 120)⟩,⟨Z2828,Z6591,Z2828,Z2828⟩⟩,⟨⟨Z663,Z3841,Z7724,Z663⟩,⟨(R u91 Z1392 91),(R Z4719 u120 120),(R u91 Z1392 91),(R u91 Z1392 91)⟩,⟨Z2276,(R Z5839 u120 120),Z2276,Z2276⟩,⟨(R u121 Z2980 121),Z6805,(R u121 Z2980 121),(R u121 Z2980 121)⟩⟩,⟨⟨Z909,(R Z4148 u14 14),Z909,Z909⟩,⟨Z1542,Z4951,Z1542,Z1542⟩,⟨Z2429,Z6113,Z2429,Z2429⟩,⟨Z3207,Z7108,Z3207,Z3207⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z3265,Z7139,(R u1 Z10 1)⟩,⟨Z936,Z4206,Z936,Z936⟩,⟨(R u91 Z1586 91),(R Z5091 u14 14),(R u91 Z1586 91),(R u91 Z1586 91)⟩,⟨(R u108 (R u104 Z2478 104) 108),Z6163,(R u108 (R u104 Z2478 104) 108),(R u108 (R u104 Z2478 104) 108)⟩⟩,⟨⟨(R Z163 u8 8),Z3388,Z7291,(R Z163 u8 8)⟩,⟨Z1110,Z4438,Z1110,Z1110⟩,⟨(R Z1815 u100 100),(R Z5381 u100 100),(R Z1815 u100 100),(R Z1815 u100 100)⟩,⟨(R u52 Z2668 52),Z6471,(R u52 Z2668 52),(R u52 Z2668 52)⟩⟩,⟨⟨Z504,Z3651,Z7564,Z504⟩,⟨(R Z1253 u120 120),Z4614,(R Z1253 u120 120),(R Z1253 u120 120)⟩,⟨(R Z2143 u44 44),(R Z5721 u120 120),(R Z2143 u44 44),(R Z2143 u44 44)⟩,⟨(R u52 Z2864 52),Z6685,(R u52 Z2864 52),(R u52 Z2864 52)⟩⟩,⟨⟨(R u16 Z732 16),(R (R Z3979 u8 8) u14 14),Z7768,(R u16 Z732 16)⟩,⟨(R u91 Z1429 91),(R (R Z4767 u8 8) u14 14),(R u91 Z1429 91),(R u91 Z1429 91)⟩,⟨Z2335,Z5930,Z2335,Z2335⟩,⟨(R u57 Z3110 57),Z6846,(R u57 Z3110 57),(R u57 Z3110 57)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3281,Z7178,(R u65 Z29 65)⟩,⟨Z992,Z4270,Z992,Z992⟩,⟨(R u16 Z1626 16),(R (R Z5148 u14 14) u100 100),(R u16 Z1626 16),(R u16 Z1626 16)⟩,⟨(R u52 Z2554 52),Z6213,(R u52 Z2554 52),(R u52 Z2554 52)⟩⟩,⟨⟨(R (R (R (R u6 (R Z269 u5 5) 6) u8 8) u14 14) u38 38),Z3472,Z7356,(R (R (R (R u6 (R Z269 u5 5) 6) u8 8) u14 14) u38 38)⟩,⟨(R u21 Z1150 21),Z4490,(R u21 Z1150 21),(R u21 Z1150 21)⟩,⟨(R u101 Z1898 101),Z5426,(R u101 Z1898 101),(R u101 Z1898 101)⟩,⟨(R u101 Z2738 101),Z6513,(R u101 Z2738 101),(R u101 Z2738 101)⟩⟩,⟨⟨(R u91 Z557 91),Z3743,Z7654,(R u91 Z557 91)⟩,⟨Z1331,(R Z4660 u120 120),Z1331,Z1331⟩,⟨Z2163,(R (R Z5757 u100 100) u120 120),Z2163,Z2163⟩,⟨(R u121 Z2934 121),Z6746,(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨Z776,(R Z4047 u8 8),Z7842,Z776⟩,⟨(R Z1499 u85 85),(R Z4811 u8 8),(R Z1499 u85 85),(R Z1499 u85 85)⟩,⟨(R Z2377 u102 102),Z5984,(R Z2377 u102 102),(R Z2377 u102 102)⟩,⟨Z3166,Z6883,Z3166,Z3166⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3306,Z7228,(R u1 Z45 1)⟩,⟨Z1027,Z4310,Z1027,Z1027⟩,⟨(R u37 (R u1 Z1666 1) 37),Z5224,(R u37 (R u1 Z1666 1) 37),(R u37 (R u1 Z1666 1) 37)⟩,⟨(R Z2593 u116 116),Z6274,(R Z2593 u116 116),(R Z2593 u116 116)⟩⟩,⟨⟨Z350,Z3547,Z7396,Z350⟩,⟨(R Z1195 u85 85),Z4536,(R Z1195 u85 85),(R Z1195 u85 85)⟩,⟨(R u104 (R u101 Z1988 101) 104),Z5493,(R u104 (R u101 Z1988 101) 104),(R u104 (R u101 Z1988 101) 104)⟩,⟨(R (R Z2800 u102 102) u120 120),Z6558,(R (R Z2800 u102 102) u120 120),(R (R Z2800 u102 102) u120 120)⟩⟩,⟨⟨(R u108 Z611 108),Z3817,Z7692,(R u108 Z611 108)⟩,⟨(R u91 Z1378 91),Z4692,(R u91 Z1378 91),(R u91 Z1378 91)⟩,⟨(R u108 Z2255 108),(R (R Z5783 u100 100) u120 120),(R u108 Z2255 108),(R u108 Z2255 108)⟩,⟨(R u57 Z2952 57),Z6773,(R u57 Z2952 57),(R u57 Z2952 57)⟩⟩,⟨⟨(R Z878 u85 85),(R Z4108 u120 120),(R Z878 u85 85),(R Z878 u85 85)⟩,⟨Z1527,(R (R Z4894 u8 8) u120 120),Z1527,Z1527⟩,⟨Z2405,Z6020,Z2405,Z2405⟩,⟨Z3193,Z7065,Z3193,Z3193⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3341,Z7254,(R u1 Z103 1)⟩,⟨(R u21 (R Z1067 u5 5) 21),Z4368,(R u21 (R Z1067 u5 5) 21),(R u21 (R Z1067 u5 5) 21)⟩,⟨(R (R Z1759 u100 100) u102 102),Z5321,(R (R Z1759 u100 100) u102 102),(R (R Z1759 u100 100) u102 102)⟩,⟨(R u52 Z2652 52),Z6391,(R u52 Z2652 52),(R u52 Z2652 52)⟩⟩,⟨⟨(R u65 Z450 65),Z3613,Z7526,(R u65 Z450 65)⟩,⟨(R Z1225 u8 8),(R (R Z4574 u100 100) u120 120),(R Z1225 u8 8),(R Z1225 u8 8)⟩,⟨(R u121 Z2093 121),Z5603,(R u121 Z2093 121),(R u121 Z2093 121)⟩,⟨Z2832,Z6598,Z2832,Z2832⟩⟩,⟨⟨Z669,Z3864,Z7731,Z669⟩,⟨(R u27 Z1396 27),Z4726,(R u27 Z1396 27),(R u27 Z1396 27)⟩,⟨(R u37 Z2285 37),(R Z5849 u120 120),(R u37 Z2285 37),(R u37 Z2285 37)⟩,⟨(R u57 (R u27 Z3003 27) 57),Z6823,(R u57 (R u27 Z3003 27) 57),(R u57 (R u27 Z3003 27) 57)⟩⟩,⟨⟨Z916,(R Z4164 u14 14),Z916,Z916⟩,⟨Z1546,(R Z5051 u120 120),Z1546,Z1546⟩,⟨Z2433,Z6126,Z2433,Z2433⟩,⟨Z3211,Z7115,Z3211,Z3211⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3269,Z7144,(R u1 Z17 1)⟩,⟨(R u27 Z954 27),Z4222,(R u27 Z954 27),(R u27 Z954 27)⟩,⟨(R u91 Z1596 91),(R Z5104 u14 14),(R u91 Z1596 91),(R u91 Z1596 91)⟩,⟨(R u121 Z2516 121),Z6168,(R u121 Z2516 121),(R u121 Z2516 121)⟩⟩,⟨⟨(R Z167 u8 8),Z3415,Z7318,(R Z167 u8 8)⟩,⟨(R u6 Z1115 6),Z4450,(R u6 Z1115 6),(R u6 Z1115 6)⟩,⟨(R u52 Z1828 52),(R Z5393 u120 120),(R u52 Z1828 52),(R u52 Z1828 52)⟩,⟨Z2700,Z6484,Z2700,Z2700⟩⟩,⟨⟨Z509,Z3663,Z7634,Z509⟩,⟨(R u57 (R u27 Z1269 27) 57),Z4622,(R u57 (R u27 Z1269 27) 57),(R u57 (R u27 Z1269 27) 57)⟩,⟨Z2148,(R Z5734 u120 120),Z2148,Z2148⟩,⟨(R u52 Z2872 52),Z6710,(R u52 Z2872 52),(R u52 Z2872 52)⟩⟩,⟨⟨Z761,(R Z3994 u8 8),Z7786,Z761⟩,⟨(R u21 Z1449 21),(R Z4778 u8 8),(R u21 Z1449 21),(R u21 Z1449 21)⟩,⟨(R (R Z2353 u14 14) u38 38),Z5960,(R (R Z2353 u14 14) u38 38),(R (R Z2353 u14 14) u38 38)⟩,⟨(R u121 Z3132 121),Z6853,(R u121 Z3132 121),(R u121 Z3132 121)⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3285,Z7186,(R u65 Z33 65)⟩,⟨Z1001,Z4278,Z1001,Z1001⟩,⟨Z1641,(R (R Z5154 u14 14) u100 100),Z1641,Z1641⟩,⟨Z2573,Z6226,Z2573,Z2573⟩⟩,⟨⟨Z300,Z3496,Z7364,Z300⟩,⟨Z1156,Z4504,Z1156,Z1156⟩,⟨(R u101 Z1903 101),Z5459,(R u101 Z1903 101),(R u101 Z1903 101)⟩,⟨Z2764,Z6523,Z2764,Z2764⟩⟩,⟨⟨(R u16 Z566 16),Z3749,Z7659,(R u16 Z566 16)⟩,⟨Z1350,Z4668,Z1350,Z1350⟩,⟨(R Z2191 u44 44),(R Z5769 u100 100),(R Z2191 u44 44),(R Z2191 u44 44)⟩,⟨(R u121 Z2940 121),Z6752,(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨(R u16 Z796 16),Z4054,Z7852,(R u16 Z796 16)⟩,⟨Z1504,(R (R Z4855 u8 8) u120 120),Z1504,Z1504⟩,⟨Z2382,Z5993,Z2382,Z2382⟩,⟨Z3174,Z7042,Z3174,Z3174⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3313,Z7235,(R u65 Z69 65)⟩,⟨(R Z1037 u116 116),Z4324,(R Z1037 u116 116),(R Z1037 u116 116)⟩,⟨(R u101 (R u65 Z1692 65) 101),Z5241,(R u101 (R u65 Z1692 65) 101),(R u101 (R u65 Z1692 65) 101)⟩,⟨Z2632,Z6290,Z2632,Z2632⟩⟩,⟨⟨(R u104 Z389 104),Z3566,Z7506,(R u104 Z389 104)⟩,⟨Z1199,Z4544,Z1199,Z1199⟩,⟨(R u101 Z1998 101),(R Z5503 u120 120),(R u101 Z1998 101),(R u101 Z1998 101)⟩,⟨(R (R Z2805 u102 102) u120 120),Z6565,(R (R Z2805 u102 102) u120 120),(R (R Z2805 u102 102) u120 120)⟩⟩,⟨⟨(R (R Z640 u5 5) u14 14),Z3824,Z7699,(R (R Z640 u5 5) u14 14)⟩,⟨(R u91 Z1382 91),Z4700,(R u91 Z1382 91),(R u91 Z1382 91)⟩,⟨(R u108 Z2262 108),(R Z5787 u100 100),(R u108 Z2262 108),(R u108 Z2262 108)⟩,⟨(R u57 Z2956 57),Z6778,(R u57 Z2956 57),(R u57 Z2956 57)⟩⟩,⟨⟨Z896,Z4120,Z896,Z896⟩,⟨Z1533,(R Z4902 u8 8),Z1533,Z1533⟩,⟨Z2411,Z6026,Z2411,Z2411⟩,⟨Z3198,Z7085,Z3198,Z3198⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3355,Z7260,(R u65 Z117 65)⟩,⟨(R u21 Z1097 21),Z4390,(R u21 Z1097 21),(R u21 Z1097 21)⟩,⟨(R Z1763 u102 102),(R Z5342 u100 100),(R Z1763 u102 102),(R Z1763 u102 102)⟩,⟨(R u52 Z2656 52),Z6450,(R u52 Z2656 52),(R u52 Z2656 52)⟩⟩,⟨⟨Z475,Z3617,Z7533,Z475⟩,⟨Z1230,(R Z4582 u100 100),Z1230,Z1230⟩,⟨(R u121 Z2109 121),(R Z5616 u100 100),(R u121 Z2109 121),(R u121 Z2109 121)⟩,⟨Z2849,Z6656,Z2849,Z2849⟩⟩,⟨⟨Z707,Z3874,Z7738,Z707⟩,⟨(R u27 Z1400 27),(R (R Z4733 u8 8) u14 14),(R u27 Z1400 27),(R u27 Z1400 27)⟩,⟨(R u37 Z2296 37),Z5854,(R u37 Z2296 37),(R u37 Z2296 37)⟩,⟨(R u121 (R u91 Z3029 91) 121),Z6828,(R u121 (R u91 Z3029 91) 121),(R u121 (R u91 Z3029 91) 121)⟩⟩,⟨⟨Z922,(R (R Z4174 u14 14) u120 120),Z922,Z922⟩,⟨Z1550,(R Z5066 u14 14),Z1550,Z1550⟩,⟨(R u16 Z2439 16),Z6134,(R u16 Z2439 16),(R u16 Z2439 16)⟩,⟨Z3234,Z7119,Z3234,Z3234⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3273,Z7162,(R u65 Z21 65)⟩,⟨(R u91 Z971 91),(R Z4238 u120 120),(R u91 Z971 91),(R u91 Z971 91)⟩,⟨Z1606,(R (R Z5117 u14 14) u100 100),Z1606,Z1606⟩,⟨(R u121 Z2529 121),Z6188,(R u121 Z2529 121),(R u121 Z2529 121)⟩⟩,⟨⟨Z188,Z3433,Z7337,Z188⟩,⟨Z1139,Z4464,Z1139,Z1139⟩,⟨(R u37 Z1880 37),(R Z5404 u120 120),(R u37 Z1880 37),(R u37 Z1880 37)⟩,⟨(R u37 (R u21 Z2710 21) 37),Z6490,(R u37 (R u21 Z2710 21) 37),(R u37 (R u21 Z2710 21) 37)⟩⟩,⟨⟨(R u27 Z520 27),Z3707,Z7641,(R u27 Z520 27)⟩,⟨(R u121 (R u91 Z1295 91) 121),(R Z4636 u120 120),(R u121 (R u91 Z1295 91) 121),(R u121 (R u91 Z1295 91) 121)⟩,⟨(R u108 Z2155 108),(R Z5739 u120 120),(R u108 Z2155 108),(R u108 Z2155 108)⟩,⟨(R u57 Z2915 57),Z6734,(R u57 Z2915 57),(R u57 Z2915 57)⟩⟩,⟨⟨Z766,(R Z4020 u8 8),Z7794,Z766⟩,⟨(R u21 Z1467 21),(R Z4788 u8 8),(R u21 Z1467 21),(R u21 Z1467 21)⟩,⟨Z2359,Z5965,Z2359,Z2359⟩,⟨(R u121 Z3142 121),Z6871,(R u121 Z3142 121),(R u121 Z3142 121)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3291,Z7205,(R u1 Z37 1)⟩,⟨(R u52 Z1007 52),Z4292,(R u52 Z1007 52),(R u52 Z1007 52)⟩,⟨Z1650,(R (R Z5179 u14 14) u120 120),Z1650,Z1650⟩,⟨Z2585,Z6237,Z2585,Z2585⟩⟩,⟨⟨(R (R Z322 u5 5) u8 8),Z3519,Z7369,(R (R Z322 u5 5) u8 8)⟩,⟨Z1173,Z4518,Z1173,Z1173⟩,⟨(R u37 Z1970 37),(R Z5468 u100 100),(R u37 Z1970 37),(R u37 Z1970 37)⟩,⟨(R Z2774 u38 38),Z6530,(R Z2774 u38 38),(R Z2774 u38 38)⟩⟩,⟨⟨(R u16 Z582 16),Z3756,Z7677,(R u16 Z582 16)⟩,⟨Z1354,Z4676,Z1354,Z1354⟩,⟨(R u108 Z2198 108),(R Z5773 u100 100),(R u108 Z2198 108),(R u108 Z2198 108)⟩,⟨(R u121 Z2944 121),Z6759,(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨(R u16 (R Z802 u8 8) 16),Z4080,(R u16 (R Z802 u8 8) 16),(R u16 (R Z802 u8 8) 16)⟩,⟨Z1511,(R (R Z4863 u8 8) u100 100),Z1511,Z1511⟩,⟨Z2392,Z6006,Z2392,Z2392⟩,⟨Z3180,Z7048,Z3180,Z3180⟩⟩⟩,⟨⟨⟨Z88,Z3317,Z7242,Z88⟩,⟨(R Z1041 u116 116),Z4346,(R Z1041 u116 116),(R Z1041 u116 116)⟩,⟨Z1712,(R Z5274 u100 100),Z1712,Z1712⟩,⟨(R Z2642 u116 116),Z6357,(R Z2642 u116 116),(R Z2642 u116 116)⟩⟩,⟨⟨(R u1 Z408 1),Z3574,Z7511,(R u1 Z408 1)⟩,⟨Z1208,(R Z4554 u100 100),Z1208,Z1208⟩,⟨(R (R u104 (R (R Z2058 u100 100) u102 102) 104) u120 120),(R Z5532 u100 100),(R (R u104 (R (R Z2058 u100 100) u102 102) 104) u120 120),(R (R u104 (R (R Z2058 u100 100) u102 102) 104) u120 120)⟩,⟨Z2815,Z6577,Z2815,Z2815⟩⟩,⟨⟨Z647,Z3833,Z7704,Z647⟩,⟨(R u91 Z1387 91),(R Z4712 u120 120),(R u91 Z1387 91),(R u91 Z1387 91)⟩,⟨(R u108 (R Z2271 u100 100) 108),(R Z5813 u120 120),(R u108 (R Z2271 u100 100) 108),(R u108 (R Z2271 u100 100) 108)⟩,⟨(R u121 Z2976 121),Z6800,(R u121 Z2976 121),(R u121 Z2976 121)⟩⟩,⟨⟨Z905,(R Z4130 u14 14),Z905,Z905⟩,⟨Z1538,(R (R Z4911 u14 14) u100 100),Z1538,Z1538⟩,⟨Z2418,Z6102,Z2418,Z2418⟩,⟨Z3202,Z7092,Z3202,Z3202⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3375,Z7278,(R u65 Z127 65)⟩,⟨(R u21 (R u6 Z1101 6) 21),Z4412,(R u21 (R u6 Z1101 6) 21),(R u21 (R u6 Z1101 6) 21)⟩,⟨Z1787,Z5368,Z1787,Z1787⟩,⟨(R u52 Z2660 52),Z6454,(R u52 Z2660 52),(R u52 Z2660 52)⟩⟩,⟨⟨(R Z485 u14 14),Z3633,Z7538,(R Z485 u14 14)⟩,⟨Z1238,(R Z4588 u100 100),Z1238,Z1238⟩,⟨Z2126,Z5656,Z2126,Z2126⟩,⟨(R Z2854 u120 120),Z6666,(R Z2854 u120 120),(R Z2854 u120 120)⟩⟩,⟨⟨(R (R Z721 u70 70) u80 80),Z3879,Z7756,(R (R Z721 u70 70) u80 80)⟩,⟨(R u91 Z1421 91),(R (R Z4753 u8 8) u14 14),(R u91 Z1421 91),(R u91 Z1421 91)⟩,⟨(R u101 Z2311 101),(R Z5863 u120 120),(R u101 Z2311 101),(R u101 Z2311 101)⟩,⟨Z3052,Z6834,Z3052,Z3052⟩⟩,⟨⟨Z927,(R Z4180 u14 14),Z927,Z927⟩,⟨(R u27 Z1558 27),(R Z5074 u14 14),(R u27 Z1558 27),(R u27 Z1558 27)⟩,⟨(R u104 Z2463 104),Z6150,(R u104 Z2463 104),(R u104 Z2463 104)⟩,⟨Z3246,Z7126,Z3246,Z3246⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3262,Z7134,(R u1 Z5 1)⟩,⟨Z933,Z4190,Z933,Z933⟩,⟨(R u91 Z1580 91),(R Z5085 u14 14),(R u91 Z1580 91),(R u91 Z1580 91)⟩,⟨(R u108 (R u104 Z2472 104) 108),Z6160,(R u108 (R u104 Z2472 104) 108),(R u108 (R u104 Z2472 104) 108)⟩⟩,⟨⟨Z151,Z3384,Z7285,Z151⟩,⟨(R u6 Z1107 6),(R Z4430 u100 100),(R u6 Z1107 6),(R u6 Z1107 6)⟩,⟨(R Z1812 u100 100),(R Z5377 u100 100),(R Z1812 u100 100),(R Z1812 u100 100)⟩,⟨(R u52 Z2665 52),Z6459,(R u52 Z2665 52),(R u52 Z2665 52)⟩⟩,⟨⟨Z499,Z3642,Z7558,Z499⟩,⟨(R Z1250 u120 120),(R Z4606 u120 120),(R Z1250 u120 120),(R Z1250 u120 120)⟩,⟨(R Z2138 u44 44),(R (R Z5713 u100 100) u120 120),(R Z2138 u44 44),(R Z2138 u44 44)⟩,⟨(R u52 Z2860 52),Z6682,(R u52 Z2860 52),(R u52 Z2860 52)⟩⟩,⟨⟨(R u16 Z728 16),Z3891,Z7762,(R u16 Z728 16)⟩,⟨(R u91 Z1426 91),(R (R Z4763 u8 8) u14 14),(R u91 Z1426 91),(R u91 Z1426 91)⟩,⟨(R u101 Z2322 101),Z5872,(R u101 Z2322 101),(R u101 Z2322 101)⟩,⟨(R Z3100 u116 116),Z6842,(R Z3100 u116 116),(R Z3100 u116 116)⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3278,Z7171,(R u65 Z26 65)⟩,⟨(R u91 Z982 91),Z4260,(R u91 Z982 91),(R u91 Z982 91)⟩,⟨Z1621,(R (R Z5144 u14 14) u120 120),Z1621,Z1621⟩,⟨(R u52 Z2545 52),Z6209,(R u52 Z2545 52),(R u52 Z2545 52)⟩⟩,⟨⟨(R Z193 u100 100),Z3447,Z7348,(R Z193 u100 100)⟩,⟨(R Z1147 u70 70),(R Z4474 u100 100),(R Z1147 u70 70),(R Z1147 u70 70)⟩,⟨(R u101 Z1895 101),(R Z5412 u120 120),(R u101 Z1895 101),(R u101 Z1895 101)⟩,⟨(R u101 Z2729 101),Z6509,(R u101 Z2729 101),(R u101 Z2729 101)⟩⟩,⟨⟨(R u91 Z544 91),Z3722,Z7649,(R u91 Z544 91)⟩,⟨Z1324,Z4650,Z1324,Z1324⟩,⟨Z2160,Z5750,Z2160,Z2160⟩,⟨(R u121 Z2931 121),Z6742,(R u121 Z2931 121),(R u121 Z2931 121)⟩⟩,⟨⟨(R Z773 u80 80),(R (R Z4036 u8 8) u120 120),Z7836,(R Z773 u80 80)⟩,⟨(R Z1495 u85 85),(R Z4806 u8 8),(R Z1495 u85 85),(R Z1495 u85 85)⟩,⟨Z2371,Z5974,Z2371,Z2371⟩,⟨Z3155,Z6877,Z3155,Z3155⟩⟩⟩,⟨⟨⟨(R u6 (R u1 Z42 1) 6),Z3300,Z7213,(R u6 (R u1 Z42 1) 6)⟩,⟨Z1018,Z4304,Z1018,Z1018⟩,⟨(R Z1657 u80 80),Z5216,(R Z1657 u80 80),(R Z1657 u80 80)⟩,⟨(R Z2590 u116 116),Z6257,(R Z2590 u116 116),(R Z2590 u116 116)⟩⟩,⟨⟨Z334,Z3538,Z7390,Z334⟩,⟨Z1184,Z4528,Z1184,Z1184⟩,⟨(R u104 (R u101 Z1985 101) 104),Z5488,(R u104 (R u101 Z1985 101) 104),(R u104 (R u101 Z1985 101) 104)⟩,⟨Z2784,Z6549,Z2784,Z2784⟩⟩,⟨⟨Z605,Z3813,Z7686,Z605⟩,⟨(R u27 Z1367 27),Z4686,(R u27 Z1367 27),(R u27 Z1367 27)⟩,⟨(R u108 Z2250 108),(R (R Z5779 u100 100) u120 120),(R u108 Z2250 108),(R u108 Z2250 108)⟩,⟨(R u57 Z2949 57),Z6767,(R u57 Z2949 57),(R u57 Z2949 57)⟩⟩,⟨⟨(R u1 Z840 1),Z4098,(R u1 Z840 1),(R u1 Z840 1)⟩,⟨(R Z1524 u14 14),(R Z4883 u8 8),(R Z1524 u14 14),(R Z1524 u14 14)⟩,⟨Z2402,Z6017,Z2402,Z2402⟩,⟨Z3187,Z7058,Z3187,Z3187⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3331,Z7248,(R u1 Z99 1)⟩,⟨(R u21 (R Z1063 u5 5) 21),Z4360,(R u21 (R Z1063 u5 5) 21),(R u21 (R Z1063 u5 5) 21)⟩,⟨Z1736,(R Z5309 u120 120),Z1736,Z1736⟩,⟨(R u52 Z2649 52),Z6381,(R u52 Z2649 52),(R u52 Z2649 52)⟩⟩,⟨⟨(R u65 Z434 65),Z3591,Z7521,(R u65 Z434 65)⟩,⟨Z1219,(R Z4568 u100 100),Z1219,Z1219⟩,⟨Z2064,(R Z5577 u120 120),Z2064,Z2064⟩,⟨Z2829,Z6592,Z2829,Z2829⟩⟩,⟨⟨Z665,Z3854,Z7725,Z665⟩,⟨(R u91 Z1393 91),(R Z4720 u120 120),(R u91 Z1393 91),(R u91 Z1393 91)⟩,⟨(R u37 Z2278 37),(R Z5843 u120 120),(R u37 Z2278 37),(R u37 Z2278 37)⟩,⟨(R u121 Z2981 121),Z6818,(R u121 Z2981 121),(R u121 Z2981 121)⟩⟩,⟨⟨Z910,(R Z4156 u14 14),Z910,Z910⟩,⟨Z1543,(R Z5008 u120 120),Z1543,Z1543⟩,⟨Z2430,Z6121,Z2430,Z2430⟩,⟨Z3208,Z7109,Z3208,Z3208⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3266,Z7140,(R u1 Z11 1)⟩,⟨(R u27 Z941 27),Z4210,(R u27 Z941 27),(R u27 Z941 27)⟩,⟨(R u91 Z1590 91),(R (R Z5092 u14 14) u100 100),(R u91 Z1590 91),(R u91 Z1590 91)⟩,⟨Z2488,Z6164,Z2488,Z2488⟩⟩,⟨⟨(R Z164 u8 8),Z3390,Z7292,(R Z164 u8 8)⟩,⟨(R u6 Z1111 6),Z4442,(R u6 Z1111 6),(R u6 Z1111 6)⟩,⟨Z1817,Z5385,Z1817,Z1817⟩,⟨(R u52 Z2669 52),Z6473,(R u52 Z2669 52),(R u52 Z2669 52)⟩⟩,⟨⟨Z506,Z3652,Z7565,Z506⟩,⟨Z1254,Z4616,Z1254,Z1254⟩,⟨(R u108 Z2144 108),Z5723,(R u108 Z2144 108),(R u108 Z2144 108)⟩,⟨(R u52 Z2866 52),Z6686,(R u52 Z2866 52),(R u52 Z2866 52)⟩⟩,⟨⟨(R u16 Z733 16),(R (R Z3980 u8 8) u14 14),Z7782,(R u16 Z733 16)⟩,⟨(R u91 Z1430 91),(R Z4773 u8 8),(R u91 Z1430 91),(R u91 Z1430 91)⟩,⟨Z2341,Z5946,Z2341,Z2341⟩,⟨(R u57 Z3112 57),Z6847,(R u57 Z3112 57),(R u57 Z3112 57)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3282,Z7182,(R u65 Z30 65)⟩,⟨Z995,Z4272,Z995,Z995⟩,⟨Z1628,(R (R Z5150 u14 14) u100 100),Z1628,Z1628⟩,⟨(R u52 Z2555 52),Z6214,(R u52 Z2555 52),(R u52 Z2555 52)⟩⟩,⟨⟨(R (R (R u6 (R Z270 u5 5) 6) u8 8) u38 38),Z3488,Z7357,(R (R (R u6 (R Z270 u5 5) 6) u8 8) u38 38)⟩,⟨(R u21 Z1151 21),Z4496,(R u21 Z1151 21),(R u21 Z1151 21)⟩,⟨(R u101 Z1899 101),(R Z5427 u120 120),(R u101 Z1899 101),(R u101 Z1899 101)⟩,⟨(R u101 Z2740 101),Z6514,(R u101 Z2740 101),(R u101 Z2740 101)⟩⟩,⟨⟨(R u91 Z558 91),Z3745,Z7655,(R u91 Z558 91)⟩,⟨Z1344,Z4662,Z1344,Z1344⟩,⟨Z2168,(R Z5760 u100 100),Z2168,Z2168⟩,⟨(R u121 Z2936 121),Z6747,(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩,⟨⟨(R u16 Z783 16),(R Z4048 u8 8),Z7846,(R u16 Z783 16)⟩,⟨Z1500,(R (R Z4834 u8 8) u120 120),Z1500,Z1500⟩,⟨(R Z2379 u102 102),Z5985,(R Z2379 u102 102),(R Z2379 u102 102)⟩,⟨Z3170,Z7037,Z3170,Z3170⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3309,Z7229,(R u65 Z63 65)⟩,⟨Z1029,Z4312,Z1029,Z1029⟩,⟨(R u37 (R u1 Z1672 1) 37),Z5230,(R u37 (R u1 Z1672 1) 37),(R u37 (R u1 Z1672 1) 37)⟩,⟨Z2594,Z6285,Z2594,Z2594⟩⟩,⟨⟨Z352,Z3550,Z7501,Z352⟩,⟨(R Z1196 u85 85),(R Z4538 u120 120),(R Z1196 u85 85),(R Z1196 u85 85)⟩,⟨(R u101 Z1995 101),Z5494,(R u101 Z1995 101),(R u101 Z1995 101)⟩,⟨(R (R Z2802 u102 102) u120 120),Z6561,(R (R Z2802 u102 102) u120 120),(R (R Z2802 u102 102) u120 120)⟩⟩,⟨⟨(R Z612 u80 80),Z3820,Z7694,(R Z612 u80 80)⟩,⟨(R u91 Z1379 91),(R Z4694 u120 120),(R u91 Z1379 91),(R u91 Z1379 91)⟩,⟨(R u108 Z2256 108),(R (R Z5784 u100 100) u120 120),(R u108 Z2256 108),(R u108 Z2256 108)⟩,⟨(R u57 Z2953 57),Z6774,(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨Z883,Z4110,Z883,Z883⟩,⟨Z1528,(R Z4897 u8 8),Z1528,Z1528⟩,⟨Z2406,Z6021,Z2406,Z2406⟩,⟨Z3194,Z7066,Z3194,Z3194⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3351,Z7255,(R u1 Z104 1)⟩,⟨(R u21 (R Z1068 u5 5) 21),Z4380,(R u21 (R Z1068 u5 5) 21),(R u21 (R Z1068 u5 5) 21)⟩,⟨(R (R Z1760 u100 100) u102 102),Z5322,(R (R Z1760 u100 100) u102 102),(R (R Z1760 u100 100) u102 102)⟩,⟨(R u52 Z2653 52),Z6393,(R u52 Z2653 52),(R u52 Z2653 52)⟩⟩,⟨⟨Z455,Z3614,Z7528,Z455⟩,⟨(R Z1226 u8 8),(R (R Z4576 u100 100) u120 120),(R Z1226 u8 8),(R Z1226 u8 8)⟩,⟨(R u121 Z2096 121),(R Z5604 u120 120),(R u121 Z2096 121),(R u121 Z2096 121)⟩,⟨Z2843,Z6599,Z2843,Z2843⟩⟩,⟨⟨Z670,Z3866,Z7732,Z670⟩,⟨(R u27 Z1397 27),Z4728,(R u27 Z1397 27),(R u27 Z1397 27)⟩,⟨(R u37 Z2290 37),Z5850,(R u37 Z2290 37),(R u37 Z2290 37)⟩,⟨(R u57 (R u27 Z3012 27) 57),Z6824,(R u57 (R u27 Z3012 27) 57),(R u57 (R u27 Z3012 27) 57)⟩⟩,⟨⟨Z918,(R Z4166 u14 14),Z918,Z918⟩,⟨Z1547,(R Z5061 u14 14),Z1547,Z1547⟩,⟨Z2434,Z6130,Z2434,Z2434⟩,⟨Z3219,Z7116,Z3219,Z3219⟩⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3270,Z7158,(R (R u1 Z18 1) u5 5)⟩,⟨(R u91 Z964 91),Z4226,(R u91 Z964 91),(R u91 Z964 91)⟩,⟨(R u91 Z1597 91),(R (R Z5111 u14 14) u120 120),(R u91 Z1597 91),(R u91 Z1597 91)⟩,⟨(R u121 Z2519 121),Z6177,(R u121 Z2519 121),(R u121 Z2519 121)⟩⟩,⟨⟨Z173,Z3417,Z7332,Z173⟩,⟨Z1132,(R Z4454 u120 120),Z1132,Z1132⟩,⟨(R u52 Z1834 52),Z5398,(R u52 Z1834 52),(R u52 Z1834 52)⟩,⟨(R u37 Z2703 37),Z6485,(R u37 Z2703 37),(R u37 Z2703 37)⟩⟩,⟨⟨Z510,Z3665,Z7637,Z510⟩,⟨(R u57 (R u27 Z1270 27) 57),Z4626,(R u57 (R u27 Z1270 27) 57),(R u57 (R u27 Z1270 27) 57)⟩,⟨Z2150,Z5735,Z2150,Z2150⟩,⟨Z2874,Z6712,Z2874,Z2874⟩⟩,⟨⟨Z763,(R Z4002 u8 8),Z7788,Z763⟩,⟨(R u21 Z1455 21),(R Z4779 u8 8),(R u21 Z1455 21),(R u21 Z1455 21)⟩,⟨(R (R Z2354 u14 14) u38 38),Z5961,(R (R Z2354 u14 14) u38 38),(R (R Z2354 u14 14) u38 38)⟩,⟨(R u121 Z3136 121),Z6854,(R u121 Z3136 121),(R u121 Z3136 121)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3288,Z7187,(R u65 Z34 65)⟩,⟨(R u52 Z1002 52),Z4282,(R u52 Z1002 52),(R u52 Z1002 52)⟩,⟨Z1643,(R (R Z5156 u14 14) u100 100),Z1643,Z1643⟩,⟨Z2574,Z6227,Z2574,Z2574⟩⟩,⟨⟨Z317,Z3508,Z7365,Z317⟩,⟨Z1157,Z4506,Z1157,Z1157⟩,⟨(R (R u101 Z1904 101) u102 102),(R Z5460 u120 120),(R (R u101 Z1904 101) u102 102),(R (R u101 Z1904 101) u102 102)⟩,⟨Z2766,Z6524,Z2766,Z2766⟩⟩,⟨⟨(R u16 Z570 16),Z3750,Z7673,(R u16 Z570 16)⟩,⟨Z1351,Z4670,Z1351,Z1351⟩,⟨(R Z2193 u44 44),(R (R Z5770 u100 100) u120 120),(R Z2193 u44 44),(R Z2193 u44 44)⟩,⟨(R u121 Z2941 121),Z6754,(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩,⟨⟨(R u16 (R (R Z798 u8 8) u14 14) 16),Z4062,(R u16 (R (R Z798 u8 8) u14 14) 16),(R u16 (R (R Z798 u8 8) u14 14) 16)⟩,⟨Z1505,(R Z4856 u8 8),Z1505,Z1505⟩,⟨Z2385,Z5994,Z2385,Z2385⟩,⟨Z3175,Z7043,Z3175,Z3175⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z3314 u120 120),Z7236,(R u65 Z70 65)⟩,⟨(R Z1038 u116 116),Z4328,(R Z1038 u116 116),(R Z1038 u116 116)⟩,⟨(R u101 (R u65 Z1698 65) 101),Z5251,(R u101 (R u65 Z1698 65) 101),(R u101 (R u65 Z1698 65) 101)⟩,⟨Z2633,Z6292,Z2633,Z2633⟩⟩,⟨⟨(R u104 Z398 104),Z3569,Z7507,(R u104 Z398 104)⟩,⟨(R Z1200 u85 85),Z4546,(R Z1200 u85 85),(R Z1200 u85 85)⟩,⟨(R u101 Z1999 101),(R Z5504 u120 120),(R u101 Z1999 101),(R u101 Z1999 101)⟩,⟨Z2806,Z6566,Z2806,Z2806⟩⟩,⟨⟨(R (R Z642 u5 5) u14 14),Z3825,Z7700,(R (R Z642 u5 5) u14 14)⟩,⟨(R u91 Z1383 91),Z4704,(R u91 Z1383 91),(R u91 Z1383 91)⟩,⟨(R u108 Z2265 108),(R Z5788 u100 100),(R u108 Z2265 108),(R u108 Z2265 108)⟩,⟨(R u121 Z2973 121),Z6794,(R u121 Z2973 121),(R u121 Z2973 121)⟩⟩,⟨⟨Z898,(R Z4122 u14 14),Z898,Z898⟩,⟨Z1534,(R Z4904 u14 14),Z1534,Z1534⟩,⟨Z2412,Z6027,Z2412,Z2412⟩,⟨Z3199,Z7086,Z3199,Z3199⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3359,Z7262,(R u65 Z118 65)⟩,⟨(R u21 (R u6 Z1098 6) 21),Z4398,(R u21 (R u6 Z1098 6) 21),(R u21 (R u6 Z1098 6) 21)⟩,⟨Z1765,Z5347,Z1765,Z1765⟩,⟨(R u52 Z2657 52),Z6451,(R u52 Z2657 52),(R u52 Z2657 52)⟩⟩,⟨⟨(R Z480 u14 14),Z3619,Z7534,(R Z480 u14 14)⟩,⟨Z1232,(R Z4584 u100 100),Z1232,Z1232⟩,⟨Z2112,Z5636,Z2112,Z2112⟩,⟨Z2850,Z6662,Z2850,Z2850⟩⟩,⟨⟨Z716,Z3875,Z7739,Z716⟩,⟨(R u27 Z1401 27),(R Z4735 u8 8),(R u27 Z1401 27),(R u27 Z1401 27)⟩,⟨(R u101 Z2304 101),(R Z5857 u120 120),(R u101 Z2304 101),(R u101 Z2304 101)⟩,⟨(R u121 (R u91 Z3038 91) 121),Z6829,(R u121 (R u91 Z3038 91) 121),(R u121 (R u91 Z3038 91) 121)⟩⟩,⟨⟨Z924,(R (R Z4175 u14 14) u120 120),Z924,Z924⟩,⟨Z1551,(R Z5067 u14 14),Z1551,Z1551⟩,⟨(R u16 Z2445 16),Z6145,(R u16 Z2445 16),(R u16 Z2445 16)⟩,⟨Z3236,Z7122,Z3236,Z3236⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3274,Z7164,(R u65 Z22 65)⟩,⟨(R u91 Z973 91),Z4242,(R u91 Z973 91),(R u91 Z973 91)⟩,⟨(R u16 Z1609 16),(R Z5127 u14 14),(R u16 Z1609 16),(R u16 Z1609 16)⟩,⟨Z2537,Z6189,Z2537,Z2537⟩⟩,⟨⟨(R Z189 u100 100),Z3437,Z7338,(R Z189 u100 100)⟩,⟨(R (R Z1142 u70 70) u85 85),Z4466,(R (R Z1142 u70 70) u85 85),(R (R Z1142 u70 70) u85 85)⟩,⟨(R u37 Z1882 37),Z5405,(R u37 Z1882 37),(R u37 Z1882 37)⟩,⟨(R u37 Z2712 37),Z6491,(R u37 Z2712 37),(R u37 Z2712 37)⟩⟩,⟨⟨(R u27 Z522 27),Z3708,Z7642,(R u27 Z522 27)⟩,⟨(R u121 (R u91 Z1296 91) 121),Z4642,(R u121 (R u91 Z1296 91) 121),(R u121 (R u91 Z1296 91) 121)⟩,⟨(R u108 Z2156 108),(R Z5743 u120 120),(R u108 Z2156 108),(R u108 Z2156 108)⟩,⟨(R u57 Z2918 57),Z6736,(R u57 Z2918 57),(R u57 Z2918 57)⟩⟩,⟨⟨Z768,(R Z4022 u8 8),Z7795,Z768⟩,⟨Z1470,(R (R Z4789 u8 8) u100 100),Z1470,Z1470⟩,⟨Z2361,Z5966,Z2361,Z2361⟩,⟨(R u121 Z3143 121),Z6872,(R u121 Z3143 121),(R u121 Z3143 121)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3293,Z7206,(R u1 Z38 1)⟩,⟨(R u52 Z1008 52),Z4296,(R u52 Z1008 52),(R u52 Z1008 52)⟩,⟨(R Z1653 u80 80),(R (R Z5187 u14 14) u120 120),(R Z1653 u80 80),(R Z1653 u80 80)⟩,⟨Z2586,Z6245,Z2586,Z2586⟩⟩,⟨⟨(R (R Z323 u5 5) u8 8),Z3521,Z7383,(R (R Z323 u5 5) u8 8)⟩,⟨Z1180,Z4520,Z1180,Z1180⟩,⟨(R u37 Z1971 37),(R (R Z5469 u100 100) u120 120),(R u37 Z1971 37),(R u37 Z1971 37)⟩,⟨(R Z2776 u38 38),Z6532,(R Z2776 u38 38),(R Z2776 u38 38)⟩⟩,⟨⟨(R Z589 u44 44),Z3757,Z7679,(R Z589 u44 44)⟩,⟨Z1355,(R Z4678 u120 120),Z1355,Z1355⟩,⟨(R u108 Z2201 108),(R Z5774 u100 100),(R u108 Z2201 108),(R u108 Z2201 108)⟩,⟨(R u121 Z2945 121),Z6761,(R u121 Z2945 121),(R u121 Z2945 121)⟩⟩,⟨⟨(R u16 (R (R Z803 u8 8) u14 14) 16),(R Z4082 u100 100),(R u16 (R (R Z803 u8 8) u14 14) 16),(R u16 (R (R Z803 u8 8) u14 14) 16)⟩,⟨Z1513,(R (R (R Z4864 u8 8) u100 100) u120 120),Z1513,Z1513⟩,⟨Z2394,Z6008,Z2394,Z2394⟩,⟨Z3181,Z7050,Z3181,Z3181⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3321,Z7243,(R u1 Z89 1)⟩,⟨(R u21 Z1044 21),Z4348,(R u21 Z1044 21),(R u21 Z1044 21)⟩,⟨Z1726,(R Z5276 u100 100),Z1726,Z1726⟩,⟨(R Z2644 u116 116),Z6365,(R Z2644 u116 116),(R Z2644 u116 116)⟩⟩,⟨⟨(R u1 Z411 1),Z3575,Z7513,(R u1 Z411 1)⟩,⟨Z1210,(R Z4558 u100 100),Z1210,Z1210⟩,⟨(R u104 (R (R Z2059 u100 100) u102 102) 104),Z5533,(R u104 (R (R Z2059 u100 100) u102 102) 104),(R u104 (R (R Z2059 u100 100) u102 102) 104)⟩,⟨Z2821,Z6581,Z2821,Z2821⟩⟩,⟨⟨Z648,Z3835,Z7718,Z648⟩,⟨(R u91 Z1388 91),(R Z4714 u120 120),(R u91 Z1388 91),(R u91 Z1388 91)⟩,⟨(R u108 (R Z2273 u100 100) 108),Z5816,(R u108 (R Z2273 u100 100) 108),(R u108 (R Z2273 u100 100) 108)⟩,⟨(R u121 Z2977 121),Z6801,(R u121 Z2977 121),(R u121 Z2977 121)⟩⟩,⟨⟨Z906,(R Z4140 u14 14),Z906,Z906⟩,⟨Z1539,(R Z4914 u14 14),Z1539,Z1539⟩,⟨Z2420,Z6104,Z2420,Z2420⟩,⟨Z3203,Z7093,Z3203,Z3203⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3376,Z7280,(R u65 Z129 65)⟩,⟨(R u21 Z1102 21),Z4414,(R u21 Z1102 21),(R u21 Z1102 21)⟩,⟨Z1788,(R Z5369 u120 120),Z1788,Z1788⟩,⟨(R u52 Z2661 52),Z6455,(R u52 Z2661 52),(R u52 Z2661 52)⟩⟩,⟨⟨Z488,Z3635,Z7552,Z488⟩,⟨Z1239,Z4590,Z1239,Z1239⟩,⟨Z2134,(R Z5671 u100 100),Z2134,Z2134⟩,⟨(R Z2855 u120 120),Z6670,(R Z2855 u120 120),(R Z2855 u120 120)⟩⟩,⟨⟨(R Z722 u70 70),Z3880,Z7757,(R Z722 u70 70)⟩,⟨(R u91 Z1422 91),(R (R Z4757 u8 8) u14 14),(R u91 Z1422 91),(R u91 Z1422 91)⟩,⟨(R u101 Z2313 101),(R Z5865 u120 120),(R u101 Z2313 101),(R u101 Z2313 101)⟩,⟨(R Z3075 u44 44),Z6836,(R Z3075 u44 44),(R Z3075 u44 44)⟩⟩,⟨⟨Z929,(R Z4182 u14 14),Z929,Z929⟩,⟨(R u27 Z1559 27),(R Z5077 u14 14),(R u27 Z1559 27),(R u27 Z1559 27)⟩,⟨Z2464,Z6152,Z2464,Z2464⟩,⟨Z3257,Z7127,Z3257,Z3257⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3263,Z7135,(R u1 Z6 1)⟩,⟨Z934,Z4198,Z934,Z934⟩,⟨(R u91 Z1584 91),(R Z5089 u14 14),(R u91 Z1584 91),(R u91 Z1584 91)⟩,⟨(R u108 Z2473 108),Z6161,(R u108 Z2473 108),(R u108 Z2473 108)⟩⟩,⟨⟨Z161,Z3385,Z7286,Z161⟩,⟨Z1108,Z4434,Z1108,Z1108⟩,⟨(R Z1813 u100 100),(R (R Z5378 u100 100) u120 120),(R Z1813 u100 100),(R Z1813 u100 100)⟩,⟨(R u52 Z2666 52),Z6469,(R u52 Z2666 52),(R u52 Z2666 52)⟩⟩,⟨⟨Z501,Z3644,Z7559,Z501⟩,⟨(R Z1251 u120 120),(R Z4608 u120 120),(R Z1251 u120 120),(R Z1251 u120 120)⟩,⟨(R Z2140 u44 44),(R Z5714 u100 100),(R Z2140 u44 44),(R Z2140 u44 44)⟩,⟨Z2861,Z6683,Z2861,Z2861⟩⟩,⟨⟨(R u16 Z729 16),Z3951,Z7766,(R u16 Z729 16)⟩,⟨(R u91 Z1427 91),(R (R (R Z4764 u8 8) u14 14) u120 120),(R u91 Z1427 91),(R u91 Z1427 91)⟩,⟨Z2325,Z5906,Z2325,Z2325⟩,⟨Z3105,Z6843,Z3105,Z3105⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3279,Z7172,(R u65 Z27 65)⟩,⟨Z985,Z4262,Z985,Z985⟩,⟨(R u16 Z1622 16),(R Z5145 u14 14),(R u16 Z1622 16),(R u16 Z1622 16)⟩,⟨(R u52 Z2552 52),Z6210,(R u52 Z2552 52),(R u52 Z2552 52)⟩⟩,⟨⟨(R u101 (R u65 Z233 65) 101),Z3469,Z7350,(R u101 (R u65 Z233 65) 101)⟩,⟨Z1148,Z4480,Z1148,Z1148⟩,⟨(R u101 Z1896 101),(R Z5414 u120 120),(R u101 Z1896 101),(R u101 Z1896 101)⟩,⟨(R u101 Z2732 101),Z6510,(R u101 Z2732 101),(R u101 Z2732 101)⟩⟩,⟨⟨(R u91 Z546 91),Z3724,Z7650,(R u91 Z546 91)⟩,⟨Z1329,Z4652,Z1329,Z1329⟩,⟨Z2161,Z5751,Z2161,Z2161⟩,⟨(R u121 Z2932 121),Z6743,(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨(R Z774 u80 80),(R Z4038 u8 8),Z7840,(R Z774 u80 80)⟩,⟨Z1496,(R (R Z4809 u8 8) u120 120),Z1496,Z1496⟩,⟨Z2374,Z5981,Z2374,Z2374⟩,⟨Z3158,Z6881,Z3158,Z3158⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3302,Z7214,(R u1 Z43 1)⟩,⟨Z1021,Z4306,Z1021,Z1021⟩,⟨(R Z1658 u80 80),(R Z5218 u120 120),(R Z1658 u80 80),(R Z1658 u80 80)⟩,⟨(R Z2591 u116 116),Z6269,(R Z2591 u116 116),(R Z2591 u116 116)⟩⟩,⟨⟨Z348,Z3545,Z7391,Z348⟩,⟨Z1193,Z4530,Z1193,Z1193⟩,⟨(R u104 (R u101 Z1986 101) 104),(R Z5490 u120 120),(R u104 (R u101 Z1986 101) 104),(R u104 (R u101 Z1986 101) 104)⟩,⟨Z2788,Z6550,Z2788,Z2788⟩⟩,⟨⟨(R u108 Z606 108),Z3814,Z7687,(R u108 Z606 108)⟩,⟨(R u27 Z1368 27),Z4688,(R u27 Z1368 27),(R u27 Z1368 27)⟩,⟨(R u108 Z2252 108),(R Z5780 u100 100),(R u108 Z2252 108),(R u108 Z2252 108)⟩,⟨(R u57 Z2950 57),Z6769,(R u57 Z2950 57),(R u57 Z2950 57)⟩⟩,⟨⟨(R u65 Z859 65),Z4102,(R u65 Z859 65),(R u65 Z859 65)⟩,⟨(R Z1525 u14 14),(R Z4888 u8 8),(R Z1525 u14 14),(R Z1525 u14 14)⟩,⟨Z2403,Z6018,Z2403,Z2403⟩,⟨Z3188,Z7059,Z3188,Z3188⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3337,Z7251,(R u1 Z100 1)⟩,⟨(R u21 (R Z1065 u5 5) 21),Z4362,(R u21 (R Z1065 u5 5) 21),(R u21 (R Z1065 u5 5) 21)⟩,⟨(R Z1737 u38 38),Z5316,(R Z1737 u38 38),(R Z1737 u38 38)⟩,⟨(R u52 Z2650 52),Z6382,(R u52 Z2650 52),(R u52 Z2650 52)⟩⟩,⟨⟨(R u65 Z437 65),Z3602,Z7522,(R u65 Z437 65)⟩,⟨(R Z1222 u8 8),(R Z4570 u100 100),(R Z1222 u8 8),(R Z1222 u8 8)⟩,⟨(R u57 Z2067 57),Z5591,(R u57 Z2067 57),(R u57 Z2067 57)⟩,⟨Z2830,Z6593,Z2830,Z2830⟩⟩,⟨⟨Z666,Z3859,Z7726,Z666⟩,⟨Z1394,Z4722,Z1394,Z1394⟩,⟨(R u37 Z2281 37),(R Z5847 u120 120),(R u37 Z2281 37),(R u37 Z2281 37)⟩,⟨(R u121 Z2982 121),Z6819,(R u121 Z2982 121),(R u121 Z2982 121)⟩⟩,⟨⟨Z911,(R Z4162 u14 14),Z911,Z911⟩,⟨Z1544,(R Z5020 u100 100),Z1544,Z1544⟩,⟨Z2431,Z6122,Z2431,Z2431⟩,⟨Z3209,Z7112,Z3209,Z3209⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3267,Z7142,(R u1 Z15 1)⟩,⟨(R u27 Z945 27),(R Z4214 u100 100),(R u27 Z945 27),(R u27 Z945 27)⟩,⟨(R u91 Z1591 91),(R Z5095 u14 14),(R u91 Z1591 91),(R u91 Z1591 91)⟩,⟨(R u57 Z2493 57),Z6165,(R u57 Z2493 57),(R u57 Z2493 57)⟩⟩,⟨⟨Z165,Z3403,Z7315,Z165⟩,⟨(R u6 Z1112 6),Z4446,(R u6 Z1112 6),(R u6 Z1112 6)⟩,⟨(R u52 Z1821 52),(R Z5386 u120 120),(R u52 Z1821 52),(R u52 Z1821 52)⟩,⟨(R u52 Z2670 52),Z6474,(R u52 Z2670 52),(R u52 Z2670 52)⟩⟩,⟨⟨Z507,Z3658,Z7566,Z507⟩,⟨(R u57 (R u27 Z1258 27) 57),Z4618,(R u57 (R u27 Z1258 27) 57),(R u57 (R u27 Z1258 27) 57)⟩,⟨(R u108 Z2145 108),Z5724,(R u108 Z2145 108),(R u108 Z2145 108)⟩,⟨Z2868,Z6687,Z2868,Z2868⟩⟩,⟨⟨(R u16 Z734 16),(R Z3990 u8 8),Z7784,(R u16 Z734 16)⟩,⟨Z1446,(R (R Z4774 u8 8) u100 100),Z1446,Z1446⟩,⟨(R Z2350 u38 38),Z5957,(R Z2350 u38 38),(R Z2350 u38 38)⟩,⟨(R u57 Z3116 57),Z6850,(R u57 Z3116 57),(R u57 Z3116 57)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3283,Z7183,(R u65 Z31 65)⟩,⟨(R u52 Z996 52),(R Z4274 u100 100),(R u52 Z996 52),(R u52 Z996 52)⟩,⟨Z1634,(R (R Z5151 u14 14) u100 100),Z1634,Z1634⟩,⟨(R u52 Z2557 52),Z6221,(R u52 Z2557 52),(R u52 Z2557 52)⟩⟩,⟨⟨(R (R (R (R u6 (R Z271 u5 5) 6) u8 8) u14 14) u38 38),Z3491,Z7360,(R (R (R (R u6 (R Z271 u5 5) 6) u8 8) u14 14) u38 38)⟩,⟨(R u21 Z1152 21),(R Z4498 u120 120),(R u21 Z1152 21),(R u21 Z1152 21)⟩,⟨(R u101 Z1901 101),(R Z5439 u120 120),(R u101 Z1901 101),(R u101 Z1901 101)⟩,⟨(R Z2748 u85 85),Z6516,(R Z2748 u85 85),(R Z2748 u85 85)⟩⟩,⟨⟨Z560,Z3746,Z7657,Z560⟩,⟨Z1345,Z4664,Z1345,Z1345⟩,⟨Z2170,(R Z5767 u100 100),Z2170,Z2170⟩,⟨(R u121 Z2938 121),Z6748,(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩,⟨⟨(R u16 Z784 16),(R Z4050 u14 14),Z7847,(R u16 Z784 16)⟩,⟨Z1501,(R (R Z4849 u8 8) u100 100),Z1501,Z1501⟩,⟨(R Z2380 u102 102),Z5990,(R Z2380 u102 102),(R Z2380 u102 102)⟩,⟨Z3172,Z7039,Z3172,Z3172⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z3311 u120 120),Z7232,(R u65 Z64 65)⟩,⟨Z1032,Z4320,Z1032,Z1032⟩,⟨(R u37 (R u1 Z1677 1) 37),(R Z5231 u120 120),(R u37 (R u1 Z1677 1) 37),(R u37 (R u1 Z1677 1) 37)⟩,⟨(R u52 Z2600 52),Z6286,(R u52 Z2600 52),(R u52 Z2600 52)⟩⟩,⟨⟨Z385,Z3563,Z7502,Z385⟩,⟨(R Z1197 u85 85),(R Z4540 u120 120),(R Z1197 u85 85),(R Z1197 u85 85)⟩,⟨(R u101 Z1996 101),(R Z5495 u120 120),(R u101 Z1996 101),(R u101 Z1996 101)⟩,⟨(R (R Z2803 u102 102) u120 120),Z6562,(R (R Z2803 u102 102) u120 120),(R (R Z2803 u102 102) u120 120)⟩⟩,⟨⟨Z618,Z3822,Z7695,Z618⟩,⟨(R u91 Z1380 91),(R Z4696 u120 120),(R u91 Z1380 91),(R u91 Z1380 91)⟩,⟨(R u108 Z2259 108),(R (R Z5785 u100 100) u120 120),(R u108 Z2259 108),(R u108 Z2259 108)⟩,⟨(R u57 Z2954 57),Z6776,(R u57 Z2954 57),(R u57 Z2954 57)⟩⟩,⟨⟨Z885,Z4114,Z885,Z885⟩,⟨Z1529,(R (R Z4898 u8 8) u120 120),Z1529,Z1529⟩,⟨Z2407,Z6022,Z2407,Z2407⟩,⟨Z3196,Z7083,Z3196,Z3196⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3352,Z7256,(R u65 Z115 65)⟩,⟨Z1095,(R Z4384 u100 100),Z1095,Z1095⟩,⟨(R (R Z1761 u100 100) u102 102),(R Z5323 u120 120),(R (R Z1761 u100 100) u102 102),(R (R Z1761 u100 100) u102 102)⟩,⟨(R u52 Z2654 52),Z6398,(R u52 Z2654 52),(R u52 Z2654 52)⟩⟩,⟨⟨Z459,Z3615,Z7529,Z459⟩,⟨(R Z1227 u8 8),(R Z4578 u100 100),(R Z1227 u8 8),(R Z1227 u8 8)⟩,⟨(R u121 Z2102 121),(R Z5612 u100 100),(R u121 Z2102 121),(R u121 Z2102 121)⟩,⟨Z2845,Z6600,Z2845,Z2845⟩⟩,⟨⟨Z703,Z3868,Z7735,Z703⟩,⟨(R u27 Z1398 27),Z4730,(R u27 Z1398 27),(R u27 Z1398 27)⟩,⟨(R u37 Z2291 37),Z5851,(R u37 Z2291 37),(R u37 Z2291 37)⟩,⟨(R u57 (R u27 Z3014 27) 57),Z6826,(R u57 (R u27 Z3014 27) 57),(R u57 (R u27 Z3014 27) 57)⟩⟩,⟨⟨Z920,(R Z4168 u14 14),Z920,Z920⟩,⟨Z1548,(R Z5062 u14 14),Z1548,Z1548⟩,⟨Z2435,Z6132,Z2435,Z2435⟩,⟨Z3231,Z7117,Z3231,Z3231⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3271,Z7160,(R u65 Z19 65)⟩,⟨(R u91 Z967 91),Z4230,(R u91 Z967 91),(R u91 Z967 91)⟩,⟨(R u91 Z1598 91),(R Z5115 u14 14),(R u91 Z1598 91),(R u91 Z1598 91)⟩,⟨(R u121 Z2523 121),Z6185,(R u121 Z2523 121),(R u121 Z2523 121)⟩⟩,⟨⟨Z179,Z3425,Z7333,Z179⟩,⟨Z1134,(R Z4456 u120 120),Z1134,Z1134⟩,⟨(R (R Z1840 u40 40) u44 44),(R Z5399 u120 120),(R (R Z1840 u40 40) u44 44),(R (R Z1840 u40 40) u44 44)⟩,⟨(R u37 Z2706 37),Z6486,(R u37 Z2706 37),(R u37 Z2706 37)⟩⟩,⟨⟨Z511,Z3666,Z7638,Z511⟩,⟨(R u121 (R u91 Z1284 91) 121),Z4630,(R u121 (R u91 Z1284 91) 121),(R u121 (R u91 Z1284 91) 121)⟩,⟨Z2152,Z5736,Z2152,Z2152⟩,⟨(R u52 Z2877 52),Z6731,(R u52 Z2877 52),(R u52 Z2877 52)⟩⟩,⟨⟨Z764,(R Z4008 u8 8),Z7789,Z764⟩,⟨(R u21 Z1461 21),(R (R Z4780 u8 8) u120 120),(R u21 Z1461 21),(R u21 Z1461 21)⟩,⟨(R (R Z2355 u14 14) u38 38),Z5962,(R (R Z2355 u14 14) u38 38),(R (R Z2355 u14 14) u38 38)⟩,⟨(R u121 Z3137 121),Z6855,(R u121 Z3137 121),(R u121 Z3137 121)⟩⟩⟩,⟨⟨⟨Z35,Z3289,Z7203,Z35⟩,⟨Z1003,Z4286,Z1003,Z1003⟩,⟨Z1645,(R (R Z5174 u14 14) u120 120),Z1645,Z1645⟩,⟨Z2577,Z6230,Z2577,Z2577⟩⟩,⟨⟨Z320,Z3510,Z7367,Z320⟩,⟨Z1158,(R Z4514 u100 100),Z1158,Z1158⟩,⟨Z1958,(R Z5466 u100 100),Z1958,Z1958⟩,⟨Z2768,Z6525,Z2768,Z2768⟩⟩,⟨⟨(R u16 Z576 16),Z3752,Z7675,(R u16 Z576 16)⟩,⟨Z1352,Z4672,Z1352,Z1352⟩,⟨(R Z2194 u44 44),(R Z5771 u100 100),(R Z2194 u44 44),(R Z2194 u44 44)⟩,⟨(R u121 Z2942 121),Z6755,(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨(R u16 (R (R Z799 u8 8) u14 14) 16),Z4070,(R u16 (R (R Z799 u8 8) u14 14) 16),(R u16 (R (R Z799 u8 8) u14 14) 16)⟩,⟨Z1507,(R Z4858 u8 8),Z1507,Z1507⟩,⟨Z2388,Z5996,Z2388,Z2388⟩,⟨Z3178,Z7044,Z3178,Z3178⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z3315 u120 120),Z7237,(R u65 Z71 65)⟩,⟨(R Z1039 u116 116),(R Z4332 u100 100),(R Z1039 u116 116),(R Z1039 u116 116)⟩,⟨(R u101 (R u65 Z1703 65) 101),(R Z5264 u120 120),(R u101 (R u65 Z1703 65) 101),(R u101 (R u65 Z1703 65) 101)⟩,⟨Z2639,Z6353,Z2639,Z2639⟩⟩,⟨⟨(R (R Z400 u70 70) u80 80),Z3570,Z7509,(R (R Z400 u70 70) u80 80)⟩,⟨Z1201,Z4548,Z1201,Z1201⟩,⟨(R u101 Z2000 101),(R Z5505 u120 120),(R u101 Z2000 101),(R u101 Z2000 101)⟩,⟨Z2808,Z6567,Z2808,Z2808⟩⟩,⟨⟨(R (R Z643 u5 5) u14 14),Z3829,Z7702,(R (R Z643 u5 5) u14 14)⟩,⟨(R u91 Z1384 91),Z4708,(R u91 Z1384 91),(R u91 Z1384 91)⟩,⟨(R u108 Z2268 108),(R Z5807 u120 120),(R u108 Z2268 108),(R u108 Z2268 108)⟩,⟨(R u121 Z2974 121),Z6796,(R u121 Z2974 121),(R u121 Z2974 121)⟩⟩,⟨⟨Z901,(R Z4126 u14 14),Z901,Z901⟩,⟨Z1535,(R Z4905 u14 14),Z1535,Z1535⟩,⟨Z2414,Z6028,Z2414,Z2414⟩,⟨Z3200,Z7089,Z3200,Z3200⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3372,Z7263,(R u65 Z125 65)⟩,⟨(R u21 Z1099 21),(R Z4406 u120 120),(R u21 Z1099 21),(R u21 Z1099 21)⟩,⟨Z1773,(R Z5348 u120 120),Z1773,Z1773⟩,⟨(R u52 Z2658 52),Z6452,(R u52 Z2658 52),(R u52 Z2658 52)⟩⟩,⟨⟨(R Z481 u14 14),Z3620,Z7536,(R Z481 u14 14)⟩,⟨Z1233,(R Z4586 u100 100),Z1233,Z1233⟩,⟨Z2117,(R Z5643 u120 120),Z2117,Z2117⟩,⟨Z2852,Z6664,Z2852,Z2852⟩⟩,⟨⟨(R (R Z718 u70 70) u80 80),Z3876,Z7740,(R (R Z718 u70 70) u80 80)⟩,⟨(R u27 Z1402 27),(R (R Z4751 u8 8) u14 14),(R u27 Z1402 27),(R u27 Z1402 27)⟩,⟨(R u101 Z2307 101),(R Z5858 u120 120),(R u101 Z2307 101),(R u101 Z2307 101)⟩,⟨(R u121 (R u91 Z3040 91) 121),Z6830,(R u121 (R u91 Z3040 91) 121),(R u121 (R u91 Z3040 91) 121)⟩⟩,⟨⟨Z925,(R (R Z4176 u14 14) u120 120),Z925,Z925⟩,⟨Z1553,(R (R Z5069 u14 14) u120 120),Z1553,Z1553⟩,⟨(R u16 Z2451 16),Z6146,(R u16 Z2451 16),(R u16 Z2451 16)⟩,⟨Z3239,Z7123,Z3239,Z3239⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3275,Z7165,(R u65 Z23 65)⟩,⟨(R u91 Z977 91),Z4246,(R u91 Z977 91),(R u91 Z977 91)⟩,⟨(R u16 Z1614 16),(R Z5131 u14 14),(R u16 Z1614 16),(R u16 Z1614 16)⟩,⟨Z2541,Z6194,Z2541,Z2541⟩⟩,⟨⟨(R Z190 u100 100),Z3441,Z7340,(R Z190 u100 100)⟩,⟨(R (R Z1144 u70 70) u85 85),Z4468,(R (R Z1144 u70 70) u85 85),(R (R Z1144 u70 70) u85 85)⟩,⟨(R u37 Z1885 37),(R Z5408 u120 120),(R u37 Z1885 37),(R u37 Z1885 37)⟩,⟨(R u37 Z2714 37),Z6492,(R u37 Z2714 37),(R u37 Z2714 37)⟩⟩,⟨⟨(R u27 Z531 27),Z3713,Z7643,(R u27 Z531 27)⟩,⟨Z1307,Z4644,Z1307,Z1307⟩,⟨(R u108 Z2157 108),(R Z5747 u120 120),(R u108 Z2157 108),(R u108 Z2157 108)⟩,⟨(R u57 Z2924 57),Z6737,(R u57 Z2924 57),(R u57 Z2924 57)⟩⟩,⟨⟨Z770,(R Z4026 u8 8),Z7796,Z770⟩,⟨Z1476,(R Z4796 u8 8),Z1476,Z1476⟩,⟨Z2365,Z5967,Z2365,Z2365⟩,⟨(R u121 Z3144 121),Z6873,(R u121 Z3144 121),(R u121 Z3144 121)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3294,Z7209,(R u1 Z39 1)⟩,⟨(R u52 Z1009 52),(R Z4298 u120 120),(R u52 Z1009 52),(R u52 Z1009 52)⟩,⟨Z1654,(R (R Z5188 u14 14) u120 120),Z1654,Z1654⟩,⟨Z2587,Z6246,Z2587,Z2587⟩⟩,⟨⟨(R (R Z324 u5 5) u8 8),Z3524,Z7385,(R (R Z324 u5 5) u8 8)⟩,⟨Z1181,Z4522,Z1181,Z1181⟩,⟨(R u37 Z1972 37),(R Z5470 u100 100),(R u37 Z1972 37),(R u37 Z1972 37)⟩,⟨(R Z2777 u38 38),Z6534,(R Z2777 u38 38),(R Z2777 u38 38)⟩⟩,⟨⟨Z593,Z3763,Z7680,Z593⟩,⟨Z1356,(R Z4680 u120 120),Z1356,Z1356⟩,⟨(R u108 Z2203 108),(R (R Z5775 u100 100) u120 120),(R u108 Z2203 108),(R u108 Z2203 108)⟩,⟨Z2946,Z6762,Z2946,Z2946⟩⟩,⟨⟨Z830,Z4086,Z830,Z830⟩,⟨Z1515,(R (R Z4865 u8 8) u100 100),Z1515,Z1515⟩,⟨Z2395,Z6009,Z2395,Z2395⟩,⟨Z3182,Z7051,Z3182,Z3182⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3322,Z7245,(R u1 Z90 1)⟩,⟨(R u21 Z1053 21),Z4352,(R u21 Z1053 21),(R u21 Z1053 21)⟩,⟨(R Z1733 u38 38),(R Z5294 u120 120),(R Z1733 u38 38),(R Z1733 u38 38)⟩,⟨(R Z2645 u116 116),Z6366,(R Z2645 u116 116),(R Z2645 u116 116)⟩⟩,⟨⟨(R u1 Z417 1),Z3578,Z7517,(R u1 Z417 1)⟩,⟨Z1212,(R Z4562 u100 100),Z1212,Z1212⟩,⟨(R (R u104 (R (R Z2060 u100 100) u102 102) 104) u120 120),(R Z5548 u100 100),(R (R u104 (R (R Z2060 u100 100) u102 102) 104) u120 120),(R (R u104 (R (R Z2060 u100 100) u102 102) 104) u120 120)⟩,⟨Z2824,Z6582,Z2824,Z2824⟩⟩,⟨⟨Z651,Z3837,Z7720,Z651⟩,⟨(R u91 Z1390 91),(R Z4716 u120 120),(R u91 Z1390 91),(R u91 Z1390 91)⟩,⟨(R u108 (R Z2274 u100 100) 108),(R Z5819 u120 120),(R u108 (R Z2274 u100 100) 108),(R u108 (R Z2274 u100 100) 108)⟩,⟨(R u121 Z2978 121),Z6803,(R u121 Z2978 121),(R u121 Z2978 121)⟩⟩,⟨⟨Z907,(R Z4142 u14 14),Z907,Z907⟩,⟨Z1540,(R Z4918 u14 14),Z1540,Z1540⟩,⟨Z2424,Z6105,Z2424,Z2424⟩,⟨Z3204,Z7094,Z3204,Z3204⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3378,Z7281,(R u65 Z130 65)⟩,⟨(R u21 (R u6 Z1103 6) 21),Z4424,(R u21 (R u6 Z1103 6) 21),(R u21 (R u6 Z1103 6) 21)⟩,⟨Z1789,(R Z5373 u100 100),Z1789,Z1789⟩,⟨(R u52 Z2662 52),Z6456,(R u52 Z2662 52),(R u52 Z2662 52)⟩⟩,⟨⟨Z491,Z3637,Z7554,Z491⟩,⟨Z1241,Z4594,Z1241,Z1241⟩,⟨Z2135,Z5691,Z2135,Z2135⟩,⟨(R Z2856 u120 120),Z6672,(R Z2856 u120 120),(R Z2856 u120 120)⟩⟩,⟨⟨(R (R Z723 u70 70) u80 80),Z3881,Z7758,(R (R Z723 u70 70) u80 80)⟩,⟨(R u91 Z1423 91),(R (R (R Z4758 u8 8) u14 14) u100 100),(R u91 Z1423 91),(R u91 Z1423 91)⟩,⟨(R u101 Z2316 101),(R Z5869 u120 120),(R u101 Z2316 101),(R u101 Z2316 101)⟩,⟨(R u108 Z3090 108),Z6837,(R u108 Z3090 108),(R u108 Z3090 108)⟩⟩,⟨⟨Z930,(R Z4184 u14 14),Z930,Z930⟩,⟨(R u27 Z1560 27),(R (R Z5078 u14 14) u100 100),(R u27 Z1560 27),(R u27 Z1560 27)⟩,⟨(R u108 (R u104 Z2466 104) 108),Z6157,(R u108 (R u104 Z2466 104) 108),(R u108 (R u104 Z2466 104) 108)⟩,⟨Z3258,Z7128,Z3258,Z3258⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3264,Z7136,(R u1 Z9 1)⟩,⟨Z935,Z4202,Z935,Z935⟩,⟨(R u91 Z1585 91),(R Z5090 u14 14),(R u91 Z1585 91),(R u91 Z1585 91)⟩,⟨(R u104 Z2475 104),Z6162,(R u104 Z2475 104),(R u104 Z2475 104)⟩⟩,⟨⟨(R Z162 u8 8),Z3386,Z7290,(R Z162 u8 8)⟩,⟨(R u6 Z1109 6),Z4436,(R u6 Z1109 6),(R u6 Z1109 6)⟩,⟨(R Z1814 u100 100),(R Z5379 u100 100),(R Z1814 u100 100),(R Z1814 u100 100)⟩,⟨(R u52 Z2667 52),Z6470,(R u52 Z2667 52),(R u52 Z2667 52)⟩⟩,⟨⟨Z502,Z3645,Z7560,Z502⟩,⟨(R Z1252 u120 120),Z4612,(R Z1252 u120 120),(R Z1252 u120 120)⟩,⟨(R Z2141 u44 44),(R Z5716 u100 100),(R Z2141 u44 44),(R Z2141 u44 44)⟩,⟨Z2863,Z6684,Z2863,Z2863⟩⟩,⟨⟨(R u16 Z731 16),(R (R Z3978 u8 8) u14 14),Z7767,(R u16 Z731 16)⟩,⟨(R u91 Z1428 91),(R (R Z4766 u8 8) u14 14),(R u91 Z1428 91),(R u91 Z1428 91)⟩,⟨Z2329,Z5910,Z2329,Z2329⟩,⟨(R u57 Z3106 57),Z6845,(R u57 Z3106 57),(R u57 Z3106 57)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3280,Z7176,(R u65 Z28 65)⟩,⟨Z989,Z4268,Z989,Z989⟩,⟨(R u16 Z1623 16),(R Z5147 u14 14),(R u16 Z1623 16),(R u16 Z1623 16)⟩,⟨(R u52 Z2553 52),Z6212,(R u52 Z2553 52),(R u52 Z2553 52)⟩⟩,⟨⟨(R u101 (R u65 Z238 65) 101),Z3470,Z7352,(R u101 (R u65 Z238 65) 101)⟩,⟨(R u21 Z1149 21),Z4482,(R u21 Z1149 21),(R u21 Z1149 21)⟩,⟨(R u101 Z1897 101),Z5420,(R u101 Z1897 101),(R u101 Z1897 101)⟩,⟨(R u101 Z2734 101),Z6512,(R u101 Z2734 101),(R u101 Z2734 101)⟩⟩,⟨⟨(R u91 Z554 91),Z3742,Z7651,(R u91 Z554 91)⟩,⟨Z1330,(R Z4658 u120 120),Z1330,Z1330⟩,⟨Z2162,(R Z5756 u100 100),Z2162,Z2162⟩,⟨(R u121 Z2933 121),Z6745,(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨(R Z775 u80 80),(R Z4044 u8 8),Z7841,(R Z775 u80 80)⟩,⟨(R Z1498 u85 85),(R Z4810 u8 8),(R Z1498 u85 85),(R Z1498 u85 85)⟩,⟨(R Z2376 u102 102),Z5982,(R Z2376 u102 102),(R Z2376 u102 102)⟩,⟨Z3161,Z6882,Z3161,Z3161⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3303,Z7227,(R u1 Z44 1)⟩,⟨Z1026,Z4308,Z1026,Z1026⟩,⟨Z1659,Z5221,Z1659,Z1659⟩,⟨Z2592,Z6273,Z2592,Z2592⟩⟩,⟨⟨Z349,Z3546,Z7395,Z349⟩,⟨Z1194,Z4532,Z1194,Z1194⟩,⟨(R u104 (R u101 Z1987 101) 104),Z5491,(R u104 (R u101 Z1987 101) 104),(R u104 (R u101 Z1987 101) 104)⟩,⟨Z2797,Z6551,Z2797,Z2797⟩⟩,⟨⟨(R u108 Z607 108),Z3816,Z7691,(R u108 Z607 108)⟩,⟨(R u27 Z1377 27),Z4690,(R u27 Z1377 27),(R u27 Z1377 27)⟩,⟨(R u108 Z2253 108),(R Z5782 u100 100),(R u108 Z2253 108),(R u108 Z2253 108)⟩,⟨(R u57 Z2951 57),Z6770,(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨(R u65 Z866 65),(R Z4106 u120 120),(R u65 Z866 65),(R u65 Z866 65)⟩,⟨(R Z1526 u14 14),(R Z4889 u8 8),(R Z1526 u14 14),(R Z1526 u14 14)⟩,⟨Z2404,Z6019,Z2404,Z2404⟩,⟨Z3192,Z7062,Z3192,Z3192⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3339,Z7252,(R u1 Z101 1)⟩,⟨(R u21 (R Z1066 u5 5) 21),Z4364,(R u21 (R Z1066 u5 5) 21),(R u21 (R Z1066 u5 5) 21)⟩,⟨Z1758,(R Z5317 u100 100),Z1758,Z1758⟩,⟨(R u52 Z2651 52),Z6389,(R u52 Z2651 52),(R u52 Z2651 52)⟩⟩,⟨⟨(R u65 Z441 65),Z3603,Z7525,(R u65 Z441 65)⟩,⟨(R Z1224 u8 8),(R Z4572 u100 100),(R Z1224 u8 8),(R Z1224 u8 8)⟩,⟨(R u57 Z2074 57),Z5601,(R u57 Z2074 57),(R u57 Z2074 57)⟩,⟨Z2831,Z6596,Z2831,Z2831⟩⟩,⟨⟨Z668,Z3861,Z7730,Z668⟩,⟨(R u27 Z1395 27),Z4724,(R u27 Z1395 27),(R u27 Z1395 27)⟩,⟨(R u37 Z2284 37),(R Z5848 u120 120),(R u37 Z2284 37),(R u37 Z2284 37)⟩,⟨Z2998,Z6820,Z2998,Z2998⟩⟩,⟨⟨Z914,(R Z4163 u14 14),Z914,Z914⟩,⟨Z1545,(R Z5047 u120 120),Z1545,Z1545⟩,⟨Z2432,Z6125,Z2432,Z2432⟩,⟨Z3210,Z7113,Z3210,Z3210⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3268,Z7143,(R u1 Z16 1)⟩,⟨(R u27 Z947 27),Z4218,(R u27 Z947 27),(R u27 Z947 27)⟩,⟨(R u91 Z1592 91),(R (R Z5098 u14 14) u120 120),(R u91 Z1592 91),(R u91 Z1592 91)⟩,⟨(R u57 Z2499 57),Z6166,(R u57 Z2499 57),(R u57 Z2499 57)⟩⟩,⟨⟨(R Z166 u8 8),Z3412,Z7317,(R Z166 u8 8)⟩,⟨(R u6 Z1114 6),Z4448,(R u6 Z1114 6),(R u6 Z1114 6)⟩,⟨Z1822,Z5392,Z1822,Z1822⟩,⟨(R u52 Z2672 52),Z6482,(R u52 Z2672 52),(R u52 Z2672 52)⟩⟩,⟨⟨Z508,Z3661,Z7633,Z508⟩,⟨(R u57 (R u27 Z1267 27) 57),Z4620,(R u57 (R u27 Z1267 27) 57),(R u57 (R u27 Z1267 27) 57)⟩,⟨(R u108 Z2147 108),(R Z5728 u120 120),(R u108 Z2147 108),(R u108 Z2147 108)⟩,⟨(R u52 Z2870 52),Z6688,(R u52 Z2870 52),(R u52 Z2870 52)⟩⟩,⟨⟨Z739,(R Z3992 u8 8),Z7785,Z739⟩,⟨Z1447,(R Z4777 u8 8),Z1447,Z1447⟩,⟨(R (R Z2351 u14 14) u38 38),Z5958,(R (R Z2351 u14 14) u38 38),(R (R Z2351 u14 14) u38 38)⟩,⟨(R u57 Z3123 57),Z6851,(R u57 Z3123 57),(R u57 Z3123 57)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3284,Z7185,(R u65 Z32 65)⟩,⟨(R u52 Z999 52),(R Z4276 u100 100),(R u52 Z999 52),(R u52 Z999 52)⟩,⟨Z1636,(R (R (R Z5153 u14 14) u100 100) u120 120),Z1636,Z1636⟩,⟨Z2560,Z6225,Z2560,Z2560⟩⟩,⟨⟨(R (R (R u6 (R Z272 u5 5) 6) u14 14) u38 38),Z3495,Z7361,(R (R (R u6 (R Z272 u5 5) 6) u14 14) u38 38)⟩,⟨Z1154,(R Z4500 u120 120),Z1154,Z1154⟩,⟨(R u101 Z1902 101),Z5457,(R u101 Z1902 101),(R u101 Z1902 101)⟩,⟨Z2753,Z6522,Z2753,Z2753⟩⟩,⟨⟨Z565,Z3747,Z7658,Z565⟩,⟨Z1347,Z4666,Z1347,Z1347⟩,⟨Z2188,(R Z5768 u100 100),Z2188,Z2188⟩,⟨(R u121 Z2939 121),Z6750,(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨(R u16 Z787 16),(R Z4052 u14 14),Z7848,(R u16 Z787 16)⟩,⟨Z1502,(R Z4852 u8 8),Z1502,Z1502⟩,⟨(R Z2381 u102 102),Z5992,(R Z2381 u102 102),(R Z2381 u102 102)⟩,⟨Z3173,Z7041,Z3173,Z3173⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z3312 u120 120),Z7233,(R u65 Z65 65)⟩,⟨Z1036,Z4322,Z1036,Z1036⟩,⟨(R u37 (R u1 Z1678 1) 37),Z5234,(R u37 (R u1 Z1678 1) 37),(R u37 (R u1 Z1678 1) 37)⟩,⟨Z2613,Z6288,Z2613,Z2613⟩⟩,⟨⟨(R u104 Z386 104),Z3564,Z7503,(R u104 Z386 104)⟩,⟨(R Z1198 u85 85),Z4542,(R Z1198 u85 85),(R Z1198 u85 85)⟩,⟨(R u101 Z1997 101),(R Z5499 u120 120),(R u101 Z1997 101),(R u101 Z1997 101)⟩,⟨(R Z2804 u102 102),Z6564,(R Z2804 u102 102),(R Z2804 u102 102)⟩⟩,⟨⟨(R (R Z639 u5 5) u14 14),Z3823,Z7696,(R (R Z639 u5 5) u14 14)⟩,⟨(R u91 Z1381 91),Z4698,(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨(R u108 Z2261 108),(R Z5786 u100 100),(R u108 Z2261 108),(R u108 Z2261 108)⟩,⟨(R u57 Z2955 57),Z6777,(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩,⟨⟨Z894,Z4116,Z894,Z894⟩,⟨Z1532,(R (R Z4900 u8 8) u120 120),Z1532,Z1532⟩,⟨Z2409,Z6025,Z2409,Z2409⟩,⟨Z3197,Z7084,Z3197,Z3197⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3353,Z7259,(R u65 Z116 65)⟩,⟨(R u21 Z1096 21),Z4388,(R u21 Z1096 21),(R u21 Z1096 21)⟩,⟨(R Z1762 u100 100),Z5329,(R Z1762 u100 100),(R Z1762 u100 100)⟩,⟨(R u52 Z2655 52),Z6449,(R u52 Z2655 52),(R u52 Z2655 52)⟩⟩,⟨⟨Z469,Z3616,Z7530,Z469⟩,⟨Z1228,(R Z4580 u100 100),Z1228,Z1228⟩,⟨(R u121 Z2106 121),(R (R Z5613 u100 100) u120 120),(R u121 Z2106 121),(R u121 Z2106 121)⟩,⟨Z2847,Z6654,Z2847,Z2847⟩⟩,⟨⟨Z704,Z3873,Z7736,Z704⟩,⟨(R u27 Z1399 27),Z4732,(R u27 Z1399 27),(R u27 Z1399 27)⟩,⟨(R u37 Z2294 37),(R Z5853 u120 120),(R u37 Z2294 37),(R u37 Z2294 37)⟩,⟨(R u57 (R u27 Z3015 27) 57),Z6827,(R u57 (R u27 Z3015 27) 57),(R u57 (R u27 Z3015 27) 57)⟩⟩,⟨⟨Z921,(R Z4172 u14 14),Z921,Z921⟩,⟨Z1549,(R (R Z5063 u14 14) u100 100),Z1549,Z1549⟩,⟨Z2438,Z6133,Z2438,Z2438⟩,⟨Z3233,Z7118,Z3233,Z3233⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3272,Z7161,(R u65 Z20 65)⟩,⟨(R u91 Z970 91),Z4234,(R u91 Z970 91),(R u91 Z970 91)⟩,⟨Z1603,(R Z5116 u14 14),Z1603,Z1603⟩,⟨(R u121 Z2525 121),Z6186,(R u121 Z2525 121),(R u121 Z2525 121)⟩⟩,⟨⟨Z184,Z3432,Z7334,Z184⟩,⟨Z1136,Z4462,Z1136,Z1136⟩,⟨(R u37 Z1879 37),Z5403,(R u37 Z1879 37),(R u37 Z1879 37)⟩,⟨(R u37 Z2708 37),Z6489,(R u37 Z2708 37),(R u37 Z2708 37)⟩⟩,⟨⟨(R u27 Z518 27),Z3670,Z7640,(R u27 Z518 27)⟩,⟨(R u121 (R u91 Z1293 91) 121),(R Z4634 u120 120),(R u121 (R u91 Z1293 91) 121),(R u121 (R u91 Z1293 91) 121)⟩,⟨(R u108 Z2154 108),Z5737,(R u108 Z2154 108),(R u108 Z2154 108)⟩,⟨(R Z2883 u40 40),Z6732,(R Z2883 u40 40),(R Z2883 u40 40)⟩⟩,⟨⟨Z765,(R (R Z4012 u8 8) u100 100),Z7790,Z765⟩,⟨Z1463,(R Z4786 u8 8),Z1463,Z1463⟩,⟨Z2358,Z5963,Z2358,Z2358⟩,⟨(R u121 Z3138 121),Z6869,(R u121 Z3138 121),(R u121 Z3138 121)⟩⟩⟩,⟨⟨⟨(R u6 (R u1 Z36 1) 6),Z3290,Z7204,(R u6 (R u1 Z36 1) 6)⟩,⟨(R u52 Z1005 52),Z4290,(R u52 Z1005 52),(R u52 Z1005 52)⟩,⟨Z1647,(R Z5177 u14 14),Z1647,Z1647⟩,⟨Z2584,Z6231,Z2584,Z2584⟩⟩,⟨⟨(R (R Z321 u5 5) u8 8),Z3517,Z7368,(R (R Z321 u5 5) u8 8)⟩,⟨(R u21 Z1164 21),(R Z4516 u100 100),(R u21 Z1164 21),(R u21 Z1164 21)⟩,⟨(R u37 Z1969 37),(R Z5467 u100 100),(R u37 Z1969 37),(R u37 Z1969 37)⟩,⟨Z2771,Z6526,Z2771,Z2771⟩⟩,⟨⟨(R u16 Z577 16),Z3754,Z7676,(R u16 Z577 16)⟩,⟨Z1353,Z4674,Z1353,Z1353⟩,⟨(R u108 Z2197 108),(R Z5772 u100 100),(R u108 Z2197 108),(R u108 Z2197 108)⟩,⟨(R u121 Z2943 121),Z6758,(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨(R u16 (R (R Z801 u8 8) u14 14) 16),Z4078,(R u16 (R (R Z801 u8 8) u14 14) 16),(R u16 (R (R Z801 u8 8) u14 14) 16)⟩,⟨Z1509,(R (R Z4861 u8 8) u100 100),Z1509,Z1509⟩,⟨Z2389,Z6005,Z2389,Z2389⟩,⟨Z3179,Z7047,Z3179,Z3179⟩⟩⟩,⟨⟨⟨(R Z87 u70 70),(R Z3316 u120 120),Z7238,(R Z87 u70 70)⟩,⟨(R Z1040 u116 116),Z4342,(R Z1040 u116 116),(R Z1040 u116 116)⟩,⟨(R u101 (R u65 Z1704 65) 101),(R Z5270 u100 100),(R u101 (R u65 Z1704 65) 101),(R u101 (R u65 Z1704 65) 101)⟩,⟨(R Z2641 u116 116),Z6354,(R Z2641 u116 116),(R Z2641 u116 116)⟩⟩,⟨⟨Z406,Z3572,Z7510,Z406⟩,⟨Z1206,Z4552,Z1206,Z1206⟩,⟨(R u104 Z2046 104),Z5507,(R u104 Z2046 104),(R u104 Z2046 104)⟩,⟨Z2811,Z6568,Z2811,Z2811⟩⟩,⟨⟨(R Z644 u5 5),Z3830,Z7703,(R Z644 u5 5)⟩,⟨(R u91 Z1385 91),(R Z4710 u120 120),(R u91 Z1385 91),(R u91 Z1385 91)⟩,⟨(R u108 (R Z2270 u100 100) 108),(R Z5812 u120 120),(R u108 (R Z2270 u100 100) 108),(R u108 (R Z2270 u100 100) 108)⟩,⟨(R u121 Z2975 121),Z6797,(R u121 Z2975 121),(R u121 Z2975 121)⟩⟩,⟨⟨Z904,(R Z4128 u14 14),Z904,Z904⟩,⟨Z1537,(R Z4910 u14 14),Z1537,Z1537⟩,⟨Z2416,Z6101,Z2416,Z2416⟩,⟨Z3201,Z7090,Z3201,Z3201⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3373,Z7264,(R u65 Z126 65)⟩,⟨(R u21 Z1100 21),(R Z4408 u120 120),(R u21 Z1100 21),(R u21 Z1100 21)⟩,⟨Z1786,(R Z5363 u100 100),Z1786,Z1786⟩,⟨(R u52 Z2659 52),Z6453,(R u52 Z2659 52),(R u52 Z2659 52)⟩⟩,⟨⟨(R Z484 u14 14),Z3632,Z7537,(R Z484 u14 14)⟩,⟨Z1235,(R Z4587 u100 100),Z1235,Z1235⟩,⟨Z2122,(R Z5649 u120 120),Z2122,Z2122⟩,⟨(R Z2853 u120 120),Z6665,(R Z2853 u120 120),(R Z2853 u120 120)⟩⟩,⟨⟨(R (R Z719 u70 70) u80 80),Z3878,Z7754,(R (R Z719 u70 70) u80 80)⟩,⟨(R u27 Z1403 27),(R (R Z4752 u8 8) u14 14),(R u27 Z1403 27),(R u27 Z1403 27)⟩,⟨(R u101 Z2310 101),(R Z5859 u120 120),(R u101 Z2310 101),(R u101 Z2310 101)⟩,⟨(R u121 (R u91 Z3041 91) 121),Z6833,(R u121 (R u91 Z3041 91) 121),(R u121 (R u91 Z3041 91) 121)⟩⟩,⟨⟨Z926,(R Z4178 u14 14),Z926,Z926⟩,⟨(R u27 Z1554 27),(R Z5070 u14 14),(R u27 Z1554 27),(R u27 Z1554 27)⟩,⟨(R u108 Z2462 108),Z6148,(R u108 Z2462 108),(R u108 Z2462 108)⟩,⟨Z3245,Z7125,Z3245,Z3245⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3276,Z7166,(R u65 Z24 65)⟩,⟨(R u91 Z979 91),Z4250,(R u91 Z979 91),(R u91 Z979 91)⟩,⟨(R u16 Z1618 16),(R (R Z5138 u14 14) u100 100),(R u16 Z1618 16),(R u16 Z1618 16)⟩,⟨(R u52 Z2542 52),Z6197,(R u52 Z2542 52),(R u52 Z2542 52)⟩⟩,⟨⟨(R Z191 u100 100),Z3443,Z7341,(R Z191 u100 100)⟩,⟨(R (R Z1145 u70 70) u85 85),Z4470,(R (R Z1145 u70 70) u85 85),(R (R Z1145 u70 70) u85 85)⟩,⟨(R (R u37 (R Z1888 u5 5) 37) u38 38),Z5409,(R (R u37 (R Z1888 u5 5) 37) u38 38),(R (R u37 (R Z1888 u5 5) 37) u38 38)⟩,⟨(R u37 (R u21 Z2716 21) 37),Z6494,(R u37 (R u21 Z2716 21) 37),(R u37 (R u21 Z2716 21) 37)⟩⟩,⟨⟨Z534,Z3716,Z7646,Z534⟩,⟨Z1319,Z4646,Z1319,Z1319⟩,⟨(R u108 Z2158 108),(R Z5748 u120 120),(R u108 Z2158 108),(R u108 Z2158 108)⟩,⟨(R u57 Z2925 57),Z6738,(R u57 Z2925 57),(R u57 Z2925 57)⟩⟩,⟨⟨(R Z771 u80 80),(R Z4032 u8 8),Z7834,(R Z771 u80 80)⟩,⟨Z1483,(R Z4802 u8 8),Z1483,Z1483⟩,⟨Z2367,Z5968,Z2367,Z2367⟩,⟨(R u121 Z3149 121),Z6875,(R u121 Z3149 121),(R u121 Z3149 121)⟩⟩⟩,⟨⟨⟨(R u6 (R u1 Z40 1) 6),Z3296,Z7210,(R u6 (R u1 Z40 1) 6)⟩,⟨Z1010,(R Z4300 u120 120),Z1010,Z1010⟩,⟨(R Z1655 u80 80),(R (R Z5189 u14 14) u120 120),(R Z1655 u80 80),(R Z1655 u80 80)⟩,⟨(R Z2588 u116 116),Z6249,(R Z2588 u116 116),(R Z2588 u116 116)⟩⟩,⟨⟨Z331,Z3525,Z7387,Z331⟩,⟨Z1182,Z4524,Z1182,Z1182⟩,⟨(R u37 Z1973 37),(R Z5472 u100 100),(R u37 Z1973 37),(R u37 Z1973 37)⟩,⟨(R Z2778 u38 38),Z6536,(R Z2778 u38 38),(R Z2778 u38 38)⟩⟩,⟨⟨(R u108 Z595 108),Z3799,Z7681,(R u108 Z595 108)⟩,⟨Z1357,Z4682,Z1357,Z1357⟩,⟨(R u108 Z2205 108),(R Z5776 u100 100),(R u108 Z2205 108),(R u108 Z2205 108)⟩,⟨(R u57 Z2947 57),Z6763,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u1 Z833 1),Z4090,(R u1 Z833 1),(R u1 Z833 1)⟩,⟨Z1518,(R (R Z4867 u8 8) u100 100),Z1518,Z1518⟩,⟨Z2400,Z6010,Z2400,Z2400⟩,⟨Z3183,Z7052,Z3183,Z3183⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3326,Z7246,(R u1 Z91 1)⟩,⟨(R u21 Z1055 21),(R Z4354 u120 120),(R u21 Z1055 21),(R u21 Z1055 21)⟩,⟨(R Z1734 u38 38),Z5297,(R Z1734 u38 38),(R Z1734 u38 38)⟩,⟨Z2646,Z6377,Z2646,Z2646⟩⟩,⟨⟨(R u1 Z424 1),Z3579,Z7519,(R u1 Z424 1)⟩,⟨Z1214,(R Z4564 u100 100),Z1214,Z1214⟩,⟨(R (R u104 (R Z2061 u102 102) 104) u120 120),(R Z5550 u100 100),(R (R u104 (R Z2061 u102 102) 104) u120 120),(R (R u104 (R Z2061 u102 102) 104) u120 120)⟩,⟨Z2827,Z6590,Z2827,Z2827⟩⟩,⟨⟨Z657,Z3840,Z7722,Z657⟩,⟨(R u91 Z1391 91),(R Z4718 u120 120),(R u91 Z1391 91),(R u91 Z1391 91)⟩,⟨(R u108 (R Z2275 u100 100) 108),(R Z5828 u120 120),(R u108 (R Z2275 u100 100) 108),(R u108 (R Z2275 u100 100) 108)⟩,⟨(R u121 Z2979 121),Z6804,(R u121 Z2979 121),(R u121 Z2979 121)⟩⟩,⟨⟨Z908,(R Z4146 u14 14),Z908,Z908⟩,⟨Z1541,(R Z4948 u120 120),Z1541,Z1541⟩,⟨Z2427,Z6106,Z2427,Z2427⟩,⟨Z3205,Z7107,Z3205,Z3205⟩⟩⟩,⟨⟨⟨Z139,Z3380,Z7282,Z139⟩,⟨(R u21 Z1104 21),Z4426,(R u21 Z1104 21),(R u21 Z1104 21)⟩,⟨Z1791,(R Z5375 u100 100),Z1791,Z1791⟩,⟨(R u52 Z2663 52),Z6457,(R u52 Z2663 52),(R u52 Z2663 52)⟩⟩,⟨⟨Z495,Z3639,Z7555,Z495⟩,⟨Z1244,Z4596,Z1244,Z1244⟩,⟨Z2136,(R Z5710 u100 100),Z2136,Z2136⟩,⟨(R Z2857 u120 120),Z6678,(R Z2857 u120 120),(R Z2857 u120 120)⟩⟩,⟨⟨Z724,Z3882,Z7760,Z724⟩,⟨(R u91 Z1424 91),(R (R Z4760 u8 8) u14 14),(R u91 Z1424 91),(R u91 Z1424 91)⟩,⟨(R u101 Z2317 101),(R Z5870 u120 120),(R u101 Z2317 101),(R u101 Z2317 101)⟩,⟨(R u108 Z3094 108),Z6838,(R u108 Z3094 108),(R u108 Z3094 108)⟩⟩,⟨⟨Z931,(R Z4186 u14 14),Z931,Z931⟩,⟨(R u27 Z1565 27),(R Z5082 u14 14),(R u27 Z1565 27),(R u27 Z1565 27)⟩,⟨(R u108 Z2467 108),Z6158,(R u108 Z2467 108),(R u108 Z2467 108)⟩,⟨Z3259,Z7131,Z3259,Z3259⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p39774 ok39774)
