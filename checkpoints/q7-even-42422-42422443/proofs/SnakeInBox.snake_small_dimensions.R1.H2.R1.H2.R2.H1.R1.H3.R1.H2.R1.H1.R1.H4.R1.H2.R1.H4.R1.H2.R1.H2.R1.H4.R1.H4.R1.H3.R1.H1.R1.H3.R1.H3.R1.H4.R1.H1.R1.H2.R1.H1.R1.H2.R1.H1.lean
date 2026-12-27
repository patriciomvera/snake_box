import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H3_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H2_R1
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
private def s26800 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 878297595049787416) (lf 57349) (lf 57349)) (node (lf 8560118009301034123428) (lf 1080990364875931676) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 6241820755) (lf 1062958375723958342) (lf 6241820755) (lf 6241820755)) (node (lf 2056371) (lf 1153042459476590672) (lf 2056371) (lf 2056371))) (node (node (lf 3288604687) (lf 1035935128222482476) (lf 3288604687) (lf 3288604687)) (node (lf 106114751783081) (lf 1144024268058640428) (lf 106114751783081) (lf 106114751783081)) (node (lf 53332690034775) (lf 1044912086343876620) (lf 53332690034775) (lf 53332690034775)) (lf 141304224719069)) (node (node (lf 2214830093) (lf 131955623100427) (lf 2214830093) (lf 2214830093)) (node (lf 4362559517) (lf 1026930679088971840) (lf 4362559517) (lf 4362559517)) (node (lf 13134604257418583777316) (lf 792718202181648410) (lf 13134604257418583777316) (lf 13134604257418583777316)) (lf 9482761497348356702400)) (node (node (lf 123708011454621) (lf 9371657643955939688476) (lf 123708011454621) (lf 123708011454621)) (node (lf 12027736550504854511682) (lf 1144052859924365436) (lf 12027736550504854511682) (lf 12027736550504854511682)) (node (lf 1941613) (lf 130852890460196) (lf 1941613) (lf 1941613)) (lf 3342667))) (node (node (node (lf 106501) (lf 878304192388087836) (lf 106501) (lf 106501)) (node (lf 7315234853) (lf 9298113863140357341214) (lf 7315234853) (lf 7315234853)) (node (lf 1108007568553853078) (lf 8781289767206029213708) (lf 1108007568553853078) (lf 1108007568553853078)) (lf 16712114357)) (node (node (lf 5704687641) (lf 1144021519413788718) (lf 5704687641) (lf 5704687641)) (node (lf 1532083) (lf 9298276000423524368428) (lf 1532083) (lf 1532083)) (node (lf 140202699579551) (lf 6493974567954688507918) (lf 140202699579551) (lf 140202699579551)) (lf 141304358887647)) (node (node (lf 120957017759884) (lf 131956428505155) (lf 120957017759884) (lf 120957017759884)) (node (lf 11658630516849915559964) (lf 1008923977697722454) (lf 11658630516849915559964) (lf 11658630516849915559964)) (node (lf 61029808136231) (lf 1153006175592775706) (lf 61029808136231) (lf 61029808136231)) (lf 3277077)) (node (node (lf 88253503491431971867082756) (lf 1080958479038251036) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 876635) (lf 1112485874513608718) (lf 876635) (lf 876635)) (node (lf 9298240007368015970476) (lf 1044931877553176624) (lf 9298240007368015970476) (lf 9298240007368015970476)) (lf 3277151))) (node (node (node (lf 13490135175) (lf 963877533244899358) (lf 13490135175) (lf 13490135175)) (node (lf 61027123601455) (lf 1026930677478359080) (lf 61027123601455) (lf 61027123601455)) (node (lf 6241869851) (lf 8191075021639542636556) (lf 6241869851) (lf 6241869851)) (lf 8658034793)) (node (node (lf 14429708439) (lf 954870335869190202) (lf 14429708439) (lf 14429708439)) (node (lf 1564851) (lf 1026930678283665460) (lf 1564851) (lf 1564851)) (node (lf 53332689952801) (lf 8560081961807954444302) (lf 53332689952801) (lf 53332689952801)) (lf 70926889590881)) (node (node (lf 122608365609119) (lf 138554572824700) (lf 122608365609119) (lf 122608365609119)) (node (lf 12819325103) (lf 8412679184486756958292) (lf 12819325103) (lf 12819325103)) (node (lf 66527500738601) (lf 127554087092256) (lf 66527500738601) (lf 66527500738601)) (lf 3408169)) (node (node (lf 3154452519) (lf 7822284264148849655836) (lf 3154452519) (lf 3154452519)) (node (lf 7315628109) (lf 135800424103968) (lf 7315628109) (lf 7315628109)) (node (lf 140203773452463) (lf 15570108496) (lf 140203773452463) (lf 140203773452463)) (lf 3178861))) (node (node (node (lf 112161730035853) (lf 1026927928699289640) (lf 112161730035853) (lf 112161730035853)) (node (lf 131403384938639) (lf 9372062974519473537064) (lf 131403384938639) (lf 131403384938639)) (node (lf 105181121531399715726917660) (lf 108861046964236) (lf 105181121531399715726917660) (lf 105181121531399715726917660)) (lf 16980598971)) (node (node (lf 102815008776339) (lf 1116999922857476160) (lf 102815008776339) (lf 102815008776339)) (node (lf 12416622761) (lf 8265096210403906191418) (lf 12416622761) (lf 12416622761)) (node (lf 140752589668572) (lf 9445624756539425865742) (lf 140752589668572) (lf 140752589668572)) (lf 141304358772929)) (node (node (lf 6509830175) (lf 8265105198911463276568) (lf 6509830175) (lf 6509830175)) (node (lf 141300197695665) (lf 1080989269927690336) (lf 141300197695665) (lf 141300197695665)) (node (lf 136905372803273) (lf 8191345248612301635616) (lf 136905372803273) (lf 136905372803273)) (lf 3326269)) (node (node (lf 10920940896786378440740) (lf 9150539909450900865052) (lf 10920940896786378440740) (lf 10920940896786378440740)) (node (lf 6375989263) (lf 1466448) (lf 6375989263) (lf 6375989263)) (node (lf 141303419314353) (lf 140753327095916) (lf 141303419314353) (lf 141303419314353)) (lf 3449251)))) (node (node (node (node (lf 155655) (lf 954870333587488792) (lf 155655) (lf 155655)) (node (lf 128654538801314) (lf 1144046257217454108) (lf 128654538801314) (lf 128654538801314)) (node (lf 14765695186) (lf 127555362160720) (lf 14765695186) (lf 14765695186)) (node (lf 2007157) (lf 1153043558988234832) (lf 2007157) (lf 2007157))) (node (node (lf 5436088333) (lf 1135014320024813612) (lf 5436088333) (lf 5436088333)) (node (lf 132503030833321) (lf 8265105209906579554348) (lf 132503030833321) (lf 132503030833321)) (node (lf 53332690001951) (lf 8191345237617185357836) (lf 53332690001951) (lf 53332690001951)) (lf 1153060609606975724)) (node (node (lf 6241394717) (lf 1135023667417153620) (lf 6241394717) (lf 6241394717)) (node (lf 8389091381) (lf 1080987068756918336) (lf 8389091381) (lf 8389091381)) (node (lf 134706081112293) (lf 120956614574106) (lf 134706081112293) (lf 134706081112293)) (lf 3178765)) (node (node (lf 1008911880453079192) (lf 8264898035527627112476) (lf 1008911880453079192) (lf 1008911880453079192)) (node (lf 7896134315035445444742) (lf 1112477078286237708) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 13429788191944845393964) (lf 1062939679261327396) (lf 13429788191944845393964) (lf 13429788191944845393964)) (lf 3260753))) (node (node (node (lf 4764852231) (lf 963877533110681628) (lf 4764852231) (lf 4764852231)) (node (lf 11879686285) (lf 1135039058096914462) (lf 11879686285) (lf 11879686285)) (node (lf 5839167513) (lf 84671790792716) (lf 5839167513) (lf 5839167513)) (lf 16443547861)) (node (node (lf 10182981059645553180690) (lf 109964250480692) (lf 10182981059645553180690) (lf 10182981059645553180690)) (node (lf 101167217918116) (lf 9150422825756193669166) (lf 101167217918116) (lf 101167217918116)) (node (lf 9371954918371161129118) (lf 8117288046444081840142) (lf 9371954918371161129118) (lf 9371954918371161129118)) (lf 9445881521099734106334)) (node (node (lf 52229017165839) (lf 1144037463741677664) (lf 52229017165839) (lf 52229017165839)) (node (lf 1564735) (lf 131956429357152) (lf 1564735) (lf 1564735)) (node (lf 131407277777063) (lf 8191093047033168429088) (lf 131407277777063) (lf 131407277777063)) (lf 3195163)) (node (node (lf 95119098552483) (lf 8264925057125391384604) (lf 95119098552483) (lf 95119098552483)) (node (lf 1794253) (lf 98415820800014) (lf 1794253) (lf 1794253)) (node (lf 69826438324327) (lf 8707854091473201627184) (lf 69826438324327) (lf 69826438324327)) (lf 3490145))) (node (node (node (lf 13423149190) (lf 131954482855966) (lf 13423149190) (lf 13423149190)) (node (lf 12819243183) (lf 8265096200508301541416) (lf 12819243183) (lf 12819243183)) (node (lf 14832853203) (lf 6493992581253686394892) (lf 14832853203) (lf 14832853203)) (lf 1153058410315284712)) (node (node (lf 204823) (lf 1035935129162006586) (lf 204823) (lf 204823)) (node (lf 2023615) (lf 1080980470881746996) (lf 2023615) (lf 2023615)) (node (lf 6510321697) (lf 9530114062) (lf 6510321697) (lf 6510321697)) (lf 14167680482238421467232)) (node (node (lf 122606218043535) (lf 1144050657881211000) (lf 122606218043535) (lf 122606218043535)) (node (lf 17114325167) (lf 9298167936022699835476) (lf 17114325167) (lf 17114325167)) (node (lf 136905372803303) (lf 891800692518862880) (lf 136905372803303) (lf 136905372803303)) (lf 3522857)) (node (node (lf 15503532199) (lf 9150449837458353291292) (lf 15503532199) (lf 15503532199)) (node (lf 14832738445) (lf 11006271524) (lf 14832738445) (lf 14832738445)) (node (lf 9372026984762365821102) (lf 122060555403356) (lf 9372026984762365821102) (lf 9372026984762365821102)) (lf 3309933))) (node (node (node (lf 5301854223) (lf 1135014319756378152) (lf 5301854223) (lf 5301854223)) (node (lf 26941189365801) (lf 7822230229749414133804) (lf 26941189365801) (lf 26941189365801)) (node (lf 123709890977949) (lf 127552744914956) (lf 123709890977949) (lf 123709890977949)) (lf 16846119099)) (node (node (lf 981886983952629915) (lf 117661167542358) (lf 981886983952629915) (lf 981886983952629915)) (node (lf 12953526425) (lf 9371900854828492554298) (lf 12953526425) (lf 12953526425)) (node (lf 140752589668512) (lf 1062927584633421838) (lf 140752589668512) (lf 140752589668512)) (lf 141304224686305)) (node (node (lf 4362346521) (lf 9150593950447406153752) (lf 4362346521) (lf 4362346521)) (node (lf 1153027620231119024) (lf 1117024664016584800) (lf 1153027620231119024) (lf 1153027620231119024)) (node (lf 9150666052579048063144) (lf 9445732852826087604256) (lf 9150666052579048063144) (lf 9150666052579048063144)) (lf 3473729)) (node (node (lf 11342766245) (lf 1080981568782778396) (lf 11342766245) (lf 11342766245)) (node (lf 13893165199) (lf 14899634270) (lf 13893165199) (lf 13893165199)) (node (lf 1153054011731804336) (lf 1071965570347958342) (lf 1153054011731804336) (lf 1153054011731804336)) (lf 3219847)))) (node (node (node (node (lf 548883) (lf 131954482806808) (lf 548883) (lf 548883)) (node (lf 1417261) (lf 8264916051025648255006) (lf 1417261) (lf 1417261)) (node (lf 1761367) (lf 5903597691702104670220) (lf 1761367) (lf 1761367)) (node (lf 8121131061) (lf 9445732885811436437596) (lf 8121131061) (lf 8121131061))) (node (node (lf 1204243) (lf 109964250431534) (lf 1204243) (lf 1204243)) (node (lf 1080961229026328744) (lf 1080987067414741036) (lf 1080961229026328744) (lf 1080961229026328744)) (node (lf 105785658228184424664186958) (lf 8560289126291302236172) (lf 105785658228184424664186958) (lf 105785658228184424664186958)) (lf 1153060609204256988)) (node (node (lf 6241361933) (lf 1035945575126450262) (lf 6241361933) (lf 6241361933)) (node (lf 4362510381) (lf 9298194946625347829824) (lf 4362510381) (lf 4362510381)) (node (lf 1099008067021611234) (lf 140747824168986) (lf 1099008067021611234) (lf 1099008067021611234)) (lf 3293453)) (node (node (lf 1351843) (lf 9150341751067296202780) (lf 1351843) (lf 1351843)) (node (lf 15638012103) (lf 12013633548) (lf 15638012103) (lf 15638012103)) (node (lf 132507057823949) (lf 120958090969136) (lf 132507057823949) (lf 132507057823949)) (lf 3195229))) (node (node (node (lf 1237127) (lf 1135014318951071772) (lf 1237127) (lf 1237127)) (node (lf 15906218125) (lf 7084360464600666636328) (lf 15906218125) (lf 15906218125)) (node (lf 8120967253) (lf 8191048000041778364428) (lf 8120967253) (lf 8120967253)) (lf 991351)) (node (node (lf 5838725143) (lf 1026927929504596020) (lf 5838725143) (lf 5838725143)) (node (lf 466983) (lf 1144046258425413678) (lf 466983) (lf 466983)) (node (lf 6510338141) (lf 9445453619753585475598) (lf 6510338141) (lf 6510338141)) (lf 9408965512754617893054)) (node (node (lf 88521357615255) (lf 1117018065000661092) (lf 88521357615255) (lf 88521357615255)) (node (lf 4228341791) (lf 1144039663100477540) (lf 4228341791) (lf 4228341791)) (node (lf 9076870068535266394278) (lf 8117360113933724549152) (lf 9076870068535266394278) (lf 9076870068535266394278)) (lf 3326235)) (node (node (lf 125905692598437) (lf 9297942725255005323292) (lf 125905692598437) (lf 125905692598437)) (node (lf 1925327) (lf 12013748250) (lf 1925327) (lf 1925327)) (node (lf 13503584176538449985582) (lf 120959567364166) (lf 13503584176538449985582) (lf 13503584176538449985582)) (lf 3457381))) (node (node (node (lf 122891) (lf 878297596123529256) (lf 122891) (lf 122891)) (node (lf 131403519221927) (lf 9150548923247225389096) (lf 131403519221927) (lf 131403519221927)) (node (lf 14698569883) (lf 9445471633052583362572) (lf 14698569883) (lf 14698569883)) (lf 1153058410315186360)) (node (node (lf 101165808427158) (lf 1144021520219095098) (lf 101165808427158) (lf 101165808427158)) (node (lf 3825639465) (lf 9298167918430513791028) (lf 3825639465) (lf 3825639465)) (node (lf 8657838161) (lf 129751902421006) (lf 8657838161) (lf 8657838161)) (lf 141304359002353)) (node (node (lf 8191210140627843104918) (lf 1080962876816392216) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 8657575985) (lf 9298276022413756923988) (lf 8657575985) (lf 8657575985)) (node (lf 136904835915945) (lf 8781541979780278698016) (lf 136904835915945) (lf 136904835915945)) (lf 3211569)) (node (node (lf 15503581351) (lf 1026930676673052700) (lf 15503581351) (lf 15503581351)) (node (lf 5436465223) (lf 12013928496) (lf 5436465223) (lf 5436465223)) (node (lf 141303419363565) (lf 140752253354076) (lf 141303419363565) (lf 141303419363565)) (lf 3482023))) (node (node (node (lf 95668115988614) (lf 878304193461829676) (lf 95668115988614) (lf 95668115988614)) (node (lf 4362477615) (lf 8264979109117012951084) (lf 4362477615) (lf 4362477615)) (node (lf 139103053717661) (lf 891789697402585100) (lf 139103053717661) (lf 139103053717661)) (lf 70926889492573)) (node (node (lf 2214830107) (lf 16107765955) (lf 2214830107) (lf 2214830107)) (node (lf 16711622809) (lf 8486511182484352008250) (lf 16711622809) (lf 16711622809)) (node (lf 15772459235) (lf 9445723835731228196878) (lf 15772459235) (lf 15772459235)) (lf 141303956250817)) (node (node (lf 88521357631641) (lf 6346391615862070296604) (lf 88521357631641) (lf 88521357631641)) (node (lf 1153027619828400288) (lf 9372063005305799114848) (lf 1153027619828400288) (lf 1153027619828400288)) (node (lf 8255299691) (lf 8117360116132747804708) (lf 8255299691) (lf 8255299691)) (lf 3211591)) (node (node (lf 11879653541) (lf 1080987066340999196) (lf 11879653541) (lf 11879653541)) (node (lf 1071978770998018190) (lf 15839158380) (lf 1071978770998018190) (lf 1071978770998018190)) (node (lf 2023669) (lf 8781641079862801956934) (lf 2023669) (lf 2023669)) (lf 3441023)))) (node (node (node (node (lf 1335443) (lf 878288799225069596) (lf 1335443) (lf 1335443)) (node (lf 3288702989) (lf 7822257243650597011486) (lf 3288702989) (lf 3288702989)) (node (lf 122609976533143) (lf 639588118269378572) (lf 122609976533143) (lf 122609976533143)) (lf 7852433461)) (node (node (lf 14161240211) (lf 1035935128356700206) (lf 14161240211) (lf 14161240211)) (node (lf 434227) (lf 9298185928430976794668) (lf 434227) (lf 434227)) (node (lf 140202833862871) (lf 84671925010446) (lf 140202833862871) (lf 140202833862871)) (lf 115457138711704186634747966)) (node (node (lf 121506840682637) (lf 1144031966183538774) (lf 121506840682637) (lf 121506840682637)) (node (lf 8389140525) (lf 1008922878186094676) (lf 8389140525) (lf 8389140525)) (node (lf 1099008067021611172) (lf 999883785980477466) (lf 1099008067021611172) (lf 1099008067021611172)) (lf 3490065)) (node (node (lf 29140078370853) (lf 7822194192156302082076) (lf 29140078370853) (lf 29140078370853)) (node (lf 876621) (lf 1112510063635562508) (lf 876621) (lf 876621)) (node (lf 139104127590573) (lf 130853695766576) (lf 139104127590573) (lf 139104127590573)) (lf 3342685))) (node (node (node (lf 11208351879) (lf 878300893987373086) (lf 11208351879) (lf 11208351879)) (node (lf 130303739076749) (lf 9150422822457658785832) (lf 130303739076749) (lf 130303739076749)) (node (lf 1549291054145634328) (lf 87970325725196) (lf 1549291054145634328) (lf 1549291054145634328)) (lf 2089207)) (node (node (lf 14429659287) (lf 1135014320561684532) (lf 14429659287) (lf 14429659287)) (node (lf 1564857) (lf 1080969475765305396) (lf 1564857) (lf 1564857)) (node (lf 6510338129) (lf 7305703364793423233038) (lf 6510338129) (lf 6510338129)) (lf 70927023841345)) (node (node (lf 88521357582479) (lf 1117019164512288870) (lf 88521357582479) (lf 88521357582479)) (node (lf 12953575611) (lf 139654084493438) (lf 12953575611) (lf 12953575611)) (node (lf 1908841) (lf 108862389141536) (lf 1908841) (lf 1908841)) (lf 3195173)) (node (node (lf 1026915284316102818) (lf 8264979100320919928860) (lf 1026915284316102818) (lf 1026915284316102818)) (node (lf 1053962173398220994) (lf 16577200160) (lf 1053962173398220994) (lf 1053962173398220994)) (node (lf 140203907735783) (lf 130855172161606) (lf 140203907735783) (lf 140203907735783)) (lf 3539303))) (node (node (node (lf 81000834017453136196747268) (lf 109964250382376) (lf 81000834017453136196747268) (lf 81000834017453136196747268)) (node (lf 11745419407) (lf 1080990365681238056) (lf 11745419407) (lf 11745419407)) (node (lf 53332555767837) (lf 8117360102938608271372) (lf 53332555767837) (lf 53332555767837)) (lf 8523833403)) (node (node (lf 85232590831888008332066826) (lf 1008913531800387648) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 8120705081) (lf 9372062981116543303732) (lf 8120705081) (lf 8120705081)) (node (lf 141302345490653) (lf 8117459183229922230286) (lf 141302345490653) (lf 141302345490653)) (lf 141304358969569)) (node (node (lf 2214846493) (lf 7896161310237346398232) (lf 2214846493) (lf 2214846493)) (node (lf 106115691323553) (lf 1080987070233313366) (lf 106115691323553) (lf 106115691323553)) (node (lf 132506789388457) (lf 1044923081460154400) (lf 132506789388457) (lf 132506789388457)) (lf 3359035)) (node (node (lf 57727649128485) (lf 1144024266984898588) (lf 57727649128485) (lf 57727649128485)) (node (lf 6375989319) (lf 1112516663121346608) (lf 6375989319) (lf 6375989319)) (node (lf 141303419363505) (lf 140752387571806) (lf 141303419363505) (lf 141303419363505)) (lf 3252619))) (node (node (node (lf 927837191354310790) (lf 963877534184423468) (lf 927837191354310790) (lf 927837191354310790)) (node (lf 11215908654132681343016) (lf 9298023798844391161900) (lf 11215908654132681343016) (lf 11215908654132681343016)) (node (lf 9298167940976811278492) (lf 8781541968785162420236) (lf 9298167940976811278492) (lf 9298167940976811278492)) (lf 141304224768237)) (node (node (lf 6241361947) (lf 963886881576763476) (lf 6241361947) (lf 6241361947)) (node (lf 16845856923) (lf 9371954898024021098554) (lf 16845856923) (lf 16845856923)) (node (lf 59930430971941) (lf 720660608143589402) (lf 59930430971941) (lf 59930430971941)) (lf 9482770506747171700928)) (node (node (lf 123705863954585) (lf 8264852999531353325596) (lf 123705863954585) (lf 123705863954585)) (node (lf 1728707) (lf 1144046262049292388) (lf 1728707) (lf 1728707)) (node (lf 16846282987) (lf 120957285662756) (lf 16846282987) (lf 16846282987)) (lf 3162443)) (node (node (lf 12416589993) (lf 8486529180390187106332) (lf 12416589993) (lf 12416589993)) (node (lf 14430150867) (lf 17181335680) (lf 14430150867) (lf 14430150867)) (node (lf 2007219) (lf 8781713137456840015942) (lf 2007219) (lf 2007219)) (lf 107214463729675))))) (node (node (node (node (node (lf 155653) (lf 878304192119652376) (lf 155653) (lf 155653)) (node (lf 12550791341) (lf 9150620974244193681436) (lf 12550791341) (lf 12550791341)) (node (lf 761941) (lf 1112518863621029958) (lf 761941) (lf 761941)) (node (lf 1859763) (lf 1044957166320730192) (lf 1859763) (lf 1859763))) (node (node (lf 5436088335) (lf 131952938606636) (lf 5436088335) (lf 5436088335)) (node (lf 132503030849705) (lf 1080980470344876076) (lf 132503030849705) (lf 132503030849705)) (node (lf 69825498701915) (lf 1062926485121794060) (lf 69825498701915) (lf 69825498701915)) (lf 141304224653533)) (node (node (lf 270365) (lf 131955623100483) (lf 270365) (lf 270365)) (node (lf 8389140539) (lf 1144024269400817728) (lf 8389140539) (lf 8389140539)) (node (lf 130307766132963) (lf 8117360110635189665818) (lf 130307766132963) (lf 130307766132963)) (lf 3318163)) (node (node (lf 123708011454617) (lf 6420223628153316507676) (lf 123708011454617) (lf 123708011454617)) (node (lf 12027664488512300269574) (lf 639588116323221516) (lf 12027664488512300269574) (lf 12027664488512300269574)) (node (lf 68726792429613) (lf 891802891542118436) (lf 68726792429613) (lf 68726792429613)) (lf 3178833))) (node (node (node (lf 2483134469) (lf 878307490923020316) (lf 2483134469) (lf 2483134469)) (node (lf 59926403915789) (lf 8486511167091189219358) (lf 59926403915789) (lf 59926403915789)) (node (lf 9076798001593970114710) (lf 9445372553860781031436) (lf 9076798001593970114710) (lf 9076798001593970114710)) (lf 16980549861)) (node (node (lf 5704687645) (lf 878304193998700596) (lf 5704687645) (lf 5704687645)) (node (lf 1466531) (lf 9372062976718496792620) (lf 1466531) (lf 1466531)) (node (lf 9371954918371161194702) (lf 87970459942926) (lf 9371954918371161194702) (lf 9371954918371161194702)) (lf 141304358756543)) (node (node (lf 1302559) (lf 131956429316192) (lf 1302559) (lf 1302559)) (node (lf 11658900736126495326236) (lf 1035945575461994582) (lf 11658900736126495326236) (lf 11658900736126495326236)) (node (lf 108203214782563847118798886) (lf 6493992592248802672672) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (lf 3293461)) (node (node (lf 88255274414894044227608610) (lf 9150359765465805717532) (lf 88255274414894044227608610) (lf 88255274414894044227608610)) (node (lf 99740291233317385855844362) (lf 12013649934) (lf 99740291233317385855844362) (lf 99740291233317385855844362)) (node (lf 9298226494919463764140) (lf 1062946276331094064) (lf 9298226494919463764140) (lf 9298226494919463764140)) (lf 3293535))) (node (node (node (lf 13490266265) (lf 1008913529518686238) (lf 13490266265) (lf 13490266265)) (node (lf 11142112670088899641358) (lf 131954818482216) (lf 11142112670088899641358) (lf 11142112670088899641358)) (node (lf 8255168603) (lf 8560009903114404757516) (lf 8255168603) (lf 8255168603)) (lf 113643749955258445950943288)) (node (node (lf 14429642887) (lf 963877535123947578) (lf 14429642887) (lf 14429642887)) (node (lf 1466535) (lf 1035937877538422836) (lf 1466535) (lf 1466535)) (node (lf 70925010329633) (lf 8707655914397899292686) (lf 70925010329633) (lf 70925010329633)) (lf 70926889590849)) (node (node (lf 87421577519247) (lf 139654083887171) (lf 87421577519247) (lf 87421577519247)) (node (lf 12819325087) (lf 9150548947436481200212) (lf 12819325087) (lf 12819325087)) (node (lf 1621361843598311524) (lf 129753110380576) (lf 1621361843598311524) (lf 1621361843598311524)) (lf 3424553)) (node (node (lf 6912548903) (lf 7896071240443822080028) (lf 6912548903) (lf 6912548903)) (node (lf 6241755149) (lf 1112510064977739808) (lf 6241755149) (lf 6241755149)) (node (lf 9372026984762366017742) (lf 15838576720) (lf 9372026984762366017742) (lf 9372026984762366017742)) (lf 3195245))) (node (node (node (lf 112161730035853) (lf 1035935127954047016) (lf 112161730035853) (lf 112161730035853)) (node (lf 131404458745999) (lf 6862999537914772619308) (lf 131404458745999) (lf 131404458745999)) (node (lf 105181121517887267174711324) (lf 9395896332) (lf 105181121517887267174711324) (lf 105181121517887267174711324)) (lf 17114816747)) (node (node (lf 120409073901723) (lf 1135014321366990912) (lf 120409073901723) (lf 120409073901723)) (node (lf 12416622745) (lf 1080980471284400186) (lf 12416622745) (lf 12416622745)) (node (lf 123709958095008) (lf 990869989521752078) (lf 123709958095008) (lf 123709958095008)) (lf 141304224751857)) (node (node (lf 2214830105) (lf 9150548914451132366872) (lf 2214830105) (lf 2214830105)) (node (lf 141300197695649) (lf 9298185957018279116896) (lf 141300197695649) (lf 141300197695649)) (node (lf 136905372803241) (lf 8560280130087163756576) (lf 136905372803241) (lf 136905372803241)) (lf 3350935)) (node (node (lf 10920940896786848227366) (lf 9298113862040845713436) (lf 10920940896786848227366) (lf 10920940896786848227366)) (node (lf 7449731087) (lf 974928) (lf 7449731087) (lf 7449731087)) (node (lf 1153054011731837160) (lf 990900775847329862) (lf 1153054011731837160) (lf 1153054011731837160)) (lf 3473785)))) (node (node (node (node (lf 286727) (lf 963877532842246168) (lf 286727) (lf 286727)) (node (lf 128655344124076) (lf 9298275991627431346204) (lf 128655344124076) (lf 128655344124076)) (node (lf 16376307922) (lf 135805256138832) (lf 16376307922) (lf 16376307922)) (node (lf 8389599349) (lf 1153049056546455632) (lf 8389599349) (lf 8389599349))) (node (node (lf 5436219405) (lf 1144021519279570988) (lf 5436219405) (lf 5436219405)) (node (lf 132504104607917) (lf 9371909854331165917228) (lf 132504104607917) (lf 132504104607917)) (node (lf 69825498701903) (lf 8560280119092047478796) (lf 69825498701903) (lf 69825498701903)) (lf 1153060609606975708)) (node (node (lf 237581) (lf 1144030866671910996) (lf 237581) (lf 237581)) (node (lf 3959791645) (lf 9150593972437638709312) (lf 3959791645) (lf 3959791645)) (node (lf 130307766132901) (lf 122056126218266) (lf 130307766132901) (lf 130307766132901)) (lf 3195149)) (node (node (lf 1008911880453062808) (lf 8412471988117571960860) (lf 1008911880453062808) (lf 1008911880453062808)) (node (lf 8486430125394151096454) (lf 806234502648332300) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 13429788191944442740780) (lf 1071946878650286116) (lf 13429788191944442740780) (lf 13429788191944442740780)) (lf 3293521))) (node (node (node (lf 4764917767) (lf 1008913529384468508) (lf 4764917767) (lf 4764917767)) (node (lf 15906250925) (lf 1144046257351671838) (lf 15906250925) (lf 15906250925)) (node (lf 8120967255) (lf 7305604284502109274124) (lf 8120967255) (lf 8120967255)) (lf 16443547829)) (node (node (lf 10182981059645553131524) (lf 954870335466537012) (lf 10182981059645553131524) (lf 10182981059645553131524)) (node (lf 134152768102578) (lf 1026930677881012270) (lf 134152768102578) (lf 134152768102578)) (node (lf 9371954918370892693662) (lf 8191075022739054264334) (lf 9371954918370892693662) (lf 9371954918370892693662)) (lf 9445881521099734106302)) (node (node (lf 52228882915351) (lf 1035953271707844708) (lf 52228882915351) (lf 52228882915351)) (node (lf 4362592315) (lf 1144037464077221984) (lf 4362592315) (lf 4362592315)) (node (lf 128108608413863) (lf 96767761055776) (lf 128108608413863) (lf 128108608413863)) (lf 3244315)) (node (node (lf 99517145063587) (lf 8412499009715336232988) (lf 99517145063587) (lf 99517145063587)) (node (lf 1925325) (lf 135799216144398) (lf 1925325) (lf 1925325)) (node (lf 69826438291503) (lf 8560289146082511536176) (lf 69826438291503) (lf 69826438291503)) (lf 3514795))) (node (node (node (lf 109962438312070) (lf 1116999920575774750) (lf 109962438312070) (lf 109962438312070)) (node (lf 11879702671) (lf 9150539916047970631720) (lf 11879702671) (lf 11879702671)) (node (lf 16846135515) (lf 90169349013516) (lf 16846135515) (lf 16846135515)) (lf 9445854497302812360888)) (node (node (lf 270361) (lf 131954483085370) (lf 270361) (lf 270361)) (node (lf 2023591) (lf 8486511179185817124916) (lf 2023591) (lf 2023591)) (node (lf 70925010313297) (lf 120955809267726) (lf 70925010313297) (lf 70925010313297)) (lf 14167680482238421270592)) (node (node (lf 122608365592719) (lf 1144052856904466556) (lf 122608365592719) (lf 122608365592719)) (node (lf 17114325151) (lf 1080989269122383956) (lf 17114325151) (lf 17114325151)) (node (lf 132506789404873) (lf 8117459193125526880288) (lf 132506789404873) (lf 132506789404873)) (lf 3359023)) (node (node (lf 11745419427) (lf 9298023790048298139676) (lf 11745419427) (lf 11745419427)) (node (lf 15906480269) (lf 12013830180) (lf 15906480269) (lf 15906480269)) (node (lf 9372026984762097385646) (lf 127558113624156) (lf 9372026984762097385646) (lf 9372026984762097385646)) (lf 3342701))) (node (node (node (lf 5301985295) (lf 1144021519011135528) (lf 5301985295) (lf 5301985295)) (node (lf 3288719405) (lf 8412526040109193527340) (lf 3288719405) (lf 3288719405)) (node (lf 139103322218709) (lf 129751768203276) (lf 139103322218709) (lf 139103322218709)) (lf 9372081034554964132026)) (node (node (lf 981886983818403986) (lf 123158725681248) (lf 981886983818403986) (lf 981886983818403986)) (node (lf 16711688377) (lf 8265105217603160948794) (lf 16711688377) (lf 16711688377)) (node (lf 140752589652128) (lf 1071934784022380558) (lf 140752589652128) (lf 140752589652128)) (lf 141304224686273)) (node (node (lf 6509830169) (lf 1080990364607496216) (lf 6509830169) (lf 6509830169)) (node (lf 1153027620231119008) (lf 1135039062526099552) (lf 1153027620231119008) (lf 1153027620231119008)) (node (lf 9150666052579047833768) (lf 9445804910420125663264) (lf 9150666052579047833768) (lf 9150666052579047833768)) (lf 3522881)) (node (node (lf 11879653543) (lf 9150548916650155622428) (lf 11879653543) (lf 11879653543)) (node (lf 16040845519) (lf 16577708126) (lf 16040845519) (lf 16040845519)) (node (lf 1153054011597586608) (lf 1153030364848586822) (lf 1153054011597586608) (lf 1153054011597586608)) (lf 3416479)))) (node (node (node (node (lf 1204359) (lf 1116999920173121560) (lf 1204359) (lf 1204359)) (node (lf 3288703013) (lf 9371720695450234617886) (lf 3288703013) (lf 3288703013)) (node (lf 5839151175) (lf 6493893502061884063756) (lf 5839151175) (lf 5839151175)) (lf 8389566565)) (node (node (lf 221203) (lf 954870335063883822) (lf 221203) (lf 221203)) (node (lf 1080969475564880044) (lf 9298167914032467279916) (lf 1080969475564880044) (lf 1080969475564880044)) (node (lf 105784551419033653416149022) (lf 8707863078881247084556) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (lf 2089087)) (node (node (lf 88521223397517) (lf 131955758227542) (lf 88521223397517) (lf 88521223397517)) (node (lf 4362510365) (lf 1117024661869101120) (lf 4362510365) (lf 4362510365)) (node (lf 1062977070778040484) (lf 891797393983979546) (lf 1062977070778040484) (lf 1062977070778040484)) (lf 3326221)) (node (node (lf 1368227) (lf 9297915703657241051164) (lf 1368227) (lf 1368227)) (node (lf 15570903238) (lf 16577036300) (lf 15570903238) (lf 15570903238)) (node (lf 132507057823917) (lf 122057602613296) (lf 132507057823917) (lf 132507057823917)) (lf 3244381))) (node (node (node (lf 1368199) (lf 1144021518205829148) (lf 1368199) (lf 1368199)) (node (lf 97318390243469) (lf 9297969753449839362088) (lf 97318390243469) (lf 97318390243469)) (node (lf 6510256153) (lf 8559982881516640485388) (lf 6510256153) (lf 6510256153)) (lf 1040503)) (node (node (lf 10268893331) (lf 1035935128759353396) (lf 10268893331) (lf 10268893331)) (node (lf 516135) (lf 8264979113515059462196) (lf 516135) (lf 516135)) (node (lf 53332690051153) (lf 90169483231246) (lf 53332690051153) (lf 53332690051153)) (lf 2105473)) (node (node (lf 88521357615247) (lf 1135032463510175844) (lf 88521357615247) (lf 88521357615247)) (node (lf 8523341883) (lf 1144040762612105318) (lf 8523341883) (lf 8523341883)) (node (lf 9076843046387410583718) (lf 8191147090228696973344) (lf 9076843046387410583718) (lf 9076843046387410583718)) (lf 3440927)) (node (node (lf 125906229469349) (lf 900818891990007836) (lf 125906229469349) (lf 125906229469349)) (node (lf 1794243) (lf 16577151002) (lf 1794243) (lf 1794243)) (node (lf 13503584176538181550126) (lf 122059079008326) (lf 13503584176538181550126) (lf 13503584176538181550126)) (lf 3539301))) (node (node (node (lf 221195) (lf 878300894658461736) (lf 221195) (lf 221195)) (node (lf 105015240155279) (lf 9150593959243499175976) (lf 105015240155279) (lf 105015240155279)) (node (lf 16846119067) (lf 96766418878476) (lf 16846119067) (lf 16846119067)) (lf 2056315)) (node (node (lf 1269787) (lf 109964250579008) (lf 1269787) (lf 1269787)) (node (lf 3825639449) (lf 9371954894725486215220) (lf 3825639449) (lf 3825639449)) (node (lf 6510223393) (lf 130851414065166) (lf 6510223393) (lf 6510223393)) (lf 141304359002337)) (node (node (lf 8191210140627843104910) (lf 1080966175351324696) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 8657575969) (lf 9372081013107238862932) (lf 8657575969) (lf 8657575969)) (node (lf 128108608430249) (lf 9445624766435030515744) (lf 128108608430249) (lf 128108608430249)) (lf 3359031)) (node (node (lf 8486285992611741450374) (lf 131954818383900) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 6376005711) (lf 16577331248) (lf 6376005711) (lf 6376005711)) (node (lf 132507192107185) (lf 127558247841886) (lf 132507192107185) (lf 132507192107185)) (lf 3359091))) (node (node (node (lf 113260302033030) (lf 878307491996762156) (lf 113260302033030) (lf 113260302033030)) (node (lf 3288703017) (lf 9297996777246626889772) (lf 3288703017) (lf 3288703017)) (node (lf 9298167940976811344076) (lf 8117459182130410602508) (lf 9298167940976811344076) (lf 9298167940976811344076)) (lf 8658067565)) (node (node (lf 2214830107) (lf 136352865214584) (lf 2214830107) (lf 2214830107)) (node (lf 1531963) (lf 1080987068354265146) (lf 1531963) (lf 1531963)) (node (lf 15504007331) (lf 8560289127390813863950) (lf 15504007331) (lf 15504007331)) (lf 141303956119745)) (node (node (lf 106113677910173) (lf 900806797361922076) (lf 106113677910173) (lf 106113677910173)) (node (lf 1597507) (lf 9372081019704308629600) (lf 1597507) (lf 1597507)) (node (lf 16040960235) (lf 8707655926492527198244) (lf 16040960235) (lf 16040960235)) (lf 3227975)) (node (node (lf 128104984289445) (lf 9150593952646429409308) (lf 128104984289445) (lf 128104984289445)) (node (lf 6510223439) (lf 16577822828) (lf 6510223439) (lf 6510223439)) (node (lf 2056437) (lf 9445723866517553774662) (lf 2056437) (lf 2056437)) (lf 3506559)))) (node (node (node (node (lf 1597587) (lf 878294296783290396) (lf 1597587) (lf 1597587)) (node (lf 7315267629) (lf 8264979101420431556638) (lf 7315267629) (lf 7315267629)) (node (lf 1108007568553951430) (lf 8117206980551277395980) (lf 1108007568553951430) (lf 1108007568553951430)) (lf 16980582645)) (node (node (lf 945853788618670227) (lf 131954482987054) (lf 945853788618670227) (lf 945853788618670227)) (node (lf 483379) (lf 1117024660526923820) (lf 483379) (lf 483379)) (node (lf 123710025162911) (lf 7305604285601620901902) (lf 123710025162911) (lf 123710025162911)) (lf 115457138711704186634616894)) (node (node (lf 87971467575436) (lf 1026943873429831776) (lf 87971467575436) (lf 87971467575436)) (node (lf 8389140509) (lf 131955624050772) (lf 8389140509) (lf 8389140509)) (node (lf 1892455) (lf 1044919782925271066) (lf 1892455) (lf 1892455)) (lf 3178773)) (node (node (lf 55528357437477) (lf 7895981168451274506268) (lf 55528357437477) (lf 55528357437477)) (node (lf 745551) (lf 806234502782550030) (lf 745551) (lf 745551)) (node (lf 9298240007368016167116) (lf 140749300564016) (lf 9298240007368016167116) (lf 9298240007368016167116)) (lf 3162463))) (node (node (node (lf 13355835527) (lf 878307491057238046) (lf 13355835527) (lf 13355835527)) (node (lf 1062946280693858444) (lf 8412580081105698816040) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 1549304248956272664) (lf 7305631306099873546252) (lf 1549304248956272664) (lf 1549304248956272664)) (lf 2023655)) (node (node (lf 10671546515) (lf 1144021519816441908) (lf 10671546515) (lf 10671546515)) (node (lf 1515687) (lf 9298023803242437673012) (lf 1515687) (lf 1515687)) (node (lf 8657838175) (lf 792711605111881742) (lf 8657838175) (lf 8657838175)) (lf 70927023808609)) (node (node (lf 122606352326807) (lf 1135033563021803622) (lf 122606352326807) (lf 122606352326807)) (node (lf 12953575599) (lf 1144050658216755320) (lf 12953575599) (lf 12953575599)) (node (lf 66527500755045) (lf 10738073632) (lf 66527500755045) (lf 66527500755045)) (lf 3227941)) (node (node (lf 1026919682362613922) (lf 8412553052910864777244) (lf 1026919682362613922) (lf 1026919682362613922)) (node (lf 6241787981) (lf 87966299349024) (lf 6241787981) (lf 6241787981)) (node (lf 132507192058031) (lf 140750776959046) (lf 132507192058031) (lf 132507192058031)) (lf 3228009))) (node (node (node (lf 11544002701) (lf 954870334661230632) (lf 11544002701) (lf 11544002701)) (node (lf 12819226767) (lf 1117024660258488360) (lf 12819226767) (lf 12819226767)) (node (lf 68725718556701) (lf 8191147079233580695564) (lf 68725718556701) (lf 68725718556701)) (lf 17114833147)) (node (node (lf 85232590957989897477251082) (lf 1026927930309902400) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 8120639529) (lf 8265006138411358617658) (lf 8120639529) (lf 8120639529)) (node (lf 123710025212065) (lf 8191246159524894654478) (lf 123710025212065) (lf 123710025212065)) (lf 141304358969537)) (node (node (lf 2214846489) (lf 8265096191712208519192) (lf 2214846489) (lf 2214846489)) (node (lf 141300197744817) (lf 9150593984532266614870) (lf 141300197744817) (lf 141300197744817)) (node (lf 136904835899593) (lf 1062937480238071840) (lf 136904835899593) (lf 136904835899593)) (lf 3244349)) (node (node (lf 57728185999397) (lf 8265096193911231774748) (lf 57728185999397) (lf 57728185999397)) (node (lf 7449731143) (lf 13289021510) (lf 7449731143) (lf 7449731143)) (node (lf 141303419347177) (lf 129757942218856) (lf 141303419347177) (lf 141303419347177)) (lf 3375481))) (node (node (node (lf 2214715405) (lf 1008900880973791243) (lf 2214715405) (lf 2214715405)) (node (lf 97318524526761) (lf 9371810775139363586092) (lf 97318524526761) (lf 97318524526761)) (node (lf 9298154428528259072156) (lf 9445624755439914237964) (lf 9298154428528259072156) (lf 9298154428528259072156)) (lf 141304224768221)) (node (node (lf 1946378253) (lf 1008922877850550356) (lf 1946378253) (lf 1946378253)) (node (lf 1126004372998078618) (lf 1117024661466447930) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 13134604257418583777378) (lf 8117288053041151606810) (lf 13134604257418583777378) (lf 13134604257418583777378)) (lf 9482770506747171569856)) (node (node (lf 123708011454623) (lf 8412426952121298173980) (lf 123708011454623) (lf 123708011454623)) (node (lf 1859779) (lf 1117024664419237990) (lf 1859779) (lf 1859779)) (node (lf 1958123) (lf 122056797306916) (lf 1958123) (lf 1958123)) (lf 3195211)) (node (node (lf 128105521225897) (lf 9150611967044938924060) (lf 128105521225897) (lf 128105521225897)) (node (lf 14698602707) (lf 135802974240838) (lf 14698602707) (lf 14698602707)) (node (lf 2056439) (lf 9445795924111591833670) (lf 2056439) (lf 2056439)) (lf 878287699444989976))))) (node (node (node (node (node (lf 286725) (lf 878307490654584856) (lf 286725) (lf 286725)) (node (lf 15772016813) (lf 1117024659453181980) (lf 15772016813) (lf 15772016813)) (node (lf 958549) (lf 120958292295760) (lf 958549) (lf 958549)) (node (lf 1728691) (lf 1062971565098647632) (lf 1728691) (lf 1728691))) (node (node (lf 5436219407) (lf 131954482970668) (lf 5436219407) (lf 5436219407)) (node (lf 132504104607919) (lf 9150539918246993887276) (lf 132504104607919) (lf 132504104607919)) (node (lf 53332690034719) (lf 1071933684510752780) (lf 53332690034719) (lf 53332690034719)) (lf 139104664527069)) (node (node (lf 6241394717) (lf 131955624009812) (lf 6241394717) (lf 6241394717)) (node (lf 3959857197) (lf 1080980471687053376) (lf 3959857197) (lf 3959857197)) (node (lf 128108474425509) (lf 8191147086930162090010) (lf 128108474425509) (lf 128108474425509)) (lf 3547567)) (node (node (lf 1008894837821505688) (lf 900812294920142876) (lf 1008894837821505688) (lf 1008894837821505688)) (node (lf 12027736546106338197510) (lf 806222408020246540) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 13429788191944845590572) (lf 8707755005684329529380) (lf 13429788191944845590572) (lf 13429788191944845590572)) (lf 3211601))) (node (node (node (lf 303109) (lf 109964250284060) (lf 303109) (lf 303109)) (node (lf 7315234829) (lf 1080987066475216926) (lf 7315234829) (lf 7315234829)) (node (lf 6510272597) (lf 5903651734897633214476) (lf 6510272597) (lf 6510272597)) (lf 16980549845)) (node (node (lf 10182836931263069306884) (lf 878307492533633076) (lf 10182836931263069306884) (lf 10182836931263069306884)) (node (lf 1466515) (lf 9372080991117006307372) (lf 1466515) (lf 1466515)) (node (lf 8265145767599913156766) (lf 7305631307199385174030) (lf 8265145767599913156766) (lf 8265145767599913156766)) (lf 140204578824415)) (node (node (lf 18144022454287) (lf 1117015865977405536) (lf 18144022454287) (lf 18144022454287)) (node (lf 11658900732827557789724) (lf 131955758268502) (lf 11658900732827557789724) (lf 11658900732827557789724)) (node (lf 108203214755541699262988326) (lf 90170691190816) (lf 108203214755541699262988326) (lf 108203214755541699262988326)) (lf 3326229)) (node (node (lf 88255274414894044026257412) (lf 6862972507520915324956) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 1695949) (lf 9530433550) (lf 1695949) (lf 1695949)) (node (lf 9298240007367613317292) (lf 1071953475720052784) (lf 9298240007367613317292) (lf 9298240007367613317292)) (lf 3318163))) (node (node (node (lf 11275534470) (lf 1026927928028200990) (lf 11275534470) (lf 11275534470)) (node (lf 11142328850567662002214) (lf 1144024267790204968) (lf 11142328850567662002214) (lf 11142328850567662002214)) (node (lf 6376087579) (lf 8781370831999322030092) (lf 6376087579) (lf 6376087579)) (lf 141303956283625)) (node (node (lf 7895918115861830975622) (lf 1008913531397734458) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 1564839) (lf 131954818580532) (lf 1564839) (lf 1564839)) (node (lf 6510321745) (lf 8781442890692871716878) (lf 6510321745) (lf 6510321745)) (lf 70926889394241)) (node (node (lf 105014032031887) (lf 139654084452478) (lf 105014032031887) (lf 105014032031887)) (node (lf 17114325179) (lf 1080987070099095636) (lf 17114325179) (lf 17114325179)) (node (lf 1621353597059760168) (lf 130852622024736) (lf 1621353597059760168) (lf 1621353597059760168)) (lf 3457321)) (node (node (lf 6912598055) (lf 8486367050803601473564) (lf 6912598055) (lf 6912598055)) (node (lf 7315496973) (lf 1112516662047604768) (lf 7315496973) (lf 7315496973)) (node (lf 9372026984762366017710) (lf 15972810832) (lf 9372026984762366017710) (lf 9372026984762366017710)) (lf 3244397))) (node (node (node (lf 1171471) (lf 131954482937896) (lf 1171471) (lf 1171471)) (node (lf 8781505959783715618958) (lf 7084360466799689891884) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 105181121531399715324264476) (lf 120955675049996) (lf 105181121531399715324264476) (lf 105181121531399715324264476)) (lf 17114816731)) (node (node (lf 837756402579759250) (lf 1144021520621748288) (lf 837756402579759250) (lf 837756402579759250)) (node (lf 16711622837) (lf 9150539925943575281722) (lf 16711622837) (lf 16711622837)) (node (lf 1153045214564941984) (lf 999877188910710798) (lf 1153045214564941984) (lf 1153045214564941984)) (lf 141304224751841)) (node (node (lf 4362346525) (lf 8486511163792654336024) (lf 4362346525) (lf 4362346525)) (node (lf 141300197630113) (lf 1080990369439334496) (lf 141300197630113) (lf 141300197630113)) (node (lf 132506789159081) (lf 9445723845626832846880) (lf 132506789159081) (lf 132506789159081)) (lf 3375425)) (node (node (lf 10920940896786848227364) (lf 9371900838335818137628) (lf 10920940896786848227364) (lf 10920940896786848227364)) (node (lf 14966972615) (lf 2023504) (lf 14966972615) (lf 14966972615)) (node (lf 1085498367919587504) (lf 999907975236288582) (lf 1085498367919587504) (lf 1085498367919587504)) (lf 3539321)))) (node (node (node (node (lf 548871) (lf 1008913529116033048) (lf 548871) (lf 548871)) (node (lf 128655344107682) (lf 9372062967922403770396) (lf 128655344107682) (lf 128655344107682)) (node (lf 134155184283858) (lf 129754385449040) (lf 134155184283858) (lf 134155184283858)) (node (lf 8121131109) (lf 1071986461069115472) (lf 8121131109) (lf 8121131109))) (node (node (lf 5436219425) (lf 878300895061114926) (lf 5436219425) (lf 5436219425)) (node (lf 132504104607913) (lf 8412724198492798189612) (lf 132504104607913) (lf 132504104607913)) (node (lf 69825498701855) (lf 8781641047976964751372) (lf 69825498701855) (lf 69825498701855)) (lf 1153060609606910172)) (node (node (lf 6241361933) (lf 1008923977362178134) (lf 6241361933) (lf 6241361933)) (node (lf 8389091373) (lf 9298167925027583557696) (lf 8389091373) (lf 8389091373)) (node (lf 134705812644005) (lf 129752707727386) (lf 134705812644005) (lf 134705812644005)) (lf 3244301)) (node (node (lf 1335331) (lf 8486258964412544385052) (lf 1335331) (lf 1335331)) (node (lf 8486466154191170060422) (lf 806241099718197260) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 139104396091627) (lf 108863462883376) (lf 139104396091627) (lf 139104396091627)) (lf 3227993))) (node (node (node (lf 4765048839) (lf 131954482839580) (lf 4765048839) (lf 4765048839)) (node (lf 11611185293) (lf 9298275992726942973982) (lf 11611185293) (lf 11611185293)) (node (lf 6510272537) (lf 693631313797922828) (lf 6510272537) (lf 6510272537)) (lf 16443416757)) (node (node (lf 10182981059645553180676) (lf 963877534721294388) (lf 10182981059645553180676) (lf 10182981059645553180676)) (node (lf 1098979476296319140) (lf 1144024268192858158) (lf 1098979476296319140) (lf 1098979476296319140)) (node (lf 9371950412022486253726) (lf 8560009904213916385294) (lf 9371950412022486253726) (lf 9371950412022486253726)) (lf 9445881521099733975230)) (node (node (lf 52228882915343) (lf 131956696973379) (lf 52228882915343) (lf 52228882915343)) (node (lf 4362592303) (lf 131956697792612) (lf 4362592303) (lf 4362592303)) (node (lf 131407143297191) (lf 7305703374689027883040) (lf 131407143297191) (lf 131407143297191)) (lf 3277083)) (node (node (lf 99517413499043) (lf 1080959578549895196) (lf 99517413499043) (lf 99517413499043)) (node (lf 1695939) (lf 990890333842407438) (lf 1695939) (lf 1695939)) (node (lf 13503584176538450182222) (lf 8781650074967428808752) (lf 13503584176538450182222) (lf 13503584176538450182222)) (lf 3375461))) (node (node (node (lf 13423149208) (lf 1135014319085289502) (lf 13423149208) (lf 13423149208)) (node (lf 16040468655) (lf 9298113868637915480104) (lf 16040468655) (lf 16040468655)) (node (lf 14832853147) (lf 738667310071709708) (lf 14832853147) (lf 14832853147)) (lf 1153058410315284664)) (node (node (lf 10805780631) (lf 1116999922454822970) (lf 10805780631) (lf 10805780631)) (node (lf 2023575) (lf 1080987067951611956) (lf 2023575) (lf 2023575)) (node (lf 53332555735073) (lf 122055320911886) (lf 53332555735073) (lf 53332555735073)) (lf 14167680482238152835136)) (node (node (lf 7010483411371519295630) (lf 7822122132363240767512) (lf 7010483411371519295630) (lf 7010483411371519295630)) (node (lf 1581121) (lf 9298185950421209350228) (lf 1581121) (lf 1581121)) (node (lf 132506789404841) (lf 8191246169420499304480) (lf 132506789404841) (lf 132506789404841)) (lf 3440943)) (node (node (lf 15503515811) (lf 954873082634993692) (lf 15503515811) (lf 15503515811)) (node (lf 129757137707148) (lf 16577232932) (lf 129757137707148) (lf 129757137707148)) (node (lf 9372022478413690945710) (lf 129757136912476) (lf 9372022478413690945710) (lf 9372022478413690945710)) (lf 3285391))) (node (node (node (lf 81605370723245044522893318) (lf 878297596391964716) (lf 81605370723245044522893318) (lf 81605370723245044522893318)) (node (lf 35737416622121) (lf 9297969755648862617644) (lf 35737416622121) (lf 35737416622121)) (node (lf 123709890928797) (lf 130851279847436) (lf 123709890928797) (lf 123709890928797)) (lf 2072701)) (node (node (lf 981886983952621714) (lf 125357748936804) (lf 981886983952621714) (lf 981886983952621714)) (node (lf 12416524441) (lf 9150548933142830039098) (lf 12416524441) (lf 12416524441)) (node (lf 6913040483) (lf 1152999578523009038) (lf 6913040483) (lf 6913040483)) (lf 141304224555201)) (node (node (lf 6510092321) (lf 1144046256949018648) (lf 6510092321) (lf 6510092321)) (node (lf 1153027620231053472) (lf 1144046261780856928) (lf 1153027620231053472) (lf 1153027620231053472)) (node (lf 1925227) (lf 96768029491236) (lf 1925227) (lf 1925227)) (lf 3547567)) (node (node (lf 15637749927) (lf 9371909845535072895004) (lf 15637749927) (lf 15637749927)) (node (lf 14966972559) (lf 15570722920) (lf 14966972559) (lf 14966972559)) (node (lf 958563) (lf 8191345269503022563398) (lf 958563) (lf 958563)) (lf 3359103)))) (node (node (node (node (lf 1335431) (lf 1135014318682636312) (lf 1335431) (lf 1335431)) (node (lf 26941055082509) (lf 9297942726354516951070) (lf 26941055082509) (lf 26941055082509)) (node (lf 6376054855) (lf 78074720927756) (lf 6376054855) (lf 6376054855)) (lf 8389566549)) (node (node (lf 679955) (lf 963877534318641198) (lf 679955) (lf 679955)) (node (lf 1080969475564880040) (lf 9371954890327439704108) (lf 1080969475564880040) (lf 1080969475564880040)) (node (lf 105785658228184424664121374) (lf 8781650055176219508748) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (lf 70927023825007)) (node (node (lf 121506840682651) (lf 1117010368419266646) (lf 121506840682651) (lf 121506840682651)) (node (lf 8389140533) (lf 1135039060378615872) (lf 8389140533) (lf 8389140533)) (node (lf 1099005867797004452) (lf 8191246166121964421146) (lf 1099005867797004452) (lf 1099005867797004452)) (lf 3162383)) (node (node (lf 1859747) (lf 6420241642551826022428) (lf 1859747) (lf 1859747)) (node (lf 647245) (lf 98415686582284) (lf 647245) (lf 647245)) (node (lf 139104396091565) (lf 127555160834096) (lf 139104396091565) (lf 139104396091565)) (lf 3277149))) (node (node (node (lf 1630343) (lf 878294296917508126) (lf 1630343) (lf 1630343)) (node (lf 130304007577765) (lf 7822257249148155150376) (lf 130304007577765) (lf 130304007577765)) (node (lf 8120868889) (lf 9445426597056309575692) (lf 8120868889) (lf 8120868889)) (lf 974951)) (node (node (lf 10671562903) (lf 131954483036212) (lf 10671562903) (lf 10671562903)) (node (lf 93696104730989123072213014) (lf 1080966177230372916) (lf 93696104730989123072213014) (lf 93696104730989123072213014)) (node (lf 70925010329693) (lf 738668409583337486) (lf 70925010329693) (lf 70925010329693)) (lf 70927023841401)) (node (node (lf 105014166282395) (lf 1144039662764933220) (lf 105014166282395) (lf 105014166282395)) (node (lf 8523341871) (lf 136355549610104) (lf 8523341871) (lf 8523341871)) (node (lf 9076870068535266164902) (lf 8560081971703559094304) (lf 9076870068535266164902) (lf 9076870068535266164902)) (lf 3178785)) (node (node (lf 125906229502117) (lf 9371756723147742019612) (lf 125906229502117) (lf 125906229502117)) (node (lf 1925315) (lf 1112485875721568288) (lf 1925315) (lf 1925315)) (node (lf 132507192090855) (lf 127556637229126) (lf 132507192090855) (lf 132507192090855)) (lf 3359079))) (node (node (node (lf 1155085) (lf 878304193193394216) (lf 1155085) (lf 1155085)) (node (lf 131404458762415) (lf 9298167911833444024360) (lf 131404458762415) (lf 131404458762415)) (node (lf 1810525) (lf 7305703363693911605260) (lf 1810525) (lf 1810525)) (lf 8523849851)) (node (node (lf 32437673631771) (lf 954870336271843392) (lf 32437673631771) (lf 32437673631771)) (node (lf 8120639541) (lf 1135039059573309492) (lf 8120639541) (lf 8120639541)) (node (lf 70925010214945) (lf 140747018862606) (lf 70925010214945) (lf 70925010214945)) (lf 141304359002305)) (node (node (lf 8191210140627843072142) (lf 1080969473886257176) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 70922862469153) (lf 8412724221582542372950) (lf 70922862469153) (lf 70922862469153)) (node (lf 136905372803301) (lf 990879885126402080) (lf 136905372803301) (lf 136905372803301)) (lf 3424567)) (node (node (lf 1384489) (lf 1117002669220626460) (lf 1384489) (lf 1384489)) (node (lf 7449747535) (lf 98418102501424) (lf 7449747535) (lf 7449747535)) (node (lf 141303419363561) (lf 129757271130206) (lf 141303419363561) (lf 141303419363561)) (lf 3391859))) (node (node (node (lf 113261375774854) (lf 109964250415148) (lf 113261375774854) (lf 113261375774854)) (node (lf 4362477613) (lf 1080969475228434476) (lf 4362477613) (lf 4362477613)) (node (lf 8265136760400524181660) (lf 8191246158425383026700) (lf 8265136760400524181660) (lf 8265136760400524181660)) (lf 8658067549)) (node (node (lf 1946378253) (lf 138551888470140) (lf 1946378253) (lf 1946378253)) (node (lf 11585104751532957909018) (lf 9150593969139103825978) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 1876069) (lf 87971265249306) (lf 1876069) (lf 1876069)) (lf 141303419248833)) (node (node (lf 123705863954589) (lf 7822131141761518780444) (lf 123705863954589) (lf 123705863954589)) (node (lf 581699) (lf 1080990369707769956) (lf 581699) (lf 581699)) (node (lf 1941739) (lf 108862657576996) (lf 1941739) (lf 1941739)) (lf 3260743)) (node (node (lf 12416524453) (lf 9298167905236374257692) (lf 12416524453) (lf 12416524453)) (node (lf 1513262256791076940) (lf 15973376110) (lf 1513262256791076940) (lf 1513262256791076940)) (node (lf 2007267) (lf 8707863110767084290118) (lf 2007267) (lf 2007267)) (lf 3211649)))) (node (node (node (node (lf 1597603) (lf 878297595318222876) (lf 1597603) (lf 1597603)) (node (lf 59926672416781) (lf 1144024267119116318) (lf 59926672416781) (lf 59926672416781)) (node (lf 1108007568553951382) (lf 8190993956846249820172) (lf 1108007568553951382) (lf 1108007568553951382)) (lf 16712114405)) (node (node (lf 3557007385) (lf 1116999921649516590) (lf 3557007385) (lf 3557007385)) (node (lf 417811) (lf 1135039059036438572) (lf 417811) (lf 417811)) (node (lf 140202833862815) (lf 693632413309550606) (lf 140202833862815) (lf 140202833862815)) (lf 141304358985967)) (node (node (lf 120957017759898) (lf 1035951072684589152) (lf 120957017759898) (lf 120957017759898)) (node (lf 8389042221) (lf 1117009269243183188) (lf 8389042221) (lf 8389042221)) (node (lf 61029942616135) (lf 1062934181703188506) (lf 61029942616135) (lf 61029942616135)) (lf 3195157)) (node (node (lf 55528894308389) (lf 8264916049926136627228) (lf 55528894308389) (lf 55528894308389)) (node (lf 876623) (lf 792711603165724686) (lf 876623) (lf 876623)) (node (lf 9298240007368016167084) (lf 891809488611885104) (lf 9298240007368016167084) (lf 9298240007368016167084)) (lf 3211615))) (node (node (node (lf 13355901063) (lf 109964250300446) (lf 13355901063) (lf 13355901063)) (node (lf 1433647) (lf 8486367057400671240232) (lf 1433647) (lf 1433647)) (node (lf 1549304248956256280) (lf 720652911562194956) (lf 1549304248956256280) (lf 1549304248956256280)) (lf 2023639)) (node (node (lf 14429642899) (lf 878307492936286266) (lf 14429642899) (lf 14429642899)) (node (lf 1515671) (lf 954873084245606452) (lf 1515671) (lf 1515671)) (node (lf 6510338081) (lf 8117360104038119899150) (lf 6510338081) (lf 6510338081)) (lf 70927023808577)) (node (node (lf 105014166282383) (lf 1144040762276560998) (lf 105014166282383) (lf 105014166282383)) (node (lf 12953575583) (lf 1144052857240010876) (lf 12953575583) (lf 12953575583)) (node (lf 57731273498665) (lf 120957017227296) (lf 57731273498665) (lf 57731273498665)) (lf 3309861)) (node (node (lf 1026919682631049378) (lf 1080966175619760156) (lf 1026919682631049378) (lf 1026919682631049378)) (node (lf 7315529805) (lf 98417028759584) (lf 7315529805) (lf 7315529805)) (node (lf 140203907735727) (lf 14764703824) (lf 140203907735727) (lf 140203907735727)) (lf 3309929))) (node (node (node (lf 13691486349) (lf 963877533915988008) (lf 13691486349) (lf 13691486349)) (node (lf 16040583343) (lf 1135039058768003112) (lf 16040583343) (lf 16040583343)) (node (lf 105181121531399715726983244) (lf 8707655913298387664908) (lf 105181121531399715726983244) (lf 105181121531399715726983244)) (lf 16980599019)) (node (node (lf 85232590957988797898440714) (lf 1035935129564659776) (lf 85232590957988797898440714) (lf 85232590957988797898440714)) (node (lf 8120639513) (lf 1080969476167958586) (lf 8120639513) (lf 8120639513)) (node (lf 141302345490593) (lf 8707754993589701623822) (lf 141302345490593) (lf 141302345490593)) (lf 141304358904033)) (node (node (lf 35736342749209) (lf 8412670144302153367576) (lf 35736342749209) (lf 35736342749209)) (node (lf 141300197744801) (lf 1080989269256601686) (lf 141300197744801) (lf 141300197744801)) (node (lf 136904835899561) (lf 1071944679627030560) (lf 136904835899561) (lf 136904835899561)) (lf 3277117)) (node (node (lf 89464347826477860678582308) (lf 8412670146501176623132) (lf 89464347826477860678582308) (lf 89464347826477860678582308)) (node (lf 5302181903) (lf 16577511494) (lf 5302181903) (lf 5302181903)) (node (lf 132507057856689) (lf 130857453863016) (lf 132507057856689) (lf 132507057856689)) (lf 3408249))) (node (node (node (lf 3288457229) (lf 1008913530458210348) (lf 3288457229) (lf 3288457229)) (node (lf 106114751783085) (lf 1026930677746794540) (lf 106114751783085) (lf 106114751783085)) (node (lf 9298167940976408625308) (lf 990868890010124300) (lf 9298167940976408625308) (lf 9298167940976408625308)) (lf 139105067180253)) (node (node (lf 51129237069837) (lf 1026937276360065108) (lf 51129237069837) (lf 51129237069837)) (node (lf 4362559541) (lf 1144046259230720058) (lf 4362559541) (lf 4362559541)) (node (lf 107598678076773038304280612) (lf 8560009910810986151962) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (lf 9482770506746634698944)) (node (node (lf 106113677893785) (lf 1080950782456741916) (lf 106113677893785) (lf 106113677893785)) (node (lf 1630279) (lf 1135043461646352504) (lf 1630279) (lf 1630279)) (node (lf 1925347) (lf 127554355527716) (lf 1925347) (lf 1925347)) (lf 3260747)) (node (node (lf 15637815465) (lf 9298185919634883772444) (lf 15637815465) (lf 15637815465)) (node (lf 14430134419) (lf 990900781685899334) (lf 14430134419) (lf 14430134419)) (node (lf 2056419) (lf 999920069864292432) (lf 2056419) (lf 2056419)) (lf 878294296514854936))))) (node (node (node (node (node (lf 90119) (lf 109964250251288) (lf 90119) (lf 90119)) (node (lf 102266259734690) (lf 1135039057962696732) (lf 102266259734690) (lf 102266259734690)) (node (lf 134155184283858) (lf 135804584968272) (lf 134155184283858) (lf 134155184283858)) (node (lf 9224480056518695862450) (lf 1071978764487606352) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 3288604685) (lf 1116999921515298860) (lf 3288604685) (lf 3288604685)) (node (lf 106114751766697) (lf 9298113870836938735660) (lf 106114751766697) (lf 106114751766697)) (node (lf 69825498701911) (lf 1152998479011381260) (lf 69825498701911) (lf 69825498701911)) (lf 9445872513900345131228)) (node (node (lf 2214830093) (lf 1117009268907638868) (lf 2214830093) (lf 2214830093)) (node (lf 3959857181) (lf 9298122889031309770816) (lf 3959857181) (lf 3959857181)) (node (lf 130307497681061) (lf 10335420442) (lf 130307497681061) (lf 130307497681061)) (lf 3383707)) (node (node (lf 1008911880453079196) (lf 7822176177757792567324) (lf 1008911880453079196) (lf 1008911880453079196)) (node (lf 127008023060679) (lf 1112467182681440268) (lf 127008023060679) (lf 127008023060679)) (node (lf 13429720636300764741676) (lf 999889283538616356) (lf 13429720636300764741676) (lf 13429720636300764741676)) (lf 3244369))) (node (node (node (lf 1105927) (lf 954870333855924252) (lf 1105927) (lf 1105927)) (node (lf 11879686309) (lf 1080990365010149406) (lf 11879686309) (lf 11879686309)) (node (lf 8120885333) (lf 6493947545257412608012) (lf 8120885333) (lf 8120885333)) (lf 16980549813)) (node (node (lf 10182981046451145162756) (lf 109963242922036) (lf 10182981046451145162756) (lf 10182981046451145162756)) (node (lf 434213) (lf 8264979110216524578862) (lf 434213) (lf 434213)) (node (lf 9371954918371161194654) (lf 720654011073822734) (lf 9371954918371161194654) (lf 9371954918371161194654)) (lf 140203773386943)) (node (node (lf 52229017165851) (lf 1135030264486920288) (lf 52229017165851) (lf 52229017165851)) (node (lf 11658900736126092673052) (lf 1144031966519083094) (lf 11658900736126092673052) (lf 11658900736126092673052)) (node (lf 131407277777095) (lf 738678305187987488) (lf 131407277777095) (lf 131407277777095)) (lf 3162395)) (node (node (lf 88255274414894044227608580) (lf 7822203199355556839452) (lf 88255274414894044227608580) (lf 88255274414894044227608580)) (node (lf 1679555) (lf 16577052686) (lf 1679555) (lf 1679555)) (node (lf 1957999) (lf 8191345257408394657840) (lf 1957999) (lf 1957999)) (lf 3342687))) (node (node (node (lf 13423018118) (lf 1035935127282958366) (lf 13423018118) (lf 13423018118)) (node (lf 11879702695) (lf 7896161319033439420456) (lf 11879702695) (lf 11879702695)) (node (lf 14967087323) (lf 9445453618654073847820) (lf 14967087323) (lf 14967087323)) (lf 141303956185273)) (node (node (lf 1253401) (lf 1026927929907249210) (lf 1253401) (lf 1253401)) (node (lf 1564823) (lf 1144024268595511348) (lf 1564823) (lf 1564823)) (node (lf 8657838173) (lf 108861181181966) (lf 8657838173) (lf 8657838173)) (lf 70926620958785)) (node (node (lf 122606218076303) (lf 1135043458626453624) (lf 122606218076303) (lf 122606218076303)) (node (lf 12819226783) (lf 9150593983432754987092) (lf 12819226783) (lf 12819226783)) (node (lf 128108608659657) (lf 140748226822176) (lf 128108608659657) (lf 128108608659657)) (lf 3506473)) (node (node (lf 11745435815) (lf 1080969474154692636) (lf 11745435815) (lf 11745435815)) (node (lf 15906611405) (lf 792723697793630244) (lf 15906611405) (lf 15906611405)) (node (lf 8855513644349823500462) (lf 17180917840) (lf 8855513644349823500462) (lf 8855513644349823500462)) (lf 3260781))) (node (node (node (lf 3154370575) (lf 1116999921246863400) (lf 3154370575) (lf 3154370575)) (node (lf 1450033) (lf 900818893063749676) (lf 1450033) (lf 1450033)) (node (lf 123709890978005) (lf 122055186694156) (lf 123709890978005) (lf 123709890978005)) (lf 17114816699)) (node (node (lf 981871590655615122) (lf 116561655914580) (lf 981871590655615122) (lf 981871590655615122)) (node (lf 12953526441) (lf 9298113878533520130106) (lf 12953526441) (lf 12953526441)) (node (lf 1153045214564941984) (lf 1044913185855504398) (lf 1153045214564941984) (lf 1153045214564941984)) (lf 141304224751809)) (node (node (lf 6509830173) (lf 1080987066072563736) (lf 6509830173) (lf 6509830173)) (node (lf 869299194036617376) (lf 9298194964217533874272) (lf 869299194036617376) (lf 869299194036617376)) (node (lf 136904835670185) (lf 8781650066171335786528) (lf 136904835670185) (lf 136904835670185)) (lf 3440961)) (node (node (lf 97318121824421) (lf 8265105201110486532124) (lf 97318121824421) (lf 97318121824421)) (node (lf 16040714439) (lf 14765416540) (lf 16040714439) (lf 16040714439)) (node (lf 1153054011731837104) (lf 1062958370958999622) (lf 1153054011731837104) (lf 1153054011731837104)) (lf 3187075)))) (node (node (node (node (lf 286739) (lf 1035935126880305176) (lf 286739) (lf 286739)) (node (lf 128655344124066) (lf 7895981169550786134046) (lf 128655344124066) (lf 128655344124066)) (node (lf 16376365269) (lf 140749501890640) (lf 16376365269) (lf 16376365269)) (node (lf 8121131093) (lf 1153052355081388112) (lf 8121131093) (lf 8121131093))) (node (node (lf 1225005489071439884) (lf 878307492130979886) (lf 1225005489071439884) (lf 1225005489071439884)) (node (lf 864788446912544936) (lf 8486511174787770613804) (lf 864788446912544936) (lf 864788446912544936)) (node (lf 69825364418591) (lf 9445723834631716569100) (lf 69825364418591) (lf 69825364418591)) (lf 1139548161054703836)) (node (node (lf 761885) (lf 1026938375871692886) (lf 761885) (lf 761885)) (node (lf 8389091357) (lf 9371954901322555981888) (lf 8389091357) (lf 8389091357)) (node (lf 134706081079461) (lf 130852219371546) (lf 134706081079461) (lf 134706081079461)) (lf 3260685)) (node (node (lf 11208532131) (lf 1080956280014962716) (lf 11208532131) (lf 11208532131)) (node (lf 8486466157489704943750) (lf 1112485874379390988) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 139104396091621) (lf 11811815472) (lf 139104396091621) (lf 139104396091621)) (lf 3178845))) (node (node (node (lf 1171591) (lf 1116999920441557020) (lf 1171591) (lf 1171591)) (node (lf 15906218149) (lf 6862999535715749363752) (lf 15906218149) (lf 15906218149)) (node (lf 8120885273) (lf 8117261023746805940236) (lf 8120885273) (lf 8120885273)) (lf 9298276040562678857908)) (node (node (lf 2080579607) (lf 1008913530995081268) (lf 2080579607) (lf 2080579607)) (node (lf 134152566751396) (lf 1135039059170656302) (lf 134152566751396) (lf 134152566751396)) (node (lf 1843297) (lf 8781370833098833657870) (lf 1843297) (lf 1843297)) (lf 9445881518900173848766)) (node (node (lf 86441664369572614550798350) (lf 131956697751652) (lf 86441664369572614550798350) (lf 86441664369572614550798350)) (node (lf 8523358271) (lf 1117018065336205412) (lf 8523358271) (lf 8523358271)) (node (lf 9076870068535266394310) (lf 792721500716531744) (lf 9076870068535266394310) (lf 9076870068535266394310)) (lf 3293467)) (node (node (lf 99517413531813) (lf 9150368772665060474908) (lf 99517413531813) (lf 99517413531813)) (node (lf 1794255) (lf 1153019920428040206) (lf 1794255) (lf 1794255)) (node (lf 13503516619794991923246) (lf 13288210502) (lf 13503516619794991923246) (lf 13503516619794991923246)) (lf 3391845))) (node (node (node (lf 106507) (lf 878296496611885096) (lf 106507) (lf 106507)) (node (lf 97318524477583) (lf 8265105207707556298792) (lf 97318524477583) (lf 97318524477583)) (node (lf 14967070875) (lf 8707601870102859120652) (lf 14967070875) (lf 14967070875)) (lf 1121531563521933496)) (node (node (lf 12416458905) (lf 1135014320964337722) (lf 12416458905) (lf 12416458905)) (node (lf 9076653869361316282518) (lf 9150593965840568942644) (lf 9076653869361316282518) (lf 9076653869361316282518)) (node (lf 70925010313249) (lf 127552879132686) (lf 70925010313249) (lf 70925010313249)) (lf 141304359002361)) (node (node (lf 8191075032088930599054) (lf 1080949682676662296) (lf 8191075032088930599054) (lf 8191075032088930599054)) (node (lf 4362477601) (lf 1135039061720793172) (lf 4362477601) (lf 4362477601)) (node (lf 136904835915977) (lf 8707755003485306273824) (lf 136904835915977) (lf 136904835915977)) (lf 3178801)) (node (node (lf 11745419399) (lf 1008916278163537948) (lf 11745419399) (lf 11745419399)) (node (lf 1695823) (lf 98417297195044) (lf 1695823) (lf 1695823)) (node (lf 132507192107241) (lf 130856648556636) (lf 132507192107241) (lf 132507192107241)) (lf 3309935))) (node (node (node (lf 96217938911367) (lf 878300894926897196) (lf 96217938911367) (lf 96217938911367)) (node (lf 3288719401) (lf 7084387488397454164012) (lf 3288719401) (lf 3288719401)) (node (lf 139103322218653) (lf 140746884644876) (lf 139103322218653) (lf 139103322218653)) (lf 8389615725)) (node (node (lf 1286173) (lf 126457260564582) (lf 1286173) (lf 1286173)) (node (lf 16711622825) (lf 8412724206189379584058) (lf 16711622825) (lf 16711622825)) (node (lf 15504023779) (lf 8191345238716696985614) (lf 15504023779) (lf 15504023779)) (lf 141303956250849)) (node (node (lf 87046201075363972919820312) (lf 6198817663272125448220) (lf 87046201075363972919820312) (lf 87046201075363972919820312)) (node (lf 9445602264933327044768) (lf 9298276029010826690656) (lf 9445602264933327044768) (lf 9445602264933327044768)) (node (lf 7449976939) (lf 7305703376888051138596) (lf 7449976939) (lf 7449976939)) (lf 3162439)) (node (node (lf 101716705222821) (lf 8412724189696705167388) (lf 101716705222821) (lf 101716705222821)) (node (lf 16040714383) (lf 16577790056) (lf 16040714383) (lf 16040714383)) (node (lf 111830139851395718072385586) (lf 8707854103567829532742) (lf 111830139851395718072385586) (lf 111830139851395718072385586)) (lf 3383707)))) (node (node (node (node (lf 1597575) (lf 1144021517937393688) (lf 1597575) (lf 1597575)) (node (lf 59926672416805) (lf 8264952079822667284510) (lf 59926672416805) (lf 59926672416805)) (node (lf 122609976631495) (lf 7305550241306580729868) (lf 122609976631495) (lf 122609976631495)) (lf 8389566517)) (node (node (lf 10403111059) (lf 1008913530592428078) (lf 10403111059) (lf 10403111059)) (node (lf 1080969475564863656) (lf 1080989266438029356) (lf 1080969475564863656) (lf 1080969475564863656)) (node (lf 105785658228184424395685918) (lf 9445732841830971326476) (lf 105785658228184424395685918) (lf 105785658228184424395685918)) (lf 70927023726687)) (node (node (lf 121506572230797) (lf 1135024766928781398) (lf 121506572230797) (lf 121506572230797)) (node (lf 4362444829) (lf 1144046259633373248) (lf 4362444829) (lf 4362444829)) (node (lf 1099008066820260004) (lf 990876586591518746) (lf 1099008066820260004) (lf 1099008066820260004)) (lf 3457297)) (node (node (lf 1351717) (lf 6641602571436743295004) (lf 1351717) (lf 1351717)) (node (lf 745549) (lf 135799081926668) (lf 745549) (lf 745549)) (node (lf 132507057627309) (lf 129754184122416) (lf 132507057627309) (lf 132507057627309)) (lf 3293533))) (node (node (node (lf 10134610055) (lf 878297595452440606) (lf 10134610055) (lf 10134610055)) (node (lf 130304007577741) (lf 8264979106917989695528) (lf 130304007577741) (lf 130304007577741)) (node (lf 8120967193) (lf 6493974566855176880140) (lf 8120967193) (lf 8120967193)) (lf 2040055)) (node (node (lf 10268893319) (lf 1116999922052169780) (lf 10268893319) (lf 10268893319)) (node (lf 1515699) (lf 8265006135112823734324) (lf 1515699) (lf 1515699)) (node (lf 53332690051105) (lf 96766553096206) (lf 53332690051105) (lf 53332690051105)) (lf 70927023841377)) (node (node (lf 122606352326811) (lf 131956831969382) (lf 122606352326811) (lf 122606352326811)) (node (lf 8523341855) (lf 138554572865660) (lf 8523341855) (lf 8523341855)) (node (lf 9076870067985174806694) (lf 8781442900588476366880) (lf 9076870067985174806694) (lf 9076870067985174806694)) (lf 3211553)) (node (node (lf 810742502202319010) (lf 7822257242551085383708) (lf 810742502202319010) (lf 810742502202319010)) (node (lf 1925339) (lf 12013797408) (lf 1925339) (lf 1925339)) (node (lf 132507192090799) (lf 129755660517446) (lf 132507192090799) (lf 132507192090799)) (lf 3424615))) (node (node (node (lf 3020136461) (lf 878307491728326696) (lf 3020136461) (lf 3020136461)) (node (lf 131403519221903) (lf 1080989266169593896) (lf 131403519221903) (lf 131403519221903)) (node (lf 68725987057749) (lf 792710505600253964) (lf 68725987057749) (lf 68725987057749)) (lf 8389615675)) (node (node (lf 50031738740763) (lf 963877535526600768) (lf 50031738740763) (lf 50031738740763)) (node (lf 4362543145) (lf 1144046258828066868) (lf 4362543145) (lf 4362543145)) (node (lf 106390194929471084095471648) (lf 891790796914212878) (lf 106390194929471084095471648) (lf 106390194929471084095471648)) (lf 141304358969585)) (node (node (lf 1318945) (lf 1144024266716463128) (lf 1318945) (lf 1318945)) (node (lf 96718788228421268019740704) (lf 8486511197877514797142) (lf 96718788228421268019740704) (lf 96718788228421268019740704)) (node (lf 132506789388489) (lf 999887084515360800) (lf 132506789388489) (lf 132506789388489)) (lf 3473719)) (node (node (lf 57727112241189) (lf 1135017067730141212) (lf 57727112241189) (lf 57727112241189)) (node (lf 5436465167) (lf 135801497845808) (lf 5436465167) (lf 5436465167)) (node (lf 132507192074417) (lf 130856782774366) (lf 132507192074417) (lf 132507192074417)) (lf 3539315))) (node (node (node (lf 113261375897743) (lf 954870334929666092) (lf 113261375897743) (lf 113261375897743)) (node (lf 4362477609) (lf 9150449846254446313516) (lf 4362477609) (lf 4362477609)) (node (lf 9298167940976811344028) (lf 8707754992490189996044) (lf 9298167940976811344028) (lf 9298167940976811344028)) (lf 8389501021)) (node (node (lf 237595) (lf 139651400097918) (lf 237595) (lf 237595)) (node (lf 12819325083) (lf 9298167921729048674362) (lf 12819325083) (lf 12819325083)) (node (lf 59930162520101) (lf 7305631313796454940698) (lf 59930162520101) (lf 59930162520101)) (lf 9482770506747171700960)) (node (node (lf 106113677910169) (lf 7895918118056491204636) (lf 106113677910169) (lf 106113677910169)) (node (lf 1630403) (lf 1117024664285020260) (lf 1630403) (lf 1630403)) (node (lf 16040943843) (lf 11006509092) (lf 16040943843) (lf 16040943843)) (lf 3293511)) (node (node (lf 15637749925) (lf 9371954881531346681884) (lf 15637749925) (lf 15637749925)) (node (lf 5839167571) (lf 16577839214) (lf 5839167571) (lf 5839167571)) (node (lf 2007251) (lf 8781650087062056714310) (lf 2007251) (lf 2007251)) (lf 3309953)))) (node (node (node (node (lf 106663500726406) (lf 878300893853155356) (lf 106663500726406) (lf 106663500726406)) (node (lf 3020201997) (lf 8265096195010743402526) (lf 3020201997) (lf 3020201997)) (node (lf 1108003719927611542) (lf 8707502790911056789516) (lf 1108003719927611542) (lf 1108003719927611542)) (lf 16712114389)) (node (node (lf 5704491033) (lf 1135014320159031342) (lf 5704491033) (lf 5704491033)) (node (lf 1482931) (lf 1144046258291195948) (lf 1482931) (lf 1482931)) (node (lf 122610245099679) (lf 8117261024846317568014) (lf 122610245099679) (lf 122610245099679)) (lf 141304358985951)) (node (node (lf 120956816408716) (lf 131956428505099) (lf 120956816408716) (lf 120956816408716)) (node (lf 8389042205) (lf 1144030867007455316) (lf 8389042205) (lf 8389042205)) (node (lf 61029808365639) (lf 1071941381092147226) (lf 61029808365639) (lf 61029808365639)) (lf 3227925)) (node (node (lf 55528894341157) (lf 8412490002516081475612) (lf 55528894341157) (lf 55528894341157)) (node (lf 647179) (lf 806241099852414990) (lf 647179) (lf 647179)) (node (lf 8855504637150434525356) (lf 999895880608383024) (lf 8855504637150434525356) (lf 8855504637150434525356)) (lf 3244383))) (node (node (node (lf 11342651527) (lf 954870333990141982) (lf 11342651527) (lf 11342651527)) (node (lf 61026184060967) (lf 9150449844055423057960) (lf 61026184060967) (lf 61026184060967)) (node (lf 6376104027) (lf 8117288045344570212364) (lf 6376104027) (lf 6376104027)) (lf 2039929)) (node (node (lf 10671546503) (lf 109964250529850) (lf 10671546503) (lf 10671546503)) (node (lf 2023609) (lf 1008916279774150708) (lf 2023609) (lf 2023609)) (node (lf 70925010329681) (lf 8191147080333092323342) (lf 70925010329681) (lf 70925010329681)) (lf 70927023611969)) (node (node (lf 122606352326799) (lf 136355549569144) (lf 122606352326799) (lf 122606352326799)) (node (lf 17114341567) (lf 8265105231896812109908) (lf 17114341567) (lf 17114341567)) (node (lf 66527500754985) (lf 122056528871456) (lf 66527500754985) (lf 66527500754985)) (lf 3375401)) (node (node (lf 1368103) (lf 9150422815860589019164) (lf 1368103) (lf 1368103)) (node (lf 5436448781) (lf 87968916832288) (lf 5436448781) (lf 5436448781)) (node (lf 140203773485231) (lf 14898937936) (lf 140203773485231) (lf 140203773485231)) (lf 3342697))) (node (node (node (lf 13691617421) (lf 1008913530189774888) (lf 13691617421) (lf 13691617421)) (node (lf 16040452239) (lf 1144046258022760488) (lf 16040452239) (lf 16040452239)) (node (lf 105180088500219139439820828) (lf 8781442889593360089100) (lf 105180088500219139439820828) (lf 105180088500219139439820828)) (lf 16980599003)) (node (node (lf 102815008792731) (lf 131954483134528) (lf 102815008792731) (lf 102815008792731)) (node (lf 12953526453) (lf 1144024268998164538) (lf 12953526453) (lf 12953526453)) (node (lf 141302345474209) (lf 8781541969884674048014) (lf 141302345474209) (lf 141302345474209)) (lf 141304358904001)) (node (node (lf 4362346527) (lf 9150539907251877609496) (lf 4362346527) (lf 4362346527)) (node (lf 106115288670369) (lf 1144046261109768278) (lf 106115288670369) (lf 106115288670369)) (node (lf 128108474212521) (lf 1153009474127659040) (lf 128108474212521) (lf 128108474212521)) (lf 3309885)) (node (node (lf 10920940892388331929636) (lf 1080980469271134236) (lf 10920940892388331929636) (lf 10920940892388331929636)) (node (lf 7449862223) (lf 655411) (lf 7449862223) (lf 7449862223)) (node (lf 141303419347121) (lf 130857722298476) (lf 141303419347121) (lf 141303419347121)) (lf 3424633))) (node (node (node (lf 5435940877) (lf 1026927928967725100) (lf 5435940877) (lf 5435940877)) (node (lf 132503030849709) (lf 131954818514988) (lf 132503030849709) (lf 132503030849709)) (node (lf 1826911) (lf 999876089399083020) (lf 1826911) (lf 1826911)) (lf 141304224719085)) (node (node (lf 6241361947) (lf 1035944475614822484) (lf 6241361947) (lf 6241361947)) (node (lf 4362559533) (lf 9298276008120105762874) (lf 4362559533) (lf 4362559533)) (node (lf 13134568226422340206628) (lf 96767358402586) (lf 13134568226422340206628) (lf 13134568226422340206628)) (lf 9482770504547611443392)) (node (node (lf 123705863938201) (lf 9150296715071022415900) (lf 123705863938201) (lf 123705863938201)) (node (lf 56630687948871) (lf 1144050660901109880) (lf 56630687948871) (lf 56630687948871)) (node (lf 2056427) (lf 129753378816036) (lf 2056427) (lf 2056427)) (lf 3293515)) (node (node (lf 15637881001) (lf 9371972895929856196636) (lf 15637881001) (lf 15637881001)) (node (lf 1744981) (lf 1112510067527876678) (lf 1744981) (lf 1744981)) (node (lf 2056403) (lf 1071977664975962192) (lf 2056403) (lf 2056403)) (lf 878296495538143256))))))
set_option maxRecDepth 524288 in
private def p26800 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x1be7798f071e0a0d3c1f98ee100de08f4091839d072a379c6898589028e1f0c6f287e90e6e1d4413c81d5008a031c25e816e9e0f3bcc1f98ee11e0d3c2617483669e0f048c1ce83951bce16243e087e70e4e3a7a782c3f31a913be625a846099ef0fcc67b8ef91de604cc63880fb1a253be667b8c9b07e63bcc771c123027e04cc77c4d85802a3ba267bcd85079e00bc0398c9b1dc61f043f387271e0e33dc78483df079e00bc03a8f0504be31e2782c0871e093c266a6808718e933de0a38cf7010e30aa783c3cf005e01cc0918e9e9e0b097c6a84ee3873a0e542c48ee3010e31da781cd49010e31c277fceff026603dc6894eff81de39540398de3002603fc02e8d131dfb0ea40734ef9879e0e7c1ce839b072a379c6f28d130b120f7c3e08de90fce1c9c06dcefd01b53bb60c88ef89dc3086c6f34d858216040c61d4d158f9a1d7264dc21b043231da389c7630e250fce1ce839507ae0f541e98d8507e6048c68a8cdd19b616243e087e70e4e022c0468c17194a04dc64d8e9f01de03fc02e83c919b13a7e1cf839b1d3d34561f9812307a60f54776813f026637dc7708d150f821f9c3938efe9e03022c63a4eff879e0e7c1cd8efd01ee036a77ec2f304be15ec107801500e93bb61ea83cf011a3544670c02f19bf097c03a47918fd21e42352c57b041e00741dc43f387ae0f546c283d3079e0e741cd83950d4a3bcc66f8cdd19b6338477a86a10b1233643e387cd0f2a3bb465284dd0952113c64d80ff07e61182776c39b072a13347764efb8f8e390c2304ef9845a06da77bc44709513bd622386a109b212a26c2cd85043633726c2c2110426086c6c28df91dd7097c2bd8e588d4b1acc1e983d507ae0f3c1ce839b072a3bac2c487c70f9a1e541f9808b011a3bc47798cdf19b6305c3528cd9021e1182779c3cf1dcd3bc67738ca48d4b136c1e48119088e12a423a84790d4a3bbe31286889ddb04242304eeb87ae0f3c7738cdc9dd315ec1074ee7805e01ca772c44f01cd3b861ce83951dc237d272ac3c91ca93b8e1ce83951a9e3b8610d85889dbf18f431c84ac9dbb0ea41d28edb8c7a18e42514ed984ae01d267bc13f028e33da396c7cd0e593b5e0c8823a9dab17642e44ed38322083a768c6a109513b3e0c881b89d9b1624765c4ab0f2d3b261ae8363059d3b1e1d38ec5854a0a8c00f4e259c4a1622761c4c509a63582263c4c71d8612e42628e109d87131c70084b11c11131e25d84d1098e37f2720c3c71c813b06024804705da034275fc139027a0b3a75ec1c30a451f261e2802100b238942c344ab8f4a1f22253c4ab075e129a75dc0bd0839399e31c83451ccd1ab631c86ac9d7319843444eb7853e0b8c1554eb589b611e23c0c78107453ace19f83688c9b18dc326440f8c6e103a758c6370ac2294a328c6370ca13abe1748ead85ce0112755c7e90f8538f631b8e3c9d530bc471e47ed8fde1fb2753cc13011232ea752c56100913a8e222812d01b13a860c0836c9d3f024c06c4e9d8ede1f0274dc0d91c4e1c22207c567081d3a660608e9787f2107a74ac79b0fce1e0a3acc7ef0eb13a4e6518e9180fe34ea747c54d1d1b07242994e8b8a06181a731c63705de398a744c6370aba192a743c6371cc53a1631b82ef0c36158c3254e838ac61f4a740c2e7067e0a341b44e7f821e30ba73ec6390cb61aa273dc29f05be189c1554e799ce2078a3a2c7d10e8939de2ca868c9ceb1d9c3efc7e10fbd0abe14f82ae9ce7196c3444e718e8a1f443f14e6f853e0b7c15541538b2a1a220a7c14f058e054a736c6270d151dae32d868a8e0b1c143b54e6b89de14423e9c6370c420b9432547078e0e1f4c2f74e6989de14ca733c6670d591d4e3838753056939963b387438fc21d0a3dac7ef0f69398e30d864a9cc30a8431c86670c0d0ab614f82ac9cbf365c3388d909cbb196c3554e5b8aea39660c882089caf063c0e947218f9a1c82348c44d01cd0aa614f82a88d1b1a442f9868c9c5f18943474a49865a0d5c15a8e2f0ec9146631b8a488a2718ec0e684f30a610dc628985f50a310db61b882b906d92c4e5898b7d0d722dfa72ac11900b91ef6314851086c30d841ad82ce8e071c0c3de4e5384720f2c02f4e51858a0da2529c2eb0ca11d3615a874d0fc21d521c5c3770715294631b840f85de1942204c4090bee103a4b4c5f30bfe101a4b1c23300bd25860e4853492bf25844af8963084a25a2525c2f10ca12926178864e948f291c5288a53084a292a523ca47149e109c5244a47885610c4523496192b22584213895a92b310ac21889589c9f18743244e4d818212841a5841d0bfe1ab2725c07300ea012402380c1068e0bb470d4e49849a171a723c2df06d539163878e438f9a1e52720c57507711cf63d2873c9c7f113c1dc4e3d8c36193271dc24b00e938e600a8e3783fa012271ac2ed040138ce174836e8edf1f9c3b74e31802a0122717c7ef0ea538b60f880489c5707dc0244e1f8696196c70f47158fce1c52714c0cd059d389e3f387269c4b1f243d287109c471c3439dc7d90e75388627c85868f531eac3d44e1f8c72127436986ac9c3b0fac2e54e1b8c7607241674e19868a199c17d4e1787de01e270ac2e916f705f406845c18c7217045a0c1d10a6d296e5bd853d14b525762188437085625745a08e1381721072291c4ed0a45) (q (ReplayFast.packedGroup 6 0x33ac676867302060f2419188231df90c8e1e4846f11c63bf204cc069193605240b7810300d201ac64d814904ce0db40b7834f088e0f241ed83d1079e02647738123028e126c1918823138e270c1dc837f0b6a2712191c3c9095e0f441e7846f064619cc58a88e3160e0ee41bf85b516210c8e0a58d2082df0f6c1ee83d1079e0e741ca8d5b1abe329c6ae821b0ce60d442c487c70f9a1d740b783231dce051c07b8cf882df111c2bc414980d201ac64d83d907a213646ab810307a20f6426c8d57069e0f746728c0707b6381c133814902461a940b7844908d2119c20d89c71382270c377842713911a9626c86f50de60cf41b382bd05d20544210811713d2253c2178a0482df13642578d5707920f3c0a58d19022e208c4e383b90b6e1cda0a5ce9f01961c9c39a816e82930f641e883dd1de6339204cce0f0bce19cc4e3846f162901ae03483db07ba0f641e88267079e0e741ca814906da326c0a58ce519d633a46538ced04360d3c33985890f821f1c3f387cd0e4e1d74035812302060f641e883dd19ca111c1ed8ceb17522eac1e483cf06460bcc74f8099193901ae22383c909521a9419180ef08f211d4312806a8d4b0f24179857b0d4a0ee42de88de8297326c1ec83d1079e0e741ca814b1c1238146ab867306a2086c2c487c10f8e1f9c3e687270eba3b9c091810307b20f6c1e88e07079e0c8c2bc844d1d3e34622bcc2f30792360a04cc1171396208c07584750772026431285788297052c1e885bf87b63524706414b888e326c1e7839d072a086c0a585bf0b121f043e387e70f9a1c9c3ae8ee70246051c081834f07920f3c19182f31b060f6c1e88d1e8b7f0f6c1e883cf0ce63384707414b8436326c1ed83d1079e0e741ca8d5f1aba19cc2c487c10fce1c9c6a58447079212a403b80730b7e31ca0a4c06907b60f741ec83d1079e335c6068e0519d238346ad84471dea052c0a3808719060f240a4867b05f6360a66bc06907b60f741ec83d1079e0e741ca821b19b216243e087c70fce1f34393875d19ae0f246a78bab175233946758ca7088e3bd41a7812302063a7c1918c9d05e6045c0758479003602643408cdc9a9f0e541ce821b0b121f043f3872707b20f446a78d5702060f241e78ee70246017474f81171a31353e1e48395073a086c2c487c70f9a1d743e087e70e4e0f6c1e883cf088e353c1a78d5302060c8c1798d8384be1a926a9c3cf1dce040c09181471a3f3a7c68f4d4f87b60f441e78d5d1dea352e091814719f203dc74f4d49879e3382689c0871909336603483db07ba0f641e883cf0cda335c1e48cd919ae19b403483db07b20f441e78d1319c2381a689c3c904360f6c1e883cf073a0e54223814908f211cc6ae80ef022e0ffc1a78d1f012600bc77387370246017c11e8e9f0e4e1f9c3e0874f0e36161c13c81d5008a08b40638d8b033a02a266ccbab19ca33ac2238dee99af326c0344ca59832021c6534c9b87a2318c1e880871a7531e605a8ec098e7005c1dc4c038f221e123e1c7c30fd21e120a4cef50292336238ec7e90e393006163836697ff18bc3034bfd8c7a3a625fdc63d0182107a38fc7d90e3d28560c881ba80d301a433683cf142a2ff46f38c79043619cc5fd8de507e51cd63f3873497f737ac1e483cf088e1364239847907fe03bc08c81171a92344c1a7809317f600bc77387370246017c11e8e9f0e4e1f9c3a7871b04f20754022822d018e360c15380a897f713642238bfb079e335c1f18de91dea1a846f14bfd80d20f3c1eb83d507a632946398d4f17fa02346a54bfd993619b409f807700e600e401b8bfd0cee300c6008df91aa637ea5fec13f17fa2ffc6f88df31aa73b2413184dd0d421bec0c482f1059d353e6f686771be9352e6a786771a95329650a8e55194935362238eb4994b28541e483d307aa0f5c034866d079e02346a78ca51aa235347788673029233646a94df7805e01226f7cef50d4211cc6f1ce99094533762bc83b899b3111c26c86a108e6128c638c63d1d2d15e62bc85770c0d28560348a1518e2022c63c4c9b8ce619d46f74c799bce19dc6f14c7399ba19dc66c4c7198ee19dc6394a1580d20f3c50a8c791dfe326c336839f07360e5422384db08f211cc077811507fe37dc6388d130042024c78080589bef0f5c7708df69e031c2438687e70fb21c9c38f80dd061202aa63cc3cf18f23bfe1f98eff1bcb37941f08ce119ad3bfe1e98f0098f3285463c8f171dc30f3c768c13f1dcd31e663c808b18ed31e61eb8c791bef022c60b4c7980d219cc1ea83a9079e04fc0458c7b1da231e250acf030116023461d43f380de37a41ef8de480df0f541e98df680d7111c77a8e73095101a678c83f31dfe3b84037839d072a379c66b858900d20f8c03583e10f8237a46f287e70e4e39546f18f1b1a26044c02d844f022604dc1e78ed101d21a341018a149e3703fc74f4f1987e601bc78bcc7100fa335a78ac44f01d106560ca820e9da3137476846a78d4e12a2789c0cf03ea0132788c5f50bfa1a3a787c6a10b913c3630d868e9e1708b40314f0786f6181a782c57b1dc53bfe03783f31e0a020466b4efd8af60ee2771c22d1cb133de0c881b680df33dc1f983cf00de3bfc0818d4880df0fcc67b8ee100de3c1c77183cf00e6004c689875182263bf402e406f879e01bc39bc02f00e9) (ReplayFast.packedGroup 6 0x3ce609f83ed1dcd3cde20a8e5b1e4e3cba79ac3ef04c23afc7734f338a361512798c4df08f13cbe1ed851d07013c761e38f1c9e5b18b41564f2b8c560aba3d8c09301ea1ec2794c1b70372143c1554f278ee61e4a792c41507053c8e115859e9e43097c1074f1f8ef61e7278ec59f0b461a0c2f4445388a60be40754f1b85ca193278cc01903713c36225844d00d53c0e2ba822b04113c061e3859b0e6b1a1433e87d50e6a181a77fc1231d0b03d47424efd879608c402f4efb8f3a124a3ebc38b0fae0e2277ac3e900e93bce11581fd0bba0a4266fc3ef19bd3bc63f080449dd70f1c341859a9dc30b841554ed9868a199c3584e8b8a123a2a76bc6cf0d153b461d283b10b3d00de0398037059d3b0639683a29d7b11143c0873101b11fde3fb8e29819e38a275dc4190189396e21f8e5a9d6b0d040354eb189263aa63d087749d4718943454e9f888e0f947204e9b8466016a74cc1f700893a5e35084a299c30fbc6704e8f812603e406c46698cd20bea746c0bb017e007a744c39100913a1604980d89d03102c23d4e6982320f240304e5d8452271271fc3eb1c7d065603581949cb712c422f4e59806a007a727c3c10ce21622726c3a500b9392e58380449c3308b402d4e178452016a709c0ef00b5383e1b281889c1b07f414a4e0786ca176414a4e05821a008402c4dff8a5a395a6fdc227037137e63e785ae9be7389c2208df301b137d6201845e9be700443ab4df1888237be04980dc9bdb14741c24deb870a16bc6f4c7cf0eed379e0f882969bcb07c40224cdd8326074a588c359162133660fe804492b311143e847f7962201123f7c3ef1dcd1fae1f4803b00f11fa629481d28fcf15ec7748ed70415149e293838a8fc307ac0fc82ce8fb30fa401d80728faf00bc72547c9809e1f223e8c02119b11eee1138cdc8d4f0fac35347b180a63a8a3d5c6351d791e56316840a8d3710dc4ac45238c6a148a292c6350a490bd614d82f48c8718c432146998c661a6a1f9c6330d31037602980dc87030dd41c0438586ea0e1206cc05301b101b6028806c87070dd41c14059809e0162037c06f07e51db61f7879480df0f44037476387d63bd23a4c76d0e911d563f087548ec31d8c3b047318ec61cc2392c7630e491dee3f4877a8e731fa439c47198f561c623d7c7d10f611c5e3e8871681331fac04c47a58fd61eba3a5c7ef0e951e6e3d287f68ebf1e943af478d8fb21eea3bfc7d90f191dce3ec87728eaf1f9c3ab477d8fce1e6a2f7c7d70bdd0e8e3be83a28ef71dec1d147798efe0e8a3abc77907450ad63ab82b48eab1d5415a4de38c6e3aa26c5c6f11d61360e31d8e8c9aa718ec7474d4f87fa3aea6a5c6391cb935261778e889a4318ec7344d1f8dbe3a0268ec6391c99346631b8e4e94a718dc52949618c7625821c7c377071d1aa631c86a88d6318e435846ab8c721aaa327c6370c9d192e31b864a8c9318dc32446af8c721aba04dc2a501350aae14f82aa8a6718ec2994b418c762d0229bc63b0a6d14be31d852e8a6318ec29845358c7614d21c6c37707190e261bb838899f718f4709441b8c7a106a211c63d0845107631e841c884318f4210426187de098267cc6e31d09338e1178e5a99bb092c0998077076239623e6c03b07d238ea3d0c7cd0f41336602780f501263a6c02c4cd7844e396264fc1b70c5639ba64ec3e707711f5622587d49937033c0fc804498e70e941d78474985f093c16747cf8f4a1f3a2bfc227049606441038e59076215fc17d8076984b1a5c2d84c0787de3b62588c35f160f00c401982ce8a8714742a14a4b87d6111c26d84a493970f2408c822900c127260fe804c938b15ec1268208938719dc23042618072098403a494f82860b3a3eac4490c0d0fce1f983d907b6381a0ffc1ff059d1ede37e8f0d0dfd1ca63f487288f2b097c0a5457d845a3baa0cac57d03291d7632287008e171fa4385473586f20ee2393c10f01ee327a352c2a11c31199646c88e50d7623822dfc6650d5916d633b8588840b08141dc457984b60b3a24dc02f00890bee150834305f50e561ca810701e60424617439b84be385a1cac395022203fc6124395987e03ec67d416f873a0e6c1ca867702dd11a631b8a4a80d70a8417d406980d201ac1e883dd1991119e116841f832208321e7c63d083d0dfe3f087b680d701ac03483cf19c20dfa1cfc187030a0ba41b4437f87b60f641e883cf1da2381a191c2e9008905be77d8588829308ec12f857b1da502663ea85ee80d701a41ec83d1073a0e6c1ca806b013237f47028d570cee042410d8148813301a41e8809907ba16fc674414b8af6172204cc06b00d20f741e8839d07360e5410d80990296338c33b81090291052e0b783d1028e052c07981091a2d052e1e78ce1029509e611e81d504f1052e10d83db07a20e741cd8395029637fa0b7c21b07ba0f441ce839b072a040c7798ce3029719dc0a4c5890f8e1f343ca84c908c1036e00a81b88133086c035806907b60f741e883cf073e0e741cd83951aaa329c6ae86770b121f043f387270132048c0a38cf901fe036a04cc06907a20f3c1ee8ca707b6357412f807680d701ac0a484e9029201a40358c9b095e05bc1a7809902060f741e88ce9079e3b9c09181470296347204cc06900d6326c0a4826706da05bc1a7844707b60f741e883cf0132))) (q (q (ReplayFast.packedGroup 6 0x370c14680891a85095e12b8ef4851b0a3428f802f1f7e05e424d451f9b863ce46ea84b90a3d148610f80588a3f2c6428f828d0935147e0178c071bbe3ce46ea828d04ce2fc45f980cd019e30bc1f48db70726108420a85390aae15842a58b5516b6293c5ab860d05b6148428f81e31f2a13ea58ccdc3051a2fc45f990031ffe350c58c8c6b00fe334402680cf1e72401401780cd1baa30bc1f48db70842320a58cc28d1b863ffc6a190031caa10246e684c508062c62803cf8307e93dde1148f769fff020c6fb8cd09f331dfc3c34de19b863e646ea84bf1ffe37846e683650232062a7ccc13f1f320fb41428076a00b3ce425c8dd4a007370c146804d1bee3344041807f1a8631ac0bf8e16a0030054289838a9cd300d41c5458b89de14ba146cdc32002350c1418bf117e63ff4668828d00fe31aa146cbf317e240046a18283051239a47fe8cd107ae07e40f8828d1caa016c6e680ef02260aa4686858b200237c66a18e55098a37322c5c44107ea1e143c8872908c237c433682f3061a162a734c3bb077e37347348c6aa003370c1448283010602246688c6b0e6e0e9402f4fff8966370a7fec02f03f207ac75f80708263025c09880e69ff70b841544ff983d2063c0db4ff787d21e2c3c187cf0efa12542488123082201e41c7823d0a3616ca7fac1750fb13fce1ea83d31bad3fc633b856f1c493fbe0e1852589da149220fc22f083d3dde02f83a51eed3fb608484b71fd710fc1e089c28ef710443bd4fe98322081a20ec0c108393f9e09f87d89f930a9c55c4f7b888e0f942514a15942a08ea64ec37719393176174836a975702e41e74a73849e094c7144a6f87ba3f22005c00b034129b624e834b0d5d1d566598cd109f2333a16ec3cf1ef61072057c63105ba02bc3aa4a65831e0ecc019801e94c73f9462e475d8d021d722c5c58b14f229b417e8a728b17162c537830914c9162e181831514c502ce05b80b3003d16162c283990b152e1e5d58b87010a2e5a5d5c07d01162eaa5c6c511045e14525c2cb851719368e27c8c688e5b1cb43c44ce983b20a9c0d34b9f86c6392a5cac7d518a632dc03f8d8e971b2f545cf807f17192e165c2807d01162ea23eac7d519d12e165ca8085170933a6631808518291f5603e808b1991140e28187d48d3718f431b869a998702f400f4c83882a2c8260fccc318ba307c0428c82998733a46d1807f198533a6045807d19d13f9610c821f1ae53f8e1098c4e9fc302ec00f4fdf865a09b40e0865e949309b40e08a4881b3024c07b80d89fbb00a41ee806c9fb701f46644f6b87a612e41fa4b479b7e04b46644b438c223daa500c53f14012cfe31d86390b85257e27c8bca8d37257c34d8b3f085a10a45a34b3f968610cc5ad469b886a1a6c2178b3e9487290c596854116693f662b783d50ead3b563508ed49faf048c20884968ef7048c252447d887e0f4c3bd4477870e173217cc477075211f217bc2f705f21aaa05fc0bf016a011a7eac66105f53f4e0238049038e38d27e8c69709293f3e1e48f5e9c4b0f1471280589f9b050409d87e08d2304543484fcb882a3f2601483829f8f0a0c1044e8f88823a3a7e2c5750419396e2018e5a8f331d843cc445f88be3f0e721878907e93f0638480589f7f092c0384ef182623bc27dec1331dcd393672687368cbf0b5c32f4237879608da7ddc02f180d3ee60e1853d03c139960db81b90aaa1f4a2d2c6af0d520ae42f9864c8b3b16741d585a48397007c76281cb059d197e0f18e6506ad197632e865f077116462c885570a213ede19a83f29f6b14ec291426384c604f403b4527872200d42934fb38792046423a4fb18af6335a7d7c33900d53bd601d8ef49f5b1b441a485bd1a953eae2f985f70932107416386ac85f7037c17d4fa987a60fd474a84909f4f196c3564ef9887e3be27d2c44707d60ee23dfc7310f7d387625983f48f771a8470e457f8f7615fa7d1c66104193e861a586b09f3f132c1fa4f9182263e42030c46f00c13e7608b80609f371d5c3e085889f3304fc0c44f97822a113423a4f958f4a1d027c9c4d91d2d3e4609b81849d2f0fac74b43a38746390c22e4f8f8c6e15a27c3c1151f0d3e361c18f63085a029a7c5c3ed027e01ca7c4c68309be11e41db859a9f0f04dc0c34f8586ca0a5a7c1c7570f053e061fa8f7f8ee61e1a7bec4410ef53af60498ebc9ef70f941c54f79889e055271fc57b1c7d3dc62b985c89e4318ac7b84df98af63c823bccdf90ef13dde114824b00be01d41d5801504113dd625587789ee70fb40394f71836a0ab27b7cee7068e1cda3ebc3e9006a1f5a7b6c3c9022e01727b5c2d50c853da623c84750c4a19743034f4f81263d3a7b3c667068a1aaa7b2c3ed028e3b9a11bc23700bd3bee3948efa98f331e40234f63884a0e0a7b0c7730e553d7e114805e9ebb0f1c2cf47138e2601627adc0c108413d660178e3a83ff07b40ff4f578bbe16827aac24b1de530be0398c2f00e91c9639287989ea7064411781b88af309642bc4c2f868e30ba7a8c3fd079d3d3e0938f4d888a03626f6c3db1bd9253e0a2894e9e9700540dd4f498126029a7a3c56f0b0d37ee0c88dfa8a4f0f9c2934f45879608e40314f43879608c403047218e421c3a78dc6211e351f4609687d09e8310547974f3f85ce080279ec049002a3ca279dc66105f5) (ReplayFast.packedGroup 6 0x6ea87cc6730216389287bc3d107e943d627a8dfaa1e718dc31c86fea1e33b1471441cb960e072a6ffc2511bfd43be1d284a4a1db38a47254ff182223fc2875c03b07113f0607a90dd1f8143a60858058a18700bc8348f3906ee41fc84290c29def136c77b50e7805e41a479a5075822a41d283ec115089a41f21ecc10d0ce238921a1c3d9068515c60178e2a888715c42218756a1cb074429a50e3889a03b21c2c009070943863118516a1af0f5486b50df85be0b3a81cc053088a40e286ec3df0685436e26d84470d4d43660178070a1af15bc2d750d58f860fd27c1c4451f05434e71481ff0089434639880dca19f086c33b8584a19b147449b438b87d20e2c3ec852b027a04e4865c1ff1c5201322a2c51d0a89432633b80ff08c138761e98e1ca18f04cc34850c5a05e0aac31382f8a1870ddc1f48ef50fb204f475f81cb03a2353c1c75069819e41a2860c1c7040142fe3e18584a17b0cec1b450bb8f0e3daa85cc3511abd42de2b783db0ead42d637a836ca167086c33b8f9aa1630cfc35750a780a6429a857c21b0cee42b62b785889d9f08b476750ab86ee0e4a78fc053088a3c7c24950a987923782853c4411fb1421e84383f4a14b0d0c851c7831ed53af60298ebca1430cf41b3509f8d42136437f4097812e007a84ece710c85426e14f82a3037542662668da6a12f06bc7fd50958ede3c92849c3a700bd42460fa81e9059d423e05a82ce81c3064405dc075075a0ec41f6801f041e01c405d80e0a11b0f4c26083f48faf0e441bb90850fad41fe1f4907e8b6b086c2da4f9b8ade3e6a3b0c7610f95422e00780aa9f3b0f247ce50898f1e3fb2843cfd90f05124e093844509253b0602984451d8203c2766cfed0cee3b3283ac44d01d10d0e029907481c30d0c0708150a10b00bc76250839c8a0162840c44101fa118283fc63b0c7a00ec1c7507d826603a27f0c3d51e4713441fa425384a604f403846059dea094c1278fe707d200ec7f0839107160e24026863b19f6181471441fb86be07ec14b4d6b8aea3c8a6a8c3d507a235426b3cd6b097e359a6b4c4b3099635a26b1c10d1ac541ee31d838e9fc307e40fe8ef504a6093c3ec83e906ee3eec0178ec520be0e3c31d85131fc141e61c98048a0a30e94828507787aa0fd283ac4450ead41ce00480a4a0e315d4125820aa0df130426a8e10a0db048c3498494a0d70fb40a38072864301648048320a0d307d40224eb5841a3ad4104443d8c8210f2833c3ed027e01da832c01d036d418e31582aca0c317cc2fe8514806f3afc01b505f8c7a03041674f8f8c763e3a82ec78b07e91fde7798297048e09243fb4c2587be30927f0c02f1fc21f8282dc6230a2930be05a8c2ea0b302d40684ff1844a3fc2674c02519d1292616b8a489be7014c6f947d1888a1f427ecc3bd1fb13e261e38f889f970f547cf4ebb87ba3f2a01ec03d1d7540fe117903e8b970cf42e55017865e405a808c33320213fbe29e8fee9c0b0f0c70247ab8a7a1eaa20fc575083d415e3728de2a0ab189c75b5053817231c26a7c63d1a9d352630e8d48a0a30ec42d04e89806a3a22827c0b502a93a7e1bb8e9ea09b113408a8478a09705e4348504986760992823c1f70099411621f8492a08718ac2884135826a0d640c3429d853a0a64010810d0155410625e841507b2124a81fc1f7032240f628581b8a0770bc4326472d8e5a03c281cc3df0ef140de1e384749ebb15d47ae5035882210ea7a7c3b91e0f0de478340f181e23d3a11cc2390b4540ce2bd820a9e9303c47a446698c3e1922071c0e30cd140c61fc841a8b9705dc62e45c58b960ec42e24feb89663f643c78fea9e4b0f647924fb1849a3ec2817c62d1d6d40b6306854120570b6c32150298b4e0fca807c333201d409e2b18a50a04b0b7c811c6270559408637382eb1c79407e23784eaa03b07c40dc501b8c36192280cc3490d5d405e35c90158caa1a62809cf1b14a206ea7e6cfcd0089388e71181a4a023196434c500f8cb2123434c464f8c42193a806c33d06d50b9617282aa8c9f0b94327500b85ca188415650099a2a1c3a802c3c500b1400e1bb837917553ace17586db1d652c6609981130ea2017400983a500e502fe02480bf03fd10e617682ce84c711a4022425784ae365c5f88bf31b8610e4042808d19a2350c58c83ef005e09841318e291f2a0e4c0234fff86a219d43654f9982661fba21ccdc304ae365c21c8b191f313fde10c8c6a8873370c12b85e51b2e10e47ccc08519a110e66db82571b2e00bc045808d18d6350c79c8e551f2a37546e680c7077612cc20184151ed63e6421c4f95808e15940224df1876a17326f0c22d00bd320e1f4803b0fb20e2409184110925301e17182a896333bd412b8b190722097c2f24b5b811a350a58ccbf10fad29ce01d878b1fee1f3c1d085ac851b020c6a142579b860a3463582570f0a1e445398b1919a2020c6a18e551b9a0eec70b80ef022634342208df488fb0eec23e4a739b8629cc2698d4294e72d6c5398cd096b70a346358dc3010637c25abc0291bd9095e6e1828d18d6095c58c8cd10106350c72a8dcd16ab0eec26283f496330a347bb8c6a94e70a346358bf117e612bc6f08a73149f00bc726817100e1095e1ea83d707a2377c66882571b6d147e1d5820c8937155c1b8428d9b860a3403f8cd0851b)) (q (ReplayFast.packedGroup 6 0xef47e587c310fd049e09380f1088a1252389c7130f9521fe1e091108fbb37b474e85868f9b043c232457f85b60772290c10f028719dc23240e18c4e0aba04ac0950afe0254017824b01c102567dd809517ee02543e6809502863ce45f58be520fe2f745e683bf0a4212045f745219e722fac83f8bdd06ea00bc1258f5500e22fcc09985211765050e04a8bb902861f367bb8b92828702540448be4812b3eec04a8bf5028602547dd87cd1b711f262228efb1d091cb60868e051c8a396a0a1cfbb012a050c7bb8c6c82873eec04a8d8106fa37140448d450e5a088c6ef8f5502851cb67dd80891a8a3ce46eb83bf005e092c0388123026625646874095812a00bc76283ad1eb118160998073075e03b2290c0250ade088c7e0449787b61a5c25d8415092d13de1de83bb1b9912f61159070892703ec202c0230a41050e017824b1ffa41e204ac143012a092c7fe911a83f310ac1fa4145878a0ef463141439eee1f2462587c9080a0254017814318d2318c61c824b00ea3bd41f684bd18ed050e3e48143080a0254125802f00e2048c03a83ed03f218141ed8145188212047a0841509720e5c7584145805e01c4091807507da18140fc8211092600bc038807507da3eec0a244d38bbe35aa0a2c51d06fa134c63c80cb09ee0514021896b12ca177c27444938e5a324a0fcc60507b608440178c43049601d41f68c91098200bc03a83ed192201c462184f7082a07e40f5894f1866454424987a78e621e9a302c2111902092c017807507da31fc0388123187a13dc0fc81eb0c0a253c2228c2c8f931f248af8d768f93087c0a1472d8e5a120225ecc75098212f23b0cdf30f1d12f6017807507da31d461d8071019612f40fc81eb129e30ac04980f10e561c7c12744bd805e01d41f68071008a41648a182e305e2177c2748c7b054e1904567448189023d020a2c9610a6a011415d905882871f3425e8405012a00bc3b08c6918723184635824b00ea01c41f6812318ce1cb4017807507da319c0388c39211a1e1439480f1185205140a187e1005e01c40a2822b05220a3c2ef906e8ec312f4202809504961d840178071024601d41f683bf0112350c69f895919ea05140a187e11a7e0e4c2109153052a12e420a85df09d22c823b0c0891a7112f63e68c631a7602548ae8daf049600bc03a83ed1b7e01c40918dc1020212f4396c3970c0b10548208ea91e5d12f66e08059097a1c2227bc04522820a3a25ec76f1e8112063b990ba880b02542408405044213da240c7cd012a10148ac83bd097a12047a384f909ef457c6254481877a0f543e084ab0ede1e2c27b908d187234e402783751fb241dc28e8481070113de63380891a7d12f663480891a81110e437819d10fd10ee27c87c8880b37046318d3b1aee13e408087c8812b3ddc04a424f804a040c127438389a6131469e42538e5a3daa127c2a70149026605c8420812b00bc127856f012a3ce4302809918c6319c63083bd06ea3dac3c190dd1f7e30a204cc24f044a0254127858122ba456c04c899b21f23fc46e84099805e336204ac24f012a312c110824f012a318c1de83d51872312c08182a70132178463791150ec2447204cd15918960a9c61c810318c6134c065915d18ce02641c883f518c21e143c184150e3a1dbc83983828133312c15381fd009a301c5624095849e45741298d771a76032c11183c502020164386877f0e3e1c243b787110e7a00bc5ef8be3009e43e415380a5015a003c0048011012602542028e230342341c27b906b1b7e0f7c25e844301321f748168f25087643ac6d7425384a6093a8afc0891a49452e2748b6c84a708941e2915d0112042c02c870b0f0a3dac8ac8d3e849f00bc0fe915f1eaa095c022802f04a638a4127914aa2bf3d546e18d43011231aa0d2c2a703494576010802518953b061ba8ec09c47042c1538e2300b13b9e0b88ee6a2b7092c88c515987da3d62875c3e9072210448754fbf82663efa8abc24b1e05455634b8b5ea0b70dec1d383b50b42416c2cf51538726450402644958e521e7424a4c9587aa0f4c64a5151992203c4621514f980e01328a6c0f31885430e09c90c2933700bc7ac824b00e244640bc8171133631cc2ff85f30815452e017807102ee0a528a4c36509be062a8a3d06320461672837cc5d00891f26111856f0f9137f6266906e899f133c6fe499b875e0e946398eef08f125c64ce89710912266a8a2d05100e5450e0178071052a450605a913f85d2034289ec0ed023d3de67bc80ea887b134421e4c9f9bce07be0f88191193e44120f3c1ef03ce0b3a89dcfa31d6944e632d868b8c361a2a89bc22b0b41420e0889083226b19d477c51338cea11927e8c3e3088a04b47e85131a22a1f0c7f0512f867e1722895c1fd1d110946128912a8ad718ec31b856aa25b0a7c15181b69c9315ec724512b84aa0b3a894c5d7049a0a42617cc2f00e5449e71e864d0c3e11ea86fc29f21bd44961268ee8829709340a551238ede1c22890c7ed0d31447e3728f1aa23b19cc1a98326a23700bc77a9078a2330d942f08e0ca22f0a84151820ea22b19cc8565113897e0fd2888c6712159443e3e981baa21b18ac75b510b9c86118a884c1f31d11441e01a838ca20b0644113901ca20710fc22e51018742117287fc557139143f631582aaa1f315bc87c50fb9e36) (ReplayFast.packedGroup 6 0x40405d829f03060d640bb817d06ca079c78a86ad13da33ec145898119163762080ca5701760b8c14f80ef0b7e081c0838c89180e0aac5918c1b020217c4315835903ce27b2644c5bf1c25041e2df80ef00b6081c52b810703060d86077887f1cfd081e2df80ef19fa02ec0fe83610aae17842e5805b13da306c1034c339842020c6224c1b85c644524f6c0e51e32301a103c2e301760d844f682850b7e0e541ac90df0326081a1b0c1fd05c643f41b04ab1874e0ecc23a43618b7e0a7c7c78ab10ad2402c0dc8f1b031e0d82558cc330b7f03bc8718183156221fc2df4ab19d36301a2dfc0bb04fa0a2c871835902ee0d9473f80ef20ea03a478a83af07520edc2df807700ba1724085810f183632346448c8f0d2e2ac267eccfd180d26664cc89b7061a278a67ece2d05c602ec75b85f101a20d6486f81cf19f9445643f91118306034267ec2271fd130ce87a8290820f041c8a68c32820f03ec0838cfca1d718dc31c86f69ce319d43398dcc8aff39c42bf4a578a72193c52b50bb8a5a15cc1f38b5d0b91295e60380bb2222295c1458fe896bb18e419f90de96470b8c15585f1053e172c1b0818f1645295e17182ab180e17dc85d90eb22220a440da8a4314ae40bc87181831bf22d2c5ae842516c14446875828521ea443452b50f5867618ec0e890de96ef2ddc0a650eb980e02ec87550bb980e02ec85d90eb85020a1c0d5820694b7296c49f50e385c6034286dce91194602246644e9180f63a42862c07f1945430661c8c630106305285dd0f5180d422609090e3023539fe08580f71cfd421e171829f055617c48438e28930b26142a089d4a10f063c80e5041855617dc04d4f79940614f44c84b779ef203924cfc9fd13760c344cf4a65876a00741074a5b8a82219252bca5714b62dda05dca65180d00e60c9803901752f0e4148827084e20ba500c98f14022812532c2e3067229941b38191044e2c8a5ccd0df13db17c415549e793ce2e240848b9893cf04440838bc2930326044f689e7091e27da4f6c48d091227b24c0c97912ee121c4c0502398b2021460d4a6582ee0ce417182ab0be2437c53282031f7605f41138e1917293fde03f8cb69f7700e40384f5987820f1463247e983a61fa429690789bf30e1c1e74a6586720b8c15585f30be23ebc3158191053e299400d8df89e9f086c7fb4a6582ee05f417182ab067217c486f85f31f5e29940734b2385c60aac315901c8a6b0ef4843450786fa147420a853501322c8a228d0a70f8242b21dcc575045e107c0c8859f0b42143c283913b0cc23c1c3038451077110e63248d190c36166a130c3ef005e09840238049188602dc21c4f27849a40ca5bac1af1425119e11684670756017a331c6630d511d360e3826484171d3412141a788de1a320d1c575041500160d3800503452c3627c8dca95a33c9c6a04aaf95a20bf45864a95a2161f1a514caaf00ce28a252cc3c11529295e5ba8a570a7629625bac5410a7e2dd2793cd4309f234922c6c67d0b1a1a147a74a95887e42348444a8b8fde048c8204a899e4e396a509c2e1204515362a6896094230cf40bd8154941f283c5448a11091e2a52507ca8b141e121c5094a8b891212345454b139f762c4c7ac8b16963b109458e4fbb8d263eea7aac6bd1ea93ac61e38eb08e5b0f0c396434386ea0d0a856c3bd1e8d42861de90ac9c3b0eec70e4d6982e64282266c4cd1ad13ece26d8fb293370efc4cd4f518282436a05ec0bd1ea12ef65db8bbc981b2fc46064feb87763faa539c3df14e53da61db8f68965f19045974df5877613146fa4fb3888e3eca85bc1131c2d2ac65588067145542361ba90b69dab0fac76a508184aa0d64147507383ee3a22838c13921a540d63948e8e81c70fbc0714f758ade3dd47a340e399be15ec12f8015002e0ee403b80e31dd13ff65ab8de91ff91dee1d483a51fba1dec5374ffd8a3a15bc1ed85ae8d5716f41a486aa9fcb368c6254b1d88562c727ecc01300913f2e1128fe49f8b043421d4f319e62095a7dfc40318c93eee5898fbb1eb31af47ac4fbb8d6a2c527acc6c317013d5635a86bb16193d2e14082e721793cc6111821d1ad93c3e12b8c53042e312a77dc28321813b167bf8eba9d631a0c7984ea9a0c6166a74ed0610b353a5e2b785b5878216d2348c1370d2113ce1e19080839b073427985329cb30f8420a8eb114dd3916175861d0de61932704c5551a31358e10c821f1ad9322e5048a050d7627c205bc0b5016e01ca5fec4471d2e2ff43b14c4380ea0d1c03941018202358c6214101820a04046454e019e96012a6fcc1b905c2424458380969be70ff405e809a9a1f187c3264cd9976e2f8263ac3ad00e92fc65f88cd917a2022c63a8b9099b308dc04a8c939722324603f8ba299030fac78745b1891a16c2302c11300b90a9615082a50c0930ee15182a11bf12ede61d808d176d31ee150829f18f322d463bc2fd119531d62ba82a3054231d255ac31506062ad263ac231041930ee6158ba301062eda615c09517a12f8e1198b20834b00940d24bdf85460a848924bb385460a841158fc4964307c48964acf86ee0a8c1528e5893370f0c6de400d800e00347ec41438212050a4b5c51b0a7e40d41c749659c0212dc70445038a12140a4a7c3af08f511f61dd847d0f0a387243fc2e321891f2e1dd8fca892b)))) (q (q (ReplayFast.packedGroup 6 0x340c0748b2307520172080c05b05c6026c01f82c506d21acc1b38177030602ec817810116922d445738a21149a0c2c5438f21169a40b43ed87ed201e2d4c36f8b4e82030b8c04d803f058a0d9c0c1902f00b602ec080830f15c1040602d80bb205e04041878ae48203016c171809b007e0b141b4836702ee060c16580bb205e0a7c08081070a822c1c15585f70c5625745a586df10fd041e30586b302ee40ac3ed87ed061e286408386df15d2046e24683372029041e1878ae282030c3c51a405b85c6026c01f82c506d21acc1b3817d02ee060c05d902f00b626c408d8101136e25d44ed89e1130e182c81587db0fda403c4f286df13bd0406171809b007e0b141b3817d0306046c4d8805b06d205dc0df80bb02021b7c08341018d6640bc080866d1302055c14d8657024a25e44f989f713120cc431882db20561f6c3ac87ed0ea604ac34c41258cda40bc17c82e308ae10c44bf8a0d1322123480787f10fe60dfc3d4842509ae26944f58f2113aa167409289ed03560f3c1fd84a900ba0fb45ca41ab86fa0e1c7f78a02824b369c04c80850fb233ba08dc9b105c6026c01f82c506ce05f40c18369205e049437589df020f281421889f080b714e4327910d05c6026c01f82c506ce05f40bb8183205e14c487a8fbb1cf6322417c89770bea09aa01fc1070a72193c0838b7b00b6046c103836101360edc29c82e3040200fc02181ab104a007a1dbce7b020e2dec02d811b06c217c419e82c90b7e026c817829f076e322c17c910d19122614020807112ee17d44c1899312de261c360845700ce05846788ec9195117d62a089fd135625ec4ee845700ce17d24bbc9e1141626bc673899108ae17d61378cbc8a6314c47bc89fa8a6314c44c5853b131914c629f854113f113be1d68df0876f041c5bd805b02360d842df82e3076e18ac2779062876f0d845bd805b0236041c5218a010a7217c419e85bf16ba0b8c1558c1b0bea14c429983e7070e17241db84ad01a2060c1ae84c7191113be29c81b3140234842778531217639aa083ce7b020d16764ee89fb086227ba135c431130d04964bb89e2820f26c45bd805b023640bc08382f906c217c419e85bf16ba026c05d82e301a20d740924107820e2dec02d811b06c217c419e85bf16ba026c05d818319160db435986f3135a0b8c81783291e42281c2ce89bb12f627fc4ee89fb130209ac4c5804313a116761948a070c2628144de897d141209ac4c7804313a509ae32b829b0c62070416d902b0fb61d643f68753202a04ae09582f4820f2dec02d811b06c216fc04d80bb133e13d413581071916167450389a10b063fa45314107a05e266417c8107132a115c4ce8431134e268a4cec583034636a24cac431134e282a135c0bb0b7e0d845bd805b02362654135902f01760d845bd805b0236026c4cc89b1134a10c44ce8c8b134126c617189a98c420aaa4d3cfe92015267e5bd805b02360d842df80bb05c6267c7f49062934b26fc505830d134526564d289b1061a26524c0c60f0c2a282a08dc17d0235016e70a805a92e70b6c0e081e080b7016c1e48c5880b741541b085f1067a16fc5ae809b017640bc171805b06da060c0be8f1b024b04044b9812512ef282c21889f4824b3c6c4bb89f7135227cc35a89cf1b360c34137899d13e204944c449778862115c4bf8a0d19ce1adc2468cf120ce38424b9c9db134e278c4f286b71b3627344cc826f13be261c092c1af0aca080202dcb7b040e0d842f8833d059216fc04d829f1d9204746608e4d00b62064817897505c625cc0218cad055a402c64685f712fe3a242138bab12ed016e5bd829f0be20b24764811d0b7e39341b0809b1e86016c4d889b9130234ac04181251a01260604080851a75016e5ae836116f60a7c2f882c91d9204746608f430176026c2df833d1c9a017402d83a507520eac4c0804300ce26e44eb4981823a393481782e3045a083c156900b1c6217dc646806707222eac25684e31302291c1378cbe9373334433b8cca820f26e408389f4998314e41718b7b053e17c41648ec9023a0d8419e85bf013639343278cc120c608047a18cfd135625ec4c5826f1a2f019c65b4cfd8a721d5467385411306019c4b74ce792fe019c4d74cc1853e17c41648ec9045a2dec08e805a995b010400f81ad00b531667858c0696f717c419e80bb05c631641db8b7b01d132366468cad010202146ac4cad99ce02346564c8f896e12cc6974c8d9a6a33040418da09917060c85a4985930a2742644c9f313de15044c44c598b7e02ec7698c0686c30b8c8888360929f0e944a74c2789723b0a079cc271a7a03cc6844c27821203fc67a4bc38216408c63e487f81de21fc6038f1513da081c73f8063035a007c1d683b309510d862f8833d0b7e026c05d80ef10fe0d8402e83a5075201dc0748727821e2e6439380f7010a345a5ccc0f71a050d86077836101ca03a400c83b7041d2c8e0858c5894af044407f8c2693db0e941d484a88be30b8c5cc45bf85c60cec5cc420785c64102083c30d133904064db89bf086226e204dc10705c60aac2fb809b0c5618842f88cfd040e301c080902f053e010c02080d106b2421c714827d035a395c6fc8bc3003d081e083817d023a046c60383c912c5041e171810701a1079e04a8cce820f0b8c155862b0c4217cc2fb85f1180e) (q (ReplayFast.packedGroup 6 0x2cc59e846f16721ba473b40b385b21b0c18d8315060627645638adf0166255c06f90971489037e06f8b310c5606d415740df85b240b43ed87e50e961c140d682bd057226f4196826d03820d5c0ab815d143a037c0a68065048506b681687e50e0a1f8c3a2854105b2080c556832d04da25ec1ab819702ba0ab450e85f305f502ce14f88f705c6301c7909097032e06b45988a45016640b42a087e30e8a3ee44b98b33155a0d040e842ab96762cac1fc8b2b08622c7c4e9842b164e0bb405c82ab01a127562388e2e93a710ac5938049006a414a1fcc43712ad0aae1fc8a8116060c4418c8ac7167a0b84155453587aa14d21fccb3913b62c0c14489d51656274c59d86c71b361bec218842b163e2c9c31283f90815274e5818cf9167a274c18a8ac693ab2c0c4ea8ac705c206bc5ba8b3d13c22cec7968b1f086a255c0bf831b13b127863778e8293ab2c0c4ea86e90b2a1a34237831313b12776306864293b72c0c1388aad04ee291413a8a8113b6080c56f49db85fa0c0c5638b751679275e138832d06ad275618a8b3c93a7158c32749d182fa3c224e7c2e7050e0d9a4e6d02d0fc61d140f249bf85be0d9a4dec203155926ee16f836883a318ec0e882ce9373155c1c949b78b8607442e449b1a0c23e824d7c5130bb2052a2f6c1cd0a660dec00f45019b9a2c346bc44ff89fe17b4280499f842208224cec99f133917de0e385f6935b2da45b586c3161126a675885db135126ae35886fa9353140c7c449a796e22dcc3618b0e934b0af415c8154934705fc80f49a1816a0d2c70d499f933e29e435a8a76933f1af435c8aa0933b2a9453d86c31545266626290768fbb08b40c887dd1d9d265600b8eae93270d9c7848eac93230b7c17381ba931f0ed400e898d8672262e19d820e931314e41c94987802e01224c2c625080d260e101866a930319e433f8f0692ff0ce4723465d86a2238a155c6270555127e32e8eee883b127c20e4523838a16ac291497d867a05524bdc1c104da07721d1c43f07be0e8a072c1f101ca25e6718804d221a06da4bbc1fd12eb08a4894496f81ce39fa4afd13b0b4125761d285cc90ff3a9c65047f385ce09aa3eecee103791ea6621815088bf0eec22f47538ade1f7232bc3390dda0daa301c2eb0c9517e617586f31a1d17de1a3908e8beb187c81d42e58c420b92061c0c319850b761fc82dc8be3198c73e85a08b5319dc85040618aea08c403085a083db10541d08399073a12e40f687a1092216a47b58f7f070107b61cc87891ed500ce0f680330062432a0f6c047009207b471445d188d6101a28fcbd1020218042fc829f19b22f845f885810a3e2e445f18e5517962f9c33b868f054e2b5228fcbd1012a32445f042a58a36435a093c697024d0a8e0bd807282030a945d981010ba2084415182a10a3d174608085d10be2303228fc51f1ebd17c6112822117151746080821116410406152809517c2324c152810117c617442f08bf1077a44c45fc45d1959e2fb45f8895f215a1f043b78ba316ae2f6a080c10117e916fe25b90448b3b1ad447245318e921f9481545258b2a1ad447142a582022f445f08bf10b0217945fa82a5010a2e8a152c3d517e20ef45db802f1e722fa41528bb11ed612e402984450f0642343be8bdb0722320a080c10108b630ac5ef8b8488b72e440458be08203040430185f905860b0415b8acf0a66116c2c08237079617447298bf100be192c1b48201179e2f546078c090b260d440ec8a3f147614ec51e445b88b62f840428c3b1745116e5ef845b020217aa22dc5d917a104062eb810103ee426c2ab81f71bee2e8c5f0808517a104062ea85cf0bae040422d802f0fde33647638f9509af05c402e445b97a2116c6078085175d116e60686010bf2135c5cd8ba9176e39543438bad0ce20b0415b829f06d2116a26bcc0d0c0217e40428081179e2ef472a8687180a19c415b82a305420a7c77490bd08b70d441538aba88b33f0c23041018bae30ec5c240bb820202ea22bcd33191e34c21dbc08318250ebe3358f0686c30e9c2d0851685f333b46118089196109ae19d828506dd081e0e181e2839f048c86c410182022ed40458bc083570cf419d90d88257022c6e140e583e20392092c19b1af9041e27c8d948203021c0448bd681d3022465140e581b6012205dcb89171e02345cb409b874e0ed42d1405b8112022c03f8ca0807f00fc02d81e9180d016e73d82e313520b8c04d803f058a0d9c0be8183205e0be405d810101ca016c57b843115fd016e02d82e3013600fc162836906ce05f40bb81830176116c0748af51472041c1378afb15521b7c0e782ab084a17dc576887f19f503a602d82e3013600fc1628367030602ec0748431146d03a622d82e3013600fc16283690d660d9c0be8177030606fc05d80e90862041c139826f14e22bcc5538f210dbe43d40e78aef15f22bc42a0902d066e0aac3ed85f70f6a1fb443f8525202a0df4247842315d5041e08380d3173103a62188a1a81cb016c18782e3013600fc16283690d660d9c0c181bf01ca2dbc52a82db05c6301c15581970c562d8c2a0902d0fc61d140f040e582020b8c04d803f058a0d9c0bb80e5086228b2072c05b0202035405d809b05c600fc162836702ee05f40c1902f05f21164684845901ca03a400983af075201cc02e8bc2820f) (ReplayFast.packedGroup 6 0x2aec563c01718e92ab60a98aad0772370432682831b2a2fb45f784ef1df62b1c873808d1a812b1e6ca8abb810a333a556c153050636540d0898f14f70d4442b498f85061fa64c783688cd30ce4107464d8a36054c1418d9503422b7c1a88aba82a70a0c29c815314f619a43f485950b1e19341bd801d06ee24e449888870a5e360c2dd8867037222740cd82691ad9193653d87e90b1e165408081530a720a0c1da83a706f600741d68377155a150432686390cb61cd473681bd158e2b862dc852e958f0e9c55288808c9b163c2ca81a1158e1af455d8adf10c6193427785e88c9b0b9c00e864d037a3bea56fc37b06ee14cc56ac2bb1ca12b1e1bd8377127a360c4354abb86f60ddc46e8d8310ad2ab62c781a106f60ddc495852f0a6616e415d82c5126a0da435e88da8fd329ec1bb853906f6054c3348aad157614bc2dd853303aa007400b87e895770ddc49c8541125626e44774aad8cd229ec0a9853903422ab43208938955b0dec1bb852f06f60ddc6c185b910ce21a435a886a8cd314e41bd83770cd214cc15d8650955321a435c886a901f0d4418a8d6d1266067443446698a721f4c53d8153116619a42ca861b1102278418888dc8cd314e40a981a1127619a449e86b914a62372334c153127614e414186691d662372334c1a106f20ddc362891d08d219a440788ff08522444553c499083529ee29c815306f60ddc49b85330576192c53d4a818306011252aca55127d054e0a98539076a0e9c21c8a80953714f44324a8182a629ee49f8641034129de31c865b1e0d098e470853b11b5054e0a9853906ee098c1c987f2943723d418a88a8933b3d2c68f84ee8fe729dc4764263a04e054c29c837704c614f453d42638a72005c430853b04c6219a0a9c539050606841d38017075a164c2c7815314f2017c3f9886910ce1ad443585e9172a16f403a47f38a720ddc1c9853f11e5054e4ce8a1b1a92163c2c98283002e0eb47298a81020216f40a981f518a62f4c6c78b9501123cd469541538342005c1d68153128e221c4a487d504ea1adc03988e1124a05ec3f941538342005c1d681f5153622244a587d504ea1aec03988e3124e05ec0a94a9b8342005c1d686b50d861b0449488e50faa0a8c0a9499d8506286c6a4858f0b26146c0d083b5074e0eb454d85cd1e962674552c05f1547358c629821318952a6e1d38017075a16f402f8a8180ea2e5251ec8f311ea1ad447b4a1b8a720ee62f48283803a0ee450d82831e05286e1dc8a3d0b1e164c50d81a114f22a041868a9b154221cc361888895430dec1bc8aa3119e238c18886bd11722a844a54aa386f60de418e83190d6a229445e88e5154318ac7304a9b9536221a521ca4310d12a6e4a3831911c12a0600e82851e0529e61bd801d1cca293630e8514947b0ddc50d837b149a14bc51e8a79072623ba51ecdc1003a08dc6349157147929e61da83a714f208ac2d14a7994360ee41da801d06ee1654104828314f229ee1c988ec94f30ddc29e839310b129de29d88f28773099c28f83a714362934115905b14ee0eb41dc4a7786ee0dec2978bdd17de43345fb4a71803a1f4c6a481b694ab14fc432464b876a0e9c743864b0c3a166a526ca1b0ba60ddc523c39311e1291603f8cd2947f28fc49d4a4390ae1b0c4334a3f92721b0c46e4a3d80fe333a51dc8d311e61b0c47a4a1b8bba06841da83b3075a286c15f82c90c6e18e459f8bf7128a24fc34b86bb0d7a2fac49188df1dbe05ec1b54a39928224fc36188de946f005c1d6827d00e928b65168922943717741da83a7143644da51ac3b3003605c489e4a2d92821b0449f4a1b84ce147c50d4a21928a1af449f4a1d915e1afc45d4a1b94360ed400e822b0419286e2ee83a706f219847458d6a943323cc21588e89417005c02344ad87660eb480184ac93fb011403385cb10910be60e48536834306844fe82f91415283631381ba85f3283417c80951b3602340458c46941b01fc0418c46941706844fe8c871abe021c03d8d9b012a0be2503c23706d928164528309117927fe23684088343371c0d089fe861b0c3417f830311110c36439830d11c50c165018873060a2292501c2ff05fa21ba500c80505fe1ffa0d0c9fd011a351a007c00f034127f64fe8a0118dd27f64fe8d9b012a335403f8dc68bff0ecc2f985fe940327f44ffcd9b074e3d7a4fecdc713fa0e9c4ff83d118de395402e86051ba203bc6888441098a100c22f49ff86ee36ea4fec08b1b8d27ee47d890713f30de41bb8437085620245d588f893ef188c28847b18f623d8475d49f5828a095a4f9cec51ed527be38589eb821610124f2c44101f237d233ec4cb226517fe1e385ff0cfa3a024f1c3d322250aae08182aa93c31b9c30149db95362a7c35d8a9093b3145411a851093a715d42cd49bd9d561e441de84cb0ce24404727497b8b2a1b8c34643db87b637aa2fbc2ed0bed25ce32d861b0d9e1a224abc4711d45193637582df07f30a1485e42ab8216043c61f426d8cc21a3a121c89f0d8622720e8c6d11a9506b60fa804d1c620b8c0db4097a13a0792018c031012d057616d82d5146502e605c80b50959054e19d828106dd0536175864c81bf05840338ca681a30344163836a81670aac5818b3b01662cf406f89d906020c4c56f8ac70cc2189c59c86e902a5037e59d8b030556))) (q (q (ReplayFast.packedGroup 6 0x9a444782b111ba18d408081530b0206841da801d041a08e446d85a3033613b427f8fad227619843458bc91b021eb44728f9d12ae238434a8d7911aa1834200870684730dec1bc85550b1e142447088e31cc216720f2c01d207906d61dc82f7013602c443988df03aa054c0d083b5003a084c6be8e6503720834470858f05e62a82058c239047e06d480584390772068447188e10d82236430582f705b618c40f288db0a4a28e40a9858104060ac41a485bd117a2374357886d0536070c2768499107613ec46b83310f5e02c415a44398772026c21c82f6836b0ee404d82f7036a10e6137888e836b08e40da83b5047e0e9c2cd82b1077208e40da88db05ee054c0cb858109fe23743d987491e36238416d8fb885630dec1bb85bb168108fe1dc8ae284730ee457183b9114a0bdc0ea81a1076a0e9c00e82390376167c2c98439147108e61dc88e305ee0b4404d81530b020ed41d381e511b6166c0ce8d7d09fe173c18487b31b0222f43a4820303c208fc44741e585ee07540d0837b002e164c51c861d171a012e81d855b0095026e1dc82f702a60a0c1da83a71b2a28ec221809b0b36173c6c781e5032e08e446d819d114a402c4368b0284730a0c0a98d951476110c6c7809b06da08e41188c5284732f4c5e88017075a01fc65b8ac700e6310c12c907083cb0a0c1da8a3b074e110c6c782f703aa007400b83ad1ada08e40dd8c5303ca26444dd90bd067a01e47fb41e59476054c1dc82f70b02236c27f87b30e92077e0f282b103bd110e51d828307720bdc5108ae311b6075400e81b910e6066c6b64199888606640cd88b094430a0c5e88bd3075a0e9c1bd83b50e6a28ec3f4801d05be26445108d6c94770a0c5e98bd102a636541da801d06f23a2c51d85991f4528ee14181531b2a14241dc81a1076a0dec00e83790d8a28ec55685550b262b9c51e4aad83420ee40a982831b2a1b144788a3b8506054c6ca81a10ab6155c51682f703aa0a0c1b6801715011b16469880f0ab628e21dcc153050606841a683b915e23654362880f1472156c478480f8aae155451d46c585ee075400e86c50376065c578828307720ed41d3859b02a636542e782d70b0207943a08f1b0f4a2bfc27f89328d8b06841dc828315e2026c1da83a70b36054c6ca85cf1b1e0bdc0ea880f0d8a2bec8058aff124e251c5568a6d1607005c1d6823118a601fc0398cb695ff0684361830315763d9c4664afb834222e435c830311763d9c45146c58d8a2be480588b895f31b143638946932b26544a386c7124d2bc613b82f68773054c14181a107722aa61a88d9487730a0c0d08aa907720a7c3138af11e0e196c3308af505fe233435e88d095eb2bd44438595127d2bd635e8aad11152bc61a88bd287730a0c0d083b905ee07542cf828303420ed41d3837b075a0d445e98d6d0e6a2882574c427121928866c8840914412aa617b81d5050606841da83a706f60de41d686370c3638f478d82b70b3e1cd420383511b2235b4510c403054e22aa2cfc01d0a1606ea191c32310bd0ee61a88bd086471afc4328fad10d50bde55482f7064638f478d82b705de214c34582fd10a90bde1918aa905ee0ee40d083b5074e0dec1bc837714422ba47d685c10692167c2b48fa704062dd457686c712461264489842715df17444824aed919a2bae17e88b695d306841dc832314422ba457588670aca23ca575c6bd10d6159447b4ae9876a0e9c2cf8aad127d28861918aa90342163c5108aa90b320ee428483b506f600741bc8ae79cc20832191c3230772215c46f8ae58aca234a571c59511bd174631285d095530c8c1dc81a11552197456fca390aca28ea55dc9490d72251a554c32307720684521886514f7158442c42f786460ee453d8857076a0074104820f05ee165443242f783422aa435288650b9e0bda345c637076a0e9c1bd83ad0cc21cd43454a7b87720ed41bd801d075a445c1078a7b0c6e158c2ae865d1e0219843454a7b876a0074107820906460ee40d08a7b0a4a1a9417b85cf11bd149647088e50a4a237a53dc3b9076a007410481a114f62ab44a4893f0d7216544a34aad8d861af44a58595128929ee1da801d041e0eb435282f70b9e171c4c7c55311e121b60d088e311c21ad436088e514da236232ec3b5074e158c2ae859a8c970d441a98d2a86470a0c1da801d06460b9c325432385060c8c3f4464d97e22f82191c01706450ee632683b902a60a0c6ca81a106a2219417388de8c9b054c1418d950342193432e85950b1e2ab41a888728cbb193432e809b10da352453c486d8342054c1418d95077221b452182e1131e229418e8872933b109c46a498f8d8609d4443486d91c609d4444465d8c9a054c1418d95034219741dc864d10da0bbc0d0898f132a238436088d8932b1b0c3628924931f068432683b90b2621b417782e102a60a0c6ca837b06f20d4433a88e1114a372c35a831f0612239441188bd08da18bc730486d82a60a0c6ca8a7b034119364ca83b98c9a054c1418d9503420ee41a8898f0b2a163c556884f10e622044ce8f4b1a3e377443685ab11152ab60a98bed17de0eb41d3837b076a1cd41418d95003a084c6be81bd083e1984736498f8342054c1418d9506a2263c46f464ba17a19a41b443b983420ee4325898f14710ee61dc8aad0b7a054c1418d951b82) (ReplayFast.packedGroup 6 0x196c47286bb11be1554470404b8136018c0d0837b002e1b2c0258a388d97026c47180630c3f0684160c67304ad05560aa809b0582173c47145bd8342007436288d30ace06ea0aac1a100c639c40aa44fb86f20ddc55341538bf22214497900b0b06054c45a41558b9e187c0aa80d489cb2be4493817f0d962052121c1a1128e1af44a5809b14720ed400e8242861b06844a386bd1296026c1bd801d06f206e40db862b1cc20c3446741558342251c35e894b013628e41da801d02aa090e10483b5003a1aac333820c82ab06844a386bd12962be4493809b1472005c1d681550512090c1a485bd038e29b403982648487068404d8a3902aa0a244a386bd12962be44938017075a090c272817500ea21341388d1689cb1ecc141884d093a13920aac1a1128e1af44a58af9124e026c51c80630d9620540bf87b309f6090c141884d069602d424e815489f709fc27d47b3802e0eb403980750b7a29b2365c0c70b39187e2e7868b201622e430f82f10ca223d434ac5611281187e1bc86950c3e101a34ac815014224222fcc37b0bf11a2e031837b002e1a2c025cd490c3a012c288468b803a3c6c0dd840f11e917e630e85168b9f018c346415384ae35fc0cf888481ab054c06a42c180c639c40d0428382be019c65141538136208c0d083b30036054c141882f0d8e1af44158833105a18e470f865b0202039c78386a50c4e208417e881e8507026c411815300c60684141882b0d7e25cc41942838136208c0a990570ff611ac41383b3074e0de41bb9127057a0f3c214882882a706841d983a706f220c423d86c3105e052630f840a81ab018c0d0868d1ce220c204dc1490582054c0bd81810136006c1d980e705061a9400d83b301ce0e9c02e882d1092232c06a8c2919320c2c03e8067110a33fc13e889a85070b040a981830292018c1bc837705061a3426d846b08362414408842912250a0e16081530292018c0d0828303020e9c1d9847b0bf20a6e49f89450d6a25020a9c1490342173c34a868b0536054c491894508e21adc4a0429b8292018c14d81a082a70b042e7869502fa052417281528d83028445a46958292173c03181a1145a1a342388923127e10c4482468b80c625cc17583a7029206841d98d0f08e60a0a318c6bb127d173e1d985cf00c60e9c34684750c0718942ffc3790815173e0a481a1145a0b944168941063e22d2160c3b5003a0b04104836d002e0a0419d906e85830db451b82290581167e00e86231419167600b80448b330ed41d6833b225d163625684e88a4b0e9c02e44ff867608220a4c149080307940a4840106d913ee2de85e68803005c1d6828500ea0b0686d90c083cb0e9c02f81d185160db20a4c1d102920bac14587e883a30ed400e82c10292007417583b5217a08220a4c1492126018c0d081e5158e026c142833b1e9642f416f90650546221c43e86bb03a216f444541e582920ed400e82c103c9074635d86c11116074444441e58292424c5ca414980c60794346828b0bce10045638e5504060522200c28b00c6079434683b99caa2e520f2c28b03ca018c0d083b5074e00742f383b9029a0cfc68f85bd13761004221c05d022610e6352820e88030ed41bd801d06f208ec50a820f0a1a39821dcc3a70302026c02e8b9486df12747334331876a007410642a39e623c3a0f2c3b5003a079415182f785160b061428208856b0dec1bb8ae08547018c2f581e583ca0a8c11482b483cb0a8c15a8a3704fa0a1c03181a1058207944a0867304d331ac668807f1b8507961da837b075a0ddc13489370a5e172432d89730d12188c0f242c185460ad413e889b146e0a1c00b89fd199d0ad61518063076a0e9c1bd801d06ee017c44289c5041214bc140893704d2376c1128c6885470db41518377002e2e545638f4b20f104ae0958c6a8547018c0d08e5505371a34141ce71128109a654d8a55125e18743014239925e160c4a041e594b624ba031c06305ee06d60ea819b802e0ddc83c414d829a066c49486b5124d066e35d86c1129505364a389490d6e249204dc017075a0a8a031c28300c62b540cd814d0b9e04041da801d0136164c0da81e5076a0ecc1bc82c9067e0ce43358e8a83cb099410441b5829a0a0c0318ad506da04040da8ac68137066c1da83a70b46026c11881e5158e1f520f2c14d0506018c56a836d020206d619d90bd057a0afc00b90d2833705342e7810100c60ee417b81d5050606841da83b3074e007400b83ad0cda16542c781e5204a06645e68d771b02163456a8d7909961f2c3c5879b0d961a5c6bd820922760cec8358264829b018c1da83a70336166c284814d076a0e9c0cd859b0a12018c14181a106f228b411c8269036a3a2c164836884d3018c17b81d50506005c1608a8106dd08fe21a89048473018c14182bf056e3c1c0dac1a1145a0ecc1d3801b06da3a840bd80e700ba17fc73f882c83370bdc0ea8283074e066c0f28aa51109066e03190210506018c56a82f703aa16647c783b5074e0dec00e83ad06ee15a40cd85371ee20cec85e89bb056e264439a88b5125e0de40ce8d7908062614482419b85ee07542cc8f8f00c60a0c1da83a706f60eb419f865b13760da415b82e90e6a3a8c0a9c8b51022028448240b184e621ca031c3a701620a0c1dc887305ee07540da81e51546018c04d88df0b9e)) (q (ReplayFast.packedGroup 6 0x391429c88f10533103c2a781a1128218cc32a88b5125e219449b8299033a13b4236900312260fdc38387ad0ce613f2236c8b5014220421fcc9410d6e248a0aac36f1b1623d40aa861f06de362c1fc82b711cd0fe61b782eb14a614e42a4856311de216478d88a907f223a480180a1100d0fe60ce82d10386068435b88eb07f21d2421481dd100e099c64543f98f72148c1fc889086df0c6c46f82c18b7a234a15bc379029105560aa8d490aaa29e20aac5930d1501e600b83ad00f22244141883c81370dec1bb88ef1aa62162031c905014622d2025c04b01de055403182c1056e11b404d84090569026e0d082b70136012c16086b906dd026e02581550582026c452809d014620142fa88d488eb1a2446f42b78b9e055430d8637009603bc1d983a70036449c02e82b71e0e1984075846b821603dc6144063813611ac18d88e302aa012c0778063034211b4738446b82aa012c077806307660e9c30d865b14ee1a1c15b912686370c6c235446d87660e9c1bc814908f50c6e18d804a88d7012c160836f862622e2160cf1b02a907ce426866482ab026c0aa81a103e6238c03182c0860b01fc6294155809603bc0d081f3132a0c141b786a5009606840f9846b0d860552235c301119d0dbe1d9801b01d60dbc073430595761b0c35e894a83e7012c077806303420ecc00d81f3060a0a7c31380d501d629dc23686bd109a11d473f905508d6205c21a890a88eb03bc292446d853e189c53b809b00c6068447286bb11b21a3475b846b100a10d446a44078c72196c0808f06860f18941bc8406860b026c18288a5060e102446a8435084e201480188d6860f068404d804b061a0c1c47286bb11b211ac05188d4861b040446f43078cb618e407783b3074e006c783862508ea387c07383070d4a22f2182c1a106f21af4182862508150c162e7804b01de0ecc1d3847501de0ecc00d82b51c3e039c35283011146028c46042b59216028c45d41f38096026c47081f304870c4c45b41f38096026c470806301aa055618088cc81ab189c75c404b813606841da83a7003a03540aa804b060a18041868243056a11bc238884d0c72196c2368925126a04047d68f070b3e07cc317446d8342026c06a815500960c14300830d04860ad4237884d0cb618e4363892302023c1c2cf856511d50ad600e8a3915be203c0dd4243861a1804025806306f611b42888623048622dc18a89468487018c0d08601013611b41bd85110c4628e412b804b132a1ef427a830506ee1b0c35e82431212252c10881b1056a161452187b3147e1f0429f876f1b6a333c2138a6e88db0c3430083050096055406a809b00c6068400e81bb037a160c23686c706f60ddc6c1846f0d96248c48e82890a762aa22c1c30d060a00740de81bb0c02012c0aa80d503420ed41d3858308de11c442689250cb624d435582890c5f192c7cb84388b070c14186801d037618040de809b00c60684236ca39051217aa186c6010096055406a809b00c606842368a3904ae19cc18644e586f6410a186c1a10c02018c06a8155009611b42c18305061a1394113864a85830b0451c458380c60684300809b01aa0554025846d1472095c18281b3035e090c36189310b06221a300c30500c60074300862f21f61a2e1bd861d0aaa1442317c04b02aa035403181a10c5e11bc4b986888c5f0c140258f1b10621a2a300d027104111b60d0846f0c4e39cc4264305860a301c7fd859c860b026c03181a10c0220ec51c8257060a19cc4a343058c020c1427a883b01aa05540d0804b132a11b4317837b06f21b0c35e88b91296398417e88ce90771804025815501aa0684237883b130b248c49ac6c7127d20ee0d0804b0c0203540aa846f08e20c14031888b0d8e22dc49a819d033e20ec4438289047604643254935909a0e9c1a982fd1a4a23347cb86a4911723ec4928435084e2034801890c90db0d14107484d909a24a435e8924909b1b1c35f89489077217c36388668d8b217c35f886a8d13251435f89228c031b1430d80d502aa11bc0258063034220ec30086889077186c31b8f0712e6198450e82fd118a1afc46846c58d8a23d42de89408d8b012c362883103aa005c2de804890630c5445a46c58d8a2194410c40f11e11b1681385f98b7a2162182c04b02aa035404d806303421b1418288210bf2187c49748219472290c41089330d8624c2410c55906e11b161bd846f0d8a4384365c91b0d8e24c2362c5f912361afc4b98934860b012c0d0830512661b0c49789310c3f23b42dec377093715841c9430583aa026c03181a1002e17e451c849b0091012e04d806303420dec02583050a2e0dc431186c4860b055406a809b0b7a187c471846f08e2236446a830510ae33e441043058136236c04d80d502aa187c471847111aa11bc46c88210096026c30f88e301aa055423788d90d9622940ce85bd00c60ed400e861b0d12198445e8305041e09fc11d8d6d023234940468d768d97026c03181a10c4e402c34488e10cb61aec472461f80c6187c2dec09b11bd012e04d806303421b2c47182c10136012c0d08a3910623c6c2de4831803a404a365c04b02aa035404d846f08e2236446a88df01360074365843111c2398c88746cb81361b2c410c43111c11b2e2b088d28097055406a809b00c606841bd804b08de188c34488d90a22) (ReplayFast.packedGroup 6 0x22440e285ab05661fc41bf8fb511da0bc428783ae8663066c173804b0dea0b1417843298fe623ba178c0b9002e011c16883b3074e006c1b389d102ee209423c896e85a30e9c4e8805c856716ac7db42a381660ddc151839311ed0a8e05983770726012c36e86d7002e011c1bb88f311d610c447390531431066e05990aa824b04940b4816b11b10496402816d101902ce059804b0baa066c19c856505ce02e4151874d024a012c2ed8017056638ac11d42b386720d9c1d3801705660172151c0b303360ce417381010172005c1d6807500e6071c1b38037026617ec7d7419b8aca23d42b280b30662012c2ed80b9033622fc00b830f06120a8c159c17d008d0a8e1d3805d103e06bc11d419b81660b9c05c83b5003a262c1b34125876a00744cf88748167159405c83a70096176c0fb80b300be0a8c43a40b38aca005c1d68ae5016601d4101812511e902ce0598ae5017209c40cd4281928e2774499419b809617542b288f51122071c1328341024b0c0c45f40b395ca07dc02585d50bb61acc2ac85630aca14e40ea80b9013623d447988ed0c6a066c16c84ed0c861f6c3f28705050205b40af816511d620f441286dd13fe363c09280b311ce020c474865507ee2e74383428185b20a044eb83290e9a2242143c2fd11910a0616c83570ece1f7c321860b0c1a24ca13ece7506ad09ee1bb8d8c824b0de41bb8bfa8173049405c823f85120ed400e8fc6837324cc46d83151161054e1da83a706f606e430e81b104f504961bb837b0172049429c8d8303e224dc0a9893f0a7623c449780430a2a2044314823e82a702e40928539128207c40dc8153050e237c805883082a70ed41d3859b02a6250213dc5a10a21049605c81fd024908e614382810411049605c8125045209ec1d6801700ea31a4667807f1b81049609283b5074e166c6ed81c184722212092c0b904fa07040d8812483830ed41d385a1038109f60fe80b8838307c41b8419b86f61824309860b0a2e24c205cc59d0172012c2c583650afe066c2f085390d66099c1d983ad20060acc31b86f30db6128c28f82f10c66187c494890d10860cdc24790150fe21d0c02586f304ce077c0cb900b115e0b4418e81e310fa070413e88968c3f187c4244633816a25f230fc1611946019c86d83a71226226c244827d00be3102159c04b0336178415990031246244c215893e8567400c2c5857f0172012c0cd85e10a721acc13386e1012a24fc4a2861f05b6182c8158655016a1f6c3f18a110fda1d1423f81e305661a62317c9491232109c485461f80961acc489893f128a2124305902b0caa0cdc24791210fb5186618a83031145162e05c804b0336178414a857f0a721acc133837b06ee162c37c85c111be24fc49b82d70c1640ac0e18e788b17099c025819b0bc20a5c14a858b0db218dc28f837b06f2191430383b50766260a2c5c37b0172012c0cd864506f2178437e8e610c320dec05c804b033619141bc8e61117a005c184858b114918660258645002e0c0c18a88a30b17402c75b8de48aff066c02585e110c91396429831510ad0c6e6de807f199506e61bd8a4c824b08ac1b840b986f60ddc4348125126606e418d80b91afa14f449d89410a5e176402540b98636049449980b9128e21a40ce864f11710c6e05c89470d2a261a0dccdfb024b02e44a383b5074e0dec30e8125037227642888f5714e106e609280b9128e005c2ad8e2a824b02e44a3861d06f6005c28a855b009102e643480b90096049444f81c112821acc133837b06ee17642ef85e10b1614441b8893b0c12065c29f857f2055049602580b9003a25042ef827f0bc213940db83708173012c43480b9113e07044998541024902e643480b9038624ec1588940817324cc434863f0a8202e4092c6b3205a1f8c3a282db04ce078a05cc93310d20dec00e8377063602e4471894b050a09f42e08569111206e40924549804a15221d7c33f075d185636e87b28c0310c44fc45f585da26822e7c3bb1331116e22d851e8073096401c4593820231ea200c0210801046e35b811a834f1bb40d3441d8c3627821fdc3fb0839010602090f08b0700847e04555887e3faa2a4c21f1c450f6601083d88a4b0ef489844d987823b32236c3ab1ed1103e26c8bfc82870f040a141ef844e07ba200c22521f10fe61098ce885e3005c1d682e9185d06660cc886110a6067c42742d5920a10cc408429b8382070c44c429985aa26720aac2f111a61584328414d867226ea05cc31b03421a4c0aa814d053602e435a88e1053222dc2008181063e20ba1b7c3b5003a0bda14cc1550636068405c86b511c21a4c14d814d076a007416f829904d625fc107429985be068435a83b5003a0604417830f119a0ce417b8368817306840aa8693029a0c6c471894705320dbc48480b9086a205205cc3b3075a060c01f80b909d10ebe1da83b305920ce41d7436f85320b561bc8794853305540d0869305360a6416a856514790b560d081550d2642ac51e4299833621a40aa89471172184416a831b11c60684349829b0a720a64499819d147a152c49d84ed1f721cfc3a087b50f4a148c3d584fd113e169c2c082850bcd0a660aa81a10d260a6c2ab8a3c82ab06841b7815507f20adc4828f1b081e22e430c8a531c8a14e414c88f4881f06840aa83f9056e241430a836f14a6))))) (q (q (q (ReplayFast.packedGroup 6 0x22e44a3815d0c22025a0dcc3b5074e166c05c807903ea06e450a42f98df2170421c41f5803a06ec1da83a70b3607d2170c37700f2005c83c42d189ca21a20ffc0790b3905d603c8175038f187400b8049008a156c28c417580f202e41da83a7003a166c0dd8175038e08ec0fac1c1033235ca0e3c0b902ea01e400e81bb1ada06e605c8079002e01140cd81b910ca067445a417580f20ed41d3859b0172005c04d8175142a01140cdc3a700ba0ed400e89d1018a19a20bac079003a06ec1da83a70b36017c0e081991b12022c62740bf876a005c1d6801b06ee26dc2f685c28137219413b88de80f3026c03c819b017e05d445a8309035f080c4654175817e066c04d814f910a0c7445a412f8a72291a062c33b05a102fe05f809b212e0ed41bd81c1036618ac1b040bf8172066c04d83b5074e03142cd812f05f205d403c804b0df20ebc0d783490096005c1d6814f20c21a742af874d017e01ca0bac29f054207d20a7c379002e0ddc74583931fa503160d78079038e02e40a780c50401053e17c81af033601e405c83a705c207d4101805f038a21cc18a886e818b303417c81af033601e40e380b902ea080c0a780c5201607d630c8a04818b0eb400b807300f2071c05c81af0136066c02582f9075e1be41a482cf0e9a1a8400d8379002e0ddc20d80c50086301c30c88d2829f02e403c81c7035e05d4606809b00960be41d78017068e02fc2b386f90e0207fc0a74175874e017c0fa414f874e08ec02e817509c6045c194814e85f306bc0258079038e026c05c83b5074e0dec1bc8017075a0b9c19d820105f230340fa805d00be0b446b48367008e01cc72a81810ace157c8248409212e1bdc59f869d17fd0be603c81c701720b9c100833b0096026c1da83b3074e0de400b801b0b36168432e85090abe011c168836713a2060c10180eb1d6239fc205900310562c7441441c59f963f8c53141af80f2071c04d80b9076a0e9c0d781b100be16840e282e703eb0cdc60f41c5874e026c1da81af0362168402f804b00f2071c05c83af183e07d419441af8136066c02582f9075e0ed41d3859b00f2071c05c837f035e07121d7c6370c721be21bfc3a7003a017c0de8c1f05c20ca217cc3b501360e9c2cd8079038e02e417382f920920cde5f9832885f30b9c1da809b074e166c03c81c701720eb459f82f90653303400b83ad00e63afc6cb8b5b1b850be66f08c1e848324fc49b853b125d071641888de80f3026c03c8945013601e41d683b50b920bb40e282f10172226c49b85ab1b3107161da83ad0b92251444d83ad002e01d405c89370b560be20a9c0831a6d04be2ae815280f301e400e83b510d901e604d83b5075a01e42e381c906f60ddc4c7853280f301e476c8a64815f020403e8c3c80f3026c02580790dc21b6c34f80af1135039e62b807b1a5d02be176809b05ce0eb400b8075017224fc17c8329015e0214033807f109202e41d983a706ce35a409b805d105a11e452b9022815f026c05c82e7126e0ca40e283ad002e01d465b847f075a005c03a808d011609046518a6500d604dc4248ca30766006c06980e70ea204bc0be8b830e6602bc4084329875a005c03a8cc9076a00740338849041e01ac09b836685f30e9c1948da519d6020403e80671aba321417c88488653334c1d380850106019c03f8d371092317c17cc17300b90bb61bd837705f101e604d807911bd07fe31c801700360ddc1c9837f03fe010c24e8499018901e6194809b05e20bb402580b9066e01e40b48811008623c203cc3ad002e01d41d38d2f00b630dc02e83b506f600741d68377041e199c76c82fb0b8e01e40e485530a650cde1d6801700ea0a0c04d82f1017234ac0b2816d066e0dfc47543378db2127424c884b108220644ff8427107d0ca604d82f105da0eb400b807501720ddc44783371a5a057c0b683f706510cde447809b05e20bb402580b9075e0cda1fbc837093a225a1d7c89106fe1b6424c889d112a10bc021880086ff026c1bb87010ace0e4a19bc3ad002e01d41bc8377065234cc20a841b11290ca60b4815f1002413c41b42f1913609c446f42ed875a005c03a80b9172a0ed41d3801d0885066e4a0809b8336026c47a42cb93f60b2c21a843312490b2e4068601102502ce165880b01662022165c2cb016610b447d42cb921a10cc47c42bf87660de41d6837708360f3c06084a885470de41bb80c1084505e61d983ad026e12a205dc6170c1622da059c429084a203204dc0b306ee0e4c17882a30d26012c059837b06ee354c05c83b3074e005c00d809b057e0b2c31b82010df6011c17683290362017c05d817909be05fc4b7882485db2f64605808d05da05e45e242ed8d260de400b83ad00e612b441e8cfb11d2123c7018dab010a33ca04dc10101660a8c0ea80b9002e0eb404d82ed0b4e16ac2f28891038e282c2fb8e3500e609941a0841e85db005c02382a305e202e41bd83771aa602cc4698693076a0e9c00b83ad05da0cdc1bf80750b9a22446628da500ce020c03f883d1a6e135c62f437f85da3bec18a88a9035e0c6443a433784ea09c443a88911df606bc50d433181023322178c19b00960cc419d82e70dea0bc2198c19b002e02e405982a30d260b9c023837b06ee354c0ea83b5075a17342f283311c6a012c37a86f10caa1acc080809b11e6) (q (ReplayFast.packedGroup 6 0xed41d3837b075a0b2439a8120812f034401f806303a2025c1ad833f0d1a11c448541d18376012a04bc0d1029200fc031837906d61b5404b890a81a300fc1bc8097007e018c0e880d103410746031803f038f1bac48241c19faa08320ddc1c1095e052401f806302ee06ec1da801d09fe31720e0c149007e018c0e081771209070637581d081bf251436a80de834f12bc0a48063007e05dc0d381bb8dce27ea0d3c06303ca24120a4c149007d05de31280b4829305f40c0837920420b2c04bc625012d037e48289450cb6255a068c6bb2042241a05ac379012f11c42064063807e39ec06883ff007e0e9c04b805d1562018c05a82ab0dd60ed400e881f01421fec174826b1cee082205ac0df01a2018c05a81d506f2005c1bb8049008a03346c583cf15d2249206fc03f00c61bac1ff809701a22ac405a81d507660de400b83ad06ee01140bb80cd079e1294263406387fe025c031882c812f034401f80970036037c0a482e902fa172c1b581e5067242220a4c0b503aa167206fc0b503aa005c02282e902fa172c1b5833f095a037a04bc6eb012d037e19f833b058a0eb400b807301a20dec1bb889b109216644a2892302c214dc0a48d6701bd034605a81d5002e011401f86ed05d2060c068414f807e1bb40c0846f034e281c0904107884e22b205fc435102e109c801891881730dec1bb80bf0a5d02d605c80b5020e0ed400e8238829316ac49b411ba04200fa083c2e70d661fa205ac03f06f60de405a886b0c72196c08d885f10ca0404303861b020d046e05a886b067e02e43598017008a060c62e40b590ca02e4359803f0236217c2fc88670d2602d40c184350ff902d601f80170036052402282e91346195c2c6833d016a2dda0a4c017075a01d4142836c82371aec433886514f61072083c43110cd03160e0848d106902e601f81a10dd61bb404bc6e7124610c449f4079930201e45c38ba1171e01fc5eb4079876a00741d68fbd1d69012e173859c807f01e400b8049007e0ddc24d803f00f2005c02483771372041c03c8017008a400c48a8867012e0524025803f003a0de4498853d0172065c0dd87950236241c0ef84250e7e24943da87ed0dea1b747f788e11292105480b40b9812e13b403c810710ce14f40a486130386005c0229003122a18d401f80490096078405c8379018a053c0ce827b116e10543ca80bb120e238421282d7124a078c36e873f12921fb480b414f86ee35cc0ef8d6f178e1d24209866f0bdd031603c810710ce00fc00b80490096078402280b904e609bc13b8887113a2384062823a823701e405c826f04ee2274470833b029e26fa04bc107007e01e400b804900960a640f080b9003a218c49c86f1038e158446e892b0c9e09dc04b81bb1ad9041e01f8079002e01240258299008a400c0a486b30c16046c08381ff0502081a14cc3770a960e4a140c2db038614fc29881e2840f2474215891083ff046c03c8017008a400c0ff4107823601e400b80452006041c0ffc85d0856217a0f0c3770bb60e4a083c27705b6046c0a4860b00961acc03c8017008a012401f82e10a72152c2ab902b0fc61d141398107123a246c7dc819d032e301c457410780961acc0a4860b05c214e481587e30e8a01e400b8049007e155c2a5804505b609bc08381c303fe0782083c1490096041c44c41ffa0060de42158601121e1e540ce88ac82bb10ac46b411b8292182c03c8017008a400c02586b3009200fc1bb86f50dba26e41c985390a96046c0ae82db20561f8c3a2827711ae236c46e8fb9033a0a64452415d829201e40ae885682370524305804b0d6601e40ff886310ae21ac43082d90c861f6c3da85230632046a0ffc1490c16012c35982db20561f8c3a281e303860a6c46e83030632232410188808293012c3598079002e012401f837710d2052437786f5128e238c1c989b905b609dc29c854b040e0a020a4c079002e01141bc89272006245c2158425128e052448441c188fe121c151885c82bb09c413a811b90a2213c101830310a9041e359803f0562237444086df0de224f449c860b20561f6c3f6811b108e041c80882031191041e23f84870546244205dc2df0551025e0838256807f02ec04b80b906f21e5401f8d9700f2005c022809705c6057201fc079002e00fc8018044807f07fc03c81c70382025c32780170092153c14f803f00960ebc1bd83790c42181c32985390d6602ec1da83b310ca237c4898905126e0b5c21281c31246078c36c873f0cd6251410187ed0566226a0ffc905033724fc213891282eb23540b28826807f025c03c814f012e0b7c05c8367058e00fc0ff415d876a0e9c2cd8f210b41053e00b8045019a00fa05dc07910ca250403c809b04e609bc442889b0676080c46580bb061e20b205dc079013602e400b815c812f025c4a088b5061202ec137814f1196080c44d40bb80f2219204bc0790172005c04b886910a602ec18f8309033502ee03c82d1012f05d449f82e102ea025c0fa8941017614e481587e30e8a0b6c03c801703c60be42a3804885f3070c49b42078fc624ec3a2820683eb1acc02541b9830638ca0cdc81b10aa0ce40aec9d10089025e170853902ea01e405c83b5074e0dec00e801706ee166c0dd856903ea012c50a86b3037235cc04b804503360be204bc0b900f23db46b8867710d2) (ReplayFast.packedGroup 6 0x6e025807911be00fc050804b0162068403c90f301a6164c4c0823b1196012c05881a100f243cc01f89810146006c3308fd504da1edc0c4859f068a07a47144167809606bc17840d380f20bf406980df807e189c45a40d380f200fc00d82fd1246031645a9055016a0b52050c04b0162068403c90f3007e0ed400e81a70a3e260405086270375028603c8885062222d203cc0b10342028c00d803f076a0dec00e83770dc61b4403c80a1018a354c06980df0419041e0bb806281bf012c01f83b306f20eb47ea8189095205dc67d81b1062222dc08388aa81a7055c025803f0c4e415450980b5031206cc7ea80df01a6059c46688c7119205ae16c827d02c5059e17f8a0102ce221a06fc32f06562342069c27502d6221a062c0a1007e028c00d804b076a0074062905503820622062c0a1007e0dec00e81b701a6066431180c481a7006c05180b10142037c00e81b7034200fc36886e300960de408f819f02f217cc33f80d305f6062467d81b11f9606e40e241b1910e21dc2138878833f02c40d0803f002e0ddc069826d0bb641e2069c01b0146005c51a8044818b163c28b40a1807e0dec00b85950476067c01f801b0b2a08ec0cb80790162068436886e30146055c1da801d0142167c136868f041e194c15880b5018a24c449c894910ce070c29e832f04ee197a062c2d901a606f40d887e3018a1d1449e8fb910d506f621888fc836340b40b18862818b0cbc3ed87e50fda1c1434c835704ee0312069c2d910be246c2a082771399028601f80790162068436886e306f60ddc6a98b7501422494494891b115e247416c853b02c61f6c17e87b5118a148c1018896814300fc5ba837b06ee354c00d85950476065c10880790162068436886e30146012c1d983ad0142198417d82031c5e062425484ef00c6227449c8949109609c42d5848d1b59028657680a111620bf446340a181420a1c45940a18c1a0b64336853b09da058c3ed87e30fda1ebc27e8f5901a6228c0bb8a351182028440140d386e60cac17e87f91176196480883f30916120c7cd40798162068401f86d10dc6006c025837b06ee238447280790b2a08ec0d888db037a354c5ba88dd114a098c5a187db0f6a1d64291888f0406047c45e80d30666196417a41bd8096236c0cb81a1007e1b8c47083b5003a167c42b826d05b640b410787e305621d147dc88dc836300fc1bd8017033f188c5c681b10aae012203cc10101620684051803f033e19e403c419f816206840cf803f076a00740ddc26d0419067e0258873007e007431186270cfe236c45281bd038a3f2c0cf81b984363122058c04b007e0ed400e86b3016207cc0b08e771f5a08220b0c98511bd02c6359804b007e186c0588cf90ed611d2058c03f0d66012c0b0809b037239dc0584161807e186c28f8a7702c102c602580b110ad058601f861b0096034435980170376058402241bb8c360dec1bc851f0c0e19843598689037639dc8058a1d0622280c43841bb99f2007473b8e64837309c413b832310a1055600b81550089069e13a888482d71ffc0b3c43510ed0566165806393f6400c03140a38242006a04fc925084a2452031c43115d1006e01f80630036189430d82ca8037028c0258063024a062c5de803f14ee006c3fd82bf085a20a200dc09f0096018c092818b177a00fc4f3837b06f2006a051c09f0096018c092818b177a00fc1bd83791056279c00dc01b0c0d027e031809f1056012c0c582aa813f068402580630316049401f809f01be056430d86270145056635f8bbd007e056453b82e5056a20ca04fc04b00c600fc18388051046027c46a40a38d8e241c41780a3116d058e306853b0c850586025803f034205840f9830d14ed05866f1803e82b3012c01f8935080e07ca068c6370c7207ca031c03f2006415401f830700c600fc183804b01a2056418988d5084a235a0acc8ad084a22aa068c8d9062622ba062c0c510d5018e4148827084a20aa025c3b5003a2634068803f002e012c37681b91d5a0da2025c0d1002e264c0688063007e046c47d804b121605640e3836882b30d8c17581a10d76241a025c04b02362ac4031882701a200fc00b86d51f4e0e7c7c581370e4d046e301803e80370ecc00d86610cf603ac1ca40d1807e034437686eb06b60d9436a83a70096017403180170236273c51b8045124605846518e9102b1058601f80d10dd61bb4491816702c105661d983ad06ee24144a2882d20a6059c2518913090e310208dc267007e0344376851f06ca1b541d3804b00ba018c1d98017075a0ddc08d882b11f621f4312805702d6058c0ac880d034e210a0b5c37b06f22e2418586070cc2231208dc267007e0344375851f06ca0e9c025805d00c6046c416416180c6012c41380d106ca00fc37686d50766005c1d6837702d605843fd8819034f414c2518e3b0c65046e0b3811b00ae221208dc3b506f600741bc801b17122414312860708a644ea068c3b5003a0bdc06881a1034e046c3188922834f099c28f803f034e189453b8944834f018c1b78904829f186c53b40d186de03420a4c3790ba1037e183803e81a3018c01f809786f22bba025c14f009600fc031817711f5012e0a4803f00c60344025809706d9012e02580d100c600fc04bc6eb01bd012e01f8149034e099c28f809703a206ec025836a83a3))) (q (q (ReplayFast.packedGroup 6 0xfc03c837700360e4c2b281010a96005c00e8fad03a6185431c8f95076a0a0c4368e288097006c03c8063007e0ddc1c980171f2a268c2a585650a72025c0d0804b120e216c47f882702ea0b6435e82770386242c0f18e1f1f5a1d1c41f88930e32019c085808e812f012c03c801b0582238401f801701363e5480188d7084e025a04dd0ab0096234a04bc14911a901e602588df0036018c0d08079127e1af44a2811b120a13ec0cd4079807e006c82b8811056e241436080630342006c025803f053e189c53b88df128a1af488f893e80c700fc00d86e90dca026c0518627016601e403180a105b21acc058832f012e027a059c51b06f614e452a82410366145204bc7670fbe018c05082d9007e006c37486b30c86183c04b40798146018c01f801b0dd2012c03c40b1803600fc36986e91289028e00d803f0da61ba44a2803f00361ba403180b1034e028c0b340b1816202cc031832f01420b6400d803f0dd21acc1bb88cb016a0d5c3b387df025e2d0a05ac16502be20b47ea88488167006c01f86e9116902c6031801b007e1ba4051c2fd1169028600d803f0dca1ba449f409b803600fc37286e9127e018c00d803f0da61ba4359837b06ee0b6449b894501720cbc29c80a1116a2d0c3ed87e30fca1fb43a287050146026c15082c3119614dc32c9028813700fc00d86e9116a1b4c05c85390c76018c1da837b06f20eb430386230622221417e88cb02ce080c2e482ed0135028e031801b007e1ba43308c76814300fc00d86e90da602e429c8063128a0cbc31d82d90d66012c1bd837906ee0a7c31386070ca619ec05087db0fca1fb438283f3013e169c5a082f08143190c30789691209027e1ab816920aa204204dc01d0c76018c00d803f0da61ba4359804b076a0e9c1bd83ad06ee172414a80a30a6e147c0af81bf13022854107805d1faa20d4422819d03b901e604d8b75034d018e025803f00361ba446f401b809600fc03180790342027c37188e10096018c03c81a1007e006c33d868111b20dec1bc81010c0e18f40ae40798096018c01f809f020201e40f988e114ee18940ac4079813e1acc03c409f80c6012c46f40798096018c01f8cf902a9018e0fa801b007e0dec1bc81a10d0219ec2c986070816068403c86370c7a018c04f89fa80f301e434d803f003619ec340837b06f2164c3034079803600fc34085fe803700fc00d829f0c4e415453b80b28037006c77e804b00f200fc1d3801b00ba028447280b111c2196c06840b18cb6186c76b40a18d26012c03c88d9057e235c050842b11c10286025803f074e006c02f897b11bd01e601f83a70036017c02e80a1115e03140d08079016225ec49280b501a327540ac40b5814200fc06888ae816302d406281a100f200fc1d3801b00ba012c3308fd50f6e210c0af80b0818b00fc1d3801b00be1acc73b8922814300fc1d3801b00be028435986bf0d8e39dc4a29139127d02860b6803f034201e4050865b0da21a3c06f80b105fa00fc1d3801b00ba068403c865b13aa1b3c0ac88cc816300fc36883a70036017c02e83b505e61a94101816702263b8c11482a71a45028601f80a10165028e1ab89d7065e2282050c1a100f2028c0504079807e0e9c00d805f0b2a164c03c40a3807e198463c803f074e006c02f805d12f6028c0838aea814700fc33080c4814300fc1d3801b00be01741d98017075a1a3c30d80a1116e252417e88cd1faa080c03984a910962274033848d04e208a465f40a1807e186c1d3801b020e017200dc01b007e028405180d30c36047c05881a0823f0754025803f0d6607cc7d68e77051d034e05181d50142040400d804b007e005c53b80b1034207cc752804b034219240f940b18bc206d2051c0a10202006c025803f002e0ddc0518a77047e215c36281a10bc241e2051c0a3007e186c31280a1003608fc433843110b5028e050804b007e2364051812502ca20ac0bb803f11161b8c6f140a38142006c01f80b1115e028c312861b1115028e02588d9020200fc1bd837914ee24a419780a30c0e034633080b585fa2312058c0a10202006c025803f0c4e29dc05885df0bba06843e981f28163028401f86270096236400d868d020229dc494832f04ce0dec1bb86b30bb2178437185110a5e249448d816b1239028e46c826706f618ec31b80d1123a24940d082d90bbe17841ab85110ece246c3ef81628143012c46f801b0146099c28f80a10342012c03c803f0f6e198405880b5018b0afc18388c3084a230205ac01b0146099c28f80a10342012c03c803f0f6e198405886ff0c360c0417e80c5105902ce15f8307016502c601f82670a3e02840d0804b0dfe186c46c88c505fa22bc180882b20aa02d415f80b2814700fc00d82670a3e02840d080790cb638bc05880a3120902c605880d302420ecc1d684a50096400c0c440d381620eb400d82670a3e02840d0804b21e604840c48a35068a3b641268e49052a072471440b18096061c08f40a38036099c28f80a10342012c879834b014602c4069811f855620b2069c03f0cb60d2c35882670a3e012c1d6818b049a39242fa82948163099c28f8017024205c4778811e814700fc00d82670a3e02840d086cf0942028c0908137023d028e05182ab026e39fa051c82f084e20a2050c04b007e11d40a7816080f3012c01f90f31301) (ReplayFast.packedGroup 6 0x2c1a039c02f00e6310c15e82cd016e05ac0d48e4a850f1f4c1c98a5108d2380213ec35104f9030e1fe80c308450a1625c8d9282b305641428287099e355a0acc15912ca357a143c4c3096a3552142c4d5099a12fc6b042839b7a12d46df428188ae130484c401b803644fa13ecadd15720c2458a427b9be6007a13cc03507ce16e468e838e84ef269c7aa8b6f0d722c2a138c63d20f509ae1a88b0882ab05545578af682ab055418a830915b505565598303156d016e0aa805b011a0eda131c10b021e31f20dac3bf0369095635084dd0dfd05666fe8158824b0eec092424188221242073c0e704731ea4039414b811a314a074c08918a500f6670814b01d200f411b83311b1d00f6074803d0395083601184030171072e1068cc8829700f469d80e99dfa052c01e80e91829052e041803d00fe30e204bc9a5201901de041811e807b3bf403b8097172a099c28f83e70ae6174c59f824d04563c9c0a58e4903963c0c14882390d4a14b409b80190fc238a401e4097812e2e520e6c13b0079072e2e9822b1e4e399c0a5409786ca174c126822b052501de03b81cb012d003e153810b001d072e0e581cc812f025c78b8d9c812f025c60b808518a9025e045809684030f4c1eb8cda81cf00bc62182bd016e0804725407799c201dc1be825501ce095411b8cc900ee0832073cefd01ce090212ac07706fa047c04680830112095403b837d023e0224041825b846e305212acefd182508e612a83590525062e21f810f08bd01de11c83ef0ae6097c0718cdf00ee0054099818b0b2e090a0bcc35102f109461538abc847308e41be81cd049507ce08781f281730a9c4f5854901721c32125cefd1729090e12f876d19be1a946c24239839608e2007c00f0155090643f8ca5047f023408f42399dfa33845ca420d9d22318a073c0af01cd082e08783510cea3be43cc8178841338a44e44207878e0abc316868508f50816804832683ff448c79241f982821a9a0fac50b1aed07ce5448eba83cb069c85c8d2e83c70fc40b141e19cde379a0d8cf5106ca43cc0698763213e04ec323825120be14a40d841df877612cc88141dd888243220dac3bb18c9041e26f85db020e06d41d88ee683a7305479c8c6683a30a9c55f41cd8ba6093411589c51e4e0a4c0e6835906ca39242e283eb0cce1ab20e7c09301ee02aa03ac22b00e9072e1268ef280eb12f48ab824b002a01d4038905102663cea0d7c1af1eb9072609981be838f40c420d844908e5071612d813d827a43620e1c111226907060898e9a837f08f486c41bd8bc23e120ddc57b049a3b520dcc19101a906d634190eb135106ce7388dd0836317643dd41af8a06058a0d3c34f06a6366a0d2c0951eca364a0d0ccb3012a35b20cfccd1012a365a0cdc2210b51066615380028317097c104417984260a9c33a832682ef014c7be4175873641b43b640798ade0efc1e884f900f200c61118148802f005c018416d802e127a0b5c0171d19030e00b80c28083005c0204169802e42120b3c0171c7d059600b8fa482c7005c720401f802e007a0aec3bd1e4505662668d64823f047c61c815d02b105867fd914e82bb025474941599872022c695415580b630dc0428c10823f047c69c4149877a388208fc149023e05541148f5f075605640f88fb1220a039466b823d03de0a5c2ab8d451ffa35020acc149023e05546928229046e385c7af83c9054e088469e867701de05640ae8d451e4e3974179818d064a069439d875a82bb088433b837500a215bc2aa90ad092a031469f87c10f8a1f1c25787150ede1cec68a877b16ae00147ef832682b334941108d3d15a207f48948d45070615bc0624155829208dc6a1414f8bb2392208fc11f1945052608f814799460214695411f9eee338408f4125887e12cc230411f823e0ef46a88d391a5635141ba856f005e049469e83c91eda017c02e8cf5042208b4077809300a6349401282a7025e34fc22290dd0f023e6c3a7871b0e6202946f78f4d018e0c0c091804504f24362097c0170792017c1f68447040a1cda092c375077a049467a8f651a7e42bc255878b1c3904962b790a70f8216d208fcefd1a85046e11e81ce820f176c77540df8f261c7c00140d58aea257a069c4471f25034608889c2818b19dc1de858902de435205fc123028e3a3c67a40b98e3e422a056c5d90b8a26bc1f381cc8153100c6c84003815a000c05440b5889a40da059c0b3016a022c69d40b59a5602ce04480871b1d02c600b83490395028e01090e881430f147a3409f805e026e66f8d98812f01fc65c40798f821f14255876f0f1a1e2c79781f90a85018e19a820a809700ec77a83e9047a0a941c7403f812a363200ec221043635b200dc2bd1801005e03c801b003a00fc2de801720ae011a00ec11b003a23cc08d809700c6068435e804b017e242a025c11b003a01e40808063003600fc53b8fab11ce109c474401d803601e4031803f06ee0e4c00b8f951346400c04b81a10096007404d862f0d7a20bc1808317119a2bd406a409b803601e4031803f06ee0e4c00b8f951346025c0d0809b0d7a02fa04dc243105d007604d801d007e01e40808a770c4e006c70f806306ee0e4c00b8f951346025c40c83131071026e01f8079020229dc3138fad0036018c1bb8393002e3e544d18097111a0c4c40e401d812e)) (q (ReplayFast.packedGroup 6 0x4fc53a82131a51053603a805700c234cc359815909ce0db4135409780ea018402b80971aae31fc0438d9e812f01d403080970112023462d409780ae01d40308c41011634ca03ac23700c2025c03a8c7f00f60254672407580c2025c03a8089012f015c0308c411aae01fc04a8caa80eb020c04a8c1c80c3054c0308231078e017a030c09702a60f1c03a84c300c2015c359803d02be1a5c1b681a702d6067462b807b029906763598b170d5e3b6433182a0829b1acc0d3836d1976053401e8b0f0d5e40641a590d882d70f1c359803d0be22c5a0afc03d02d5025e11b8095007a018403a815300ae057c34b835309861acc0ce822b078e00f42f882a5012e04a460c810b043e282465a846f053105ae6898da482a701d403080570d66139c01e816b046e054a0b5c4c30d66363c6e283550d2e06720afcc8500f602546754153812a072a03ac06100ae1acc01e8d5d0d2e01d41e381531a5e0db40f28b170d5e3b643318e7d057209f420f8ea882a7015c03086b3007a357434b8075097608ac1e3816a829b1acc27440758d66139c0ac803d00ea3572030c05700c2099c25f86b306da0d442748b08813b0214657406180ae02740a9814d02be018425f86b3048313a40e14061807a34dc11883c70d6617c4030415f8d6600f462f8c370d2e057a0a6c095046e0532030c4bf0d2e01845b6414d82a6027402b814c82bf13a425f86b302bd053611586b3097e00f46198697078e05320d5cc15010630e204bca2b012e2c5a0a9c09d00ae1acc01e84e70356054a0e1c36d034e2c220d5c4bf0d6602546958d990d2e069c0ce415f96da0674357834b02be28920a9c4bf0d6601d40d58153198906ae11b8c3282f70fa401d869707a612fc0bd409d813a015c04a80891a5505ee3c1817b14e61df411e851b0fd63f5c1c7416b807a05362f8914a813b015c04490c480eb1a5c5b6819d1db239f4579830316d5015e02b8dbf00ea015c04e80bb9caa319a04ec057013a05aa03ac0571b7e05ac03a80571632319c04ec08b013901d602b8dbf00ae05ac01e80751dfa319a03ac08b017606ac0a680751b4d06ae03a8d04829b19d426584f31c861e243e540bb80ea36b204ec0951b25015e02b81c304ca0904133869702d61acc01e811520fa3d9c5048351162e053419c836915ae0ba404e896c80af070c1e382410d6600f40d5813f0506070c1e382650d2e015c1208351027e2c5c05d8f43141203dc61640bb8232313415380bb15ad06ae0e183c704ca09040b586b3007a04fc0d582838d5e3b6485886a91cfa0ae414141ab86a21a5c3598b17021628240be818112da2db40d5826706d20bac21b8b7e854339f415c827d1e42166a0e1c1c31dfa06d20e1c24100ae070c132869705423bf463e42a1896a3ffc3fa8791021e44d2141c5f3055a09f20e1c2650482015c34b8dbd05063ffc0e187910fe9090602b82a11b1d05ee1f4803b097e0f7c34b878b0f0629cc3e7877d0a3630941c783a10481015e0b586b3007a04f4155805704ce099425f869702d61acc5b68e5501160d440bd8b1718c20a8c20a82bd08422d7a0bdcff51dea1f64504817b162e0c5c1808a9f04062bf202bc057032e099425f869702d61acc01e82ab0542395409e8c5316da0efc55182b103da36341f48ff51f7a0aca02bc16b00ae0ad404a8efd18910ad602b816b1ca601d462942a58be22a7a02bc03d02d6099434b80650d660a940d0822f00ad04f6357901902790ace67f80fb14110ac64a1810b0b06282408a8cfe80af0f1c2f88a9f00ae282408a813e854b00f4359816b04ca1a5c25f8075054a3642155c265097e1a5c359803d09c206745b6834d1cfa16944d64265807a3714132803d01163bf463642a383560da2132c26502d50a8604a816a853f3bf462f4265807a02546cc416b9dfa05aa0cecb6d21622c220b5cb951dfa05ac01e829f04ca0a843598c6718da1a5c0ce82ab054e2b5c15782a920161a1416f8b12833b319c6368697078e1acc63482a30c822dfc8058a511a322b5c52f819d16f10a860b5826518950a6e08a844d040e26d20b5c03d053e0a6c1e386b304ce147c1328d771b7e37145f2821f0d2e0a8425d82ab02d60e441f881af845606ba0b5c1fd1aee272460382a702162b4c0b589b4854336fc01e8dc50d2e1acc15182a085370acc01e82b10d66099414d8a450d2e087c15582a0856300f414f826505620ace03f8ccc85631acc1e382a30536291434b821f05410a8e33186a91cfa3a72150c22b153d0a6e133829a853f0a7c631829f1b7e0a7c0da82651b7a0a846bb429f85460a7c63342aba162406470642a58cea13845b58e7d16d90a7e01e86b304ca0a8c6368697097e319460a8675053e1abc1a58e7d203228a214fcb6d170208ac14f8181021e282214fca9f052e0a7c58b42a380fe33341338265036a0a6c18d82a18046087c841429f8622284c56b429b834201fc6254265807a0a6c20f822f19c60d043a6826519ee3d4c15d90fc853708d464f41b5933606d463142998aea08bc2d041b987763e7a09fc22f037103561e380d481a30f0406840bf827e02fa0e1c3c3038507761e081dc852700bc74c40af810a02ba0b4c16921cd08061e882008523169c28341ad807a3c720d4c3bb0cf901861e4806082d705fc02640b782760622024c049035a) (ReplayFast.packedGroup 6 0xe405d8133005e00f40ad83c71b82371c26f8683209a341c22280710fb205ac0918d7713a63a1427a819d0e5d01c66e083df072636bc28e841500e23d6c592415b807202ec09981b51b8236f42588409021a100c4ef8f37168a3fd46d74133807a371205dcfdb1b1d01c6038823d21ca2d94513848d091216cc6f48f2e80d304540998069019e061201cc039001a365a01cc1c30072003405d815b1b1e0ef46958d911eda08161298cfe82b7070c00680bb08aa10fc271815b040a00ec6c78285123e248429a809a840b00340e18d8f03bf077c695415b88aa138c6c78d2b1b1a0a1420a815a83bf020c65b41c38176003401c8d8f1caa364472a83bd07a612cc33b80a91f86077a0dfc3931b2a0dc459684f91ad9056e5ac80991eb6259c0ad8a24825704346fa4039801a366c05d812b18a62e54112803902d608ec53f8391038500e65ca802f18a6089401c84df1b1e36340df8285082a2a4411d8e9901322d620dfcd8d06ea00bc5e983bd0a3e36540e1816920d241e46cc806903d215bc28e8cff1d7e06fc81c41c39b2a314c11281c31ad9062e31d838c825702cc62940399b1e00e462940d18806062a01cc3bd07a6364421f84b31f860342006c00d007204ac6e18e5516b505360458c6a81cf341c2228c63043a013c0a2823b00ba37141ef856f11061d5a02ec25f0eda1a943f34039801a00e4854803900ba003405d808d01162e5422d8c39011605ac6308b9302d231b42b78375005e41a41de83d300d242946144069822a113409981310af2436201cc05d001a081401780691caa3db45db8039011a2ee408f83e90fae039a034c05d001a02ec034808d011630e40a68c6e840b01740068b951caa079604681cb810a328a034c217043a312a02ec00d00ba42a40e5405d817600346e381e5199201a469d8d7703960f247b6805d1a0e03bc01280f101261cac153871f019602920e5c0bb001a371c0f28cc900d202cc6314069805e2f9472a84df028a318c027821d039605ac0b48daf00d237141ba856f040a3a6404c84150216160c4f481151a0d08160b58daf06ea2f940b48dc5005e41a45f08dc120f214740f489611d7e2d9486c8a27047a12143bc41cb9caa318c10e84df040a08ec0888daf072229fa088ce5518c635dc02781450222341c222849303961c22088cd771caa318c08a81330222431a102cd7718c608746e081c389f2070a0f2c1e500ca0ee4006419d8e7a0fe20a6c23b09be12e45484111842a08ec0858d4f12e1003605d800d1b86023404580851a8631ac0888cd081f303e422f4111963234346e68dc3096613dc1e983f50f0a1e444f2400d81760034088819d029a023469e414d810a332c58c8d09088a014c01784f707a605346e7821b0ade0814116819108ce3864441801f05e603bc3c0809121a1081610d814d1b9e2c64684844500a613dc1e981f31b621f5c2808371125a3dd20f9c56f163234241a190a2834f15f46a2419d822202ec0bace1d0f0a1e442018158829b2c641214111801a02ec6de8175022234ec0f28cc9005e042410d84b702de12dc21f821b1fda13643c7856f0efa0672088c3c1087e2f940888cc9163205ac0b48d071b5e01a46e2805306ea42ca088c43f07c2014410d814d0cee086c1e08f9b022237120bac1751a76069c0f98daf0fae0cc20f9cdbd1a760794664843f1fda1e5c3c784ab0efa3a5c5458dc483cb020469d41a79b7a34ec25b8d771b820dc427c84e316c105d66de83c1087e069c0ba85270fae3714664840907be014420189032165069e6de83c11b5e12c40d38cc903e636f20d3c3c11632341c02981e50f1e07720bacd771b82045e27c90cf0f8a1cec1fc41118af608b40c88e19153a044c89d400d8222045c05d808b18ca31845ca802f087e12cc1e98e1d0f061dbc3be8f2502ea00346364111822e051405d8c631b7a36bc027821d087e2e5405981a71aee008c0f28709022240120f2c43f039742346708dc4834f36bc10e804f17ca05a46e2908d0e1238120cec1751b89045e05d81170116023461c803507a605145ca8c6507d23ef4259843f1852014c0b58c4b042e06741c88e1d06e2368c3c1892d1eea1df40ba8c6c833b0fa47de8c290fb2048c21f8c83206a1e7208bc0bb033a045c0d341c386e208ec54b41a7828a318c5ca80b307d21f647de812312b2341a0cecc63172a02cc0b5d0c30fb1057e1168a9c82b310fc1e084b10cee11720a8c0fd1c4904fe4d290588173042c05c40c38032030a08bc217043a313205dcd93017636fc08b808b010a319c6ea8ccd1caa0ef458c8beb1b92342c0298441027e05a46eb8ff3043642cc0a6c22d110504fe6e9802f06e204fc6bd892d042e114466f8dd6827f13e46bd40bb9b2604fc6df814d011602ea0a6cdd51b7e05340428ccc829b36fc0a6813f16323724685805308821f5c6d984c506ea14d46708dd6829b36fc0458c66827f364c08bcdbf011a34fa081c1dd1ec6118a04bc0ab0e4a118a039c3ef0fde017c7b78f6d00e6054203ac2a704090186359805700c201d404b814d1aae367c1aa815906da04fc08b8103138d04fe1e58231027e29d41098d8682b3355c0ac84e70385053603a80570d6605340a9c4d50481053604b807500c2015c3598d33029a0db41a88153089a045c7a28d29040e3f220a9c3cb0462)))) (q (q (ReplayFast.packedGroup 6 0x3ce40628dc9005e01ac02380331dfa337c27b8dcd0bca373c0f987d71b6103160358efd0066095c03e8f39005e01ac023810119be17947ca8175019e03345278beb0af101f60358efd0066095c02380850436332c262810f0cee01c2035c04700d6022c632406b8faa3ce40238033020201ac77a813307d21f647de807d007a3fcc04580f9185101f61f4802f079a17942dd85b7071e0fec64e406b8faa01940da8047006601ac04581d318c201f42ed8c6f207e082c625407d86ea01940e9843f096600cc12b8ce118da3dac29a8783000e4252035c7d500ca06d40238ce100d6074c6368c61090231a2035c08b008f011c77e8047006636f40358409080636f46e1821b0cee03146bb81f700f9031608786770782009415380c50b6a3a5c1d08dc508c617543cb8dc70ebe05e2062c7c50f8e1c7c72180ab0006396c2328093018e36fc2578f911a0d01ae01985e51b8236f46e18047022e35dc2338f051c320974035407d9d9e119c116850d04da2a1a035c11300d617cc2fe85110fb9011e01981b5008e1acc04c8dbd18c61f5479c8dbf00fa40fc062407d9b860874201807c813317ac01e85e8808f00cc6e38dbd18c6011c2ed8dc3043a1f5479c872d1b7d011e6318dbd1b821f540178f391b7e026401e8dc501a205ac6d78393008e41e2068cf391b7e03166bb82150e590266019805d99c21792023c04703d20a42019c05d0066015c79c8b951dfa0172038c3bd018a05bc1d0845880bb02646cb809900e2017472a84f70066364426580d101ce3ce465b83d707ea1e143c88e1903ba044c67f40d181a21e14019807100ba026472a8d91099613dc0738f39196e0f5c1fa40d1806601c402e80991ada39546c884cb09ee3aac3c88d911cbe08842c483a10152117204cc03300e2026402e8e55010a334479c80e6813301c4019805d1caa1acc04c868d1ce202140738f3901a200d48399069199e19443208b7c81cf1acc07340d1966e0e4c0fb8a5d04e6057a04cc0710066017472a86b3010a02640688fe701cd03460428e551996132c33880351caa1acc34680d106a22c540c18ad5008e01141c88f3e8133395427b86b301323ce4073c4c709c203463598e710d1a2daa04cce550436332c66384cb07a20fd43c284031379017602e8d9700ba2f4403880330d66039c6298bd301a201fc65b8f39052605a40998d930132366409e8d8d082a4552068c0330d66365432080d1060a05ac65b411b8ce242fc0dc40e780e200cc1de805d17a2314c03f8cb7005e3ce46c980e7026636344f1878b0f061f3c3be814d0ade125c08d8c24829b027c65b40e7877a06fc4f1817b0135017602e814d00e103461c98b351a320a1a02ec07100663d3c0688b950a4a31b47cc805c81a3022c038407d821a19c470283d90e1e0e8488540719b1e370c0388e55006636f420484030d661a343398b4e80e3370c0388c63043a00cc0a28cc917ca3ce420080a31b7e371438481691f32039a038c07d18c500ce0388f390066335401981871b3500ce06881771caa01c426e80331e7210240c08cca81a305dc72a8071081213740198187015203446c84187810a00ca0c2c225014503e62628403088203e20c0c40301a313145a240339b1e034477e803281fb0e24800827a8067371c03880d11caa36f426e80fd159e00d41f2827103020e4474480331cd21a8c1ae85510dfd06062018e550812370c6e0821b030e3c444fb8a83169613e41168d7681fb100c72a840909ba3ce407e810f030a370c6648be517c2341c6d7821b078219dc02883dd005211041ba8f9b020637142b683eb0d4232042e189b704ba06020c3c677169d06161c98b1a81fb044c302844f026e03f4772417780e23ce45ca40d181a2363a081c67706ea11040bb87570ee21e3c08140d181a2318a0c0ce290066153c2a98b9f04a905ce26e81370d2204540ad80bd030e1b54253415b888e04dc348904d01fb02f487740d180e23ce47ed407180723bf403840bb8972034202cc023042a0162038c0fd00e200e42c080bb17e2056c1e38c6f18ce137c34184b9172a04cc6308415038e2d620adc071007200f405d858117e203f46368c6718ca10247df8901172a04cc630810783da056a07ec071007200f405d8c6f18ce12e45ca80fd078e137c3418b29209a11ac1c989f10fb205ac0b989d313621bf207ecc6918ce12e46368c95036a31947df8481087e318422f83e91f7a39fa05dcc6300e300e401e8581009e01c45f883bf172a00bc083813300de03f46cd82851b2636646c681ed06ea10540ad8d91078e137c341904d19fe1f2405d858282b70dd423e4133805e0e4483f838a820f2e5403883bf007200f408383c701fa366c26f8683209a0a146ca8d931b3233fc83b8481088a1e146c687291dfe1f62083c071007200f404580a9050a36447f98d93087e043422f40fd811601c60388d8e81770844091914480e336fc01c80bb00e203f401e85810c9a371c6e28be51352137c34180ef022a341c0838093088a086401083df17ca160432683c71aee274c15384f50a12140c157847307fe02e405583990e461c6c39e87cf1c4e0014742826f0b622b32083c50b020e0a4a07ecdbf00e202ec01c8dbd096204cc68380fd08121cb4201827513be2d140c08b0482673ef43968211042a07d476840719b7e) (q (ReplayFast.packedGroup 6 0x19e72a806718d1004e005808f002603ee113910503de038487f8de68027002c04781f120f2004c348801503e2441411381010bfa13c475a40e183e24414113910d19ed023e005826702ae115400b406789b614e407d8e55011e178c033408f9caa002c1b28041077a31b48ae8c290ade0a9c08887c509561c7c3c5804f20ed010626d8f86802f047c005851f0082005c6bc808f18ca25dc6e5408f802e14e41b88c65001613e411081bb04521a340d98a98802f002c72a84db002e03ec63485d70362002c2eb84db1caa019e63782a70ce6134456680e116d5005e29c83710a7203ec27c80168083047c047804118ca35e46e5800b044207f46e785251ba208a40de404181f6010403382211caa002c0b08c6d054e149456285e118dd019e72a8c68808303ec1c98e5518c2088472a8b93004a002c0fe84db1caa3ce41de8c1518da0a9c2928c6f06ca178488c8173037a1d7461482af00ce091c1018249159a29bc020842d023903ee72a8c4a811f14e41b8808f1af213e44c48161054e2b02047c53906e2047c00583bd1caa312c6d1822113122cb453e85e305120a2c13f86b314822c045558c6103b6075c19689d70eca1da43a58717011e00a43a9824480fb100c065807d13c9036685f815c80df100c15380cb00dd02a61de80a90b0d02f61de89f2817327ac386871f0e121dbc388873d02160a9c10f80230172003c055853d070902d60b98691026e03ec7b380bd094d019e3b887730e3a1e1c02790f680bb08ac014807f046e02541be83d50a3a2d5c06e8771072e0e6439483db047a019c781805d1cb2006428980b5018b113434881e2816b02d406c8c30816b136c0628a8f14460c7479d8b66814f12bc11b84d10972314464b82a7004a111c0278c35022a04c40ad8137016a04d46388d4b094d029600580a6809f024c07b804f014903165658a170a5e04dc0a080c4814f00e4359815280c70f540958403074202ac053829d0b5e16b41698062818308ac2ef84d31f0a13d40ea8544803f007c2c2403b87aa1f641f4803b0472030402587cf20b9028e0518e1c82671a0c2ef80ce82330f4c6c940d3879204646a68fb309b6111c1f58edb02da103c1e481650aee0f9c08c8fb309b63534236816d082e034a08ec95112aa0bf44a9411184420522082c5dd035d04066fd904319ed03d607a8c9881f704dc83a40e78c7a062a06fc403087903767c08b568063008c111871300610346374868c819f15d489b40a39d2a028a062c5fd0329030e0cd84c501531f0c87b40a387a612cc82240998cee043c038c22100e101f63928f4880df041406f814280d33ec4659405d8456068a02cc11d1c31013e21980aa806719dc26280708017017477e800b1b1e016479c805d007a3fcc6cc8d9300660404629804f077e0a1403481330bb636346cd837503da43dc803878b088a1f3c0678cfe80d3002c6c780591e720a141df805d007a36646c98d95090241dc6c6878502d61c2c4f58d6c80bb0164005805d1b1a0dd46c78f391b26365c01780691caa2c646c88cff00a603fc2aa809a80bb0164019810102660172034c0590016365c62982251b1e0ef479c8d931ed61e1438580a280b3092c0058d8f1b2e0ef465b83d7172a39546c8867716aa13143c2879101521f32023c0f7025a024c7e887a71e99007e255878b16a9005e153839302c22b02005c07d001600bc83480471caa00cc08081c500b22e4c034807d005e337c0238e5500b231b403281d3001605ac6308b930322007c04881c50066040483c85e518d207548488575045e107c00b81ad05e630a423584f5088a15143df80dc80b3022c03e81c5001600bc834803302022f9402c80698ae20a4c0fb854b019a01042bc8e5680b301f479c8dbf17ca002c0b5802f0322007c06181c519be41a402380330202026483c85e509be07a4848822f083e3afc00b86a50432283a01bc0351cd2441c16e8c728017011c72a8033020201f4032802f1e72337c0e28059001641fc77a813307d2096404c85e502c600dc26f86831e1a0d8c0688c6303a612e40aa400b80fa031479c802f19be01bc02c8065008e39546318c4b18da074c6308aa322ba0a9c1ba81ed097210540348c6f0d2e039c1cb84910f3a1e8c3cf87390f9e1dcc6128f2504de002a073c06503a61a5c25c8fe11f521e2c22287cf1852033e0e48c2480d33954631806503a612e45518b93006604042ed84df13ea08ec0348f6b10f63e0c61440c5808e00cc03e809909be01640328e5518c6312c0e9839302c212e40e840598116031403e81c5005e337c79c8047006604046bb8be500b23bd409983e90fb2096404c8dc102c604e475f84df0d0607642258f0d1d921ac437d80d105de0a9c5188a33060628ba02cc07d005e337c6e28f39018a00cc6d780cf0bb604f479c8dbf0066176c6e3869707be35dc02382a702160a6c25d84151a0e1f242228123092243643ce87a3047a1c2c3e7805907323092067c0c500fa011c0198099078e137c341904d1a0e36bc0178cdf1b8a370428e8d7700463ce46df80fb07263d043b8871d054e024c05280c7019d0346157900b05520b7c2f989aa819f0584026854d1585031603e802f19be00cc08085e50bce04cc045804709be00cc12b8f391b7e04446d7407d808e39543ea406b809a3f64825404780fa) (ReplayFast.packedGroup 6 0x38941578067156a2ae2009c07f000f005c00e9073003e01640098007002e00740258073045a017c0fb8ecf0a0a14347768eb7208e1644052401d800e002c00b8059003a0234034401d80d601640098007002e364c0398cb71b22027c2b7801d09b101ce005811f0fae3282035c059000e005c035808d002e012c003805900d601cc1e48cb701c63662039c04b000e004c6c98119002e0ef42b78cb70fae3db46c68ec119fd01ae0058069823e1f5c6514059800e020c032800b028d001e00b80fb000d014e0348cd2800f004c00b804b00a601648958095040207f404a8cb300d601cc895856f023e130404a8cc706ea0ef420a8f6b1e3e1e0c64c876f1eda3c9406d800714b101ae04a81fd1caa332c259806b00e725d4669406b877a43540cd4059812a3332029c01701f6004c025801700a6016489581fd017a25d46dc405980a607f44ba8dd680a744ac029807722560ef472a80bd1b6212e40a44053a25602541de8d7b1b66039472a80c31b91012e00b801318ce012c61c814b0256012e02584b918ca002c1de810118060262025c00b00a63184884804a80a7002c04a80bd1829012e625800b012a30541e98b9117260ef4293839118da15bc01b8c29025a0a9c07b8161114e3af201bc391139203340fe811500d600dc09a852b041100ee08a80e1229100ce133800b03c9007e133800b047d005e0098017003e00cc133800b077a0234042811f1a7e328c3ec84b91ed6048c3c587cf007634f405184110096069a01dc11f176e0ef41e48f6d00e600ec6a2403384ce002c1de808d010a34fc6928ad119463dac10b87851d5633847a38d44803f005c133800b011a30e200bc013002e00cc0298035077a007c00582811b2634ac08c8d9107ea020c3c58783196e1f3c3be87d9024616fc208804b0135007e02983bd012a036402c8c2707ea1e143c880db003e3a6c07780e50cee0492072cd3f0106333206dc153199501660298035193604c404a805901b30f4c1eb8ccc80b301641de83f50f0a1e4406c80db1c2e03bc72d40db86e2140409c40d98276372202cc4c509723722029ce55077a3db47e78d93040a34aa019c01318ce00cc0ba8c648067314c00b8131012a06ac0098c67077a3dac3c28eab09720dc47f28c4b012a036411084df215a2d842ec8c6c802f004c1de8017006602547e7820100a6332c6668ccf198e1314240843f082a334c7d48f6b0d261e0c3b783811ebe09342bd851b12b9014e019809504023f3c0298db3017636c2029c053077a131487b813b0f09014e1de89f31b9100ce1c9851f077a03946c98bd31b1a12044f98d9904c232da00bc3bd18a63184633809513e63052009c017002600cc005805900a6023403ec7d7023d014e06d8059098a11fc0d287d719fe3634029844106ea14d404f40598016079400581de806701f400b801300b2023402c80db001603f47b280f3043600ca07ec00b039501660058c5301fa32dc7b2805881fb002c0418d2a80fb005c009807c81cb002c072811e80fb01f406d40e5811a365203ec0e5010602346b68cb7004a3d9403e8cfe81cb002c6958d25022e350206dc00b1a7a02346c8401592c60e941198e9b03e2070407280151bca01140bf8edc802b07c400a80db036e14342ab81e081bb08cc072404383d60f9401a827104ce147c06e80431c5207e407e40dd87ca00d413882670a3e3f340c484a506b210643f040458752326c133851f008a03340bf817d02e20a3c4f684a51be602c200bc0dd002e053607d814c82ab258c1d282331d3607c4133851f01ca0e4c01a82711bca326c0bf817d02e2023c876828f069227b20a9c0831a79053611980e500e304c41c9401781ba01c400b84c5077a052604c912b03fa0ef43cb8e4309561e2487b8d7512ea066c6dc401780e244ac04a82670026332c041801682770ef43c884c50133100c2904071813204ea00fc677098a025413380711946349456883d70442007a038c6770106042403881a082870a9c2208093012d026626283bd080602640a187850f22148204cc26707ae02640d04143877a0fd209ec3d107ae331a09dc37101ba099c04a8013199614040418d3d002e00d464d81399af2088415482a7045229aa088d105044e25e206ec013079a319406e8c6d1f62059c6258c29044203fc01940dd98ca040406e87848203025460a83d716aa319206ec0dd006a3aac0cd8101189503766308095182a0f5c1de84c516aa03743c28c691d56066c07d8c4a8027004c088813b02710276046809c827704ec6958085025e328a09dc08d010604bc65b4139802604440a58c3882233f3c0884131806a0402095c0950355044604a80130355019e1538cb28027002c009803507ca09c40338f510222047601a82670a3e07c48348dff21d9044603380130a4e002c72a8f390376036205bcf51006a0f9413882670a3e044405b835f05162cb4724852d070e0b3c09d8a4a816f3d4401a83e504e2099c28f84db023a07ac3f08e29016d0476126857b1ea200d41f2827104ce147c14a811d1c5214b466e411d87ca136c026818904f211dc7bd4111806a0f9413882670a3e271400c8193193638a40e682ce81b3312c60a8fe518de08841eb867301b1019e0058013006a019c1c88e3680cf002c009803500ce04060708de4811f063c80e910d1ff1))) (q (q (ReplayFast.packedGroup 6 0x454103821f013d028622a801d00d201cc085843a813f042c153822b132d011e0198455003a042c04f83c7043e014c05081331d3e0064023806a81430a9c1c981610456299a04fc069087601ca04ec01d00063f3c04dc08100f9011e25d804680030004131408f80022d1a046c0011909022e0008d5c811300045dd408580022efa041c001187901fe0008d5a80fb00046c740798002369203bc0011aad01ce0008dc280d700046df406980023702033c0011a75018e0008cc880bf00045f2405d8002371202dc0011a3501660008d5480a70004683404b8002380a020c0011c1500ce0008d7680630004693402d8002315a013c0fb00150076000801d04ce00b40138e551a7500b60008d550057099c00540278002002c61e401d803e0074001401f800236f200ec0011b1e272c69d40198002371a00bc0011b5d001e000800b1a5d000e6318001802e02240038017011200040018ba7003a328a00bc0270032005c04a814a8033005c003c095001601f4000c0010032007c04a80890016001c01e808b1a6d007e0018001000e00f466940198032000400f808d012a002c003803d1dfa311200fc019012a0004003803d053d00660008003000e00f461082370016027466240178066000c003825b196d0006000808b0002099c046800b002d000600c8001004e03a200cc007046e0254000800301123052000c0030002002c0184001812a000c0038ccf1946000401a80191996173c3c287870e161dfc00f81f1046a379402b80c701be335200fc0950006001c11b8c1503420efc4f54019800200d404a8003199e001c11b8c15077e0f5401e801f196607c411a80191bca015c66680c708d2335425c8f6b0c821a5c3c587870f9e1e6c3bf86c90d9a10f4336834d07fe0a3c11e90190b6609dc530817f129e25aa00fc007078e08dc04a8003182a0efc0998cd500963f82000c0950006333c0038237182a0efc5d283d50726007c28e8481199a010466585cf0f0a1e2c3c187910e3a1f3c3b78ded00020024016802b021a018a020c007046e02540018c1509b6111c02981f1046a0102029c003000e0f1c1df81a102c2019c05c821f14ce2b141ff859508e5000e04180028033002c01a83e51bca09c406680188007000c03280071ca62e540298131000500666f28007046a07c42c08bf120d23ca404780191c520d640a0828f01623bda02bc5df1f09014e00180071ca6019408f8b9503e208d481f839300833c4c79e4003810601fc013805300060104032805a80a7000c0208007046e30e2020c04107ae001c005823718ce02ec632404180a6001c020800b0722177402b823718ce31bc25c84df1651014e003800b046e00f46368007001608dc63383c7026631bc34b8007001608dc1e3813318de015c115857518d231bc3208c4b000e0f1c01e82a700a6168c342901b1cfa0abc56c4053800e00f48308e091e561aa456c4041800e002c11b803d18da001c0058237008201446308c65020e319a020c007007a01941f8800b046e16045f88b9318c2319c0828007001608dc01e8c6d078e31a45ab87770eea1c0c3d08163018211346378c29097e3f42013cefd000d005e00380139dfa30e2001c017000601940038c39046e051a001c027000e002c11b8c4b07ae001c005823718ca2d543c2871d0f223efc07c810f054e30a40d48003026e31bc0638012804f3a7c0034017823e002c0038017046e2e4c00ec007001617740fe858117e208ac3fb4017800e002c11b8393007a31b46308c6916ae1dc43bb87730e3a1c0c3c385cf18ca0f1c0b080c1014e017200ac01502a9004e26e8e0e800f001c0098c6b0116001c0098c6b00fe067a009c0070026099c0058b5a8027001c0cf828d000e365c00981fd002e25d46ef4017800e365c009912b1b6e07f472a8dcd033e014412b8bf317e2041c6ea90b71ebe08a470b83a5052e2c440224013800e365c12b8013006a005c74d82331bca05f46f34017800e35fc0098d97006a326c72a8dcd04ae102420182a9054e2b22009c0071b2e001c72a8dcd072603746bf81610812100c12840078026022c0034013800e00fc00b8013196e04c400b8013000e007c0448031001602540cb801d044a014c2b7800b03e202541139105037a13d466a84d101510076005809503e2065c0f39079004e014c1de8ded003a1dc201fc095001602ca00bc0070112005a00fc03f198d005e00380130342008c28f80170062007c00580950a4e334c5d38391077a05840338ff1080206146658cd50e1a137c01b85e10e3e32640278acc806334ac04a8ca2803f0dc400380130342088c1de800b012a1d54667801f19a60f9c1268031199a3dac3c2878b1d561c0c2c2867319aa381c0a781d51e6500c60058095000e088c011801300aa06ec66a80b7079a332c0b3811b0ce232641ce8150803f002c04a8223077a0f542b780a1006212ac3c5815d0b9e3dac66a8ccb199a0d9402080f4802f001c00981a10446047c0058095027a005c669801f001602541de824d223233540ae804b93de1e1200fc013012a079c1b88755072629f459682890bb2013466a8469165d005e0058095198e068403c8ccf001615bc04a8cc70446008c1de801721ee1e1400ec70b0309005e00581fd012a12bc26284d1199633541b285e1223206f4085875d0406) (ReplayFast.packedGroup 5 0x2008c45500aa0272003c09b000e01ec000c00100cd001e003814d0005001e00380010006019c0198237099201bc0394007813a007a000c00b000e00440ab806500aa0004671824904ce147c11a805f03e240fc03880488023002c00382370005001e0328157002a015400e800707c6002c03580730ade0f0400880331d36070407780531cb6023c3b0401182ae015400e8677078215bc003806b00a212c421f8403021e009415383a30022025a00ac02b00fa01cc001800700d6005400f82250e5900560ab80650002000c003806b00e608941e287d10802014c01d8018801f0f0474b86771529001e0328157000e003c00a800a801f01940ab800700aa00741f18051001608dc039856f004244ac85b801700a600a407f800e8043055c03280070016015400e823700e619dc0198221078215bc02f8e5506e201a427c85870f821dbc5ab80171ebe385c11483e5006a0ea40898a99152e01140688042801f0f04081400d87820262004c2670019001e00080270002002c098800b03e20e4c08840018042001c01883e300b2100c041810d0786008c04480850002048410f82a70e221c24386872d0e7a1d7c38a871f00ee003c01b81cf0156032467a80910012113c0758ee505e6048c192832100da19d452440218016000c01080070066010420180470bba102410f82a7045607ec8a38a68808f100c1e180010e121c34387876f0e3e390c01b80c713920e4400b807314de10b404c4041800e007a010c00b000e000c0108033008e007c026822b080604341e18001043e0a9c388870d0e5a1cf43af871f0096003c0e780ab03aa016c0488137089e03b41798057064a19d4020404d803e100c086840907860084000820d043e0a9c388870d0e7a1c7c007822b0a8229a48058a848003000420240478066007c0348fc504d100de0008198800f00dc003800b015d00de01982670a3e011c22a801d009a019c2ee81fd0b4e013c2b58e391fb2018401b80c480c308ac06a404f8bba169c1c8804f089a0454758801900c2136c05a404f8722005c10f85dd078e169c02987b11de604cc1158d6b019e01ac12480190ab6352c26d89da809b00cc133851f008e115400e8067014200d41c880e7006e042c0fe8391009a008c0b082a7136605fc02740a1802e00a405084db0145028601485a7014202d4051c07300d60f140ff8184809f2afc0298073009e0f14390818481430a9c0858029004607f41f1805100a601cc04983c50802061400c87090e1a0d942f09119037a1d7438a876f211a1c7c11e8203055e3f747c680d71565027e1e28184808f2e54023803308aa00740508067089a)) (q (ReplayFast.packedGroup 4 0x18c04a801f001601f40028007099201cc0088ecb0019001e045807f000e1f1c201810f1c86003c0ac844100ee3d9467a4005800a004c77e802c8027004c77e834f0212048420180cb0812253400d89c080270014009401180e63a5c02e400781163a5c03f400580fa0864043802f1c0a1cb438480771c4e02fc7b94001800a000402e4005807a01cc003802b000e001400580111f62002c28f80d3216e007c1e08677021e00cc02980250806050a008c0050022001c4bb800a802300540088005000e002c00c80dd002e0e4a00cc0070016001400f86771cba093411490330d4a02b427084c70d1a2a4c1108032802f0f9c01a8271046607c4840811c802b001400381131c2e002a008c011000b001c0058003000e001403485d700e63ec40198223049a44647068019069a19cc04f810b00e900160038073028a3ec401984f9049a15ec1118549013e042c153818d0e22083c39e875f05e6001419281d50ce6381c00c400780ce001c00a801d046e020400b4015802a007601e80078102001a00bc00100f1001e003807c802b01ec000808c800f00547e78006802b01f400f807300ca001c00a806b0252138c26484090196100c4ad813f143d0056264800100ba25dc7d8806900660dc427c8221045206ec2758a8c800f01ec0014001800e) (ReplayFast.packedGroup 2 0x2000c01f80108003004c0028011012a002c017806700fa00cc02e80011eda014c0498efd025e01ac1ef80f1001a1cac00380090e3e3e54063824e800300040074005802642a4002400f801e0042009cce100230004031400580020012007c02f19be0012006c4c3024d001e2f28038800b))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok26800 : (runProg 6 (evenMask 217) (s26800,get4 s26800 0) p26800).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012556.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H3_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H2_R1.H1 := by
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
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z88 := (m.sepC 2 (by decide))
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
  have Z141 := (m.sepC 3 (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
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
  have Z406 := (m.sepC 8 (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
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
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z578 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z672 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z674 := (m.upC 13 0 [12, 15, 29] (by decide))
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
  have Z687 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z699 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z726 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z728 := (m.upC 14 0 [15, 12, 46] (by decide))
  have Z733 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z737 := (m.upC 14 0 [12, 10, 46] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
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
  have Z777 := (m.sepC 15 (by decide))
  have Z779 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z782 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z788 := (m.upC 15 0 [13, 11, 7] (by decide))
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
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z830 := (m.sepC 16 (by decide))
  have Z859 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z862 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z868 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z909 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z911 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z914 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z973 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z977 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1004 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1012 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1032 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1033 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1072 := (m.upC 20 1 [21, 22, 52] (by decide))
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
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1157 := (m.upC 22 0 [23, 30, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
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
  have Z1188 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1189 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1202 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1204 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1207 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1213 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1223 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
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
  have Z1270 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1284 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1295 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1296 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1324 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.pinC 26 0 (by decide))
  have Z1361 := (m.pinC 26 1 (by decide))
  have Z1364 := (m.upC 26 0 [27, 18] (by decide))
  have Z1371 := (m.upC 26 0 [30, 18] (by decide))
  have Z1377 := (m.lowC 26 0 [27, 24, 30, 18, 10, 58] (by decide))
  have Z1378 := (m.upC 26 1 [27, 24] (by decide))
  have Z1379 := (m.upC 26 1 [27, 30] (by decide))
  have Z1380 := (m.upC 26 1 [27, 18] (by decide))
  have Z1381 := (m.upC 26 1 [27, 10] (by decide))
  have Z1382 := (m.upC 26 1 [27, 58] (by decide))
  have Z1383 := (m.upC 26 1 [24, 30] (by decide))
  have Z1384 := (m.upC 26 1 [24, 18] (by decide))
  have Z1387 := (m.upC 26 1 [30, 18] (by decide))
  have Z1388 := (m.upC 26 1 [30, 10] (by decide))
  have Z1389 := (m.upC 26 1 [30, 58] (by decide))
  have Z1391 := (m.upC 26 1 [18, 58] (by decide))
  have Z1392 := (m.upC 26 1 [10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [27, 24, 30, 18, 10, 58] (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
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
  have Z1447 := (m.sepC 28 (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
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
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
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
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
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
  have Z1659 := (m.sepC 32 (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
  have Z1875 := (m.upC 36 0 [37, 44] (by decide))
  have Z1876 := (m.upC 36 0 [37, 52] (by decide))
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
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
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
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2130 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2133 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2172 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2175 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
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
  have Z2245 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2248 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2249 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2350 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2355 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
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
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2403 := (m.lowC 46 0 [47, 44, 42, 38, 62] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2407 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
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
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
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
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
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
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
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
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2714 := (m.upC 52 0 [54, 60, 36] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2740 := (m.upC 52 1 [54, 60, 36] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2746 := (m.upC 52 1 [60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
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
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2854 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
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
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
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
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3167 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3174 := (m.upC 61 0 [63, 45, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3187 := (m.upC 61 1 [60, 63, 45] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3196 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3213 := (m.upC 62 0 [63, 60, 54] (by decide))
  have Z3219 := (m.upC 62 0 [63, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3240 := (m.upC 62 1 [63, 60, 46] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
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
  have Z3289 := (m.lowC 63 0 [62, 59, 55, 47, 31] (by decide))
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
  have Z3326 := (m.conC 4 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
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
  have Z3755 := (m.bitC 46 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3888 := (m.bitC 63 1 (by decide))
  have Z3891 := (m.bitC 63 4 (by decide))
  have Z3922 := (m.poolC true [25] [4, 32] 0 1 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4060 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4064 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4068 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4076 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4088 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4096 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 50] [32] 0 1 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4112 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4128 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4140 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4144 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4156 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4160 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4164 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4180 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4192 := (m.poolC true [14, 19] [32] 0 1 (by decide))
  have Z4200 := (m.poolC true [14, 22] [32] 0 1 (by decide))
  have Z4204 := (m.poolC true [14, 25] [32] 0 1 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4220 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [14, 42] [32] 0 1 (by decide))
  have Z4228 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [14, 49] [32] 0 1 (by decide))
  have Z4236 := (m.poolC true [14, 50] [32] 0 1 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4260 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4264 := (m.poolC true [19, 25] [32] 0 1 (by decide))
  have Z4268 := (m.poolC true [19, 28] [32] 0 1 (by decide))
  have Z4272 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4280 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4284 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4288 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4292 := (m.poolC true [19, 49] [32] 0 1 (by decide))
  have Z4296 := (m.poolC true [19, 50] [32] 0 1 (by decide))
  have Z4300 := (m.poolC true [19, 55] [32] 0 1 (by decide))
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
  have Z4341 := (m.poolC true [21, 47] [4] 0 0 (by decide))
  have Z4344 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4348 := (m.poolC true [21, 49] [32] 0 1 (by decide))
  have Z4352 := (m.poolC true [21, 50] [32] 0 1 (by decide))
  have Z4355 := (m.poolC true [21, 55] [32] 0 0 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4360 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4372 := (m.poolC true [22, 25] [32] 0 1 (by decide))
  have Z4380 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4388 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4392 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4396 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4404 := (m.poolC true [22, 50] [32] 0 1 (by decide))
  have Z4408 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4412 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4420 := (m.poolC true [22, 62] [32] 0 1 (by decide))
  have Z4424 := (m.poolC true [25, 28] [32] 0 1 (by decide))
  have Z4428 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4431 := (m.poolC true [25, 35] [32] 0 0 (by decide))
  have Z4432 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4436 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4440 := (m.poolC true [25, 42] [32] 0 1 (by decide))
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
  have Z4484 := (m.poolC true [28, 42] [32] 0 1 (by decide))
  have Z4488 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [28, 49] [32] 0 1 (by decide))
  have Z4496 := (m.poolC true [28, 50] [32] 0 1 (by decide))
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
  have Z4592 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [41, 49] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [41, 50] [32] 0 1 (by decide))
  have Z4605 := (m.poolC true [41, 55] [4] 0 0 (by decide))
  have Z4607 := (m.poolC true [41, 55] [32] 0 0 (by decide))
  have Z4608 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4612 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [42, 49] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [42, 50] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [42, 62] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [47, 49] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [47, 50] [32] 0 1 (by decide))
  have Z4657 := (m.poolC true [47, 55] [4] 0 0 (by decide))
  have Z4659 := (m.poolC true [47, 55] [32] 0 0 (by decide))
  have Z4660 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4664 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [49, 50] [32] 0 1 (by decide))
  have Z4679 := (m.poolC true [49, 55] [32] 0 0 (by decide))
  have Z4680 := (m.poolC true [49, 55] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [49, 59] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [49, 61] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [49, 62] [32] 0 1 (by decide))
  have Z4696 := (m.poolC true [50, 55] [32] 0 1 (by decide))
  have Z4700 := (m.poolC true [50, 59] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [50, 61] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [50, 62] [32] 0 1 (by decide))
  have Z4712 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4719 := (m.poolC true [55, 62] [32] 0 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4912 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 50, 55] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 49] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 49] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 49, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 28, 41] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 47, 50] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 50, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 31, 50] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 49, 61] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 35, 49] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 50, 61] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [35, 42, 50] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [41, 49, 61] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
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
  have Z5852 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z6029 := (m.poolC false [5, 6] [24] 0 0 (by decide))
  have Z6030 := (m.poolC false [5, 6] [24] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 6] [58] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 15] [58] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [24] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 23] [24] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 23] [58] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [24] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [58] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 39] [24] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 39] [58] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 45] [58] 0 1 (by decide))
  have Z6114 := (m.poolC false [6, 17] [24] 1 0 (by decide))
  have Z6121 := (m.poolC false [6, 23] [24] 0 0 (by decide))
  have Z6122 := (m.poolC false [6, 23] [24] 1 0 (by decide))
  have Z6124 := (m.poolC false [6, 23] [58] 0 1 (by decide))
  have Z6130 := (m.poolC false [6, 33] [24] 1 0 (by decide))
  have Z6131 := (m.poolC false [6, 33] [58] 0 0 (by decide))
  have Z6132 := (m.poolC false [6, 33] [58] 0 1 (by decide))
  have Z6138 := (m.poolC false [6, 39] [24] 1 0 (by decide))
  have Z6140 := (m.poolC false [6, 39] [58] 0 1 (by decide))
  have Z6146 := (m.poolC false [6, 45] [24] 1 0 (by decide))
  have Z6166 := (m.poolC false [6, 63] [24] 1 0 (by decide))
  have Z6254 := (m.poolC false [12, 33] [24] 1 0 (by decide))
  have Z6256 := (m.poolC false [12, 33] [58] 0 1 (by decide))
  have Z6304 := (m.poolC false [15, 23] [58] 0 1 (by decide))
  have Z6310 := (m.poolC false [15, 33] [24] 1 0 (by decide))
  have Z6312 := (m.poolC false [15, 33] [58] 0 1 (by decide))
  have Z6317 := (m.poolC false [15, 39] [24] 0 0 (by decide))
  have Z6318 := (m.poolC false [15, 39] [24] 1 0 (by decide))
  have Z6319 := (m.poolC false [15, 39] [58] 0 0 (by decide))
  have Z6320 := (m.poolC false [15, 39] [58] 0 1 (by decide))
  have Z6328 := (m.poolC false [15, 45] [58] 0 1 (by decide))
  have Z6336 := (m.poolC false [15, 51] [58] 0 1 (by decide))
  have Z6353 := (m.poolC false [17, 23] [24] 0 0 (by decide))
  have Z6361 := (m.poolC false [17, 33] [24] 0 0 (by decide))
  have Z6362 := (m.poolC false [17, 33] [24] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 33] [58] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 39] [24] 1 0 (by decide))
  have Z6454 := (m.poolC false [23, 33] [24] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 33] [58] 0 1 (by decide))
  have Z6462 := (m.poolC false [23, 39] [24] 1 0 (by decide))
  have Z6464 := (m.poolC false [23, 39] [58] 0 1 (by decide))
  have Z6480 := (m.poolC false [23, 51] [58] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [24] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [58] 0 1 (by decide))
  have Z6537 := (m.poolC false [33, 39] [24] 0 0 (by decide))
  have Z6538 := (m.poolC false [33, 39] [24] 1 0 (by decide))
  have Z6539 := (m.poolC false [33, 39] [58] 0 0 (by decide))
  have Z6540 := (m.poolC false [33, 39] [58] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 45] [24] 1 0 (by decide))
  have Z6550 := (m.poolC false [33, 46] [24] 1 0 (by decide))
  have Z6552 := (m.poolC false [33, 46] [58] 0 1 (by decide))
  have Z6554 := (m.poolC false [33, 51] [24] 1 0 (by decide))
  have Z6556 := (m.poolC false [33, 51] [58] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 53] [24] 1 0 (by decide))
  have Z6560 := (m.poolC false [33, 53] [58] 0 1 (by decide))
  have Z6562 := (m.poolC false [33, 54] [24] 1 0 (by decide))
  have Z6564 := (m.poolC false [33, 54] [58] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 63] [24] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 39] [58] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 45] [24] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 45] [58] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 53] [24] 1 0 (by decide))
  have Z6592 := (m.poolC false [34, 53] [58] 0 1 (by decide))
  have Z6606 := (m.poolC false [39, 45] [24] 1 0 (by decide))
  have Z6612 := (m.poolC false [39, 46] [58] 0 1 (by decide))
  have Z6614 := (m.poolC false [39, 51] [24] 1 0 (by decide))
  have Z6616 := (m.poolC false [39, 51] [58] 0 1 (by decide))
  have Z6618 := (m.poolC false [39, 53] [24] 1 0 (by decide))
  have Z6626 := (m.poolC false [39, 63] [24] 1 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 33] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 45] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 46] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 63] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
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
  have Z7006 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 45, 46] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 45, 54] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 45, 63] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 46, 51] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 46, 53] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 46, 54] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 46, 63] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 12, 34] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 12, 39] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 12, 45] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 15, 34] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [6, 15, 46] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 23, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 45] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 23, 46] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 23, 53] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 23, 54] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 45] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [6, 33, 46] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 33, 53] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 39] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 45] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 34, 46] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 34, 53] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 54] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 39, 45] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 39, 46] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 39, 53] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 45, 46] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 45, 63] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [6, 46, 51] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 23, 33] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 23, 45] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 23, 46] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 33, 39] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 33, 45] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 33, 46] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 33, 53] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 33, 54] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 33, 63] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [12, 34, 46] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [12, 39, 45] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [12, 39, 53] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 39, 54] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [12, 39, 63] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 46] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 33, 45] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 33, 54] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 34, 45] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 34, 53] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 34, 54] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 45, 51] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 45, 63] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 46, 54] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 46, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 54, 63] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 33, 46] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 39, 46] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 33, 46] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 33, 54] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 45, 46] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 45, 53] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 46, 51] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 46, 54] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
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
  have Z7766 := (m.poolC false [33, 53, 54] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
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
  have Z7794 := (m.poolC false [34, 53, 54] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 53, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 45, 46] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [39, 45, 54] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 45, 63] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [39, 46, 53] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 46, 54] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 46, 63] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [45, 46, 63] [] 0 0 (by decide))
  intro h8 h10 h30 h34 h36 h44 h56 h66 h68 h74 h85 h94 h98 h104 h108
  have u8 := posOk (f:=f) (i:=8) ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mpr h8)
  have u10 := posOk (f:=f) (i:=10) ((cell (p:=z) (x:=9) (s:=0) (by decide) (by decide)).mpr h10)
  have u30 := posOk (f:=f) (i:=30) ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mpr h30)
  have u34 := negOk (f:=f) (i:=34) (fun eq => h34 ((cell (p:=z) (x:=33) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := negOk (f:=f) (i:=36) (fun eq => h36 ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u66 := negOk (f:=f) (i:=66) (fun eq => h66 ((cell (p:=z) (x:=1) (s:=1) (by decide) (by decide)).mp eq))
  have u68 := posOk (f:=f) (i:=68) ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mpr h68)
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := posOk (f:=f) (i:=85) ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mpr h85)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u98 := negOk (f:=f) (i:=98) (fun eq => h98 ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u4 := (R u68 Z141 68)
  have u72 := (R u8 Z353 8)
  have u21 := (R u85 Z1042 85)
  have u27 := Z1360
  have u91 := Z1361
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have u69 := (R u101 (R u85 (R u65 Z239 65) 85) 101)
  have good : Claims4 f s26800 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z4068,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z1037,(R Z5183 u56 56),Z1037,Z1037⟩,⟨(R u10 Z2124 10),Z6590,(R u10 Z2124 10),(R u10 Z2124 10)⟩,⟨(R u121 Z2941 121),(R Z7807 u104 104),(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩,⟨⟨(R u8 Z361 8),Z4352,(R u8 Z361 8),(R u8 Z361 8)⟩,⟨Z1232,(R Z5472 u36 36),Z1232,Z1232⟩,⟨Z2383,(R Z7012 u104 104),Z2383,Z2383⟩,Z3196⟩,⟨⟨(R u10 Z682 10),(R Z4605 u56 56),(R u10 Z682 10),(R u10 Z682 10)⟩,⟨(R u30 Z1503 30),(R Z5711 u36 36),(R u30 Z1503 30),(R u30 Z1503 30)⟩,⟨(R Z2567 u34 34),(R Z7335 u104 104),(R Z2567 u34 34),(R Z2567 u34 34)⟩,Z3316⟩,⟨⟨Z819,Z5072,Z819,Z819⟩,⟨(R Z1786 u36 36),(R Z5871 u56 56),(R Z1786 u36 36),(R Z1786 u36 36)⟩,⟨Z2753,(R (R Z7529 u34 34) u98 98),Z2753,Z2753⟩,Z3670⟩⟩,⟨⟨⟨(R u10 (R u1 Z40 1) 10),Z4144,(R u10 (R u1 Z40 1) 10),(R u10 (R u1 Z40 1) 10)⟩,⟨(R u30 Z1113 30),Z5283,(R u30 Z1113 30),(R u30 Z1113 30)⟩,⟨(R Z2221 u108 108),Z6899,(R Z2221 u108 108),(R Z2221 u108 108)⟩,(R u121 Z2976 121)⟩,⟨⟨(R u10 Z475 10),Z4420,(R u10 Z475 10),(R u10 Z475 10)⟩,⟨(R u121 (R u91 Z1293 91) 121),Z5506,(R u121 (R u91 Z1293 91) 121),(R u121 (R u91 Z1293 91) 121)⟩,⟨Z2427,Z7070,Z2427,Z2427⟩,Z3245⟩,⟨⟨(R (R Z723 u74 74) u94 94),(R Z4659 u56 56),(R (R Z723 u74 74) u94 94),(R (R Z723 u74 74) u94 94)⟩,⟨(R u30 Z1521 30),(R Z5761 u36 36),(R u30 Z1521 30),(R u30 Z1521 30)⟩,⟨Z2613,(R Z7376 u104 104),Z2613,Z2613⟩,Z3417⟩,⟨⟨Z904,(R Z5098 u56 56),Z904,Z904⟩,⟨(R u37 Z1885 37),Z6124,(R u37 Z1885 37),(R u37 Z1885 37)⟩,⟨Z2803,(R Z7663 u104 104),Z2803,Z2803⟩,Z3754⟩⟩,⟨⟨⟨(R u68 Z176 68),Z4224,(R u68 Z176 68),(R u68 Z176 68)⟩,⟨Z1157,(R Z5376 u36 36),Z1157,Z1157⟩,⟨(R u37 Z2285 37),Z6941,(R u37 Z2285 37),(R u37 Z2285 37)⟩,(R u44 Z3069 44)⟩,⟨⟨(R u91 Z557 91),Z4480,(R u91 Z557 91),(R u91 Z557 91)⟩,⟨(R u91 Z1383 91),(R Z5611 u36 36),(R u91 Z1383 91),(R u91 Z1383 91)⟩,⟨Z2444,Z7114,Z2444,Z2444⟩,Z3276⟩,⟨⟨Z760,(R Z4716 u56 56),Z760,Z760⟩,⟨(R u91 Z1590 91),Z5790,(R u91 Z1590 91),(R u91 Z1590 91)⟩,⟨Z2662,(R (R Z7449 u34 34) u98 98),Z2662,Z2662⟩,Z3509⟩,⟨⟨(R u27 Z941 27),Z5139,(R u27 Z941 27),(R u27 Z941 27)⟩,⟨(R u37 Z1913 37),(R Z6320 u104 104),(R u37 Z1913 37),(R u37 Z1913 37)⟩,⟨Z2850,(R (R (R Z7744 u34 34) u98 98) u104 104),Z2850,Z2850⟩,Z3810⟩⟩,⟨⟨⟨(R (R Z297 u69 69) u72 72),Z4292,(R (R Z297 u69 69) u72 72),(R (R Z297 u69 69) u72 72)⟩,⟨Z1193,Z5416,Z1193,Z1193⟩,⟨Z2353,(R (R Z6992 u34 34) u98 98),Z2353,Z2353⟩,(R u121 Z3138 121)⟩,⟨⟨Z656,Z4544,Z656,Z656⟩,⟨(R u91 Z1422 91),Z5673,(R u91 Z1422 91),(R u91 Z1422 91)⟩,⟨(R (R Z2482 u104 104) u108 108),Z7144,(R (R Z2482 u104 104) u108 108),(R (R Z2482 u104 104) u108 108)⟩,Z3300⟩,⟨⟨(R u8 Z786 8),Z5029,(R u8 Z786 8),(R u8 Z786 8)⟩,⟨Z1650,(R Z5839 u56 56),Z1650,Z1650⟩,⟨Z2690,Z7474,Z2690,Z2690⟩,Z3604⟩,⟨⟨(R Z1013 u4 4),Z5162,(R Z1013 u4 4),(R Z1013 u4 4)⟩,⟨(R u37 Z1973 37),(R (R (R Z6538 u34 34) u98 98) u104 104),(R u37 Z1973 37),(R u37 Z1973 37)⟩,⟨Z2903,(R (R Z7767 u34 34) u98 98),Z2903,Z2903⟩,Z3861⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z4088,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R u85 (R Z1091 u69 69) 85),(R Z5189 u56 56),(R u85 (R Z1091 u69 69) 85),(R u85 (R Z1091 u69 69) 85)⟩,⟨(R (R (R Z2165 u74 74) u98 98) u108 108),(R Z6614 u104 104),(R (R (R Z2165 u74 74) u98 98) u108 108),(R (R (R Z2165 u74 74) u98 98) u108 108)⟩,⟨Z2946,(R Z7811 u104 104),Z2946,Z2946⟩⟩,⟨⟨(R u8 Z368 8),Z4364,(R u8 Z368 8),(R u8 Z368 8)⟩,⟨Z1240,Z5481,Z1240,Z1240⟩,⟨Z2389,Z7022,Z2389,Z2389⟩,(R Z3206 u94 94)⟩,⟨⟨(R u30 Z687 30),Z4616,(R u30 Z687 30),(R u30 Z687 30)⟩,⟨(R u30 Z1507 30),(R Z5734 u56 56),(R u30 Z1507 30),(R u30 Z1507 30)⟩,⟨Z2578,(R (R Z7356 u34 34) u98 98),Z2578,Z2578⟩,Z3372⟩,⟨⟨(R Z828 u72 72),Z5081,(R Z828 u72 72),(R Z828 u72 72)⟩,⟨Z1813,Z6044,Z1813,Z1813⟩,⟨(R Z2777 u56 56),(R Z7543 u104 104),(R Z2777 u56 56),(R Z2777 u56 56)⟩,Z3692⟩⟩,⟨⟨⟨(R u1 Z101 1),Z4160,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨(R u85 Z1124 85),(R Z5308 u56 56),(R u85 Z1124 85),(R u85 Z1124 85)⟩,⟨(R u44 Z2227 44),(R (R Z6922 u34 34) u98 98),(R u44 Z2227 44),(R u44 Z2227 44)⟩,(R u121 Z2980 121)⟩,⟨⟨(R u10 Z482 10),(R Z4432 u36 36),(R u10 Z482 10),(R u10 Z482 10)⟩,⟨(R (R Z1354 u74 74) u94 94),Z5529,(R (R Z1354 u74 74) u94 94),(R (R Z1354 u74 74) u94 94)⟩,⟨Z2432,Z7076,Z2432,Z2432⟩,Z3258⟩,⟨⟨Z733,Z4672,Z733,Z733⟩,⟨Z1553,(R (R Z5770 u36 36) u56 56),Z1553,Z1553⟩,⟨Z2627,Z7406,Z2627,Z2627⟩,Z3443⟩,⟨⟨Z910,Z5108,Z910,Z910⟩,⟨(R u101 Z1891 101),(R Z6138 u104 104),(R u101 Z1891 101),(R u101 Z1891 101)⟩,⟨Z2817,Z7675,Z2817,Z2817⟩,Z3762⟩⟩,⟨⟨⟨(R (R u68 (R Z190 u66 66) 68) u72 72),(R Z4240 u56 56),(R (R u68 (R Z190 u66 66) 68) u72 72),(R (R u68 (R Z190 u66 66) 68) u72 72)⟩,⟨(R u85 Z1176 85),Z5383,(R u85 Z1176 85),(R u85 Z1176 85)⟩,⟨(R u101 Z2307 101),Z6947,(R u101 Z2307 101),(R u101 Z2307 101)⟩,(R Z3099 u108 108)⟩,⟨⟨(R u44 (R u10 Z569 10) 44),Z4496,(R u44 (R u10 Z569 10) 44),(R u44 (R u10 Z569 10) 44)⟩,⟨(R u91 Z1389 91),(R Z5621 u56 56),(R u91 Z1389 91),(R u91 Z1389 91)⟩,⟨(R u44 Z2448 44),(R (R (R Z7129 u34 34) u98 98) u104 104),(R u44 Z2448 44),(R u44 Z2448 44)⟩,(R Z3285 u56 56)⟩,⟨⟨Z768,Z4728,Z768,Z768⟩,⟨(R u91 Z1597 91),Z5800,(R u91 Z1597 91),(R u91 Z1597 91)⟩,⟨Z2678,(R Z7453 u104 104),Z2678,Z2678⟩,Z3515⟩,⟨⟨(R u91 Z971 91),Z5145,(R u91 Z971 91),(R u91 Z971 91)⟩,⟨(R u101 Z1940 101),(R (R Z6361 u34 34) u98 98),(R u101 Z1940 101),(R u101 Z1940 101)⟩,⟨Z2856,(R (R Z7754 u34 34) u98 98),Z2856,Z2856⟩,Z3816⟩⟩,⟨⟨⟨(R u8 Z309 8),Z4308,(R u8 Z309 8),(R u8 Z309 8)⟩,⟨Z1202,Z5434,Z1202,Z1202⟩,⟨Z2359,(R (R Z6997 u34 34) u98 98),Z2359,Z2359⟩,(R u121 Z3150 121)⟩,⟨⟨(R Z668 u69 69),(R Z4560 u36 36),(R Z668 u69 69),(R Z668 u69 69)⟩,⟨(R u91 Z1426 91),Z5679,(R u91 Z1426 91),(R u91 Z1426 91)⟩,⟨(R (R Z2486 u104 104) u108 108),(R Z7149 u104 104),(R (R Z2486 u104 104) u108 108),(R (R Z2486 u104 104) u108 108)⟩,Z3304⟩,⟨⟨(R u8 Z794 8),Z5039,(R u8 Z794 8),(R u8 Z794 8)⟩,⟨(R Z1654 u94 94),(R Z5847 u56 56),(R Z1654 u94 94),(R Z1654 u94 94)⟩,⟨Z2695,Z7482,Z2695,Z2695⟩,Z3617⟩,⟨⟨(R u68 Z1018 68),(R Z5168 u56 56),(R u68 Z1018 68),(R u68 Z1018 68)⟩,⟨(R u101 Z1997 101),(R (R Z6550 u34 34) u98 98),(R u101 Z1997 101),(R u101 Z1997 101)⟩,⟨(R Z2910 u104 104),(R Z7774 u104 104),(R Z2910 u104 104),(R Z2910 u104 104)⟩,Z3868⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R Z4108 u56 56),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z1095,Z5215,Z1095,Z1095⟩,⟨Z2170,Z6886,Z2170,Z2170⟩,⟨(R u57 Z2950 57),Z7836,(R u57 Z2950 57),(R u57 Z2950 57)⟩⟩,⟨⟨Z406,(R Z4384 u36 36),Z406,Z406⟩,⟨(R Z1250 u72 72),(R Z5490 u56 56),(R Z1250 u72 72),(R Z1250 u72 72)⟩,⟨Z2403,Z7027,Z2403,Z2403⟩,(R Z3210 u94 94)⟩,⟨⟨(R u30 Z691 30),Z4632,(R u30 Z691 30),(R u30 Z691 30)⟩,⟨(R u30 Z1511 30),Z5745,(R u30 Z1511 30),(R u30 Z1511 30)⟩,⟨(R Z2588 u98 98),(R (R Z7361 u34 34) u98 98),(R Z2588 u98 98),(R Z2588 u98 98)⟩,Z3378⟩,⟨⟨(R u85 (R u65 Z862 65) 85),Z5085,(R u85 (R u65 Z862 65) 85),(R u85 (R u65 Z862 65) 85)⟩,⟨(R u68 Z1854 68),(R (R Z6062 u34 34) u98 98),(R u68 Z1854 68),(R u68 Z1854 68)⟩,⟨Z2791,(R (R Z7646 u34 34) u98 98),Z2791,Z2791⟩,Z3743⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),Z4184,(R u68 (R u65 Z116 65) 68),(R u68 (R u65 Z116 65) 68)⟩,⟨(R u85 Z1131 85),Z5341,(R u85 Z1131 85),(R u85 Z1131 85)⟩,⟨(R u44 Z2235 44),Z6927,(R u44 Z2235 44),(R u44 Z2235 44)⟩,(R u57 (R u27 Z3003 27) 57)⟩,⟨⟨(R u27 Z531 27),Z4448,(R u27 Z531 27),(R u27 Z531 27)⟩,⟨(R u27 Z1364 27),(R Z5583 u56 56),(R u27 Z1364 27),(R u27 Z1364 27)⟩,⟨(R u44 Z2436 44),Z7081,(R u44 Z2436 44),(R u44 Z2436 44)⟩,Z3263⟩,⟨⟨Z751,Z4684,Z751,Z751⟩,⟨(R u27 Z1565 27),(R Z5778 u36 36),(R u27 Z1565 27),(R u27 Z1565 27)⟩,⟨Z2642,Z7428,Z2642,Z2642⟩,Z3449⟩,⟨⟨Z922,Z5113,Z922,Z922⟩,⟨(R u101 Z1896 101),(R (R Z6254 u34 34) u98 98),(R u101 Z1896 101),(R u101 Z1896 101)⟩,⟨(R Z2830 u56 56),(R (R Z7735 u34 34) u98 98),(R Z2830 u56 56),(R Z2830 u56 56)⟩,Z3780⟩⟩,⟨⟨⟨(R u37 (R u1 Z207 1) 37),Z4260,(R u37 (R u1 Z207 1) 37),(R u37 (R u1 Z207 1) 37)⟩,⟨Z1181,Z5394,Z1181,Z1181⟩,⟨(R u101 Z2320 101),Z6958,(R u101 Z2320 101),(R u101 Z2320 101)⟩,(R Z3103 u108 108)⟩,⟨⟨(R (R Z614 u74 74) u108 108),Z4512,(R (R Z614 u74 74) u108 108),(R (R Z614 u74 74) u108 108)⟩,⟨(R u27 Z1396 27),Z5636,(R u27 Z1396 27),(R u27 Z1396 27)⟩,⟨(R u44 Z2452 44),(R (R Z7134 u34 34) u98 98),(R u44 Z2452 44),(R u44 Z2452 44)⟩,Z3292⟩,⟨⟨Z773,(R Z4987 u56 56),Z773,Z773⟩,⟨(R u30 Z1621 30),Z5814,(R u30 Z1621 30),(R u30 Z1621 30)⟩,⟨Z2682,Z7459,Z2682,Z2682⟩,Z3546⟩,⟨⟨(R u91 Z980 91),(R Z5151 u36 36),(R u91 Z980 91),(R u91 Z980 91)⟩,⟨(R u37 Z1959 37),(R (R Z6454 u34 34) u98 98),(R u37 Z1959 37),(R u37 Z1959 37)⟩,⟨Z2887,(R (R Z7758 u34 34) u98 98),Z2887,Z2887⟩,Z3830⟩⟩,⟨⟨⟨(R (R Z347 u69 69) u72 72),Z4324,(R (R Z347 u69 69) u72 72),(R (R Z347 u69 69) u72 72)⟩,⟨(R u8 Z1209 8),Z5447,(R u8 Z1209 8),(R u8 Z1209 8)⟩,⟨Z2374,(R Z7001 u104 104),Z2374,Z2374⟩,Z3172⟩,⟨⟨(R u10 Z672 10),(R (R Z4576 u36 36) u56 56),(R u10 Z672 10),(R u10 Z672 10)⟩,⟨(R u91 Z1430 91),Z5688,(R u91 Z1430 91),(R u91 Z1430 91)⟩,⟨(R u121 Z2519 121),Z7162,(R u121 Z2519 121),(R u121 Z2519 121)⟩,Z3308⟩,⟨⟨Z804,Z5058,Z804,Z804⟩,⟨(R Z1658 u94 94),Z5851,(R Z1658 u94 94),(R Z1658 u94 94)⟩,⟨(R u37 Z2714 37),Z7506,(R u37 Z2714 37),(R u37 Z2714 37)⟩,Z3644⟩,⟨⟨(R u68 Z1027 68),(R Z5174 u56 56),(R u68 Z1027 68),(R u68 Z1027 68)⟩,⟨(R Z2009 u104 104),(R (R Z6558 u34 34) u98 98),(R Z2009 u104 104),(R Z2009 u104 104)⟩,⟨(R u121 Z2930 121),Z7785,(R u121 Z2930 121),(R u121 Z2930 121)⟩,Z3883⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4124,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u30 Z1109 30),Z5249,(R u30 Z1109 30),(R u30 Z1109 30)⟩,⟨Z2214,(R Z6893 u104 104),Z2214,Z2214⟩,(R u57 Z2956 57)⟩,⟨⟨(R u65 Z450 65),Z4404,(R u65 Z450 65),(R u65 Z450 65)⟩,⟨(R u57 (R u27 Z1258 27) 57),Z5497,(R u57 (R u27 Z1258 27) 57),(R u57 (R u27 Z1258 27) 57)⟩,⟨Z2414,(R (R Z7058 u34 34) u98 98),Z2414,Z2414⟩,Z3233⟩,⟨⟨Z712,Z4648,Z712,Z712⟩,⟨(R u30 Z1515 30),(R Z5754 u36 36),(R u30 Z1515 30),(R u30 Z1515 30)⟩,⟨(R Z2593 u98 98),(R Z7372 u104 104),(R Z2593 u98 98),(R Z2593 u98 98)⟩,Z3397⟩,⟨⟨Z894,Z5093,Z894,Z894⟩,⟨(R u37 Z1876 37),Z6080,(R u37 Z1876 37),(R u37 Z1876 37)⟩,⟨Z2797,(R (R Z7650 u34 34) u98 98),Z2797,Z2797⟩,Z3749⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4204,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1140,Z5360,Z1140,Z1140⟩,⟨(R u44 (R Z2245 u36 36) 44),(R (R Z6936 u34 34) u98 98),(R u44 (R Z2245 u36 36) 44),(R u44 (R Z2245 u36 36) 44)⟩,(R u121 (R u91 Z3038 91) 121)⟩,⟨⟨(R u91 Z548 91),Z4464,(R u91 Z548 91),(R u91 Z548 91)⟩,⟨(R u91 Z1379 91),(R Z5604 u56 56),(R u91 Z1379 91),(R u91 Z1379 91)⟩,⟨(R u44 Z2440 44),Z7109,(R u44 Z2440 44),(R u44 Z2440 44)⟩,Z3268⟩,⟨⟨Z755,Z4700,Z755,Z755⟩,⟨(R u91 Z1580 91),(R (R Z5785 u36 36) u56 56),(R u91 Z1580 91),(R u91 Z1580 91)⟩,⟨Z2647,(R (R Z7444 u34 34) u98 98),Z2647,Z2647⟩,Z3489⟩,⟨⟨(R Z932 u66 66),Z5131,(R Z932 u66 66),(R Z932 u66 66)⟩,⟨(R u101 (R Z1904 u69 69) 101),(R (R Z6312 u34 34) u98 98),(R u101 (R Z1904 u69 69) 101),(R u101 (R Z1904 u69 69) 101)⟩,⟨Z2837,(R (R Z7739 u34 34) u98 98),Z2837,Z2837⟩,Z3792⟩⟩,⟨⟨⟨Z272,(R Z4276 u36 36),Z272,Z272⟩,⟨(R u85 Z1186 85),(R Z5408 u56 56),(R u85 Z1186 85),(R u85 Z1186 85)⟩,⟨Z2342,Z6976,Z2342,Z2342⟩,(R u57 Z3118 57)⟩,⟨⟨Z640,Z4528,Z640,Z640⟩,⟨(R u27 Z1401 27),Z5651,(R u27 Z1401 27),(R u27 Z1401 27)⟩,⟨Z2464,Z7139,Z2464,Z2464⟩,Z3296⟩,⟨⟨(R u8 Z779 8),Z5021,(R u8 Z779 8),(R u8 Z779 8)⟩,⟨Z1640,(R Z5819 u56 56),Z1640,Z1640⟩,⟨Z2686,(R Z7464 u104 104),Z2686,Z2686⟩,Z3589⟩,⟨⟨Z1002,(R Z5156 u36 36),Z1002,Z1002⟩,⟨(R u37 Z1969 37),Z6480,(R u37 Z1969 37),(R u37 Z1969 37)⟩,⟨Z2894,(R (R Z7762 u34 34) u98 98),Z2894,Z2894⟩,Z3854⟩⟩,⟨⟨⟨(R Z352 u69 69),Z4340,(R Z352 u69 69),(R Z352 u69 69)⟩,⟨(R Z1223 u56 56),Z5462,(R Z1223 u56 56),(R Z1223 u56 56)⟩,⟨Z2379,Z7007,Z2379,Z2379⟩,Z3186⟩,⟨⟨(R u10 Z678 10),Z4592,(R u10 Z678 10),(R u10 Z678 10)⟩,⟨(R u85 Z1493 85),Z5692,(R u85 Z1493 85),(R u85 Z1493 85)⟩,⟨Z2554,(R Z7299 u104 104),Z2554,Z2554⟩,Z3312⟩,⟨⟨Z810,Z5066,Z810,Z810⟩,⟨(R u101 (R u65 Z1703 65) 101),(R Z5859 u56 56),(R u101 (R u65 Z1703 65) 101),(R u101 (R u65 Z1703 65) 101)⟩,⟨(R u101 Z2740 101),(R (R Z7525 u34 34) u98 98),(R u101 Z2740 101),(R u101 Z2740 101)⟩,Z3661⟩,⟨⟨(R u68 Z1032 68),Z5178,(R u68 Z1032 68),(R u68 Z1032 68)⟩,⟨(R u121 Z2093 121),(R (R Z6566 u34 34) u98 98),(R u121 Z2093 121),(R u121 Z2093 121)⟩,⟨(R u121 Z2934 121),Z7794,(R u121 Z2934 121),(R u121 Z2934 121)⟩,Z3922⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z4076,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u85 Z1070 85),Z5184,(R u85 Z1070 85),(R u85 Z1070 85)⟩,⟨(R u44 (R u10 Z2130 10) 44),Z6592,(R u44 (R u10 Z2130 10) 44),(R u44 (R u10 Z2130 10) 44)⟩,⟨(R u121 Z2943 121),(R Z7808 u104 104),(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨(R u8 Z362 8),(R Z4355 u56 56),(R u8 Z362 8),(R u8 Z362 8)⟩,⟨Z1234,(R Z5477 u56 56),Z1234,Z1234⟩,⟨Z2385,(R Z7013 u104 104),Z2385,Z2385⟩,Z3198⟩,⟨⟨(R u30 (R u10 Z683 10) 30),(R Z4607 u56 56),(R u30 (R u10 Z683 10) 30),(R u30 (R u10 Z683 10) 30)⟩,⟨(R u30 Z1504 30),(R Z5716 u36 36),(R u30 Z1504 30),(R u30 Z1504 30)⟩,⟨Z2568,Z7337,Z2568,Z2568⟩,Z3326⟩,⟨⟨Z822,Z5074,Z822,Z822⟩,⟨(R Z1787 u36 36),Z6029,(R Z1787 u36 36),(R Z1787 u36 36)⟩,⟨Z2771,(R Z7531 u104 104),Z2771,Z2771⟩,Z3689⟩⟩,⟨⟨⟨(R u1 Z41 1),Z4148,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1114,Z5293,Z1114,Z1114⟩,⟨Z2222,Z6900,Z2222,Z2222⟩,(R u121 Z2977 121)⟩,⟨⟨(R u10 Z478 10),Z4424,(R u10 Z478 10),(R u10 Z478 10)⟩,⟨(R u121 (R u91 Z1295 91) 121),Z5507,(R u121 (R u91 Z1295 91) 121),(R u121 (R u91 Z1295 91) 121)⟩,⟨Z2429,(R (R Z7072 u34 34) u98 98),Z2429,Z2429⟩,Z3247⟩,⟨⟨Z724,(R Z4660 u56 56),Z724,Z724⟩,⟨(R u30 Z1524 30),(R Z5763 u36 36),(R u30 Z1524 30),(R u30 Z1524 30)⟩,⟨Z2616,Z7399,Z2616,Z2616⟩,Z3418⟩,⟨⟨Z905,Z5099,Z905,Z905⟩,⟨(R u37 Z1888 37),(R (R Z6130 u34 34) u98 98),(R u37 Z1888 37),(R u37 Z1888 37)⟩,⟨Z2804,(R Z7664 u104 104),Z2804,Z2804⟩,Z3755⟩⟩,⟨⟨⟨(R u68 Z187 68),Z4228,(R u68 Z187 68),(R u68 Z187 68)⟩,⟨(R Z1169 u21 21),(R (R Z5378 u36 36) u56 56),(R Z1169 u21 21),(R Z1169 u21 21)⟩,⟨(R u37 Z2290 37),Z6942,(R u37 Z2290 37),(R u37 Z2290 37)⟩,Z3074⟩,⟨⟨(R u91 Z558 91),Z4484,(R u91 Z558 91),(R u91 Z558 91)⟩,⟨(R u91 Z1384 91),(R Z5612 u36 36),(R u91 Z1384 91),(R u91 Z1384 91)⟩,⟨Z2445,Z7115,Z2445,Z2445⟩,Z3277⟩,⟨⟨Z761,(R Z4719 u56 56),Z761,Z761⟩,⟨(R u91 Z1591 91),Z5793,(R u91 Z1591 91),(R u91 Z1591 91)⟩,⟨(R (R Z2668 u36 36) u56 56),(R (R Z7450 u34 34) u98 98),(R (R Z2668 u36 36) u56 56),(R (R Z2668 u36 36) u56 56)⟩,Z3510⟩,⟨⟨(R u27 Z945 27),Z5140,(R u27 Z945 27),(R u27 Z945 27)⟩,⟨(R u37 Z1914 37),Z6328,(R u37 Z1914 37),(R u37 Z1914 37)⟩,⟨Z2853,(R (R (R Z7745 u34 34) u98 98) u104 104),Z2853,Z2853⟩,Z3811⟩⟩,⟨⟨⟨(R (R Z298 u66 66) u69 69),Z4296,(R (R Z298 u66 66) u69 69),(R (R Z298 u66 66) u69 69)⟩,⟨Z1194,Z5431,Z1194,Z1194⟩,⟨Z2354,(R (R (R Z6993 u34 34) u98 98) u104 104),Z2354,Z2354⟩,(R u121 Z3142 121)⟩,⟨⟨Z660,Z4548,Z660,Z660⟩,⟨(R u91 Z1423 91),(R Z5676 u56 56),(R u91 Z1423 91),(R u91 Z1423 91)⟩,⟨(R (R Z2483 u104 104) u108 108),(R Z7146 u104 104),(R (R Z2483 u104 104) u108 108),(R (R Z2483 u104 104) u108 108)⟩,Z3301⟩,⟨⟨(R u8 Z788 8),Z5033,(R u8 Z788 8),(R u8 Z788 8)⟩,⟨Z1651,Z5841,Z1651,Z1651⟩,⟨Z2691,Z7475,Z2691,Z2691⟩,Z3613⟩,⟨⟨(R Z1014 u4 4),Z5163,(R Z1014 u4 4),(R Z1014 u4 4)⟩,⟨(R u37 Z1974 37),(R (R (R Z6539 u34 34) u98 98) u104 104),(R u37 Z1974 37),(R u37 Z1974 37)⟩,⟨(R Z2906 u104 104),(R Z7770 u104 104),(R Z2906 u104 104),(R Z2906 u104 104)⟩,Z3862⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z4092,(R u1 Z10 1),(R u1 Z10 1)⟩,⟨(R u85 (R Z1092 u69 69) 85),Z5190,(R u85 (R Z1092 u69 69) 85),(R u85 (R Z1092 u69 69) 85)⟩,⟨(R (R (R Z2167 u74 74) u98 98) u108 108),(R Z6616 u104 104),(R (R (R Z2167 u74 74) u98 98) u108 108),(R (R (R Z2167 u74 74) u98 98) u108 108)⟩,⟨(R u57 Z2947 57),(R Z7814 u104 104),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u8 Z369 8),Z4368,(R u8 Z369 8),(R u8 Z369 8)⟩,⟨Z1242,Z5487,Z1242,Z1242⟩,⟨Z2390,Z7023,Z2390,Z2390⟩,(R Z3207 u94 94)⟩,⟨⟨(R u30 (R u10 Z688 10) 30),Z4620,(R u30 (R u10 Z688 10) 30),(R u30 (R u10 Z688 10) 30)⟩,⟨(R u30 Z1508 30),Z5735,(R u30 Z1508 30),(R u30 Z1508 30)⟩,⟨Z2580,(R (R Z7357 u34 34) u98 98),Z2580,Z2580⟩,Z3373⟩,⟨⟨(R Z829 u72 72),Z5082,(R Z829 u72 72),(R Z829 u72 72)⟩,⟨Z1814,Z6046,Z1814,Z1814⟩,⟨(R Z2779 u56 56),(R Z7544 u104 104),(R Z2779 u56 56),(R Z2779 u56 56)⟩,Z3694⟩⟩,⟨⟨⟨(R u1 Z103 1),Z4164,(R u1 Z103 1),(R u1 Z103 1)⟩,⟨(R u85 Z1125 85),(R Z5309 u56 56),(R u85 Z1125 85),(R u85 Z1125 85)⟩,⟨(R u44 Z2229 44),Z6923,(R u44 Z2229 44),(R u44 Z2229 44)⟩,(R u121 Z2981 121)⟩,⟨⟨(R u10 Z484 10),Z4436,(R u10 Z484 10),(R u10 Z484 10)⟩,⟨(R (R Z1356 u74 74) u94 94),(R Z5545 u36 36),(R (R Z1356 u74 74) u94 94),(R (R Z1356 u74 74) u94 94)⟩,⟨Z2433,Z7077,Z2433,Z2433⟩,Z3259⟩,⟨⟨Z737,Z4676,Z737,Z737⟩,⟨(R u27 Z1554 27),(R Z5773 u36 36),(R u27 Z1554 27),(R u27 Z1554 27)⟩,⟨Z2630,(R (R Z7424 u34 34) u98 98),Z2630,Z2630⟩,Z3445⟩,⟨⟨Z911,Z5109,Z911,Z911⟩,⟨(R u101 Z1892 101),(R Z6140 u104 104),(R u101 Z1892 101),(R u101 Z1892 101)⟩,⟨Z2824,Z7678,Z2824,Z2824⟩,Z3763⟩⟩,⟨⟨⟨(R u68 (R Z191 u66 66) 68),Z4244,(R u68 (R Z191 u66 66) 68),(R u68 (R Z191 u66 66) 68)⟩,⟨(R u85 Z1177 85),Z5387,(R u85 Z1177 85),(R u85 Z1177 85)⟩,⟨(R u101 Z2310 101),(R (R Z6949 u34 34) u98 98),(R u101 Z2310 101),(R u101 Z2310 101)⟩,Z3100⟩,⟨⟨(R u44 (R u10 Z578 10) 44),(R Z4500 u56 56),(R u44 (R u10 Z578 10) 44),(R u44 (R u10 Z578 10) 44)⟩,⟨(R u91 Z1391 91),Z5633,(R u91 Z1391 91),(R u91 Z1391 91)⟩,⟨Z2449,(R (R Z7131 u34 34) u98 98),Z2449,Z2449⟩,(R Z3288 u56 56)⟩,⟨⟨Z770,Z4732,Z770,Z770⟩,⟨(R u91 Z1598 91),(R Z5803 u56 56),(R u91 Z1598 91),(R u91 Z1598 91)⟩,⟨Z2679,Z7455,Z2679,Z2679⟩,Z3536⟩,⟨⟨(R u91 Z973 91),Z5146,(R u91 Z973 91),(R u91 Z973 91)⟩,⟨(R u101 Z1941 101),(R (R Z6362 u34 34) u98 98),(R u101 Z1941 101),(R u101 Z1941 101)⟩,⟨Z2857,(R (R Z7755 u34 34) u98 98),Z2857,Z2857⟩,Z3817⟩⟩,⟨⟨⟨(R u8 Z310 8),Z4312,(R u8 Z310 8),(R u8 Z310 8)⟩,⟨(R u8 Z1204 8),Z5437,(R u8 Z1204 8),(R u8 Z1204 8)⟩,⟨Z2367,(R (R Z6998 u34 34) u98 98),Z2367,Z2367⟩,Z3155⟩,⟨⟨(R Z669 u69 69),(R Z4564 u36 36),(R Z669 u69 69),(R Z669 u69 69)⟩,⟨(R u91 Z1427 91),Z5680,(R u91 Z1427 91),(R u91 Z1427 91)⟩,⟨(R (R Z2487 u104 104) u108 108),(R Z7150 u104 104),(R (R Z2487 u104 104) u108 108),(R (R Z2487 u104 104) u108 108)⟩,Z3305⟩,⟨⟨(R u8 Z795 8),(R Z5047 u56 56),(R u8 Z795 8),(R u8 Z795 8)⟩,⟨(R Z1655 u94 94),(R Z5848 u56 56),(R Z1655 u94 94),(R Z1655 u94 94)⟩,⟨Z2698,Z7488,Z2698,Z2698⟩,Z3619⟩,⟨⟨(R u68 Z1021 68),Z5169,(R u68 Z1021 68),(R u68 Z1021 68)⟩,⟨(R u101 Z1998 101),(R (R Z6552 u34 34) u98 98),(R u101 Z1998 101),(R u101 Z1998 101)⟩,⟨(R Z2911 u104 104),(R Z7775 u104 104),(R Z2911 u104 104),(R Z2911 u104 104)⟩,Z3875⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4112,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u30 Z1106 30),Z5221,(R u30 Z1106 30),(R u30 Z1106 30)⟩,⟨(R u44 Z2172 44),Z6889,(R u44 Z2172 44),(R u44 Z2172 44)⟩,(R u57 Z2951 57)⟩,⟨⟨(R u10 (R u1 Z411 1) 10),Z4388,(R u10 (R u1 Z411 1) 10),(R u10 (R u1 Z411 1) 10)⟩,⟨(R Z1251 u72 72),Z5492,(R Z1251 u72 72),(R Z1251 u72 72)⟩,⟨Z2404,Z7028,Z2404,Z2404⟩,Z3211⟩,⟨⟨Z699,(R Z4636 u56 56),Z699,Z699⟩,⟨(R u30 Z1512 30),(R Z5747 u56 56),(R u30 Z1512 30),(R u30 Z1512 30)⟩,⟨(R Z2590 u98 98),(R Z7362 u104 104),(R Z2590 u98 98),(R Z2590 u98 98)⟩,Z3380⟩,⟨⟨(R u85 (R u65 Z868 65) 85),Z5086,(R u85 (R u65 Z868 65) 85),(R u85 (R u65 Z868 65) 85)⟩,⟨(R (R (R Z1865 u98 98) u104 104) u108 108),(R (R Z6064 u34 34) u98 98),(R (R (R Z1865 u98 98) u104 104) u108 108),(R (R (R Z1865 u98 98) u104 104) u108 108)⟩,⟨Z2792,(R (R Z7647 u34 34) u98 98),Z2792,Z2792⟩,Z3745⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),Z4188,(R u68 (R u65 Z117 65) 68),(R u68 (R u65 Z117 65) 68)⟩,⟨Z1133,Z5350,Z1133,Z1133⟩,⟨(R u44 Z2236 44),Z6928,(R u44 Z2236 44),(R u44 Z2236 44)⟩,(R u57 (R u27 Z3012 27) 57)⟩,⟨⟨(R u91 Z541 91),Z4452,(R u91 Z541 91),(R u91 Z541 91)⟩,⟨(R u27 Z1371 27),Z5591,(R u27 Z1371 27),(R u27 Z1371 27)⟩,⟨Z2437,(R (R Z7085 u34 34) u98 98),Z2437,Z2437⟩,Z3264⟩,⟨⟨Z752,Z4688,Z752,Z752⟩,⟨(R u27 Z1566 27),(R Z5782 u36 36),(R u27 Z1566 27),(R u27 Z1566 27)⟩,⟨Z2644,Z7429,Z2644,Z2644⟩,Z3463⟩,⟨⟨Z924,(R Z5117 u36 36),Z924,Z924⟩,⟨(R u101 Z1898 101),(R (R Z6256 u34 34) u98 98),(R u101 Z1898 101),(R u101 Z1898 101)⟩,⟨(R Z2831 u56 56),(R (R Z7736 u34 34) u98 98),(R Z2831 u56 56),(R Z2831 u56 56)⟩,Z3783⟩⟩,⟨⟨⟨(R u37 (R u1 Z212 1) 37),Z4264,(R u37 (R u1 Z212 1) 37),(R u37 (R u1 Z212 1) 37)⟩,⟨Z1182,Z5400,Z1182,Z1182⟩,⟨(R u101 Z2322 101),(R (R Z6972 u34 34) u98 98),(R u101 Z2322 101),(R u101 Z2322 101)⟩,Z3105⟩,⟨⟨Z618,(R Z4516 u36 36),Z618,Z618⟩,⟨(R u27 Z1397 27),Z5637,(R u27 Z1397 27),(R u27 Z1397 27)⟩,⟨(R u44 Z2453 44),(R (R Z7135 u34 34) u98 98),(R u44 Z2453 44),(R u44 Z2453 44)⟩,Z3293⟩,⟨⟨Z774,(R Z4998 u56 56),Z774,Z774⟩,⟨(R u30 Z1622 30),Z5816,(R u30 Z1622 30),(R u30 Z1622 30)⟩,⟨Z2683,Z7460,Z2683,Z2683⟩,Z3572⟩,⟨⟨Z985,(R (R Z5153 u36 36) u56 56),Z985,Z985⟩,⟨(R u37 Z1960 37),(R (R Z6456 u34 34) u98 98),(R u37 Z1960 37),(R u37 Z1960 37)⟩,⟨Z2889,(R (R Z7759 u34 34) u98 98),Z2889,Z2889⟩,Z3833⟩⟩,⟨⟨⟨(R (R Z348 u69 69) u72 72),Z4328,(R (R Z348 u69 69) u72 72),(R (R Z348 u69 69) u72 72)⟩,⟨(R u8 Z1213 8),Z5452,(R u8 Z1213 8),(R u8 Z1213 8)⟩,⟨Z2376,Z7003,Z2376,Z2376⟩,(R u30 Z3173 30)⟩,⟨⟨(R u30 Z674 30),(R Z4580 u36 36),(R u30 Z674 30),(R u30 Z674 30)⟩,⟨Z1447,(R Z5689 u56 56),Z1447,Z1447⟩,⟨(R u121 Z2529 121),Z7163,(R u121 Z2529 121),(R u121 Z2529 121)⟩,Z3309⟩,⟨⟨Z806,(R Z5063 u36 36),Z806,Z806⟩,⟨Z1659,Z5852,Z1659,Z1659⟩,⟨(R u101 Z2729 101),Z7509,(R u101 Z2729 101),(R u101 Z2729 101)⟩,Z3645⟩,⟨⟨Z1028,Z5175,Z1028,Z1028⟩,⟨(R u8 Z2020 8),(R (R Z6560 u34 34) u98 98),(R u8 Z2020 8),(R u8 Z2020 8)⟩,⟨(R u121 Z2931 121),Z7786,(R u121 Z2931 121),(R u121 Z2931 121)⟩,Z3885⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z4128,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u30 Z1110 30),Z5251,(R u30 Z1110 30),(R u30 Z1110 30)⟩,⟨(R Z2217 u108 108),Z6895,(R Z2217 u108 108),(R Z2217 u108 108)⟩,(R u121 Z2973 121)⟩,⟨⟨(R Z455 u74 74),(R Z4408 u56 56),(R Z455 u74 74),(R Z455 u74 74)⟩,⟨(R u57 (R u27 Z1267 27) 57),(R Z5503 u56 56),(R u57 (R u27 Z1267 27) 57),(R u57 (R u27 Z1267 27) 57)⟩,⟨Z2415,Z7059,Z2415,Z2415⟩,Z3234⟩,⟨⟨(R (R Z718 u74 74) u94 94),Z4652,(R (R Z718 u74 74) u94 94),(R (R Z718 u74 74) u94 94)⟩,⟨(R u30 Z1516 30),(R (R Z5757 u36 36) u56 56),(R u30 Z1516 30),(R u30 Z1516 30)⟩,⟨Z2594,(R Z7373 u104 104),Z2594,Z2594⟩,Z3412⟩,⟨⟨Z896,Z5094,Z896,Z896⟩,⟨(R u37 Z1879 37),Z6114,(R u37 Z1879 37),(R u37 Z1879 37)⟩,⟨Z2800,(R (R Z7651 u34 34) u98 98),Z2800,Z2800⟩,Z3750⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4212,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R Z1147 u94 94),Z5367,(R Z1147 u94 94),(R Z1147 u94 94)⟩,⟨(R u44 (R Z2248 u36 36) 44),Z6937,(R u44 (R Z2248 u36 36) 44),(R u44 (R Z2248 u36 36) 44)⟩,(R u121 (R u91 Z3040 91) 121)⟩,⟨⟨(R u91 Z550 91),Z4468,(R u91 Z550 91),(R u91 Z550 91)⟩,⟨(R u91 Z1380 91),Z5606,(R u91 Z1380 91),(R u91 Z1380 91)⟩,⟨(R u44 Z2441 44),(R Z7110 u104 104),(R u44 Z2441 44),(R u44 Z2441 44)⟩,Z3270⟩,⟨⟨Z757,Z4704,Z757,Z757⟩,⟨(R u91 Z1584 91),(R Z5787 u36 36),(R u91 Z1584 91),(R u91 Z1584 91)⟩,⟨Z2649,(R (R (R Z7445 u34 34) u98 98) u104 104),Z2649,Z2649⟩,Z3491⟩,⟨⟨(R Z933 u66 66),Z5132,(R Z933 u66 66),(R Z933 u66 66)⟩,⟨(R u37 Z1907 37),(R Z6317 u104 104),(R u37 Z1907 37),(R u37 Z1907 37)⟩,⟨Z2839,(R (R Z7740 u34 34) u98 98),Z2839,Z2839⟩,Z3795⟩⟩,⟨⟨⟨(R (R (R Z294 u66 66) u69 69) u72 72),Z4280,(R (R (R Z294 u66 66) u69 69) u72 72),(R (R (R Z294 u66 66) u69 69) u72 72)⟩,⟨(R u85 Z1188 85),(R Z5412 u56 56),(R u85 Z1188 85),(R u85 Z1188 85)⟩,⟨Z2348,Z6977,Z2348,Z2348⟩,(R u121 Z3132 121)⟩,⟨⟨Z642,Z4532,Z642,Z642⟩,⟨(R u27 Z1403 27),Z5656,(R u27 Z1403 27),(R u27 Z1403 27)⟩,⟨Z2465,Z7140,Z2465,Z2465⟩,Z3297⟩,⟨⟨(R u8 Z782 8),Z5022,(R u8 Z782 8),(R u8 Z782 8)⟩,⟨Z1641,Z5820,Z1641,Z1641⟩,⟨Z2687,(R Z7465 u104 104),Z2687,Z2687⟩,Z3601⟩,⟨⟨Z1004,Z5158,Z1004,Z1004⟩,⟨(R u37 Z1970 37),(R (R Z6534 u34 34) u98 98),(R u37 Z1970 37),(R u37 Z1970 37)⟩,⟨Z2896,(R (R Z7763 u34 34) u98 98),Z2896,Z2896⟩,Z3858⟩⟩,⟨⟨⟨(R u8 Z355 8),Z4341,(R u8 Z355 8),(R u8 Z355 8)⟩,⟨Z1228,Z5463,Z1228,Z1228⟩,⟨Z2380,Z7008,Z2380,Z2380⟩,Z3187⟩,⟨⟨(R u30 Z679 30),Z4596,(R u30 Z679 30),(R u30 Z679 30)⟩,⟨(R Z1496 u94 94),(R Z5702 u56 56),(R Z1496 u94 94),(R Z1496 u94 94)⟩,⟨(R Z2562 u34 34),Z7301,(R Z2562 u34 34),(R Z2562 u34 34)⟩,Z3313⟩,⟨⟨Z813,Z5067,Z813,Z813⟩,⟨(R u101 (R u65 Z1704 65) 101),(R Z5863 u56 56),(R u101 (R u65 Z1704 65) 101),(R u101 (R u65 Z1704 65) 101)⟩,⟨(R u101 (R u85 Z2742 85) 101),(R (R Z7526 u34 34) u98 98),(R u101 (R u85 Z2742 85) 101),(R u101 (R u85 Z2742 85) 101)⟩,Z3663⟩,⟨⟨Z1033,Z5180,Z1033,Z1033⟩,⟨(R u121 Z2102 121),(R Z6572 u104 104),(R u121 Z2102 121),(R u121 Z2102 121)⟩,⟨(R u121 Z2935 121),Z7795,(R u121 Z2935 121),(R u121 Z2935 121)⟩,Z4052⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z4080,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u85 Z1072 85),(R Z5187 u56 56),(R u85 Z1072 85),(R u85 Z1072 85)⟩,⟨(R u44 (R u10 Z2133 10) 44),(R Z6606 u104 104),(R u44 (R u10 Z2133 10) 44),(R u44 (R u10 Z2133 10) 44)⟩,⟨(R u121 Z2944 121),(R Z7809 u104 104),(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨(R u8 Z363 8),(R Z4356 u56 56),(R u8 Z363 8),(R u8 Z363 8)⟩,⟨Z1236,Z5478,Z1236,Z1236⟩,⟨Z2386,(R Z7014 u104 104),Z2386,Z2386⟩,Z3201⟩,⟨⟨(R u10 Z684 10),(R Z4608 u56 56),(R u10 Z684 10),(R u10 Z684 10)⟩,⟨(R u30 Z1505 30),(R Z5721 u56 56),(R u30 Z1505 30),(R u30 Z1505 30)⟩,⟨Z2571,Z7338,Z2571,Z2571⟩,Z3339⟩,⟨⟨(R Z825 u72 72),(R Z5078 u36 36),(R Z825 u72 72),(R Z825 u72 72)⟩,⟨(R Z1788 u36 36),Z6030,(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨(R Z2775 u56 56),Z7536,(R Z2775 u56 56),(R Z2775 u56 56)⟩,Z3690⟩⟩,⟨⟨⟨(R u10 (R u1 Z43 1) 10),(R Z4152 u36 36),(R u10 (R u1 Z43 1) 10),(R u10 (R u1 Z43 1) 10)⟩,⟨(R u30 Z1115 30),(R Z5294 u56 56),(R u30 Z1115 30),(R u30 Z1115 30)⟩,⟨(R u44 Z2224 44),Z6917,(R u44 Z2224 44),(R u44 Z2224 44)⟩,(R u121 Z2978 121)⟩,⟨⟨(R u10 Z480 10),Z4428,(R u10 Z480 10),(R u10 Z480 10)⟩,⟨(R u121 (R u91 Z1296 91) 121),Z5508,(R u121 (R u91 Z1296 91) 121),(R u121 (R u91 Z1296 91) 121)⟩,⟨Z2430,Z7073,Z2430,Z2430⟩,Z3251⟩,⟨⟨Z726,Z4664,Z726,Z726⟩,⟨(R u30 Z1525 30),(R (R Z5764 u36 36) u56 56),(R u30 Z1525 30),(R u30 Z1525 30)⟩,⟨Z2618,(R (R Z7401 u34 34) u98 98),Z2618,Z2618⟩,Z3420⟩,⟨⟨Z908,Z5103,Z908,Z908⟩,⟨(R u101 Z1889 101),(R (R Z6131 u34 34) u98 98),(R u101 Z1889 101),(R u101 Z1889 101)⟩,⟨Z2805,(R Z7665 u104 104),Z2805,Z2805⟩,Z3756⟩⟩,⟨⟨⟨(R (R u68 (R Z188 u66 66) 68) u72 72),Z4232,(R (R u68 (R Z188 u66 66) 68) u72 72),(R (R u68 (R Z188 u66 66) 68) u72 72)⟩,⟨(R Z1170 u21 21),(R Z5381 u36 36),(R Z1170 u21 21),(R Z1170 u21 21)⟩,⟨(R u37 Z2291 37),Z6944,(R u37 Z2291 37),(R u37 Z2291 37)⟩,Z3089⟩,⟨⟨Z560,Z4488,Z560,Z560⟩,⟨(R u91 Z1387 91),(R (R Z5613 u36 36) u56 56),(R u91 Z1387 91),(R u91 Z1387 91)⟩,⟨(R u44 Z2446 44),Z7116,(R u44 Z2446 44),(R u44 Z2446 44)⟩,Z3280⟩,⟨⟨Z764,(R Z4720 u56 56),Z764,Z764⟩,⟨(R u91 Z1592 91),(R Z5798 u56 56),(R u91 Z1592 91),(R u91 Z1592 91)⟩,⟨(R (R Z2670 u36 36) u56 56),(R (R Z7451 u34 34) u98 98),(R (R Z2670 u36 36) u56 56),(R (R Z2670 u36 36) u56 56)⟩,Z3512⟩,⟨⟨(R u27 Z954 27),Z5143,(R u27 Z954 27),(R u27 Z954 27)⟩,⟨(R u37 Z1915 37),Z6336,(R u37 Z1915 37),(R u37 Z1915 37)⟩,⟨Z2854,(R (R (R Z7746 u34 34) u98 98) u104 104),Z2854,Z2854⟩,Z3813⟩⟩,⟨⟨⟨Z300,(R Z4300 u56 56),Z300,Z300⟩,⟨Z1199,Z5432,Z1199,Z1199⟩,⟨Z2355,(R (R Z6995 u34 34) u98 98),Z2355,Z2355⟩,(R u121 Z3143 121)⟩,⟨⟨(R Z665 u69 69),Z4552,(R Z665 u69 69),(R Z665 u69 69)⟩,⟨(R u91 Z1424 91),Z5677,(R u91 Z1424 91),(R u91 Z1424 91)⟩,⟨(R Z2484 u108 108),(R Z7147 u104 104),(R Z2484 u108 108),(R Z2484 u108 108)⟩,Z3302⟩,⟨⟨(R u8 Z791 8),Z5037,(R u8 Z791 8),(R u8 Z791 8)⟩,⟨Z1652,(R Z5843 u56 56),Z1652,Z1652⟩,⟨Z2692,Z7478,Z2692,Z2692⟩,Z3614⟩,⟨⟨(R Z1015 u4 4),Z5164,(R Z1015 u4 4),(R Z1015 u4 4)⟩,⟨(R u101 Z1995 101),(R (R (R Z6540 u34 34) u98 98) u104 104),(R u101 Z1995 101),(R u101 Z1995 101)⟩,⟨(R Z2908 u104 104),(R Z7771 u104 104),(R Z2908 u104 104),(R Z2908 u104 104)⟩,Z3864⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z4096,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨(R u85 (R Z1093 u69 69) 85),Z5191,(R u85 (R Z1093 u69 69) 85),(R u85 (R Z1093 u69 69) 85)⟩,⟨(R (R Z2168 u74 74) u98 98),(R Z6618 u104 104),(R (R Z2168 u74 74) u98 98),(R (R Z2168 u74 74) u98 98)⟩,⟨(R u57 Z2948 57),(R Z7815 u104 104),(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨(R u8 Z373 8),Z4372,(R u8 Z373 8),(R u8 Z373 8)⟩,⟨Z1245,Z5488,Z1245,Z1245⟩,⟨Z2392,Z7025,Z2392,Z2392⟩,(R Z3208 u94 94)⟩,⟨⟨(R u10 Z689 10),Z4624,(R u10 Z689 10),(R u10 Z689 10)⟩,⟨(R u30 Z1509 30),Z5736,(R u30 Z1509 30),(R u30 Z1509 30)⟩,⟨Z2582,(R (R Z7359 u34 34) u98 98),Z2582,Z2582⟩,Z3375⟩,⟨⟨Z830,Z5083,Z830,Z830⟩,⟨Z1815,Z6054,Z1815,Z1815⟩,⟨Z2781,(R (R Z7643 u34 34) u98 98),Z2781,Z2781⟩,Z3727⟩⟩,⟨⟨⟨(R u1 Z104 1),(R Z4176 u56 56),(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R u85 Z1127 85),Z5310,(R u85 Z1127 85),(R u85 Z1127 85)⟩,⟨(R u44 Z2230 44),(R Z6924 u104 104),(R u44 Z2230 44),(R u44 Z2230 44)⟩,(R u121 Z2982 121)⟩,⟨⟨(R u10 Z485 10),Z4440,(R u10 Z485 10),(R u10 Z485 10)⟩,⟨(R Z1357 u74 74),(R Z5550 u36 36),(R Z1357 u74 74),(R Z1357 u74 74)⟩,⟨Z2434,Z7078,Z2434,Z2434⟩,Z3260⟩,⟨⟨Z739,(R Z4679 u56 56),Z739,Z739⟩,⟨(R u27 Z1558 27),(R (R Z5775 u36 36) u56 56),(R u27 Z1558 27),(R u27 Z1558 27)⟩,⟨Z2639,Z7425,Z2639,Z2639⟩,Z3446⟩,⟨⟨Z914,(R Z5111 u56 56),Z914,Z914⟩,⟨(R u101 Z1894 101),Z6146,(R u101 Z1894 101),(R u101 Z1894 101)⟩,⟨(R Z2827 u56 56),Z7680,(R Z2827 u56 56),(R Z2827 u56 56)⟩,Z3775⟩⟩,⟨⟨⟨(R (R u68 (R Z193 u66 66) 68) u72 72),Z4248,(R (R u68 (R Z193 u66 66) 68) u72 72),(R (R u68 (R Z193 u66 66) 68) u72 72)⟩,⟨(R u85 Z1178 85),Z5388,(R u85 Z1178 85),(R u85 Z1178 85)⟩,⟨(R u101 Z2311 101),(R Z6951 u104 104),(R u101 Z2311 101),(R u101 Z2311 101)⟩,(R Z3101 u108 108)⟩,⟨⟨(R u68 Z596 68),Z4504,(R u68 Z596 68),(R u68 Z596 68)⟩,⟨(R u91 Z1392 91),(R Z5634 u56 56),(R u91 Z1392 91),(R u91 Z1392 91)⟩,⟨Z2450,(R (R Z7132 u34 34) u98 98),Z2450,Z2450⟩,(R Z3289 u56 56)⟩,⟨⟨Z771,Z4912,Z771,Z771⟩,⟨Z1606,Z5805,Z1606,Z1606⟩,⟨Z2680,Z7456,Z2680,Z2680⟩,Z3539⟩,⟨⟨(R u91 Z977 91),(R Z5148 u36 36),(R u91 Z977 91),(R u91 Z977 91)⟩,⟨(R (R Z1957 u98 98) u104 104),(R (R Z6364 u34 34) u98 98),(R (R Z1957 u98 98) u104 104),(R (R Z1957 u98 98) u104 104)⟩,⟨Z2858,(R (R Z7756 u34 34) u98 98),Z2858,Z2858⟩,Z3823⟩⟩,⟨⟨⟨Z326,Z4316,Z326,Z326⟩,⟨Z1206,Z5441,Z1206,Z1206⟩,⟨Z2368,(R (R Z6999 u34 34) u98 98),Z2368,Z2368⟩,Z3158⟩,⟨⟨(R Z670 u69 69),(R Z4568 u36 36),(R Z670 u69 69),(R Z670 u69 69)⟩,⟨(R u91 Z1428 91),Z5684,(R u91 Z1428 91),(R u91 Z1428 91)⟩,⟨(R u57 Z2490 57),(R Z7151 u104 104),(R u57 Z2490 57),(R u57 Z2490 57)⟩,Z3306⟩,⟨⟨(R u8 Z797 8),(R Z5053 u56 56),(R u8 Z797 8),(R u8 Z797 8)⟩,⟨(R Z1656 u94 94),(R Z5849 u56 56),(R Z1656 u94 94),(R Z1656 u94 94)⟩,⟨Z2700,(R (R Z7502 u34 34) u98 98),Z2700,Z2700⟩,Z3620⟩,⟨⟨(R u68 Z1025 68),Z5171,(R u68 Z1025 68),(R u68 Z1025 68)⟩,⟨(R u101 Z1999 101),(R (R Z6554 u34 34) u98 98),(R u101 Z1999 101),(R u101 Z1999 101)⟩,⟨(R u57 Z2916 57),Z7782,(R u57 Z2916 57),(R u57 Z2916 57)⟩,Z3880⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4116,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1107,Z5233,Z1107,Z1107⟩,⟨(R u44 Z2175 44),(R (R Z6891 u34 34) u98 98),(R u44 Z2175 44),(R u44 Z2175 44)⟩,(R u57 Z2952 57)⟩,⟨⟨(R u10 (R u1 Z415 1) 10),Z4392,(R u10 (R u1 Z415 1) 10),(R u10 (R u1 Z415 1) 10)⟩,⟨(R Z1252 u72 72),Z5493,(R Z1252 u72 72),(R Z1252 u72 72)⟩,⟨Z2406,Z7029,Z2406,Z2406⟩,Z3213⟩,⟨⟨Z701,Z4640,Z701,Z701⟩,⟨(R u30 Z1513 30),(R Z5748 u56 56),(R u30 Z1513 30),(R u30 Z1513 30)⟩,⟨(R Z2591 u98 98),Z7365,(R Z2591 u98 98),(R Z2591 u98 98)⟩,Z3382⟩,⟨⟨(R u85 (R u65 Z875 65) 85),Z5088,(R u85 (R u65 Z875 65) 85),(R u85 (R u65 Z875 65) 85)⟩,⟨(R u37 Z1873 37),(R Z6070 u104 104),(R u37 Z1873 37),(R u37 Z1873 37)⟩,⟨Z2794,(R (R Z7648 u34 34) u98 98),Z2794,Z2794⟩,Z3746⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),Z4192,(R u68 (R u65 Z118 65) 68),(R u68 (R u65 Z118 65) 68)⟩,⟨Z1134,Z5354,Z1134,Z1134⟩,⟨(R u44 Z2239 44),Z6931,(R u44 Z2239 44),(R u44 Z2239 44)⟩,(R u57 (R u27 Z3014 27) 57)⟩,⟨⟨(R u91 Z544 91),(R Z4456 u56 56),(R u91 Z544 91),(R u91 Z544 91)⟩,⟨(R u27 Z1377 27),(R Z5594 u56 56),(R u27 Z1377 27),(R u27 Z1377 27)⟩,⟨Z2438,(R Z7087 u104 104),Z2438,Z2438⟩,Z3265⟩,⟨⟨Z753,Z4692,Z753,Z753⟩,⟨(R u27 Z1571 27),(R (R Z5783 u36 36) u56 56),(R u27 Z1571 27),(R u27 Z1571 27)⟩,⟨Z2645,Z7430,Z2645,Z2645⟩,Z3469⟩,⟨⟨Z927,Z5126,Z927,Z927⟩,⟨(R u101 Z1899 101),Z6304,(R u101 Z1899 101),(R u101 Z1899 101)⟩,⟨Z2833,(R (R Z7737 u34 34) u98 98),Z2833,Z2833⟩,Z3784⟩⟩,⟨⟨⟨Z247,Z4268,Z247,Z247⟩,⟨Z1183,Z5401,Z1183,Z1183⟩,⟨Z2329,Z6973,Z2329,Z2329⟩,(R u57 Z3106 57)⟩,⟨⟨Z621,Z4520,Z621,Z621⟩,⟨(R u27 Z1398 27),(R Z5648 u56 56),(R u27 Z1398 27),(R u27 Z1398 27)⟩,⟨Z2455,(R (R Z7136 u34 34) u98 98),Z2455,Z2455⟩,Z3294⟩,⟨⟨Z775,(R Z5008 u56 56),Z775,Z775⟩,⟨Z1626,Z5817,Z1626,Z1626⟩,⟨Z2684,(R Z7462 u104 104),Z2684,Z2684⟩,Z3575⟩,⟨⟨Z989,(R Z5154 u36 36),Z989,Z989⟩,⟨(R u37 Z1961 37),(R Z6462 u104 104),(R u37 Z1961 37),(R u37 Z1961 37)⟩,⟨Z2890,(R (R Z7760 u34 34) u98 98),Z2890,Z2890⟩,Z3835⟩⟩,⟨⟨⟨(R (R Z349 u69 69) u72 72),(R Z4332 u36 36),(R (R Z349 u69 69) u72 72),(R (R Z349 u69 69) u72 72)⟩,⟨(R u8 Z1215 8),(R Z5460 u56 56),(R u8 Z1215 8),(R u8 Z1215 8)⟩,⟨Z2377,Z7004,Z2377,Z2377⟩,(R u30 Z3174 30)⟩,⟨⟨(R u10 Z676 10),(R Z4584 u36 36),(R u10 Z676 10),(R u10 Z676 10)⟩,⟨(R Z1473 u21 21),Z5690,(R Z1473 u21 21),(R Z1473 u21 21)⟩,⟨Z2541,(R (R Z7297 u34 34) u98 98),Z2541,Z2541⟩,Z3310⟩,⟨⟨Z807,Z5064,Z807,Z807⟩,⟨(R u37 (R u1 Z1672 1) 37),(R Z5853 u56 56),(R u37 (R u1 Z1672 1) 37),(R u37 (R u1 Z1672 1) 37)⟩,⟨(R u101 (R u85 Z2736 85) 101),(R (R Z7522 u34 34) u98 98),(R u101 (R u85 Z2736 85) 101),(R u101 (R u85 Z2736 85) 101)⟩,Z3647⟩,⟨⟨(R u68 Z1029 68),Z5176,(R u68 Z1029 68),(R u68 Z1029 68)⟩,⟨(R (R Z2032 u36 36) u56 56),(R (R Z6562 u34 34) u98 98),(R (R Z2032 u36 36) u56 56),(R (R Z2032 u36 36) u56 56)⟩,⟨(R u121 Z2932 121),Z7788,(R u121 Z2932 121),(R u121 Z2932 121)⟩,Z3888⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z4136,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z1111,(R Z5276 u36 36),Z1111,Z1111⟩,⟨(R Z2219 u108 108),Z6896,(R Z2219 u108 108),(R Z2219 u108 108)⟩,(R u121 Z2974 121)⟩,⟨⟨(R u10 Z471 10),Z4412,(R u10 Z471 10),(R u10 Z471 10)⟩,⟨(R u57 (R u27 Z1270 27) 57),(R Z5504 u56 56),(R u57 (R u27 Z1270 27) 57),(R u57 (R u27 Z1270 27) 57)⟩,⟨Z2418,(R Z7060 u104 104),Z2418,Z2418⟩,Z3239⟩,⟨⟨(R (R Z720 u74 74) u94 94),Z4656,(R (R Z720 u74 74) u94 94),(R (R Z720 u74 74) u94 94)⟩,⟨(R u30 Z1518 30),(R Z5758 u36 36),(R u30 Z1518 30),(R u30 Z1518 30)⟩,⟨Z2600,(R Z7374 u104 104),Z2600,Z2600⟩,Z3413⟩,⟨⟨Z898,Z5095,Z898,Z898⟩,⟨(R u37 Z1880 37),Z6121,(R u37 Z1880 37),(R u37 Z1880 37)⟩,⟨Z2801,(R Z7652 u104 104),Z2801,Z2801⟩,Z3752⟩⟩,⟨⟨⟨(R u65 Z129 65),(R Z4216 u36 36),(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z1148,Z5368,Z1148,Z1148⟩,⟨(R u44 (R Z2249 u36 36) 44),(R Z6938 u104 104),(R u44 (R Z2249 u36 36) 44),(R u44 (R Z2249 u36 36) 44)⟩,(R u121 (R u91 Z3041 91) 121)⟩,⟨⟨(R u91 Z554 91),Z4472,(R u91 Z554 91),(R u91 Z554 91)⟩,⟨(R u91 Z1381 91),(R Z5608 u36 36),(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨(R u44 Z2442 44),Z7112,(R u44 Z2442 44),(R u44 Z2442 44)⟩,Z3271⟩,⟨⟨Z758,Z4708,Z758,Z758⟩,⟨(R u91 Z1585 91),(R Z5788 u36 36),(R u91 Z1585 91),(R u91 Z1585 91)⟩,⟨Z2651,(R (R Z7447 u34 34) u98 98),Z2651,Z2651⟩,Z3495⟩,⟨⟨(R Z934 u66 66),(R Z5134 u56 56),(R Z934 u66 66),(R Z934 u66 66)⟩,⟨(R u37 Z1908 37),(R Z6318 u104 104),(R u37 Z1908 37),(R u37 Z1908 37)⟩,⟨Z2841,(R (R (R Z7742 u34 34) u98 98) u104 104),Z2841,Z2841⟩,Z3799⟩⟩,⟨⟨⟨(R (R (R Z295 u66 66) u69 69) u72 72),Z4284,(R (R (R Z295 u66 66) u69 69) u72 72),(R (R (R Z295 u66 66) u69 69) u72 72)⟩,⟨(R u85 Z1189 85),(R Z5413 u56 56),(R u85 Z1189 85),(R u85 Z1189 85)⟩,⟨Z2350,Z6979,Z2350,Z2350⟩,(R u121 Z3136 121)⟩,⟨⟨Z643,Z4536,Z643,Z643⟩,⟨(R u27 Z1404 27),(R Z5659 u56 56),(R u27 Z1404 27),(R u27 Z1404 27)⟩,⟨Z2471,Z7142,Z2471,Z2471⟩,Z3298⟩,⟨⟨Z783,Z5023,Z783,Z783⟩,⟨Z1642,(R Z5824 u56 56),Z1642,Z1642⟩,⟨Z2688,(R Z7466 u104 104),Z2688,Z2688⟩,Z3602⟩,⟨⟨Z1011,Z5159,Z1011,Z1011⟩,⟨(R u37 Z1971 37),(R (R Z6536 u34 34) u98 98),(R u37 Z1971 37),(R u37 Z1971 37)⟩,⟨Z2898,(R (R Z7764 u34 34) u98 98),Z2898,Z2898⟩,Z3859⟩⟩,⟨⟨⟨(R u8 Z356 8),Z4344,(R u8 Z356 8),(R u8 Z356 8)⟩,⟨Z1229,(R Z5467 u36 36),Z1229,Z1229⟩,⟨Z2381,(R Z7010 u104 104),Z2381,Z2381⟩,Z3192⟩,⟨⟨Z680,Z4600,Z680,Z680⟩,⟨(R u30 Z1501 30),(R Z5704 u56 56),(R u30 Z1501 30),(R u30 Z1501 30)⟩,⟨Z2563,Z7303,Z2563,Z2563⟩,Z3314⟩,⟨⟨Z815,(R Z5069 u56 56),Z815,Z815⟩,⟨Z1765,(R Z5869 u56 56),Z1765,Z1765⟩,⟨(R u101 (R u85 Z2745 85) 101),(R (R Z7527 u34 34) u98 98),(R u101 (R u85 Z2745 85) 101),(R u101 (R u85 Z2745 85) 101)⟩,Z3666⟩,⟨⟨(R u68 Z1034 68),Z5181,(R u68 Z1034 68),(R u68 Z1034 68)⟩,⟨(R u121 Z2106 121),Z6578,(R u121 Z2106 121),(R u121 Z2106 121)⟩,⟨(R u121 Z2939 121),(R Z7803 u104 104),(R u121 Z2939 121),(R u121 Z2939 121)⟩,Z4060⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),(R Z4084 u36 36),(R u1 Z8 1),(R u1 Z8 1)⟩,⟨(R u85 (R Z1089 u69 69) 85),(R Z5188 u56 56),(R u85 (R Z1089 u69 69) 85),(R u85 (R Z1089 u69 69) 85)⟩,⟨(R (R Z2164 u98 98) u108 108),(R Z6612 u104 104),(R (R Z2164 u98 98) u108 108),(R (R Z2164 u98 98) u108 108)⟩,⟨(R u121 Z2945 121),(R Z7810 u104 104),(R u121 Z2945 121),(R u121 Z2945 121)⟩⟩,⟨⟨(R u8 Z367 8),Z4360,(R u8 Z367 8),(R u8 Z367 8)⟩,⟨Z1238,Z5479,Z1238,Z1238⟩,⟨Z2388,(R Z7015 u104 104),Z2388,Z2388⟩,Z3205⟩,⟨⟨(R u30 Z685 30),Z4612,(R u30 Z685 30),(R u30 Z685 30)⟩,⟨(R u30 Z1506 30),Z5730,(R u30 Z1506 30),(R u30 Z1506 30)⟩,⟨Z2574,(R (R (R Z7354 u34 34) u98 98) u104 104),Z2574,Z2574⟩,Z3341⟩,⟨⟨(R Z827 u72 72),Z5079,(R Z827 u72 72),(R Z827 u72 72)⟩,⟨Z1799,Z6032,Z1799,Z1799⟩,⟨(R Z2776 u56 56),(R Z7541 u104 104),(R Z2776 u56 56),(R Z2776 u56 56)⟩,Z3691⟩⟩,⟨⟨⟨Z88,Z4156,Z88,Z88⟩,⟨(R u85 Z1122 85),(R Z5303 u56 56),(R u85 Z1122 85),(R u85 Z1122 85)⟩,⟨(R u44 Z2226 44),Z6920,(R u44 Z2226 44),(R u44 Z2226 44)⟩,(R u121 Z2979 121)⟩,⟨⟨(R u10 Z481 10),(R Z4431 u36 36),(R u10 Z481 10),(R u10 Z481 10)⟩,⟨(R u30 (R u10 Z1324 10) 30),Z5525,(R u30 (R u10 Z1324 10) 30),(R u30 (R u10 Z1324 10) 30)⟩,⟨Z2431,(R Z7074 u104 104),Z2431,Z2431⟩,Z3257⟩,⟨⟨Z728,Z4668,Z728,Z728⟩,⟨(R u30 Z1526 30),(R Z5767 u36 36),(R u30 Z1526 30),(R u30 Z1526 30)⟩,⟨Z2626,(R Z7403 u104 104),Z2626,Z2626⟩,Z3441⟩,⟨⟨Z909,Z5106,Z909,Z909⟩,⟨(R u101 Z1890 101),(R (R Z6132 u34 34) u98 98),(R u101 Z1890 101),(R u101 Z1890 101)⟩,⟨Z2806,Z7673,Z2806,Z2806⟩,Z3757⟩⟩,⟨⟨⟨(R (R u68 (R Z189 u66 66) 68) u72 72),Z4236,(R (R u68 (R Z189 u66 66) 68) u72 72),(R (R u68 (R Z189 u66 66) 68) u72 72)⟩,⟨(R u85 Z1175 85),Z5382,(R u85 Z1175 85),(R u85 Z1175 85)⟩,⟨(R u101 Z2304 101),Z6945,(R u101 Z2304 101),(R u101 Z2304 101)⟩,Z3096⟩,⟨⟨Z565,Z4492,Z565,Z565⟩,⟨(R u91 Z1388 91),(R Z5616 u36 36),(R u91 Z1388 91),(R u91 Z1388 91)⟩,⟨(R u44 Z2447 44),(R (R Z7128 u34 34) u98 98),(R u44 Z2447 44),(R u44 Z2447 44)⟩,Z3283⟩,⟨⟨Z765,Z4724,Z765,Z765⟩,⟨(R u91 Z1596 91),Z5799,(R u91 Z1596 91),(R u91 Z1596 91)⟩,⟨Z2676,(R (R Z7452 u34 34) u98 98),Z2676,Z2676⟩,Z3514⟩,⟨⟨(R u91 Z967 91),(R Z5144 u56 56),(R u91 Z967 91),(R u91 Z967 91)⟩,⟨(R u101 Z1939 101),Z6353,(R u101 Z1939 101),(R u101 Z1939 101)⟩,⟨Z2855,(R (R (R Z7747 u34 34) u98 98) u104 104),Z2855,Z2855⟩,Z3814⟩⟩,⟨⟨⟨(R u8 Z308 8),Z4304,(R u8 Z308 8),(R u8 Z308 8)⟩,⟨Z1201,(R Z5433 u36 36),Z1201,Z1201⟩,⟨Z2356,(R (R Z6996 u34 34) u98 98),Z2356,Z2356⟩,(R u121 Z3144 121)⟩,⟨⟨(R Z666 u69 69),(R Z4556 u36 36),(R Z666 u69 69),(R Z666 u69 69)⟩,⟨(R u91 Z1425 91),Z5678,(R u91 Z1425 91),(R u91 Z1425 91)⟩,⟨(R Z2485 u104 104),(R Z7148 u104 104),(R Z2485 u104 104),(R Z2485 u104 104)⟩,Z3303⟩,⟨⟨(R u8 Z792 8),(R Z5038 u56 56),(R u8 Z792 8),(R u8 Z792 8)⟩,⟨(R Z1653 u94 94),Z5845,(R Z1653 u94 94),(R Z1653 u94 94)⟩,⟨Z2693,Z7481,Z2693,Z2693⟩,Z3616⟩,⟨⟨Z1016,Z5165,Z1016,Z1016⟩,⟨(R u101 Z1996 101),(R (R Z6546 u34 34) u98 98),(R u101 Z1996 101),(R u101 Z1996 101)⟩,⟨(R Z2909 u104 104),(R Z7773 u104 104),(R Z2909 u104 104),(R Z2909 u104 104)⟩,Z3866⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z4104,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u85 (R Z1094 u69 69) 85),Z5214,(R u85 (R Z1094 u69 69) 85),(R u85 (R Z1094 u69 69) 85)⟩,⟨(R (R (R Z2169 u74 74) u98 98) u108 108),(R Z6626 u104 104),(R (R (R Z2169 u74 74) u98 98) u108 108),(R (R (R Z2169 u74 74) u98 98) u108 108)⟩,⟨(R u57 Z2949 57),(R Z7817 u104 104),(R u57 Z2949 57),(R u57 Z2949 57)⟩⟩,⟨⟨(R u8 (R Z374 u4 4) 8),Z4380,(R u8 (R Z374 u4 4) 8),(R u8 (R Z374 u4 4) 8)⟩,⟨(R Z1248 u72 72),Z5489,(R Z1248 u72 72),(R Z1248 u72 72)⟩,⟨Z2401,Z7026,Z2401,Z2401⟩,(R Z3209 u94 94)⟩,⟨⟨(R u30 (R u10 Z690 10) 30),Z4628,(R u30 (R u10 Z690 10) 30),(R u30 (R u10 Z690 10) 30)⟩,⟨(R u30 Z1510 30),Z5737,(R u30 Z1510 30),(R u30 Z1510 30)⟩,⟨Z2585,(R (R Z7360 u34 34) u98 98),Z2585,Z2585⟩,Z3376⟩,⟨⟨(R u65 Z859 65),(R Z5084 u56 56),(R u65 Z859 65),(R u65 Z859 65)⟩,⟨Z1817,Z6056,Z1817,Z1817⟩,⟨Z2790,(R (R (R Z7644 u34 34) u98 98) u104 104),Z2790,Z2790⟩,Z3742⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),Z4180,(R u68 (R u65 Z115 65) 68),(R u68 (R u65 Z115 65) 68)⟩,⟨(R u85 Z1128 85),Z5340,(R u85 Z1128 85),(R u85 Z1128 85)⟩,⟨(R u44 Z2233 44),Z6926,(R u44 Z2233 44),(R u44 Z2233 44)⟩,Z2998⟩,⟨⟨(R u27 Z518 27),Z4444,(R u27 Z518 27),(R u27 Z518 27)⟩,⟨(R (R Z1358 u74 74) u94 94),(R Z5582 u56 56),(R (R Z1358 u74 74) u94 94),(R (R Z1358 u74 74) u94 94)⟩,⟨Z2435,Z7080,Z2435,Z2435⟩,Z3262⟩,⟨⟨Z748,(R Z4680 u56 56),Z748,Z748⟩,⟨(R u27 Z1560 27),(R Z5776 u36 36),(R u27 Z1560 27),(R u27 Z1560 27)⟩,⟨Z2641,(R Z7426 u104 104),Z2641,Z2641⟩,Z3447⟩,⟨⟨Z920,Z5112,Z920,Z920⟩,⟨(R u101 Z1895 101),Z6166,(R u101 Z1895 101),(R u101 Z1895 101)⟩,⟨(R Z2829 u56 56),(R (R (R Z7733 u34 34) u98 98) u104 104),(R Z2829 u56 56),(R Z2829 u56 56)⟩,Z3776⟩⟩,⟨⟨⟨(R u37 (R u1 Z201 1) 37),Z4256,(R u37 (R u1 Z201 1) 37),(R u37 (R u1 Z201 1) 37)⟩,⟨Z1180,Z5390,Z1180,Z1180⟩,⟨(R u101 Z2317 101),Z6956,(R u101 Z2317 101),(R u101 Z2317 101)⟩,(R Z3102 u108 108)⟩,⟨⟨(R u68 Z608 68),Z4508,(R u68 Z608 68),(R u68 Z608 68)⟩,⟨(R u91 Z1393 91),Z5635,(R u91 Z1393 91),(R u91 Z1393 91)⟩,⟨Z2451,(R (R Z7133 u34 34) u98 98),Z2451,Z2451⟩,Z3291⟩,⟨⟨Z772,(R Z4917 u56 56),Z772,Z772⟩,⟨(R u30 Z1620 30),(R Z5812 u56 56),(R u30 Z1620 30),(R u30 Z1620 30)⟩,⟨Z2681,Z7458,Z2681,Z2681⟩,Z3545⟩,⟨⟨(R u91 Z979 91),(R Z5150 u36 36),(R u91 Z979 91),(R u91 Z979 91)⟩,⟨Z1958,(R Z6370 u104 104),Z1958,Z1958⟩,⟨Z2886,(R (R Z7757 u34 34) u98 98),Z2886,Z2886⟩,Z3824⟩⟩,⟨⟨⟨Z343,Z4320,Z343,Z343⟩,⟨(R u8 Z1207 8),Z5443,(R u8 Z1207 8),(R u8 Z1207 8)⟩,⟨Z2371,(R (R Z7000 u34 34) u98 98),Z2371,Z2371⟩,(R u30 Z3167 30)⟩,⟨⟨Z671,(R Z4572 u36 36),Z671,Z671⟩,⟨(R u91 Z1429 91),Z5687,(R u91 Z1429 91),(R u91 Z1429 91)⟩,⟨(R u121 Z2516 121),Z7158,(R u121 Z2516 121),(R u121 Z2516 121)⟩,Z3307⟩,⟨⟨Z800,Z5057,Z800,Z800⟩,⟨Z1657,Z5850,Z1657,Z1657⟩,⟨(R u37 Z2703 37),Z7503,(R u37 Z2703 37),(R u37 Z2703 37)⟩,Z3642⟩,⟨⟨Z1026,Z5172,Z1026,Z1026⟩,⟨(R u101 Z2000 101),(R (R Z6556 u34 34) u98 98),(R u101 Z2000 101),(R u101 Z2000 101)⟩,⟨(R u57 Z2929 57),Z7784,(R u57 Z2929 57),(R u57 Z2929 57)⟩,Z3881⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4120,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1108,Z5240,Z1108,Z1108⟩,⟨Z2207,Z6892,Z2207,Z2207⟩,(R u57 Z2953 57)⟩,⟨⟨(R u65 Z443 65),Z4396,(R u65 Z443 65),(R u65 Z443 65)⟩,⟨(R Z1253 u72 72),(R Z5495 u56 56),(R Z1253 u72 72),(R Z1253 u72 72)⟩,⟨Z2407,Z7030,Z2407,Z2407⟩,Z3219⟩,⟨⟨Z706,Z4644,Z706,Z706⟩,⟨(R u30 Z1514 30),(R Z5749 u56 56),(R u30 Z1514 30),(R u30 Z1514 30)⟩,⟨(R Z2592 u98 98),(R Z7371 u104 104),(R Z2592 u98 98),(R Z2592 u98 98)⟩,Z3395⟩,⟨⟨Z883,Z5089,Z883,Z883⟩,⟨(R u37 Z1875 37),(R Z6072 u104 104),(R u37 Z1875 37),(R u37 Z1875 37)⟩,⟨Z2795,(R (R Z7649 u34 34) u98 98),Z2795,Z2795⟩,Z3747⟩⟩,⟨⟨⟨(R u65 Z125 65),Z4200,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z1137,Z5356,Z1137,Z1137⟩,⟨(R u44 Z2242 44),Z6934,(R u44 Z2242 44),(R u44 Z2242 44)⟩,(R u121 (R u91 Z3029 91) 121)⟩,⟨⟨(R u91 Z546 91),Z4460,(R u91 Z546 91),(R u91 Z546 91)⟩,⟨(R u91 Z1378 91),Z5601,(R u91 Z1378 91),(R u91 Z1378 91)⟩,⟨Z2439,(R (R Z7108 u34 34) u98 98),Z2439,Z2439⟩,Z3267⟩,⟨⟨Z754,(R Z4696 u56 56),Z754,Z754⟩,⟨(R u27 Z1572 27),(R (R Z5784 u36 36) u56 56),(R u27 Z1572 27),(R u27 Z1572 27)⟩,⟨Z2646,Z7432,Z2646,Z2646⟩,Z3470⟩,⟨⟨(R Z930 u66 66),Z5129,(R Z930 u66 66),(R Z930 u66 66)⟩,⟨(R u101 Z1901 101),(R (R Z6310 u34 34) u98 98),(R u101 Z1901 101),(R u101 Z1901 101)⟩,⟨Z2836,(R (R Z7738 u34 34) u98 98),Z2836,Z2836⟩,Z3787⟩⟩,⟨⟨⟨(R u8 Z261 8),Z4272,(R u8 Z261 8),(R u8 Z261 8)⟩,⟨Z1184,(R Z5404 u56 56),Z1184,Z1184⟩,⟨Z2341,(R Z6974 u104 104),Z2341,Z2341⟩,(R u57 Z3112 57)⟩,⟨⟨Z634,Z4524,Z634,Z634⟩,⟨(R u27 Z1399 27),(R Z5649 u56 56),(R u27 Z1399 27),(R u27 Z1399 27)⟩,⟨Z2459,(R Z7137 u104 104),Z2459,Z2459⟩,Z3295⟩,⟨⟨Z777,(R Z5020 u36 36),Z777,Z777⟩,⟨Z1631,Z5818,Z1631,Z1631⟩,⟨Z2685,(R Z7463 u104 104),Z2685,Z2685⟩,Z3577⟩,⟨⟨Z993,(R Z5155 u36 36),Z993,Z993⟩,⟨(R u37 Z1962 37),(R Z6464 u104 104),(R u37 Z1962 37),(R u37 Z1962 37)⟩,⟨Z2892,(R (R Z7761 u34 34) u98 98),Z2892,Z2892⟩,Z3841⟩⟩,⟨⟨⟨(R (R Z350 u69 69) u72 72),Z4336,(R (R Z350 u69 69) u72 72),(R (R Z350 u69 69) u72 72)⟩,⟨(R u8 Z1218 8),Z5461,(R u8 Z1218 8),(R u8 Z1218 8)⟩,⟨Z2378,Z7006,Z2378,Z2378⟩,(R u30 Z3178 30)⟩,⟨⟨(R u30 (R u10 Z677 10) 30),(R Z4588 u36 36),(R u30 (R u10 Z677 10) 30),(R u30 (R u10 Z677 10) 30)⟩,⟨(R u85 Z1487 85),Z5691,(R u85 Z1487 85),(R u85 Z1487 85)⟩,⟨Z2548,Z7298,Z2548,Z2548⟩,Z3311⟩,⟨⟨Z809,Z5065,Z809,Z809⟩,⟨(R u101 (R u65 Z1698 65) 101),(R Z5857 u56 56),(R u101 (R u65 Z1698 65) 101),(R u101 (R u65 Z1698 65) 101)⟩,⟨(R u101 Z2738 101),(R (R (R Z7523 u34 34) u98 98) u104 104),(R u101 Z2738 101),(R u101 Z2738 101)⟩,Z3649⟩,⟨⟨(R u68 Z1031 68),Z5177,(R u68 Z1031 68),(R u68 Z1031 68)⟩,⟨(R u57 Z2067 57),(R (R Z6564 u34 34) u98 98),(R u57 Z2067 57),(R u57 Z2067 57)⟩,⟨(R u121 Z2933 121),Z7789,(R u121 Z2933 121),(R u121 Z2933 121)⟩,Z3891⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u69 69),Z4140,(R (R (R u65 Z34 65) u66 66) u69 69),(R (R (R u65 Z34 65) u66 66) u69 69)⟩,⟨(R u30 Z1112 30),Z5278,(R u30 Z1112 30),(R u30 Z1112 30)⟩,⟨(R Z2220 u108 108),Z6898,(R Z2220 u108 108),(R Z2220 u108 108)⟩,(R u121 Z2975 121)⟩,⟨⟨(R u10 Z472 10),Z4416,(R u10 Z472 10),(R u10 Z472 10)⟩,⟨(R u121 (R u91 Z1284 91) 121),(R Z5505 u56 56),(R u121 (R u91 Z1284 91) 121),(R u121 (R u91 Z1284 91) 121)⟩,⟨Z2421,Z7062,Z2421,Z2421⟩,Z3240⟩,⟨⟨(R (R Z722 u74 74) u94 94),(R Z4657 u56 56),(R (R Z722 u74 74) u94 94),(R (R Z722 u74 74) u94 94)⟩,⟨(R u30 Z1519 30),(R Z5760 u36 36),(R u30 Z1519 30),(R u30 Z1519 30)⟩,⟨Z2606,(R Z7375 u104 104),Z2606,Z2606⟩,Z3415⟩,⟨⟨Z901,Z5096,Z901,Z901⟩,⟨(R u37 Z1881 37),Z6122,(R u37 Z1881 37),(R u37 Z1881 37)⟩,⟨Z2802,(R Z7662 u104 104),Z2802,Z2802⟩,Z3753⟩⟩,⟨⟨⟨(R u68 Z175 68),Z4220,(R u68 Z175 68),(R u68 Z175 68)⟩,⟨Z1155,Z5370,Z1155,Z1155⟩,⟨(R u37 Z2278 37),Z6940,(R u37 Z2278 37),(R u37 Z2278 37)⟩,Z3052⟩,⟨⟨(R u91 Z555 91),(R Z4476 u36 36),(R u91 Z555 91),(R u91 Z555 91)⟩,⟨(R u91 Z1382 91),(R Z5610 u36 36),(R u91 Z1382 91),(R u91 Z1382 91)⟩,⟨Z2443,Z7113,Z2443,Z2443⟩,Z3274⟩,⟨⟨Z759,(R Z4712 u56 56),Z759,Z759⟩,⟨(R u91 Z1586 91),Z5789,(R u91 Z1586 91),(R u91 Z1586 91)⟩,⟨Z2656,(R (R Z7448 u34 34) u98 98),Z2656,Z2656⟩,Z3508⟩,⟨⟨Z936,Z5135,Z936,Z936⟩,⟨(R u37 Z1909 37),(R Z6319 u104 104),(R u37 Z1909 37),(R u37 Z1909 37)⟩,⟨Z2847,(R (R (R Z7743 u34 34) u98 98) u104 104),Z2847,Z2847⟩,Z3800⟩⟩,⟨⟨⟨(R (R (R Z296 u66 66) u69 69) u72 72),Z4288,(R (R (R Z296 u66 66) u69 69) u72 72),(R (R (R Z296 u66 66) u69 69) u72 72)⟩,⟨(R u85 Z1190 85),(R Z5414 u56 56),(R u85 Z1190 85),(R u85 Z1190 85)⟩,⟨Z2351,Z6980,Z2351,Z2351⟩,(R u121 Z3137 121)⟩,⟨⟨Z647,(R Z4540 u56 56),Z647,Z647⟩,⟨(R u91 Z1421 91),(R Z5671 u36 36),(R u91 Z1421 91),(R u91 Z1421 91)⟩,⟨Z2477,Z7143,Z2477,Z2477⟩,Z3299⟩,⟨⟨(R u8 Z785 8),Z5026,(R u8 Z785 8),(R u8 Z785 8)⟩,⟨Z1649,(R Z5834 u56 56),Z1649,Z1649⟩,⟨Z2689,(R Z7467 u104 104),Z2689,Z2689⟩,Z3603⟩,⟨⟨(R Z1012 u4 4),(R Z5161 u56 56),(R Z1012 u4 4),(R Z1012 u4 4)⟩,⟨(R u37 Z1972 37),(R (R (R Z6537 u34 34) u98 98) u104 104),(R u37 Z1972 37),(R u37 Z1972 37)⟩,⟨Z2900,(R (R Z7766 u34 34) u98 98),Z2900,Z2900⟩,Z3860⟩⟩,⟨⟨⟨(R u8 Z357 8),Z4348,(R u8 Z357 8),(R u8 Z357 8)⟩,⟨Z1231,(R (R Z5469 u36 36) u56 56),Z1231,Z1231⟩,⟨Z2382,(R Z7011 u104 104),Z2382,Z2382⟩,Z3195⟩,⟨⟨(R u30 Z681 30),Z4604,(R u30 Z681 30),(R u30 Z681 30)⟩,⟨(R u30 Z1502 30),Z5705,(R u30 Z1502 30),(R u30 Z1502 30)⟩,⟨(R Z2564 u34 34),(R (R Z7333 u34 34) u98 98),(R Z2564 u34 34),(R Z2564 u34 34)⟩,Z3315⟩,⟨⟨Z816,Z5070,Z816,Z816⟩,⟨Z1782,(R Z5870 u56 56),Z1782,Z1782⟩,⟨(R u101 (R u85 Z2746 85) 101),(R (R Z7528 u34 34) u98 98),(R u101 (R u85 Z2746 85) 101),(R u101 (R u85 Z2746 85) 101)⟩,Z3668⟩,⟨⟨(R u68 Z1035 68),Z5182,(R u68 Z1035 68),(R u68 Z1035 68)⟩,⟨Z2117,Z6580,Z2117,Z2117⟩,⟨(R u121 Z2940 121),(R Z7806 u104 104),(R u121 Z2940 121),(R u121 Z2940 121)⟩,Z4064⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p26800 ok26800)
