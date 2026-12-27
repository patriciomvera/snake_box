import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1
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
private def s39835 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3547567) (lf 122060555403356) (lf 57349)) (node (lf 55528894308389) (lf 1008913531397734458) (lf 55528894308389) (lf 55528894308389)) (node (lf 17114325179) (lf 900822190524940316) (lf 17114325179) (lf 17114325179)) (node (lf 1099008066820260004) (lf 9445723834631716569100) (lf 1099008066820260004) (lf 1099008066820260004))) (node (node (lf 900812294652502148) (lf 3440961) (lf 900812294652502148) (lf 900812294652502148)) (node (lf 6789194545579406164104) (lf 86871887822876) (lf 6789194545579406164104) (lf 6789194545579406164104)) (node (lf 647179) (lf 900825490267832366) (lf 647179) (lf 647179)) (node (lf 139104127590573) (lf 8560136011600552755226) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 828750302635278472) (lf 3359103) (lf 828750302635278472) (lf 828750302635278472)) (node (lf 106114751766697) (lf 116560715481146) (lf 106114751766697) (lf 106114751766697)) (node (lf 12691900407449786155032) (lf 8707556831907562078216) (lf 12691900407449786155032) (lf 12691900407449786155032)) (node (lf 8389566549) (lf 8707863089876363362336) (lf 8389566549) (lf 8389566549))) (node (node (lf 52229017165851) (lf 878300893853155356) (lf 52229017165851) (lf 52229017165851)) (node (lf 35738222026805) (lf 9371720692151699734552) (lf 35738222026805) (lf 35738222026805)) (node (lf 1144037465621479582) (lf 8117261023746805940236) (lf 1144037465621479582) (lf 1144037465621479582)) (node (lf 139104664527037) (lf 140750776959046) (lf 139104664527037) (lf 139104664527037)))) (node (node (node (lf 1204363) (lf 3244303) (lf 8560280150977884684358) (lf 1204363)) (node (lf 125906229436549) (lf 136352864755832) (lf 125906229436549) (lf 125906229436549)) (node (lf 106115691421857) (lf 9371909845535072895004) (lf 106115691421857) (lf 106115691421857)) (node (lf 1044962122311188646) (lf 96766553096206) (lf 1044962122311188646) (lf 1044962122311188646))) (node (node (lf 94568470126730) (lf 3260753) (lf 94568470126730) (lf 94568470126730)) (node (lf 59927477723149) (lf 94568603549726) (lf 59927477723149) (lf 59927477723149)) (node (lf 5302181903) (lf 9298167918430513791028) (lf 5302181903) (lf 5302181903)) (node (lf 140203773485231) (lf 8560280126788628873242) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 120409073885339) (lf 11678081070) (lf 120409073885339) (lf 120409073885339)) (node (lf 134152768102564) (lf 15302459492) (lf 134152768102564) (lf 134152768102564)) (node (lf 9224371956933029675162) (lf 1114120) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 13872528070710125199416) (lf 96768029491236) (lf 13872528070710125199416) (lf 13872528070710125199416))) (node (node (lf 122606218076303) (lf 1134992877333479452) (lf 122606218076303) (lf 122606218076303)) (node (lf 33538661785629) (lf 963880281621315608) (lf 33538661785629) (lf 33538661785629)) (node (lf 70925010313297) (lf 90169349013516) (lf 70925010313297) (lf 70925010313297)) (node (lf 141304358887647) (lf 130857722298476) (lf 141304358887647) (lf 141304358887647)))) (node (node (node (lf 11074117765) (lf 3244321) (lf 9445732885811436437596) (lf 11074117765)) (node (lf 15503515811) (lf 1144037459983581280) (lf 15503515811) (lf 15503515811)) (node (lf 9445602264933595480224) (lf 8264952085320225423400) (lf 9445602264933595480224) (lf 9445602264933595480224)) (node (lf 128108608659625) (lf 129751902421006) (lf 128108608659625) (lf 128108608659625))) (node (node (lf 14161207443) (lf 3514795) (lf 14161207443) (lf 14161207443)) (node (lf 8707709976289488437388) (lf 105564391079976) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 14698569875) (lf 1117009269243183188) (lf 14698569875) (lf 14698569875)) (node (lf 7449747505) (lf 122056528871456) (lf 7449747505) (lf 7449747505))) (node (node (lf 6241361947) (lf 15301959780) (lf 6241361947) (lf 6241361947)) (node (lf 8120639541) (lf 126459138850916) (lf 8120639541) (lf 8120639541)) (node (lf 139103322218709) (lf 108860778528776) (lf 139103322218709) (lf 139103322218709)) (node (lf 16980598971) (lf 8781641061171104284708) (lf 16980598971) (lf 16980598971))) (node (node (lf 35736342732825) (lf 1026927928699289640) (lf 35736342732825) (lf 35736342732825)) (node (lf 106115557138605) (lf 9150620972045170425880) (lf 106115557138605) (lf 106115557138605)) (node (lf 141302345375905) (lf 7305703363693911605260) (lf 141302345375905) (lf 141302345375905)) (node (lf 8658083961) (lf 8191345257408394657840) (lf 8658083961) (lf 8658083961)))) (node (node (node (lf 9740061028098481635332) (lf 3424565) (lf 9740061028098481635332) (lf 9740061028098481635332)) (node (lf 97318121824421) (lf 86871619387416) (lf 97318121824421) (lf 97318121824421)) (node (lf 1035945575462789314) (lf 9298113868637915480104) (lf 1035945575462789314) (lf 1035945575462789314)) (node (lf 15906726115) (lf 8191093043734633545754) (lf 15906726115) (lf 15906726115))) (node (node (lf 10671562903) (lf 3539315) (lf 10671562903) (lf 10671562903)) (node (lf 1071961176664227982) (lf 125355869110316) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 122060220809414) (lf 9150621013826612281444) (lf 122060220809414) (lf 122060220809414)) (node (lf 958563) (lf 8707709967489032486944) (lf 958563) (lf 958563))) (node (node (lf 121506840682651) (lf 878307490654584856) (lf 121506840682651) (lf 121506840682651)) (node (lf 16711622825) (lf 6641539518842936737816) (lf 16711622825) (lf 16711622825)) (node (lf 69825364418591) (lf 9445732839631948070920) (lf 69825364418591) (lf 69825364418591)) (node (lf 114852675792889672658288700) (lf 122058407919676) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 123708011454621) (lf 878307492130979886) (lf 123708011454621) (lf 123708011454621)) (node (lf 1564735) (lf 8486258964412544385052) (lf 1564735) (lf 1564735)) (node (lf 1876069) (lf 140746884644876) (lf 1876069) (lf 1876069)) (node (lf 141304359002361) (lf 8560280145480326545468) (lf 141304359002361) (lf 141304359002361))))) (node (node (node (node (lf 548871) (lf 3227913) (lf 140752253354076) (lf 548871)) (node (lf 125905424130211) (lf 954870336271843392) (lf 125905424130211) (lf 125905424130211)) (node (lf 9371810785588751483038) (lf 8265006121918684200988) (lf 9371810785588751483038) (lf 9371810785588751483038)) (node (lf 57731273252903) (lf 9445804899425009385484) (lf 57731273252903) (lf 57731273252903))) (node (node (lf 1155211) (lf 3211591) (lf 1155211) (lf 1155211)) (node (lf 8560118009301034123400) (lf 98966515908636) (lf 8560118009301034123400) (lf 8560118009301034123400)) (node (lf 1794243) (lf 7084387492795500675124) (lf 1794243) (lf 1794243)) (node (lf 1135037413930598572) (lf 114359544709146) (lf 1135037413930598572) (lf 1135037413930598572))) (node (node (lf 828750302635278472) (lf 3473791) (lf 828750302635278472) (lf 828750302635278472)) (node (lf 105564995961004) (lf 138550948364346) (lf 105564995961004) (lf 105564995961004)) (node (lf 6376104027) (lf 8117288043145546956808) (lf 6376104027) (lf 6376104027)) (node (lf 16712114405) (lf 96768029491236) (lf 16712114405) (lf 16712114405))) (node (node (lf 86441664369572614550798358) (lf 878307490923020316) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (node (lf 33539064504365) (lf 7084360455804573614104) (lf 33539064504365) (lf 33539064504365)) (node (lf 6510338141) (lf 8781343810401557757964) (lf 6510338141) (lf 6510338141)) (node (lf 9445872513900345131196) (lf 130855843250256) (lf 9445872513900345131196) (lf 9445872513900345131196)))) (node (node (node (lf 1597587) (lf 3195157) (lf 9445777909713082318918) (lf 1597587)) (node (lf 8412526037914533249156) (lf 1008922871206674499) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 106115557171377) (lf 8486529180390187106332) (lf 106115557171377) (lf 106115557171377)) (node (lf 7047274597) (lf 120955809267726) (lf 7047274597) (lf 7047274597))) (node (node (lf 9961593105863866925062) (lf 3277145) (lf 9961593105863866925062) (lf 9961593105863866925062)) (node (lf 103915728511117) (lf 105563719991326) (lf 103915728511117) (lf 103915728511117)) (node (lf 1712209) (lf 9150539925943575281722) (lf 1712209) (lf 1712209)) (node (lf 139654017663150) (lf 8781650062872800903194) (lf 139654017663150) (lf 139654017663150))) (node (node (lf 6862900449933387776138) (lf 12483387450) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 516135) (lf 17047289982) (lf 516135) (lf 516135)) (node (lf 68725987057693) (lf 129751499767816) (lf 68725987057693) (lf 68725987057693)) (node (lf 140754200461544) (lf 8707655926492527198244) (lf 140754200461544) (lf 140754200461544))) (node (node (lf 8191075032088930599054) (lf 878300893987373086) (lf 8191075032088930599054) (lf 8191075032088930599054)) (node (lf 95507501207548606221221916) (lf 7896161310237346398232) (lf 95507501207548606221221916) (lf 95507501207548606221221916)) (node (lf 6510223393) (lf 96766418878476) (lf 6510223393) (lf 6510223393)) (node (lf 140204578824383) (lf 108863462883376) (lf 140204578824383) (lf 140204578824383)))) (node (node (node (lf 4764803079) (lf 3227941) (lf 8781713150650979549278) (lf 4764803079)) (node (lf 8486285992611741450374) (lf 1135032463510175844) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 680003) (lf 8412580081105698816040) (lf 680003) (lf 680003)) (node (lf 136904835899593) (lf 8117504219226196017166) (lf 136904835899593) (lf 136904835899593))) (node (node (lf 5704491033) (lf 3539301) (lf 5704491033) (lf 5704491033)) (node (lf 97318524477583) (lf 125355600674856) (lf 97318524477583) (lf 97318524477583)) (node (lf 134155184283858) (lf 1135030264822464608) (lf 134155184283858) (lf 134155184283858)) (node (lf 8657936465) (lf 140748226822176) (lf 8657936465) (lf 8657936465))) (node (node (lf 2214830093) (lf 16644137080) (lf 2214830093) (lf 2214830093)) (node (lf 3825541145) (lf 139654620758136) (lf 3825541145) (lf 3825541145)) (node (lf 1135030266232520916) (lf 127552476479496) (lf 1135030266232520916) (lf 1135030266232520916)) (node (lf 16846250171) (lf 103365904662576) (lf 16846250171) (lf 16846250171))) (node (node (lf 10625756950164884652056) (lf 1144021519011135528) (lf 10625756950164884652056) (lf 10625756950164884652056)) (node (lf 139101174472877) (lf 7895918118056491204636) (lf 139101174472877) (lf 139101174472877)) (node (lf 9445746397716005126304) (lf 8707655913298387664908) (lf 9445746397716005126304) (lf 9445746397716005126304)) (node (lf 8658083905) (lf 8560289146082511536176) (lf 8658083905) (lf 8658083905)))) (node (node (node (lf 1188972293469052932) (lf 3424567) (lf 1188972293469052932) (lf 1188972293469052932)) (node (lf 128104984289447) (lf 98966247473176) (lf 128104984289447) (lf 128104984289447)) (node (lf 128107132035271) (lf 9150593959243499175976) (lf 128107132035271) (lf 128107132035271)) (node (lf 1126030764565946594) (lf 120956614574106) (lf 1126030764565946594) (lf 1126030764565946594))) (node (node (lf 14429642899) (lf 3424633) (lf 14429642899) (lf 14429642899)) (node (lf 3288719405) (lf 105564793733166) (lf 3288719405) (lf 3288719405)) (node (lf 999917328870719638) (lf 78074452492296) (lf 999917328870719638) (lf 999917328870719638)) (node (lf 2007267) (lf 120957017227296) (lf 2007267) (lf 2007267))) (node (node (lf 103914654638221) (lf 1008913529116033048) (lf 103914654638221) (lf 103914654638221)) (node (lf 1414197357364871227) (lf 8412426949922274918424) (lf 1414197357364871227) (lf 1414197357364871227)) (node (lf 123710025195735) (lf 5682236762817187397644) (lf 123710025195735) (lf 123710025195735)) (node (lf 141304224768221) (lf 140750105870396) (lf 141304224768221) (lf 141304224768221))) (node (node (lf 8265006124671624773784) (lf 1135014320159031342) (lf 8265006124671624773784) (lf 8265006124671624773784)) (node (lf 8523358271) (lf 7084324429206577840156) (lf 8523358271) (lf 8523358271)) (node (lf 13134604257418583777316) (lf 8707754992490189996044) (lf 13134604257418583777316) (lf 13134604257418583777316)) (node (lf 141304358969537) (lf 120959567364166) (lf 141304358969537) (lf 141304358969537))))) (node (node (node (node (lf 1138821) (lf 3178765) (lf 140752387571806) (lf 1138821)) (node (lf 99517413531813) (lf 1026927930309902400) (lf 99517413531813) (lf 99517413531813)) (node (lf 70922862567473) (lf 1117002669220626460) (lf 70922862567473) (lf 70922862567473)) (node (lf 128108608643271) (lf 87970459942926) (lf 128108608643271) (lf 128108608643271))) (node (node (lf 1206980094170578948) (lf 3162443) (lf 1206980094170578948) (lf 1206980094170578948)) (node (lf 26941055082509) (lf 116558702215196) (lf 26941055082509) (lf 26941055082509)) (node (lf 1925259) (lf 7822284277342989189172) (lf 1925259) (lf 1925259)) (node (lf 8523735147) (lf 129752707727386) (lf 8523735147) (lf 8523735147))) (node (node (lf 32437673631771) (lf 10470121500) (lf 32437673631771) (lf 32437673631771)) (node (lf 4094074917) (lf 123158187999296) (lf 4094074917) (lf 4094074917)) (node (lf 14832853203) (lf 6493992579054663139336) (lf 14832853203) (lf 14832853203)) (node (lf 16980549845) (lf 114360215797796) (lf 16980549845) (lf 16980549845))) (node (node (lf 122606352326811) (lf 963856091493089308) (lf 122606352326811) (lf 122606352326811)) (node (lf 68723570860077) (lf 9150395792063801491480) (lf 68723570860077) (lf 68723570860077)) (node (lf 6510338129) (lf 87970325725196) (lf 6510338129) (lf 6510338129)) (node (lf 9445872510601273245884) (lf 129757136912476) (lf 9445872510601273245884) (lf 9445872510601273245884)))) (node (node (node (lf 872488965) (lf 3162395) (lf 8560289163674697580624) (lf 872488965)) (node (lf 3154452519) (lf 1135023667417153620) (lf 3154452519) (lf 3154452519)) (node (lf 141300197728417) (lf 7822176178857304195102) (lf 141300197728417) (lf 141300197728417)) (node (lf 7047274537) (lf 96766553096206) (lf 7047274537) (lf 7047274537))) (node (node (lf 783713206178758790) (lf 3277149) (lf 783713206178758790) (lf 783713206178758790)) (node (lf 130304812884133) (lf 125354929586206) (lf 130304812884133) (lf 130304812884133)) (node (lf 1712328) (lf 9371900858127027437632) (lf 1712328) (lf 1712328)) (node (lf 8657952877) (lf 90170691190816) (lf 8657952877) (lf 8657952877))) (node (node (lf 8043618172539877081226) (lf 1638539) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 1515671) (lf 136353669906516) (lf 1515671) (lf 1515671)) (node (lf 12839492374438441861148) (lf 8117360100739585015816) (lf 12839492374438441861148) (lf 12839492374438441861148)) (node (lf 140754200363192) (lf 108862657576996) (lf 140754200363192) (lf 140754200363192))) (node (node (lf 8191210140077751713934) (lf 1008893187278503966) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 106115557187741) (lf 9298113859841822457880) (lf 106115557187741) (lf 106115557187741)) (node (lf 141302345490653) (lf 114358605185036) (lf 141302345490653) (lf 141302345490653)) (node (lf 1153061709118423230) (lf 127555160834096) (lf 1153061709118423230) (lf 1153061709118423230)))) (node (node (node (lf 11208302727) (lf 3457321) (lf 11208302727) (lf 11208302727)) (node (lf 57727649128485) (lf 1144040762276560998) (lf 57727649128485) (lf 57727649128485)) (node (lf 1859779) (lf 1035937876733116456) (lf 1859779) (lf 1859779)) (node (lf 1117020816129425608) (lf 6936696432321592819738) (lf 1117020816129425608) (lf 1117020816129425608))) (node (node (lf 10182981046451145162756) (lf 3539303) (lf 10182981046451145162756) (lf 10182981046451145162756)) (node (lf 131403519221903) (lf 139649252048936) (lf 131403519221903) (lf 131403519221903)) (node (lf 134155184283858) (lf 8265105231896812109908) (lf 134155184283858) (lf 134155184283858)) (node (lf 8657903665) (lf 8191147090228696973344) (lf 8657903665) (lf 8657903665))) (node (node (lf 51129505521677) (lf 17046790270) (lf 51129505521677) (lf 51129505521677)) (node (lf 12953526453) (lf 6641530511643681980440) (lf 12953526453) (lf 12953526453)) (node (lf 1135030266232471708) (lf 8560226073697495678984) (lf 1135030266232471708) (lf 1135030266232471708)) (node (lf 68727732019293) (lf 122057602613296) (lf 68727732019293) (lf 68727732019293))) (node (node (lf 88521357631641) (lf 1008900883859898412) (lf 88521357631641) (lf 88521357631641)) (node (lf 139100905971869) (lf 6346436651858344083484) (lf 139100905971869) (lf 139100905971869)) (node (lf 7181492323) (lf 8560136003903971360780) (lf 7181492323) (lf 7181492323)) (node (lf 70926889590849) (lf 108864268189756) (lf 70926889590849) (lf 70926889590849)))) (node (node (node (lf 110511187370117) (lf 3359035) (lf 110511187370117) (lf 110511187370117)) (node (lf 128104984289445) (lf 116558433779736) (lf 128104984289445) (lf 128104984289445)) (node (lf 127557309112518) (lf 6862999537914772619308) (lf 127557309112518) (lf 127557309112518)) (node (lf 8389501029) (lf 96767358402586) (lf 8389501029) (lf 8389501029))) (node (node (lf 7895918115861830975622) (lf 3187075) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 35737416605737) (lf 102266661453876) (lf 35737416605737) (lf 35737416605737)) (node (lf 8120967255) (lf 8707502788712033533960) (lf 8120967255) (lf 8120967255)) (node (lf 1859795) (lf 130852622024736) (lf 1859795) (lf 1859795))) (node (node (lf 846764701413228684) (lf 1144021517937393688) (lf 846764701413228684) (lf 846764701413228684)) (node (lf 138001394393243) (lf 8412471985918548705304) (lf 138001394393243) (lf 138001394393243)) (node (lf 123710025162911) (lf 78074720927756) (lf 123710025162911) (lf 123710025162911)) (node (lf 139105067049149) (lf 1818718) (lf 139105067049149) (lf 139105067049149))) (node (node (lf 11208532131) (lf 1008913530995081268) (lf 11208532131) (lf 11208532131)) (node (lf 8523341871) (lf 6641611578635998052380) (lf 8523341871) (lf 8523341871)) (node (lf 134706081112293) (lf 8191291194421656813580) (lf 134706081112293) (lf 134706081112293)) (node (lf 141304224555201) (lf 130855172161606) (lf 141304224555201) (lf 141304224555201))))) (node (node (node (node (lf 1138823) (lf 3293453) (lf 130857722298476) (lf 1138823)) (node (lf 125905424130181) (lf 1135012668542779456) (lf 125905424130181) (lf 125905424130181)) (node (lf 96718788228421268288241696) (lf 8412670146501176623132) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 131407143526599) (lf 6493992582353198022670) (lf 131407143526599) (lf 131407143526599))) (node (node (lf 95118293049477) (lf 3342667) (lf 95118293049477) (lf 95118293049477)) (node (lf 59926672416781) (lf 136349911810076) (lf 59926672416781) (lf 59926672416781)) (node (lf 7449747535) (lf 1008916279774150708) (lf 7449747535) (lf 7449747535)) (node (lf 8523735087) (lf 8117504225823265783834) (lf 8523735087) (lf 8523735087))) (node (node (lf 102815008792731) (lf 11275427880) (lf 102815008792731) (lf 102815008792731)) (node (lf 134702859460773) (lf 138551351017536) (lf 134702859460773) (lf 134702859460773)) (node (lf 16846151899) (lf 8117306057544056471560) (lf 16846151899) (lf 16846151899)) (node (lf 16443416757) (lf 129753378816036) (lf 16443416757) (lf 16443416757))) (node (node (lf 122606352326799) (lf 1026927927893983260) (lf 122606352326799) (lf 122606352326799)) (node (lf 68723839311925) (lf 7822284261949826400280) (lf 68723839311925) (lf 68723839311925)) (node (lf 53332689952801) (lf 8560009903114404757516) (lf 53332689952801) (lf 53332689952801)) (node (lf 14093889002893577273406) (lf 130856782774366) (lf 14093889002893577273406) (lf 14093889002893577273406)))) (node (node (node (lf 2483134469) (lf 3440927) (lf 9445777915210640457808) (lf 2483134469)) (node (lf 11745435815) (lf 1117015862219309152) (lf 11745435815) (lf 11745435815)) (node (lf 141300197630113) (lf 9150539910550412492830) (lf 141300197630113) (lf 141300197630113)) (node (lf 66527500738601) (lf 114358739402766) (lf 66527500738601) (lf 66527500738601))) (node (node (lf 783713206178758790) (lf 3244383) (lf 783713206178758790) (lf 783713206178758790)) (node (lf 1062952877965025444) (lf 94569274638376) (lf 1062952877965025444) (lf 1062952877965025444)) (node (lf 14698586323) (lf 9150620994035402981440) (lf 14698586323) (lf 14698586323)) (node (lf 7449944145) (lf 103364830920736) (lf 7449944145) (lf 7449944145))) (node (node (lf 33537319477275) (lf 14362435670) (lf 33537319477275) (lf 33537319477275)) (node (lf 104465954029718) (lf 139652339056726) (lf 104465954029718) (lf 104465954029718)) (node (lf 139103322218715) (lf 7305757404690416893960) (lf 139103322218715) (lf 139103322218715)) (node (lf 8523833403) (lf 129753378816036) (lf 8523833403) (lf 8523833403))) (node (node (lf 53328528793629) (lf 878300894658461736) (lf 53328528793629) (lf 53328528793629)) (node (lf 139100906021045) (lf 8412724187497681911832) (lf 139100906021045) (lf 139100906021045)) (node (lf 141302345490593) (lf 129751768203276) (lf 141302345490593) (lf 141302345490593)) (node (lf 70927023841401) (lf 8117504237917893689392) (lf 70927023841401) (lf 70927023841401)))) (node (node (node (lf 13355835527) (lf 3506479) (lf 13355835527) (lf 13355835527)) (node (lf 89464347826477860678582308) (lf 1144050657881211000) (lf 89464347826477860678582308) (lf 89464347826477860678582308)) (node (lf 12027736546106338197510) (lf 7896161319033439420456) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 1117020815994978472) (lf 8707583863400931000346) (lf 1117020815994978472) (lf 1117020815994978472))) (node (node (lf 2080579607) (lf 3441009) (lf 2080579607) (lf 2080579607)) (node (lf 1071961176731410598) (lf 105564659515436) (lf 1071961176731410598) (lf 1071961176731410598)) (node (lf 5839052823) (lf 9298185950421209350228) (lf 5839052823) (lf 5839052823)) (node (lf 13577380159482921549872) (lf 7305757417884556427296) (lf 13577380159482921549872) (lf 13577380159482921549872))) (node (node (lf 6241624093) (lf 711652313336627224) (lf 6241624093) (lf 6241624093)) (node (lf 12953526441) (lf 7895909108658213191704) (lf 12953526441) (lf 12953526441)) (node (lf 53332690001951) (lf 8707854069482969071624) (lf 53332690001951) (lf 53332690001951)) (node (lf 68727329366109) (lf 1540156) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 123705863954585) (lf 1116999921515298860) (lf 123705863954585) (lf 123705863954585)) (node (lf 9298023808194401697948) (lf 900812294920142876) (lf 9298023808194401697948) (lf 9298023808194401697948)) (node (lf 15772475619) (lf 122055186694156) (lf 15772475619) (lf 15772475619)) (node (lf 8658034785) (lf 129754989428796) (lf 8658034785) (lf 8658034785)))) (node (node (node (lf 900803497552822404) (lf 3309885) (lf 900803497552822404) (lf 900803497552822404)) (node (lf 101716705222793) (lf 126454038577176) (lf 101716705222793) (lf 101716705222793)) (node (lf 1044949476249747592) (lf 9297996777246626889772) (lf 1044949476249747592) (lf 1044949476249747592)) (node (lf 13429788191944845590572) (lf 8560081968405024210970) (lf 13429788191944845590572) (lf 13429788191944845590572))) (node (node (lf 204809) (lf 3416479) (lf 204809) (lf 204809)) (node (lf 11215908654132681343016) (lf 125356405981236) (lf 11215908654132681343016) (lf 11215908654132681343016)) (node (lf 6510256153) (lf 84671522357256) (lf 6510256153) (lf 6510256153)) (node (lf 8121131109) (lf 8560280130087163756576) (lf 8121131109) (lf 8121131109))) (node (node (lf 990895282651873420) (lf 878294296783290396) (lf 990895282651873420) (lf 990895282651873420)) (node (lf 1126004373065261210) (lf 8264916047727113371672) (lf 1126004373065261210) (lf 1126004373065261210)) (node (lf 140202699612319) (lf 6936669403027247153164) (lf 140202699612319) (lf 140202699612319)) (node (lf 141304224653533) (lf 2097280) (lf 141304224653533) (lf 141304224653533))) (node (node (lf 1351717) (lf 1135014320561684532) (lf 1351717) (lf 1351717)) (node (lf 12953575583) (lf 900818891990007836) (lf 12953575583) (lf 12953575583)) (node (lf 1099008067021611234) (lf 8191345237617185357836) (lf 1099008067021611234) (lf 1099008067021611234)) (node (lf 1157564759124213952) (lf 127557308317776) (lf 1157564759124213952) (lf 1157564759124213952)))))) (node (node (node (node (node (lf 155653) (lf 3383707) (lf 127558113624156) (lf 155653)) (node (lf 55528894341157) (lf 1116999922454822970) (lf 55528894341157) (lf 55528894341157)) (node (lf 12819226783) (lf 9297996768450533867548) (lf 12819226783) (lf 12819226783)) (node (lf 1099008067021611172) (lf 8707863078881247084556) (lf 1099008067021611172) (lf 1099008067021611172))) (node (node (lf 106507) (lf 3522881) (lf 106507) (lf 106507)) (node (lf 8560118009301034123428) (lf 92369446043676) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 745539) (lf 8265006131814288850990) (lf 745539) (lf 745539)) (node (lf 138554371817700) (lf 8707709964190497603610) (lf 138554371817700) (lf 138554371817700))) (node (node (lf 87971199107208) (lf 3383707) (lf 87971199107208) (lf 87971199107208)) (node (lf 864788446912544936) (lf 123157785346106) (lf 864788446912544936) (lf 864788446912544936)) (node (lf 1549304248956272664) (lf 8781343808202534502408) (lf 1549304248956272664) (lf 1549304248956272664)) (node (lf 8389566517) (lf 9445732852826087604256) (lf 8389566517) (lf 8389566517))) (node (node (lf 34636831121423) (lf 837755301926486044) (lf 34636831121423) (lf 34636831121423)) (node (lf 35738222026797) (lf 7084333434206809341976) (lf 35738222026797) (lf 35738222026797)) (node (lf 1144037465621446814) (lf 8191048000041778364428) (lf 1144037465621446814) (lf 1144037465621446814)) (node (lf 139104664395965) (lf 120960238452816) (lf 139104664395965) (lf 139104664395965)))) (node (node (node (lf 1335435) (lf 3260687) (lf 8781641079862801956934) (lf 1335435)) (node (lf 6641602578041397330052) (lf 138551888470140) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 106115691323553) (lf 9150593952646429409308) (lf 106115691323553) (lf 106115691323553)) (node (lf 1071984270166769830) (lf 103363622961166) (lf 1071984270166769830) (lf 1071984270166769830))) (node (node (lf 774704907278172292) (lf 3342673) (lf 774704907278172292) (lf 774704907278172292)) (node (lf 103915728511141) (lf 95668115193886) (lf 103915728511141) (lf 103915728511141)) (node (lf 7449862223) (lf 8265006138411358617658) (lf 7449862223) (lf 7449862223)) (node (lf 140203773452463) (lf 8781641055673546145818) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 102815008776339) (lf 13087653934) (lf 102815008776339) (lf 102815008776339)) (node (lf 134153036538020) (lf 15436677222) (lf 134153036538020) (lf 134153036538020)) (node (lf 1810525) (lf 114358336749576) (lf 1810525) (lf 1810525)) (node (lf 141303956283625) (lf 7674638258362913259556) (lf 141303956283625) (lf 141303956283625))) (node (node (lf 122606218043535) (lf 1135014318951071772) (lf 122606218043535) (lf 122606218043535)) (node (lf 68723570810925) (lf 1008916277895102488) (lf 68723570810925) (lf 68723570810925)) (node (lf 53332555735073) (lf 8117306059743079727116) (lf 53332555735073) (lf 53332555735073)) (node (lf 141304358887615) (lf 140753327095916) (lf 141304358887615) (lf 141304358887615)))) (node (node (node (lf 90169349832837) (lf 3277089) (lf 9445777921807710224476) (lf 90169349832837)) (node (lf 11745419399) (lf 1144037463741677664) (lf 11745419399) (lf 11745419399)) (node (lf 9445602264933327044768) (lf 7822257249148155150376) (lf 9445602264933327044768) (lf 9445602264933327044768)) (node (lf 136904835915977) (lf 130851414065166) (lf 136904835915977) (lf 136904835915977))) (node (node (lf 14161240211) (lf 3391845) (lf 14161240211) (lf 14161240211)) (node (lf 1433647) (lf 13423149096) (lf 1433647) (lf 1433647)) (node (lf 8043744303020015894674) (lf 1008923977697722454) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 8657936489) (lf 127554087092256) (lf 8657936489) (lf 8657936489))) (node (node (lf 33537051025421) (lf 15302418532) (lf 33537051025421) (lf 33537051025421)) (node (lf 4362543145) (lf 136354743648356) (lf 4362543145) (lf 4362543145)) (node (lf 123709890928797) (lf 114358336749576) (lf 123709890928797) (lf 123709890928797)) (node (lf 17114816747) (lf 8707863092075386617892) (lf 17114816747) (lf 17114816747))) (node (node (lf 53328528777241) (lf 1035935127954047016) (lf 53328528777241) (lf 53328528777241)) (node (lf 106115557138589) (lf 9372080980121890029592) (lf 106115557138589) (lf 106115557138589)) (node (lf 1153045214564942032) (lf 8117360102938608271372) (lf 1153045214564942032) (lf 1153045214564942032)) (node (lf 70927023808609) (lf 8560280138883256778800) (lf 70927023808609) (lf 70927023808609)))) (node (node (node (lf 1188963496369373188) (lf 3473717) (lf 1188963496369373188) (lf 1188963496369373188)) (node (lf 92919941079177) (lf 92369177608216) (lf 92919941079177) (lf 92919941079177)) (node (lf 963880284776317062) (lf 8265105207707556298792) (lf 963880284776317062) (lf 963880284776317062)) (node (lf 16846266603) (lf 96767358402586) (lf 16846266603) (lf 16846266603))) (node (node (lf 10268893319) (lf 3252619) (lf 10268893319) (lf 10268893319)) (node (lf 1450033) (lf 136350985551916) (lf 1450033) (lf 1450033)) (node (lf 122060220809366) (lf 6493884492663606050824) (lf 122060220809366) (lf 122060220809366)) (node (lf 1007715) (lf 8781496943784004911136) (lf 1007715) (lf 1007715))) (node (node (lf 103914386186381) (lf 954870333587488792) (lf 103914386186381) (lf 103914386186381)) (node (lf 16711622809) (lf 7084261376612771282968) (lf 16711622809) (lf 16711622809)) (node (lf 105785658228184424664186958) (lf 9445777875628221857800) (lf 105785658228184424664186958) (lf 105785658228184424664186958)) (node (lf 114852675792889672121417788) (lf 127555966140476) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 123708011454617) (lf 954870335063883822) (lf 123708011454617) (lf 123708011454617)) (node (lf 4362592315) (lf 9150341751067296202780) (lf 4362592315) (lf 4362592315)) (node (lf 59930430971941) (lf 8117459182130410602508) (lf 59930430971941) (lf 59930430971941)) (node (lf 141304359002337) (lf 8781641074365243818044) (lf 141304359002337) (lf 141304359002337))))) (node (node (node (node (lf 548883) (lf 3260681) (lf 127558247841886) (lf 548883)) (node (lf 99517413499043) (lf 963877535526600768) (lf 99517413499043) (lf 99517413499043)) (node (lf 1581121) (lf 9298023790048298139676) (lf 1581121) (lf 1581121)) (node (lf 13208364209916567371814) (lf 6493947546356924235790) (lf 13208364209916567371814) (lf 13208364209916567371814))) (node (node (lf 1171595) (lf 3227975) (lf 1171595) (lf 1171595)) (node (lf 8560118009301034107016) (lf 102265050841116) (lf 8560118009301034107016) (lf 8560118009301034107016)) (node (lf 1925315) (lf 900822192135553076) (lf 1925315) (lf 1925315)) (node (lf 138554371768492) (lf 120956614574106) (lf 138554371768492) (lf 138554371768492))) (node (node (lf 101165808427144) (lf 3539327) (lf 101165808427144) (lf 101165808427144)) (node (lf 105564995961000) (lf 13423345728) (lf 105564995961000) (lf 105564995961000)) (node (lf 6241869851) (lf 8707583853505326350344) (lf 6241869851) (lf 6241869851)) (node (lf 16712114389) (lf 103365099356196) (lf 16712114389) (lf 16712114389))) (node (node (lf 88521357615255) (lf 109961632899100) (lf 88521357615255) (lf 88521357615255)) (node (lf 33539064504349) (lf 900818891721572376) (lf 33539064504349) (lf 33539064504349)) (node (lf 53332690051153) (lf 9445426597056309575692) (lf 53332690051153) (lf 53332690051153)) (node (lf 9445872513900345000124) (lf 140751448047696) (lf 9445872513900345000124) (lf 9445872513900345000124)))) (node (node (node (lf 1597603) (lf 3227925) (lf 9445804931310846591046) (lf 1597603)) (node (lf 8412526040113556504708) (lf 1008922877850550356) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 106115557171361) (lf 9150611967044938924060) (lf 106115557171361) (lf 106115557171361)) (node (lf 66527500755045) (lf 122055320911886) (lf 66527500755045) (lf 66527500755045))) (node (node (lf 9961593105864873598986) (lf 3178845) (lf 9961593105864873598986) (lf 9961593105864873598986)) (node (lf 130304812916909) (lf 116558836432926) (lf 130304812916909) (lf 130304812916909)) (node (lf 184724396580942) (lf 9298167921729048674362) (lf 184724396580942) (lf 184724396580942)) (node (lf 139654017630382) (lf 9445732849527552720922) (lf 139654017630382) (lf 139654017630382))) (node (node (lf 8043492070650799079562) (lf 13087752250) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 1396149973103722518) (lf 117661971955796) (lf 1396149973103722518) (lf 1396149973103722518)) (node (lf 68725718556701) (lf 130851011411976) (lf 68725718556701) (lf 68725718556701)) (node (lf 1153058410180968632) (lf 8781442902787499622436) (lf 1153058410180968632) (lf 1153058410180968632))) (node (node (lf 8191210140627843104918) (lf 864777999202385950) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 95509714830349899516968988) (lf 8265096191712208519192) (lf 95509714830349899516968988) (lf 95509714830349899516968988)) (node (lf 8657838113) (lf 103363488743436) (lf 8657838113) (lf 8657838113)) (node (lf 140203773386943) (lf 114361021104176) (lf 140203773386943) (lf 140203773386943)))) (node (node (node (lf 4764852231) (lf 3375401) (lf 9445795942803289505896) (lf 4764852231)) (node (lf 1384489) (lf 1144039662764933220) (lf 1384489) (lf 1384489)) (node (lf 811075) (lf 954873083440300072) (lf 811075) (lf 811075)) (node (lf 136904835899561) (lf 8560226076996030562318) (lf 136904835899561) (lf 136904835899561))) (node (node (lf 5704687641) (lf 3359079) (lf 5704687641) (lf 5704687641)) (node (lf 131403519221927) (lf 126455112319016) (lf 131403519221927) (lf 131403519221927)) (node (lf 14765695186) (lf 1035953272043389028) (lf 14765695186) (lf 14765695186)) (node (lf 8657936433) (lf 96767761055776) (lf 8657936433) (lf 8657936433))) (node (node (lf 4093911069) (lf 16644595832) (lf 4093911069) (lf 4093911069)) (node (lf 8120639529) (lf 139654889193596) (lf 8120639529) (lf 8120639529)) (node (lf 1008927827197329564) (lf 129751499767816) (lf 1008927827197329564) (lf 1008927827197329564)) (node (lf 16846119099) (lf 1441840) (lf 16846119099) (lf 16846119099))) (node (node (lf 10625756967207516225564) (lf 878300894926897196) (lf 10625756967207516225564) (lf 10625756967207516225564)) (node (lf 139101174472861) (lf 8264852999531353325596) (lf 139101174472861) (lf 139101174472861)) (node (lf 1153045214564843680) (lf 8781442889593360089100) (lf 1153045214564843680) (lf 1153045214564843680)) (node (lf 70927023611969) (lf 8781650074967428808752) (lf 70927023611969) (lf 70927023611969)))) (node (node (node (lf 92919001325703) (lf 3473719) (lf 92919001325703) (lf 92919001325703)) (node (lf 128104447402121) (lf 102264782405656) (lf 128104447402121) (lf 128104447402121)) (node (lf 114912455614601) (lf 8486529186987256873000) (lf 114912455614601) (lf 114912455614601)) (node (lf 1941613) (lf 127553684439066) (lf 1941613) (lf 1941613))) (node (node (lf 10671546503) (lf 3449251) (lf 10671546503) (lf 10671546503)) (node (lf 35737416622121) (lf 13423198254) (lf 35737416622121) (lf 35737416622121)) (node (lf 6510272597) (lf 6493893499862860808200) (lf 6510272597) (lf 6510272597)) (node (lf 2007251) (lf 122056528871456) (lf 2007251) (lf 2007251))) (node (node (lf 121506840682637) (lf 1035935126880305176) (lf 121506840682637) (lf 121506840682637)) (node (lf 11585104751533025091610) (lf 9297870665461944008728) (lf 11585104751533025091610) (lf 11585104751533025091610)) (node (lf 140202833862875) (lf 5903597691702104670220) (lf 140202833862875) (lf 140202833862875)) (node (lf 141304224768189) (lf 1622086) (lf 141304224768189) (lf 141304224768189))) (node (node (lf 1008911880453079196) (lf 1144021519413788718) (lf 1008911880453079196) (lf 1008911880453079196)) (node (lf 4228341791) (lf 900814493943431196) (lf 4228341791) (lf 4228341791)) (node (lf 130307766132963) (lf 8781541968785162420236) (lf 130307766132963) (lf 130307766132963)) (node (lf 141304358772929) (lf 122059079008326) (lf 141304358772929) (lf 141304358772929))))) (node (node (node (node (lf 1204357) (lf 3195149) (lf 129757942218856) (lf 1204357)) (node (lf 95119098552453) (lf 1035935129564659776) (lf 95119098552453) (lf 95119098552453)) (node (lf 70922862567457) (lf 1135017067730141212) (lf 70922862567457) (lf 70922862567457)) (node (lf 131407277777095) (lf 6936696425724523053070) (lf 131407277777095) (lf 131407277777095))) (node (node (lf 1206988890263601156) (lf 3195211) (lf 1206988890263601156) (lf 1206988890263601156)) (node (lf 59926672416805) (lf 117658213859356) (lf 59926672416805) (lf 59926672416805)) (node (lf 128657491771530) (lf 8265006135112823734324) (lf 128657491771530) (lf 128657491771530)) (node (lf 7449960495) (lf 130852219371546) (lf 7449960495) (lf 7449960495))) (node (node (lf 85232590831888008332066826) (lf 13087506460) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 11363716799950966136868) (lf 125357211287616) (lf 11363716799950966136868) (lf 11363716799950966136868)) (node (lf 16846135515) (lf 6936714436824497684488) (lf 16846135515) (lf 16846135515)) (node (lf 16980549813) (lf 120957285662756) (lf 16980549813) (lf 16980549813))) (node (node (lf 88521357582479) (lf 963877533110681628) (lf 88521357582479) (lf 88521357582479)) (node (lf 68723570860061) (lf 9371756720948718764056) (lf 68723570860061) (lf 68723570860061)) (node (lf 8657838175) (lf 7305631306099873546252) (lf 8657838175) (lf 8657838175)) (node (lf 2089087) (lf 130856648556636) (lf 2089087) (lf 2089087)))) (node (node (node (lf 73733) (lf 3195163) (lf 8781650092559614853200) (lf 73733)) (node (lf 6912548903) (lf 1144030866671910996) (lf 6912548903) (lf 6912548903)) (node (lf 106115288670369) (lf 8264898036627138740254) (lf 106115288670369) (lf 106115288670369)) (node (lf 66527500754985) (lf 8191147080333092323342) (lf 66527500754985) (lf 66527500754985))) (node (node (lf 86871016292486) (lf 3342685) (lf 86871016292486) (lf 86871016292486)) (node (lf 130303739076749) (lf 136350046027806) (lf 130303739076749) (lf 130303739076749)) (node (lf 1835217) (lf 8265105220901695832128) (lf 1835217) (lf 1835217)) (node (lf 7449976913) (lf 6936714450018637217824) (lf 7449976913) (lf 7449976913))) (node (node (lf 1286173) (lf 1638595) (lf 1286173) (lf 1286173)) (node (lf 1564839) (lf 138552693194836) (lf 1564839) (lf 1564839)) (node (lf 12839492372788973043740) (lf 8191147077034557440008) (lf 12839492372788973043740) (lf 12839492372788973043740)) (node (lf 2056315) (lf 114360215797796) (lf 2056315) (lf 2056315))) (node (node (lf 1318945) (lf 1134993976845107230) (lf 1318945) (lf 1318945)) (node (lf 139101174472891) (lf 8265105198911463276568) (lf 139101174472891) (lf 139101174472891)) (node (lf 123710025212065) (lf 120955675049996) (lf 123710025212065) (lf 123710025212065)) (node (lf 1153061708313116862) (lf 129754184122416) (lf 1153061708313116862) (lf 1153061708313116862)))) (node (node (node (lf 13355786375) (lf 3359023) (lf 13355786375) (lf 13355786375)) (node (lf 31338833158153) (lf 1135043454868357240) (lf 31338833158153) (lf 31338833158153)) (node (lf 1630279) (lf 1117002670025932840) (lf 1630279) (lf 1630279)) (node (lf 1117020816129425576) (lf 87971265249306) (lf 1117020816129425576) (lf 1117020816129425576))) (node (node (lf 10182981059645553180690) (lf 3195245) (lf 10182981059645553180690) (lf 10182981059645553180690)) (node (lf 131403384938639) (lf 95669054717996) (lf 131403384938639) (lf 131403384938639)) (node (lf 16376365269) (lf 9150548947436481200212) (lf 16376365269) (lf 16376365269)) (node (lf 7047094321) (lf 8560081971703559094304) (lf 7047094321) (lf 7047094321))) (node (node (lf 51131384602653) (lf 17047249022) (lf 51131384602653) (lf 51131384602653)) (node (lf 12416622761) (lf 7084252369413516525592) (lf 12416622761) (lf 12416622761)) (node (lf 1826911) (lf 8781587002582412951560) (lf 1826911) (lf 1826911)) (node (lf 70926889492573) (lf 127555160834096) (lf 70926889492573) (lf 70926889492573))) (node (node (lf 106113677910173) (lf 1008913530458210348) (lf 106113677910173) (lf 106113677910173)) (node (lf 139100905906333) (lf 6420223628153316507676) (lf 139100905906333) (lf 139100905906333)) (node (lf 15504023779) (lf 8781496932788888633356) (lf 15504023779) (lf 15504023779)) (node (lf 8658067553) (lf 120958896275516) (lf 8658067553) (lf 8658067553)))) (node (node (node (lf 110512261111941) (lf 3391803) (lf 110512261111941) (lf 110512261111941)) (node (lf 101716168319113) (lf 117657945423896) (lf 101716168319113) (lf 101716168319113)) (node (lf 114362699792520) (lf 7084360466799689891884) (lf 114362699792520) (lf 114362699792520)) (node (lf 7315693613) (lf 7674638252865355120666) (lf 7315693613) (lf 7315693613))) (node (node (lf 1253401) (lf 3219847) (lf 1253401) (lf 1253401)) (node (lf 3288703017) (lf 105565196386356) (lf 3288703017) (lf 3288703017)) (node (lf 6510272537) (lf 84671522357256) (lf 6510272537) (lf 6510272537)) (node (lf 137455329886418) (lf 140748226822176) (lf 137455329886418) (lf 137455329886418))) (node (node (lf 990879889489084556) (lf 711654512359882780) (lf 990879889489084556) (lf 990879889489084556)) (node (lf 138001528610971) (lf 8486258962213521129496) (lf 138001528610971) (lf 138001528610971)) (node (lf 140202833862815) (lf 5903651734897633214476) (lf 140202833862815) (lf 140202833862815)) (node (lf 141304224719085) (lf 1900648) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 15235063971) (lf 1026927929504596020) (lf 15235063971) (lf 15235063971)) (node (lf 8523341855) (lf 7084333436405832597532) (lf 8523341855) (lf 8523341855)) (node (lf 130307766132901) (lf 8560226075896518934540) (lf 130307766132901) (lf 130307766132901)) (node (lf 141303956119745) (lf 140750776959046) (lf 141303956119745) (lf 141303956119745))))) (node (node (node (node (lf 1204359) (lf 3326221) (lf 140753327095916) (lf 1204359)) (node (lf 99517413499013) (lf 1135014321366990912) (lf 99517413499013) (lf 99517413499013)) (node (lf 96718788228421268288176160) (lf 9150539909450900865052) (lf 96718788228421268288176160) (lf 96718788228421268288176160)) (node (lf 131407143297191) (lf 90169483231246) (lf 131407143297191) (lf 131407143297191))) (node (node (lf 774704907278172292) (lf 3178833) (lf 774704907278172292) (lf 774704907278172292)) (node (lf 33538124849165) (lf 138548935098396) (lf 33538124849165) (lf 33538124849165)) (node (lf 5436465167) (lf 1135017069340753972) (lf 5436465167) (lf 5436465167)) (node (lf 69826438291503) (lf 8560226083593100328986) (lf 69826438291503) (lf 69826438291503))) (node (node (lf 120407194837147) (lf 13087604776) (lf 120407194837147) (lf 120407194837147)) (node (lf 103366442524836) (lf 139650862661696) (lf 103366442524836) (lf 103366442524836)) (node (lf 14967070875) (lf 8191093033839028895752) (lf 14967070875) (lf 14967070875)) (node (lf 9298276040562678857908) (lf 130852890460196) (lf 9298276040562678857908) (lf 9298276040562678857908))) (node (node (lf 122608365609119) (lf 1035935127148740636) (lf 122608365609119) (lf 122608365609119)) (node (lf 35738221912093) (lf 8265006119719660945432) (lf 35738221912093) (lf 35738221912093)) (node (lf 6510321745) (lf 8707583855704349605900) (lf 6510321745) (lf 6510321745)) (node (lf 141304358985967) (lf 140752387571806) (lf 141304358985967) (lf 141304358985967)))) (node (node (node (lf 303109) (lf 3490079) (lf 9445804936808404729936) (lf 303109)) (node (lf 11342766215) (lf 1117015865977405536) (lf 11342766215) (lf 11342766215)) (node (lf 7121298999747529801888) (lf 8412724190796216795166) (lf 7121298999747529801888) (lf 7121298999747529801888)) (node (lf 8121032745) (lf 120955809267726) (lf 8121032745) (lf 8121032745))) (node (node (lf 1204243) (lf 3277151) (lf 1204243) (lf 1204243)) (node (lf 1062946280693858444) (lf 95668786282536) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 14295916691) (lf 9298276011418640646208) (lf 14295916691) (lf 14295916691)) (node (lf 7449944113) (lf 1310752) (lf 7449944113) (lf 7449944113))) (node (node (lf 51129505521691) (lf 14362894422) (lf 51129505521691) (lf 51129505521691)) (node (lf 1515577) (lf 136354475212896) (lf 1515577) (lf 1515577)) (node (lf 123709890977949) (lf 8117414143935113560072) (lf 123709890977949) (lf 123709890977949)) (node (lf 17114833147) (lf 130852890460196) (lf 17114833147) (lf 17114833147))) (node (node (lf 35736342749209) (lf 878307491728326696) (lf 35736342749209) (lf 35736342749209)) (node (lf 103916399599773) (lf 9150593950447406153752) (lf 103916399599773) (lf 103916399599773)) (node (lf 141302345474257) (lf 130851279847436) (lf 141302345474257) (lf 141302345474257)) (node (lf 8658083965) (lf 8191291214212866113584) (lf 8658083965) (lf 8658083965)))) (node (node (node (lf 13355901063) (lf 3211569) (lf 13355901063) (lf 13355901063)) (node (lf 89464347790445215167578120) (lf 1144052853146370172) (lf 89464347790445215167578120) (lf 89464347790445215167578120)) (node (lf 127008023060679) (lf 8265096200508301541416) (lf 127008023060679) (lf 127008023060679)) (node (lf 1925227) (lf 90170288537626) (lf 1925227) (lf 1925227))) (node (node (lf 5838675991) (lf 3457393) (lf 5838675991) (lf 5838675991)) (node (lf 1071953480082833550) (lf 13423181868) (lf 1071953480082833550) (lf 1071953480082833550)) (node (lf 122609976631495) (lf 9372081013107238862932) (lf 122609976631495) (lf 122609976631495)) (node (lf 13577380159482652917808) (lf 8117414157129253093408) (lf 13577380159482652917808) (lf 13577380159482652917808))) (node (node (lf 51131384569869) (lf 878294296514854936) (lf 51131384569869) (lf 51131384569869)) (node (lf 12953526425) (lf 8264843990133075312664) (lf 12953526425) (lf 12953526425)) (node (lf 69825498701855) (lf 8781641045777941495816) (lf 69825498701855) (lf 69825498701855)) (node (lf 68726792364093) (lf 108864268189756) (lf 68726792364093) (lf 68726792364093))) (node (node (lf 123708011454623) (lf 1135014320024813612) (lf 123708011454623) (lf 123708011454623)) (node (lf 9298023808194401632412) (lf 7822176177757792567324) (lf 9298023808194401632412) (lf 9298023808194401632412)) (node (lf 15504007331) (lf 127552744914956) (lf 15504007331) (lf 15504007331)) (node (lf 8658034753) (lf 130854501072956) (lf 8658034753) (lf 8658034753)))) (node (node (node (lf 900812293645844612) (lf 3350935) (lf 900812293645844612) (lf 900812293645844612)) (node (lf 128105521225897) (lf 136349643374616) (lf 128105521225897) (lf 128105521225897)) (node (lf 127557309112456) (lf 9298023798844391161900) (lf 127557309112456) (lf 127557309112456)) (node (lf 139104127639781) (lf 8707655920994969059354) (lf 139104127639781) (lf 139104127639781))) (node (node (lf 2214797321) (lf 3441021) (lf 2214797321) (lf 2214797321)) (node (lf 97318524526761) (lf 138550545711156) (lf 97318524526761) (lf 97318524526761)) (node (lf 8120868889) (lf 8117261021547782684680) (lf 8120868889) (lf 8120868889)) (node (lf 8121131093) (lf 8707854082677108604960) (lf 8121131093) (lf 8121131093))) (node (node (lf 990895282853224588) (lf 774704907143184412) (lf 990895282853224588) (lf 990895282853224588)) (node (lf 137451571470490) (lf 8412490000317058220056) (lf 137451571470490) (lf 137451571470490)) (node (lf 140202699579551) (lf 84671790792716) (lf 140202699579551) (lf 140202699579551)) (node (lf 141304224653501) (lf 127556637229126) (lf 141304224653501) (lf 141304224653501))) (node (node (lf 29140078338083) (lf 1144021519816441908) (lf 29140078338083) (lf 29140078338083)) (node (lf 17114341567) (lf 9297969746852769595420) (lf 17114341567) (lf 17114341567)) (node (lf 9003074085041039229092) (lf 8560280119092047478796) (lf 9003074085041039229092) (lf 9003074085041039229092)) (node (lf 1157564758855778496) (lf 129756331606096) (lf 1157564758855778496) (lf 1157564758855778496)))))) (node (node (node (node (node (lf 155655) (lf 3178761) (lf 129757136912476) (lf 155655)) (node (lf 88255274378863047984037892) (lf 1144021520219095098) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 17114325167) (lf 900825489059872796) (lf 17114325167) (lf 17114325167)) (node (lf 1892455) (lf 8781650055176219508748) (lf 1892455) (lf 1892455))) (node (node (lf 122891) (lf 3547567) (lf 122891) (lf 122891)) (node (lf 8560081976655523119240) (lf 94568469331996) (lf 8560081976655523119240) (lf 8560081976655523119240)) (node (lf 876635) (lf 8265096203806836424750) (lf 876635) (lf 876635)) (node (lf 130307833233580) (lf 8781496940485470027802) (lf 130307833233580) (lf 130307833233580))) (node (node (lf 101165808427158) (lf 3408255) (lf 101165808427158) (lf 101165808427158)) (node (lf 864788446912544936) (lf 125356808634426) (lf 864788446912544936) (lf 864788446912544936)) (node (lf 1549304248956256280) (lf 6936696422425988169736) (lf 1549304248956256280) (lf 1549304248956256280)) (node (lf 7852564533) (lf 9445777888822361391136) (lf 7852564533) (lf 7852564533))) (node (node (lf 52229017165839) (lf 878304192388087836) (lf 52229017165839) (lf 52229017165839)) (node (lf 35738222026781) (lf 900815593186639896) (lf 35738222026781) (lf 35738222026781)) (node (lf 1144036915530088606) (lf 8559982881516640485388) (lf 1144036915530088606) (lf 1144036915530088606)) (node (lf 139104127525053) (lf 122059750096976) (lf 139104127525053) (lf 139104127525053)))) (node (node (node (lf 1597579) (lf 3326223) (lf 9445732873716808532038) (lf 1597579)) (node (lf 8412526040113757855906) (lf 963886881576763476) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 141300197744817) (lf 9298167905236374257692) (lf 141300197744817) (lf 141300197744817)) (node (lf 1071983720075411622) (lf 1163278) (lf 1071983720075411622) (lf 1071983720075411622))) (node (node (lf 1171471) (lf 3211609) (lf 1171471) (lf 1171471)) (node (lf 97318390243469) (lf 98966650126366) (lf 97318390243469) (lf 97318390243469)) (node (lf 6375989263) (lf 9298023806540972556346) (lf 6375989263) (lf 6375989263)) (node (lf 139654017663206) (lf 9445723842328297963546) (lf 139654017663206) (lf 139654017663206))) (node (node (lf 120407194820755) (lf 12080734260) (lf 120407194820755) (lf 120407194820755)) (node (lf 516153) (lf 16644636792) (lf 516153) (lf 516153)) (node (lf 68725987057749) (lf 120955406614536) (lf 68725987057749) (lf 68725987057749)) (node (lf 136905641238713) (lf 8117360116132747804708) (lf 136905641238713) (lf 136905641238713))) (node (node (lf 122608365592719) (lf 1144021518205829148) (lf 122608365592719) (lf 122608365592719)) (node (lf 68723570810909) (lf 1117002668952191000) (lf 68723570810909) (lf 68723570810909)) (node (lf 70925010313249) (lf 8707601870102859120652) (lf 70925010313249) (lf 70925010313249)) (node (lf 141304358756543) (lf 103365904662576) (lf 141304358756543) (lf 141304358756543)))) (node (node (node (lf 1105927) (lf 3326241) (lf 8707908159957497610334) (lf 1105927)) (node (lf 15503581351) (lf 1035953271707844708) (lf 15503581351) (lf 15503581351)) (node (lf 9445602263833815416992) (lf 900825489865179176) (lf 9445602263833815416992) (lf 9445602263833815416992)) (node (lf 136904835915945) (lf 140747018862606) (lf 136904835915945) (lf 136904835915945))) (node (node (lf 115459056910483) (lf 3424613) (lf 115459056910483) (lf 115459056910483)) (node (lf 61026184060943) (lf 116559507521576) (lf 61026184060943) (lf 61026184060943)) (node (lf 1744981) (lf 1117010368754810966) (lf 1744981) (lf 1744981)) (node (lf 7315726417) (lf 129753110380576) (lf 7315726417) (lf 7315726417))) (node (node (lf 51129237069837) (lf 15436177510) (lf 51129237069837) (lf 51129237069837)) (node (lf 4362543129) (lf 136354877866086) (lf 4362543129) (lf 4362543129)) (node (lf 139103322218653) (lf 120955406614536) (lf 139103322218653) (lf 139103322218653)) (node (lf 17114816731) (lf 8781650068370359042084) (lf 17114816731) (lf 17114816731))) (node (node (lf 53330676293657) (lf 1116999921246863400) (lf 53330676293657) (lf 53330676293657)) (node (lf 139101174472885) (lf 7084261378811794538524) (lf 139101174472885) (lf 139101174472885)) (node (lf 1013431976714698912) (lf 8191147079233580695564) (lf 1013431976714698912) (lf 1013431976714698912)) (node (lf 70927023808577) (lf 8707854091473201627184) (lf 70927023808577) (lf 70927023808577)))) (node (node (node (lf 1188972292462395396) (lf 3522869) (lf 1188972292462395396) (lf 1188972292462395396)) (node (lf 128104447402149) (lf 94568200896536) (lf 128104447402149) (lf 128104447402149)) (node (lf 1035937878814244998) (lf 9150548923247225389096) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 16040943843) (lf 1261594) (lf 16040943843) (lf 16040943843))) (node (node (lf 14429659287) (lf 3375481) (lf 14429659287) (lf 14429659287)) (node (lf 26941189365801) (lf 138550008840236) (lf 26941189365801) (lf 26941189365801)) (node (lf 118211594469526) (lf 6936606350433440595976) (lf 118211594469526) (lf 118211594469526)) (node (lf 1666398940121808978) (lf 108862389141536) (lf 1666398940121808978) (lf 1666398940121808978))) (node (node (lf 121506572230797) (lf 963877532842246168) (lf 121506572230797) (lf 121506572230797)) (node (lf 9150449853405299277976) (lf 7822131139562495524888) (lf 9150449853405299277976) (lf 9150449853405299277976)) (node (lf 105784551419033653416149022) (lf 8781713103371979554824) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (node (lf 114852675792886373586534460) (lf 129754989428796) (lf 114852675792886373586534460) (lf 114852675792886373586534460))) (node (node (lf 864779649745649816) (lf 1035935128356700206) (lf 864779649745649816) (lf 864779649745649816)) (node (lf 4362592303) (lf 6641602571436743295004) (lf 4362592303) (lf 4362592303)) (node (lf 107598678076773038304280612) (lf 8191246158425383026700) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (node (lf 141304359002305) (lf 8781695117560772362300) (lf 141304359002305) (lf 141304359002305))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3293449) (lf 129757271130206) (lf 77978150488493595035746308)) (node (lf 125905692565667) (lf 1008911878976176192) (lf 125905692565667) (lf 125905692565667)) (node (lf 35738356162593) (lf 954873082634993692) (lf 35738356162593) (lf 35738356162593)) (node (lf 13208364209916567142438) (lf 6936669404126758780942) (lf 13208364209916567142438) (lf 13208364209916567142438))) (node (node (lf 1269899) (lf 3260743) (lf 1269899) (lf 1269899)) (node (lf 1417261) (lf 105563585773596) (lf 1417261) (lf 1417261)) (node (lf 1925339) (lf 8264979113515059462196) (lf 1925339) (lf 1925339)) (node (lf 1957999) (lf 122056126218266) (lf 1957999) (lf 1957999))) (node (node (lf 1269787) (lf 10201686040) (lf 1269787) (lf 1269787)) (node (lf 105564995944616) (lf 116561118134336) (lf 105564995944616) (lf 105564995944616)) (node (lf 6376087579) (lf 9445453616455050592264) (lf 6376087579) (lf 6376087579)) (node (lf 16712114357) (lf 1343524) (lf 16712114357) (lf 16712114357))) (node (node (lf 88521357615247) (lf 954848892238331932) (lf 88521357615247) (lf 88521357615247)) (node (lf 68723570860085) (lf 8264952076524132401176) (lf 68723570860085) (lf 68723570860085)) (node (lf 70925010329693) (lf 87970325725196) (lf 70925010329693) (lf 70925010329693)) (node (lf 9445872513899808129212) (lf 122060555403356) (lf 9445872513899808129212) (lf 9445872513899808129212)))) (node (node (node (lf 7158066364012550996100) (lf 3277077) (lf 8191345275000580702288) (lf 7158066364012550996100)) (node (lf 8412526040113757855876) (lf 1117009268907638868) (lf 8412526040113757855876) (lf 8412526040113757855876)) (node (lf 106115557105825) (lf 9150620974244193681436) (lf 106115557105825) (lf 106115557105825)) (node (lf 57731273498665) (lf 127552879132686) (lf 57731273498665) (lf 57731273498665))) (node (node (lf 81605370723245044522893318) (lf 3195229) (lf 81605370723245044522893318) (lf 81605370723245044522893318)) (node (lf 130304007577741) (lf 117658348077086) (lf 130304007577741) (lf 130304007577741)) (node (lf 15034097864) (lf 954873085050912832) (lf 15034097864) (lf 15034097864)) (node (lf 1144045712696983726) (lf 9445777885523826507802) (lf 1144045712696983726) (lf 1144045712696983726))) (node (node (lf 8043618172539944263818) (lf 12886040640) (lf 8043618172539944263818) (lf 8043618172539944263818)) (node (lf 1564857) (lf 123159530176596) (lf 1564857) (lf 1564857)) (node (lf 12839492374438441861204) (lf 140746616209416) (lf 12839492374438441861204) (lf 12839492374438441861204)) (node (lf 140754200461496) (lf 103365099356196) (lf 140754200461496) (lf 140754200461496))) (node (node (lf 8191210140627843104910) (lf 109961767116830) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 106115557187765) (lf 8412670144302153367576) (lf 106115557187765) (lf 106115557187765)) (node (lf 70925010214945) (lf 1146892) (lf 70925010214945) (lf 70925010214945)) (node (lf 1153061709118554334) (lf 120958090969136) (lf 1153061709118554334) (lf 1153061709118554334)))) (node (node (node (lf 9597689991) (lf 3408169) (lf 9445804950002544263272) (lf 9597689991)) (node (lf 26940786663433) (lf 1117019164512288870) (lf 26940786663433) (lf 26940786663433)) (node (lf 1630403) (lf 1008916278968844328) (lf 1630403) (lf 1630403)) (node (lf 128108474212521) (lf 9445777878926756741134) (lf 128108474212521) (lf 128108474212521))) (node (node (lf 5704687645) (lf 3408231) (lf 5704687645) (lf 5704687645)) (node (lf 105015240155279) (lf 136350717116456) (lf 105015240155279) (lf 105015240155279)) (node (lf 134155184283858) (lf 1117018065336205412) (lf 134155184283858) (lf 134155184283858)) (node (lf 7315529777) (lf 7305703374689027883040) (lf 7315529777) (lf 7315529777))) (node (node (lf 6241394717) (lf 16912572540) (lf 6241394717) (lf 6241394717)) (node (lf 8120639513) (lf 5829873772398985314328) (lf 8120639513) (lf 8120639513)) (node (lf 1135030266232520860) (lf 130851011411976) (lf 1135030266232520860) (lf 1135030266232520860)) (node (lf 9372081034554964132026) (lf 114361021104176) (lf 9372081034554964132026) (lf 9372081034554964132026))) (node (node (lf 10625756967207516225560) (lf 878304193461829676) (lf 10625756967207516225560) (lf 10625756967207516225560)) (node (lf 103915996946589) (lf 9150296715071022415900) (lf 103915996946589) (lf 103915996946589)) (node (lf 1153045214430625952) (lf 103363488743436) (lf 1153045214430625952) (lf 1153045214430625952)) (node (lf 8658067577) (lf 8707908134668730171440) (lf 8658067577) (lf 8658067577)))) (node (node (node (lf 110511187370119) (lf 3522871) (lf 110511187370119) (lf 110511187370119)) (node (lf 101716705222821) (lf 105563317338136) (lf 101716705222821) (lf 101716705222821)) (node (lf 128106595147913) (lf 9150611973642008690728) (lf 128106595147913) (lf 128106595147913)) (node (lf 8389501035) (lf 129752707727386) (lf 8389501035) (lf 8389501035))) (node (node (lf 14429708439) (lf 3473785) (lf 14429708439) (lf 14429708439)) (node (lf 3288719401) (lf 116559910174766) (lf 3288719401) (lf 3288719401)) (node (lf 8120885333) (lf 78074452492296) (lf 8120885333) (lf 8120885333)) (node (lf 2056419) (lf 127554087092256) (lf 2056419) (lf 2056419))) (node (node (lf 121508719763613) (lf 1116999920173121560) (lf 121508719763613) (lf 121508719763613)) (node (lf 105016045559963) (lf 900812294651707416) (lf 105016045559963) (lf 105016045559963)) (node (lf 123710025195679) (lf 78074720927756) (lf 123710025195679) (lf 123710025195679)) (node (lf 139105067180253) (lf 1704016) (lf 139105067180253) (lf 139105067180253))) (node (node (lf 1008911880453079192) (lf 878304193998700596) (lf 1008911880453079192) (lf 1008911880453079192)) (node (lf 8523341883) (lf 8486276978811053899804) (lf 8523341883) (lf 8523341883)) (node (lf 128108474425509) (lf 9445624755439914237964) (lf 128108474425509) (lf 128108474425509)) (node (lf 141304224751841) (lf 127556637229126) (lf 141304224751841) (lf 141304224751841))))) (node (node (node (node (lf 1335429) (lf 3244301) (lf 130857453863016) (lf 1335429)) (node (lf 125905692598437) (lf 1116998270033264704) (lf 125905692598437) (lf 125905692598437)) (node (lf 70922862469153) (lf 1144024266984898588) (lf 70922862469153) (lf 70922862469153)) (node (lf 131407277777063) (lf 87970459942926) (lf 131407277777063) (lf 131407277777063))) (node (node (lf 1206988891270258698) (lf 3244363) (lf 1206988891270258698) (lf 1206988891270258698)) (node (lf 33538393350157) (lf 123155772080156) (lf 33538393350157) (lf 33538393350157)) (node (lf 5436465223) (lf 9298023803242437673012) (lf 5436465223) (lf 5436465223)) (node (lf 8523735143) (lf 140747824168986) (lf 8523735143) (lf 8523735143))) (node (node (lf 85232590957988797898440714) (lf 10604339230) (lf 85232590957988797898440714) (lf 85232590957988797898440714)) (node (lf 103916265447589) (lf 126456722931776) (lf 103916265447589) (lf 103916265447589)) (node (lf 14832853147) (lf 90169080578056) (lf 14832853147) (lf 14832853147)) (node (lf 16443547861) (lf 122056797306916) (lf 16443547861) (lf 16443547861))) (node (node (lf 122606352326807) (lf 1008892087766876188) (lf 122606352326807) (lf 122606352326807)) (node (lf 35738221977645) (lf 9371783742546483036184) (lf 35738221977645) (lf 35738221977645)) (node (lf 6510338081) (lf 8117288045344570212364) (lf 6510338081) (lf 6510338081)) (node (lf 70927023726687) (lf 127558247841886) (lf 70927023726687) (lf 70927023726687)))) (node (node (node (lf 2483101701) (lf 3244315) (lf 9445732879214366670928) (lf 2483101701)) (node (lf 6912598055) (lf 1035945575126450262) (lf 6912598055) (lf 6912598055)) (node (lf 141300197695665) (lf 8265006123018195828766) (lf 141300197695665) (lf 141300197695665)) (node (lf 8121032805) (lf 8560081961807954444302) (lf 8121032805) (lf 8121032805))) (node (node (lf 95667109314694) (lf 3162463) (lf 95667109314694) (lf 95667109314694)) (node (lf 130304812884109) (lf 138549069316126) (lf 130304812884109) (lf 130304812884109)) (node (lf 15034097864) (lf 9150593972437638709312) (lf 15034097864) (lf 15034097864)) (node (lf 7449976881) (lf 90170691190816) (lf 7449976881) (lf 7449976881))) (node (node (lf 2214830107) (lf 14228217940) (lf 2214830107) (lf 2214830107)) (node (lf 1564823) (lf 123159664394326) (lf 1564823) (lf 1564823)) (node (lf 12839492374438441811996) (lf 8560081958509419560968) (lf 12839492374438441811996) (lf 12839492374438441811996)) (node (lf 8523849851) (lf 120957285662756) (lf 8523849851) (lf 8523849851))) (node (node (lf 18144022470681) (lf 1144001176099864606) (lf 18144022470681) (lf 18144022470681)) (node (lf 103916399665325) (lf 9150548914451132366872) (lf 103916399665325) (lf 103916399665325)) (node (lf 141302345490641) (lf 122055186694156) (lf 141302345490641) (lf 141302345490641)) (node (lf 1148555359906676926) (lf 130853695766576) (lf 1148555359906676926) (lf 1148555359906676926)))) (node (node (node (lf 10134610055) (lf 3440943) (lf 10134610055) (lf 10134610055)) (node (lf 57727112224777) (lf 1135043458626453624) (lf 57727112224777) (lf 57727112224777)) (node (lf 12027736550504854511682) (lf 1135017068535447592) (lf 12027736550504854511682) (lf 12027736550504854511682)) (node (lf 1049465172316979368) (lf 8117288053041151606810) (lf 1049465172316979368) (lf 1049465172316979368))) (node (node (lf 10182981059645553131524) (lf 3285391) (lf 10182981059645553131524) (lf 10182981059645553131524)) (node (lf 131404458745999) (lf 98967589650476) (lf 131404458745999) (lf 131404458745999)) (node (lf 1761367) (lf 8412724220483030745172) (lf 1761367) (lf 1761367)) (node (lf 8657707057) (lf 8707655924293503942688) (lf 8657707057) (lf 8657707057))) (node (node (lf 4093878285) (lf 702645114081869848) (lf 4093878285) (lf 4093878285)) (node (lf 12416622745) (lf 900805697581842456) (lf 12416622745) (lf 12416622745)) (node (lf 53332690034775) (lf 9445669789237164769288) (lf 53332690034775) (lf 53332690034775)) (node (lf 70926889492541) (lf 129754184122416) (lf 70926889492541) (lf 70926889492541))) (node (node (lf 123705863954589) (lf 1026927928967725100) (lf 123705863954589) (lf 123705863954589)) (node (lf 7084401006900703232156) (lf 6641584557038233780252) (lf 7084401006900703232156) (lf 7084401006900703232156)) (node (lf 15772459235) (lf 108861046964236) (lf 15772459235) (lf 15772459235)) (node (lf 8658067521) (lf 122058407919676) (lf 8658067521) (lf 8658067521)))) (node (node (node (lf 110512261243017) (lf 3522875) (lf 110512261243017) (lf 110512261243017)) (node (lf 128105521160357) (lf 123155503644696) (lf 128105521160357) (lf 128105521160357)) (node (lf 1044949476249747592) (lf 9297969755648862617644) (lf 1044949476249747592) (lf 1044949476249747592)) (node (lf 8389500973) (lf 8117360110635189665818) (lf 8389500973) (lf 8389500973))) (node (node (lf 2214797321) (lf 3375485) (lf 2214797321) (lf 2214797321)) (node (lf 4362477613) (lf 13423247412) (lf 4362477613) (lf 4362477613)) (node (lf 8120885273) (lf 6493947543058389352456) (lf 8120885273) (lf 8120885273)) (node (lf 2007157) (lf 9445669802431304302624) (lf 2007157) (lf 2007157))) (node (node (lf 990895282853224602) (lf 878288799225069596) (lf 990895282853224602) (lf 990895282853224602)) (node (lf 104466222637210) (lf 9150341748868272947224) (lf 104466222637210) (lf 104466222637210)) (node (lf 140202699612375) (lf 84671790792716) (lf 140202699612375) (lf 140202699612375)) (node (lf 141304224719069) (lf 1933420) (lf 141304224719069) (lf 141304224719069))) (node (node (lf 15235080355) (lf 1035935128759353396) (lf 15235080355) (lf 15235080355)) (node (lf 12953575611) (lf 6862999529118679597084) (lf 12953575611) (lf 12953575611)) (node (lf 134705812644005) (lf 8781587004781436207116) (lf 134705812644005) (lf 134705812644005)) (node (lf 1157564759124410592) (lf 120960238452816) (lf 1157564759124410592) (lf 1157564759124410592))))) (node (node (node (node (lf 1335431) (lf 3162383) (lf 140753461313646) (lf 1335431)) (node (lf 125906229502117) (lf 1144019867797536832) (lf 125906229502117) (lf 125906229502117)) (node (lf 96718788228421268019740704) (lf 9298113862040845713436) (lf 96718788228421268019740704) (lf 96718788228421268019740704)) (node (lf 1071984270166999238) (lf 8191093037137563779086) (lf 1071984270166999238) (lf 1071984270166999238))) (node (node (lf 85771370446980) (lf 3211601) (lf 85771370446980) (lf 85771370446980)) (node (lf 59927477723173) (lf 139648446742556) (lf 59927477723173) (lf 59927477723173)) (node (lf 6375989319) (lf 8412670159695316156468) (lf 6375989319) (lf 6375989319)) (node (lf 140203773485287) (lf 8781587012478017601562) (lf 140203773485287) (lf 140203773485287))) (node (node (lf 102814874558611) (lf 11543863340) (lf 102814874558611) (lf 102814874558611)) (node (lf 1098981675520925860) (lf 14228717652) (lf 1098981675520925860) (lf 1098981675520925860)) (node (lf 14698569883) (lf 96766150443016) (lf 14698569883) (lf 14698569883)) (node (lf 2039929) (lf 140748495257636) (lf 2039929) (lf 2039929))) (node (node (lf 87421577519247) (lf 1116978478823964700) (lf 87421577519247) (lf 87421577519247)) (node (lf 68723839311917) (lf 8412580072309605793816) (lf 68723839311917) (lf 68723839311917)) (node (lf 8657838173) (lf 8781370831999322030092) (lf 8657838173) (lf 8657838173)) (node (lf 141304358985951) (lf 129757942218856) (lf 141304358985951) (lf 141304358985951)))) (node (node (node (lf 9463472261) (lf 3178785) (lf 8560289170271767347292) (lf 9463472261)) (node (lf 15503532199) (lf 1135030260728823904) (lf 15503532199) (lf 15503532199)) (node (lf 9445602264933595545776) (lf 900815594260381736) (lf 9445602264933595545776) (lf 9445602264933595545776)) (node (lf 136904835916005) (lf 122055320911886) (lf 136904835916005) (lf 136904835916005))) (node (node (lf 221203) (lf 3318163) (lf 221203) (lf 221203)) (node (lf 1062952877965025420) (lf 98967321215016) (lf 1062952877965025420) (lf 1062952877965025420)) (node (lf 14698602707) (lf 1008922878186094676) (lf 14698602707) (lf 14698602707)) (node (lf 8657952849) (lf 114359947362336) (lf 8657952849) (lf 8657952849))) (node (node (lf 1946378253) (lf 15033524320) (lf 1946378253) (lf 1946378253)) (node (lf 4362543157) (lf 138553498501216) (lf 4362543157) (lf 4362543157)) (node (lf 139103053766869) (lf 8560136001704948105224) (lf 139103053766869) (lf 139103053766869)) (node (lf 16980599019) (lf 140748495257636) (lf 16980599019) (lf 16980599019))) (node (node (lf 53328528793625) (lf 954870334661230632) (lf 53328528793625) (lf 53328528793625)) (node (lf 139100906021037) (lf 9298167903037351002136) (lf 139100906021037) (lf 139100906021037)) (node (lf 123709890896033) (lf 140746884644876) (lf 123709890896033) (lf 123709890896033)) (node (lf 70927023841377) (lf 8560226095687728234544) (lf 70927023841377) (lf 70927023841377)))) (node (node (node (lf 13356032135) (lf 3244337) (lf 13356032135) (lf 13356032135)) (node (lf 89464347826477860678582280) (lf 1144052856904466556) (lf 89464347826477860678582280) (lf 89464347826477860678582280)) (node (lf 127007083520135) (lf 8412670153098246389800) (lf 127007083520135) (lf 127007083520135)) (node (lf 7449976939) (lf 90170288537626) (lf 7449976939) (lf 7449976939))) (node (node (lf 5838725143) (lf 3482023) (lf 5838725143) (lf 5838725143)) (node (lf 1071961176731410574) (lf 116559775957036) (lf 1071961176731410574) (lf 1071961176731410574)) (node (lf 118211661586583) (lf 9150593984532266614870) (lf 118211661586583) (lf 118211661586583)) (node (lf 13577380158383141290032) (lf 8191201133424225517600) (lf 13577380158383141290032) (lf 13577380158383141290032))) (node (node (lf 88521223397517) (lf 878297595049787416) (lf 88521223397517) (lf 88521223397517)) (node (lf 16711688377) (lf 9150287705672744402968) (lf 16711688377) (lf 16711688377)) (node (lf 69825364451415) (lf 8707863076682223829000) (lf 69825364451415) (lf 69825364451415)) (node (lf 114852675792889672658419804) (lf 114361826410556) (lf 114852675792889672658419804) (lf 114852675792889672658419804))) (node (node (lf 106113677893785) (lf 1144021519279570988) (lf 106113677893785) (lf 106113677893785)) (node (lf 9298010295745849426076) (lf 8264898035527627112476) (lf 9298010295745849426076) (lf 9298010295745849426076)) (node (lf 15772442787) (lf 129751768203276) (lf 15772442787) (lf 15772442787)) (node (lf 70926620958785) (lf 140750105870396) (lf 70926620958785) (lf 70926620958785)))) (node (node (node (lf 7379454317793297612932) (lf 3375425) (lf 7379454317793297612932) (lf 7379454317793297612932)) (node (lf 128104984289417) (lf 138548666662936) (lf 128104984289417) (lf 128104984289417)) (node (lf 745551) (lf 954873083708735532) (lf 745551) (lf 745551)) (node (lf 130307900350637) (lf 103364428267546) (lf 130307900350637) (lf 130307900350637))) (node (node (lf 88520954929289) (lf 3473789) (lf 88520954929289) (lf 88520954929289)) (node (lf 106114751783085) (lf 105565599039546) (lf 106114751783085) (lf 106114751783085)) (node (lf 8120967193) (lf 8191047997842755108872) (lf 8120967193) (lf 8120967193)) (node (lf 8121131061) (lf 8781641058972081029152) (lf 8121131061) (lf 8121131061))) (node (node (lf 1302559) (lf 878296495806578716) (lf 1302559) (lf 1302559)) (node (lf 137451705688218) (lf 9150359763266782461976) (lf 137451705688218) (lf 137451705688218)) (node (lf 1144037465621479638) (lf 7305604284502109274124) (lf 1144037465621479638) (lf 1144037465621479638)) (node (lf 141304224522429) (lf 129755660517446) (lf 141304224522429) (lf 141304224522429))) (node (node (lf 29140078370853) (lf 878307492936286266) (lf 29140078370853) (lf 29140078370853)) (node (lf 12819325103) (lf 9371756723147742019612) (lf 12819325103) (lf 12819325103)) (node (lf 1062977070778040484) (lf 8707854071681992327180) (lf 1062977070778040484) (lf 1062977070778040484)) (node (lf 1157563659344150720) (lf 130855843250256) (lf 1157563659344150720) (lf 1157563659344150720)))))) (node (node (node (node (node (lf 286727) (lf 3211529) (lf 130856648556636) (lf 286727)) (node (lf 95119098552483) (lf 109964250579008) (lf 95119098552483) (lf 95119098552483)) (node (lf 17114325151) (lf 7822284264148849655836) (lf 17114325151) (lf 17114325151)) (node (lf 61029942616135) (lf 9445777877827245113356) (lf 61029942616135) (lf 61029942616135))) (node (node (lf 221195) (lf 3162439) (lf 221195) (lf 221195)) (node (lf 8560118005452542083208) (lf 95667980976156) (lf 8560118005452542083208) (lf 8560118005452542083208)) (node (lf 12175328519692063621130) (lf 9150593962542034059310) (lf 12175328519692063621130) (lf 12175328519692063621130)) (node (lf 138554371817644) (lf 108861986488346) (lf 138554371817644) (lf 138554371817644))) (node (node (lf 101165338640520) (lf 3441023) (lf 101165338640520) (lf 101165338640520)) (node (lf 97318457409704) (lf 136351925076026) (lf 97318457409704) (lf 97318457409704)) (node (lf 1794139) (lf 87970057289736) (lf 1794139) (lf 1794139)) (node (lf 16980582645) (lf 8781713116566119088160) (lf 16980582645) (lf 16980582645))) (node (node (lf 52228882915343) (lf 864776899690758172) (lf 52228882915343) (lf 52228882915343)) (node (lf 68723839311931) (lf 7822203197156533583896) (lf 68723839311931) (lf 68723839311931)) (node (lf 1843297) (lf 8707556834106585333772) (lf 1843297) (lf 1843297)) (node (lf 9445872513900345131228) (lf 127557308317776) (lf 9445872513900345131228) (lf 9445872513900345131228)))) (node (node (node (lf 1335443) (lf 3178773) (lf 8707908146763358076998) (lf 1335443)) (node (lf 8412490009117514285188) (lf 1008922874092453972) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 141300197744801) (lf 9371954881531346681884) (lf 141300197744801) (lf 141300197744801)) (node (lf 1908841) (lf 114358739402766) (lf 1908841) (lf 1908841))) (node (node (lf 9961593097067773902854) (lf 3227993) (lf 9961593097067773902854) (lf 9961593097067773902854)) (node (lf 130304007577765) (lf 102265185058846) (lf 130304007577765) (lf 130304007577765)) (node (lf 7449731087) (lf 1135017069743407162) (lf 7449731087) (lf 7449731087)) (node (lf 131407344877742) (lf 8560289133987883630618) (lf 131407344877742) (lf 131407344877742))) (node (node (lf 120409073901723) (lf 13087703092) (lf 120409073901723) (lf 120409073901723)) (node (lf 466983) (lf 16913072252) (lf 466983) (lf 466983)) (node (lf 53332555767837) (lf 127552476479496) (lf 53332555767837) (lf 53332555767837)) (node (lf 141303956185273) (lf 8191147092427720228900) (lf 141303956185273) (lf 141303956185273))) (node (node (lf 7010483411371519295630) (lf 878296495940796446) (lf 7010483411371519295630) (lf 7010483411371519295630)) (node (lf 68723570745373) (lf 1144024266716463128) (lf 68723570745373) (lf 68723570745373)) (node (lf 8657838161) (lf 9445471633052583362572) (lf 8657838161) (lf 8657838161)) (node (lf 140204578824415) (lf 8707709976285125509168) (lf 140204578824415) (lf 140204578824415)))) (node (node (node (lf 1006706695) (lf 3195173) (lf 9445777922907221852254) (lf 1006706695)) (node (lf 15503515783) (lf 1117018065000661092) (lf 15503515783) (lf 15503515783)) (node (lf 581699) (lf 8265006128515753967656) (lf 581699) (lf 581699)) (node (lf 128108608430249) (lf 8117459183229922230286) (lf 128108608430249) (lf 128108608430249))) (node (node (lf 3557007385) (lf 3457381) (lf 3557007385) (lf 3557007385)) (node (lf 11142328850567662002214) (lf 123156577386536) (lf 11142328850567662002214) (lf 11142328850567662002214)) (node (lf 761941) (lf 1117015866312949856) (lf 761941) (lf 761941)) (node (lf 7315726385) (lf 130852622024736) (lf 7315726385) (lf 7315726385))) (node (node (lf 51131384569883) (lf 15436636262) (lf 51131384569883) (lf 51131384569883)) (node (lf 8120705081) (lf 138555109113976) (lf 8120705081) (lf 8120705081)) (node (lf 139103053717661) (lf 122054918258696) (lf 139103053717661) (lf 139103053717661)) (node (lf 17114816699) (lf 9445795905419894161444) (lf 17114816699) (lf 17114816699))) (node (node (lf 10625612834976808796184) (lf 1135014319756378152) (lf 10625612834976808796184) (lf 10625612834976808796184)) (node (lf 106115557073053) (lf 7822131141761518780444) (lf 106115557073053) (lf 106115557073053)) (node (lf 1153045214564941984) (lf 8560081960708442816524) (lf 1153045214564941984) (lf 1153045214564941984)) (node (lf 8658083937) (lf 8781641067768174051376) (lf 8658083937) (lf 8658083937)))) (node (node (node (lf 9740061028098481635332) (lf 3359031) (lf 9740061028098481635332) (lf 9740061028098481635332)) (node (lf 97318121824393) (lf 95667712540696) (lf 97318121824393) (lf 97318121824393)) (node (lf 1035945575395639430) (lf 8412724196293774934056) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 16846282987) (lf 114359544709146) (lf 16846282987) (lf 16846282987))) (node (node (lf 10671546515) (lf 3408249) (lf 10671546515) (lf 10671546515)) (node (lf 35737416622125) (lf 139649520484396) (lf 35737416622125) (lf 35737416622125)) (node (lf 122060220711062) (lf 76974940848136) (lf 122060220711062) (lf 122060220711062)) (node (lf 2056437) (lf 114359947362336) (lf 2056437) (lf 2056437))) (node (node (lf 121508719730843) (lf 1008889888743620632) (lf 121508719730843) (lf 121508719730843)) (node (lf 1531963) (lf 8264852997332330070040) (lf 1531963) (lf 1531963)) (node (lf 105785658228184424664121374) (lf 9445795890026731372552) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (node (lf 141304224768237) (lf 130854501072956) (lf 141304224768237) (lf 141304224768237))) (node (node (lf 1008894837821505688) (lf 1116999921649516590) (lf 1008894837821505688) (lf 1008894837821505688)) (node (lf 4362592287) (lf 6862963500321660567580) (lf 4362592287) (lf 4362592287)) (node (lf 13134568226422340206628) (lf 8560181039900245147660) (lf 13134568226422340206628) (lf 13134568226422340206628)) (node (lf 141304358969569) (lf 114362497499206) (lf 141304358969569) (lf 141304358969569))))) (node (node (node (node (lf 1106053) (lf 3326217) (lf 130856782774366) (lf 1106053)) (node (lf 125906229436579) (lf 1008913531800387648) (lf 125906229436579) (lf 125906229436579)) (node (lf 35738221944865) (lf 1026930676673052700) (lf 35738221944865) (lf 35738221944865)) (node (lf 131407277777123) (lf 84671925010446) (lf 131407277777123) (lf 131407277777123))) (node (node (lf 1155085) (lf 3342663) (lf 1155085) (lf 1155085)) (node (lf 33538393350181) (lf 13423050780) (lf 33538393350181) (lf 33538393350181)) (node (lf 1794187) (lf 9297996781644673400884) (lf 1794187) (lf 1794187)) (node (lf 7449960551) (lf 127553684439066) (lf 7449960551) (lf 7449960551))) (node (node (lf 17044376608787) (lf 13087473688) (lf 17044376608787) (lf 17044376608787)) (node (lf 1482805) (lf 117660629778496) (lf 1482805) (lf 1482805)) (node (lf 14967087323) (lf 90169080578056) (lf 14967087323) (lf 14967087323)) (node (lf 16980549861) (lf 108862657576996) (lf 16980549861) (lf 16980549861))) (node (node (lf 105014166282395) (lf 954870333855924252) (lf 105014166282395) (lf 105014166282395)) (node (lf 33539064438813) (lf 8412526029114077249560) (lf 33539064438813) (lf 33539064438813)) (node (lf 53332690051105) (lf 6936696424625011425292) (lf 53332690051105) (lf 53332690051105)) (node (lf 9335178535360133824700) (lf 127558113624156) (lf 9335178535360133824700) (lf 9335178535360133824700)))) (node (node (node (lf 1089541) (lf 3326229) (lf 9445723872015111913552) (lf 1089541)) (node (lf 1368103) (lf 1135023663659057236) (lf 1368103) (lf 1368103)) (node (lf 141300197728433) (lf 9298275991627431346204) (lf 141300197728433) (lf 141300197728433)) (node (lf 8121032807) (lf 129751902421006) (lf 8121032807) (lf 8121032807))) (node (node (lf 96217938911367) (lf 3244381) (lf 96217938911367) (lf 96217938911367)) (node (lf 103915460010125) (lf 123155906297886) (lf 103915460010125) (lf 103915460010125)) (node (lf 15034097864) (lf 9298113881832055013440) (lf 15034097864) (lf 15034097864)) (node (lf 7449976937) (lf 8781713113267584204826) (lf 7449976937) (lf 7449976937))) (node (node (lf 8043618171440365453450) (lf 13087801408) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 1515687) (lf 125358553464916) (lf 1515687) (lf 1515687)) (node (lf 12839366271999406669852) (lf 96766150443016) (lf 12839366271999406669852) (lf 12839366271999406669852)) (node (lf 136905574121656) (lf 8707709969688055742500) (lf 136905574121656) (lf 136905574121656))) (node (node (lf 8191210140627843072142) (lf 954870333990141982) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 106115557187757) (lf 9150539907251877609496) (lf 106115557187757) (lf 106115557187757)) (node (lf 123710025212113) (lf 108861046964236) (lf 123710025212113) (lf 123710025212113)) (node (lf 1153061709118554302) (lf 122057602613296) (lf 1153061709118554302) (lf 1153061709118554302)))) (node (node (node (lf 10134560903) (lf 3424553) (lf 9445804952201567518828) (lf 10134560903)) (node (lf 26940786647049) (lf 1135033563021803622) (lf 26940786647049) (lf 26940786647049)) (node (lf 1728707) (lf 1026930677478359080) (lf 1728707) (lf 1728707)) (node (lf 136904835670185) (lf 87971265249306) (lf 136904835670185) (lf 136904835670185))) (node (node (lf 10182836931263069306884) (lf 3424615) (lf 10182836931263069306884) (lf 10182836931263069306884)) (node (lf 131404458762415) (lf 138549740404776) (lf 131404458762415) (lf 131404458762415)) (node (lf 16376307922) (lf 1117019164847833190) (lf 16376307922) (lf 16376307922)) (node (lf 8657903697) (lf 7674638256163890004000) (lf 8657903697) (lf 8657903697))) (node (node (lf 33537319477261) (lf 16913031292) (lf 33537319477261) (lf 33537319477261)) (node (lf 94300641436780481642561560) (lf 6420169582758764707864) (lf 94300641436780481642561560) (lf 94300641436780481642561560)) (node (lf 1135028616763703452) (lf 140746616209416) (lf 1135028616763703452) (lf 1135028616763703452)) (node (lf 2072701) (lf 120958090969136) (lf 2072701) (lf 2072701))) (node (node (lf 10625756967207516209176) (lf 878307491996762156) (lf 10625756967207516209176) (lf 10625756967207516209176)) (node (lf 139100905971885) (lf 9371657643955939688476) (lf 139100905971885) (lf 139100905971885)) (node (lf 6913040483) (lf 8117414146134136815628) (lf 6913040483) (lf 6913040483)) (node (lf 70926889590881) (lf 8781695110963702595632) (lf 70926889590881) (lf 70926889590881)))) (node (node (node (lf 92919001325701) (lf 3309881) (lf 92919001325701) (lf 92919001325701)) (node (lf 97318121808009) (lf 13423018008) (lf 97318121808009) (lf 97318121808009)) (node (lf 128107132035209) (lf 9150620980841263448104) (lf 128107132035209) (lf 128107132035209)) (node (lf 7315742765) (lf 130852219371546) (lf 7315742765) (lf 7315742765))) (node (node (lf 14429642887) (lf 3539321) (lf 14429642887) (lf 14429642887)) (node (lf 4362477615) (lf 123156980039726) (lf 4362477615) (lf 4362477615)) (node (lf 5839167513) (lf 8559928836122088685576) (lf 5839167513) (lf 5839167513)) (node (lf 2056403) (lf 129753110380576) (lf 2056403) (lf 2056403))) (node (node (lf 121508719730829) (lf 1135014318682636312) (lf 121508719730829) (lf 121508719730829)) (node (lf 138001528627387) (lf 8264898033328603856920) (lf 138001528627387) (lf 138001528627387)) (node (lf 140202833862871) (lf 6493893502061884063756) (lf 140202833862871) (lf 140202833862871)) (node (lf 139105067180221) (lf 1802332) (lf 139105067180221) (lf 139105067180221))) (node (node (lf 1008911880453062808) (lf 878307492533633076) (lf 1008911880453062808) (lf 1008911880453062808)) (node (lf 4228243487) (lf 9297933718055750565916) (lf 4228243487) (lf 4228243487)) (node (lf 130307497681061) (lf 8117504218126684389388) (lf 130307497681061) (lf 130307497681061)) (node (lf 141304224751809) (lf 129755660517446) (lf 141304224751809) (lf 141304224751809))))) (node (node (node (node (lf 1597573) (lf 3260685) (lf 140753058660456) (lf 1597573)) (node (lf 125906229469349) (lf 1116999922857476160) (lf 125906229469349) (lf 125906229469349)) (node (lf 96718788228421268288241712) (lf 8265096193911231774748) (lf 96718788228421268288241712) (lf 96718788228421268288241712)) (node (lf 128108608413863) (lf 90169483231246) (lf 128108608413863) (lf 128108608413863))) (node (node (lf 9887652997285959254020) (lf 3260747) (lf 9887652997285959254020) (lf 9887652997285959254020)) (node (lf 59927477755949) (lf 125354795368476) (lf 59927477755949) (lf 59927477755949)) (node (lf 6376005711) (lf 954873084245606452) (lf 6376005711) (lf 6376005711)) (node (lf 7449927727) (lf 8117459189826991996954) (lf 7449927727) (lf 7449927727))) (node (node (lf 87421711769747) (lf 13087522846) (lf 87421711769747) (lf 87421711769747)) (node (lf 134702591025317) (lf 136352327729216) (lf 134702591025317) (lf 134702591025317)) (node (lf 14967070931) (lf 7674584199774221926408) (lf 14967070931) (lf 14967070931)) (node (lf 16443547829) (lf 127554355527716) (lf 16443547829) (lf 16443547829))) (node (node (lf 105014166282383) (lf 1008913529384468508) (lf 105014166282383) (lf 105014166282383)) (node (lf 35738221977629) (lf 900825488791437336) (lf 35738221977629) (lf 35738221977629)) (node (lf 70925010329681) (lf 8191075021639542636556) (lf 70925010329681) (lf 70925010329681)) (node (lf 14093889002893577404478) (lf 129757271130206) (lf 14093889002893577404478) (lf 14093889002893577404478)))) (node (node (node (lf 106501) (lf 3277083) (lf 8781695128555888640080) (lf 106501)) (node (lf 11342766243) (lf 1026943873429831776) (lf 11342766243) (lf 11342766243)) (node (lf 141300197695649) (lf 8265096195010743402526) (lf 141300197695649) (lf 141300197695649)) (node (lf 7047258153) (lf 103363622961166) (lf 7047258153) (lf 7047258153))) (node (node (lf 95668115988618) (lf 3211615) (lf 95668115988618) (lf 95668115988618)) (node (lf 846773498580074636) (lf 139648580960286) (lf 846773498580074636) (lf 846773498580074636)) (node (lf 14430150867) (lf 9298167925027583557696) (lf 14430150867) (lf 14430150867)) (node (lf 8657952873) (lf 96767761055776) (lf 8657952873) (lf 8657952873))) (node (node (lf 18143888236557) (lf 14228676692) (lf 18143888236557) (lf 18143888236557)) (node (lf 1368215) (lf 136353804124246) (lf 1368215) (lf 1368215)) (node (lf 123709890978005) (lf 103363220307976) (lf 123709890978005) (lf 123709890978005)) (node (lf 8389615675) (lf 122056797306916) (lf 8389615675) (lf 8389615675))) (node (node (lf 35736342749213) (lf 878296496611885096) (lf 35736342749213) (lf 35736342749213)) (node (lf 103916399665309) (lf 9371909843336049639448) (lf 103916399665309) (lf 103916399665309)) (node (lf 123710025113761) (lf 127552744914956) (lf 123710025113761) (lf 123710025113761)) (node (lf 2105473) (lf 140749300564016) (lf 2105473) (lf 2105473)))) (node (node (node (lf 11208351879) (lf 3457327) (lf 11208351879) (lf 11208351879)) (node (lf 57727649128457) (lf 1144050654123114616) (lf 57727649128457) (lf 57727649128457)) (node (lf 12027664488512300269574) (lf 1144024267790204968) (lf 12027664488512300269574) (lf 12027664488512300269574)) (node (lf 1117020816129196200) (lf 8560009910810986151962) (lf 1117020816129196200) (lf 1117020816129196200))) (node (node (lf 10182981059645553180676) (lf 3375473) (lf 10182981059645553180676) (lf 10182981059645553180676)) (node (lf 855780697969049742) (lf 102266124582956) (lf 855780697969049742) (lf 855780697969049742)) (node (lf 6376054855) (lf 9150593983432754987092) (lf 6376054855) (lf 6376054855)) (node (lf 13577380159482921549904) (lf 103364830920736) (lf 13577380159482921549904) (lf 13577380159482921549904))) (node (node (lf 6241361933) (lf 878287699444989976) (lf 6241361933) (lf 6241361933)) (node (lf 16711622837) (lf 7822122132363240767512) (lf 16711622837) (lf 16711622837)) (node (lf 69825498701911) (lf 8560280116893024223240) (lf 69825498701911) (lf 69825498701911)) (node (lf 70926889361469) (lf 140749300564016) (lf 70926889361469) (lf 70926889361469))) (node (node (lf 106113677910169) (lf 1035935128222482476) (lf 106113677910169) (lf 106113677910169)) (node (lf 9298023808194401697964) (lf 7084306414808068325404) (lf 9298023808194401697964) (lf 9298023808194401697964)) (node (lf 15369789603) (lf 120955675049996) (lf 15369789603) (lf 15369789603)) (node (lf 70926889394241) (lf 127555966140476) (lf 70926889394241) (lf 70926889394241)))) (node (node (node (lf 756688309476966532) (lf 3195197) (lf 756688309476966532) (lf 756688309476966532)) (node (lf 128104447385737) (lf 125354526933016) (lf 128104447385737) (lf 128104447385737)) (node (lf 127556839325832) (lf 7084387488397454164012) (lf 127556839325832) (lf 127556839325832)) (node (lf 68726792429613) (lf 8191147086930162090010) (lf 68726792429613) (lf 68726792429613))) (node (node (lf 270361) (lf 3391869) (lf 270361) (lf 270361)) (node (lf 4362477609) (lf 123157382692916) (lf 4362477609) (lf 4362477609)) (node (lf 8120967253) (lf 6936669400828223897608) (lf 8120967253) (lf 8120967253)) (node (lf 8389599349) (lf 8191345248612301635616) (lf 8389599349) (lf 8389599349))) (node (node (lf 8117414157133615939724) (lf 756690508633669660) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 137451705696443) (lf 900814493674995736) (lf 137451705696443) (lf 137451705696443)) (node (lf 122610245099679) (lf 6493947545257412608012) (lf 122610245099679) (lf 122610245099679)) (node (lf 141304224719037) (lf 1949806) (lf 141304224719037) (lf 141304224719037))) (node (node (lf 124255955353763) (lf 1116999922052169780) (lf 124255955353763) (lf 124255955353763)) (node (lf 12953575599) (lf 7084360458003596869660) (lf 12953575599) (lf 12953575599)) (node (lf 134706081079461) (lf 9445669791436188024844) (lf 134706081079461) (lf 134706081079461)) (node (lf 1157564759124410560) (lf 122059750096976) (lf 1157564759124410560) (lf 1157564759124410560))))) (node (node (node (node (lf 1597575) (lf 3211535) (lf 9445669823322025230406) (lf 1597575)) (node (lf 125905692565637) (lf 1144021520621748288) (lf 125905692565637) (lf 125905692565637)) (node (lf 96718788228420168508112928) (lf 8265105201110486532124) (lf 96718788228420168508112928) (lf 96718788228420168508112928)) (node (lf 1071984270166999206) (lf 8781388847497343172622) (lf 1071984270166999206) (lf 1071984270166999206))) (node (node (lf 94567463469188) (lf 3244369) (lf 94567463469188) (lf 94567463469188)) (node (lf 59926403915789) (lf 92369580261406) (lf 59926403915789) (lf 59926403915789)) (node (lf 7449731143) (lf 9298113875234985246772) (lf 7449731143) (lf 7449731143)) (node (lf 131407411994799) (lf 8191345245313766752282) (lf 131407411994799) (lf 131407411994799))) (node (node (lf 120407060603027) (lf 13087637548) (lf 120407060603027) (lf 120407060603027)) (node (lf 134153036562613) (lf 15034024032) (lf 134153036562613) (lf 134153036562613)) (node (lf 16846119067) (lf 103363220307976) (lf 16846119067) (lf 16846119067)) (node (lf 8658034793) (lf 6936768495413189017636) (lf 8658034793) (lf 8658034793))) (node (node (lf 105014032031887) (lf 1116999920441557020) (lf 105014032031887) (lf 105014032031887)) (node (lf 68723839311901) (lf 9371810764144247308312) (lf 68723839311901) (lf 68723839311901)) (node (lf 6510321697) (lf 9445453618654073847820) (lf 6510321697) (lf 6510321697)) (node (lf 141304358985919) (lf 140753058660456) (lf 141304358985919) (lf 141304358985919)))) (node (node (node (lf 11074084997) (lf 3211553) (lf 8781650099156684619868) (lf 11074084997)) (node (lf 11745419427) (lf 1135030264486920288) (lf 11745419427) (lf 11745419427)) (node (lf 9445602264933595545760) (lf 7822203205952626606120) (lf 9445602264933595545760) (lf 9445602264933595545760)) (node (lf 128108608659657) (lf 127552879132686) (lf 128108608659657) (lf 128108608659657))) (node (node (lf 10403111059) (lf 3342687) (lf 10403111059) (lf 10403111059)) (node (lf 1062952877763625100) (lf 102265856147496) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 14430134419) (lf 1026937276695609428) (lf 14430134419) (lf 14430134419)) (node (lf 8657952817) (lf 120957017227296) (lf 8657952817) (lf 8657952817))) (node (node (lf 4093878299) (lf 15033983072) (lf 4093878299) (lf 4093878299)) (node (lf 3825639465) (lf 139653010145376) (lf 3825639465) (lf 3825639465)) (node (lf 139103053766813) (lf 8781496930589865377800) (lf 139103053766813) (lf 139103053766813)) (node (lf 16980599003) (lf 8707854084876131860516) (lf 16980599003) (lf 16980599003))) (node (node (lf 53330676293663) (lf 1008913530189774888) (lf 53330676293663) (lf 53330676293663)) (node (lf 139100906021021) (lf 9371954879332323426328) (lf 139100906021021) (lf 139100906021021)) (node (lf 141302345474209) (lf 96766418878476) (lf 141302345474209) (lf 141302345474209)) (node (lf 70927023841345) (lf 8781587024572645507120) (lf 70927023841345) (lf 70927023841345)))) (node (node (node (lf 1122313) (lf 3391797) (lf 1122313) (lf 1122313)) (node (lf 89464347826477860678565896) (lf 85772107743256) (lf 89464347826477860678565896) (lf 89464347826477860678565896)) (node (lf 127008023044231) (lf 9150539916047970631720) (lf 127008023044231) (lf 127008023044231)) (node (lf 16040960235) (lf 7674584209669826576410) (lf 16040960235) (lf 16040960235))) (node (node (lf 10268893331) (lf 3539313) (lf 10268893331) (lf 10268893331)) (node (lf 8781505959783715618958) (lf 123156845821996) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 122609976533143) (lf 9298276029010826690656) (lf 122609976533143) (lf 122609976533143)) (node (lf 1007733) (lf 8560136014899087638560) (lf 1007733) (lf 1007733))) (node (node (lf 103914654638235) (lf 864774700667502616) (lf 103914654638235) (lf 103914654638235)) (node (lf 12416524441) (lf 6346391613663047041048) (lf 12416524441) (lf 12416524441)) (node (lf 52232909938719) (lf 8781650052977196253192) (lf 52232909938719) (lf 52232909938719)) (node (lf 114852675792889672658419772) (lf 120958896275516) (lf 114852675792889672658419772) (lf 114852675792889672658419772))) (node (node (lf 123705863938201) (lf 878300895061114926) (lf 123705863938201) (lf 123705863938201)) (node (lf 9298023808193998979228) (lf 8412471988117571960860) (lf 9298023808193998979228) (lf 9298023808193998979228)) (node (lf 8634112179769926238370) (lf 130851279847436) (lf 8634112179769926238370) (lf 8634112179769926238370)) (node (lf 8657838145) (lf 8117459208518689669180) (lf 8657838145) (lf 8657838145)))) (node (node (node (lf 900812294652502150) (lf 3408193) (lf 900812294652502150) (lf 900812294652502150)) (node (lf 128105521160329) (lf 139648178307096) (lf 128105521160329) (lf 128105521160329)) (node (lf 876623) (lf 1008916279237279788) (lf 876623) (lf 876623)) (node (lf 139104127639725) (lf 8117414153830718210074) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 101715631349897) (lf 3539325) (lf 101715631349897) (lf 101715631349897)) (node (lf 106114751783081) (lf 13423296570) (lf 106114751783081) (lf 106114751783081)) (node (lf 1549291054145634328) (lf 8559982879317617229832) (lf 1549291054145634328) (lf 1549291054145634328)) (node (lf 8389566565) (lf 9445723845626832846880) (lf 8389566565) (lf 8389566565))) (node (node (lf 18144022454287) (lf 810733704162213916) (lf 18144022454287) (lf 18144022454287)) (node (lf 1548349) (lf 9297933715856727310360) (lf 1548349) (lf 1548349)) (node (lf 1008928926708973726) (lf 7674539165976971395084) (lf 1008928926708973726) (lf 1008928926708973726)) (node (lf 139104664527069) (lf 130855172161606) (lf 139104664527069) (lf 139104664527069))) (node (node (lf 55528357437477) (lf 954870335869190202) (lf 55528357437477) (lf 55528357437477)) (node (lf 12819325087) (lf 7084387479601361141788) (lf 12819325087) (lf 12819325087)) (node (lf 1099005867797004452) (lf 8781641047976964751372) (lf 1099005867797004452) (lf 1099005867797004452)) (node (lf 3162371) (lf 140751448047696) (lf 3162371) (lf 3162371)))))))
set_option maxRecDepth 524288 in
private def p39835 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x24d28c2c1b5121945e61f981b322f2460e2218335020945ae8b58910a2f30fcc7ab835d06b6440473b8949121a1ee44a8856f224b13d449c5101a3062452705c08b07ee44921f9d17107e624b2439c08d011245e46bb81511ce90fce3f987eb0f6e460c0d9808d011224544a889491c1639dc1f987350dee16c43cc8901120a240c47c88f510e646140bb9101122224a41c9918782220daa8c2c37f0ec21d7c33a891d078e0ebc488892902760daa8c1d1710366023404581a90ae2460c49c892d07f21fcc0d3894901c213d44865183836645c48af892ca3030234045917586620cb40d3515f811a022c8af5171836645c47ab87bf22ea448c4a85175a2ea24528b8c7b722ea45c40d9808d0112022c48a91230352154c4a8873522fe0fa43cc890d120207041a28903122221f40bb837f082d45fe04681b3011645f607081a722f70cb40825179826e04ec6e15177920624028bad171081606cc046808902fa05cc6cb50f9a1f2105a8b8d1710b621f547ab5171a2e245ce48a8e77811a022c7058e7702fe38ca705c08d011606040c28e0aa2e306cc046808b224606a42d88f570f7e25428b7c3610e5545b62868187022545ae0b6892d121a0d6c8339169866a110a8b3c1e10881459640888f11062458e05e8112a2c31c2c86c515f87f2110c19881a6a2bb044c8add0731021456632790bca2af03b425b84e4a2ab100c16b8337034d454e44588e31041454645a88f11135220e441888511fd15ee0d9808d004a008c00880190116453c0d4857b080e069c5da893d038a24328a7c915037e24f28a6c91503762432430c8eb10c121c6481887092b306fc4ac514b837607144d8514984720b5c1968282a28f100c16b51458a8a365a897c21707a9365e488912f122935ae046808b0112365c6b981871ad524861738920a28724b44a487c512a1450611e8620a2730fdc89c513f8e1e0d641e28217063944f62f586f2a2770d8487a513984720bfc16b4a578c961caa51cca570f8e28e289bc3f9088544d611c82e0a2331bbc3c550bb880a1a9a50aca150fb61f645064a41948242ea88ac7d92231420e12c832b2106212a520d115148144860ac8d8090cb1004890480190022192899c7db125944c639d87aca25f06dc49650f38a8a0784879512d878a0d44895c713063d43ce046808921e544a648188e4a24f25343e8892c90a32374428512588860cbc16b5123811a022c2b981a8a24302343a3837ca23f36346d9813b1ae9290650e87dd1481447644088e991d623a288dc70f0f1544663e08a40a22f06f44d551158f861f145065101811a4402889c73b0f11444642888dd11d9443e1a8831e835b217c47341a983520cd40d6510d8392442e409910991e620fa873c40721cd441e389878aa20b20044415103827a37e2880c3f506e9439e046808b01da439a87fc70921f60cbc39550fd8e1a0d5c39550fb8ba6188287cc87f10bf23e442f48678e8e1ec2401c80310ce0caa87bc881109f23ac42748cb9206232a87ac7070e55236e46e88daa1e70f2c0bb50f18e2e0c82877c08d011205ca876c4050f660b2c19c50eb8e761e1c155878a942b28543ef8a38a1d303c419c50e78af606c2872c7470de53d567d987531f5936a67aa829f1b51294e5298a570f7e2852871c73706d14386465890310950b7639d87ae85b70b6c19982dca1bf039408350dd96f219cc5dc50db83e20922416c8d51059436625b84cea1af14540954791831e062c19c478d8f221b9c3c650d58e820dea869c0e521a312dc27146038e1231922fec7110f1d111612085db0c3d042e2fe86e90c05040e085833102051106222832d0881433e3bc87fd0a920d84866c70b0e5d432e1968333050d43263f590c787f61ec2862c041215110d621a84250671027e04482b30082027a861c35905124306199843ca17f0d743984465889a119285ec3610e6142ee52b8a390f96285285cc35906be07b2269c4e3066a1ec2265c4cb0dd6134a85bc6e70dde132242bc2a5013d0a2e46e8856850b0a14197828a98cb0d843974bb581c2037c2bf848f00592ece5d98baf176a13ac5dd4c6386c61cc262fc3630e5d316662c8c6518d213ac62f4c5998b2318c2768c5a98b313c427b8c5897672ea45d984ed17552ea627884f7175142d604580b4a1670914858c5d30c3d42be3848728a15b138c37787b090b7204c479885aa157022c05980b500f601e4076840306be41b2854c089013d429e1a8843ea14b205c851c8d51161428601a825500c9427e0158023213b197c249509b8a2e1bca84cc77f0de5425e32f8684a12b012c849c2c52111424628d8492909300e442480938106024a847c24f211b0124032508b8e0e1cb2844c0850151421e00e8015210b09f403d488791e2221a841c90310cd42061fb82e0a0ff09bc03d507d81ea072283dc04b015141be203873b20dd41e6408907791e2207283ac0fd067141ce4788830a0e320cc479881e9093081440a88e3109141be2b987e30f6141b611e8338a0d710043a38378a0d3082410c802ca0cf0d6c0ee8104a0cb0f9c0df841ca0c71a8c830c2450c49417e34b8235058d31be314863718dd417611e861ea0b718a42e785e4a0b30394271505784f609a419c505580b6119a829c33d0702105a828c5cf0c15084e103821300592e4619e83451721) (ReplayFast.packedGroup 6 0x224050409b8112026a231c44d08c5177e22885de8167022c059409d81120272301c64b0c0522ee46a88baa2bb020c09e80bd22ba025a90cc513243148e607f827900ed48de26b848708ae224c4798888a46b0b2486d40b18116063486b81eb003602fc2118433016248ce1648338a2e3143c2d9917081b710cc91740a9809602142238807103e22240318065014e02a422b80db07de08c4841522f809e48ba918c423059e0c2a917c0510671464e0449192a10746240318349210548b628785b30afd48a60199228a1c3438412c51a7811205ac8d3522b89de018a407c87b101d48a607c8062810309f403fc07f001e0202913c5bb096548963ad8530a44701248c4522181f6167c0e7521f809247da116c275067108961168015044902d6045805705a602d290ec70f0f1d486e0ce8338a433144437951e182ee2a1213fc27f067121b6195888510d920ce4798832a213073c456d109115922c68f088b0a42f196432b85d30c49485639187fca3fb022c28d81a123f9484e9098d8f1af204ec6e75213a42604dc0a88e7ea4273b6c0a28e509b570a646d5521184ae01a2907c807102723cc409520d842a0a12905c4151ed148262278492a40f0124902c03323ed480e14c8f649fbb3f4c3a98fdca403283c50f87c3142d47fe287854aa3fb04ac00d80b2a3f71d143d8518d806246328f8c3f923e206ba8fcc81311e6201c8fbc0fb00c535ce6b9814f0272054c6c04d73a3ee056c0a38d72a3ef36540a18e54a3eb2c6c58887c3162d47ce2d28530a3e30cc421d495988062562467c8eb119d47be0aa81591bdd47b60f581e706b610f28f5c00f118147a625b86f2a3cf1c9c19c51e5803a089a460c01d044520ee460883aa3c703ec53651c9a392019a8f0c8d51015477e263852ea3bb03848aa51db81f601a28ecc13723af06048eac59520f9474e29791d1a33a22728e7c35b239b10ec19a8106a39703448e4c807105323cc414480991c6202403451c7866a10ea42ec80911c621728e2c8171086073a8e1c0f701a1470607684e49057238c41551bf84720b628dec25701f201a60198068a37703d424091b9838e20c641888f1107946de1b18338a247143c891484590f6211205bc08b016d46d620781caa36702f406751b18052124a8c1c5b9230546be3d58580a35b1e8435451ab8e820dda8d4c4510de5469e01e809c90ef23cc43b51a586b610ea8d1c58d0a6146862e084b2a2c716d4259481b90f6206a240c48108fa458a8cfc04d2169210e46a8842a33b23cc456519b8a1e1e842d88580a3331c443c45195811246528cbc08b232b0134059519382d602728c8c0310125463e30986a6a31b0244408881311e223cc418880702260014032518b8e4a1bca8c4c03100c9459609b916522bd20de46a8836a30b166c2d48ee8a3071e842c0476b8ed61ddc379518185460c0a8bfc427086e0ce28bcc25715853bde2cd85a91ded45ce2cd8e3aa2e306642bf502f914622cc255847d0a5d40b6816902f0b22166c820502fa05a40bc2c49034a05b164c2d3859d2059028e0108013014545ae8368464a2bf020c01b81490121455603d807906be04128a7c193032e0ce28a6c23320a1452e1af8108a28b12342bf513381d2138a433c40110cd296e1de87410f11294e39a87bb0d321e5a50ec355063d28665298a5b14321ee450e4a5b8f8a1f4452d512980c6207640e88f11009449e198832d036144968938948a24716cc2a65117808e440604990f3902623cc4038062913322642434e77812626d625589b3903621ec45149b187fe0dd24afc3fb0879254640a8065121b238c404487392921f3c49e457b85ae091435243f387e62534439857b03660f2c4a8844090e721cc2bd81b3136224344a8c95f0af606cc3f2895122d526c64af83f3091e453c4d0495f87e62534439857b03661fc4486d15f122921ce2bd81b31cee257c48881b9036a21cc49e890d0b620d6c8c1495f9cee15ec1f9895f036625444a683cb0fca11024afc57b07e643cc4a64951891e16044af857c920344a448048d391e6234a2bdc57b12a226c40d9808d0116123c0d4857d01da460449e892d038a041448649b187e625344d88951011a06cc04581a90ae246042bd89b31eae1fb44a49125121926ce3db908b228526c68bf895092cf0234045915492a315ec1f981b3011a02244b389b112a228648a289aa92a33d5c1f989510f8a45344a48bb5129926c64b38f570af6123c2c08e77136226ac3e589b492cf15ec247896703660234044916b1b2e16c40b9457ba22e0fcc0d9857b224626cc4a687e3220126ce0d9857b22460fcc89987e30b6a39dc4d9513387e625347ab8bb5226625228a2ce77220216bc4398173130d445e2bd81b3224645344965101836645142e64bb586c6422a4b3c58122d5257e046808b07f2256607681a6927324e4506914b12cd24e649c895912bd24e60e291168af715ec49643f387e624f48808bb5127224325dad16b22020fcc0d98bb4a2d706cc046808b035245ca49cc08b036602340de891507f2069c07684f312712ed61ad8bb50209453e2a68872976b00940118011003203945da510187e606cc49e892d229e07148c0890d21df038408243f387e645c449643f3a2020fcc8b881b322f246148b590ef122145ae220916b12220f0c2a189250196)) (q (ReplayFast.packedGroup 6 0x4e3e1a08720a71b0cdc16c5351a6a2435a9c4d38901a14e2e2a6854b0e221cf43795389800a018a9c3c0bd26854e163a384010f5d4e0e0b2809ca70306848ca537f914e1d7a9bec2ad21514dee44a888ca66306142c79330a6f30124019921b251647da9bbd0a3090d4dd694c9321104a22ca992c04726494dce019804723ee201c402883320ee4c928eed1dd00f14dc62758456a6df05fc91f536d808e4cca9b5c88b10694da612085db03ed237623188dd08c909fe07684e684d709ac13f5367a61e22229b2d3610a5d4d8e09b850d0302159445b88b91066222c089800508ad48ce059923321694d8641788b285a70b4c16a8338a6bf0134925535d89de07229adc1a3034a0ce2919c40324654d6601f804d20fd4d5e25f84e4a533163c94c535582fa238a9a9d34b243d49b690f8049093a135c9365351833e4d3e249812f0e920dda9a6c50f0a914d2e403881324914d2626d84c2a62300c4988921ea68f083c01646e590ea1b929a2c32d03554d0e0c093418a1a044a95ac149256a47da927c05500ae0ce290dc49f249d45360cf921aa1c308cc870914ca67f240c098533d8a1605fc089933b906207228fcc04723f120de285817f106e044a99cc01d04514cde907921ea387131c8e15335889a4272999c1850b2a4cc6990932f83924cb64218822a657201483b9320a653017419c5321894a4c82993c10314bd4c960bf8481014d4c8e05e80d0a6430614053531f87fe0dda98ec04b094205fc09b9079814e41e4048531b8cbe42460469090a6330ffc8d5531784aa423298ac35502114c4e07d924ca623201c987c81322bd4c3648691f6a61716342965309807a0272983c2b30082026a982c2ad01414c0e4168816a60320ac41a52ff8522024a966c70d25994bf60c388c4a50f00fc94352fb8e1a0c7a97cc4d725d94bde252818701554bd60cc9196a5e7135c0fd92dd25d94bc605a914f232d4bbe2df854ca5db127c3038454a5d7204c04952e98cc64b9e33086f2a5cb1c5c19152e3817a04f445e52e18446089c2fb831ea5bf116416186050d4d4b7644588aea5b7135c22b5099892615343319098a5b34864379866309254b16045865f0be64b1296bc86b116d4b5630f92d38de2138a8c7c65f231d4b46932881d00c14abe25292aea59f07cc30885dea59b0d5c39652cb804e089a958c291049e4ac491152c986ae0c7a963c45922a641ea962d16525754b0e8c8920f231121260038848a583063405c52bf8a3a1bca95ed15d05a202d40cb8193229e415c219830a919b233444b85e4a5771a0c904c77f0eda486490486f2a5730ff48d55279827a49e295bc04921e700c40ab80f921e6024295ad20f01214ace32f82a70d094ac69079190a55f061c05352ad8ee61bca955c7790d0546ee15391baa553207c4098094a54f1ed43fc52a58ffa1fec39d87b4a54710043a387b4a27b17c489e52a18fc21e2a94fc0b300aa0ce294ec03d215149962539264a5371c6450e51bb807e09bc1839231061a0b2c83a91baa5331424297507581fe41d2937c4df01e107ee284926e801b07ec00652979036024294ac81101214a4e2f98684a5231594947c8bb11194a36388878aa517221c402528980820a9404d528784ee01da942c4bb01894a0e0298078a5031e842be527f817a0504089527d81ce03ac016527ba0ee029a41bc8371046029a93cc0bd022549de0c7812f24eb0ddc8d586ef0dce49ce267854ea4e31bc430044618c261182937c5890a5d49b6402888708ad49ae44988aea4d3003c0595267a45e01da932c0472125498e24686a4a4c31ed43fb516583e6459292fc43903d9497613e830aa4b707c4016525990ea242a92bc4850a61460e28d9182a4ab1e843fc5251a0e6142c9288112a4a7055c04a4115a0e6142c08a9251801621a2927c60708b1492e01f924aa49b011c031524b84de01da06dc42301b549260188090a48f0b4485a5245a0ae0c2a921c4d711d5490628688c4a47f011c05351bb81b601da8b6c29923212ea614c8ba8a2cb17b430785dea2bb0b4405b50ab808e4222841c0590171414e30a8248975300dc04949038e8e10041bb48f9830e22f447bc005014d23ce309846491e3099c13c833891d7012c22b48e380b202ca470c0312105237602690aa91ab021c8b248c7826a46ea462c03722b9230e14b8daa917b021c8b648578112215a45ac4fd17510456043811488ab111c22a4459888e1162089c087022502ae04280aa815b021405640a7810a029a22bc44708ad22161f190528123020c04840958106025204bc083012d21d644288748fff23ac3ff487b91d62312417c87b105d209643d882490d723cc435484791e6211a454c8dd118d229e47c88f6912f23e446148539206214a1a7c8bd069d21e645e8878912b2354454489391c6229a445c8e3111521a64788868801b23c4006489191e222d2372c8e10dc9121e44b848690df2254243486b9126121a434c891090d0d3e437834e865721ac19547ff90d20caa006c7ff001948f6046808b035148ee0ae809ca0f71284042907a94a70fc45295133897e44ca52bc36114ad43fe31e90fea1af023486b412d811a04b2094c08d025104be046812e826302340984467889a119a230c44d08c102e604580b8a0ab113482a4b91868e2e42095c08d0255130e22784c28143) (q (ReplayFast.packedGroup 6 0x12c47580a709aa5182a73c04908b112be2d784aea9cb00c40a89352a9c703b427154e18dd21342a6fc5f30d1553760c688e2a9b701e423180e522a953660a892978a624a5c45954d78186130aa6ac5b50959534e0cc88e2a9a3456c04854cf8ef61a2aa66c429299709b418654c98a1e16c49de545da8ba0252994c05b26514fee0b293faa98f23e440852b5808e4ad2780c5ab0b263c02a4fc5ab039d32461fc81ab066210fa5c4d49f1712032464849b5936a0242648c0c719212e265c48b52973311342494b5186222d425c4cb89019a2e62a62c05908c5530e1ad843ea983039427254bf866a0cb408454bd912e239a8d8d1b1025d2a4e54c8a9109da2a4aa5dc04709364fa69f48062a973227c25554b7801e4ce2a5ac047220300c488054b3953213dc54a531f825e4c7c09554b1892a52be2d484aaa95b009c11454ab8b3212aaa54d33900ed529e07b8a70a94b0e0c57954a3894223aaa50ca5f1512032c548549f96a62fdc0658c06a93b126c255480990122052a4dc187247d52660aa94978536025aa4ac573080e1ecaa49ce1b1c82178c71f549182de026aa47c4e3176501460f88489091e00fc028802ca91b0e6c1d0838f191131c6638948917ca0e045f4548b806e00cc672548998e20e141c58c72a8d751ac629862f18a1521e1539410a90b011c93d80649f3b3e741508f62a907125c63bc591095531c65f38c71072e31da90acf2f1b913c2e3ba921498f33c2c63d8c75070231e2785cf0b18ee0e346394f0b870e0e646384297852e0a4c7855481827e39c206fc0e301be00b2a3fc49b211144a624d804722524222a3ec63b159151ee2f18dda91f341cc83b84a511f151e62f5921899af335c05e8e90a8ef03a401650f78c32119a7d3c71906413c7e150829f1e3d3cbe7978fa705363ca2797c29505223cba6d2c28f1b493316073802c99871dd438a8550920b1cd4a0c8761114e24125d2c3e505d608c487b4ba19742330c5d184f11749330e27a84f3198d2e866618ba109fa3312a3ac49b015502b602584a10159329e1d2838b194d51ce5bf867116f54e3e37e938ea8e3200447f546f91d22362a36c87111e951ae31d8631199d4bf67478e3f1bb64bf480552f7808e019266ec05b08c9335e7488fd9201a390409f92f719a741c445e4bb3976622d4668ccd109e613bc66b4cd199a613e466e48b589f622d427a8cd0a8d318fc87d54678c1e4862a32d4650c6e18ec666546598a618d4627545f898e517aa31c1a1232d51860be857ea8bf055ca1a945da14a14baa2dc509092e21aaa2cc04b08b1515e20182d8a8ab166c2555373826a4dcaa1dc81320ee50ec048545389ae16246685451807a4df2a27c16f289b0aa4050544b885a0c22a24c16121ad511e28d81910afd49fe285927ea88b131c0fd544388d612baa20c795184d50fe0c680b2a87b06348cb5277a4ee04aa470c031008e42ac053918900c60fbc06c82e504622382a1dc001014d50e62559437913a204ca1ac03702ae0242a19c04908ad4c9607a8135017a0344413907720e64c92a18c00f003614540b2812f21ae026c2a683ff077a46aa87bc34321ed31963278c64a85f091430f50c98e7615bc864542d8a3604b2a15c02d047e0ce287bc25d21ee107239ec73d0e7e124a1f8c3f10f2d50a6007801d0455509e16a9425832e02daa11c46d00a623caa10c16b0a95507e3fd87f90e0e3192a0ec5bd0965506e02c90b4a8331cd43cb44d38dce1bac2b784d2a82f0f4450e54158e262872a09d1510ac5504632f8686a81f1cec3d851a38a12468aa06c50f0925502e01c829f01254f0622393c0a8134f1c83d54078f421aaa4d9c15113664f0aa02c4070f69500e26192e690af010442b5401a28a15f420387aea7ff197c34140b182c202c29fec48d0d094fee28a854a909b416c44b884ca7f31c8488e8416a7ef16c4940530fa61e22729fac81b205d4fce01893f182a202429e8c03127a14fbe01993ed892a4fae2d4921f27d34efc25553e782d64c129f2c515025d4f8e4869228a7c30124914527ba4f62012296c1450a1614ba243c487214614b2973c68b0d0a1cf497353df84e20a9c18653dd865a46aa9edc037027a02f40488811102a221c415845726e213cc068537783f614249bb53d9833207aa9ebc7790b7e15349eac48d0d054f4e3788668a7a3024c9e6c813279a227425553cd8092204440a8887121a4f329e7c0f901a14f3603184f308ad4f2e21c830ca793168c0bf93c589364f1425553c7904a228a9e2c89b20ee48fa9e1c5a309554f0690d865d10dd4efe40788a2a77312549dc52b580624ad29dec7790a914bae8d58130a447125401892eb24454eee445889e936726cc04852238092201c4449222a77301240488811102a221c486922388b218c491153b783324572181d15d05a2453c219826d06054c36019930ca76b0d5408253b3a0ee4e8a9d8c65f0d514e7638b939ca5af4b5c2b253af8e820de29d6c03524d94eae26b8564a753092c18353a7a466068e0d180b2a74b174c37953a380961284053486f911621ba9d0c595030a129402584d70aca22fc9cfc82526414e7610e831ca6db03ec9b6539b8f421a929ccd1950806467a9cbc1a523294e5616280aaa63304bc98c812a91bb014c46e5393807a4e0a849c4a721254e463a985a50a69) (ReplayFast.packedGroup 6 0x58ae2338476ac5305cc1ea562781da0ce2b12c3d702320f7ab11c77b281d2ff6183830906b20a1a5f8cbfd0d322fc2b10c78502da448a662c04d011623c40398cc4ac3f10cc186561d8e1e17fab0dc4290619586623784b0ab53170c0f553c1893e4f0241bc13b106d4cf609d933ca6c712749b14115810e0452928c08724a153b637f95a8a7f30bdc9fc44198fa21062a46c49d29d94e7e250939ea9135234a4453b980624ee2b02c2a72c0942162379084835b0d040d64a278266289aac0d0af2b01565e3e69596a4871284921532580664c9278fc2991e3d22d607988b4ac2f0b44353526f80b649ba949c2a7252556d61fc95b4a0a318a4828559586825652a85c03f2a1551662509458a22b0fb488a51838322460a517c3c3145d564e1e29592ac2b1fb45da4fa786aa3e9aa0bc713282d4596332916494af1c2452b561396922c6c3e88b4aac2310b4186560f863e089283fc05308d641fab06c4690961581613e803f0be60894959822703e207cc34587792c1a0074b02560d88da18949668652ac0b581403e560b8b6e12cab04c51502c21532b03c1d9289158165da8658ac070fdc16f5601913a57fe2d4949cabfb1e14af555fb8a121592afcc46b096157de0be8130a2a345442b350bba1761a92ac5c03f2b1557d60c7842303d557ce2e9864120b957c64158840abdf00f404d55ed892a539aaf5c51502ce153aaf4c15f06da063c09455e78322146c0af812aabcb0ad485455e3800a20fc41480d0abc3165426b849d0ac955562d784b2a12b012c2509555212941fe01f907eabbf465ca2b919eabbb1ba438486250ca9576e1b1872cabb32274aebc49b28a957562d49534a9b700f4029846b29b548ae9158456aba714e424955d1a0ae0c32ae7c4970b1612aaa55c497295557360239320ab97124c8d4c44f23514cae023932b23ed57269c681aaa6a3059428a8089013a004c00b9350a70f04d49c355c7819a2e2a159c2b30d115716817880f105e4e22ae1c0f5264704d499142058e161ca2003c00704094f4624a93d0a7530b0c9d455c1888e142424e8868ab7f1a9c35584070cce15cc3d855bd80924b6aaddc0491022221c96d53f58b3650d40ab84c727e922f60c284a50b1e142445e55b989364f0a9f1c04727c6424a9e0c08500964f02adbc1d900f156d60eb94c2ab670ef495c525987da1ce41b492590f2d06b6aca81ad271d56c6934809ca4b7113402e925aa5b7127496d55af81ca041276ec6a10925394672881871db956b639b8760ab571bfc39b86710ebd484e04680891ae735cc9095051846a1a5c82855a9873a19dc3af55a78df218e4ad2c34b0e41568e248808b0af60b6aad0c0ed0361567e43890e2ab3b0bdcacdc7db1ead4fe61a1863b0dfa1f6c9fc559987fa0b5aacbc6f70c761c8220cc3470dee0e1c39b841911061d7aacac6fd0625564e1a895918e260c72ac7c7ef06ba422a46fd10511bd56360458e10ab1709bc11355898e0e1ca2ac3c4050f6556161fe837cab070ff435455818046004496690bd045155fe38390eaaafb45dc3cb557b914e239aabcc405281d55de4bb863b133955d63be854ca22b1ce43cc4a39a22a28e29a5c031008e4d2c03255738e324362ab8c3530e2e085c190556f88d223caab5c70d2ad555b61fc843e927306cc91e8938aad70d5c397556986ae1c3418e52df89424b7aab3c4912acb0a9c3434a3d8f621a92517c719221d289e5178a3d0a56289aab1c77b0d0d5056046808902e2077ca0a8178aac31e14343555f83be1522a0ac48f06aa05b418f94150e321522517d55f0a4e14a4517555f931a14944d0555d889a113ca60555b927e24f4016495f86ba1fa44af51cd86b607748e65559803602caaabc71f167555568a9921a917f2c9463190bd00fd22f645f8564815b061c45e90710159554e1e38440aaa3467429853ab8a124eaaaa7c1510129553601f831504e6088aaa5c03d2a1d3f667ec82951bb955260b7932caa8f059404d554582b6025297fc03925fd550e3c186f2aa7f143ca9f51bd902a24348de518d81064632aa0c31504ea088aa9fc5af0b0154ee0aa8096a7c74f8c41048c7827e05fc20780f5118d526e252949aa65b0104a9d48c7918e071c996923eaa7b010415790a8a443103c0a99220aa770abc04d5539829a41f2a9bc355063554d607b81c8aa6707dc016553180a601eaa97c2d1233d54b6025921aaa57131c57651d1a3a214c2a94c48b0059549e168941a997b166c2638cbcaa4b1c3450e527ba4f6018aa91c047240954860bf8e90a3cb003c8f2551f803a11142325317806a4c5aa8ec49f29cd2096025921b111e20942539088aa3711aca8cc05308c9545e2e9861c917f22fc41280a6a5174a2c0335515a61a227a846c049211a4a2c90d48c58a162312a89c0bf031604aaa88c3530635543e0b4809aaa1b0164479550b84c607c41115509a14a0252a83c26f061954162fb85ef0de5540e0ea88e2aa03126424b900ea9ff0fac43654fd86aa041aa7dc0590c3211928d8c08d0a3e0dc48d848eb894223aaa7cc5a901f652eaa7bc65f281a47ec24952df809641dc44392df211153d618c86f2a9e70ad405054f1809a53be8ee9196a73f490c025939f111d53b602484d72522115aa75c50b0276044aa74c1530b1e142491254618b4e12aa475c88720ee)))) (q (q (ReplayFast.packedGroup 6 0xeec1864f7d82ce5a12787cf7d053e3c3a820c5a320815ec66048c250f7e309abd7c7892f5b1ba433457ab87322fbabd4c51502e15e9e1ad8104af4b04c40bc4ee1951a1f2454e4e838e2a132437885fe9cb33b84741814f1cb158d62ce9634ae2708949659712a9d709b4130833891ef05fc47b94eaaf4705f493d57a1876204c27b1c29b1ec53f967f286bd1ed15e7e029846b08c55e760b6842d05561e141ef96472ae25842bcdc2a72f215e6624a84aaaf2f001496d57958186133abc9d42b04860ce2bc8c2710be659b4a6f578f860a5e261979788af1b2e6423b578b8d161a1484b830d060e1984ac790610ca55c462d79710af130cb417047918f2204aabc3c27d05565842973c2ab0d161e0497353cd892a4f32bc2c2ab299d5e0e246854eaf032274a57577fa3f20242bbec49b27515dee3ab8534aef3129493d51ff8b5e47fabbbc2450ca5500e9fe9402aeeb11b423141c38372070c93d57738ece1bcabb8c7850d114ea697b93a921555dbe44d9460aedb0d8c082576b860e0c341fb843529855da6966872d0e1208a2bb3c3392eb60c2cbb2c3fb0d515d8e1ff81aeaec31da43fc575b85965d6ab00c8132c015d7e217830caebb150c265575b859e0ce2ba4c05507f25d22bacd07b0d2e5162babc12f2eab030c3795753a0ae0c1aba8c29f1d615d3e845872d0e16153aba6c42906155d2e23496f8ae935b8c1145747901e493291fc4690959445e0498813113a204483b849b222e48fc0de949cae8b221c408574381f616acba0c1372e7f07248858090ae7b059c86b567d80ae59f2b9dc7ed25995ce62178304ae6f1ee40d657358936227444d889f102641dc4869249247e06d492657338f2647d43e287cb16755cc601f9644a4bb10e492e570fae1e4972b97c15f03c95cb64439432ae575b7444d572982b6050c74c57278a42124ab92c43906115c8e23b84b0ae3f1edcb8f86c3206d5c8623791970102076425a50ad8c26118466e86a5217642b2b8fc6af0d6240e2b8ec717143910260c78408ae371bbc3c357198036118ab8bd32909be119ab8ac1551fc149ee023927aae270ee409757118a1e23aab87c307085a0afab81c42d2e055c3622d8bb2ae1707bc07081eaae030e6456a48f38c2623cc66e970120ad5c2695f8130ae0f170425a5705865e0b82a98c46d2a615c0e151830c8beb17d4389822491e7184c479865719ba017439383392e030b3c3d186aaadff196432b85d30c015bf60a891f38ea647cab7dc51502ce1532915c04924555be62dd84aca69b16bc9a656f7827a0242b7ac64d08f55bce251967aad231654b48535d89d64d72b78c13703915bbe02696c725e1599628d96649dc3050c09b8ee0acef0584b3b56ed87ea0ecc8d556e784ae4232a68c13729a25b9ab75c1710aa15ba61228622adcf04dc9a156e58e1e1802480c9010f2d5b8e1a88338adc30a4478c42af80820abab6fd41b048a515ab6ad6d524755b76251963eadb703e40a080d0adb316cc28791aeadaf1a8c32956d5801e50faa87d3bb25b50abe157950eada744b411456d186ba194ab67c18d28915b3638b831ead974a6c18f87130aa15b268998466ad8f00fc07f9636ad8b0fdc21e54e987ee0b628d9c13901ea0c448d948ad8eb622b2884c58f29d2054c88451b9830246e49c356c388c65b0631f8466ad7f183c35256bd881e5aee07b967ead730fec3d956b78e920deab5ac61b08cd5ace2799432ad631e9c3a656af8e4a194a466c5cf119a182a2afc55f10d55ab642281caad5707c4114538d866a4e32b54c3f9078e10eab53c6f10bf15a963d085b10ff55a8e1cc81acad4302fc016569fa2221c82b4ec00329d55a6e41580cead3300f498490a902de0ae2b4bc337065e0412b4ac33303555a4e139826306715a4626b967aad1f038419c568d87fa0b62b45c02704455a2609c91b4ad0f0b54841555983425564098452f8a1614ba456c1cf115a14d2297c13b0a5d5a1607080bf21ad08b6132822cad0702fc098568182ca14542a7567f8296073ab3ec61521b559ee0c0850d0ac959e60b296778a2a04b296bc5090b1e4b5ab1fc0872c7d515e4719457283559d61fc843aace7058c0d55671809a016423b566f859a02dc1fc83089cab04f40a481571ca94d1e1109346acdb0894896830ca597004c965566ba0c211a430f5669825e030c9744b41968218bc5a150a5a14a025a0d1c0550345599e28581450a6159960d096638172006c0985661889a11d4499565f885a0f7ab2ec48d0d0d596e02b9232acb30b3405b565780b2238c0c99232acab01642335653831a04b2b28c15702aa3b6ab25d64b1e35593e16681970171237646e807eac9b10b421c8f68ac970a6c7b35649886609ec186564785561e143454f038b1616847814cc582ae3be246ed41b059a238c026827911ba01cc232846301da41b246ec27904fa506c16682c911c61134a97804d11ba589c233844519895916238807aac870aacab0529982a24a62b20c4972c7f143443453a7809a4e9ab1ec5a30b323e32820c5990b5a4102b1dc1a1016558e60b0818d2ab2435ab1bc27300ed4afe28f92beac6b1c7c282563388f61192b18c0170056088ab17c717063958b61eb815f06f9585e37386ed0bfd4a7e8a7929e81d70b4432f9617248e1aa41838309016e03ac203835920d9) (q (ReplayFast.packedGroup 6 0x40129d4c1450121445e01893a9051a445ac20c4bf01d20312c1fc70b0e5960f656082ef157560ee32f8f76b0730fec1fa874cb06f035427c80ceb06b0164232583382d24c1a855c49b215560c615382710be60892c17c16929e560b632f940cb057135c49d5829850601dac13c03301f244a257bcb0315ee0e3459e582582ba4c22c11c929124a0e0449648d791ae518436c4acb8c5e18ec565544b8556512ac10cb230d2a2ca2bc0c06f00d600b2604d78125fd06f601e95e4837303ec53141b5837206f40da8c0883732e6c0dc8b52ae6b2bcc57e838d163150ee44e943b11354ea624d80312e6a4ea425581c324916076c0e889b2b7119b68ce849b010a168c09d850b10d619b4298581f826a5752c0ed07720e623dac0dd60122bd4ece9d98810b0331d6c59953a98062126c408881520ee24349d453eb892a4faac0bc0f514c16056168865f0d4d26d601b89b4b0270604286948caa2b125402495152785604601994f8aab3146caac54a7898e529a605cc0b071a2ffac07c7032b5960362d48b10b0172c0c57b8381162160265458a8907022a32c03c2b50135601615582710be6537c1e88224aa670164226808b298a119489986172a65600e151878529bd60062f892d8afff0cbc199843ea68704dc9a157fd826e39f2bb0c4df09b6184430b9760adbb20f40e45343a0e65b740059342a87b054ca1e57fb8ffa1fe439387a506715d8621a85b11e161bcc3ce9760aff3138c9e9c6ef27a55fde2ec861eafeb1c5c3795355a6aa0722bf9c14d1bad5fc638a90d8afdf053cbc08094a8f317c4a3c57ed826e3a2abc5c2710be65e2ab20d6411d7549d60b293830a2a004c095812f07fe49d2b20cbf101ea09e4b2057eb886a0c32b65c3552d955fa68968304afcf068405c510181f24402bf2c51b034215fabecc74f0a694fae01893eaafab1de4345468f8b321a3abd4d7a90aa15f3635e8d4e893f127c26b95bd0f2a5f0e44688bb0ac55f0628d81a102555e46205830ca11b00d4846564188a6040c2398a6ea3e7142c09d91f2a11b0954846552f888e1424437c86f2b794a2e15481630141486e02482552516486aa58c34b04b1525e0ac943d8eb614d29d3c4cb26d7131c538535f8a12523297cc71306452fc6690827997e24be413c935f01fa0134b639232a6c7027c7ba52f984f209bc97c935f009a36b494482a501660384833830ca6b3215c6d652f9a5f212a413c93632faa4d6477753638d664be697c82792f221abc7ba52f99ee609e401f804d210a3db2976d15f10262274a58427984f22fc2969c15724a64906be6881697e354bc7bb4bed8286188a347c50d030204dc04184a329a2024400588111122590434885668c4700e4a4b4279809a188cb27868f007a09e4bec80768d1f0134311964f2fce467c8cb82c9032641d4478807f08d63dac6d68623232e05f4a1e92f52fca3dc473292f90a1a4dac93c44558d1e11524cdd2411d1d188e4cd862328a23dd24cdcbf10d5e3dca46ec44503ee4b4c23345fb8baa19a437385fa8c4736b4bf38623096211ac7b546239d765f9c8cf82c92a5e2fc422986232fa2465c16688dd01163dcc97681a328c64e9c478899b051a586c7ea499b8c0e3dd425995550ada39540b9899b17da2f84249867d0c6e30a2976cf7325da0a347ea8f751ee212cc26b85952f864d8cbe08e64a5db4bb47b857e7afca1ae47b657e597e23dcabf1d78101255f7603b832f21dd237646e92d79e1a0a7c6d648dd97e2237435997dc91bb2fc4a97919f232e0b2496b846b2a36531446e861f01ca1bc4271857109694b5e5f8919702fa1abc96b94632aaa5f9296bd7e325ad5f966ed90032e8b231474752ed8292135c04b974525d94b5e32e92d6afc7489c35786b1202d4b5e6ed8fed1dda402c8018083088e127c96b57e1939608044ea57df8dde1e22beec6af1ff15f6683a82c9233d2fc65f894512fb23dd2bdec03b02965ef2beccbf1009a00f484297d78d663db2be7c0052f7b0c44067572181ca139a5f8d7d70d665f3c7ba8dad2e423db402697872a5e4bd4b27827d17e20b2483a97d92f7a5f6e35e8f78afb30134b2782c9253d2fc613e830b08662fc27eacf5905363c325f8d78706360134b2792f504fa54bc05c8307061649740be818d051a074c3d98fd502aa2fc418886bd1e793f567ea92411cf95f3ebe797d7ac323db2beac499261d5e064099780afa70aacb0d57d1806e00ec6d057cf9b5a5e5e24c967b9d764c3e98794ae9173135c0c0967b0a1a04e445b88b91066222cbcb811284f3099c13c804d2c9e4a7abe6d0a328895ef621c97bcac3b114424586872c3a1a12be0c7852c8e57ac38a97c8a5af135c96b579bad0a05ec0955791af82465abb5c35d17654d66bcd82a726b211c4a0d82c9059a5e44bb557cb9ba204e46cc57c98d0e1a2c33085feaf8f04f473f57c587be58940b957c38b8e10bcbdd97850ef6180cb0b9260af834d7c13782a701c25e9c18655cb8eda1dfc33f95ca9ec73d8c78b572f831a5cba88cc6eb22315efe1b28338af7b1c9c1b283230dce1c4c9305791af224d7cbde8470aed709bcbc8935f059211c447180e12ed55ef647180e1299a0ce2bddc2ab2ebd5ee607081aaaf6f04c4095815f06ed5ed6378861eaf6715c427155438efa5bea3b8c7712a855a16098812b0762) (ReplayFast.packedGroup 6 0x16148a286a1080a16d43d758f9807239da2cec59d0ea6599aaf1c1852666578cc37550fa7b6543abbcc1852ef163de85d940eb1eb197c05a82d1302a51a405b86a920de1a0a963c04b09424b1ac79c729215e1c1c34151c5a7e605448e258f18cbe059428a82ad01464c64343466d893605fc41b80a7001619b440f5395830a4e52c77d3a329461564255476584221d9211bc237005963b62a084cab1d71be431a8720b1d31d0c3d6509d81164272c73c8e301660154273574f86ba5d3ac07c54507961e3237ec6fd271e4dfe9bf88e6aee75dcc97487730be21a2abb9c6850d0e17c42f597729a33639c792980f1a31639ec738fc3049e355ac73c25104aa34c2c72c5e32005638e2868181251d22e624e88b8b1c3113423b4e519ca23bb2b93c63731b1175e2eb81f6994332841c08cb691a71bc437685208cf346744698678a5bb4b74ade552f893a54ba2eec02b03ee1bc437685dd2e4d312631886291891507ea0f830a98db18c46364ea7830a05fc75355abab561c82635c63b0c5e18d463558dfa8de1c82728d8df1ddd384e7288e12b1bf178c75a46458c8a4502484c69512116376346906088bf44cc016845f01de139a484c7970db6236c48458db80be0422c6cc2011e2d635e199832d050163560c39484b03b126cc0e419b832a066cb4958d38d521a941228620a97f52fcbdc58d1806249b2971c3f9087941c697190712935633e96e9444b15f02f42858033315d4e269f988151056243407a8149098e4e22c66c14d2b89632e475848d25bd63260c2986eab8f1c4486c4b5596aa0324ae34b5596aa032c5fc58c781ee4c8ac62c2d5017131ee25d84b9025d31d6486882b271131ce63a8c73074e0e8464a4c7398ea31ec1d28c7298eb0e6c1cf839718e9630e46788d8ab5751bc36d48838faa0e1c20b88832b55630639b875f317f51b41b5476586a656423b1c7630dbe1d9220fc3530671106e31f90b0864b107c192841a991f323c1c483a30742300a647d8bf17ea0e9c64758bf87220e3c5fd4c8987460e4464458bd882e44749c74da99b523c22c5dc383073a0e5464758b980964c86a5593c72641423e01a908eae3f5c7cc5bc24f301f095c78b571f9a7a344e1288d12a677060499d567d871a603a91ac26124690996132967cad531b24b8f566b83a65aa2781c5a31e05533615194cc99a30914b35441987c6106245ac8b519a150862d99420b13317bcc4c436987da0da2b6cc19b2db162d60079382ab2f0a9ca6f53578696565a074c0e926ad02a625080a8a69f02349a7516ba65245aa9c4c03327114e2e246938ab1671d0c24958b1a92a561c05b521b806a486a8fcd1f927e562be26391df26c25b6a8efc59b23bd62b6019859b01f252eac55c49718ef226c63b58a9900a48a2c53c031279a4922c52c9030b0550862879420ae5b012c3d092c78d521a941618605258d4eee24d93baadef127428696f722b620442ac972ca4f31274024859124f1628e2c9850d093d0026252808520ee21a40049320a84f02d4a13929ea6774e1c2cc813501ea4ceac50c71f1661627e2da8f60b13b204caec58018bd66002c4dc031279962660f998978c326122c4ac7792cba4bba9f4c5a3006603d49f45753a48e0154168966f2ea54fa624a93e8ab8b00cc2cd80f92b89624e85d82d6b123184c99a988f8d4a42ec8fd54e18de25382c46c04b21e5484640e9210a72b129c9ca549f882a03eca4f4cdb80b602fc23180ed21ad32c619a82d6995f32bc65887d519b532be3dd87c9195d5b8614c96e0ab6f465c02695b695c32b943388ae09f6f3edc809901b0da23eca7dbd88d1f621b0c7db588d8d961b1c80b588b898e3eb2a3dce711f5e061c7184cbf9b4251ec65f5889880a1ebac43d47b1b41621612283389e5f004c00d807a9e3f3c7c7975883803a005403d588185220a6479f587f9b320b62c3ec4c71bad61ee1fb840303d9584eb0987c10f921eec65d587985fe0d64b6258779baa012c6b85875853e0a64790587385263682c38d127217161be2ca9534a6630534998586d830e49fc83893a2a48350d40ab9240901f0124ade888f101e48a2c35c79514fd1a7e34f82452fed4dd694c815126ea22cc000881b27e15786284859128bd543e09e89b4a4f3543c255515b806e49e48ad96f6a51f4b6c94795e0a973222ca5c53bb8b2212ac9dd9242a5df1de49775869acba1532c33c001029a00148e158658a3602345cc5863856a5242ae2c4c72b8923deb44883f107a20cc83b88f6b0c30cbcbfb585f80a61194af9807ab0bb0e340d6585b82c647f2c2cd63b0342556402b968d016d51260c89448b0af06842c052558b7249529d2c5170a3212343d094110d0a1a943b993a4b0ab0ad4c29c77b282161460188096a65b058c99645db8482176c310525782fe4e8a33cd2570cf14a4625284d72522528ac27c35d0e121fcc39656a38fa25a8aa44d489052a0a4479654899f4a0a6c7904c71898e3f4a5ffcc7129122ffc5fa838317ed2ffe1ca838917fd038e07080e3016535e66e781411af161368168b35167613b4596584bae662cfac24c6610bbd4a16073811725093f967b486cf1fc9455e287928122ae466a6ccd0b5080602ca662d849198a3662c24c14d029237ea99cc03f267201f21b4c73906d1611e2b58492b08b1de4a085843898e))) (q (ReplayFast.packedGroup 6 0x2cd6a7e806d07860f142a88fa7078200fc59a8c2984c6374a59ac06d166a4ed25f0c105166b108483a4b2dafda3ba2580c06d085a0412293c527320924d60a0813d1c0123ee0ab94352606035a130c06d078a0f04345406d86aa0984036953704c6041a438d55b129213dc49a406da25a01b2294c92305da246a1b5c4f7129501b61aa92fb06d614a4c838b0706aa01b413083330876078cc8384f7160514a61b5835500da0984199843b03c62f8421e87b703ae14a4295870107261cdc61888fb11ea23a4438831f0e2e21d458084f71866569c61d4b0180da0d5413083330876075c559487587d6461a294c35500da0984199843b03c62cf459a836ba5362ccc1aa806d04c20ccc21d81e325362cb45f0835500da0984199843d0f6e10ec0eb9907253614a45808c3919520fac08883930e6e0dac43a88ff063e1bd46184b0197c214a41aa806d04c20ccc21e87b70876075cc83929b0dee30a431d87b70a521bdcad288e7114e2c04618c3932b5930a66188c4307d604441c98737317e56b25f0d52500da09841aa8333087607740f1929b1ca62a52319c999128200b2316c6330c5a30aa319c63317be18ac5f046338c6618e461450db982e1bec6114ef7809a02e21f8c69907e1394e7298a909b573d246d58f649cb32a6c54e87b91531395e1728a829af31924ab5426184c201b494d8d790882078c0ee8a91259a52ca729c4f7153135e61aa917f0209333654a8a810ab62a72636cccd18d909861aa96cd04c131be6378f649997164477b4cc5998a313c77481391d1533167e98e7d02763b5a627c153028e394a130c1332dc60fe4130990725360d5418f912d2d961bac2938c4f025250b4009809d20b22adc7b081551bf1313e09996cb2a6e63fc51c45278266313c2934b3982aa3d2259ac4f7168d2ade59a8b39156e155c5564c259ed23d842cb8f5c967315642ad8b38944f02cc16b499587f206aa4c9c3552d990406080899c84370174b5a420b8f9a3092080c98d09ee2652036c355020e086c1aa831f0dd6031438b870d24263314a9b8101253601d4038806d020a108c513907505fa082c86d88c3132600b44c8c98d133a13b44c84cc5843607740b888572a6d086e1aa821b02092f3e13c8e3e84370d5418f870d0dce1bac8968101320e078c21181d703ba10e4a1687b120b22f3c66790108203086cc838355026635e46658e572f9654dc18f81012f8e331438b842329d63962be5c1332f95395e09997cb1996086c72b81e3322136166c28dd1028e37eac88c1332d9628e2c87c14f0286394abe3c3552d965b360f181049cb304a496595369ba707c41134ccb9ba60d54b668cca98df39646374dd384e254da665cd7906aa332c329870d2c1e55a2665cccb1af304cc9da81e32f965b2cc8382fd276a078c21181d70872374c51cca391af2562e0ab97c69af328e46bc4dd3826659dc096942d091a47eca9b84b32f961aa4153958b321e05647ae8f690d7a374ac87cdef1c021b246fe558b82aa562abe5d2892a6d3a860a1815b1d415aa66e881571fc1562e7e981571b99484e9099536aaf72a145458391153551f6abd875ca88f511c584838f15c9511e1d3839315ad4c5682b8658a427086c50e870d1ee609c432c8657043a332e6658306966b2cfc59a8561155d395e72b97cb1b09395e9098e81029e395a909c143026e3b7a890ce8f1fae050c6ed50338be61962670cce11fba3d92670c7570eaa4012667cc250fa61eec6134c25985e1f646124c2d85423dd260acc11182a1f047cf421b8c4e55ac10d4b41a4b6187a565cacb0c7618bc5f04acb97c618c4616426187f65b8a080d5b503ae10d40f8810084372b2ca9b8261060e086c10e947d16812b2e5a082611596332e1fb82452dc52d163188b448213078c0844b418436287438b8b4284c354dc13793152a6e085c10d8355084641b45a0421baa6e086c1308ccb0846107a665c21b199654da666c6290c6a333a665c26f262931ae2f0863518d5086e10d93b498df361c09c8d9a9473055409f9120944f0d54083907503e2562a10dd5370bc2314421196e3048a0c1c153821b048e075c0f8946503ba4a2421c81e3144e189c1aa84b319960c7cb6586eb0dce1ba43d7861d24b6116c062944718de28e45e790110d6e1b3c8194c6f8c4e3da4b548f64947305540ac8dd6944f1784a9b862725360d5400c801100460224247941518de089c17e946518a20c7c89686e70a9e484c0f18423087212cc51396e319961ebc51c8f6902aa3802665c61b049211d2637c99d0c7225da636cccd0c5e332a316cc2d0c5a2f8a635c9c50c6e291a628cc6b18de31b46704c4f8a5614a45964c219842313c3188cca989f313c610c6290c6e31424c9c993131e13b44cf4bcf979e308460f8561184d30862ad855918412f3e5e58bc90aae2f3ac86c0570165642e0188e76b213015c16480b8b20f0d541fa831f0dce0ddac82c527152a1494548590382b23072293ca9b1666149c59e4fd99fb23ed43598faa9fb31b3435a8ffc84930924829861b2c89230e22d84e48477230c7ec410186aa0c7c08087172b1508de11d823686d321c41b456db8066131cb6d5901a85e119ac7fc041013963f60ab93b8adbb05fc47c96dcae8300c4ba058fba0e620f4c3751f9806247e2948c1850b1e142494846a1891a) (q (ReplayFast.packedGroup 6 0x662e8ba956cb29f0d7cca74dc38e761c1c3f08788855f39a41578dc286830d04c75598985ee0964194841cb30f102c17b983caca359446c781591b2966163a0878eb30705346e1588393d21f444f356a184e600fc03f988306aa088a6c7cd8f029205346e74d8faca2363ab4fd69f04bd013e046804f2d41615e28d9856b3030fe41fb80b6b2ff0fdc17f8442b2fb0bfcc8d47638ec651c418948638626218c82d57b38faa0bdc20b578181da5eca90ec681243917f62a385fc81bf0d7c06f9781020d4ebe08c83ff275d1d961e78764a9fb0eeca7e597b84225442cbcc359060210f2cbbc1dd234965d61ac8301087565ce31a8203035965c61a883c1087544761a3841d223a63aac61c69720a2630c36d596f80624a5acb6c50f0a9965ae9948466b2d31c2cb665967827a3602927d24f017126664bc898104022662cb2c13d1b2204d46bd596386ba1cb2a7fc0d929fd65861a883c1087959d68ba9674b2bf1a9412286a8b2bb0aa494e5499807252622edc5db0c421144016595b8cbe1a92c72d00531ca3cd2cacc7670d051b8604681310256124c48183bb2c3917a61488dac8bcf179c37085e8b2af467c11c95de98730b147bb426184c230e46dc5955871a2f92130cc3904c1654e8d4921921396546ca1909cb29f08e4b19594d8a261cf42a7594b8b7e1ff2abac5bf2ae94f5e9eb92eeb293164474653d7a8f24f5aca3c46f095904f609e8e649cd304f40ab8e68835f0cc419681aeb28b19ec24959438a22123cc0059418a1e16c48ab8548b27f1474a82593d86a20d64114593bb2621a1ac9cc017215164de38884c8b26b1d9c3b991a8b26718f435259318ede1e048d4530b8a121d4c9855093849e00d484951998e7a4662c97c333065a0a22a71c57729c552c611882ed296164b61fc81ae890f14242518486b2570df41ec59298cbe63cac93c2ad01354fb601a93ecb24b146c0955923a1462284ae75749ac1a5d22c90c6d30d8a3d24a288f64b23f1ad47a454fb88f653eac8ec4bd0aea1482c8dc35904720a02c8cc3c7087d2c165828d8cb22f334ca4d591582ce4f92c89c4bf08cd644626d8466b20f145c249578b8be25e2c3435905897a5412c7ac2f5151962fe6cc81aa8c37017430d8464b10300fc13b9530899b12e42665093808e4bdc40e9092b0e7166c73b57f381be0412bf6c59702aa26d2bf4c65f2c855f2e14f9190af9312cc25882d1283663d2be3c47b29895e2e3b786f2aea3197c2e291ad0b995d26153978a84cb0b441328271248e02dc185800f003a5d22b73ca8305ee2a32b71c3f50fe20ecc21f56e18fc2503ab6dc1d721dd5b361ae872aad970d743f9983ead6b0fec8fd568f887e55b41fa812cac67100cb4755ad8e060e6418955a78e16576aa94c3d1220d54961e09536a5931c3496454fd823226c2a3bc70d06ae0c82077c0ef28ed52ce6318c5f0e0e1fe2431c8a910c54ebe1df93aea8db63a48988686a76b5fa4acb44858f0a61a223fc16f29e5115626b848508fe164422a88bb0d22158a22ac4d708fe223422a449f8b26127a99ec43924a94c0e34182a70bfd4bee2a084c8a42702f499e51878c6a2c9244cc65d094e226288fc5090b164a5a73ac0bd2db5394e02390f2985f14249474871808e21c260fc0592c652c2616c80b6960300c4b734ab78b1e57ea4c9c381035921c683b947e90072bec1c08b088b4b0fbc06c88028a4f16842d28ee680e32cec59e87b9167d01b6a7e899300e201b41e183c50a4e154438b84cf0a221532293c4cb06aa01b41d683c3276a075c210807121e2083c1108b01132610b421883c12a9621c488f83c5230e394c7ab85271b862adc6178c1e956f04f473a942d025a47ec55b4c1f982e307c2768c22a30f0d5403683ad07864ed40eb842100e243c410782211602264c438911f2ae2316288fd55d245e00b4899942d3081394e03683c113262c0472948718042006426588709ca70bcc7294fa7982218ec5ec4f4f9e960a646d64efb88a2122c6d14ef788de17fa72bca871cae2a12105cc2f0416308a617c7d90fa630ba6fec74d2351374ebe4810a9b5311bc0854ad18f722b426d1c6870c012cb65968dd69aef30c4bf98d909853395488f4be18e8a426a59acd7b0282375a038d4fd00da0f040388fa706aa2f8443ac03f185101c61aa810500da0f0c1e281e30a4e01c2157c1411aed0986c398da880e301b4216826110ea2cd40388db3055e368a038c06d00e20f0456d4261966a098403693b503c60f0c1e285271f21368e7a782931e2530c60ab81491dd123ee01b88fa960b5d447624875932621d2558c3f907ee3bda43acb0100da0f04729806d07860f142938b0100e22cd4130806d07860f1458f8a8f164e21d40eb8ab10cee374c5a14ab1966a09840a48efa90eb0eb41bf88750cee3e4243acb43160a2ac43e786f70e6e21d4a368c30956f2adc7e04b018e1a01b41aa8b0080e301b41aa80710e1a2c066fe872c80e301c44c98da3166a3d3c1aa8b009ba713dc5974da380da0f0c1e2852680e30d54083806d276a10841e0807500e2368c6e996e29b4701b41e093b52a96078c59a826107860f1472985273102368a6fec4310209368e6fe82931b45394e56f8ae309ee2b72654c4912a51310e2478489005930ee3dc8904966b264c59a4c39adc236a2619c48f0a9d) (ReplayFast.packedGroup 6 0x1d3c7bc89cb075667a63e487db13f655fc4fb59e39ef254a4ac999dbaad2675639d91a293e327c43e589fa9333005c9be8998ab9727743e089d8933326646d651a3b3d61f243ed8a589333122c9498f790912113c012844d33aa266448199db2b9646ac19a83ff09ca12cc2c285c70366468acedc48b0d06678c3e687bb33b62962cf1c48b0d0629743e08a5533b7192425857ff8f921f5452e499989164a4ccea8f7909120094ced81b333c6572c96e99e913321f6c0bd899e93331a0424592932ffe43ac389898982f62624786830113315ffe7bc8451089a67ac17e83012762194cbff8624b3d7287c3e08a16b3d34b740d98f790e0e43accf4958f02f62622cf4c7c912a5678ecf184b0b3cf679450d87cd142d67963ed87d514a9678e24586830c92677acf0c7db1475677e7bc99dd92961f344a759db89164a4ccea8f792346676c75d590f891200a4099812f321d676e2458683091200a4259941d09621924ac5813333b304bc734558bab161f343ea899f03c2285aac5c9a314aa07843ed8a1aa3470a3400f8017210a122c9498f79091200943a795cb1d7612ccb05858725ba468cac559d7a81e48c432390baab17351c68a8d450a1200e4852d0a50a614b7624480290266675c98c958aa34711347b78f6b1ee24b748d159d7891200a4099815b02864c6474559d59ef2122c22786850d0e44f439d8fd513ba1f243e387c1139e274cc2789d8b3a705ec4be59d1ac3a1ceca82593b891664eace7d141128d53061ac997e89fb113c226894b09fa13c448794c1127567360158017003e00a4aad59cb8056005c00f80290b9a556ac32c48930c95d6683b88872eb1670e31384513396270c31b863b148a670c52659cb88a218bc3188629138a670c4e059c98c5e18c44e259c789161a9c52682fb338b18ec4e159c38e126642ce0c23d0c4966fe4a3869512a566f63898228b37717cc15b49fd93de0e344fe59b9938218ec52359b787023da24b1c4c712c566d64869522b3670e0c1c089cab363285c4b084f5141566be00b809cb35b005c85483c7013966ae4938381125566a696f889ab34f24bc4a78399124d212e11885a510960962cd2c48b055664eab4fc34b2d3d668e3138471126549ce24486e724e56686226847312656676369999b8d824132634c4f909f631a2cc9c1690139663e5158a2d144b113c22684fd09e2258ca608a24b27f1c3c2fc436b86d6556a4b2c4ed09f625928b4c33122d15dd60299774af574e7c6f1537ba6f613fa605cd7f028237ba601cc0b07020e646014dd19e2e0a7c14e8dd097cb2f94bd58be8b20b023428a9334afbf1bacbef51df8a1605048ef5865805204ac1dd8130aef7132c261531f8b425dea939c6ef0eda49ca810d021263d5e8e07b97a2aca3165445c562b8f524ec2810c0c32a0932f6197831f2a1531f60c596829717138cc3284e4959717cc5c5803f08f658ac63e86810cf66674565877b044208640208011173212cc2e08cc102f632f481090d4ac5717cc5c5803f08ed31f656587f118f952ce2f98dda95972b2c63ec4b318f94a5e808903da4824022810c73f327d325e3678f5695971c3c340867b333a669410c80170022124c39e878b2a0a14742e39611159604f4ccd4acb84321c3ccce801700221cf43c58681334a171cb08999b333a005c008873d334a19ec2f985ef1596325c6c785c7215e124ca82851d097264142838587007e00bc3a78a93252e540c8008e8b1a8a41c471d4d8f995a187264bcb8b007e005c008800f0be619ec24999052c5531f65c5803f0be611ea5c5c21918fa2e2c64b87ed18193306b28814b1b1d32f65ff998e992f086463e8acb0bde17cc33d8c97195a1874c79946a995b657c87d86a498fb005c008867b33462e2ccce803f008200bc2f9874f1a9231f481e8c97101e408264bc011001e19eccd08b9898fb161c6ed900b0a12055c94b4b8b8be62e2c63e84b51ff131f65c5999d008217cc6ed93f520052e5e3f796cc9717667411085f30cf61a042658cc131e6563c3bd8b8b095a3d745cb84c71fe92e5e63e8c97072a32b25c5c6810cf600fc1108acb333a3304ac785f331e652cc3bd8b8b099632f25c5cd451fa603e45bb8b8b072a2e5a660d99d0996088410c8041095a664c66084c71bae66948008591092e326406689b4b34b005c008867b3347124c39e85172a096686c828462b33f1464a824cc19982312acc9c4cb1fea664c2638cc18c763302606cc0d1585667600b80110bde19ec387999c981b18ec5924b55827a2d54606599da432124accccf69052a3d5a5f0cab905da2b4a565c73b044208640208017005e004400785ef0be619ec340870f2a0a2f8456584930a3a66648fd96b5080e1014c6282190d020c1401f85f333363484cce999f1c6239c48388faeb33f095cc1e599d9c7e402c8388e8eb33701042f98de11bb61b446df59998e9e1dec3bc87e30fca05e451c906b17fe3d847e98dcd223e12cc7ae598f861a5b9c7a44acb8e7601040099999226250143da92a30ef61de43f29709331e05e451c8bff15963f5acccc7e121ea0cb416e59978666188485d4be197c2124ac82c73f3209665622290b10451664e6298c4b09ee3132cc8c5ff054e17e2cc7c3330f46187a4a0c9410c6a2882cc6c053048e1882ba3c2cf2359223eade9747111d))))) (q (q (q (ReplayFast.packedGroup 6 0x1b8686087cf0dc23b9c7bc848b08a211344c4897520c61a1432986510eca1f6c22789f70fbe28ec8d189c51459468e06580cd12da267c03a81df020525d67bc8975234526264ba8f7923461f3c773844f131143064ba89bb0f9e3de486094b9234543064ba87cf13761b847bc8405281e4304a5c8a16a183113c3ec8a0f0ade282c2768a09138b1c4497d47cf92ea3b9c7bc95ad12ea3de44e289ba8dc325d47bc86e113761f3c4e2c7d5138d1f3e7bc89750dc226ec3e787070f92280c4e447cf93761f6c4e246e192ea3b9c7bc92f10f9e64c4ac886e08f9f4bc4c9887ce85bb101c16e47cf92ea3b9c1d58f79003e562cac8957f01721f3c8608a550fba1f1451f949514b943067bc90c10fa21efca4a8a588f9f3de450d8a170f721f3c50f9495141d56b6cf395918916192c341557f9c4a30e47a552f19ef20eac4ba92f0a9730d8484552f19eb224bc2088f4a9f4b4bc47d284151dad4bc620884131d9525d677383ab09161224227891b06b252e44ba843d07f60fd43a6913d0d0525d61d58f4b00523b9c48d94b92afe0ebc24483c7025e0ad4158835907563de46d68e6512ea1084ac8823905ae646c97891beab23562c35f8f76ab17122c35386410d0525d61ac801f1d76110ccbf813707f225d405c817f1c4955fe2458686a973246c1ac83ab297264c421e54b987f6563ca44cf7912961f044a950c18fa21f5c51d49bd819626f2773c6071ee52d5619790c0939715bc27046078c4e122cc798f790c4e181c228844d1dce679c8d1993113964c0c8a08c6b16aa2842981ca4d0c6a2912773c62707563de436886b71f6a4b743678fab0c0e11442268ee7065e0d6431099c514994b762458451089a665a773c3ab1ef2122400b8029088610f4cc99931327636fcaaf83af078e562c2de99d88c0f18a47bc86271dce4b74ce486050756122c368862f0c0e285c52390bb0d4e0d6421e82393276085414152dd8c4e52e496e835d0c6226ea773c627091663cc3148b5588163de45aa8ee6a5bb0d84a5c4ee78c4e113ccf38a4723461a04ce84b558e3e3de2501c73b2351279e19e95ac93c352246e68dbf051e3682370d88313c1181e2268fb50c0e3ea234dc7090bfd188e7ea8dac87570eac311844d08a21874245869b0d0a1a0c3708f730c52670c317913b148d1b8624583ab0c461a6c342868308a2113430e8a451ee6670c31a913b14991a6e2458f790756188c3708687334a272c1d58f790c461b84b0e869b10f300ac00b90fd14ae088a34dcf790756188c22684510c3a468c43c869b14b220663178f728d371f0440c82ff0d36279a43cca4d0f82294240cc7c10d2a271431890148d371a6c7bb46e1889a114430e99910d021c24cf3830133863dca311d9a507563de4245848900521134b338ee71406188c65689cb26061a1ca43955f33ce1b9c38b8715055a431c1fd843f1bb615ccb0581e103c61b842388b548c47280c1d596671dce66947eb848b08a2009434292bb25661a0c14682ad2b223c5c6ed92dd0c46206443c957e94070eacb338ee7334a3f5c2458f7908a20094226832f0c421a9c35293033072272c90487130d0a4acc17e8a031e2d60e6245868705fa679a981c48b08a246a439d93030d0d599e24598f2a973122c87a872b24e71c243414ee78916669477386050d4e1a94318862f0c52291c4e282fb13965042773cee7334a0eac2458f7908a21134a5c91410c4231ac197833332be49cc52389cb2aca679cb0b90c72c1610faa5cc48b0d4a671ca0889cb212d49ce7bc87cd0c7627044e589c69dcf3de43678f6c9397122c22880252412266639d911a875766944cc8f6d0756122c7bc89cb055a3b9c341927333ce4cfe3248932a4e71af46ef848b05fa1a9c31e99dc9dcf0eac2268f7913960ab46ea849509164a4c22880252412375c2d086bd1bbe3b9c17e97ff0d4e35c430294b928b13b9e6e68da11dce280e1888a029dcf3de4ced910694073de4cf489ee9397005c8548dac87573d644cc848b25263de41d58f3313961a1c4a78f33089a3cc41468f79092a00dc3e98e769397122c949844d1e62125422880250e9e482479a815b0b423f544e58e1b04f2642c68a49cb8b42122c949844d1e62122401480951022205c83b90a320f64e8cb3386bd058605f472e8f3b267e1aa21d5cf79133249cc228848b004a60e49048527053600e4949844d1396280c1d584131dcd280e245844f0d0a572c4c4c73b22790eae049881910f21d3c047868125ba0eac1878988939749cc228848b004a60e4904829b0072023c94995690e0e46a43a0990f012e206443c89cb1406674c34089888a4f149c7fa85ad1dd13b9e77299ed1dcd60e6939848b25263de422786830be244f419199dd334e122c244835d307210fabffc01f05fa42d2aafd9eb14761f3451f5273811e26642458f790912005c227801f0052678c34185f1227a5ffccd0923904fa01dc39684cf24e6557c0978e6933df268c3e6899eaabf122401481d12f4949ce244955f24e567b624a8e76b3d71f4c3ec8a54afff0554bff88791032188abffcf7912065ffc1b3829b06220ea2cf1c99908a2122c01292090e9e0a6c01c92931ef2122401492dd012e206440b887921463dbc7b685a12cce399498c99e32aff0c444e54a039ef20e044e687c90fb62814abf8a029397) (q (ReplayFast.packedGroup 6 0xfec00b809d1ef20c0421e83511172256c2d9940e86030de431981e103b6149c00b809d03c61b84313825f05c620644ef891f1246245c4878301057e246c0fc8349109520661bc863303c2149c00b809d04be0bf440c495786f218cc0f0852704be12244ab878d2e9e52224abc3790c660784014848903b604ac00b809d0a4e097c7bc895719c228e44d1495783c212244ab46338c66265c4c7852704be3de43c68ce1147e1f1c52e46338a4e265c1bc8633259205ac4c784b304be3de44c08f32932f0de431981dd0a4e097c7bc955f0f1a151c4cb8a3b12d213ec51549978fb2252a4c7c52704be370c1ae8f79091260fc2a48ce1129d18ce293825f0912113c319878d0f9e152a4c0c52709161aa4c3c86a5166a097c7bc802b002e11341ae90ff087a08a417e89e313a61f1c4ee46338a4e0de4370825f1ef212240158017003e557c1ae809d096618cc7999513166a0ce421e82690596414a293c3791ef21224014852707820f1c1d783c9025e66b445cc4890c66078c45c89578a9e5b2ccee48b98c66256ccf78981131e255a319c4890a9a256c4d187d3132d149e1bc9939085a097c773437993ca097c24480290c66149c86090850f1a468c18082fd2ffe12ccaaa8587301e0de409799af04be3de424582bf25e21e2439d86a911721ac46378912a5e300ac00b870f33790de6244802907ea1d041bc96e3035e04aa8d1c25f0f1a468c7bc95cb2ada0fec2d7940ea10b18cc4f286e104be122401499ad07920ecc1e583c5210a04bc4f192faa183563c31945278c662794370825f1ef23ccc59a92f10a4e0d7421f83c907964214cd789628a4f18cc7bc848908a2113c01490c107660f2c3b899af025e149c2e68c29132d43067bc825f1e662cd4245863313ca1b8400b801f089a10fca61833104f6430417e80770d521cec3c4870f08e64c52860cf7904be18cc00b9495301e4304ab6c9d30fb22762a4ac489005266bc98c89df25f765944be52f1878a429a319c633259a677a8d1c017051a430685489dea10b09c4b184b35891627ae1fb97648c673de4cee863313d6097c7ba49eb9ef21b247b64963966a3dd2319c96313d60d7431989e50dc2097c7bc84890056005c00f90850e5a60fc37387090a924d348638587218212c432786432ed2468c17e90a91eea4b5c35894731de203ec6a651a393ca12240148307078e6464ab683f5026266fc45cc44d1fe23bc48078fdb11723a4a860c48b0d4a190c25849638c66279437090c112c60d74245848900521cb437384b10c9e190c35290bb218e10fccd684b302e615ccb42496393d60d7412f8f79307e468c777900501ee258a8d1c6b1200e3bc43a980f712dd43067bc852733953cce79986c90d623ff2799cffb0d7a40624f5c35d0c6627943708f7913d6430429385cd147e1eec52183fb32323cca860c017003e42140814f3384be3de429385cd147e274c33a8f7493d70d7431989e50dc2097c7bc802b002e007caed976d0e12040c19a908504fa530cc8c822302de3dd436492d71e6607f44db49e984063ce24ebc67113a918ce4eb863333bd275e4eb89e5335e1b847bc8489002e007ccef99652b4e268c2a787d3132e040c84285cc93af66bc7bc99df0c6665944d1898112ae1f4c4cb898fad96032c4c7463386ba66bc12f848b091200ac00b801f005204bcb4791b1075e46a4384974f1aee268c4be89d70c65279612f8f79091200a422089e52aa60ebc1e4812f13d2110c1ae99ef13d61b2c77781351d2127ae76581351ce127a6245801f07ee0fec1fc86a9017255fc4f587bb13d1279612f8f790916114400f844d2182110c19983f707f60fe435480b92afe18944f589e50d2a3ed43659018a1831104370825f1ef200ac00b835d2a824304cd691a2a183005c1e5809b04c243028d1c26113b61f344ec50c188a2113c1e587711aee25f2773c95d123d30b64898927018e243a59ad2d7123d1b8601486e1166a0f2c24483b3025e66b412f8f791f6e10b47b986c31bba3bbc748813712252cd685f99de93c74b5c7ba49d78cee3dd240cc9df123d1b8612f8f7908a2005c2268b3513c612c437091410602456485489df13b220644eb46e19ee63de412f89e309662cd4228844d0d861adc80c92dd185a1b8421f82cb06ba1884635d9c9128d30b600b801f089a078c03b9722966b097c7db46e18916114422692dd0d4e1b8421f49e393c61b0c3648ff893c7404c3678ffa93bf36b44e2cc2d1eb126f663599b8863311440158017021617e418c822292bb3d3c7ba495b9cd22cd23e7c711099d1b8619786208c0f005c00f844d07575914b30432783ba01da12fc6071ee6097c24583270d0617c4cb199df064f0c9c370895b05e6247a193c25f2b1e0eac12f83c916aa1b8412586811ef2122c228802b002e00942268653064e18949d883f72d8a6584c9e920912ba1f3c52587c1148d1f3e22782011e6a131cc9b87ce92bb27dc3e089fa8f9f28b43e08a32864f1b8412f83c912b60eac2458451004a11341fd873b20c6658421e835b24124a3417689df12ba032c4f1425f8f9e24ba088c1111cf9096e12f832704b507f6bf081fd03fe27ca4c4ca070c92679a4bac64914451f3e3e7895b87563d2a3e7c2f70dc31f3c370870709161144227802521164b345da836112b648244dc84c91379) (ReplayFast.packedGroup 6 0x1a6a4cfc63b133d281e246940093cb2794a78425f87f6097a319c7090c6513de27b8a249403198ccac49ff84f2655a4fdc16d2ae927e6227990693e318eca5849e98556558a084c35b02112796adb84b493bb0e7464449d3828262ba4e7c49d2d21272e3db89a28bdb17b496749c986c6437a4e3c35b2db526fe02b923493771c1c5cb49b9897a538a054c031015126de250972c935f0cc4b8b49a3895240b24c2c14d238526062d8915692eb00d48d94971826a46e24b7c48d2cd11916228844d0c8907f60fe89c11372080c4db49619392294452589fb0ce20cfc43cc20110c520660c38e4e87230e444be839313990e461d3839113091f3e11a89228a4f67340f0891286f30fd41a883ad08790c060c08e6e84bf122c24483f51bf904463e087bb14a9031e1dd89028137149c099809b0602044412f8379018e132c37040c79ef2097c40c852702221efc4fc87cf018e25ba3e7c09b04be04444fc85272b4e258212fc25f01361c1c29381330912114400b844f005202748d487710e8204bc1cfc13d1b9a04fc6bd425f81361c1c293813304be122c00b878d0f0e46c44ba430182220c0443c839f13de286c04d85270266097c7bc8451089e0de467083d921ca1c2c3e7487981361c1c501439f8136149c099825f091221e4ad3854f073e149c088809b10f2569c4fc8961819a28c243cc1110a4e21e4293813301360de412f839f873e3dd21bcc489089e0de42a7439f9ef21d4c293839f022204cc180825f1fba26041ef8d771dd20aa420a8f5490f325bc06389f882234b3404d40c990f2480204dcf791346149c099825f1ef2122401480c902221c4c4dd812f1406026c3e2887912c2256c4df854112e213ec5194961826666ba04dc7131406149c099830104be3de400b8a1f0f86283c4d7809b079e1e3450e854112c213ec50449af86023de43898a03143e1f0c50780290a4e04cc244825f137604bc227844d12b665944df85410b66258450484e109de282a4d4c7111313113c2644111860204444f789890996282427d84ed12c2557450549899ef20c042938989143e1f0c50785410f9d262639d91a90e221f3e0668a0882233de422787c50f9e149c099825f002e04443c686e1130202746bb49818a4e04cc2448029130204bcaf38866930304cc00b8975813a256a088c527026612242a589810266122401486e120de04ac8358975022227b406689fe82230e140884975935203344d746e1946603344fd40c98a4e0c047bc8a17131225d42a08a2d0dc23de42938301142e26242a08a2d137e03244b649bf8e2611442278771143926ee389874107721e224bac44f326e097c3c685270266122c00b89bb236225d41e7809b12b526ee516825f0a4e1e1c38986e0931321e439d91a90e221c4c4baca2d0dc303344fb452790323de43ed852710321b844898f7912ea15143ef8a3a92eb677c293c98910321b84489825f1ef2149c2a28dc30fbe1f2452145278a4e20644ba8f78931320647bc89890a4e25d63ea89748a4f149ca3b852710321b84489825f1ef2252c3e8894f1ef215141e88713222621e2293c3011ef2149ccf3852710321b844898f790a8a265e3ef99e090f321e452187c5147521e63ee87cb14b1149e43c852712261b842a288191ef252e43ef89be93131b844c0c451089e1dc2293c87912261b842a285271032097c7bc870708a2113c3b891a91b861d044f882011e5a0e0450087cb140921e6293887913f2288c4c09159138d260640c833d04be3de41008f3911723c5c3218a4f05ee1ac487048b98d863de243cc8190faa3de2293c8190dc2244c12f8f7910f211442a285272dca28dc3ee8a468a4f114422788b9146e1f2c2938a4a90f320647bc88790faa292243ccf7904be206445c99e490330c0449746e192260c0412f8f790056005c370887914361e341e883d31032088c115870f14ae260240cc30110f2286c12f878d07a620644e748798602097c7bc88791312042c50898e50ea63dd24c4cf7904be21e44cb8ce10602272c45c8a1113a626ec10081ff1311274e3278a0693973de43a789a38602679a4c4c9cf079a27ba43ccf790e9e0c04cf38f7904be33843a792cd0602097c015801713123edc1518879045526267bc802b002e262450389638c9e08a2370c9630dc1265e79c87531e69263e227844d1395258e7bc825f1eea1d4c7b746e192260c0412f8f790056005c370894f0f1a0f441e9896304561c3c4c0d9d50f0d258e12f878d07a6258c12f878d07a664e2425c7170c011b8648986e1109625d44c083cd2ad126064ba898113f2097c45c8a49138e080479a898f2b4e131c518498f889e263c38584c8931f25bc0658a309173114445c497584be11444c7870912ea17e24c7c02b002e4b341148981a2b2288a425c6e104be00ac00b89db10962604524822b044e43f413882f50ce63eca4c0c02b002e295c966822291731c24300484b8dc2276c12f88188dc33de43e486e09033005c85489e28dc3244c12f878d07a20f4c01580170e0e18cc11587870e7627744fd8a4b0ce627a2319c4510bf2180432596308a4f1dc46e143798e16133a180cf7909120de431981e112ae0fec18085270b665d3ca0799ee8a4f0c041bc863303c2149c12f8f790f1a33844d143018a4e0de431981db03c200a4244812b12ae))) (q (ReplayFast.packedGroup 6 0x418c3fb45e583f2026c3db8451089e243c4978943128e0d1437f905b1192225c454880111ce23f44f398eb124e252c38682110de6247c39994ec8b9f122c341834104b6173c7d990190d823fea2e7c23d068208e4228844d0bca173c31045e58136122c0158017003e00a435287e90fd624221f6c239003e0fb21c8c3410722173e13b99a08723007c11e994f016608e412d82d725ba0b6a1a0c09b047a08e412d801f089a12c4325839108ee193c3fb840506820fb6ca78a268683253c11e823909620fb4325844d072211dc313864d0c9e1b5c44181f90b9e08442f286ff01361edc4318a13142e27bc82d94bd0681218e37f8b91119e29344fb839910c5233e37f809b0f6e1c84b5188ed13ea22a482d488383f223bc10886710bc91b5e258844d072211dc327894b047a08e412d839105020cec4a784b10136113423b864f091619343418a0f0c961fdc2028627244e12cc2da84a90f6e1c8447688db110642dc3da868d109a1b5a441c23d0472096c1c8828106a612c404d844d08ee193c326864b0fee1014228844f0e361bcc3cd82d88f3f026c3db89d68723192c226844f0966253c04d85b509c208f411c84b107da12a43db825b08de01d41c88283065a0cec1b083530fee288c3cf8da92c2e19ac3da868d1296220cc6f86d6910718bc51a84f512d51e7e11e823904b612c4237839105060d841f684b3129e026c2da848b0d061c2c426844d089e1384813982b20890e46258846f0c9608f411c83ed129e026c91384b30b82096c245801f110642ec352879b144e1f9c1c8953d0f3e233c10b97c4919f11440158017089e53d4115479f83f2084410a82b10f3d220eaef82da872307e4258846f0c9608f411c83ed129e026c24587f70722084410a86830f3f1c2c2f2867120250e46481894f0136489c25985c10916005c854868702f612240148391025e3d946b9867512f91c2e98186290c5e291a325c4b3013608f411c84b107da096c24583f70fd61a9416c43ed88a21134516411182220fb42fcc739069b24049c7423d891608f435483e504b6253c4a98923128e026c3dd8a53120e233c4749051128609ac3fb87f512961bdc3178721271e0d34493890f042e1c5c0f18efb04be65c2135c64b0bf108f613583fb01361e9438587e7129e08f4497470b84d6114422783fb01361e7c37987a3129e1c2c491426b813609ac3f587e9143519467a682c51c4d0f96228844d338109ae4a7809b04b6122c0158017003e00a4497892305de09ac499823d0c8a1f9c35389470966556c34b8fbf0b323f2a11ec92305de0f9404d87b709161144226894b0dee0d1c44186a7047a188431386470c821c84a37865091070d1c37b809b0f6e4a8c49583871106105c4a188812be623a44a3862f0e4124ce497809b08a2113c3d0879d0de61c2c3f385730ade252c48b893b036e244cbae84ed126d09ae4a7809b131e09ac499470b925e0bbc04d825b091200ac00b801f00521ff4aad86450e16251c2a489370d2e14947e3498f924624bc17783e50136007c85a825b0916122401580170052263c8d08a2b0ffa556c32286a7128e4a8c34b892b1f7e3f2c1c3858b1e9227ec7e34a2b81361edc22687e712961bdc1a3841d110223a4cd18720931f096c2268e111d9a3b4451584b3131e60aa515c25b1da23b3c22693bb1d9909ae8b1801f005211342388473145609ac03a85730ade03c2516c6470c4128ae22684b30ffa193c238496986620cdc14444f7b31e13dc27d84f9147513de4b484f712d913a6227844d01da13a2512c05f08ed288e38186f713ed287e00b809d335a65da505c02b002e007c0148a0a943700ac00b801f00522422505c92f2ab607144874a09a152276e130891e93af252c49583470e420f8c1c3959f11c9242627e955a8cef113c22691c08bcb29245088a472d4627ca2e7c09b0f6e253c4a3894b128624bc48f86f7068e19dc2e78721297a17922fcc48b08a21a6c38482150d0e17e2477c8ef13ae276a477c6750ce6292212dc25b129e23bc13e890933411946313809b0f6e114422689430ca219c4312868d0db12426313809b0f6e0b8c25484b10c9a193c32389431296251c33898c30dba248c46c82ff11d224bc1a398ea91df113447797232cc123be226845104b645044a3826f11de18bc314894b0d36250a477c25b089a11448a0894f091623bc17d891f0d0e19d480948ef928e122c49186a70d2e4052426c6711285096e171891b129e096c194c94b089a4d5c31d88e522ee0ca4505805f334212c442684768653026c3db8451089a0ca411882331436248c4a3895320c21a34a0c484da6ae23bc88288ed11b618ec37b834b01361edc25484b3096256ac36e85b50d1a19c44a1863f337e1fac951892f141224aa12dc09b0f6e0b8c50f862703fe668425484b309621fcc3f38643125e254c484894683ff189c48d8017003e017c03d86490c86250c4a386ff0ce2096c0ff8201123e249c42681f92ad121361e083b5125e24ac1a183e31105096e426825a943f005c00f844d075655ac493891b0056005c00f844d096211dc03b8c5f0e12250c11497269437114422682310466248c8318946941f114437a86ff0dee18045234a0b8696282a4f6c399070e27b2505c25d22224d5a504c34307c60e1cbd949098e6a0fa4484469b88a2) (q (ReplayFast.packedGroup 6 0x8cc04d84b103fa044412d848b0d0e09743fb8d7911de3eca12ec09b096607f406387e704b908ce245811104660f0434383ad005212241e1812f335a07f412d825f129e192c4898ed51b9204dc73d425f8862026a119c25f01364684119425f82220d44063825b08a2113421d83350666097c59a806d0e2e1c3431286530ab508ce06381113342005c00f807701fa01b20fec0c71236253c04d87b70222031c135835104b6122c2448017003e14a417983f7123e65c41e0939d0d0621344a181fd1eca1bfc49583930e6e244c2938a2f2cd665dc0f08937122e01dc48785490a4a0d246ac875d049a53fc47f41fd802e0dd491d82bc82230ca44a7809b0f6e07f451180c704d608cc31384890052246c4a589272b4a0bcc473891f114e0444cd68431078e0ebc489812f125630a4291967c8223031c48d81fd12960d2c194894f1446249c119862701361edcad288e710be0eac18981f905e6247c135825b0bca24ac39b86fd0d6a1b340888f5d12a61fac25945e581361edc481895305721cd433586fc87570ca4063891b05e6247c135852907ee249c4a7825b0916007c1bf85e5071a24ac48194fd0166289ccaf82da865307f418cc0c704bb246c194894e846707f4063825d137a00ac00b822904663c5a12ec1fd018e096c245848908a2005c00f844d0c8a09ac04d83ab04ba19dc03b8c6b0c42187419b833332be1e8405a8a1f234a1facc9683190d361534c328c290c0d1a6e1e383188cef031c00b801f04ba01ec2268471018e1914135848b08a2113425987eb195a363ccdf90148757005c00f844d23420eaa322c25b1f6219140fe894a8c8b031c31d891a8c0f267c4bc431989161a1c18c45e5929e249c1d289128ab7031c00b801f00ee0976c7084b12cc107f606381fd04ba1c2400b801f00f601dc3248c5e84bb07f412e84b10c92638212ed33f2cc107f60fe80c70056005c114848b0d06096c119833f1e5108ce063834083fb031c01580170452122c34181fd06fe096c135835d12be026c3f98233057a0274b35825d0683246c493820112850976245868304ba0cfe426894e84bb12242c0801f0056005c0148f4312a6556c11ec55b122d08ce063802b002e08a4245868304b642a4477864483fb031c12d848b04661a1cb18863304ba23bc25981fd1e5209ac3f9809a8467253c245823d04ba12c419f86830966161c063825b08a2113c226809b0fce1fcc1358f4906821bcc37a872331c2017c1f6861d12c208cc4e089c30c5219c47e642338bca284c4f78c490465179639a809b0f6e0d0c1f497b310fa21fc8bb88a728321d7c34a867114890fb62458017004a007c014844d32be176c352434184b6122c244801710021d3219fc6490d3509ae48d82f7125d09760638017003e1134cd0807b08e219244a786431236249c4a1884d128e0cfc3818878846709ac381833f0136291451b82330fce1fcc12e89611422213c1f488812f6509ae10086711e5108f6063802b002e08a4384801f047a181c25898e118be01da11ec0c70056005c114801f0c9201ec25899a0818f253c063823d04d6031c325894e84d70854426423d847a031c335894f04b609ac160864a84d708f4063866b04b6005c15c90a8847b09ac11e997d0472096c1ac828307ee005c00f83410c9a0fb403c4341929e2134063426b818e253c1a0826b10990d0633b809b0ffa179411e87f7080a0d0411c825b003e0f640ea8a268bcb1794198867706820f5c11e809b0fee10143fe80c70cd608e412d801f05ae02cc2b988a88cef253c063866b04b6218c32545e5847a08e412d82830bca0a02325c675123d179604d823d0fee101411c825b05ae253c0638017003e53bc326884c8683031c1a0997b079a19ac108825b002e1fa21c8c45110950d06245845111de085c38b8da2818f122c32586830d0e031c1a0835327390d06245864b129e026c2f2868304d61fdc06389030dae0d040638f5d04b6253c245864b0d0609ac51185e5047a026c3fb84050d0e0e4411c844f003e0adc51391bf07da19dc3cd913d241a66c4c90879e818f08f44a7809b0bca122c325868304d61fdc20287fd0d0e0e4411c825b003e289c8df86770f36031c44183ed1859220e228844f2fe9031e2b9844f018e220c89e828291070f3451181d506fe026c3db833106be06ac08699b112560f8cc60464b8bca0e4404d823d0472096c00f864b11060cc4196836106a61fdc3fe8a270ae6225c454c25b10c60aec1ec816302d206aa44bc5e504b624bc48f82f51f65220e1c8825b002e282411e823904b60e4414082830c96179400b801f057602740b781691106193c03c9155066a0fb2441c09b068208f411c825b003e1fdc3fe840505ae289c9ad85c490c7005c400c3bb0fd3027415d464b8722096c15c864a8daf27b44fe464b802e42a4322c5cf123d179611e823904b60e441ac82830c4e65f44a7809b0f6e122c00b801f0bca1a0c34395910c9a252c03c9525124e19141bf83af0dfa1cdc495464587ee005c00f8079143e0ada2f2c23906b20a0ccbe83f7002e007c2f2809d335a287c099843b00f2149c32784fc8bcb0aec4ed45cf9eca3c7c6d292148723253c04d87b708a211340fc839104d6085410b894b123e249c1d181ad0c4e18bcce74391929e026c11e8451089a0e442e785e50c8a) (ReplayFast.packedGroup 6 0x17fa064c87d22ee2204474825f07d200ac1a3801f0f6e1c8436f86950f2d00960ff825f018e009406441ff802e031c3f189530056007c302825f002e031c3f187b707d207fc19f82c10e72249ccdf862f069907fe015801f0f6e07fc4938233120e23a4317938e8467097c1f4802b068e007c3028017018e1f8c3db99bf125618bc3cb938f317a1b8c47283951196247c30595b30f9d07fe12f83e90056007c3028017018e1fb43db8927068e11441c08885317a2204313870b10c21c3c2ff81f92b2900ae00b80c70fda252a00fc017018e1fb400f894a80531c4c379401f8052007c4a3802b03fe097c00b80c70fc61edc228844f12a6249c48d83e9271e4fe447683953356214448f87412b661bcc491870f068227c20ffc02b03fe097c00b80c70fc61edc2458451089e0f9432086a90ed608cc4938943123e0e54cb9423384be031cad982fb33563d220ffc25f002e031c3f187b7004a09ac19f83e50582254c493868d07c617e2064c26b0eca0cfa015c017018e1f8c12f871308a2113c379874106d61ccc3db844d005623948bb895307e21e5cc6e89228057031c3898451089e1bcc3b4825f068e1edc39086fb216e24da00fc017018e1f8c00f4029802e031c3f18627003f08cc4a34017804a24bc0158017003e00a4aad80c9018e07fc3ee825a81933de406380c90ed21dd48d441118e761c1c95040c9819204440158029002e007caad90a9013a031c2598259124e505c3b2807733410966012892f0fbe3de40638017215202741e9831309fa1c1c12c4313818e005c854809d07a60b041c0831284b3009449780c708a2113c7a486f307021d044954111804a24bc0638017019242a404e83d305c6215c9be8a1b2ad21e346e18707124e1edc4a999850f1e12cc1f4892b0e660c62064c025018e114422780c905c624bc50d870706963de43f084b312a60fa437999350ed61ccc3a0892b0632249c1ab831d04b20c34088825d84ba250a12cc27104de5982088c44f018e286c383834b1ef2114417184b30ed664d43f08953004a24bc379873307d21d044958319124e0d5c18e81f9005600a400b801f2ab604443cc890b220a241c427891b06160d0c31b9065083a096448b8a0b045e58ca18cc381110a3d747b2887d0d6655f20fec19114710326012892f06323de425980c9018e0ca41e981fd1e920c4e7ae86cd326a3d920fec0c701920ca418c8f79062606cc0fe99350582031c1e9892b0e824ebccc2921d122e1c1c4a183e7223a252a160c0c7125656cc177892283fb0c647bc80c7070207f4c9a80c701920ca41e9878f0e760c6406380c906520f4c16081f907020c4c0d9802b002e007c014955b12a604444939115282e1d9412e89071216243c48d8943109e44141a2863733110ca618c8f79018e1144227833f0ed664d41c88713330a0ca21c8c33f089e0c647bc80c708a21dac7a49935062606cc064802b002e66cc1c887070c66661411583ed13990e4619f844f004a3de406384510ed63d24cd999350056005c3fd8a030e1e08ac1c883ed13aa0eac1f3911c87db0e542e7867313e50eae4e693af134d0e464fb839513b10dae1f483e314090c660128319132e24ba18cc0c70e0e0d2a189c31306320d2e0ff893e8633031c228844f1ef21dac18980c708a2113c18c87410de50c6618c825f06520cfe17a891e86533d2448f838312550c667bc80c7326a0af2189c0c70e0e0c4c4a5893f1ef200943ee892e8627031c064877702f507f60638713124d032606381fd01921c4438384f68193032401281fd03de031c4898451089e1dac18940c9927e3de401281fd03de031c12f87dd0632096c3e580c70192280c19486e113490ca62458451089e4b2450186f3236230a44d243199ef2031c38881fe84bf0094497423d8df218ac39040c9804a031c50180c883ff009449780c70f96280c4a941fd818e00ac00b801f0052556caae89a9127613ac49b4025818e44b412f80c703fe24dc388823d12260c6400b809d091611440158025003e00a449389890a82556c0fe832907ea482449582bd071636ac48f432984be031c0ff89370e220c647bc843d06ba280c4a587c312a5097e12f80c703fe24dc388823d12260c6400b809d08a2113c19486f30ee242da0fec0c7002e00ac00f802903f90ca6228844f0626110218cc017047a02740ff80c708a2113c04d8439085e24dc489871106271bcc24480290e821da40978d72847b031c0ff844f126e1c442a384d08467114422683ed0c3907fe0158017003e00a40ff8233047a556a12dc707129508f6063873b08a2113c379870709f908ce06381ff219224ec39d8451089e1bcc38384ed129507fe4ab80c70056005c00f80290fe21fbc1b54111822208f20fec7f10fde2422088c5530aae13a449d40c784b60444ab5823303fa031c4a781ff3341096e0fe831884670444119825b0cd60cfc12ec21d0721096e11984b10966026c2da91a103fa044412d848b08a2005c765825d079a02747d9868305621c5c77b844d1f5234bc7d798d11b7d097612d811103fa026c8d08ecb0916097438b86831f65097604d825d089a113c25985b509c2489c0fe8111018e096c00b801f0992287403b893712ca34bc07d896c84bb08cc04d84b30222122c2448451089e0d5c38687e70de61d341da831e8467)))) (q (q (ReplayFast.packedGroup 6 0x3892453ce3d08a24032442cf17110a3ce243bcebb10ee3aec45388c927da12542d484ab1146211471288eda2ba235413c817d303e33e2464cebb114e4fb404487212d323482453c8c905c64fbc4538d149193022439093ef1191239e4418d4a91cb197c95548d5b16a491a465ce3d2676383a442c4511c3516c633688850b6121de78693ed2bfe226c83b925710ee3482442c6b311092326b4c8d1490ff21fcaff48859d763cec9f68d2b092a16a49c9930909563a4c0b7889d01ee02f42d68fda90ef4e4c73245b186ce3dd22d6c8292f790d9e33685ad1d760d9c46483a928a2040c25484730b524e7c07b8d47174616c4be643a98d823d2a1b3cebb11920d9ca288d4c86cf3cec7da8d4d0b524e7c01e900f30c6143c7ed828f081e03dc188814b2d7620fc41e882910ee41dcbde83a924ae4e8c05d83672bee3a4a43fd3c724ad16b62d6888510fe39042549641115322a415c816f261234a2454d29d1a95221679c85ad9e1a16b445482ad10fe232c712939311aa2212465cd4d055a1b0469748a9a53a348475d88a9006a49b47b848a982063aec2d884a908e616a407d8ba28b5b3aec25488cb055a0ad422088a91c4a23542e585ac91b721347ab84131e9116b646d8f571e9216b42098b1091b72134c0648d5807a02249cb804d233e0b648df832f047e1cf403b48cfa8a233b2465c8c9253a3482464c05f1153040c75d84a908e603dc5374885a32a467c9cc95c890db201c414800290032ac4cba4679802e0ce2336c8010cda36b214ec29d0eb6054c33c466d9eea3aec7b7886d0d9a3c3433688a9110a3d62454c8971e9519b675d88a9009619b473248a98d9a389413c8f4a914f386c13c8f20910b053444248978552058caf74885862221e2441ce4104f23eca440d39f200121fe9f68eba90f3168c26380f7205e20bc001486d9d7621b4a8a8d2090db3c4c75d93ed1a492186b208cf0900320044308863a8a236b2430cebb27de348242fd3ad2001214637c884a906f0ab407548019ede36b475d8801007a168c24a93c3113a4674786885110be3d24c03988b02c620da42fc89d1052054cc45885e90a306f424a93c3114621142d196bd1eb1200675d885110024fb468e485f862203dc00148519d7612549e1889f121a20049f08d1090033aec24a88012785213e01d98c68c1f183cc24484d881e482a425d09b092520e6c0e8e70847b08f472148378a5e39c2400cebb106e227c4868800906f227c48692071a2920068478d208277054c09d8cf68fdf1e1434147eb85465d7a3f4d4372bad1f86155876f28211f3e24a98728f87428c98f479f8b2239da3cec495012639dc408858731951e6654d92f915111e5ecd495d68eef1be4290404f8b3663e200bc017009d1dae00b99448ed3005cca640df802e037a3b2c01723311d7e00b95d28ebb005c93e474d802e5e4a077c01701dd1cf600b97f2846f005c11b4739802e427222fc01708bd1cce00b931a8e47005cc234721802e60b2386c01730011c2e00b93468dff005c96c46fd802e3b7237dc01729ed1be600b873c8dc7005ca0646e1802e50aa36fc017269d1b5e00b90988d37005c8484677802e41a2249c0170925084e00b8212805b005c0164673a45e414a325c2991d6d1916170833700da542a319c51b2f426492315cf031dfd187615894de8c170a9c2f995972596181e9fe93188bf309bc13c82a70be64f7c1838875210117b615b868487db005c84e994307d917966b991e08ba3334c95745cf913a156e8ce91de8aaf166c8e995d68a8f23e444d45298cbe26da293c7570b424744a4e40e3802e4e4c9cc804d007a465405a8089013e60b40d5833101c61144c144525802e465484e811b261113f63a5837a89ef14242c5853089d7428c8ef44e98982541213dc27b2e99122e45784899056000a228c0170cbe4274044982d0772650c3078683255663dccad444f8092143c8cd85b1250205f426a80a722a650ca226c2a9292108d6c0a860f07710376bac889a80cb021401a8049092a111c44e889b113e41dc443890d20f64e8caf6943300ca08d41f780dd04a61ffc436883911a2182c2e8886b28b6142c0c4441d87f61f94a0744178b1650e21f8c50f27ed0fb615b93fc87d356f477543e7b08a3d5a1f2d3bf2b9d0f8e0ad92248773005c32f808b32a24aea1d5c6eb0a410e962f682b6874308e417d8280836f061c252814520f106d60da81bf037606dc5ad4391897a12fc99a8b4087171c548f440d78a162352069d3e507725bea001c0d70006034a1b5c04b094220dc001931c869b20cc9c3434b89aa5e7a1a2c3a507422b921a1c38d07162a6a1a0c6d31f3d091e1a982172c5d090600b8241048e00b219fc3330c361ed2194d46b2166519218ec01723f662cc3d84319888e142491b431384a23452160c1372552495a135c63128b1097ec5b8fc904ae0954793402b873200aa12ed08d2031096ec5b8fb084b300c44a89850847b55fc83d42338c765a7a0ffc79d2279032611c86a6818f0cc48e3409b85ae1a9a015c70313ce51c43af402582c6601a00fc6f7068e4dfc39040178136005c0638451089e1edc3f687e304be007c302802b068e07fc38980250466254ccdf83e90192105cc9a86f30e661d043cb892b120e0e0c474891f047a0972119c60508a2189cce4870b042e) (q (ReplayFast.packedGroup 6 0x11d40a58a8e8d5708f407181650b9e1454977873311fa12543558faf047a059428a92ef1eae165cbcc46ab8096226c83b8887014e4224a2c817d0586181409688670d5523f611e80e302ca173c983866b011e114c47e8947234e0d9a4a3c8fd0b9e08f40718165260e251a4a7c6c12039251e7bb8f0d2126348247ec6d311f9248e36a8f7891fb08f407181650b9e14549838453011e19b497791a70e661b5447e880f1a5923f636a8f9a8b9f08f407193931eea1b1411e80e302ca63fc2e74877af2a4c622e7c87708a6023c33680e3047a022447e85cf2776357247ec453011e19b4071823d0112173c407900c90ef1b346978453011e19b4071823d0112173c4078fae90c351242d98191285a03a4c5245cfa8921b8c2d9819101d2451211ec5cf10ae08f22e7c5cf0d9a3d2a2e7d36304790a760618130847b3dbc11e80e3092a23f443b88610c4e173c75d85a32786227444f890d262e2fc46769451112e524c720829d1c6d173e11e85ce923f132c480c4c71521173e2e780e290ef23f411e80e312023aec70d827910ed2406b6a8e1a91fb2184465c6d31e9521dea8a8d1490c308f4071808f08a621dc2e7d6d51c4908f604784530b9e3aec43b8861047a401446588fd28a2401c9bc8d4491fb3eb484a90069197023c22985cf10ee218475d823d200a012c071873326424002442c0332ef108f635c823d11962214a289018919708f4025932101c6232c9f68f750e6651446a3423d892a4f0c44d90770d72029411e804b2642038c7ba87331ee1232e025932101c63ce43998f3690f362e475d4861811e114c2e786c510ed173e07185cf10c21b1443c486190c2173c071887982ba4c147ba486190fe038c786886110f21b2480491831153203c80048798d1a06cc03286c92b9e3de48c18f708b9f22a443085cf10f262b43598fc690f3038c45488610b9e62b43648f57230621e2454c6cd0b9d218607198251a41173e2e78f6f123e3dd22e7c0e3304a352c4918d4481c739944a785cf01c6215c2d8c1b3011e114c36285b08b9f038c2e78ebb129e218443f9193001e491c712486181c6218443fc6b31eed218646580e30b9e114c75d91a7129e513c0b588a90cd6125425488611ec204fc43f48cb8b9e251c75d48a9817a174409f8f5890c305ac0449421089e1d9489140e38b9e22a4071894f119602f409a886104f238bc92b85d11042222ca9694a30d9e3e847cb8fa309aa0fc2430c8cb129e038c45481b30b9e12a448088fd10c24de480c48fd8b9e22a407188cb092a34a40249205100a221ca1986cf09aa406c1f888fc920304d405e925726e617444108d5d111654b4a5186cf1aca13541f88d669197253c156945101c622a40d985cf011212a448088cb2c820224a2882ad120225444a9d3791c8525460449451055a240467648cba8a2173c04488370e42232c6764901826a02f492b93730ba22084445952d0d9e353439098451ac1038e45480e30366114c04788570cd9038e45481b308a6023c33680e3013e3eca454cebb01c6173c45489011e9260bc7d9494f81c63d2a480d44f27ce3d92454cebb027e173c0b591a70952114c43fc473151d038e36680e28627189c171831281c7240475d85cf01c621fcaa4809f1eca103c2e795491eca012475d80f5240a052c40588430b52073a071c87f01c6027c736487f9202114c04786d30b61038e2e7890110fe4d8c1718e2511520b8c69080e3129521fe480887f1d7524063668900928f469c69049019cca3dd425485cf234e2404313845308ea05ac1719307050a45e448085cf02d612a48d3862708a611d41718627260e0a14c178a8f158604fc68949018b9e05ac48093071ee924067ba85cf02d6469c2548453120260bc4a3845112971b047bb494785c611d478b8285151e2b0c09f824f1a7924064a385cf234e24043608f1a92033ddc4808d20928f173c8d380891c4a1c84786803b092a3dc4690824f31a9250eb3e959f11e9173e2e78f6e927f14a479e45cf8b9e399249dc6cd1c81173e24a85cf28a9156e2ad95d88a8f151cae74937807a5794499c175013924be8f29644925762dc73c45d180961742493c7211f5d248e690891f87523c347a5908f100a2434443889f0daa57b4ae786051eee656c7bc87a11ee1246e3628e40862711d41428ac304ae0c4a48bc6d31c61244e3628f90921f398c3998f5092173dc44db8f78921314642494907a5ea4002480d0931c4923fe73793731a5523f66a58e9126764032477c407276123b632f92de919f481469b48c98a32199c249488580964fa46a648778cda36b475d8f6f26c607e4263887690f3203c7e048778b521254255889d233a50f444f8893029a03dc9c88879035a14121f6c65f046a0fb439c47ef81161c821f6c3ed28f21fba336cdad0b6319b475d85b110ee2214464939f2bfe4fb46a3889b20ee495c9c98e8c91934e7caff889b113e41dc48692571cc20594a9193091a35221644288771d76232433584950b524fb4255889b1146224442288cf11de273c47693931c1d23b6476969891df38f49c991951d1a05f4c0f48cfa7da3482464c8771d76125479b85a90956226c44388912b7a273c68a93931cb9221643b8ebb110a229e9cf8f70910b21dc75d88851ee6229c9d688c905c6239c22888ce9193229c9d688a908a2) (ReplayFast.packedGroup 6 0x60da3cec03919f239f4a41827905363a343ce8e0e8f9f0584547426b8b0e189c254845308e23534803901d0b52520c13c8ebb201e390c21c850f04d6433c561466d9f5a3d5c7da94830ef265047d7465780ca1b147ba455f8cbe6114b218f688ab3232c03244558a26124a134c7c1165108f683a90e880cb01942d842359a1e09e470b40659e1a08d4032823d0fd23e3a11ec039047a3e3c1348bcf1a4e3e5422a8091275204cc71691fd1cd5115601c93cc84d32f3c93c8d2680cb09a411a823d092a3dbc22a911700ca515222ac23504d23dbc01c84552c024fc222ac23d046a115475d85591faa5e1c6904559846a09a422a829f0cae352a22ac66d1edd03763e785591d75019606e806484d308d401c823d092a09a42d484ab113a204c9f88f6e84d33aec22a855f110609a49e8828d01d63dda134cebb0d7a4f44146829b2c9259341344883a7ea38ea2afc49517e200e471d8ced0b365e1c4308e7688ab23b401c82e3092a239c22a829f04f245cc73b445599da352c3598882846b1aac7b98455047a08d42af93d1051a3f540b69561312a5f6cc1d455f807212542ac828d0536348413e9787120e0c1c7b482c3281251822acc495012639dc408975920ee221c83d93a329460b0c2ac855f24ba169c80e879d2021157e24a8e770126204483b93a3110e528c2ac97590abe353222ac23501c6195c47584548caf195c14f8f748caf08f413e803901c6024c408907720f60b0cb874455807212546a5829f28161acc73b88111a9a41dc443879d2746528c2ac8d46846b08f422a8e25046a09e424a84a908a623f4024847327a20a34483890f121612ac58f889b113e221c48694e72312181412586550cae613c186490fac423f52485c90b24f24042483c4390ef216fcbea93cb0c061ff2058c90b0162241a485c6bd0b2e403a483d0112dee3a5247ec23504f212a46a684730d7a353c21c93d70ef216fc7858b0b02da2c9c1918d3707322bd2430c29b1c45115611e886108aa4f44146829f053659247b2842d04d30c341848269059a4a7a476c0e311d7278c9e84455a57a09e424a88eb1aca1af46b385bf0162340422a8d5d033202cc022950e88ab1254223859108aa5cac25548eb84f200e424a829f0d6639dc2c385910162357c6818199016601149ed4883a57a3532430c23d10c223b49e8486199d209f41718039110623ac14f86c9246221847228e3d087249741f896a523360b2c393962691db0a7c71748eb9c861acc72045d1817a17422f6c65f0bd91f3e24a97e2847b3d2c36085b11e1a4bfc409889d05224ac401c823d092a3534475886128c21b3473b900f203a40642d4850f1d764bbc97a81611c861f3c74948eb8b623c341488039047a1254c39900691ab55fc84448798ece1fda3e7c04b2a1d19b601c87ce847b08f47a5431381c609849e8423d8cda038c24a823d1e1a00e4958829110f20c4c43086cd1cee16a475d92f520160fb480643139a920fb4366831290f319b47868291256200e411e849510f2218473b859b120e461243cc49530e6351211ec66d047a12542298e1b00720a443668e7710c2390436a859b1c7a391471d89812991218624a879e8cdb08f407184530cda35c46ed8da11b7e21846eb83ed0d9a3772430c0e3092a166c255889b113e2244486908f19ce4bd48cb8dd902fa4eaa189cf392562352a11ec23d01c616c443088791e423ecc9dd80390cbe3ebc189879c90f34eec43c8ebb11aa57fc44e889b102641dc97f92571e721ccc72e48d5892a302479b487990f2143c2d988eb0daa204497f893f1e7121e69dd900d0cbe1b5448548618b6261d49dd86cd1e423ebc01c879c8d574bb475d45b181c636b22afc79d1a8d0c4e146956113c108f611e8f6e854b197c8d6423da7ea08f212ed5451e5908f60718dbf01c636cc36680e32bae226c4768ddc81c708f418980e300820a92071c6ab0abe0c4c254964110c208f418986ab0b62114c2af8ebb011e19b498480e304ba254c6764861847a0c4c35585b108a6157c75d808f0cda038c12e88d5123663c4156887884bb1454984886111fa20849d1817d0256004cc938f0d04ba352a47ec90d111654b4a918d4c90c3012c984886105521134009802f21ae05f49d18821121a21e48fb8d4a90f31e14a084861b1e23dd2355c23d02ca038a2d8c453011e157c362866c8abf0c4c11e80e306cf464c009944f0a2a49da152c2a52a8e038a189c23d01c64e4c2af8313047a038c0b2808f08a616c498383672daa3aec3368d2f26f23ed21b3c31306ce38822e7c16531fd157e11e855f06260d9c11e80e30a2a16c439987390b9e38ca2d8c313047a038c0b28fb30d563aecc7f85b08d570d9c18980e32daa38c2189c23d01c64e4c11e80e302ca63fc1b380e3011e114c18986ab0da619b2355c23d08a65b5443088788627038c04784a908a61aacb6a83130cd921e62e78e3c8d570d9c49d45cf901e33b22afd39301c50d9e355823d01c605942e793070cd6023c229836708a608f407185cf11fa059428a92ef1eae157c7d7886182ca5884430455f847a038c28a80890b2e124c32d97990096021424a8447113a226c83b8887014e157ca5146ab91fa038c2e7810d121e08f435591a710f11aae47e823d01c605942e79307011e12a422986ab1d7619b423f86271e92))) (q (ReplayFast.packedGroup 6 0x203629480490b6200c403180f32312092c0998479001a038c1cf880d1d76214c42ac1551c6d214eb67818d0026009c0f2843325c120ee28a9097290e1db4810480d8a52012406e85b1029e233a3f7cf750f3b14a42d89191051a49240998479092a1e143f7890d113e12ac2c39868890b14a42d89249090a2ce429485b10f3a4642242c5290b6246441469249026611e407184950fde243444f84ab0b0e20342428fb2901b0a34360895d0fff60ecab047efa7c214a23f4c47515b514a606e8d2088f33dbc2d8847902ae14a223cc0dd08f235123e7c74d249d1e5e36a90428a53629c2d844f39a621b4c6ab40dd89e61e5c29485b101b60664335805f006e271406e4797801a0664151826f0f2e13cc0068199054616c406d826f22be204483b907b0d920b0cb9c8f788f2f584475d45299ee61b1406d44f389e6066211ad89d012106662d88453046a06642948157027a05540a48fad1e923aec9dd8faf2bce0644074922c8a531b3406d423581b606642d8849509521b3401b89b5012208d47ec4199801a036c2d8849509521b347188fd92dde59ea06dcf7501b6066434686b90a5119b635c8f728bb74ba4249452988a600347b982a704f209bc01f85f33062565c11388750bea44b40f983050c4a0b84329832d25925e1439641999e961b0406dc19901b63dd223cd3f50b61036e00685292c0a11e415385b101b6195a294c4790a5216c40ab90068a5300342d891bb0cad11e600682a70b62125423c960501b659ea23cc479001a0a9c13c826f0b62390c80394351022204c83b889d20f60b0c29493b5306114a606d95b91d7511e600684792c0a0a9cc2284f323763aec7b9804b0b624c8424a89b522be1b3c2c3881131964042279c2791c4911e623c800d237616c475d865f22be4b7c4084479801a46ec75d82791c7616c424a85a31369113e0ab9714877361fc85a41999eea11e42278199077214a47da43b99eee00342f988e51245066600681991f6a4b147184199801a16c424a84f30772390c7ed85db009a5fbc75d928725ea066480797ed20390ee62f9916511ca0ee436a8e4489e717ccc1d837088f33dd42798fb51f5a19b423c8e308cdb00342d884952dde182475d44f39eee113c2798f6f0cbe1e5a279c5b1092a13cc72190070cda3aec97a8417201d19b62d884950cda1f3a279c00d09e63aecb778e2489e716c424a866d0f9e13ccbf78fd28f9f4f0c44e88132a9e1e7614a8f588cdb00342f985b1092a0ac4a6786090daa4022304c0371365176e14a8f6689e70a547af444f9eea3dcc227800d0b621b4c7da84f31c6214a62d8804b0a523aec24a80370bb63d240aa89b5012208d62c388111026632c11a8fae8bb758849dd8fae8a530fcc990892689e7197c04596ef0e721c8475d85130a2214547d795051ce21664a5588e506e204dc0c088a311b65ab226cc08d0a2a124a227c44f1ee61b4c7da8fad08f316c424a8157286a26d440885870b16632c7d7444f889e3aec7bb800d08f25bbc71f4479801a5bbc48b444f9ee6113c3698fb2889f3ddc32f85b1092a1b4c36785a91f5a3d5c25589b311360004443845925b618149cd8fae86e30ac4bb8434fadb210e41f8919b2d4a0654393975b2c4e1854a03431382be0dc409640db801a12a4229803f04de591406d95068537004ca5642418cc624220ccd3d703a2465a0c4c2410bb5043e25e84e080cb169caab400d8b6201940c498fd03320624024810f001a197c96f98a8801b0624032800d0d72488c08793eb1d7649e47a08f452c42592a087c06503120034087927905360c4c3628f3e862706640c4800d00ca125422786c50d9e3d1a14dc6c51e850666032818931fa062403286d3277204cc35c800d03324fac75d829b06260d3c70c87ef1e490c4e0c4831305360624032800d0da64ee435c813303324fac75d834fa76e385a14dc18900ca003491186d327721ae4099819924f20a340718f271c3a03ac96b8f4283333d047958e1f27d649e475d8f450b6606649ec9909084609ae219929e831309ac0c4829b021e197c00684951e2a14a496f976f1e390a6e0068f190d8a0192135d3bb031108d624a881f11122274c7741898312003411a4189801a3c243698064821f003403286b91e350036032849504d64c5c486889f28aa01941358255092a4c5c402888729ce18bc304890d113e12aca1986cf0092020c01c844720ee20349dc922305361b4c9f5927909b213cc23c948520f60fbc82f885510b2214c3ff883b10fa0624192810f001a0d3a23cc45304d6019436284952446095498b88050d9e243444f84ab0952017c3138479110e50cca7386050cda4fac75d927909aa1e743e798150ab238a23e7c6b91eed1e7603289131c5e45c47cb466d8c4e0a14a358c210e12317c2798b6c84d74fd4135465782923aea2acc28d0536157a135c0650cae1ae4367826b0266052409e81551d76156433690071a8a402413c91831c764eec800466d8a2a4bbcbce8f6884d7019436786b90cae1254369803908a602444da88111026221c44e866d04d659ec01c80911022221c24a89b50c4e12a422984710f3a35142658279163a4dc40258e3a8f3b197c01c80911026227431384a908a611c424a96430f9e1e7405e87e91a6e543c13c804b1c6d1fa601c8091102a20ac24a89b50622) (q (ReplayFast.packedGroup 6 0x52cc3745a78b3e03dc9094557865e10ea012c03d004913ae0588fa888633aec2e2963d163d0d0609c88f931550b2e9ae8ab6809f013c9848133234e022432f89971732141c7b68f6f1c4a131c2ab42498cbe2e6435586830ece01ce3ce8521097a086a027cf6d1c4a265c027942300a601ccbf4824904bb08d47d886d5202d09263c2816d2c42641447285bf0862330c3fc87fd0bfe317c3d190f72b4207a2039c997009e01ccc82942313c236b412487210b660adcc2289d10b4e0d047ab424984923c5c7d88e8f2242402ca6392fe849321d411a40cf8da63eba039c997009e0924c829423019e5f441cf80731faa0244409889d04ba3a3c97e850d20150976a4186cf202101ce0398dd88493014c32f87212db200840088023049203f40ca926e849348e447897672eb60922067c8e50b7e1de421c80cf0ffa0cc40d8c7090e5d033e47285bf0ef210e44b687fd03621c2462f925e80e735ec24d8591030e35ec2868dcd1b425f441cf8311017a4d0441a8833105622dc06a80cf09de1592027c99700e6013c12e8267a846269212ec25d132d013e6d68073132e508c12e87c3009e3c341488f4a809f013c786425da8460aaca25961112d60b2c83a88f104ce0aacb08842d12be42f42e181ed099603b4c2640739b5a01cc12e8e1b1c6e383c71d8bed09d6205a12ecf6f09363f542cd949d1cee227401c881304b9269e3ab911e846b1b4c64b40739b5a265ca11807313c208d44d2ce310da638fa11ad423046a1f0e7d686d3200508d6c4e8093012a00e40ad8f2c80e7508c03982351c76386c71b8e4502b61f0ca4c4235806e08d4801844f1fae405c04887c3898e1f0c40b4235846a1b3c804423582ae08d2039d18300e60a344d28e3b25a638f24d2c0370126204c44e95d72906400249dc9b908cd099e32f89af032a137c30c86a324de1614010965d0f02212a039c08d12d6508c02993cb04ce23c40c580bf1276585c2eb83772f6e00b4b2e80730ee6546430c970892bf0aac4b59611299e55c44af499f856e1a2a027c49b009d265e0588f6a931f0cc42714989816236ba4bec179147224424bcd02d127925c60a3854692db0b3c3d18425283d25ae16784230611259615380ea848b16e432f91ad0f42656c122987b05ad258632f93a50925257e21682ab2f0a1decb0b8957ac5a597a4a9d61701521ec46564951a45e03040164947846e0a0a49fc6f9220d24ee34593fd25d5239e1b881610a2a239c34149278032008c9438a1d045119ce13e9087010248c407e80ff20ea5d6c3394923882625c248dc51502c2408248bc80d026106de025800d1d12350c0db8ff6920f145c4834913a0ea0202487c1711221242e0a38d7e92131e6c3fa4907919244f484b48fd908661ba476c441155123ae15a95609033061440c48e78efe1db4baa931891c3330c28884ce919f00dca9d488b8bc22392441d2c507d921f639c851311ca17bc2fb995290eb0adcc22486b92d2452a42cc6431765212e464884a90ab16346fb485380724c720dbc031036d20eec679242901b240c9d847ff82d24c123f7c49d09ae1624afd46abac2e1aaa3cec5210bba130401646ab91a6148437585fe8c171cec3f1878a8b63246417b892c8aab1f8ca0745298f264b1a24ac17b150665ec5444485b1261a9a1d5c6830df20eac3c54479a60249fa239c63b16890fbeb8f8f4887cf2f7c31a8be286572b2431a8acc86072b3c55e838d157d0b9626080c481bb037469142c78e661ec40cf98c50517006c09441c3899661f454840e38f4216d42c040ddb16e3ef412a8f2281b3203c6e240b1801a3db2054c33321f642ea041c5c303d1018e1589096801b16c40718529015219ac058919113be114c25480dd08f214a42d880a90d9a02c48c882a10106036436284950d9219d401892490956070c75d828b001a10b4031880520ee41ec7b982c304e24602031c4530952037423c85290b6202a436680b123220a8404180d9092a1b2433a803109560a2c14680492312018c1258305058641ec410888b2d650a2e7a48f570efa11cc59340b18b62626c29440838b6214a40548479010600340718495088e4644146828b100e20144868887113e50cca7386b309561354302866f10d615547a793eb1d7602c47219171201d0a2e2d880a90a52464433580e313be0a2c07185b10a5202a49249191009200c403180f31e9e3894216972f02790a2e35585b0816338944df8302815314a405880a905163dd2054c5b1009200340fc8495102220544099077110e243483d94e723120bb431880a8851711e405885b10a5200c400680e3092a49248c88133051a036425581c31d766254172828b0f3a0b1c19583e704e204cc305839e87cf405c1a4c6bd20290cae099865f212e521c94985f70bde1db4890921920410b1e3678f788517003414582c685cb0a3436086d5052a1ffc7b442c79f623d5c2f986bd212e3ed2145c4790d721b4c36783e71f6903662d891910062012400681f9092a226c44f9077121a41ec9d1918900c60b9411880d907de23841a4832b0d720a2c16340b18b6214a401893cd0a5216c40719249232212143f789df051a125442984ab0b0e11e409985290b6200340718495073e203428a88050a9a221c3bc943309aa20ec9888ebb10aa161c01891710161214e146889f121a) (ReplayFast.packedGroup 6 0x311a086cfc302b23d22003c65f014e022499a851d0a3e146c02780070d0a597489e870f0e9e4afca7d84f6800f197c0538089266a147408686090cd6013c003825b0b4a483434085df0c324afc37a87090e2e1bec5678797023604845668a9f157e0c0c3e683eb31811e5e37d8bd51ee61b4c1888f488df762dc12a8fb08bbf121419b8b8b0435096e00380a70cbe022499a851b0c121a0c0fa92bf0ee6624412e41f58c32177c0fa8484800f029c04493350a361824027865f2daa033c0038681002a1dcc2e4825b0c1b463c30982d523f6656a12dc285046a0f94781825b17b90f9611a87971f85005695f86190bbe005404e4007814e022499a828d0cbe182434185a5000e1f0a067c11b11c5001e28d85e1006a033cae7889d108e3dcc12a800707c9033e067900a8c13013c69080a7260a04cc01a80a70112197c15693352cba1be4342870f0f1625843a788370a0e13dc29084bd09721bec8c7861311e60b0c167995b0c92155430686091c751bee0538089266a197c156965d0df21a14387878b12c220dc3a784f70d55183645a91288c13166c29890a31142573c71e44f78cbe147495f913d0ba61a9c16186090936011c844881f1042467448690a1201613dc80146099c7638f4c9184f68af30b442bc9083276217b6203940e8b4b17c42f58559a57e4cd224bcad515ae0e0456c43eda81e4ec2148c47b1585029e0538f6c84a7205448692f6814f3c34053804f1a4108be0be915a814f029c4c480a712da197c1488627231e0fb4309995b2176156400c886508ce439c24b82c3006a02c432f868d090a251448a8929045e08e4306891911a2093c12994ff225235ba24bc61332b6197c85d85590032119c26a80230f26463c16199050b4a36d424b85ed008e21d22f6c4971ad214342c888f6852317b4148896d014e125cc8280351b6e09546b898d51af517b605395270c110a4614880a712da013c6db82551ada126c023803525ee201483b90890586235c6da4291814e25b404587211b69029e05880a71ed508c60588f7a814f25b432f9905014e17b411885530522463c309995b2176156400c82d708ce08e48738919122a093ca3d429185222124146984504690a46c828291092e00d48c8879f1cee2044472859720ee3934a4d8eac846325b405385ed0cbe08c48c7861332b642ec2ac82d7047224641278f4a8ab3197c24986fb28f22392118c96d014e013c142855904aa246439082311091156644585591231222e390900a90c31c8423d89308bdb25b405388cb0bd9212612a8849111608d22f6c3ed0bda0a461488fb08bdb0fb432f879f0d061e142f6479f8bc221242acc24f1f6108c61488fae814f5fa4a9380a70462463c1618fd52322204483b90ab1c4908c6bf4823104aa1e7c023855925851e7e24b803510c21e7a118c497006a3d8c3cf40a7809e549c11887210032008c2d289a90bc208c4390801900461694bf480a704aa21242acc6cf0ab1212642492c291af26a439080190a1e197c9d886a70f4e186446b877f0e2a11ec2a4856f08c526a639080230032197c341877f0eda625c46bc6f309b6183e23d84628b4b463c30982cf32b626bc23387a720ae5d6c26d913d0ca6183c8c540a78a1e1c8432f8f63232220444099077113a38b424d8047293a42ac0538587058605f415286a70afe63cc22d8a210fb23e7a118d7e905c63d84a4c8815121a00d4118825525ee38aa118d4991026227440a890d102241dc01a866b0d1a38f424d804721564bdc92680a70462094c2d288d68957125c8a884aa92db25b47b7457985a21ce48418579276126963678e4492db4fd46d6495f8f9a2cea47bd4130955228e0a2850b231921d6a3f907718ed211602390a09073061c2c593c487cb0f94850404f809e3db241ad8bf016518266ed86d31b7d0d0674393871fd5013e027827901623daca1188cb1ee5013e0278f6c8597205c8518843102222440a88185094a0b2c94c426782fe0614730404f932e1824027945104cd013e4cb8609011200f4a289423009e20d4c8298630e423aec1a08fb11d1e3f5c8058ea70272166447c883d2d110d0636980890e4200f4c31990528a23ebc7a483411ce120d624d860928a2265ca11804f1d7620d48018fb10b4620e4747817f0daa405cc2a88f71fad20e62d1942328a23ec4012873320163f5c0c28153236a210c45095b8906b013c3048ebb28a220d436988391f5920d63049451009e265c75d865f01122e64399963d106a226c83b8891019e126c283818528ea159e2b382c30f264ec241ad5d70da63eb2304ce25132e1824c829423106a36b443a87211ee62114bf486d307e521167ea9601108a02540a78f2c90eb36b441a849b132e1824c82942310ea3c5c753803920163a3ca688137000a41e243ac9970c1236b441a849b320a257c36988752fd23ebc738947b1145257e24d8f371cba0614451d4ab026e50ea43ad9052c02211601c94992ffa0242304ce251ede20d4422849b0c11211641a85a3009e257c43a95d7303a227c4518d7b112621144b6817d1aee57524b6c51b0afe1354c3e80f709fd257e7b7895f02a2126caeb89b3287600e40c28f3692bf3764aeb9321113a23c600080051052261243ac8352bae226c83b889d1052013cba882c330ce51fa2eec0230bb920d60278eba8f3b)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x69c8958337044a0804137847a8757001c153868b02ee35cc0d483ab04da44ac37aca8106063d847098819030238321d5c1771ae608949648713143a332c1d5462b800e0a9c12441218e6604822adc15502b23802218c5990bbe156a12ec25d18f2277464a8389194904860038121086215de2ef85768c1b3524a598609a49238fc43888108c0f378480895e12011168e71b85a32939177e153832d04be44ac10b868a8aef13cc2adc2a70d164ff4896855b061910c60908007313214ac2cc85f7257e15dc00381210b3214ac04684310b4b09b49948676886302340039899024216642fb92bf0ed614ac21891bb054e16949e5830d03c211ec8168c9918fe0e8c66445a59ec24f2c1868f692d9a07842cb847b19921f3466345a3913a226c409907728fe0004023809119c9166629582a70d164ff4112855b0aef0b3c0c789168ab753ac8d58c7c8a570a9c0098027017e030c111822b2a0a09b4a75975b2c5510c609080070cbe0a9cc4c84310bee4afc8109513025e240c1b9995f067253acb0f4121800e05ec09084f30a4f0a9c3458431225609b496544f3854e17dc10b910f061910c6303868a824305ec66081210607001c1538a8504922a241d18389153646ac545425f859e097a12ec40b317631e2121c47b15b62bd41d18389164e46ac57f4121811a001c1538f610486097469b805304de0c0c96484312e3a0d549658120886305ec66083ab8996171460b8c2309f62d6a181c00704de023432f82a7313208942fb82c7a57e2e6212fd3b107f60c1212ec05f198205ec128c47b151d092616793b107f60c22121c5990b163b6a100c201059e23ba100d6272652118a090c70b22561a2a067c965000d02c6820862a814f04fc7394073808e129497b881d2111001e0038f6c809f03e493d400781623dac0538089000e1c8499a8511009e01cc38688e4809f3c340538007009e048469380cf0da63472090c0a7000e013c06782850242095414841f5851e3d62090c0a7000e013c06782851ea6093c14840cf81124cd4390865f055a5044c2292090c32623a04cc7810d1100563a58376800f3c3402780b10132350404c80a7000e0ad400a812130aa02c406782351fd9033e04c80a7000e0ad400a81210cbe0224399804f01621ffc41b9097195a3aec23a8723019e3a5c9b98e46819f168c58f40998132013c6a2804f002a026439980cf19f2156c67640cf809e029c0038015056a048432f80890926145c46480ce8133001c00a80a7056a0264090c65f0112241c24940999ede029c00a800730aa026412e40cf983e186437987810d0d026632f80890926145c464873330aa0ad43ff883728221e0437986190d4e1a94161857521ee011404c90a1100a41dca3f89a481333bb471f93c91d1d00564cb80a7002a001a039c65f0c26623a00ac089266a615415a865f212e5044c4787810c2618642ff400781623dac0278609014e0054399809900e6001c69b873301124cd42838d251a5e04843698cef19fe358c0a385268133013c053801501124cd43998059075611eca62857711c500560278609014e005404c8073000e347c06786d31a4d033e6988cf519d625c4699407381124cd432f80728133005430480a70132022499a851d0a3e197c309988f227a033c3414099802a001c304804f1a5e029c23d843102ba026436a8d4e8133186c1428089266a197c2428619257e1dcc9ea8e83013209446a4410d9206560c1bb40cf8ee607d495f4015802a029c044933500b20eac027847b298a26e44714015814e013c0868089266a147428f865f231e184c89e82d527fa1a0ccad8377019e0054163410dadaa332c2e2847b163d00560449335019e197c3408773002902666258bd918aa14ac279405d8fae0e1c7b440078c12001c04c805d014e022499a8507009e197c0908073050a11ec08698f318a608d41f28f9f0b421f04626872318ad048632f8089266a145c46482a50f421a94caf861905ae1bcc1fb877324e61fda086d8b71a32095449583ef1eae051c2938e3480bb02640038609014e022499a865f00e6197c04c80070c12029c0449335009e1aac34186f90a4212f402e800f0c1d017604493350cbe0174039d18f0c260eac121848480bb022499a865f050a1aac34186f900e60174242845d158662dc68c82551256097c41c8e348133013c30480a701124cd4003805907560a1404c94d304920c0a04cc089266a01641d5865f0d56048434193fd01321be429086eb09720c8c100810d158a033455e420195122a5c1008a828757184ccad84670e8a6472181c2850df6110456082351f4a3e7a124c0a701124cd4027865f0f42656c30c884b0ee61a0c38487f50ad25f1a090c05901124cd432f86ab04920eaa086d8b704aa0432003c0a70c12022499a851d0a3e013c0038121227a0a14181870f0e2a1bec7b7847b18aa14ac62543038606029c04493350242182495f85d301124cd428d865f0a3a121427bc33709c6086a181c609014e022499a851f0a3a048489e80072daa096c18186d31e92054c76543039dd2052c7e94121814e1824003865f01124cd428d8683024207d495f8773312208d412dcfd702b2400a090c65f014e1a0c0998089266a146c304804f2daa00543b987130c1a172414282350882043412783e5029a3c0c76f8c41072e) (q (ReplayFast.packedGroup 6 0x33040bd8a9714be23bcc9780c906c20d4c1ac8a9915122a3431a81ad0702043454548ef952e24443b998990cbe2a0c31b88ef2dce0bb489687e5018e2a1ca5b995f07ee0b5c450884b106923be69a80f51da5235e1fb86a8889f113cb5448d18ff21ff43d191b69117023432f888b04250f96046893f000e197c3a780cf3132089414d828d2e1204c439987070a0e623c307845b28ca40b41f2429db132197c95f86f3021a0a72465cfad02b636fa227c44f02b237ea041c0cf325e46ac8619653031a146c04143e59ff2376c04a8817214614c41f248b588f62fe45f58c0f32e63042172c08b05ca084a450c65f0ee61d9c95f810d2ead21d632f8007313221d48d580291472080423d808b0df2197c5cc8a39000e0164c4c8463097a148437985750ee63052014c18d2ca604a428e873f00520a6a445c11f173120dec20802c8c73132cc458fb11832306c31c8bda872720dc6538c8b0726326a43cc7d90fbe32ea406c12b025e496c8a3880c90eb0f9cb43487190e20bbc1768bd690e32f4c17b8bf290cb240cac1837490ab381c82193f520710b9617287389093212466f87db196d21263ea87d30f9a32d241ccf5d0daa3d2241bcc1318020e345fc438798062fd45fd838717ed20761758a829007430c48e91430c191ffe5838b47070e2c5a3e1c1e725c607ba3cfcacf15a22b323cbc40706391e4681685a48c1b66646de46098a325ac21a1cb27164a1ee459441479ed2051c1a145598ab23d722efc879255a1fda1c4c5df071252922efcaf1072a2bf22d2c5a5194232aa2d2c5a507320e3465145a5991a0e1c64945a3962e1f0458d459987ce5c241b9810c86570cac31d86371685162ecaf857785ae1aa22accf611ed2165c58f417782ee3d722a3d73510060e1c1cc8af08a571ff43cd92ac8a4f36147508e81028a3f821f6c1e703ca1fc430583ec89e7117454742cf859e3d72218d5a30d5103264b480c905110d0e54483431515100e21396c507f64ec21f6d6c50d510f9e20384030d51032683680c8828f0f9c0a38e0087cf056c0a18ea482ef1ff4075cf490daa3da2067c0eb000e05dc067857702f10c0e23d946a819f033c7ae91ef01d64b24003817723760c0c10b83e71ff10c0e96482a70d16149c8958a3904da08047c342cfae52242c6f740eb82ee033c7ae8007054e626407582cf08464ec4203890317fe05e429585990bee5c22075c00702ee033cc4c83030bee03ac1d5c179024302342ac40eb800e0a9c0758f5d02420eac8d584f317fe44e421c89992761048615380eb024246ac2798bff29d644e421c819507d90486153865f2ace59742188839024228e2218c90306ea048ccaf85a52c3e1e421d5c2a72cba10c41d58a3889e70a9c8d5884908722ffa218c2a72cba20e41ba83ab8a5604aa181c00702ee46ec15380eb019e3d743458431285208948d5817929d62ffc21c913927621e7ca074073806201ca0bbc17b02ed0bfe6f788551be105de0bb8007054e1ffc279868a83d34afc09541779982033c1818f5c824314ac09740cf824205e40bb8007019e0b3c21185df2762240c1d540cf824228e400382ff0bee05dc8dd80cf054e07a410b92c9221e0c14161860d07cf11ec7d341e98242001c1ba81e914720bfc0bb91bb075610e421993290f861e5a1d5c1e9024228e400382ff0bee05dc8dd80cf054e2ffc7eb83ab04da182439583e68757001c8dd82a7060a0b0c2d185870d9e3da499e93a525021d9c26d950483d3048451c800705fe17dc0bb91bb019e0a9c1d58217221e287418f8305224e0b0c0f4858708f6168c6008beb070630121d5c00702ee46ec09080cf054e28e41d582cf08464ec44818bff1ec238dc40e85471cf90eae090817705fe28e400391bb054e0dd41d5858b08664ca43cb8209043253acc3c93b1281e559c41b4797854e1e5c424cacb22361be4423c02304451e5e3cb8839991e2fbccaa8be68b172ffc3cb43ab8242001c1ba81772376033c153989908722ffc7b088390b1609b4a7593290755162e153858a907305dc21c82ff000e46ec09080cf054e559c2c5826d04120864a759329106f03bc307458b94720c141618e370b46162c40ecd3b1b9e41c473f42ff824205e400382a70d160bfc3ffc713221e532c89545b98f4216e43fd42ff85fe048400382a70d1643540bb91bb285208941368a390c1243d41f384230f8753ac3cfc4df0c1d0f9e5ff8f6908f60f9a304c65f2e8e16e421c970b29d50bfe0908007054e1a2c86a81772376033c0bc860905fe0b3c21193b117fe1e8c3cbcf690d9e3f5a304ca3902f24b24389910f225609b410083050586376c3048d4887cf30143ed8c1085ff048451c8179000e0a9c34590d502ee46ec32f989928520894a7583ab281e1aa417f8bff1dc23da21d5c7730ece1bcc26e860e828f051c6c5420187ce18ec31b8c2a82ef04840678007054e626432f8d7302ee08042fb83ab0f2e00fc137879f25c2088c8ba92c92e3a443c37a884a8f3f197c011884a8f2f04840bb8d7304a10eae1008121019e0eaa37ac955133a25cc4bb89870c7606ec76143ab835205dc6b9800709e61bd2100c0cf0c56048400382a727fa0eac100879704da53ac26f89af0b0a1a8c3d0843f06111e5e00382a72cda1a2a37dcb4d178e13ec5e64201800e0a9c345862b22ea) (ReplayFast.packedGroup 6 0x82c1a28afb074e2b52105ca89150a0e8c54d418f9eba3d241c7818e8323004cb45418f950a0bcc5414123819e075c00381190cbe00a42fb989903220c7c10b971d065a048c3b5885102421be48d583732a0a079425e847b298a449a091c02903225c740038221042e4b2406781d702325974128820b045633040f28a39031e048c40642518052064400382172592033c08c82510417597400380eb04161fdc3cd90208323033c0eb8007023200a42fb9899070a06443b5812109f906460c88f5d1e920e0c1c7c6d3089d0e1600380cf023200a42fb989917fe3d240908a39070763d4542425184a20e0c1cd838f15f90e0e56b838515b10946545825115090dce6b985e504162a2c128c3831519082e7ae8f492dce1b4c29340c9b25e0d64064419198e60dcc54683951511063e045865f0bee626495f818d2ca61daca89812b120609440098027031e4b2410b910f2c261fdc7ab80e50c1a2f4417b8be8831f088c1b083592c261fdc072860d17ca3da208cc65f000e00a42fb80cf31320854106821d043e1a0409088651472075c99a85e70232496c016805909e6121208cc65f09826104062950504360cc419a80c70e8a509c2bb4111826231f40c7969280f309cc01f80172d2609441f3812c805301e40298007007e00a4067865f02224b240c8912b063e1a2c37382110232043403b832b02f6077c0ee8855109203ac3ec87fe832300fc139835500ed04669648053007e084403b832b143a113c42a87130c720fb410581e32dcd044632f8685000e01e40298029019e046413981910222222c0bc41918882100ccbc41118cbe125451c8865151a06443ed87d51dc22a640888a9a892b001c1038273049600fc32f80172d2609441f3942d032256a46608495151a2a2c1c0883883233da42ad98088233001c03c803f00a600a4067807718c60cac7d881fd10a9020e5468a990f8a2a7203cc0790cbe033cc9780c9065e0464014808302f605e40c888e30ade42e22d1c5a30fb61f245a445b994ca2b8c27d8adc8adf0b5c9d885550e7615ac2b797b708f65c62041c079019e64bc08c91ab010513468f78f5c810701e432f80cf325e03241a98029217a430c0418a39151a2a645448a8b0fb666da041c0790cbe033cc9780c906a60d7c19781190052075c37c869b251a0c74a5086a91982020c16b43e58c1a0dce56c970115c90a76b0985471ed108ae5468a9b073a2a1208cc65f00f2033cc9780c906a60d7c1b0832f0052430c075854712060ddc35496130dde1b9c16b855b09a2016405989b102325282075c0eb1eb907be3038ffe83af02344be40e58ab63da203cc029019e01e407281ef239a075c0f1835b080647b20f7c0cf0052197c0039899045604cc0bc808d27fe1a6c99a92bf0e0e0cac80b81fd03dd0946086874706e6657c19c422b81ca033c0148c630656113cb738a8d2b362a62072c0cf005201e400380e5045604cc0bc81d327fe44b4a5b96ed07c908ae0728029217e0cac227825081cb033c01480790cbe03940bc93ff032207b434d85c283fb1b547fc41918cbe0f9c0c8818d281e657c8a386a883df3d247ab8d351f863ef46e38fc90066269a072c0cf005201e40f281ef0b8607f41284079888233040bd96e715062a5c546863711b63b4a014c007005201e4029822b06be098c03a846301ca56bc8bf8079005208ac1af807500a6118cad780e52a32197c9ff87730ece317c2dc810d2266138c25e906d07ce5e940039899114228e4547422b80f2001c01f8029019e0fb407e822b22fe01b4b55422b819e00a400383ed10d605e40ef81d104561dcc3b3829c90d7001c067802931324ffc3b988a118be28e43d1d6e704023ec236cca3910ca179eb7383871e910fb6660817b07da5b9c213c0c72f4d0fb626581e7b1162a4203cc029019e197c03c835f325e032203cc68d0cd6001c0fc80cf0f6e00a403c865f03ce075c21388e327fe1f942c541e78d1a19ac00381f9019e1edc01480790cbe62640f3817903be0744046822b0ee60b1a115d3d50ffa1fe496487a30f360a6cbdb41e783ce001cc4c88a111e5079e346866b000e07e406787b7005201e49ea92550456079c23d801b2266118a115c7fd2e1623444e4821a83cf076409588f280f333040bd8a97239e21ac54196e70c6e1b6446c887b0bcd00a632f80cf000e4ffc3b98767005200fc029807700f209cc13184cb03ce5bbc242845b04560fb445a91470fca4ec2115c2732256014c01f989902f2222c9fe822b0de6009c26148b58ee6197c1f681ef228e1f8c9d841e78cbe4ffc3b38007005200fc029807704e644ac086877300f231940678cc102f6079c3f288d70875079e3db81f9152e2a3454c8a89151618d44c94029a7fe197c06788ef005222d40f38179011a23dc0f6811b1731125e1c4849691ef64bc32f87e32a06162a45ac7e5086e21d6caf828883cf00a447793ff0cbe07bc0f287e30fda657c0f386a885cb461c59041e7819e64bc32f8969083e1d9c3db8007313204344509147147201641728bff116900a69ff802902f202343b9865f000e6264163402991de4ffc067865f005207bc0f389bb0fca657c3548875228d00a647793ff0ece197c3f187f132be1aa40f2865f019e001cc4c810d228e00a4479ca3904a123be9ff87670f6e033c00381f90cbe))) (q (ReplayFast.packedGroup 6 0x2742279c03f313207e499a8345072212e41078c5905ee13ca2bbc007076e00a22b7c5c9073704145d9423d800e62642fb812103fa0ac4029865f047a1dbcb11950532be1aa419c80c106fa4a7418695a30e1658a211ec3b7000d07f601f82b1065a0c542bb876f06fa0f5404f8172832b001c02d85f700520ac4c29856f0e5607f411e84210736197c07e83a32d262e640ca802124dd0e6e210858c847b001c8dd82b12a9662642fb803f0242165c1cd826300a65bbc32f83a3173200841db876f2a0a136c20b823d0ae6162a1dbc2b128210e6e15898530cbe0e8c5cc80210046088c26593492a0a1dbc30487a7076e28647ab839b12ee25ec17889868b2f001c01f98990bee0484158954b020208248dd98530cbe1a1c3b78345142a0ba2080c2b130a6197c1d18b990046088c2658687142a0f441cd810083fb00a402d81fd000e46ecb77842109d1163601f8053056203f403b44e98562197c274868683fb001c01482b130a6170c0fe4579a66a1d2c1a245778562088c1eb802306fa1d2c99a42ff85ea3d5a0fec029000e0ac4c29805b205a17dc2b7872b2dde46ecc4c81210aee2854c2593350f26141c0fe82fe8aef0ac4aa5855b8ab63d5a2b7d0af04e60c5421580ff06c9026604c8f5681fb03f4036950b20e907f636881fc8ab73ffc36988548a2f400c920900a89e732d46498c47035b18ec0d6405b8052016c32f800705621a1202dc05b000e11ec49883a3266912ae425818f125a566c4a4441787ce1eac2c2440188021f543ed8b4688032c5c3e68b188747145cccf438f85ae24847ab42e9831e3d5a124d0fd217a089204ccadf05d22bba038c7d310f1016e00380290562614c2e180070052092420b805b000e00a415898530cbe01c4344876f078a431c279822480e3001c014841700b60ac4c2998990cbe17dc038876f15960f1486380c904461a94379801d00460e443074071800e00a420b809900b60ac4c29807100b20e3c8b48834871f10aca134071800e00a4158985300b617dcb668099071e06a403883a3266a5ad42008c29095513ce1ac88748957333c66680b1206910066148a9480e3001c01482b130a6016c2fb96cd06fe1a341d88979266a5ad48168b3f160601c492c43a3927a0e8c488438f80b600a42158421082e001c15898530bee5b3404c865f03de12ac18e807110ea0e3c4d1879f0802095c6a144ab90e6253220bc05b000e00a4158985331324acca43842d0bee0f2c4dd85c902424c1c61481ef15321f6454a405b800e00a415898530b86016a17fcfab28f612ac7d7405b8052001c02d82498082579202dc00700520ac404c805b30a607ba04cc00700520ac4c4c865f011a4cd428e851f257e541404c405b8492001c01482b130a6197c17f86890f021dbc1d58417266a148425e847b00b512568fa973330961f745a4405b88c650a402d91e5062a64bc8b544178022008c5208227325e503a17fc249000e00a415898530cbe105c3b782ff2a0a4cd425e988f2f8e001c158865f092a43d419684e9ac46162a24ac5a3281e1a8cc9782f31f620e3c0f3441788f62c9c58f87d716150bfeac08a148493001c01482b130a6170c003809f000e626495985f7024200a41589853092a09241cd80070562614c959948702660bfcc4c85f702420e8cc2542ff8562503c433912f04bd092600380290562614c0f78007256600a424a82b130a662642fb8121290e15e420b8d431fee092417f858d1d3241c472442498492612a20bc9a33096503c12f824b0d9e105a24ac007256617dc01482b130a61ca220bcddb1c7e4d2c6a44401a0623a6c7258d5120e237ca1f6cde12012105c80842498492503a1d5d0fd22de08921d1c3a3074f04f460543a3873616842cb910332cd0e6e49a813d1b150e3e1c7858d0b423eea067c0cf17c10e3e7e085971f710bcec1e82f317c101e61288078870b584c0f7438396221f2459f431f885a0f5c2008747023109463ec87c71691079e59d863b158d04662168956819f0bcc1748aba80f3257c59e4029800e027c01480070bee046401f80df00a6033c32f8079221e27ac11596c7087a079c0ee81e3007e17dc06f8251011a28e41b94251a0ea0e0ca8541e7800e014c01f807704125a4c00b8179147225f426580ef152501e601480070bee046401f80df019e01e40f340df98be014c301807680f3001c2fb989907560e1407e8007007e014c18f8215041201d4128846301be12fc03c80c4863f0e1400385f700a65b1c18f98990cbe0e3ca85819120ea166451c88652dce2ffc7a4438f8bee626432f868102421b621c2c00700a600fc2fb98990cbe01dc10a8209075600fc0f2825107ce1d74b4941e7800e046401f8029019e33040bd838503ce09cc10a820904a21cf20f3c4cb2dce079a1c2c17b1982014c003803f00ee085426582510cee01e4c208a9280f308242fb98990cbe4afc03c4383841a1a04484834486e7132c080434580a600fc01684e926690946265808d147225ec4c3898d05ea622a115c03f08764694b1b41778f2205da0ebd4472af5063e49682f51239046608c8007005217dcc4c83aa824724a4492838d1299046632f8007005217dc067811903ae048c88780c9031e2b2c3b586f90446541400e84bd0c1d063e0038119005217dc091910f0cbe033c064818f0417) (q (ReplayFast.packedGroup 6 0x1cc4c86f309b6143c39080212692150420b857f043600fc83a819b00ed0176014807d0e42022cc82805d0162466c1f88959054902c6014807d0e42001ca43805d129a197c0789581125a25243e886f7068e3d5c05888db1de502c629181f90cd60dfc15883710ec6247449282f1042e246202ec029000e521c03e87210116016c029990522465b1c02e824503a2466a02ed6d92c42001ca43843d00b901f603e805b00a6001c01480b101be1de43c281010881037e058807d00b6014c01480070cbe037c078984513d60ac411540f1800e048401440df8162016c0298007007e00a4c4c80df11ca61142fb821524320c9c97740df800e016c0298029016201f432f80df266a00840788101ad8e100c21e40f1807e0ac41b8816d0842153c2a680fd03b601dcbf880f12d25037e00380290cbe0322058c07d00526414058810101be1de40c3805b00a600a406f877f000e62643b686f301620404c8290d50ef2123c011802100fa00fc32f96c72b02048c0c78541098644ac26e82292d2642ec22d894130463f5a0c7ca152256608c7b4412380521de4003805b2b02641486a802300a61a040ca821705d228542a28bff031e3d2206fc1010162001c02d803f0052641432f812311ca611443285f7042a0874113923d122a037c496854712922464492892907d64fe2113c0290246001c4729845043a197c058990510ca01f42df82270b4a0acc7b986d31ed90ace7a685911f5d089e7ae8f490da63f5a091c1010162001c32f82270d120acc10881231ed224b44a683991249048e003958100fa2864481812310710ace003802900b602c4080848f044e008c029803f045201dca0a929b0a9d08f6ab98548844f001c2fb810100fa1ca489281ad9eae3e7c3698f8a832b5b1c01f92e08203001c014865f313248245cc80c98a261444a8286828163001c014865f020101f602d8007007e00a4c8298990cbe0a9ca2897e904f209bc8dd9487016218acc2281a92412503c2e598f3004629042af92e1007e008c111835502e224e437a8e4f0286367a02dc02910c2016a02ec7212c4216ccb6c893d06ea24a4496894d24aa017202dc007005201f402d80b1320a62640fc865f032a1edc43e88e5308a1de44f580c909d217dc10e921906ea10ec99a835d1292246409181ad12490656003802900fa016c05881218cbe1104080c2b12ac102c632f82a72fd24acc4f598450bee10fc136810080b704840149905000e626432f805b11ca61143bc85f70562085410e80b080b7048403e8029320a001cc4c865f00b606549048187a47a245449688db2b1a393c0c38ec0832b001c014990500b6048403e98990cbe06541598227243213f42e5847b0ab2151c38c96ea844f641499a8739247a24b448a88db1c9e35ac7098143121d06560039905313217dc90c93350e7248f448a894d125a236c7098399073a249410e891c80b700a400398990cbe0dc42fb805a824300a4c8280073132197c15397e92566521c43298450c5617dc3b692090f621ca48a1830d123a157c10b838880fb0484003807d0052197c95988e5313206543b69209218e022c0dfc9eb0b15065603e93fe8243001c03e802925662394090992f037e1dfc0ca41bf82420cb4014807d11ca1cc400392b3325e197c1b881b3320a19ac0ca86e706f611ec1134121800e01f40908029320a197c1b892b311ca06ccc4c81bf042225a485e823d091e144490c91fb2412138c38d887508f614dca629870847b64141ba866b266a2524494892d124a10641c0894d1ed2503c2d141bf800e01f401499050cbe0dc41ba92b311ca06cc33581950efe11ec0df8731044f2bfc5858b2708322c920dfc6eb06620c5c27194b708c50656003802931324864394933512922464ace892c8243001c014865f06e24acc47298990d120924904801100460224113992f281e200a080d89906a2486499a8011108d02c64329219266a048c2d88f4880fb001c2fb80293132016e32f847b126248645cc4029800e016c031802880b7016c003803f00520ac4c4c85f730a604840ca807d215e1734058826f04e6040422183fb07f20e8c2c04101800e0ac4c2985f73132197c25540b18562197c1d18b99004602241118c2902020f0c1b9407d832a001c02d80290562614c32f80b100fa09bc13989eb088501f600380290562614c0ca85f701625b3402d803f0cbe06fc19a832d07f60fdc35680530996041403e845b0add07f60fe8e3d1dd608ce0bf8e8c83fb206470a81811c1d06fe00380290562016cc2985f701625b340ca85c9037e45a4221954d06b6008c99a81fd2a0a12f425c8bb283fb1bbc85b948e837f001c01482b130a6016c81685f701625b340ca85c93132048402f81f905c651443f09487218e0f2c2658c2917ba436c6138c230f8208ca058c00700520ac4c2981950b92016c029803f03fa085c1048a57047a0dbc1a28021247a556c48a892d129206fc3ee80b11de90dbe3b7836f07ad08f600382b104de0824c2985c90cbe40b411e876f2c4610c41a2423d800e0ac4c298a570412098c10b826f07ae219c2bc8a19011628341c789d083fb001c01482b130a606542e4989900b617dc01f812106fe197c857902d03fa08f419a825f0aee1dbca8290bb09e6285499a839109720e6a279d505215e3d5c2798a0d05ea) (ReplayFast.packedGroup 6 0x4ca4077816c80f301e40eb8fe51eb900ae7bc840103f2001c33590fd024202c4857802a8163001c090811921fa07e433580da8053198c48d96b6804f009c00b80290161065646096c68163001c058800d02233eac7fc86bb0da240ea014c00700525ae401382a70d1617dcb66811082ef09bc1ce411181be03ae7ff800d1fe5037e2e182508053027c0138017005203ac15380b1000e100406f800d1eae355481d9039160237da075c11101d5051e35b86d11f7d040636a82350d7a3f3a075d0fd000e07e433580eb270a00ae08084750055044687e867d0bee1cac196801501d7151c7ae800d1fa1037e200866b0629009e04f801701be05dc0298027054e5b1c81685c3087a03ac19a83f50222084457b4111807e01dc0368af6804f05dc01f8053000e005c06f90bf0d165974c2f96c70b86009c13795f305d210f423383f5226604440bc40278d1617dc2f7803f000e5ae400b819500ee009c10781dd2b6a03f40f483f50332051a0bbc007002e037c85f8177054e430c0f381ad0655079eb5c8f9f00f2113c72c41ad82ee0a9c06f801721862d5400382db217e5ae485881ad08f651ac5758b230d2e41320d6c79f00f23964239844e8333333c16786cf0a4d05de34585ef01be005c00381772186559c21180ee82ef001c00b80df217e5ae40bb8b552c06033c7ab8f4900f2075c1bc820a82ef1a2c2f7800701be10cc211932908f605b6232942f060d037e00b800700520a9c06f8053007e04640cc8207042209cc13185c302ee05b41ff81eb03da01d40bc951908c6023422f4199800e046402f82a705b606cc81685c310922bbc5888ac703ce2e920b6c67906e9048e0468178802b00541ba808d0925046685790bd21fa00fc0298229088a1ca439884670dd6263a06fc029054e037c85e84010359037e01482a7000e037c08c840106563d5cccd9038823307e4003866b023204863d987ad065a1b9c3954119a1fa036a06fc029054e001c00b81f90cd608740758547270a036e23d802a805300a434585f7002e03ac06d916f048e10041f240db8d1617dc06d87290801036e01480071eae0b6c06740298d1617dc00b8007005245bc12381ef2c264a8c12e8c250b862122014d5070d1617dc2f78007060a561ca178029065a1cacb098303202d00a6003868b060a561c2fb82af0709005e08c82b10d1617dc00380172ac205b4bc1946d09224ba4102847101b6108421680290246048206dc2b10d1611c4003951707be584c10b946b2052411c81c93bb1c99005e08c82b1043200a400b8f8103323ffa00bc2ff08420ac4c198119043200a418f9693007e1a2c10480170bee5b3400396b90cd601e472c80df01b60e9a03cc1e100f10c7e17f842b0562046410c8029084248bcb9842ff8562046410c80290d1617dc33582ff065a1cac200831485ff0ac408c82190052001c33587b305fe584c18acff301b63ffa17fc2b10d1617dc39440298d16001ca8b85f708ea1fa459382e116165b34b5c8029048a6084006903685c31f5417f421985621a2c0039517306617dc216950708ea08643d982e122de0e12170c7b3085a0b84b09946b202d0b862169181055f5c143954119b0660ac434585f72cba001c08c956102da5e0ca36849125d2198c2a684bb040a5e7416d82af085610840ed97b726520df438583dc855f0f7cb09821705e63d5a08cc2b10d1617dc2f78007063e1244974811905b60c54215842126520b84157439d81fa499a18ac119000e0c7cc7482b10d1617dc39496130ab50b8682e99130ced046618f866305621a2c2fb92e9092217bc003842d043203bc08c918104420c54a1782e12652119c25f925a855f001cb5c82b10d1617dcb66965d019e3d5c03c81db03c23964157812b025a0de40c8431f85621a1a10cc42d0d160cb43958219060a55c418f838484330cb419a842d21da0e12077c20904da4174a75821901de65aa128c251167e1f0459d426984d22c921cdd6b710c90e66228888286cf05741b343298c4e0ca2069c16701a5007e3e8801e849342bc12440638be6018a1c8c5eb2f150e3e21c994a87031f6c88e437b810a22621b9c3372cb50dc686381be86df16c47ab434785da2ba214dd2c905360c9c097813103aa602c1a2c7df0f8e2c6a193ca3902f23b8218bd2cd211609d411242f183ca58540f542e988820d6403a87c285671ba4376878a854b00fc87e90f5296e0d8c03b4245964a18bc591422ba96e5b1a113c179070d066e32f80891095063e9648546830f310c2614123807e09cc10489512d25048601f807b2d4248ba080d0fd08e242f4631933881633fcc0588fd11f5210447f4875716322cf422081e115363fa40ac8fd0800f001c4cb40f1807e24ba06fc13d1bc605046be40b193963f9a03ec471068501765718ae50f722b9a02dc4c10de500ae5938af516522c2c39a87bf005500a65938b250f9a407c81486d31ead001e003802900b6184ccad873b0cbe42ec2f9989900ba26bc3d0822d0ca64b3438394b732221bca02ec65f0c2642eccad85f3231e6264a0785552dc21f94b6b852b04ea08b426e996a80b700a432f80070be61a0a014c02900fa1c84003805d0ef256043c2990521aa1db43bf80210116143cc4c86f309b64d242a0857f00b645d4cc5818e80b7197c03e805b00a600a402e876d0efe)))) (q (q (ReplayFast.packedGroup 6 0xc0e0029088801306141818008860b040c07b8a5e86071a4ca3a42518e92094200ac3770e92005217fc0592836238c164819d11b90b3e865913482430a84090429b8a5e4d849914275829a122ca1e42699a4209d413482cf05365b544e98e6485370a6c0ae930505e31acc7ba42e9855a05d405042e5a1c61d643a886e4859f633475d42af855a028cc928f70854b53e475d427584ea3482004c50900110a6ec5689d31c1d09d613a98ad1c4909d60068f6b2a4e3dda134c52304d206cc6bb93f52b8a339a134c00d27ea339c6ea8d9104d25374c568d7084d3274c6bd42518e96124a08cc04d1002046403b4247a70224da122c7550eae3f12121c00d31023daa11bc295240508d603f8f2f2c0d08c601686f103ed08be055822d858a36ea10dc21b2266496a115cc63259a42f485794a884530b147c94219801a3fc210bc42b08420ce2108c4632a3e20da0ccc199000e3db44a58f4a841f00347b5420b8a1a08ba102c0171e7907ce0ab81551fa507be1ec83db05620c820f6d3b3012907ae4189538833306647a541e9b15a38820f3d6d513a639c203cc40f00f106be0b2851527f606bc2a641e3ab9a0d3440f41d791fa208a0dbc49d10dd06be3ba8876833306647ba41ad8ffa0fec3fa412f897a12fc09741998d9a3db20cac0f901ee342a0bbc05928ae5b7cb64925a82db09fcc734147a6ca39d20a1c4791ce904860ad950907c504665589976822303eca5a4101881e442207ece7526c25112078c14b16a103be11b828081d700c4a6c40df8ce229f206dc1af21dd035680585e31e6d032606a93610a6502c68de916c814f05240a68dfe813363a43d68745092501e607a967e80db3db400386bd1eed005e04f80171ef100ae38383170755005e00b806d014e00fc003913101621e143bf80c9005609dc3299531013219fc03c875f257612540f996d280f309dc01f8926805700ac0038078819300ac00385f300f102c600b806d014e001c06440a7814e02c413b908b259a08aa058d13b0549029e01f85f30d02295c87a90fd0329026665e868500fb198431240798202051c7c3406d8056001c036801700f21e140158007226201f4b76958f04a215140ed80ef2cee026441c86d50d7e050a04ccf49014e1af409e8dca80fb026403e80170056001c16d91310b4602c40138275211502c60038017226200ac2d1867f0be601e43c284eb074a239c1a283830a8a422c89382f0813301f42f9801700f21e1401580072262036c89696ed044a09d421e83f92cee0c5c1288545073e03ba03ec01700f200ac00382db226201f433f80991eae66747c54099800e44c404c80b080fb1e1403e8f570c1a033c56990c305de2b6203ec77f0f0a01f41d585a3225a430c112407d8f0a03c403e8099937611ec134407d8b4644ec87e82f3092e3d2203cc01701320ac403c85f30056001c036913100fa09442d181e101de134436a88cb1e9101f616d91310e0e1e2c3a0873f2b1e0c9c63e8409045a009c03e409980f200ac00382db0132005a06dc3170b4502662f980072262170c816831704a20262058d8f30b4501e60158007002e01e4158868105b644c403680eb0b461c1c89d878b004e1d0439f807d85363d2203cc02b000e005c898811100f226ec06f807c80f301e403ec94f1ead01e689882490b4500ae00b8007005660c403c912d054e17cc3c282710bea048203cc01700560a9c1389831000e44b418297892256001c00b82a7005617ccc18912d00f209c496585f527fa17e43b798052e2601f47f983170ca640cc308845b2ef61bca03ec00d00fa37da03cc02b054e17cc003801722620c5c03c407d9c7206dc7fa402b854e005c00380b10f0a1dfc015807d07561a1433080fd0866036c80b811920ba11ec12240fd854e1a14330877f07561e140039507202e048482e816c80fb005c56580b100561e14153800700fa26ec07e901708f605dcaf9824482ef10cc153946b088a4b8203ec017016203c43c2802b1ed20a9c003807d202e05dc123849682ef0a9ca838007060a11ec194402b802e0a9c0bb89bb0332036c0158ff908f60b920ccc01702ee26ec21180b10f0a0a9c56580fd00563d740cc913f048506667fc847b1819050e6fa81431d3900ae003802a82ef005c1538007226201f42d1416d88f631b2090c3052f12583a078c7850eda246c86a40db84de036c0784119844a1c4cb0740fd884610cc0bb40b18162001c7c5901d09320fb2075c5c313760942058c0170162001c07540ef95321f0454e40eb9376032689880de8163005c0039131054e01e403ed13b2f1e43d203cd02d0b86612a015c6cf0691005e00b959700f23d5c003802a80f3001c00b959700f23d3435e8fb480f31b5435f8ffc80db3d5c015c94f1f15009ec1e9987068d005e0158027005203bccb48007002e03acb5c807c805312340644017802e00ac05880072d72009c85f802900da01e47bc406d96aa014c01f96c7087a0cd407e807703ba078c0368551332a434c23340fd842a081c3418ca92fee5b2203cc47b068500a65aa80072c061a2cb2e86870bde42c4331802901de0e2c2338053218601e40678f5681df15240f0854e8163001c01582a70d1617dcb6680b108e2545c122823081630a9c015868b0bde108c2199567000e02c423d80db8846014c07e924a8163) (q (ReplayFast.packedGroup 6 0x3e0a032c0091d79013e0048f6c802f0b742be400d9b6200261ef804f04f2389411e804f0012005c00681610952001cc408f7e802f12a41f280173036020200bc04f031e014c254823d000e058404080091de23ed480a96c701261cc480e93f500ca401c2d98016831f12a411e8007043205860278009048619b200bc4a9009e0664004823d054e09bc9e580a5002d024e0278009249608f4153826f014a12a40038307061a10943224081847a002404f8dac801312a411e80071eee1b047a5809302c202047868039031e4fc440880091ee1063e0c78f6e81271af47bc80810d72063c0b08f0d009e08f47b98039001a3dbc1fc8f6b27e2014c23688152eea119444984d509be136c3088617086a024c3d285df0e3a03dc2638500831f1b047a581ff031e08f435e8081001a013c2d48f0d007219b47b88f6b1ef21a3c0298e65041e0aac1a3834e841f126c7ea8e7683ff05841d4418f87521af4027820f00a619b41d38f7882c30fb40274093809e09f42368053047a5dd423284df09b6184421a83390e4e19640ff85de81033aec254804f03320fc41fd823d2f0e00340038f0d02c2024c7f890071fb611b4a4c815b0102205407984c706221222049c1610d7a3de401c84a9009e066413e823d2f0e003424d925d27960b0c14680931ede3dac7ac8811102a11b40ad90771056020484480f32f9d058601c84a9009e066411e9787001a023c003818f1fe23f6c0b0846d29320e7c7498081102a02f407983112d35063e35e8f79047a12a402781992f0e10e43bc85bf071e1fe40c78f5887f712a411e80070cda3dda0c7c903031d0fe62cd8f6e87e3013c254819907db218c11e43a788da1194bb08462847b08f47ba42459e9209147ab42358a2a0e9a0b0c46d04fa058411a95192bea185c48943e585c606621f1c6b51bbd0f7e254819887b7131ca4b43ab82b23c5c747803b0622142c05e80c8847b21fc027820f284608f21d3c1650a990e967f8804b1c850e7670d83111c6d0e160bf96f087071fc41864275898e0c4407b827486eb013405981a5216a46fcbee82d880d300cc8e58068809f013c366837486f3146c24943778d3e124a0f7c32f03dd0dd67ba84a9000e252c02743678c26118466e84e2869f5b0cb234347aee612dcafe4345808600b219fc40b061104ee21a95d0827304ec69d8d09027233ea09dcc4f02763412157d38d10690a962498511099e1ba438a92ba84d30b34a12404f9e96013c6904205a1b2118a0f3c50d251d05ae15088ce827f53ac186404f841e0abc13481e7040a0abca938f6f009e389409f8033054904fea93944f02d60d9c42b8e25027e1b14747413f9e1a1b1409f8fd6809f0abca93804f1c490bc619187170ca5013e10282af03ce3dbc178849b067e05940198345089a004c86b817d009d0d1601994f9006603e436494bb1de6161c0d7433f867e6044727433fa6e63aea178c6132a4e513c8c9816b10ae00bc1b38e2505e2609c07c86c9058652ec74a940732910bc67868f59027f02f409f83110f32645c3a791231ee10b2634e8466855f083c10282af03ce3dbc43f88e302fa513c9a8885705923c347328ebb1eb225d4af8981e855f08140f3887f1ede3894164803309363aec07d977924f605fc0be8e6502ca0abc7ba42c9a7ce3dd2138c17f265e4dba105c17f1cdd08160068f6b040a549c1788e2503ce08146d68f6f041609a625480071ee9082e105823d8d8a3dca105c49b041609a47b8420b869e1b247bc420583ce08146d6820b04e2083c7bb82c9095211ecc1a94c52a3e0dd411e84a908f660d40458ebb068e1454249810301f6198c34f97f7067e0d121a3c499295e22744099965249108f602c808b0a1e136c12084930cc21a7c974905d21061dfc0d08571068e08f436b9285071605c46548043055608921bac38305930034254837908f60dda138cdad041600341ba82712f2e3fc2138cdad04160dd41388ef10592540498742c991c603ec2d4817d03425d0474942719b5a082c1ba838500b212a41ce8ebb04e20aacb2398030f0a590cb2e85eb0cc6010ca9996f50c7e119c899838b195215240fb85cb05925ce2138c499006216a473b828d1faa17cc9fe8270873b1264287839d2c8e3aec138c0310b5252bc73b889d051a3f54409868b04e249249658133026e053c98c8e7c873b0164045870d09b65b04a6243859b5a082c1ba838389320e0c9878eee870712a4beb43759eee083c2548375070601b47bc438389521acc799901a86f3534c7b5420ba00e1264105930f1dd1082e0068fe929a65374471900104163a2a1bbd657306a5314198832f25a90dd62df843900b2534cb2b964f0e4e4a92102c20505e338946d68031054908167bb866d03ce3ddc7b78dad05e23894254837506ee01b410287792b2e3c321bbd6211e1a0a9c13898312b2e44b4bc7912a86eb011c25481f906ea01b47bc87790b7e582473290711ee10dd6b108fd522010d3626b937a86930cdcb4a43478a1e136c2b886ff0efe15221a2cba70d322e12134c0312906164473b828d113e243444d907700625df20f4c3fd0029079e1348d1d04d207a41a281e7319a3b2a1a2c26927ea36fa194d07711a90c9e4dc831fadbe119a095d13309c6147409541e984d207a2004d07700110c5e40988332d3a4fc218ac1a111c5) (ReplayFast.packedGroup 6 0xc246d6805f014a0204148803481a303e401984c70cba129c042850b0282034408a44658b6a3782231c0f916ad0fae29193a6869f132c538430981260192108d13d25cd063ec4f8f68801b4d6404981610a4600340c781030996529c683418f8126063ca28995d1d763c347ba859f04ea3d620c7c52308c661f407b95f92c3237546ed952d252222346ec889522c658d46f0400d82c2063c04984a7001a01941089451098e05342cf834f0cba09d41d38897061205fc4279251104d0c468ce97d907ad058605280351edd032684a8f728127024c0d9808f07d5024e3468093014a12e429184cb0621024e064804f097211e40d980a50d1a1194982809302ba58347b88f6b30da3992049d45101250356697880f1f5103267ba80a5036612fc1078523009e058434684cb01aa0324188c2db2afe54aa064d60d09d2215c0d9820f0cba11e42538085019200cc24385092a5e11b47e840d5814a06cc25f820f0a46132c0b0868d01aa0c44a9e828505b655fc27584ab1e42622c7d88255187d0c460d9820f08f213ac27985090622647a279d00b0d763eba275cd490d7634ba06ac4bf02c2215c08580d509d305a4a2640d590ae06cc1078479010a032406a850906221abc7eb431180661974253808508d9035629184cb1e6e3d8406a84c701f20c445d695371939032632e8d471a6e34543ad80c889a31ac46f04073a44e5c949e58d450586092c03942a1a44e35141508fd282c3013cb0c84d1097e013cc1281b3041e11e43468161201a3a44c368fee89a3013cb0c81b3097e083c027803d332611e434681610cba4c2409980851ee214242c484d10eb614c445595c10d5e3dea268cfd127823f5a25fc1b307d512e60d9820e890f11e47b840c98b121424263815900760c44243800b019112aec5b8aba82330f1c08c41b7888e06da254c033279d08ae01f822a89371234c474373865e0dca24cc51d29ad125ebe48006892b12b400344918966001a247c4b1000d122e2f08c508913023409e8d6b011204d46c1808b030a35a218cc49d06310e461c8868488f7400c84a8fe888f3582c02744758df21e1a239d2d320490a8607c82a1296911b626380f901a10c4e28f831281a31d6c0ac8533115622bc434882b00160342232c3eb1b19118e1f58eba889b319c7418c5a889744f4342444988d62c72201cfad07f3394c69743eb809e07fc6d683eb2c163dbcb0c84cb2482351cc468157098e03e47f58a9114e2077c91f43ebac163dbc8d08f731ca60fac7b583f7abf234821f5c4c702ae4bcc35b901087534904823437b82ae20ea1a6c49f1bc10b96ade84c701f216241a6428f90da019a08ac65d098e129c73a850b104e20ac417837b022a4944457844b08920fac172853284cf221ca9640f1881e0a3c17c4035841e36b41fc80f108e206cc08182671a4203ec01a8f4a84cf099c9f18f2084cf03dc3468d1105b60b14533423387ee155a078c3f901e206cc0818232806b00d4023824f25a108ce0d995550352099c07d8a61030a08ca133c0f714c206140bf8cfc843303dc1338a6081e308640d9868d020603dc07882db075103c607b8165094e03c42268013005e435c0be927b031d03c60d9810302ca0e9c10880f106461c4c38c968087530ea45334219894e118c10c40f181ee03c21fcc0a3073b58640274243858a1ad466b40a3814638947b9824310ae55241ce81650d1a0b6cabf840307f23482201c1b302063d2469780fb02962d3a1cec8570d760b7669793731ce10a46944816506124dcc0c742438082022434688570486027c20182911f621ad48094291852242547b542918d5e3eca121c24310ae1aec16742718b2a5b72004c28500120a42051c0a31ee61aec7a541d7830a075c9ca40a3873a3894a2881b3055a040c34684a70146555423880a12152489ca2781a9026600bca3684b30b0e151434592e5215e0b74253846501f65de453f8a7d14f609c43dc8eaa88cb34dc679817f08a303dc1888b6085bb345407d977904e23982051c4a728a20ab4108818f006a0b740b280a32f46435a1cec4511c7e119470b810b2926513c0d9810319da03ec12a8b712a220e745c74465807a1134a49810b073a1194a9b8af888cb03dc53b445188a211c4236846488e3513c93a446d9ee6129c3578d4b01f600d4a90927a88cb513c93a8d1526e63972231c18f05bb0c2407d803502fe49ea10cc2dd26e60862228c03d2706113402795f91ee63c347ac8e651ed654b407b80bd0b5a2222218d7ab1bf110b6023842d20ee57346ec442d900a48146734425ac2609747b44423987a0bdc64044218b76550a208c1850821105e23584ae882305fc6c144098b5e65b2201d79f2a3611aca8f84af08bd0fee063906687f3499407d921087e366d441043ed91523fa21f2c5af23fe1d94cb643dfa3fe65b43888017a1b2005a06cc0d919c503767d78e71290217447d44017802e15fa06cc0d91b81002600480dc8753002432843a780123d721cfc0090db50e3e00486dc869f00247fd43478012354a184c0091ccd0c1e0048e9c85bb002472f42cf80123d3213ec0091f09090e0048f86847b00247c442198012345a108c0091e21083e7b781ff9d760666a0e804e831f00246914161811200f4029846b304a0842049c857260a12cc15681e1061a0b3c18440818012))) (q (ReplayFast.packedGroup 6 0x2ee0068fb48073035c05d81d701ba08ac06982dd020603dc16785af247e00e2069c0d703ae02ec06e822b07e6002416e40398b5e0fcc371866502ca024c8ff840927161c444c084bb18f65f7c3008f5701a60ef42d58b8d16f22ee486e82031e5100263718165059200242d78038801363fc00442c982ca040c2879549001216bc8ff840928621df4388872921b22e842be82c908ed08ae0eb80dd01ee34bc4428fae825f11a41b3846119b604bcbb1812a81bb035c05d81d706525864984929d02de3ec406e85af22c63d5caa988db057216ac38f822b196903760eb80d701760ca4984816f1e92536c9c980dc8653075c1674317801a3dda10cc00d1bbd075e02780d70176489caaa84b30b0e0864b0c95f927263dac07b84a100963dc49d084d70a1a075c747871f1d29086606b80bb2aaa489ca278857014a040c23881fd03520864c0b8d371a9e352c3aa841301ee11445b5959316c50c0e38f84a50583135c0eb40bb817636b20d7c42d19cd035e06b81af1f5909d61f895cc835f035c16780d704ea06bc7d792912bf23ea20d7d6191f623ecc8b181af1ead09d606b8d2f01f60d3a06bcf6f1eea0b0405d80d7009d09be0c285c50b3e132c07b84c71756036c61b4267a65e4e8a0d7c4c7029a03dc13340d78b3e0034137885732ba035c79d82751fb5035eafc995d10ae167c25881af01ae4a447e882751e61035e2cf80d71e6d06be6d484b32c32132c98481750112154c8b18379035e1e3433280f7098e2ec466c969700ea54dc631862118c2327c24598d884df167c6bb84cb30fa58641378dd91076375483f846b021632fa137d87d099635dc181826f062e16d43f5817b182d0c5e6ed86c31bc10c0e6ed810b310e3354361846485830cfc7b7429f8206529a133d63524d64e420e7c7230d49072e3388a76835f1d6c3a9818e81af09d47b040bb9eea013c04780bb039e099c0d780d71e9e04dc16080951f52204423588f9095e3eba06bc04f0176073c13381af02fe035c7d641af82fe04dc05281af244e5554b0c84b32bf206a45408545156a19d41608fed0d863fca0d7c1af04de41fc7b7817f026e167c1b5850b062e048441f8fd103960a8cbc841af82fe06bc06b8f3510a63fa20d7c46b096a161c07b817f026e06bc11e829f1e69099e0e7804f0176099c91396191d2a1b0c7474267811e099c7458173123d073e05d8e65039e3482121d1f919f9073e09b80312efd02ee02782430176489cb0c955507d64044361900a81773dbc01b93f1102e210c40a882b0a46132c0a8859f011e03dc0e7945f098e0a7c2838a9101762b72162d7111fe1090e95a8d20847b443404a41d788ae223444a8502839f05442cf80f722be131c47d88171086428c0e781c907b64e4429a833d13ce060c87c41af82fe0c5c41f83848177261405d85230b3e05ec0e483bb2bed0456006823c815b5f2c9078844801b003408a40a381462bbc2da88da81472bbc57485b50881024e2d7954902ca00e60d783e4806b42dca708668801b029401c808f01460034291809f006900360498329009e00e427580f7058a003434680a503ae536cb0c84bf08f5028e01c808f009e029405683030a46028c01a9549088e4e4c23784af0485111e19480ad0d6a352a181c0ad058a0034049868d014a03dc25f86b52009075e07b868d097e3512064cd450956351a056c039009e0ca400680930d1a02946978fb329b64c247d481330192028c9c9846f1ce212bc05e957f015a3eba064c00d009e00e404983291a5e536c7d48447261204cc32e84a70d1a02140528fad0996622c2cf93771f5e0b6cabf86b1090e321201cc04f001a024c34680a509e60b1418180f70072075c2d782db328e105c064922708d9032602780a50d1a024c00684f3058a0c0c07b803903ae16bcca380c883af36b4279814903ae3dc2181c3031edd13ce0528303009e0ca4006868d1a5e3eb42798faf0b5e55fcca38fb1104a105c7d444f3814a36b40068149094e1a340c298c9107a41dcabf80aa86070034049868d014a0c0c16280f7097d0c0e00684a70d1a02946df9435006e204440a907710562614abf830289d700347a544bf8a46131c2658aed05be29c2255c4c7029a03dc998800101ee578a243c5b51ead0b7eb4b82df066a45ea236cfed1fe610542d5871f190642fc6434329814a003402384a70d1a48a41948804869f040cc45834e87ef3cc4b068f168073040c16d8a66801b00e40068d2087d705248af818511fa205a19fc1030613132ca53400d801a4ad408a429181f6167c8e24267811e0544596403980be00e40279619001a0454027907f1ee63dac9b3952c8073013c01c80d1ac32348201ccf7300720fdc027403981a2003478680391ede003408a93f11022099c7b540d1809e55547b588a70229003600681151b5a013c01980d1055a028409984a701f6011c9898805101641dc42184b32112161c161833f039d058628e851f2a0a4ff208ac0931d750346006805f012636b442b810301a203e41f580a5006a4012068c093001a017c08180d101f60fac6d6885702c1034632e8093001a36b408a84a7010a083c1488309055202840b180d11c9d0c260498ed68523148c265805f020600cc1bf875b01f2131c2368bb10a121e348b18eea822b003418480fb00be024c08183eb001a) (q (ReplayFast.packedGroup 6 0x1d47b0809384ea34ea03ac65f011a124c28a928b1f5901be01c80090e66024c03784ab1ec101be004865f011a124c28a873302060024003865f099601bc03a40938072002432f808d0926145439980931ec233049b68d3a8127002432f808d0926145439981030012001c32f84cb1f5a01be4f482ab0b8e126c84b84ad0c7e11dcc94970c8073002432f808d092614543998009000e01bc03a95f900723d849cf8fd080eb12ac7d7406f8012001c7d695f9007209bc7b040398cbe27a400bc5c70921002601c8093081e01d400b800905c6003407b84cb045a01bc2138b0c8127005c00480a280eb00e400b800903ae01d4049800d01ae231c74940d7801a34aa049c00d1a7e4dcc742407583ae0af403a8089002e002401c851502ca035c20483e501ee040c051840f0126052c5a940938b5e1f94049857c81af075c03a8017057a00e417180a501ee040c06b840f029605945a98441018e47c42dd812b046a2d6c5ac958f09e22d7206bc00d03ae002407b80171a7e22147b040a3801a3f6a03ac0a30072002400b8075046e00340888d4c80eb005c004800d00ea035c660817b00d703dc03540d7801a002406e901881a716547cc40a38012086203ac0750b3e148c00b82bd001200e41718427029a05ec0518a95151a16d442640a3801a12ac7b080d3209101d600b800900720b8c006842700ea3f8c0bd8cc1081e2a3203ac2bd002e002401c800d00ea028c257846b1bbe08dc0a48095058a2042051c59505c6109c06b8f6080eb00e41718017084e029400482df057a036c2d780a3095e2c4403a82eb158d036e00b82bd001200e400680a501b602fc0c28f611c0a412420796bb221605aa05fc2e3155e16ec42688ec806b11ac9414017801a002400b80f700de005c01a8009014a45f400684cb045a082c55540a7829a04d4751406b899608b45ab4035802e002401c808d065201ac0b18379006a4c2407b8103001a08b417180a505b62d5c5c3814d045101ae0068009002e03dc035806f899608b4538406b801a00e400480170652029417182df017e029c1a7851b099608b40818b0d15da0b9c1758add158a0eec037807500d64774b419154817f271cbd380bf0c650d3e265833d845a2a42194c017001200347c984ab1f3108b62639006825b0524c3e4017857a04b40b78009045a143c2d7840923fe1df43c18016845b08b4096816f2612040c006800901ee0986052822f83520b74530422d857a002413082bd084204b40b7803905c602941169169325a59e486b83af00265242116c039001204b415e816f261203dc210810305c6029416d800d18722e0c20a901c838b03cc0e280c8825b00240069019001a002409682cf01ee08b42058039045e2ea440b8843038e05fc19f412d845a0af4004803905c6003428a8167084245a4ba797a704c203dc09642618842059c28a81918b5e0f7a096d16902ce1454291837f014a5ae4c96812d21ae0db41d783b3075a110c1ac819104c22df45af8b7f17021bdc0c18c3a845b00240069019045a0ca429182bd2aaa0cf219fc00d1cdd0cf60068009059e03dc01c840d082a02940d482dd06fe0b8c0528a6115020b7c55182e715420f341dd83d3154a2a9c4a18ab4865308b415e80090072003407b9555065108be00682cf01ee36240bf81c7107e20f44199077090208ba194c2cf05ba071c41f883d10262ea46c488f91c090b760bf81851d510b3e0a481351b1108b615e80090072003405280f7045a10542108e090292059c1718a5f1efa0b7c0828a8706be2072116c009007203dc167814905c6029453682df045a2ba2167c1671519034e0a9859f01ee131c06940d7881e035a15ec009022909c622080c72cea1e842da94d50b06160425e88c324c5035e17180d684df4e7c7ef41e382a2078c1b58fea847737640f6d2911ba9078e05281fd03da3a1a0d7ca6d161e13bc586412f953e0bdc55440d7857a08ec56c40c996ce30d40e08bca80c30b2caa74009809e002407b84cb00c2040c9b58f6e80c3018401c82e32c32458c7db4061801201847c884ab1f2d0186004803901ae040c07b80a5099604bc0648061035207f45b284c72002078c745406181ee0184800859f029a131c0698b5702c63d82030c033008e03dc25595cd26da20840a5890d1fa60184996824f1e69035e0048039035e020607b84cb01024c24a6d80d714e2131c115c8811fd1035e26580f72e4208ac800859f098e484c06b81631d1908ae07b84ab04563fa2040c0a504fa09bc04041af801204be7b884ab07d6375a004cf7501ee075c02781af020604bc0048e6526e63482049d1ff2b8e1022004c0890dc619942d7810300720b8c0b2800901264fec11a938b247e26043888c7b0c02296c86e85ab1ef104be01c80f7014a09c40528165059204bc7b88d21101e3daa164c6c71ee506be027955503ae029408180f7035e09c60d481fd14c106be0eb803905c6040c07b895d14ca0af40b38a5f029206ba0ebc1d71ee908ae052818509ae2ab406d8a7283af03dc02780dd2612536c9c981332aaa02940fe81d704ce080e2c384b283af3fac1388e8681bb013cb0c804f0072037420b8f6b2e2220445d48dac81bb013c01c82e301ba229c6ea83eb1fd5037623596f91f6d035e1718f61081e0fec58640d3881e22b201cc1d70072) (ReplayFast.packedGroup 6 0x23ac06b930511b6029404484930a260dc4983849b0d06174c2ff80750e2a006424740c98cbe02242499309013714ec24840178aea2eca008c001002230a40b980090cbe029400b80c90256026c08180db02ca422cac7917502d6123c6cb8643039d05ae0da8b4d038a2f120b2c65f0d06192424740db8012004400081731852036c00b414d870e3da2095c0090002005c0649929002230a40b980db8cbe124406d89110925036e2658569152503268b1800680a3197c35286830ff21fd431f835d0361005e008800900a2005a051c7770925018637d82011d4d01460528001035200442658c2902e600240288061020612443f680dc81375864003405180a2002432f868300c2123c0818001002230a40b9806f814a00040d484cb0255018600480072c3201460528001035200442658c2902e6002432f805100c2028c3b380070cbe234c29084bd2f3e634c3f1849080c3029400081a9185205cc08180610df62d345e387ed2b1e13e4064406182fe061420882431d3d014603087b7014a00040d48011099630a40b98009000e197ca088683029a036c10f85ef041a01bc2498051091e11dc10d848508ba00b42608521018a1d1419a8a27276101be0528001035230a40b9806e80a3124c0b28cad01521e6c29084c1005a0144cc6809a82cb5e7c22f951a829b197c341866b2aca4b94355839b0926260c4d0898d12e625fc380817f03060e34c604061814a00040d48011099630a40b980090cbe614c3bd828d05621a0c06d80610206123c095c64901bb07f437d40618022508c1158001047601840f140db814a00040d48011185205cc004865f0d56028e249806f83fa25ca01cccad0152503a008c009000e555401c8009000e197c00080a5035201bc0b880d70022008c0518441091e12446cb84930ebe126c341861528d1028e004865f000200e4037817101ae004405281a901b61db43bf80dd0146425c6cb8111a18e0bf49d840a380121db40008171014a06a434080a30cbe193431f825f1479037624994670935036e01c80090cbe0044000806f02e2035c05281a90d0617c406d8c33099e1bbc051863f1b2e431c35240db8cbe51e4249402388d242b2008c009000200e4037817101ae02940d48103000e197c008844111b6123c24897231b2e124c24d85370033116c0d74011801200e400397230012000401c806f02e2035cc94810300321db43bf80ab0022008c06e90c727620bf406d909681bb0024000803900de05c405281a91b2d036e32f90c7221e4ec435294c10c32088c2ff40ab8cbe124c3af849b0a7a024eb86849480330004004803900de05c432f94110d06024c00c8c330e2a436487b99908127002432f95650d06585c000803900de4b94021839b02e2035cc9484930a22126c9b4809307263d8469b948b2655024e22e802d018a0cc419a843f0f620a72037c0070cbe5fa43c295610d060ac42478491244e010c037864d0c7e1a94353849b0dfa0fcc70585b080df489c05281a92e464834b0b837100de14ec24985b107e501be6cb96170926144424d861908ba4da42ff802d0e2e031419a9169325500e600480072aaa00e4004865f000e000405281a900de05c405580d70882236c049849301b6651c3af941133761a0a06dc5130cbe01d43418539092101d603a8cac81af001c47287790b760202055c171014a06a432f80072f3e11aca8d94432df2186422088db0126124c3af82a52576144401492e520b22e22049c987091226aa037c009000e029401c806f2c32024a051c98b091226b2049c65f2ac20ac400387850d06585c65680a9244e1ec2040c54d11c2154203ac7b109360ccc87d406f8cbe558415880070f0a1a0ca11979f08d6546c30d94432df218642ff86eb09a6138c65893b080730024003865f00020294b0c95f92c86489caaa8171325206a401c80f70cbe052c52f89112e420a9454940399ec23f5c7b481850e3e2aca012c00d014a03dc80783a52665000618b8001004a002432f808d092614542838733099600e414f80390012001ca2894db00de02047d7406f82a6167c0c293a11f5246d4037883c807300248008595030a01bc41e879c80030024399865f011a124c28380250072167ca2f80091bb2054c9b6800100ea339a000c1850b3e4dd4165806f27e220f4000935d117901d600395f903d900e600487330cbe023424985070a2a00e4012406f894a41dc4488567015500e61bf8cc100de40049b68d44804b00e401281030012197c04684930a2a0c2201cc0090cbe023424985150e663e3403a8025020600e417180090cbe023424985150a3a147c399859501260ad499698550146425c22582851a32171cc9485e118d21132051c65f011a124c28a851d0a3e1ccc15a932d30aa112c1428d190b8e2dba03ac0090e66197c04684930a2a00940818075030a400203ac515099603dc5308a71023661f46188a5e804b002432f8007011a124c28a85070e6601d4a6d80251ec212ac137407580de12ac2cf945f1bb101be80084cb0012001c037814930fa1124218406f81ee12940c285953192099c41e88910aca0d2c7f4403980121ccc01c806f00ea167c0518f491ec20ab4050813326da34da051c1030cbe023424985150a3a1ccc15a928b30aa5044c4580f70b8e64dc5d540758cbe023424985150e66))))) (q (q (q (ReplayFast.packedGroup 6 0x53344b5820929d61bcc99480c109ba061a056c08d02f20e6c51c89a1130626744bf95770f9a617202dc49300b6147c3a5874502f228e40df9613029902ae8d0800680b7124c10d848508ba016c0164047a59a258a012c001001a5074003400d9eea02b40278001234202fc29184cb008e1e340069619096211a4b0580d5098e00ecc0c8f611a6e00947e8400d815a003417180ab01a602fa006c0bf0a46013c00091a1008e1e3400696190966148c26580011a423de43a98f59098e03e406b81df1761035e2639902801b02fc291804f001a00048d080470f1a132c056808901ae582c05584b300e60c742638f790ea61b0c657825b03c2307206bc10b0f1a132cc4582451e423ec42f18cd88157013c0068001304a468405680bf008e131c7bc87530d860eac7eb4047801a000402780bf234205a4984960b1a42011c7bc80ab1ee1035679e8d1501ba3cda069c52309960a1469098b7098e2b1201ac03d261200d40ef9442817f12e400040bb820e0792056c00d009e0004a9e8041232646843c684cb015a3d643ad84c7166502b600680010082464c7b74093ad6e13f424940858dd65c6a039d0cb2461012e01893a922da39c2006c001009e582c6d6800d009601cc7b88f751ed6490c444881301aa45b46904073873a01ca025c001009e01cc049941d001a36b40258d47200262347f5404b894a0214056804b2486135c44688bb017614242c483190ac6196c29440bb901e3512056cd411ca63fa2039c00d009e0004042941d00e640348028fef094a14242c484d70096115c18c888d0cb622ec294856280e700346d6804f000201cc8d080ad1fda0dec80540ad815a1b0c80840ad8d860dec7f94073800250747b7400d9b5a013c05d800d2ade0114a11808121e63dba006cf731eea003405f80730103351c9208d4480e70204201400d817e0034069810e801b02fc06d800105c606cc00687b7087201cc809900b200614242c4812116220c9446f839e80e702fc06d80d7015a01cc6a385891a8902b608a8073815a394c0008f35200201cc15182a0822b132c0428d471a8a1294263815725a628a4337937681b700042e080db021f3524809900b2006405c06ec0470155036e00085c101a7034c06bcd4b1ca64012069c6c32012394c6a740bf88d6145c25a80010b8222fc38f92968177013ca0e80008157131c91488b12615029e3759270812711bc3394081806245b412b825280df1674727400180023aea035c0f91a19014e7288b2e80a302340b0876a804b03e444740198cbe022424988d30d56171cc6987e30d05005e32f856d0ae6124c4b393b08023197c84b83d30d05002632f8039076e254a000c0010022002400b833f001a08b42d393251ab5005e000801100120094aaa800100220144004c019002e00040048053037a05d2029c0190012514400880bb022a55540008011002e00640b78115001a02940d482dd01a602fa028c00d01ee040c1304025801a0c1c9b98346803300340088019000223fa00cc0090002005c0b981710f0a0044052811500324d34012800d043200dc749931d1fe100962d799472f3e546c029846b040a137ca6a86e70dd2187c19987af034e54fa00cc011002e045409995f90049005e0088001001a00649848103002e029c0354017801a004400480190002045498480f70206029400b822e803300240088001022a006400b84cb1852003419e40178a1e005c0c840198002004405281a9001a0b741678a80802f1de42dd854d01024f52008c0090cbe004404484930002006428789f9099601440ba82b530aa4a7408183912822425c32f8089092664a400b86a50746026a028c0090cbe004404484930032143c26589f9119200040529309260a040c028809300de02ac383878b056a112a055d3050cbe02244fc88c90926029400b93b132be1a9489e8613212e0ad40df82d711b60cd427281ae80df001c9828093261201ba049c0070cbe6154a6a85b50f424e6c13886430ff501469848103260a4c1c32f80890926143c26588c900a264a404980170d4a026c84b82b5037e236c8838b8881371c3c2e985fe802f15ac00b4093800e4c24982806fa60e040c32f94110d060ad4972827111b62e22028c0072612197ca6a85b50f4211dc35280510c321dcc0cd40198012197c00880890926000400c806f012605d415a9855212e171c24d863f0929024e32f80890136124a037c0110012001c00c96190206197c04484930126132c03785c70936008c24a8643021e2eca037c0a50012004400c80072c32040c04984cb000206a432f80890926615406b806f1402148425e80ab169a2f242778bc68157000405281fc80df00240088019000e5864081809330aa035c32f806f015612543f3993281af000466240ab814a00240088019000e58640818093099600040d480dc8127197c00380890926144406b849b00461384049875f0a7a216424a40938cbe1a0c030c63f091d0066004865f0022022424980010032132c0308175056a615484b929d2822171cc94849b0072040c04940618032132c05280010352002432f80110112124c9839309260a1aac0818285212e1a0c15a86f90a42446466280610fda563c0b540198012197c00880890926026c00480110192040c32f808901ae64a400c875f015611dc24a40198cbe) (q (ReplayFast.packedGroup 6 0x2cc2b684b2802f02240008493092e124408a982f29e657940b1800f0a42005c05941158002123c24884970112124c08a85210aa6582c8b180170e46063c22080b30d4a59c432185a2822b000424b809f0a4a5b5408181150d0644f414283ef1d72047e0dc8d36822b040c97c869b016a123c2488497022a11dc2e387730fc65afc3794115ac1a238c14285c7229a1fb43f8836480230324a6d801082271bacb5341118a960f2c2a4410f846653a2086c58f270e06040f5400b8016120c089400180023892079c0e904621392078cb0d162e13b458740e581ba2cac59b84fb14e5037606d8b3109ea29c206dc4ef09da29ea06cd8fb270d00ee2cf80f70076035e263829a806b4fcc40b8843006903561b9943f229a06742e3826d2fd5034e02c8d9911c60dcc23494c501da138cb13843520ae1bac3778727061a1fdcb7f82a30f1d030626b97c325b502fe8cb804d261200f40e889ff00ed02ee07b823c815702ac24940ad88ea1be4bd640ab940e028c2be40a9aa220c6c1a8830c814b093c07840a38a321d0c249409b8de219a44fc408d8df25eba010c02101864afc2ed4081811a0b1a039c72f0c59018628681b680b7167c9f980fb102e210c9aa40358b3e41f2012c08b0f9d006602c94d32836238c46989b932010046b0c809f00321242006c3a3212d001e84b911b2821000618b800d0cbe000405280110112124c24880070d06018401a4007800e60bca0e91a12c16022432f86f92232446c08680a3212e48ec0ae9825055a004c02d812901360f9c0124035800e197c04484932c16468424d982f283a1244247809f28221a0c15692e50ba618fc2ff961712a61aac3758371021a00d427b923b02ba4834009812907ce07640c597be80c3001c32f85b70b8263cc31e849a80b710740df40258af64ec2008c00d000e0004b05800d00b6004424780238cbe190c324995b21765b843414011801a123c05580610002003402d8025014a01cc24881e1014a000400680250156016c03080730266001cb0c865f0046148c2c380810152425c3418011051a503c0bc90bb080a023432384930a0e009cc45945d01b102a631f864d093642ec249940f017d020632f808133ae1a0a040c65f0c7e193424d830d09260aac0914073800e197c0118523099601cc86389eb0dde0c74270808d12b62642039c867000e586432f81b300e6026ca0886830be617c431f80810d4e42ec15b81ef05ad026ea0785ed0175020632f863f0c9a126c85d830d0926503c155912501c901ce003865f0046132c33580730c2a1a8ca348647061621c4341988b281e30646038c1b07c20e02039c867093642ec249940f1342260c4ce8419130d0186006865f014a4ec4030909700e60bf40df4073801a001c32f805b00c2009484b828d0156008c2d192c708e637b2030c05b001a0184cad405b801a197c0128523015664a402d80730d06026ca07832d0666425c85d86210dd243ac15982b10506004420e85ed0101026e0068025015664a402d865f0a4601cc341909731a60acc15583c92762657c0529147056245240088081800212440f2858701e61e8c0ab80a51baa376c6f0987706063762039c65f12a6002465680a9007207e418e9411043a0854056405b801a02acc9480070cbe01ccafc808100b61a0ca07841d325e101419580271f61016e040800d000e57e403980ab004a016ca08940f083a64bc20282f307f236fa02dc081001a001cafc8073015664a40128523014a1a04906809b00b603040bc808d063a101401384011ead0306052800d004a148c05580730102000400395f9241a64a404d805b0d020ac40af86ab266a02fe892836e81371a0432f90c713d6585c18e996103f20ac4056405bb252026c15b86810cbe07e4c4c85f7043a083410f80ad00b6123a04dc68110ce0ac41ec96170e2e0c8419687b0810301cc006865f014a06fc0558025001a001c32f808132be4ec4afc80733252029416b992f0656168c1d48e06810302fc006865f000e1a94caf93b1000257e403980250a460294340809b00a202040bc81bf0181020605f800d00e602ac32f8001014a1dbc040837101a50206006865f000e02fc352809b0d0201ccafc8acb0ede54143a7995f276202acc9480250a46132c052813307a20b5c19a832d325e041c111909f0a0e12f45d9858701aa65bc04040d58a46132ca59987d31423782069c65f000e57e4caf93b10183451c16b80bb866a0cb405d40bf801a197c352861900e602acc9480250a460294a0880bf056e003432f86830d4a186405280250a4602acc948073017e17fc38b995f27620004acc81bf22920f64b09815f1eae1aac2d89334817f197c341941132be4ec40fc85f7043a085415880ad2b3206fc2499613257e03941138f6880e700340559929004a148c00380012bf2034c05f873b0f6225ac1538072817f000400680250a4602acc9480d3000e57e4258865f27621a9422d845d017e425c95982ab05f6010c9b480c10a46132c195844f152502fe00384b108b61864c9484cb0d021c3c04d8acb00a202fc88d81791472264437c40bf8fc202fa069c0072bf212c432f94110d06521c15580432c2e4b94039810d02221ec4b09995f0d4a03947b485d708ba0e1c060c179011a124c08f802c81570004055800c804b00947b740bfae06) (ReplayFast.packedGroup 6 0x47407140e9898e3ba2071d8590001029e000804f03da057405382d528c6038c08e851b034211e40d3816b01d25f04098814d02aa00541dd810302be299453e82e114d9057e07d8d2082bb0c5400040a7800211e408e873303fa023c0f6820501d25f04027815d02f6057c0d0851b02620eeca318103029a082423b81a32c760b4c272800f003a55040538a6515c20652104c1031a4203e45bb4205811600040f6851b034208120fec001011607b428d81a103fa081637e858483fb000423c80e92f8207f40b18d9083fb00040f681a10a3604c416a801483db00040d080b6831703e4690415f9d8a192c6c6415d8116000428d81a10b5e54fc37197e5235e1bf4332966502ba062a0a6c3bf257104760278001023a07b402a801b0a36068423c815f029a07f482b979a83fb00040d481ec83df37b47038da72436382208ec0012ab247f408e80012f82059c0d0851b034a04c20f6d63b000107ae3c2861c8157022c28785af0efa1dc426d80aa8137022c377809a83d30aa4499408b811600020f1c75f0d0504d62358d2081b304d406c41d7901e3e6a0e7d3432529035e2cf80d6838b584c892831c837f054401a41bd9b321b8485a412787fe049c0d541b78dce5eb2069c4b52a4e238ca6280d32f021bbc00b41b584a20df20d8c663034d06be1b9877b055627a421797bb2cde198c143836124c106a6b3884b0834f022c249407d8cbe01f20d2c015033e0ff405b408d811a1d7a0cdc0a10a8a09720c8c14d0001063e25983730116016447185710ada119cbfb978c831747fc25b938a830f12cc027418583a626520aac3f5076200520a5c14b02aa367a035c05f01f601aa0bbc04110ae022c0bb41838ebe00a20bfc48d287e063400d80b702620ff4bdb416b8116123435080a30b0903660c080d882cb0cdc02a83b882c34c149be81d524d1057e0d2965882bb059c00a4089855202220a6c1a12ab2616c0f480b681c7146c0d080e280271ebc0d28012827300cc07c828e8257017c08140c1893a0302090c6310c7632e2064d38d015e20d41dc8117047e00b205fc40506390226aaa81748023022400886630df21a0c00886630112000405f80c9074e124c3a2851f0df2027c1209617096212cc34386490c7e0ab43528121022a171c02b87f73302048a090c001002203241d3809f2c2e12c432484b30cc6022424987450df246847b4961303c2076cad840c98cc61bbc15a876f0d12027c1c89616817f004437686e70dde022437f4011802202fc23f83a6818f56141be83ff017102fe008800108fe4d4491380bf055a09e424b930527ce12cc258837326fa55542a2800f0d1602cc41a841b192203b482a830d0c9a5c8a05fc001002211fc9a880bf007a013406491a706ea045205fc011283a0044000847f2aaa3d847a492271ed24d4404f80890882031cb0684b10966047c08a80bf00ae048cc6b81210256060409780af004d04ae682824f1d6504862868103307a04ac057812f0302341424f8ee2823f197c39c80b509361d7c09c40c780220004913847f088255547a48f69013e022414283ef018e197c39c8491093660f43af86a331e6584a063c001013e004423f92272aaa4d440634115855e42d2063c3ef050a3d2422080c71d72236c62240c7ace20abcc1e401180223d6205fcf490d7e3a1200bd4050f6a004e20280b68023000402780110cc2197c246982f29e657940b18013001e42d40598017106a03b49c684b119a2119c05f977b042102fe0de8476802f0044000804f2bca003c05990b50cc2197c00b960d285e119c2b884b2802f013c00095e5001e42d400880b329e6058cac28013037a123400b84b3096215c426584770986084200bc0170002579400780b300260ad4259868b0ae21e04c769402802f000432f95e5001e0ee419780b3305e0ad404f867b21e2458c89b83d68023013c0008089013e124c00b86eb0de227e428e8121022a12cc05f80c70bfe1a0c88c860b2342634c75c801111c60a141f794bf023d031e00080b509620224249851d13f258340639119093604e6a348682818f000404f8f612c32583479684b30b0e3d2404484930a0e46840ba809d0142040c00790b5016620d40be8331018e0e84b738139049e523409540bf80020224249801713f214740908115096212cc25e80bf029a11dc0ae800f013a057c8d0817482bf44647b487ad22ce1a0c324961282bb1bac6cc90b501660ee43da938d065e20d48d081db22323da43969612829b016418f4123877201540d58b08824360bc15a84b30d0e1dec2e34115800209e498284b3029a0ba4a819722802f022424981151ebe02240008493002e045405f8507013e0484b0684b30b0e053489e86830e9e048c3db91630fda063c2908fdb094605740cf811b013a003c85a83b9237e5dda0aec0b3016e643400d80452d1a0b6409498d70266194c3029551111211647e84123800212ccb0680bf013e048c2e3878b056615b438380b7321a418416c98d70ca5053625984b1055a1a14343864d0706446a090c0890002124c00b80bf02420534156937d09620dccb91800f0d0a106c49d88e2829b000408a8f5b00b20c9c471412b9db206e469c40bf800246549849451009a467c05f824702360aba091c0012daa582c290412188a65c8a08ac00129e657940b1800f0a42))) (q (ReplayFast.packedGroup 6 0xb043e08bb682d7000413c819d1a41053e0008f79029e022408e80c30f66017413c8d2102b605ac0ca85c7247e0676777900d1fde63446ee419580020224219972f09961e34c218cae82d7000408e8f79029e022406187b30d6205ac219972f09961e341168cae82d7000413c8d210b8e3bc407d85ab177e1f043e48bbb06ba2e6a0adc0012daa04c20a7c001018604641b983388233000402a819d01650176000805d11c6035613c972280bb00040ce80d500b903be0778b730c5e2dd2077c6310c762f0206ac00109b20474044837304f25fe406a405d8002017442b80ef031a0674061811d0f6602241b98339299a1e340bd8cc10232171c66790bf195e5ec42d580e882970004b3884b480bb0004077818d033a09e4081805d029612c40a984d90112053c0db872882a759c4000414f800211c404490b503da0bec17e82bf06ca0f3caf5414b823a04c202ec00104f20634077819d023a0dcc5fe80af00ba04c62e384b280bb0004045827906e6040c061811d0f66022469084d908e212ccbfb81ed036e1ca402e816708521da433486f109c6119c2d1800104f2040c6908f9b00d607bc5328b0531a23c3a02ec001011613640db87290bf606940468323084a0d64628813100ba01aca39904a82633e746e88db881df00040c6819d023a0dcc13c90d101dd046600082791a423da40a5806b029903be00080d50b8e538425a861f029e11da06ac00109b25c8cbfb965481130004061837304f2125c25984b101120474098819d031a046406a80ef0b8e1364b2395fd0cc25fdc1c59723029f59c4233413b8236049c1ea41198002147c0d840d5800204c40c680c30112125c06a81191d863b1c35b8ef28233000413c8131031a12cc08e80d50b8e040c061808906e6125c26c97f708e206742588d212e4659c42339133023253ac07d8a7914c618c47b941198002022c13c82ff068903560008131031a05f40618089096212cc2c3849706e609e491384772ce2506c06a81a70a0e046c4dc930508ce106c3428683051a0bec3a787ed023204ec0a98fd3029e0cac6fd415382a2054c6e6413b840204ea08cc00104f2348475f8d9102323b5a06ac001096209e4061808908ee59c491387b7026206340ce811d0966161c24b866b06e6348424686612fee119c26a913309c64344b1384350dbe1bac19d813301aa17fc0bd8011055a040c191830d0d1631943a7815b01d2065477c80f902d5065629a88af112603e427f415b800209e40818d21032a000413c8d2105c603ec0ad816b071e236447498eb098e2eba0cac0fb1f1e05ae0ad86290c6a2f020adcb7b171e0e545ce40d5800204c408e84b3054e035209dcf8f1bb63bb40008279006a3482098c0010186022405980f383520002077c001092e09e40d794eb2f75030e00082cd033e02da044c0012c1a5d2404480b3033a0dcc13c833920ae03bc06180f28233056c05340c381161364330866300fa010c0fb802d0186008489e96ae81e700040778089016606741b9960d02fa0ce482b97d3287e0474259858704f2348407981191dd606fc800411982323ba4c688fe882331424a468ee51fa2053c01a40f39b6637649af8dd481df000404480b3033a0dcc19c90572fa650fc08e84b326a20ab409d85c68113000402a801b09660dcc19c90572fa602240d280ef2342063421981310252123428e851f03be44f434191070f161c1c1b240ef800201541b9833920ae5f4c0d28089001e4df400d811d2c1a12cc2c3849704f234842e384350e4e0c2cae880af051a04c4094848d0a0e147428f8133227a194c34186050e9e03bc6d99851102603cc77e903f31a2408a079c8892a3a3fa2077cdad014f00c485240898002022cbe981a500360474b06816d09660dcc26c851527ca01f40988543015e1264185870d2da1014e8b087fc807711e40538172803f000423c80a702aa007c49b9309007a05d426589e52a7a11bc6d4803b01d2014a01dc08b0002007c026815508f2536c01e81a3014e4c240ba953d04f20dd405a80f322c624dc94e83d3023200044f28da908de132c026803b00ee02248ac80dd165613ec59b403b820a0d8c1af84010656410c78b803b1d590226000804d00ee29cc8ac80dc803f00040458155014e11e4690810302d602cc00d800f013a42a40ba83bb07a60f1c044837f2a7a03e40ca8a6b14fa29b439b81c3050a03bc3138361096229ec32681cb003d070e26594a714c6070c1278fac8387396c01980d71e2506560008479014e0554690816b0166003c854809d02ea022407c953d008a393c23c8eb100663afc75b8e75049e47220b5cd2101f205ac25984cb08f2040c0ca416b814e070c0b584791989070e053847902ea040c26584b3032b29c400081550ae2068c0ca81c3055242a4007961b03db48cc00041c388f215c42da84cb0206622c0d0913706ba037453941a194da0bdc53141958b6a11e4081819514f64564258419588f2040c2768a7282d711e4993415588f2029c0b98c29038605540afc4791d75055623c808f014e05cc0aa8151123d0556053815482bb0bd417b880930a10556000808f08f239540b980f7029a05548cb81a314be43bcbd3835f2dce3eb20aac4791caa023c0b98304829b000413c932681c7000428d81a703425f942c2816b0b6a4e14b3140a7814e) (q (ReplayFast.packedGroup 6 0x3e6cba18eea811b018410180010a1a09e4690801900625234046813701f65cfa046c0011dca549c77840618cba01843588ef280c3000413c8d21003200c4030400ba0e6002cb1f4061826e073a024c001003209e46908031002e3a1c7f58ff10cba073a00cc0190002013c0249247001e0b4405b81252a4e09e425884b3023a04a491380dd2e4500660008061009e012416880b702fa491c0228497024a549c00c8373002e361c6f48d9b26b6079c70140618002013c0249247001e0b4405b8125002e030caaa811d02a90126045804f009200640548061011a13a406084330252468404c878d1f22132c2638caf20350306000808d010a062a046c00100c2013c02481290152006400b82791a42047400790b5016620d40be80ed0966161c258812708ce3fbc0a7900c80c300040278049025202a400c801704f23484913944f283a3d9407c8f9700c23abc7838923209d018600080190092013ca0e80a90252513c7cb82790206348407c9227002e3e8c045800101263d9404c8f010f2a2efc5ca808d1d8a2f0c209838d173e2e4ccc090a6809300646dc804f009255540aa40498002013c25884b306e6005c13c80490b7a018423b808780020164471941b106a02b4076905480c3013cb068dd50002013cb068049244e12cc2de8587002e09e46908db502d635ecade888d1176135c28696f3093e367a024c04f009258340308dd51bb2000400b82791a4256f444688bb1b22273c6bd4061809e0124b0691a11b66375400082791a4236d4284834d1bbd012600082791a4201840248e051bd60b946ff40618002013c25884b306e6005c02c88e328363664056846701da44ccb13883508660184153813e80c3022c000801706e609e42ee83448093013c0248de700c2468435b8dec80c300040248de3002e35f46f282791a4204346c940498002013c2598587002e09e469080491bf23604286849f291a38040c091a11b290126000804f0966161c00b82791a4235d402480870a1636d40308691018102a6045800110ae005c2598011260a4df4156812902c20dfc0078175012602a405992271922066a056c08b08365fdc0f181268033034c00c808584d2000200cc04f01a65074335812508f2005c2588195066210cc00c9057010a0c2c42b84e9024e02b41ab82f0815b022c02780d3283a12cc2e0866b032a021427480ad1ed2005c3c68433036a151a056c08b000219ac069804f09661704a0e8195010a13a43c684cb002e11e40928433036a62c465781c5259a151c63840198002049423c801704f259c423b90b50032049c08481a6810b000402780d3283a065421984b30b8219ac09284793162005c6f0819f015a1bac37880850cd2069c266819c833f022ca0e90b70df20672056c08b000212cc2e0941d08f214840d381b7015a13240ced87d195d065600080d303170dcc94f41258002491c95e81a881a7034c0ca812481a7062c06940dd81ba191cadf41958316013caaa80d381a6376206ec001002e03720c5c00101a6013c0c59527032a489c2688dde832b000400b8553009e062c4718059106a03b4a62952720aa049ca0d418b81a636bc0698d8d000209e4690804931c6034c00b8d7a82d736742ca8001002e09e46908d891b3a604c6f5412582aa034e06981248277022c00086f90a7e1e240db81a68253555400f4127800233442ec88d3034d049642b8f0c81a7034c027411d802e07a485440dda16a0c2c05b80551329034e000801701a63aec00f82791a4239947b8810d1edd034e069944f2aaa3dccb068ebb002e39947ac8f712ca23daa069c0d3244e22e2069c00104f2348412a85e30c4e040c42b866b06e6007c0858ebb01f60004313801704f22dc43578287018645745b483011f31030e1989344814f022c3da874308a901c60388848811305f4040c8e30001005e00b804e80bb1abc7bb4017800203740448119023a017409480d308d2506c471805929ba489c0618373086a0ce4040846719a21a7c37486ed002e029c1b0841f05f61fdc0d3813b0f1d029e00080dd00b2238ca0d80890232047402e812901a611a404084670d3e53740be8373086a030c19c841b19a21bb4913830d0966069c0928445188600bc093811b051a005c37482791a4205ac3a787ed0f1e4a2c6bb80a70402376a0b5c7f706ae0f642a38f58814f025c40b8843014e3bac01a9000814f029c8ea8ee8814f162428480a68103046402e8089023a034c271845b0dd61bc4084808081a700049138373298a60d427180d32f690376000805d04f203748d0810281bb000413c8d2101f203720a7d48d0a12401206ec001023a01749138279029e11dc0b6811901860dcc2658a7323ce03720a7ca6f000209e40c541298002017408c80c306e609e4a9382d1086a4914b91405d8002047402e82d1016e0634094813100020b4408c837301860ce413d9753016e022423884b109660afcadf863f04c904a6000952701a9042600080592ff2119a02ec11d00ba030c3d9814f1ef2000408e8119018609e4259810902d6171ca1f818d03be006c05b812920ae00041b9830d2b66584c1b1929e82d7000413c96390205053e000805d018604743d9811901123de40a7963908e25834273816b032a1ac48074195800205ac259858704f234843588ef101f63fc4024849d09ae) (ReplayFast.packedGroup 6 0x348211ac2631a4108ce13b8d20846311bc690403d807a348201fc03f1a4101360268d20823f047c24841c58f6e0712028c68100a1048e8d08122845f577490b40478c92011a06bc0f701ad056e0c8815a8027004c04c41a58452476a049c1a5012507d60fa80be845b17a405f41b98cf606e203dc04d00f501de02680768457021c189422984ae02fa113c05908cd077e1ac80dc836f06dc9e984ce814705240ef40138146004a111c56b0ae6052c054412788d2049a10fc48d28f212cc0df8682843b069c10c41b98baa64fa077c1c306ba03ba0c1d8b70371048e2dd93bd0ef25ea2000d8b10001022e04581828007000c09180008193000c000808b0191045600181150001086e0458250836b022c0da41a5834a0002009c0130001043e001810e8433000c1dc8000818f031c000417f82fe00020bbc1770001084e0458240823f0004045811e8147022c051416d82da0002012c0250001024e04580928097000c0254211afce0002105c00329d108260458003128d02660458098840b000c4cf4201a84e00020fec835000107ee1cc800083ef21f400041ef8006236a0f6c00312b907a6c2b800083cf000c8df41e380062d520efc003330507660019168839f022c3b54189811606220e5c00332c1070ecc08000837f022c3af41bd811627e20d8c08b0eb906be045874c835350fc00041a78e7200020d1d8e70001067ec868000833b000c7db419bafca00020cbc00331150656c1a800083274b04000418f9b3200020c6c0032d19062e0458720830354cc0004179ae5e00020b5d4c500010596b67800082c3000c9c64155a53e00020a7c08b0e15053684180008297022c37e413f81162e6209ed5b1000104e6b6a8000826f506c0004127aa1a0002092c0032aa50476a8180008213022c37c40b5816a0002081d14f000102e605c800080af015c000405580aa000207ec08b092503d600182d8815f02bc00040ef800610ea075c00308810376001844281ab000c21e40d38116084a061c003056d030600182b8817f000c7a540b780060a22059c003050101360268000815b000c142402d811600b2054c0b7000102460598000811b42d40004087831a0002042c193000101be0cb800080b30164000406786c658ca030c001011606f202ec0010006059201ac00100ae08e485a401980060cbc1998442802f022c0008797017e02da002c2bb0007022c000804f002e00d40308085036a01742918019027a12cc2c382791a4200c404780f9098e000c0bc81d503c20aac0599611008a092c0338139100e0c3c18840038002017426382791a4203e403080850032005c09e83730062021c254800500062434033824b00de22cc40d9253051a09ac186406f8002013c02e84c704f2348407c84b30b0e000c449850500c211e48d08019002e04f40fd806f0a69000e00082791a4203e402e84c70032005c09e808700060c3c0278061234211e42598587102a22bc92981fb0a6a0a347cd874f0eae597c7b040878002017426382791a4203e40308479009e468400c8017027a12cc2c3882b105222bc45281fb0a6a1414037c7cd1f350186000805d0a46013c25985870032023c00b82791a4205cc0438e4f1cea131c41588af0a590176000804f0966018402e8279096255542de806f08ed021e0008019002e04f413c8d2101ea0532030c001009e018402e80d480c3000402e8035009e12c42598497002e09e469080592836238c0c7806f2c9e400c093819303b2468403080f9054e53ac12480ee80bb0004027803500ba4684a0e84792c1a125c00b82791a423a2c80390092002628c7f4405d80ba013c04392272aaa000400b8e4f009e00d4b06849704f234847758ee51de2628c7794087800209e40818019002e04f40478d2102e6132c074846280df00040278373006a12c42598497002e583404340618002022c0278373006a005ca0e85dd096212cc24b8019011e09e402c960d283602b4233913306890176000804f003209e4690960d00ba55547b594e51edd0176000804f2c1a006413c8d211ed663447b8405b8002022ca6298352836238c4dc8376809311e413e4035809e00d423c8f71000200d41b9808500324a7c13c8d210062005c02d9649283a0a347348097102201740248e8701fa3fa2024c46900922a3a02ec001110e09e4ade8d2080b73dd401a812500ba3dca024c0012a0648fa01ac049244e3dbc75d8001002e006402492271caa09e4690806100b6000413c8d2100324fcc40b884306e6005c743850b23ae00d4148859f1fd605f420580eb034602cc2da874f2ff6052a030c00104f23484a7280188093000400c8f75002e09e469080491caa0184046806f1fe65394779408d8002005c00c8e5504f234840188ee926a63fa2037c001003209e4690806f27e63aea037c00104f2348400c8031002e204440a8817110e2434851806f2dfa47cc9c8847d24563a1a037c019002e01ba030c001002e00640248e5511c605f475d8001003209e469080310122205c42180fb006a07242d59008809300040458019002e09e469080491d2a393c07d95551d1a6344743952711c63a4c04c94bf30d501260008f75011a05f447180b705a255540248eeb00c23bc2024c001003209e46908031026e024499b8048811b3dd404695550002006413c8d210062)))) (q (q (ReplayFast.packedGroup 6 0xcc01485af0316084c257840900ca03240b8815301c608440f48053311100a62598093009200a40f781b301d601ac00a866b0a461cc403a8f9b0962054c00b808d031e029c09a816d023e5ba406181e71581030e0908b0f09ae40a2053c061162e2c6c58c8ac10dee036c9ab4093809206cc0358331065e12c4036c15303fa145410e4029806600542dd80290fea06b4053941103ee030a014c01500d600cc07785bb03ee00a407e80930cc601b2077c20501861c246e94093805243342a4406b81a203243138033009206cc00a866b0962489c00b80ef017e1924321864f03de4b341028ac116362bcc5898b1503f209343828695119900ce02481b3002a555491380eb03de01ac01980d080d7004425881b302a6037404e806b02560902024c0930092024ca0e95551dd5039e0a9811480cb16bc9a6840922c2066c0b8404980920192049c04f01ce07ec049941d017e1afc77840ed8962193c01340e9865e0d8403e865481cf024c027941d030e16ec0758553002a0372072c731217a037e119813e80eb0714b098407080a00043d4814d0cbe069c03a93fe81bb12c400b81532c260234c9482330e61024e0c3804f0b765074779406d865a0d749534015809e12cc3bc85390a8a037400a8f69009e507407e81cf01d619fc049973b21164f745ff401581ba14e40d385450efe1de4036941d01fa073c075867f0126422c197832d002a25bc00140dd8b5e013a049c0df019203743bc90970d0a1dfc07281870126172a05bc057009a50a48f28353016d0396a0e83a701ca2ffc89583530466479404640dd8efe0374a0e83a70646037c5ff80e5a1aa4ae40b2801b0325037e2a2818681bb061c0648779212e1a143bf85cb0a8a024e258809300ba054c4b781fc81930324258804e81b71cd4a3e40c9809e489c23480c9096616bc0b680db0efe14e42a081bf039e19fc3298035043a006ca0140db83f603442d7941d01d60004b098f9b02da161c06d81ef1de5036e58a8b1b161e1a542ae8561291a40aa064c0c9009e11a40fd90610c4a015c04640c98cc2013c10f80fc813b0234048803d013a42a406480e1034e046c0fe40c183860372057c1c303bd003600681a68137070c21b815480c300d405b4047807e011a00ec01d009d011e07f81ec806704ac8f1401d9eea037cb0680d1003a04a405f86cb03ae3fca00ec0df01a25834913916307da037c00e960d22c605b491380d1017e011c05a811d1eea00cc0fc824f0256132c07d8a7314e2298c059836101b500ce030953d00663cc49368f3680c303ec05f8f7102023d62020c3af3229007600e811d017e03947ba401d81be034408e801d00ba003c046823331b6063c0f3960d0082489c8b184cb096605b405f80fb034229c453987f301b5010606f80d1017e047400e805d001e023411998db031e079c02080dd23c610540358a63049e3cf200ec0df008e027400e80d1015205f40468045026612cc2c380fb03924c344204047823a3aea00ec4b100c2015c07a84050416007411990a9013a017406f80d1023a636c04d922702de04ec0608047015e07bcb09806b14d902be91396131d91026e02e811d01be034411998db00c2015c10580bf1eea026c05980af01cb1ad476340af817e03ec0d0409baa7a017408e80df01a208ccc6d806100ae03d4202820b003a5834259809b02da171c75d84b300ba047406f80d10466636c030805701ea101410580af013a02fc7ba80e50c9e1fb432481a1025e06ec5898671163103963fb81090bfa039204dd53d22c61e3402396131ed23bcc07d824080c308cc04e805d023a024406481910136031403040df823a037c073804d007a0244854938301c255540fe40e781be047407481890b9e63fc02c81370102063caaa81ab096603b4073869f044d03a608e80ad017e62dc085812b01d2394407c8b7081d302b40c180be81bf047406f8147003e050405f98b7015a056c07d84cb021603a47288c5c82b704ac53140df823a3dd40ad8177003e12c45128153011a0244c7f90c52a7a01040ba81190236045c07e802d0d3e199c106822709c61bac3c7812b01f2037c53b417782b6007c0bb8189944a12c20add0c50082013404880e1031e016cc7f811d02b6458c0d58117005a034c0c4820d00ee43bc1b18c511ee5056ea9e98ff02b605d20a3c0d7018242a401e821b017d0506026803d0122063c04e90a901c259ca08ec139283a04740a3800f007a02440be8f6f0286399208ec13908f204741218f6f02823dc20a3d0a9332603020a0c4c705ca16242848e870282051a122ce5d02863cd208ed8ff023a12ca121d8ff009a02440eac1d50965090605f840f14d9086ec5b80ad157107b611b807681af0a340f690a9218a028401780bf1eea0a4c14b816f02d2058c7898eb101ae396a104c21b018d081e1b198da8363085432080ac827f108c17682ef1889039e29d813e81c30cc407380e1036201dc1038208847f00d410c4181823202d419c412380860602087c35b2dce132c0cb8a9080a716bc23c81230ef2043c029423b86b6636a11cc01f009d08ce197832d01e901ee01f8233046201ea083c04d0119016e09a805a80bf017c083404380be010a05bc05f016d02ce02f80b2815b017c056407b80f6348203bc0771a4101fe03f8d2081ff03fc690423784e6) (q (ReplayFast.packedGroup 6 0x91200ac001004a1edc0228479002e070c2658015078e074c0ee81e101aa068cbb54015802e011400a804f027a076c25940158002132c00b8045002a61f454880011bae256c0ac81a90232373402b8216802b000402284790996005c01280272002164c0248e6903e60ebc00a40498f6e070c0e5804906b65282024c00108f240040e187b702aa08040cf8099200e076ca2040278002132c0ab8900804700046ee900d25a6401200bc023008a11e43db80172c2601143db804f004602fc2589159004e2b3c17b8b18804f1edc23c80170faa1eec58d4023809e011405f8479004a1edc0248707176a422cac4836100a6019425880230466009a032c001017e1e341e9817912b65b9a029c001006604243c54049808a1edc23c80430b450116000804f003e000402787b70261010eabc85ed015101062e3804116362c643de8b10808301045a587d7167d01063df87cb167900ce15a801c8063000411c4025806200945734031809e1edc009c0170026088c25940258f761f043e48ae515c6563c56c4015810e0a2c0d44003879603aa000c001002a36b2000c1ff000602fc0128133009e00040478031006601044ef9851102a205c4868843243e0694a4f8fef20265d2c80d404183fe000c0278001006603ec01880bf004a04cc0b38e9101b202f4806850f0b5e010480d877d269a1314ae18069105a08a44059013243e5d2c7f740418332000c012812b03fe03ec09985ab082a527c5cd88410222131463a40338006013c012804501f2059c05f916d102e210c40a890d102241cc01881ff0266487ca4f81a50092405c7f9804108d200cc0938043098a02ac9a640498006013c01280f902ce07fc099877d006613149a680492e960d02024ce8f270e402a022c045009e02fc36581ff000645b440a890d0062487c9138ff2808b0094001804f01f202fc8b688171086205448681ff02660114a4f81a51ed25d2c7eb4045809e02fc001916d102e210c0ff80250266103c03c86cb038e161c35a86c702fa12b42349017202a16548cd8f70808718440ca40419d2a47647cd403398ea000a014c20907b900960cc8003025600a4012804f00020104084803314d20f3c38992270f1100ce52f804f033200cc1bf839714da489c0754033808200cc01280bf0002010c0228f690d963d92022c045008602fc1e48a6d14de012453d864f034101260cc87db1de5011602181992b1229ec02283c914da01243ed8f048093000c1148a63015a085431a8a76808b3da438f8ede808706643be8ed6808300cc012804f14fa102491381990006005c53f804114da0114075404183321efc7794033804a000c05f804f0332148c020803306fe010c53a85af002e29fc0228a6d082a014c53e873500920ed49668a6b14f61bdc3b0836911e901260218a7500a6297c53480cd14e214dc02480fc80a7066401280410066010c53a8a5f079e150453480cd14e10126020804f008629d42d7801714fe29f400180bf03320094019804514da103420a837f0002148c5348703120a1a340db404586fe02fc05780c106ba0f041e48a6314f629a453e8229049e5cda021c203009d0106913804e806703ac0f78a6c804b0094014c0f900050096532800101ad0056000801c8007013c06884b30b760674000c04f244e000c000801506fe00446f04001809e12cc01480010092013ca0e801506fe00440018d8d01f61edc2d780330082009485e873101be02fa020d159017e068402e8206805300043db804f283a00261ae80c08003013ca0e801506fe004400180491b1a16ac07d87b70f0a00040ec823b00122ef43e68bba80131edc2d7801714fe29ec3dc8a7c80031edc02780150f0a01c4b0985af00660002001c029017e1edc02780150f0a000c25a84af001200cc04c961301ca0096029804102d600543c280090f6e013c257941d096a00cc04c9613259a01241bf801103d60194c1f872d008a57ac375833306920314021802480cb05ac02784b5002a1e1419687250466019405c801b2e7a06d41ec85430a76130c97480fc80cb0cb402784af283a00543c281ab2c4a136433e80e8808b01143964053808205ac00a878500121edc02784af096a00cc04c961300920cc419b87310e5a07ac022c0b3045d010602784b5095e0024019804109ce09fc02a8161017101060278049002a1e1400487b7095e12d401980992c260dfc0088195008207ac3088122808363ccc30873080671edc00a878503f664a403a4009809e12bc3db941d002a07640198041034e07ec004851109c605aa020c04f096a00ccc2787b7095e00543c28099068500ce027941d0f6e12bc00a87850d061a2c9ff848d31d20494ba78342800700a402480bf0f6e013c00a87852aaa12cc00b80030cbe069ca0893ff03f664a4352808b036262dc3cf40038052014c0279555009202fc3db941d002a1e1402e803303d6086400d8045038602bc10580030082033a022c219008a01743db9555002e5074b0980ed259a4564119818d07b20f5cc6d8133051a068412c824f01f63ad2029c04f0f6e555400b941d002a1e14197819f00320d24b09983f2bf900ce02795550f6e507400a8785006501263db804f283a00543c280d1020e5554258813501ba047c00c820a806701b400c80dc8053013c9138f78802b013c02481b3002a) (ReplayFast.packedGroup 6 0x11e4041800280170024335801d0016004c77680890016016400484790352006c6ed400b8026002c00b8009045202c40078d8d08f200cc6ec8589158e019c1ac80608017002433580410162007401a400380ea004c02c8009002e000c02e81a90102011401a804b008605f432e84a31022051400540138012004c41f881322da2104486866b004e00740d28dda8027005c2cf80fb01120122008c6b50011003e004866b0039003642d803a80133dd400f8009001a003c018809f002202fc910883d1082221c48681a523b6093c03795bd1e6d003e007800d8012004c014800d004e061c772803300a5003604f8021002a03e400640018002043a027c07b009d016e02d804e810f08c40274083ae0e013a001c0031f3501f6068804e800b001407840798002395203ac127009d01c6a6a804e80df0fdc027406d8002256a035d163009d01a600084ca80cf00145884065800a2b62031c0051965017e000817a80bb000c77940578002401202ac0012001014e0018ff280a300048014049800a0732022c0032039010e0018e948083000c80b403d80023afa01dc00505f100e6234804e806b000c6f040338b82013a014c00300523bcc23c82e51f3500a602791a122c60b947754009841e00040048db30006013c000809f20123cd48b1885e804f583402740098006013c00080bf1bae40247f48011013e468409b960d00123cd477482c323b62174052401f80023dbc00f8005004e0a4475d4027809e000c8d08ff3010258340be8087202e3a5411488a2803f0004001804f003e11e48d09296803f007ca728eba803f0004774804f0002634400f9000800b00140274007809a063c0c0802a800b000400c81b3000a001c05f80fb004e35dc0ae40278032001c002800f8002375c0d984cb0256529a006c0bf015a62dc0ad4007803202fc2078006800b00640d9804d02520014006801c800b0134048817d003212cc2c3800f000a009c01480f7003100a6000823d30f9009e0008019036635da002c0010032001405f84cb009a02440d982f71aee2b14548803502e6046c10e400f85ea02fa002c0d70002132c007804d0122041c013994f000a2b7455c82f7032d009e00080270996003c00285b8804f003c0268091020e00640d98027000251dc26580d7000a2b5456e80cb14c9009eb4b8066801f00042658019036604a403d8025023200fc08380d70056003c01480a30382009c538810505ee0d7c5624027800204b2007c001001e132c0268091031e00640d9840b02f6046c08b802d15ba065c17b8027157100b605a803f009a024408383d301a601dc033814b0fed00ae026818f0432079cb4b8076805300042658a91032e01340c7840b2dce009e11b8180804b000401f804d012205cc61481fd01c2035c542400f8002000c00c81ef004a003c013803b1f35009e0008003003200940f7800f201249046f0400f8002000c804801f001e058c7cd810d1d290096001801903de00946f08033014100960008003004a007c7cd40258002000c81e402180063de200cc00300323de200dc0bf0532266c80540199d7600568d0804e8027000c0008ebb009e375c6f0801300b202040d4817d1af65c1c0a181348027000c000804f1d7637546f085c108f237646eb816d099661f4a29400f807a00cc854400d81a20272004d8b7017d001e008801c8007013c09480bf0f6e005406b8003051a50440038009001a070c00c80af01ea033a006c0010f6e013c00a80130006001c020800981ae006cc1781f51e19001e0038015051a000c34580d6800f0054146804f00061edc06b94110bee17cc0098009000e003c110808d01220864119800d0032078c0e981a9005100363db872b0b4500263db804f002a035c0098003051a504401a916f0432013403083592c25001e0008003002a0a3406b94110be643143db8007043247ac05f90fd0012070c1a8820b01aa030405483c3010e256c72b40098f6e0032003c001009e000c00a828d01ae504402e87b7002617bc2f985f7218a015c197819f03e200b43958021000e11e44ad9613030a3962003c5f70f6e17cc197872b0049000e00487b700060cbc87a8007004b0064006c04f0026168a001c04f002a035c08487b7051a000c0048025096206e4003950500a200340de80e6804b425c05b821880131edc027801501ae004c1468003000e58342f9802b0d0a00242d1400d8002124400685c680070054001801a80130064057800900fa194a001c001002a035c0848007051a1edc85480a10022003c001952906fe023495c8388802f00047b74007802a005c003801b845a3c32003c7b7002a005c0038479051a00940d480870456016400d80570152035c0bf95e901ea018c01c9096804b00043db804f002a005c0038479051a035c3b780250122031c0ea8027039e12cc29081db0982053c1ea40278002013c00a828d002e035c012808d0122063c0ea80bf212e079c112895b225a5b9a012c7b7009e005400b800701ae1dbc23c8043051a009c01283d1285217cc0794027809a0f14215942923d617cc03040258002256c00a828d0f6e0094037837d07aa4b340414025809a015405481e52b0a017c1aa83d4800f0004146878d0c460424883911b000e0894a14823e802f000414690c5215204e4050800f007a05a4048817d03ea))) (q (ReplayFast.packedGroup 4 0x74043808300e25ee403f824b009e00dccb280bf13c6003404b401d804a00740138015002e278c23c8022804f0b2405f4025802a02fc01280570d8e0142012c017002a004c00c8079003a278c00f88c51c9d007e00c80130b3e02ea00ec015002e000c00e803100490076004800f0006005c0058015003a00fc0428047020606bcc42823500ee031403681d10dd6044c039401d8026006400d974500a1006e00a80d6803336b400bc01d002b005c00280210026000c00a807d00d6027400d801900b637646ea87ef185e23c445b401b817e005c00980210012000c00c81870b0e00540a89535107e204c04a93f1051a0a540178f5930a600aa009c17d001500461618008801f00140c7400b800a0242004c003020d001602680038006003c0028017256e014a002c031000a000c05f8009001e02c48b68fed2b76402a002c00b016a0044004866b003a000c00b815f02da00146c68dd51bb200cc04d858909ae018a002c003001600440af816d001202fc8b68811110e004c05a8201013601a439380048027000c1f48ee48023005c9c4800f801219ac00e8dac801701ac007800b017e0f8c004400b800602fc004800b0d6a3fc2005c0bf001245b440888872b7a1ad48074003817e004c0058075000600447784003801219ac005801d0072) (q (ReplayFast.packedGroup 2 0x6c00381ed046e0d6c01586570002017c08d8117005a0192003c009001a000c0028006801f00640078157000a003c01e81490031003e0078017002a00c4002801913c6007c9698eea801f005c00a80050062006400989e3007a01542ca80ba800b003400281a8801b003c00580210006005400880170032) (ReplayFast.packedGroup 0 0x9002e003400580050042000c00c800f007e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok39835 : (runProg 6 (evenMask 217) (s39835,get4 s39835 0) p39835).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012556.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1.H2 := by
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
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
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
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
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
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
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
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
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
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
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
  have Z726 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z728 := (m.upC 14 0 [15, 12, 46] (by decide))
  have Z732 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z733 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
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
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z798 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z799 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z801 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z802 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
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
  have Z859 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z878 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z888 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z913 := (m.upC 17 1 [16, 19, 49] (by decide))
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
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1003 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1012 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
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
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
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
  have Z1205 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1208 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1214 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1228 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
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
  have Z1363 := (m.upC 26 0 [27, 30] (by decide))
  have Z1364 := (m.upC 26 0 [27, 18] (by decide))
  have Z1371 := (m.upC 26 0 [30, 18] (by decide))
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
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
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
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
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
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1621 := (m.upC 31 0 [29, 23, 63] (by decide))
  have Z1622 := (m.upC 31 0 [29, 15, 63] (by decide))
  have Z1626 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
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
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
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
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
  have Z1881 := (m.upC 36 0 [38, 4] (by decide))
  have Z1882 := (m.upC 36 0 [32, 44] (by decide))
  have Z1885 := (m.upC 36 0 [44, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [32, 44] (by decide))
  have Z1899 := (m.upC 36 1 [32, 52] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1902 := (m.upC 36 1 [44, 4] (by decide))
  have Z1903 := (m.upC 36 1 [52, 4] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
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
  have Z2011 := (m.sepC 39 (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2130 := (m.upC 41 0 [43, 45, 9] (by decide))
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
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2403 := (m.lowC 46 0 [47, 44, 42, 38, 62] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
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
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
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
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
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
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2734 := (m.upC 52 1 [53, 60, 36] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2740 := (m.upC 52 1 [54, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2810 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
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
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2915 := (m.upC 56 0 [57, 60] (by decide))
  have Z2916 := (m.upC 56 0 [57, 48] (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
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
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3069 := (m.upC 59 0 [63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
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
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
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
  have Z3241 := (m.upC 62 1 [63, 60, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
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
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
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
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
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
  have Z3974 := (m.poolC true [7, 11] [4] 1 0 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3978 := (m.poolC true [7, 13] [4] 1 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3982 := (m.poolC true [7, 14] [4] 1 0 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3986 := (m.poolC true [7, 19] [4] 1 0 (by decide))
  have Z3988 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3990 := (m.poolC true [7, 21] [4] 1 0 (by decide))
  have Z3992 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3994 := (m.poolC true [7, 22] [4] 1 0 (by decide))
  have Z3996 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z3998 := (m.poolC true [7, 25] [4] 1 0 (by decide))
  have Z4000 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z4002 := (m.poolC true [7, 28] [4] 1 0 (by decide))
  have Z4004 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4006 := (m.poolC true [7, 31] [4] 1 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4010 := (m.poolC true [7, 35] [4] 1 0 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4014 := (m.poolC true [7, 41] [4] 1 0 (by decide))
  have Z4016 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4018 := (m.poolC true [7, 42] [4] 1 0 (by decide))
  have Z4020 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4022 := (m.poolC true [7, 47] [4] 1 0 (by decide))
  have Z4024 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4026 := (m.poolC true [7, 49] [4] 1 0 (by decide))
  have Z4028 := (m.poolC true [7, 49] [32] 0 1 (by decide))
  have Z4030 := (m.poolC true [7, 50] [4] 1 0 (by decide))
  have Z4032 := (m.poolC true [7, 50] [32] 0 1 (by decide))
  have Z4038 := (m.poolC true [7, 59] [4] 1 0 (by decide))
  have Z4040 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4042 := (m.poolC true [7, 61] [4] 1 0 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4046 := (m.poolC true [7, 62] [4] 1 0 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4050 := (m.poolC true [11, 13] [4] 1 0 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4054 := (m.poolC true [11, 14] [4] 1 0 (by decide))
  have Z4060 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4068 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4078 := (m.poolC true [11, 31] [4] 1 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4088 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4094 := (m.poolC true [11, 47] [4] 1 0 (by decide))
  have Z4096 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 50] [32] 0 1 (by decide))
  have Z4112 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4122 := (m.poolC true [13, 14] [4] 1 0 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 19] [4] 1 0 (by decide))
  have Z4128 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 21] [4] 1 0 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4138 := (m.poolC true [13, 25] [4] 1 0 (by decide))
  have Z4140 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 28] [4] 1 0 (by decide))
  have Z4144 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4146 := (m.poolC true [13, 31] [4] 1 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4150 := (m.poolC true [13, 35] [4] 1 0 (by decide))
  have Z4154 := (m.poolC true [13, 41] [4] 1 0 (by decide))
  have Z4156 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4158 := (m.poolC true [13, 42] [4] 1 0 (by decide))
  have Z4160 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4162 := (m.poolC true [13, 47] [4] 1 0 (by decide))
  have Z4164 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 49] [32] 0 1 (by decide))
  have Z4172 := (m.poolC true [13, 50] [32] 0 1 (by decide))
  have Z4178 := (m.poolC true [13, 59] [4] 1 0 (by decide))
  have Z4180 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4182 := (m.poolC true [13, 61] [4] 1 0 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4204 := (m.poolC true [14, 25] [32] 0 1 (by decide))
  have Z4210 := (m.poolC true [14, 31] [4] 1 0 (by decide))
  have Z4214 := (m.poolC true [14, 35] [4] 1 0 (by decide))
  have Z4220 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4226 := (m.poolC true [14, 47] [4] 1 0 (by decide))
  have Z4246 := (m.poolC true [14, 61] [4] 1 0 (by decide))
  have Z4250 := (m.poolC true [14, 62] [4] 1 0 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4264 := (m.poolC true [19, 25] [32] 0 1 (by decide))
  have Z4272 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4280 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4288 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4292 := (m.poolC true [19, 49] [32] 0 1 (by decide))
  have Z4296 := (m.poolC true [19, 50] [32] 0 1 (by decide))
  have Z4304 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4320 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4324 := (m.poolC true [21, 28] [32] 0 1 (by decide))
  have Z4328 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4342 := (m.poolC true [21, 47] [4] 1 0 (by decide))
  have Z4344 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4348 := (m.poolC true [21, 49] [32] 0 1 (by decide))
  have Z4352 := (m.poolC true [21, 50] [32] 0 1 (by decide))
  have Z4360 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4372 := (m.poolC true [22, 25] [32] 0 1 (by decide))
  have Z4380 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4388 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4404 := (m.poolC true [22, 50] [32] 0 1 (by decide))
  have Z4412 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4420 := (m.poolC true [22, 62] [32] 0 1 (by decide))
  have Z4424 := (m.poolC true [25, 28] [32] 0 1 (by decide))
  have Z4428 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4444 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4448 := (m.poolC true [25, 49] [32] 0 1 (by decide))
  have Z4452 := (m.poolC true [25, 50] [32] 0 1 (by decide))
  have Z4460 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4472 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4480 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4488 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4504 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [28, 62] [32] 0 1 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4520 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4524 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4526 := (m.poolC true [31, 47] [4] 1 0 (by decide))
  have Z4528 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4532 := (m.poolC true [31, 49] [32] 0 1 (by decide))
  have Z4536 := (m.poolC true [31, 50] [32] 0 1 (by decide))
  have Z4542 := (m.poolC true [31, 59] [4] 1 0 (by decide))
  have Z4544 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4546 := (m.poolC true [31, 61] [4] 1 0 (by decide))
  have Z4548 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [31, 62] [4] 1 0 (by decide))
  have Z4552 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4578 := (m.poolC true [35, 59] [4] 1 0 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4594 := (m.poolC true [41, 47] [4] 1 0 (by decide))
  have Z4595 := (m.poolC true [41, 47] [32] 0 0 (by decide))
  have Z4596 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4612 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4614 := (m.poolC true [41, 61] [4] 1 0 (by decide))
  have Z4616 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [42, 50] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [47, 49] [32] 0 1 (by decide))
  have Z4662 := (m.poolC true [47, 59] [4] 1 0 (by decide))
  have Z4664 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4666 := (m.poolC true [47, 61] [4] 1 0 (by decide))
  have Z4668 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4670 := (m.poolC true [47, 62] [4] 1 0 (by decide))
  have Z4672 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [49, 50] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [49, 59] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [49, 61] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [49, 62] [32] 0 1 (by decide))
  have Z4700 := (m.poolC true [50, 59] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [50, 61] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [50, 62] [32] 0 1 (by decide))
  have Z4722 := (m.poolC true [59, 61] [4] 1 0 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4726 := (m.poolC true [59, 62] [4] 1 0 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4730 := (m.poolC true [61, 62] [4] 1 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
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
  have Z4746 := (m.poolC true [7, 11, 50] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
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
  have Z4765 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 49] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 50] [] 0 0 (by decide))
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
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [7, 25, 49] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 28, 35] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 28, 41] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 28, 49] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 28, 59] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 49] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 50] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 50] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 41, 42] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 41, 49] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 42, 62] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 49, 50] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 49, 59] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 50, 59] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 49] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 50] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 47, 49] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [41, 49, 61] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z6409 := (m.poolC false [20, 33] [24] 0 0 (by decide))
  have Z6410 := (m.poolC false [20, 33] [24] 1 0 (by decide))
  have Z6411 := (m.poolC false [20, 33] [58] 0 0 (by decide))
  have Z6412 := (m.poolC false [20, 33] [58] 0 1 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 20] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 23] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 12, 29] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 45] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 46] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 12, 53] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 54] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 29] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 45] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 20, 45] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 20, 54] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 20, 63] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 45] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 46] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 54] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 45, 53] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 45, 54] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 46, 53] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 46, 54] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 46, 63] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 12] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 6, 20] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 33] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 29] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 12, 53] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 63] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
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
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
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
  have Z7010 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 45, 46] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 45, 54] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 45, 63] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 46, 53] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 46, 54] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 54, 63] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 12, 23] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 12, 29] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 15, 20] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 20] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 17, 46] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [6, 20, 23] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [6, 20, 29] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [6, 20, 33] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 20, 39] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 20, 45] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [6, 20, 46] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [6, 20, 51] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [6, 20, 53] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 23, 33] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 23, 46] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 29, 33] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 45] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [6, 33, 46] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 33, 53] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 45] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 39, 45] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 53] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [12, 17, 33] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [12, 17, 39] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [12, 17, 46] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [12, 20, 23] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 20, 33] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [12, 20, 39] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [12, 20, 45] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [12, 20, 51] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [12, 20, 53] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [12, 20, 54] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 23, 33] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 23, 45] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 23, 46] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 23, 51] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 23, 53] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 29, 33] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 29, 45] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 29, 51] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [12, 29, 53] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [12, 29, 54] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 33, 39] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 33, 45] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 33, 46] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 33, 53] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 33, 54] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 33, 63] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 34, 45] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [12, 39, 45] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 39, 54] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 45, 46] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 45, 51] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [12, 45, 54] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 45, 63] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [12, 46, 51] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 46, 54] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [12, 46, 63] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [12, 51, 63] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [12, 53, 54] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 20] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 20, 23] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 20, 29] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 20, 33] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 20, 39] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 20, 45] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 20, 46] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 20, 51] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 20, 53] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 20, 54] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 20, 63] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 29, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 29, 34] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 29, 46] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 29, 53] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 29, 54] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 33, 45] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 33, 54] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 45, 51] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 45, 53] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 45, 54] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 45, 63] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 46, 53] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 46, 63] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 53, 54] [] 0 0 (by decide))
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
  have Z7500 := (m.poolC false [17, 20, 63] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 46] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 33, 46] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 45, 54] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 46, 53] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 46, 54] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [20, 23, 45] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [20, 23, 46] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [20, 23, 63] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [20, 29, 34] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [20, 29, 45] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [20, 29, 46] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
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
  have Z7604 := (m.poolC false [20, 34, 63] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [20, 39, 45] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [20, 39, 46] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [20, 39, 54] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [20, 39, 63] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [20, 45, 46] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [20, 45, 51] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [20, 45, 53] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [20, 45, 54] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [20, 46, 51] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [20, 46, 53] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [20, 46, 54] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [20, 46, 63] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [20, 51, 63] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [20, 53, 54] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [20, 53, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 33, 46] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 33, 54] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 45, 46] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 45, 51] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 45, 53] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 45, 54] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 46, 51] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 46, 54] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [29, 33, 46] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 54] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [29, 45, 54] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [29, 51, 54] [] 0 0 (by decide))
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
  have Z7765 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 53, 54] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 54, 63] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 45, 51] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 45, 54] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 46, 63] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 54, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 45, 46] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 45, 63] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 46, 54] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 46, 63] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [45, 46, 51] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [45, 46, 54] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [45, 46, 63] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [45, 51, 63] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [46, 51, 53] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [46, 51, 63] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [46, 53, 54] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [51, 54, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  intro h8 h10 h21 h34 h36 h38 h44 h56 h72 h74 h85 h98 h102 h103 h108 h120
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u10 := posOk (f:=f) (i:=10) ((cell (p:=z) (x:=9) (s:=0) (by decide) (by decide)).mpr h10)
  have u21 := negOk (f:=f) (i:=21) (fun eq => h21 ((cell (p:=z) (x:=20) (s:=0) (by decide) (by decide)).mp eq))
  have u34 := negOk (f:=f) (i:=34) (fun eq => h34 ((cell (p:=z) (x:=33) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := negOk (f:=f) (i:=36) (fun eq => h36 ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u98 := negOk (f:=f) (i:=98) (fun eq => h98 ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u27 := Z1360
  have u91 := Z1361
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have u25 := (R (R (R (R Z6409 u21 21) u34 34) u85 85) u98 98)
  have u89 := (R (R (R (R Z6410 u21 21) u34 34) u85 85) u98 98)
  have u59 := (R (R (R (R Z6411 u21 21) u34 34) u85 85) u98 98)
  have u123 := (R (R (R (R Z6412 u21 21) u34 34) u85 85) u98 98)
  have good : Claims4 f s39835 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3339,(R (R Z7754 u34 34) u98 98),(R u1 Z3 1)⟩,⟨Z898,Z4488,Z898,Z898⟩,⟨(R u91 Z1592 91),(R Z5128 u36 36),(R u91 Z1592 91),(R u91 Z1592 91)⟩,⟨(R Z2592 u98 98),Z7026,(R Z2592 u98 98),(R Z2592 u98 98)⟩⟩,⟨⟨(R Z193 u72 72),Z3616,(R Z193 u72 72),(R Z193 u72 72)⟩,⟨Z1036,(R (R Z4751 u8 8) u72 72),Z1036,Z1036⟩,⟨(R u37 Z1881 37),(R Z5532 u36 36),(R u37 Z1881 37),(R u37 Z1881 37)⟩,⟨Z2797,Z7349,Z2797,Z2797⟩⟩,⟨⟨(R Z612 u74 74),Z3880,(R Z612 u74 74),(R Z612 u74 74)⟩,⟨Z1238,(R (R Z4840 u8 8) u72 72),Z1238,Z1238⟩,⟨(R u44 Z2246 44),Z6776,(R u44 Z2246 44),(R u44 Z2246 44)⟩,⟨(R u57 Z2952 57),Z7480,(R u57 Z2952 57),(R u57 Z2952 57)⟩⟩,⟨⟨Z728,Z4140,Z728,Z728⟩,⟨Z1501,Z4965,Z1501,Z1501⟩,⟨(R Z2432 u103 103),Z6926,(R Z2432 u103 103),(R Z2432 u103 103)⟩,⟨Z3202,(R (R Z7604 u21 21) u85 85),Z3202,Z3202⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3385,Z7783,(R u65 Z28 65)⟩,⟨Z929,(R Z4578 u36 36),Z929,Z929⟩,⟨Z1635,Z5171,Z1635,Z1635⟩,⟨(R Z2644 u123 123),(R (R Z7095 u21 21) u85 85),(R Z2644 u123 123),(R Z2644 u123 123)⟩⟩,⟨⟨(R (R Z297 u72 72) u102 102),Z3692,(R (R Z297 u72 72) u102 102),(R (R Z297 u72 72) u102 102)⟩,⟨Z1115,(R (R Z4769 u8 8) u72 72),Z1115,Z1115⟩,⟨(R u37 Z1971 37),Z5636,(R u37 Z1971 37),(R u37 Z1971 37)⟩,⟨Z2847,Z7384,Z2847,Z2847⟩⟩,⟨⟨Z654,(R (R Z3994 u8 8) u72 72),Z654,Z654⟩,⟨(R (R Z1357 u74 74) u89 89),(R (R (R Z4862 u8 8) u36 36) u72 72),(R (R Z1357 u74 74) u89 89),(R (R Z1357 u74 74) u89 89)⟩,⟨Z2325,(R (R (R (R Z6808 u21 21) u34 34) u85 85) u98 98),Z2325,Z2325⟩,⟨(R Z3074 u59 59),(R (R Z7502 u34 34) u98 98),(R Z3074 u59 59),(R Z3074 u59 59)⟩⟩,⟨⟨Z765,Z4182,Z765,Z765⟩,⟨Z1517,(R Z5013 u36 36),Z1517,Z1517⟩,⟨Z2449,(R (R Z6949 u34 34) u98 98),Z2449,Z2449⟩,⟨Z3245,(R (R Z7630 u21 21) u85 85),Z3245,Z3245⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3471,Z7836,(R u65 Z67 65)⟩,⟨(R u91 Z977 91),Z4670,(R u91 Z977 91),(R u91 Z977 91)⟩,⟨Z1656,Z5345,Z1656,Z1656⟩,⟨Z2677,(R (R Z7134 u34 34) u98 98),Z2677,Z2677⟩⟩,⟨⟨(R u65 Z447 65),Z3763,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1147,(R (R Z4788 u8 8) u72 72),Z1147,Z1147⟩,⟨(R u121 Z2109 121),(R Z5758 u36 36),(R u121 Z2109 121),(R u121 Z2109 121)⟩,⟨(R u56 Z2869 56),(R (R Z7418 u21 21) u85 85),(R u56 Z2869 56),(R u56 Z2869 56)⟩⟩,⟨⟨(R u10 Z678 10),(R (R Z4026 u8 8) u72 72),(R u10 Z678 10),(R u10 Z678 10)⟩,⟨(R u27 Z1398 27),(R (R Z4889 u8 8) u72 72),(R u27 Z1398 27),(R u27 Z1398 27)⟩,⟨Z2367,(R (R Z6839 u34 34) u98 98),Z2367,Z2367⟩,⟨(R u121 Z3138 121),Z7555,(R u121 Z3138 121),(R u121 Z3138 121)⟩⟩,⟨⟨Z789,Z4292,Z789,Z789⟩,⟨Z1537,Z5048,Z1537,Z1537⟩,⟨Z2481,Z6973,Z2481,Z2481⟩,⟨(R u56 Z3269 56),Z7673,(R u56 Z3269 56),(R u56 Z3269 56)⟩⟩⟩,⟨⟨⟨(R Z162 u8 8),Z3566,(R Z162 u8 8),(R Z162 u8 8)⟩,⟨Z1016,(R (R Z4734 u8 8) u72 72),Z1016,Z1016⟩,⟨(R Z1812 u103 103),Z5388,(R Z1812 u103 103),(R Z1812 u103 103)⟩,⟨(R u101 Z2732 101),Z7315,(R u101 Z2732 101),(R u101 Z2732 101)⟩⟩,⟨⟨(R u91 Z544 91),Z3841,(R u91 Z544 91),(R u91 Z544 91)⟩,⟨(R Z1200 u85 85),(R (R Z4807 u8 8) u72 72),(R Z1200 u85 85),(R Z1200 u85 85)⟩,⟨(R (R Z2217 u108 108) u123 123),Z5854,(R (R Z2217 u108 108) u123 123),(R (R Z2217 u108 108) u123 123)⟩,⟨(R u57 Z2916 57),Z7441,(R u57 Z2916 57),(R u57 Z2916 57)⟩⟩,⟨⟨Z701,Z4080,Z701,Z701⟩,⟨(R u91 Z1429 91),Z4924,(R u91 Z1429 91),(R u91 Z1429 91)⟩,⟨Z2401,Z6877,Z2401,Z2401⟩,⟨Z3181,(R (R Z7583 u21 21) u85 85),Z3181,Z3181⟩⟩,⟨⟨Z819,Z4380,Z819,Z819⟩,⟨Z1553,Z5083,Z1553,Z1553⟩,⟨Z2541,(R (R Z7000 u34 34) u98 98),Z2541,Z2541⟩,⟨Z3291,Z7719,Z3291,Z3291⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3353,(R (R Z7758 u34 34) u98 98),(R u1 Z11 1)⟩,⟨Z913,Z4520,Z913,Z913⟩,⟨Z1603,Z5141,Z1603,Z1603⟩,⟨Z2604,Z7036,Z2604,Z2604⟩⟩,⟨⟨(R u101 (R u65 Z227 65) 101),Z3644,(R u101 (R u65 Z227 65) 101),(R u101 (R u65 Z227 65) 101)⟩,⟨Z1040,(R (R Z4755 u8 8) u72 72),Z1040,Z1040⟩,⟨(R u101 Z1898 101),Z5587,(R u101 Z1898 101),(R u101 Z1898 101)⟩,⟨(R Z2804 u102 102),(R (R Z7354 u34 34) u98 98),(R Z2804 u102 102),(R Z2804 u102 102)⟩⟩,⟨⟨(R Z616 u108 108),Z3884,(R Z616 u108 108),(R Z616 u108 108)⟩,⟨(R (R Z1251 u72 72) u120 120),(R (R Z4847 u8 8) u72 72),(R (R Z1251 u72 72) u120 120),(R (R Z1251 u72 72) u120 120)⟩,⟨(R u37 Z2278 37),Z6787,(R u37 Z2278 37),(R u37 Z2278 37)⟩,⟨(R u121 Z2974 121),(R (R Z7489 u21 21) u85 85),(R u121 Z2974 121),(R u121 Z2974 121)⟩⟩,⟨⟨Z747,Z4148,Z747,Z747⟩,⟨Z1505,Z4980,Z1505,Z1505⟩,⟨(R u44 Z2436 44),Z6930,(R u44 Z2436 44),(R u44 Z2436 44)⟩,⟨Z3206,(R (R Z7610 u21 21) u85 85),Z3206,Z3206⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3413,Z7793,(R u65 Z32 65)⟩,⟨Z933,Z4595,Z933,Z933⟩,⟨Z1643,Z5178,Z1643,Z1643⟩,⟨(R u56 Z2648 56),(R (R Z7101 u21 21) u85 85),(R u56 Z2648 56),(R u56 Z2648 56)⟩⟩,⟨⟨(R Z323 u8 8),Z3729,(R Z323 u8 8),(R Z323 u8 8)⟩,⟨Z1135,(R (R Z4773 u8 8) u72 72),Z1135,Z1135⟩,⟨Z2011,Z5677,Z2011,Z2011⟩,⟨(R (R Z2856 u103 103) u120 120),Z7390,(R (R Z2856 u103 103) u120 120),(R (R Z2856 u103 103) u120 120)⟩⟩,⟨⟨Z665,(R (R Z4002 u8 8) u72 72),Z665,Z665⟩,⟨(R u27 Z1371 27),(R (R (R Z4867 u8 8) u36 36) u72 72),(R u27 Z1371 27),(R u27 Z1371 27)⟩,⟨Z2345,(R (R Z6815 u21 21) u85 85),Z2345,Z2345⟩,⟨(R (R Z3099 u108 108) u123 123),Z7509,(R (R Z3099 u108 108) u123 123),(R (R Z3099 u108 108) u123 123)⟩⟩,⟨⟨Z772,Z4204,Z772,Z772⟩,⟨Z1521,Z5021,Z1521,Z1521⟩,⟨(R u44 Z2453 44),(R (R Z6959 u21 21) u85 85),(R u44 Z2453 44),(R u44 Z2453 44)⟩,⟨Z3252,(R (R Z7643 u34 34) u98 98),Z3252,Z3252⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3491,Z7846,(R u1 Z92 1)⟩,⟨Z985,Z4688,Z985,Z985⟩,⟨(R u37 (R u1 Z1677 1) 37),Z5367,(R u37 (R u1 Z1677 1) 37),(R u37 (R u1 Z1677 1) 37)⟩,⟨Z2687,Z7146,Z2687,Z2687⟩⟩,⟨⟨(R u10 Z472 10),Z3783,(R u10 Z472 10),(R u10 Z472 10)⟩,⟨Z1180,(R (R Z4793 u8 8) u72 72),Z1180,Z1180⟩,⟨(R (R Z2164 u98 98) u108 108),(R Z5772 u36 36),(R (R Z2164 u98 98) u108 108),(R (R Z2164 u98 98) u108 108)⟩,⟨(R u56 Z2873 56),(R (R Z7422 u21 21) u85 85),(R u56 Z2873 56),(R u56 Z2873 56)⟩⟩,⟨⟨(R u10 Z682 10),(R (R Z4038 u8 8) u72 72),(R u10 Z682 10),(R u10 Z682 10)⟩,⟨(R u27 Z1402 27),(R (R Z4902 u8 8) u72 72),(R u27 Z1402 27),(R u27 Z1402 27)⟩,⟨(R Z2376 u102 102),(R (R Z6844 u34 34) u98 98),(R Z2376 u102 102),(R Z2376 u102 102)⟩,⟨(R u121 Z3149 121),(R (R Z7567 u21 21) u85 85),(R u121 Z3149 121),(R u121 Z3149 121)⟩⟩,⟨⟨(R Z799 u8 8),Z4312,(R Z799 u8 8),(R Z799 u8 8)⟩,⟨Z1541,Z5065,Z1541,Z1541⟩,⟨Z2485,Z6979,Z2485,Z2485⟩,⟨(R u56 Z3273 56),Z7678,(R u56 Z3273 56),(R u56 Z3273 56)⟩⟩⟩,⟨⟨⟨(R (R Z167 u8 8) u36 36),Z3575,(R (R Z167 u8 8) u36 36),(R (R Z167 u8 8) u36 36)⟩,⟨Z1022,(R (R Z4738 u8 8) u72 72),Z1022,Z1022⟩,⟨Z1850,Z5400,Z1850,Z1850⟩,⟨(R Z2748 u85 85),(R (R Z7326 u21 21) u85 85),(R Z2748 u85 85),(R Z2748 u85 85)⟩⟩,⟨⟨(R u91 Z554 91),Z3860,(R u91 Z554 91),(R u91 Z554 91)⟩,⟨(R u56 Z1205 56),(R (R Z4815 u8 8) u72 72),(R u56 Z1205 56),(R u56 Z1205 56)⟩,⟨(R Z2222 u123 123),(R (R Z6735 u21 21) u85 85),(R Z2222 u123 123),(R Z2222 u123 123)⟩,⟨(R u121 Z2932 121),(R (R Z7447 u34 34) u98 98),(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨Z711,Z4096,Z711,Z711⟩,⟨(R (R Z1469 u21 21) u25 25),Z4931,(R (R Z1469 u21 21) u25 25),(R (R Z1469 u21 21) u25 25)⟩,⟨Z2409,Z6885,Z2409,Z2409⟩,⟨Z3187,(R (R Z7587 u21 21) u85 85),Z3187,Z3187⟩⟩,⟨⟨Z826,Z4416,Z826,Z826⟩,⟨(R u27 Z1560 27),Z5091,(R u27 Z1560 27),(R u27 Z1560 27)⟩,⟨(R Z2567 u34 34),Z7006,(R Z2567 u34 34),(R Z2567 u34 34)⟩,⟨Z3297,(R (R Z7735 u34 34) u98 98),Z3297,Z3297⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3372,(R (R Z7762 u34 34) u98 98),(R u65 Z20 65)⟩,⟨Z920,Z4532,Z920,Z920⟩,⟨Z1621,(R Z5154 u36 36),Z1621,Z1621⟩,⟨Z2623,(R (R Z7069 u21 21) u85 85),Z2623,Z2623⟩⟩,⟨⟨(R (R Z269 u8 8) u38 38),Z3661,(R (R Z269 u8 8) u38 38),(R (R Z269 u8 8) u38 38)⟩,⟨Z1107,(R (R Z4759 u8 8) u72 72),Z1107,Z1107⟩,⟨(R u101 Z1903 101),Z5599,(R u101 Z1903 101),(R u101 Z1903 101)⟩,⟨(R u56 Z2808 56),(R (R Z7359 u34 34) u98 98),(R u56 Z2808 56),(R u56 Z2808 56)⟩⟩,⟨⟨Z621,(R (R Z3978 u8 8) u72 72),Z621,Z621⟩,⟨(R u10 Z1324 10),(R (R Z4852 u8 8) u72 72),(R u10 Z1324 10),(R u10 Z1324 10)⟩,⟨(R u101 Z2307 101),Z6794,(R u101 Z2307 101),(R u101 Z2307 101)⟩,⟨(R u121 Z2978 121),(R (R Z7493 u21 21) u85 85),(R u121 Z2978 121),(R u121 Z2978 121)⟩⟩,⟨⟨Z754,Z4158,Z754,Z754⟩,⟨Z1509,Z4988,Z1509,Z1509⟩,⟨(R u44 Z2440 44),(R (R Z6936 u34 34) u98 98),(R u44 Z2440 44),(R u44 Z2440 44)⟩,⟨Z3210,(R (R Z7620 u21 21) u85 85),Z3210,Z3210⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3441,Z7808,(R u1 Z36 1)⟩,⟨(R u27 Z941 27),Z4616,(R u27 Z941 27),(R u27 Z941 27)⟩,⟨Z1648,Z5199,Z1648,Z1648⟩,⟨(R u56 Z2654 56),(R (R Z7108 u34 34) u98 98),(R u56 Z2654 56),(R u56 Z2654 56)⟩⟩,⟨⟨(R Z347 u72 72),Z3746,(R Z347 u72 72),(R Z347 u72 72)⟩,⟨Z1139,(R (R Z4778 u8 8) u72 72),Z1139,Z1139⟩,⟨(R (R (R (R Z2060 u72 72) u102 102) u103 103) u120 120),Z5724,(R (R (R (R Z2060 u72 72) u102 102) u103 103) u120 120),(R (R (R (R Z2060 u72 72) u102 102) u103 103) u120 120)⟩,⟨(R u56 Z2861 56),(R (R Z7398 u21 21) u85 85),(R u56 Z2861 56),(R u56 Z2861 56)⟩⟩,⟨⟨Z670,(R (R (R Z4010 u8 8) u36 36) u72 72),Z670,Z670⟩,⟨(R u91 Z1381 91),(R (R Z4873 u8 8) u72 72),(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨(R Z2353 u38 38),Z6823,(R Z2353 u38 38),(R Z2353 u38 38)⟩,⟨(R (R Z3103 u108 108) u123 123),(R (R Z7522 u34 34) u98 98),(R (R Z3103 u108 108) u123 123),(R (R Z3103 u108 108) u123 123)⟩⟩,⟨⟨Z776,Z4226,Z776,Z776⟩,⟨Z1529,Z5027,Z1529,Z1529⟩,⟨Z2464,(R (R Z6963 u21 21) u85 85),Z2464,Z2464⟩,⟨(R Z3260 u123 123),(R (R Z7648 u34 34) u98 98),(R Z3260 u123 123),(R Z3260 u123 123)⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3512,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1002,Z4708,Z1002,Z1002⟩,⟨(R u101 (R u65 Z1704 65) 101),(R Z5377 u36 36),(R u101 (R u65 Z1704 65) 101),(R u101 (R u65 Z1704 65) 101)⟩,⟨(R Z2694 u120 120),Z7296,(R Z2694 u120 120),(R Z2694 u120 120)⟩⟩,⟨⟨(R u10 Z481 10),Z3792,(R u10 Z481 10),(R u10 Z481 10)⟩,⟨Z1184,(R (R Z4798 u8 8) u72 72),Z1184,Z1184⟩,⟨(R (R Z2168 u74 74) u98 98),Z5789,(R (R Z2168 u74 74) u98 98),(R (R Z2168 u74 74) u98 98)⟩,⟨(R u56 Z2877 56),Z7429,(R u56 Z2877 56),(R u56 Z2877 56)⟩⟩,⟨⟨Z686,(R (R Z4046 u8 8) u72 72),Z686,Z686⟩,⟨(R u91 Z1421 91),Z4908,(R u91 Z1421 91),(R u91 Z1421 91)⟩,⟨(R Z2381 u102 102),Z6859,(R Z2381 u102 102),(R Z2381 u102 102)⟩,⟨Z3166,(R (R Z7573 u21 21) u85 85),Z3166,Z3166⟩⟩,⟨⟨Z804,Z4342,Z804,Z804⟩,⟨Z1545,Z5073,Z1545,Z1545⟩,⟨(R u57 Z2499 57),Z6988,(R u57 Z2499 57),(R u57 Z2499 57)⟩,⟨Z3277,(R (R Z7688 u34 34) u98 98),Z3277,Z3277⟩⟩⟩,⟨⟨⟨Z182,Z3589,Z182,Z182⟩,⟨Z1028,(R (R Z4742 u8 8) u72 72),Z1028,Z1028⟩,⟨(R (R Z1865 u98 98) u108 108),Z5431,(R (R Z1865 u98 98) u108 108),(R (R Z1865 u98 98) u108 108)⟩,⟨(R u56 Z2764 56),(R (R Z7333 u34 34) u98 98),(R u56 Z2764 56),(R u56 Z2764 56)⟩⟩,⟨⟨Z560,Z3866,Z560,Z560⟩,⟨Z1212,(R (R Z4826 u8 8) u72 72),Z1212,Z1212⟩,⟨(R u44 Z2229 44),Z6745,(R u44 Z2229 44),(R u44 Z2229 44)⟩,⟨(R u121 Z2942 121),(R (R Z7451 u34 34) u98 98),(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨(R Z718 u74 74),Z4120,(R Z718 u74 74),(R Z718 u74 74)⟩,⟨Z1483,Z4946,Z1483,Z1483⟩,⟨Z2415,(R (R Z6891 u34 34) u98 98),Z2415,Z2415⟩,⟨Z3194,(R (R (R (R Z7592 u21 21) u34 34) u85 85) u98 98),Z3194,Z3194⟩⟩,⟨⟨(R u65 Z859 65),Z4444,(R u65 Z859 65),(R u65 Z859 65)⟩,⟨(R u27 Z1571 27),Z5102,(R u27 Z1571 27),(R u27 Z1571 27)⟩,⟨Z2578,Z7011,Z2578,Z2578⟩,⟨Z3306,(R (R Z7739 u34 34) u98 98),Z3306,Z3306⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3378,(R (R Z7766 u34 34) u98 98),(R u65 Z24 65)⟩,⟨Z925,Z4546,Z925,Z925⟩,⟨Z1629,Z5159,Z1629,Z1629⟩,⟨Z2632,Z7083,Z2632,Z2632⟩⟩,⟨⟨Z290,Z3670,Z290,Z290⟩,⟨Z1111,(R (R Z4765 u8 8) u72 72),Z1111,Z1111⟩,⟨(R u37 Z1961 37),(R Z5610 u36 36),(R u37 Z1961 37),(R u37 Z1961 37)⟩,⟨(R u56 Z2815 56),Z7371,(R u56 Z2815 56),(R u56 Z2815 56)⟩⟩,⟨⟨Z647,(R (R Z3986 u8 8) u72 72),Z647,Z647⟩,⟨Z1351,(R (R Z4857 u8 8) u72 72),Z1351,Z1351⟩,⟨(R u101 Z2316 101),Z6800,(R u101 Z2316 101),(R u101 Z2316 101)⟩,⟨(R u121 Z2982 121),(R (R Z7498 u21 21) u85 85),(R u121 Z2982 121),(R u121 Z2982 121)⟩⟩,⟨⟨Z759,Z4168,Z759,Z759⟩,⟨Z1513,Z5003,Z1513,Z1513⟩,⟨Z2444,Z6942,Z2444,Z2444⟩,⟨(R Z3234 u59 59),(R (R Z7625 u21 21) u85 85),(R Z3234 u59 59),(R Z3234 u59 59)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3463,Z7814,(R u1 Z41 1)⟩,⟨(R u91 Z967 91),Z4662,(R u91 Z967 91),(R u91 Z967 91)⟩,⟨Z1652,Z5282,Z1652,Z1652⟩,⟨Z2662,(R (R Z7129 u34 34) u98 98),Z2662,Z2662⟩⟩,⟨⟨(R Z352 u103 103),Z3753,(R Z352 u103 103),(R Z352 u103 103)⟩,⟨(R Z1143 u85 85),(R (R Z4784 u8 8) u72 72),(R Z1143 u85 85),(R Z1143 u85 85)⟩,⟨(R u121 Z2096 121),Z5744,(R u121 Z2096 121),(R u121 Z2096 121)⟩,⟨(R u56 Z2865 56),(R (R Z7412 u21 21) u85 85),(R u56 Z2865 56),(R u56 Z2865 56)⟩⟩,⟨⟨Z674,(R (R Z4018 u8 8) u72 72),Z674,Z674⟩,⟨(R (R u91 (R Z1393 u89 89) 91) u123 123),(R (R Z4882 u8 8) u72 72),(R (R u91 (R Z1393 u89 89) 91) u123 123),(R (R u91 (R Z1393 u89 89) 91) u123 123)⟩,⟨Z2358,Z6830,Z2358,Z2358⟩,⟨(R u57 Z3118 57),(R (R Z7528 u34 34) u98 98),(R u57 Z3118 57),(R u57 Z3118 57)⟩⟩,⟨⟨Z781,Z4264,Z781,Z781⟩,⟨Z1533,Z5036,Z1533,Z1533⟩,⟨Z2471,(R (R Z6968 u21 21) u85 85),Z2471,Z2471⟩,⟨Z3265,Z7661,Z3265,Z3265⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3542,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1011,Z4728,Z1011,Z1011⟩,⟨(R Z1788 u36 36),Z5382,(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨(R Z2699 u120 120),Z7304,(R Z2699 u120 120),(R Z2699 u120 120)⟩⟩,⟨⟨(R u27 Z518 27),Z3828,(R u27 Z518 27),(R u27 Z518 27)⟩,⟨(R Z1196 u85 85),(R (R Z4802 u8 8) u72 72),(R Z1196 u85 85),(R Z1196 u85 85)⟩,⟨(R u44 Z2179 44),Z5805,(R u44 Z2179 44),(R u44 Z2179 44)⟩,⟨(R u56 Z2881 56),Z7435,(R u56 Z2881 56),(R u56 Z2881 56)⟩⟩,⟨⟨(R u10 Z690 10),Z4054,(R u10 Z690 10),(R u10 Z690 10)⟩,⟨(R u91 Z1425 91),Z4913,(R u91 Z1425 91),(R u91 Z1425 91)⟩,⟨Z2389,Z6871,Z2389,Z2389⟩,⟨Z3175,(R (R (R (R Z7578 u21 21) u34 34) u85 85) u98 98),Z3175,Z3175⟩⟩,⟨⟨Z810,Z4360,Z810,Z810⟩,⟨Z1549,(R Z5078 u36 36),Z1549,Z1549⟩,⟨(R u121 Z2525 121),(R (R Z6996 u34 34) u98 98),(R u121 Z2525 121),(R u121 Z2525 121)⟩,⟨(R u56 Z3281 56),(R (R Z7694 u34 34) u98 98),(R u56 Z3281 56),(R u56 Z3281 56)⟩⟩⟩,⟨⟨⟨(R Z189 u72 72),Z3603,(R Z189 u72 72),(R Z189 u72 72)⟩,⟨Z1032,(R (R Z4746 u8 8) u72 72),Z1032,Z1032⟩,⟨(R Z1869 u108 108),Z5452,(R Z1869 u108 108),(R Z1869 u108 108)⟩,⟨(R Z2778 u38 38),Z7339,(R Z2778 u38 38),(R Z2778 u38 38)⟩⟩,⟨⟨(R u44 (R u10 Z580 10) 44),Z3875,(R u44 (R u10 Z580 10) 44),(R u44 (R u10 Z580 10) 44)⟩,⟨(R Z1222 u8 8),(R (R Z4832 u8 8) u72 72),(R Z1222 u8 8),(R Z1222 u8 8)⟩,⟨(R u44 Z2236 44),(R (R Z6769 u34 34) u98 98),(R u44 Z2236 44),(R u44 Z2236 44)⟩,⟨(R u57 Z2948 57),Z7475,(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨(R Z722 u74 74),Z4128,(R Z722 u74 74),(R Z722 u74 74)⟩,⟨(R Z1496 u89 89),Z4959,(R Z1496 u89 89),(R Z1496 u89 89)⟩,⟨Z2424,Z6921,Z2424,Z2424⟩,⟨Z3198,(R (R (R (R Z7596 u21 21) u34 34) u85 85) u98 98),Z3198,Z3198⟩⟩,⟨⟨Z883,Z4464,Z883,Z883⟩,⟨(R u91 Z1585 91),(R Z5117 u36 36),(R u91 Z1585 91),(R u91 Z1585 91)⟩,⟨(R Z2588 u98 98),Z7022,(R Z2588 u98 98),(R Z2588 u98 98)⟩,⟨(R Z3314 u120 120),(R (R Z7744 u34 34) u98 98),(R Z3314 u120 120),(R Z3314 u120 120)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3341,(R (R Z7755 u34 34) u98 98),(R u1 Z5 1)⟩,⟨Z901,Z4504,Z901,Z901⟩,⟨(R u91 Z1596 91),Z5136,(R u91 Z1596 91),(R u91 Z1596 91)⟩,⟨(R Z2593 u98 98),Z7028,(R Z2593 u98 98),(R Z2593 u98 98)⟩⟩,⟨⟨(R u37 (R u1 Z201 1) 37),Z3619,(R u37 (R u1 Z201 1) 37),(R u37 (R u1 Z201 1) 37)⟩,⟨Z1037,(R (R Z4752 u8 8) u72 72),Z1037,Z1037⟩,⟨(R u37 Z1882 37),Z5535,(R u37 Z1882 37),(R u37 Z1882 37)⟩,⟨(R (R Z2800 u102 102) u120 120),Z7350,(R (R Z2800 u102 102) u120 120),(R (R Z2800 u102 102) u120 120)⟩⟩,⟨⟨(R (R Z613 u74 74) u108 108),Z3881,(R (R Z613 u74 74) u108 108),(R (R Z613 u74 74) u108 108)⟩,⟨(R Z1248 u72 72),(R (R Z4842 u8 8) u72 72),(R Z1248 u72 72),(R Z1248 u72 72)⟩,⟨(R u44 (R Z2248 u36 36) 44),Z6777,(R u44 (R Z2248 u36 36) 44),(R u44 (R Z2248 u36 36) 44)⟩,⟨(R u57 Z2953 57),Z7482,(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨Z732,Z4142,Z732,Z732⟩,⟨Z1502,Z4968,Z1502,Z1502⟩,⟨(R Z2433 u103 103),Z6927,(R Z2433 u103 103),(R Z2433 u103 103)⟩,⟨Z3203,(R (R Z7606 u21 21) u85 85),Z3203,Z3203⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3386,Z7785,(R u65 Z29 65)⟩,⟨Z930,(R Z4584 u36 36),Z930,Z930⟩,⟨Z1640,Z5175,Z1640,Z1640⟩,⟨(R Z2645 u123 123),(R (R Z7096 u21 21) u85 85),(R Z2645 u123 123),(R Z2645 u123 123)⟩⟩,⟨⟨(R Z298 u102 102),Z3696,(R Z298 u102 102),(R Z298 u102 102)⟩,⟨Z1132,(R (R Z4770 u8 8) u72 72),Z1132,Z1132⟩,⟨(R u37 Z1972 37),Z5656,(R u37 Z1972 37),(R u37 Z1972 37)⟩,⟨Z2850,Z7386,Z2850,Z2850⟩⟩,⟨⟨Z656,(R (R Z3996 u8 8) u72 72),Z656,Z656⟩,⟨(R (R Z1358 u74 74) u89 89),(R (R (R Z4863 u8 8) u36 36) u72 72),(R (R Z1358 u74 74) u89 89),(R (R Z1358 u74 74) u89 89)⟩,⟨Z2329,(R (R Z6810 u21 21) u85 85),Z2329,Z2329⟩,⟨Z3089,Z7504,Z3089,Z3089⟩⟩,⟨⟨Z768,Z4184,Z768,Z768⟩,⟨Z1518,(R Z5014 u36 36),Z1518,Z1518⟩,⟨Z2450,Z6953,Z2450,Z2450⟩,⟨Z3246,(R (R Z7631 u21 21) u85 85),Z3246,Z3246⟩⟩⟩,⟨⟨⟨(R (R Z87 u74 74) u98 98),Z3472,Z7839,(R (R Z87 u74 74) u98 98)⟩,⟨(R u91 Z979 91),Z4672,(R u91 Z979 91),(R u91 Z979 91)⟩,⟨Z1657,Z5354,Z1657,Z1657⟩,⟨Z2681,(R (R Z7135 u34 34) u98 98),Z2681,Z2681⟩⟩,⟨⟨(R u65 Z450 65),Z3776,(R u65 Z450 65),(R u65 Z450 65)⟩,⟨Z1148,(R (R (R Z4789 u8 8) u36 36) u72 72),Z1148,Z1148⟩,⟨Z2112,(R Z5761 u36 36),Z2112,Z2112⟩,⟨(R u56 Z2870 56),(R (R Z7419 u21 21) u85 85),(R u56 Z2870 56),(R u56 Z2870 56)⟩⟩,⟨⟨Z679,(R (R Z4028 u8 8) u72 72),Z679,Z679⟩,⟨(R u27 Z1399 27),(R (R Z4891 u8 8) u72 72),(R u27 Z1399 27),(R u27 Z1399 27)⟩,⟨Z2368,(R (R Z6840 u34 34) u98 98),Z2368,Z2368⟩,⟨(R u121 Z3142 121),Z7558,(R u121 Z3142 121),(R u121 Z3142 121)⟩⟩,⟨⟨Z790,Z4296,Z790,Z790⟩,⟨Z1538,Z5056,Z1538,Z1538⟩,⟨(R Z2482 u108 108),Z6976,(R Z2482 u108 108),(R Z2482 u108 108)⟩,⟨Z3270,Z7674,Z3270,Z3270⟩⟩⟩,⟨⟨⟨(R (R Z163 u8 8) u36 36),Z3568,(R (R Z163 u8 8) u36 36),(R (R Z163 u8 8) u36 36)⟩,⟨Z1018,(R (R Z4735 u8 8) u72 72),Z1018,Z1018⟩,⟨(R Z1813 u103 103),Z5390,(R Z1813 u103 103),(R Z1813 u103 103)⟩,⟨(R u101 Z2734 101),(R (R Z7320 u21 21) u85 85),(R u101 Z2734 101),(R u101 Z2734 101)⟩⟩,⟨⟨(R u91 Z546 91),Z3854,(R u91 Z546 91),(R u91 Z546 91)⟩,⟨Z1201,(R (R Z4810 u8 8) u72 72),Z1201,Z1201⟩,⟨(R (R Z2219 u108 108) u123 123),Z6719,(R (R Z2219 u108 108) u123 123),(R (R Z2219 u108 108) u123 123)⟩,⟨(R u57 Z2923 57),Z7442,(R u57 Z2923 57),(R u57 Z2923 57)⟩⟩,⟨⟨Z705,Z4088,Z705,Z705⟩,⟨(R u91 Z1430 91),Z4926,(R u91 Z1430 91),(R u91 Z1430 91)⟩,⟨Z2403,Z6880,Z2403,Z2403⟩,⟨Z3182,(R (R Z7584 u21 21) u85 85),Z3182,Z3182⟩⟩,⟨⟨Z822,Z4388,Z822,Z822⟩,⟨(R u27 Z1554 27),Z5085,(R u27 Z1554 27),(R u27 Z1554 27)⟩,⟨Z2554,Z7003,Z2554,Z2554⟩,⟨Z3293,Z7721,Z3293,Z3293⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3355,(R (R Z7759 u34 34) u98 98),(R u1 Z16 1)⟩,⟨Z914,Z4524,Z914,Z914⟩,⟨Z1606,Z5146,Z1606,Z1606⟩,⟨(R Z2616 u59 59),Z7056,(R Z2616 u59 59),(R Z2616 u59 59)⟩⟩,⟨⟨(R u101 (R u65 Z233 65) 101),Z3645,(R u101 (R u65 Z233 65) 101),(R u101 (R u65 Z233 65) 101)⟩,⟨Z1041,(R (R Z4756 u8 8) u72 72),Z1041,Z1041⟩,⟨(R u101 Z1899 101),(R Z5588 u36 36),(R u101 Z1899 101),(R u101 Z1899 101)⟩,⟨(R (R Z2805 u102 102) u120 120),(R (R Z7356 u34 34) u98 98),(R (R Z2805 u102 102) u120 120),(R (R Z2805 u102 102) u120 120)⟩⟩,⟨⟨(R (R Z617 u74 74) u108 108),Z3886,(R (R Z617 u74 74) u108 108),(R (R Z617 u74 74) u108 108)⟩,⟨(R (R Z1252 u72 72) u120 120),(R (R (R Z4849 u8 8) u36 36) u72 72),(R (R Z1252 u72 72) u120 120),(R (R Z1252 u72 72) u120 120)⟩,⟨(R u37 Z2285 37),Z6790,(R u37 Z2285 37),(R u37 Z2285 37)⟩,⟨(R u121 Z2975 121),(R (R Z7490 u21 21) u85 85),(R u121 Z2975 121),(R u121 Z2975 121)⟩⟩,⟨⟨Z751,(R Z4150 u36 36),Z751,Z751⟩,⟨Z1506,(R Z4981 u36 36),Z1506,Z1506⟩,⟨Z2437,Z6931,Z2437,Z2437⟩,⟨Z3207,(R (R Z7611 u21 21) u85 85),Z3207,Z3207⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3415,Z7796,(R u65 Z33 65)⟩,⟨Z934,Z4596,Z934,Z934⟩,⟨Z1644,Z5180,Z1644,Z1644⟩,⟨Z2649,(R (R Z7102 u21 21) u85 85),Z2649,Z2649⟩⟩,⟨⟨(R Z324 u8 8),Z3742,(R Z324 u8 8),(R Z324 u8 8)⟩,⟨Z1136,(R (R Z4775 u8 8) u72 72),Z1136,Z1136⟩,⟨(R (R (R Z2033 u8 8) u36 36) u38 38),Z5691,(R (R (R Z2033 u8 8) u36 36) u38 38),(R (R (R Z2033 u8 8) u36 36) u38 38)⟩,⟨(R (R Z2857 u103 103) u120 120),Z7391,(R (R Z2857 u103 103) u120 120),(R (R Z2857 u103 103) u120 120)⟩⟩,⟨⟨Z666,(R (R Z4004 u8 8) u72 72),Z666,Z666⟩,⟨(R (R u27 (R Z1377 u25 25) 27) u59 59),(R (R Z4868 u8 8) u72 72),(R (R u27 (R Z1377 u25 25) 27) u59 59),(R (R u27 (R Z1377 u25 25) 27) u59 59)⟩,⟨Z2348,(R (R Z6816 u21 21) u85 85),Z2348,Z2348⟩,⟨(R Z3100 u123 123),Z7510,(R Z3100 u123 123),(R Z3100 u123 123)⟩⟩,⟨⟨Z773,Z4210,Z773,Z773⟩,⟨Z1526,Z5022,Z1526,Z1526⟩,⟨(R u44 Z2454 44),(R (R Z6960 u21 21) u85 85),(R u44 Z2454 44),(R u44 Z2454 44)⟩,⟨Z3257,(R (R Z7644 u34 34) u98 98),Z3257,Z3257⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3508,Z7850,(R u1 Z101 1)⟩,⟨Z989,Z4692,Z989,Z989⟩,⟨(R u37 (R u1 Z1678 1) 37),(R Z5373 u36 36),(R u37 (R u1 Z1678 1) 37),(R u37 (R u1 Z1678 1) 37)⟩,⟨Z2688,Z7148,Z2688,Z2688⟩⟩,⟨⟨(R u10 Z475 10),Z3784,(R u10 Z475 10),(R u10 Z475 10)⟩,⟨Z1181,(R (R Z4794 u8 8) u72 72),Z1181,Z1181⟩,⟨(R (R (R Z2165 u74 74) u98 98) u108 108),(R Z5774 u36 36),(R (R (R Z2165 u74 74) u98 98) u108 108),(R (R (R Z2165 u74 74) u98 98) u108 108)⟩,⟨(R u56 Z2874 56),(R (R Z7424 u34 34) u98 98),(R u56 Z2874 56),(R u56 Z2874 56)⟩⟩,⟨⟨(R u10 Z683 10),(R (R Z4040 u8 8) u72 72),(R u10 Z683 10),(R u10 Z683 10)⟩,⟨(R u27 Z1403 27),(R (R Z4903 u8 8) u72 72),(R u27 Z1403 27),(R u27 Z1403 27)⟩,⟨(R Z2377 u102 102),(R (R Z6845 u34 34) u98 98),(R Z2377 u102 102),(R Z2377 u102 102)⟩,⟨(R u121 Z3150 121),(R (R (R (R Z7568 u21 21) u34 34) u85 85) u98 98),(R u121 Z3150 121),(R u121 Z3150 121)⟩⟩,⟨⟨(R Z801 u8 8),Z4320,(R Z801 u8 8),(R Z801 u8 8)⟩,⟨Z1542,Z5066,Z1542,Z1542⟩,⟨(R Z2486 u108 108),Z6980,(R Z2486 u108 108),(R Z2486 u108 108)⟩,⟨Z3274,Z7680,Z3274,Z3274⟩⟩⟩,⟨⟨⟨Z175,Z3577,Z175,Z175⟩,⟨Z1025,(R (R Z4739 u8 8) u72 72),Z1025,Z1025⟩,⟨Z1851,Z5403,Z1851,Z1851⟩,⟨Z2753,(R (R Z7328 u21 21) u85 85),Z2753,Z2753⟩⟩,⟨⟨(R u91 Z555 91),Z3861,(R u91 Z555 91),(R u91 Z555 91)⟩,⟨Z1206,(R (R (R Z4816 u8 8) u36 36) u72 72),Z1206,Z1206⟩,⟨(R u44 Z2224 44),Z6736,(R u44 Z2224 44),(R u44 Z2224 44)⟩,⟨(R u121 Z2933 121),(R (R Z7448 u34 34) u98 98),(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨Z712,Z4104,Z712,Z712⟩,⟨(R Z1470 u25 25),Z4935,(R Z1470 u25 25),(R Z1470 u25 25)⟩,⟨Z2411,Z6886,Z2411,Z2411⟩,⟨Z3188,(R (R (R (R Z7588 u21 21) u34 34) u85 85) u98 98),Z3188,Z3188⟩⟩,⟨⟨(R Z827 u72 72),Z4420,(R Z827 u72 72),(R Z827 u72 72)⟩,⟨(R u27 Z1565 27),(R Z5092 u36 36),(R u27 Z1565 27),(R u27 Z1565 27)⟩,⟨Z2568,Z7007,Z2568,Z2568⟩,⟨Z3300,(R (R Z7736 u34 34) u98 98),Z3300,Z3300⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3373,(R (R Z7763 u34 34) u98 98),(R u65 Z21 65)⟩,⟨Z921,Z4536,Z921,Z921⟩,⟨Z1622,(R Z5155 u36 36),Z1622,Z1622⟩,⟨Z2626,Z7071,Z2626,Z2626⟩⟩,⟨⟨(R (R Z270 u8 8) u38 38),Z3663,(R (R Z270 u8 8) u38 38),(R (R Z270 u8 8) u38 38)⟩,⟨Z1108,(R (R Z4760 u8 8) u72 72),Z1108,Z1108⟩,⟨(R (R (R u101 Z1904 101) u102 102) u103 103),Z5601,(R (R (R u101 Z1904 101) u102 102) u103 103),(R (R (R u101 Z1904 101) u102 102) u103 103)⟩,⟨(R u56 Z2810 56),(R (R Z7360 u34 34) u98 98),(R u56 Z2810 56),(R u56 Z2810 56)⟩⟩,⟨⟨Z640,(R (R Z3980 u8 8) u72 72),Z640,Z640⟩,⟨(R Z1329 u25 25),(R (R Z4853 u8 8) u72 72),(R Z1329 u25 25),(R Z1329 u25 25)⟩,⟨(R u101 Z2310 101),Z6795,(R u101 Z2310 101),(R u101 Z2310 101)⟩,⟨(R u121 Z2979 121),(R (R Z7495 u21 21) u85 85),(R u121 Z2979 121),(R u121 Z2979 121)⟩⟩,⟨⟨Z755,Z4160,Z755,Z755⟩,⟨Z1510,Z4990,Z1510,Z1510⟩,⟨(R u44 Z2441 44),Z6937,(R u44 Z2441 44),(R u44 Z2441 44)⟩,⟨Z3211,(R (R Z7621 u21 21) u85 85),Z3211,Z3211⟩⟩⟩,⟨⟨⟨(R u10 (R u1 Z37 1) 10),Z3443,Z7810,(R u10 (R u1 Z37 1) 10)⟩,⟨(R u27 Z945 27),Z4620,(R u27 Z945 27),(R u27 Z945 27)⟩,⟨Z1649,Z5201,Z1649,Z1649⟩,⟨Z2656,Z7113,Z2656,Z2656⟩⟩,⟨⟨(R (R Z348 u72 72) u103 103),Z3749,(R (R Z348 u72 72) u103 103),(R (R Z348 u72 72) u103 103)⟩,⟨Z1140,(R (R Z4781 u8 8) u72 72),Z1140,Z1140⟩,⟨(R (R (R (R Z2061 u72 72) u102 102) u103 103) u120 120),Z5725,(R (R (R (R Z2061 u72 72) u102 102) u103 103) u120 120),(R (R (R (R Z2061 u72 72) u102 102) u103 103) u120 120)⟩,⟨(R u56 Z2862 56),Z7400,(R u56 Z2862 56),(R u56 Z2862 56)⟩⟩,⟨⟨Z671,(R (R (R Z4012 u8 8) u36 36) u72 72),Z671,Z671⟩,⟨(R u91 Z1387 91),(R (R Z4874 u8 8) u72 72),(R u91 Z1387 91),(R u91 Z1387 91)⟩,⟨(R Z2354 u38 38),Z6824,(R Z2354 u38 38),(R Z2354 u38 38)⟩,⟨Z3105,(R (R Z7523 u34 34) u98 98),Z3105,Z3105⟩⟩,⟨⟨Z777,Z4246,Z777,Z777⟩,⟨Z1530,Z5029,Z1530,Z1530⟩,⟨Z2465,(R (R Z6965 u21 21) u85 85),Z2465,Z2465⟩,⟨(R Z3262 u123 123),(R (R Z7649 u34 34) u98 98),(R Z3262 u123 123),(R Z3262 u123 123)⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3536,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1003,Z4722,Z1003,Z1003⟩,⟨Z1765,(R Z5379 u36 36),Z1765,Z1765⟩,⟨(R Z2695 u120 120),(R (R Z7297 u34 34) u98 98),(R Z2695 u120 120),(R Z2695 u120 120)⟩⟩,⟨⟨(R u10 Z482 10),Z3811,(R u10 Z482 10),(R u10 Z482 10)⟩,⟨Z1193,(R (R Z4799 u8 8) u72 72),Z1193,Z1193⟩,⟨(R (R (R Z2169 u74 74) u98 98) u108 108),Z5793,(R (R (R Z2169 u74 74) u98 98) u108 108),(R (R (R Z2169 u74 74) u98 98) u108 108)⟩,⟨(R u56 Z2878 56),Z7430,(R u56 Z2878 56),(R u56 Z2878 56)⟩⟩,⟨⟨Z687,(R (R Z4048 u8 8) u72 72),Z687,Z687⟩,⟨(R u91 Z1422 91),Z4910,(R u91 Z1422 91),(R u91 Z1422 91)⟩,⟨Z2382,Z6861,Z2382,Z2382⟩,⟨Z3172,(R (R Z7574 u21 21) u85 85),Z3172,Z3172⟩⟩,⟨⟨Z806,Z4344,Z806,Z806⟩,⟨Z1546,Z5074,Z1546,Z1546⟩,⟨(R u121 Z2516 121),Z6990,(R u121 Z2516 121),(R u121 Z2516 121)⟩,⟨(R u56 Z3278 56),(R (R Z7691 u34 34) u98 98),(R u56 Z3278 56),(R u56 Z3278 56)⟩⟩⟩,⟨⟨⟨Z183,Z3591,Z183,Z183⟩,⟨Z1029,(R (R Z4743 u8 8) u72 72),Z1029,Z1029⟩,⟨(R (R Z1866 u98 98) u108 108),Z5432,(R (R Z1866 u98 98) u108 108),(R (R Z1866 u98 98) u108 108)⟩,⟨(R u56 Z2766 56),Z7335,(R u56 Z2766 56),(R u56 Z2766 56)⟩⟩,⟨⟨Z565,Z3868,Z565,Z565⟩,⟨(R u56 Z1214 56),(R (R Z4827 u8 8) u72 72),(R u56 Z1214 56),(R u56 Z1214 56)⟩,⟨(R u44 Z2230 44),(R (R Z6766 u21 21) u85 85),(R u44 Z2230 44),(R u44 Z2230 44)⟩,⟨(R (R u121 (R Z2945 u89 89) 121) u123 123),(R (R Z7452 u34 34) u98 98),(R (R u121 (R Z2945 u89 89) 121) u123 123),(R (R u121 (R Z2945 u89 89) 121) u123 123)⟩⟩,⟨⟨(R Z719 u74 74),Z4122,(R Z719 u74 74),(R Z719 u74 74)⟩,⟨Z1489,Z4947,Z1489,Z1489⟩,⟨Z2418,Z6917,Z2418,Z2418⟩,⟨Z3195,(R (R (R (R Z7593 u21 21) u34 34) u85 85) u98 98),Z3195,Z3195⟩⟩,⟨⟨(R u65 Z866 65),Z4448,(R u65 Z866 65),(R u65 Z866 65)⟩,⟨(R u27 Z1572 27),Z5104,(R u27 Z1572 27),(R u27 Z1572 27)⟩,⟨Z2580,Z7012,Z2580,Z2580⟩,⟨Z3309,(R (R Z7740 u34 34) u98 98),Z3309,Z3309⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3380,(R (R Z7767 u34 34) u98 98),(R u65 Z25 65)⟩,⟨Z926,Z4548,Z926,Z926⟩,⟨Z1630,Z5162,Z1630,Z1630⟩,⟨Z2639,(R (R Z7085 u34 34) u98 98),Z2639,Z2639⟩⟩,⟨⟨(R Z294 u72 72),Z3689,(R Z294 u72 72),(R Z294 u72 72)⟩,⟨Z1112,(R (R Z4766 u8 8) u72 72),Z1112,Z1112⟩,⟨(R u37 Z1962 37),(R Z5615 u36 36),(R u37 Z1962 37),(R u37 Z1962 37)⟩,⟨Z2824,Z7373,Z2824,Z2824⟩⟩,⟨⟨Z648,(R (R Z3988 u8 8) u72 72),Z648,Z648⟩,⟨(R (R Z1354 u74 74) u89 89),(R (R Z4858 u8 8) u72 72),(R (R Z1354 u74 74) u89 89),(R (R Z1354 u74 74) u89 89)⟩,⟨(R u101 Z2317 101),Z6801,(R u101 Z2317 101),(R u101 Z2317 101)⟩,⟨Z2998,(R (R Z7499 u21 21) u85 85),Z2998,Z2998⟩⟩,⟨⟨Z760,Z4172,Z760,Z760⟩,⟨Z1514,Z5005,Z1514,Z1514⟩,⟨(R u44 Z2446 44),Z6943,(R u44 Z2446 44),(R u44 Z2446 44)⟩,⟨Z3239,(R (R Z7626 u21 21) u85 85),Z3239,Z3239⟩⟩⟩,⟨⟨⟨(R u10 (R u1 Z43 1) 10),Z3465,Z7817,(R u10 (R u1 Z43 1) 10)⟩,⟨(R u91 Z970 91),Z4664,(R u91 Z970 91),(R u91 Z970 91)⟩,⟨Z1653,Z5292,Z1653,Z1653⟩,⟨(R u56 Z2665 56),(R (R Z7131 u34 34) u98 98),(R u56 Z2665 56),(R u56 Z2665 56)⟩⟩,⟨⟨Z406,Z3754,Z406,Z406⟩,⟨(R Z1144 u85 85),(R (R Z4785 u8 8) u72 72),(R Z1144 u85 85),(R Z1144 u85 85)⟩,⟨(R u121 Z2100 121),Z5750,(R u121 Z2100 121),(R u121 Z2100 121)⟩,⟨(R u56 Z2866 56),(R (R (R (R Z7413 u21 21) u34 34) u85 85) u98 98),(R u56 Z2866 56),(R u56 Z2866 56)⟩⟩,⟨⟨Z675,(R (R Z4020 u8 8) u72 72),Z675,Z675⟩,⟨Z1394,(R (R Z4886 u8 8) u72 72),Z1394,Z1394⟩,⟨Z2359,Z6833,Z2359,Z2359⟩,⟨(R u121 Z3132 121),(R (R Z7529 u34 34) u98 98),(R u121 Z3132 121),(R u121 Z3132 121)⟩⟩,⟨⟨Z783,Z4272,Z783,Z783⟩,⟨Z1534,Z5039,Z1534,Z1534⟩,⟨Z2475,(R (R Z6969 u21 21) u85 85),Z2475,Z2475⟩,⟨(R u56 Z3266 56),Z7662,(R u56 Z3266 56),(R u56 Z3266 56)⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3546,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z1012,Z4730,Z1012,Z1012⟩,⟨Z1799,Z5383,Z1799,Z1799⟩,⟨Z2700,(R (R Z7307 u21 21) u85 85),Z2700,Z2700⟩⟩,⟨⟨(R u27 Z522 27),Z3829,(R u27 Z522 27),(R u27 Z522 27)⟩,⟨(R Z1197 u85 85),(R (R (R Z4803 u8 8) u36 36) u72 72),(R Z1197 u85 85),(R Z1197 u85 85)⟩,⟨Z2207,Z5816,Z2207,Z2207⟩,⟨(R u56 Z2884 56),Z7438,(R u56 Z2884 56),(R u56 Z2884 56)⟩⟩,⟨⟨Z691,Z4060,Z691,Z691⟩,⟨(R u91 Z1426 91),Z4914,(R u91 Z1426 91),(R u91 Z1426 91)⟩,⟨Z2392,Z6872,Z2392,Z2392⟩,⟨Z3178,(R (R Z7579 u21 21) u85 85),Z3178,Z3178⟩⟩,⟨⟨Z813,Z4364,Z813,Z813⟩,⟨Z1550,Z5079,Z1550,Z1550⟩,⟨(R u121 Z2529 121),(R (R Z6997 u34 34) u98 98),(R u121 Z2529 121),(R u121 Z2529 121)⟩,⟨(R u56 Z3282 56),(R (R Z7695 u34 34) u98 98),(R u56 Z3282 56),(R u56 Z3282 56)⟩⟩⟩,⟨⟨⟨(R Z190 u72 72),Z3613,(R Z190 u72 72),(R Z190 u72 72)⟩,⟨Z1033,(R (R Z4748 u8 8) u72 72),Z1033,Z1033⟩,⟨(R (R Z1870 u98 98) u108 108),Z5462,(R (R Z1870 u98 98) u108 108),(R (R Z1870 u98 98) u108 108)⟩,⟨Z2784,Z7340,Z2784,Z2784⟩⟩,⟨⟨(R u44 Z583 44),Z3876,(R u44 Z583 44),(R u44 Z583 44)⟩,⟨Z1228,(R (R Z4836 u8 8) u72 72),Z1228,Z1228⟩,⟨(R u44 Z2239 44),Z6773,(R u44 Z2239 44),(R u44 Z2239 44)⟩,⟨(R u57 Z2949 57),Z7476,(R u57 Z2949 57),(R u57 Z2949 57)⟩⟩,⟨⟨(R Z723 u74 74),Z4130,(R Z723 u74 74),(R Z723 u74 74)⟩,⟨(R (R Z1498 u85 85) u89 89),Z4960,(R (R Z1498 u85 85) u89 89),(R (R Z1498 u85 85) u89 89)⟩,⟨Z2427,(R (R Z6922 u34 34) u98 98),Z2427,Z2427⟩,⟨Z3199,(R (R Z7601 u21 21) u85 85),Z3199,Z3199⟩⟩,⟨⟨Z888,Z4468,Z888,Z888⟩,⟨(R u91 Z1586 91),Z5125,(R u91 Z1586 91),(R u91 Z1586 91)⟩,⟨Z2589,Z7023,Z2589,Z2589⟩,⟨(R Z3315 u120 120),(R (R Z7745 u34 34) u98 98),(R Z3315 u120 120),(R Z3315 u120 120)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3351,(R (R Z7756 u34 34) u98 98),(R u1 Z9 1)⟩,⟨Z906,Z4512,Z906,Z906⟩,⟨(R u91 Z1597 91),(R Z5138 u36 36),(R u91 Z1597 91),(R u91 Z1597 91)⟩,⟨Z2594,Z7029,Z2594,Z2594⟩⟩,⟨⟨(R u37 (R u1 Z207 1) 37),Z3620,(R u37 (R u1 Z207 1) 37),(R u37 (R u1 Z207 1) 37)⟩,⟨Z1038,(R (R Z4753 u8 8) u72 72),Z1038,Z1038⟩,⟨(R u37 Z1885 37),Z5552,(R u37 Z1885 37),(R u37 Z1885 37)⟩,⟨(R (R Z2802 u102 102) u120 120),Z7351,(R (R Z2802 u102 102) u120 120),(R (R Z2802 u102 102) u120 120)⟩⟩,⟨⟨(R (R Z614 u74 74) u108 108),Z3882,(R (R Z614 u74 74) u108 108),(R (R Z614 u74 74) u108 108)⟩,⟨(R Z1249 u120 120),(R (R Z4843 u8 8) u72 72),(R Z1249 u120 120),(R Z1249 u120 120)⟩,⟨(R u44 (R Z2249 u36 36) 44),Z6782,(R u44 (R Z2249 u36 36) 44),(R u44 (R Z2249 u36 36) 44)⟩,⟨(R u57 Z2955 57),Z7485,(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩,⟨⟨Z733,Z4144,Z733,Z733⟩,⟨Z1503,(R Z4969 u36 36),Z1503,Z1503⟩,⟨(R Z2434 u103 103),Z6928,(R Z2434 u103 103),(R Z2434 u103 103)⟩,⟨Z3204,(R (R Z7607 u21 21) u85 85),Z3204,Z3204⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3390,Z7790,(R u65 Z30 65)⟩,⟨Z931,Z4592,Z931,Z931⟩,⟨Z1641,Z5176,Z1641,Z1641⟩,⟨(R Z2646 u123 123),(R (R (R (R Z7097 u21 21) u34 34) u85 85) u98 98),(R Z2646 u123 123),(R Z2646 u123 123)⟩⟩,⟨⟨Z300,Z3726,Z300,Z300⟩,⟨Z1133,(R (R Z4771 u8 8) u72 72),Z1133,Z1133⟩,⟨(R u37 Z1973 37),Z5661,(R u37 Z1973 37),(R u37 Z1973 37)⟩,⟨(R (R Z2853 u103 103) u120 120),Z7387,(R (R Z2853 u103 103) u120 120),(R (R Z2853 u103 103) u120 120)⟩⟩,⟨⟨Z657,(R (R Z3998 u8 8) u72 72),Z657,Z657⟩,⟨(R u27 Z1363 27),(R (R (R Z4865 u8 8) u36 36) u72 72),(R u27 Z1363 27),(R u27 Z1363 27)⟩,⟨Z2341,(R (R Z6812 u21 21) u85 85),Z2341,Z2341⟩,⟨Z3093,Z7506,Z3093,Z3093⟩⟩,⟨⟨Z770,Z4188,Z770,Z770⟩,⟨Z1519,(R Z5018 u36 36),Z1519,Z1519⟩,⟨Z2451,Z6956,Z2451,Z2451⟩,⟨Z3247,(R (R Z7633 u34 34) u98 98),Z3247,Z3247⟩⟩⟩,⟨⟨⟨Z88,Z3475,Z7843,Z88⟩,⟨(R u91 Z980 91),Z4676,(R u91 Z980 91),(R u91 Z980 91)⟩,⟨Z1658,(R Z5363 u36 36),Z1658,Z1658⟩,⟨Z2682,(R (R Z7136 u34 34) u98 98),Z2682,Z2682⟩⟩,⟨⟨(R (R Z455 u74 74) u89 89),Z3778,(R (R Z455 u74 74) u89 89),(R (R Z455 u74 74) u89 89)⟩,⟨Z1158,(R (R Z4790 u8 8) u72 72),Z1158,Z1158⟩,⟨Z2117,(R Z5765 u36 36),Z2117,Z2117⟩,⟨(R u56 Z2871 56),(R (R Z7420 u21 21) u85 85),(R u56 Z2871 56),(R u56 Z2871 56)⟩⟩,⟨⟨Z680,(R (R Z4030 u8 8) u72 72),Z680,Z680⟩,⟨(R u27 Z1400 27),(R (R Z4895 u8 8) u72 72),(R u27 Z1400 27),(R u27 Z1400 27)⟩,⟨Z2371,(R (R Z6842 u34 34) u98 98),Z2371,Z2371⟩,⟨(R u121 Z3143 121),Z7559,(R u121 Z3143 121),(R u121 Z3143 121)⟩⟩,⟨⟨Z796,Z4304,Z796,Z796⟩,⟨Z1539,Z5062,Z1539,Z1539⟩,⟨(R Z2483 u108 108),Z6977,(R Z2483 u108 108),(R Z2483 u108 108)⟩,⟨Z3271,Z7675,Z3271,Z3271⟩⟩⟩,⟨⟨⟨(R (R Z164 u8 8) u36 36),Z3570,(R (R Z164 u8 8) u36 36),(R (R Z164 u8 8) u36 36)⟩,⟨Z1019,(R (R Z4736 u8 8) u72 72),Z1019,Z1019⟩,⟨(R Z1814 u103 103),Z5394,(R Z1814 u103 103),(R Z1814 u103 103)⟩,⟨(R u101 Z2738 101),(R (R (R (R Z7322 u21 21) u34 34) u85 85) u98 98),(R u101 Z2738 101),(R u101 Z2738 101)⟩⟩,⟨⟨(R u91 Z548 91),Z3858,(R u91 Z548 91),(R u91 Z548 91)⟩,⟨Z1202,(R (R Z4811 u8 8) u72 72),Z1202,Z1202⟩,⟨(R (R Z2220 u108 108) u123 123),Z6720,(R (R Z2220 u108 108) u123 123),(R (R Z2220 u108 108) u123 123)⟩,⟨(R (R u57 (R Z2929 u25 25) 57) u59 59),(R (R Z7444 u34 34) u98 98),(R (R u57 (R Z2929 u25 25) 57) u59 59),(R (R u57 (R Z2929 u25 25) 57) u59 59)⟩⟩,⟨⟨Z706,Z4092,Z706,Z706⟩,⟨Z1446,Z4928,Z1446,Z1446⟩,⟨Z2404,Z6881,Z2404,Z2404⟩,⟨Z3184,(R (R Z7585 u21 21) u85 85),Z3184,Z3184⟩⟩,⟨⟨(R Z824 u72 72),Z4404,(R Z824 u72 72),(R Z824 u72 72)⟩,⟨(R u27 Z1558 27),Z5089,(R u27 Z1558 27),(R u27 Z1558 27)⟩,⟨Z2563,Z7004,Z2563,Z2563⟩,⟨Z3294,Z7728,Z3294,Z3294⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3357,(R (R Z7760 u34 34) u98 98),(R u1 Z18 1)⟩,⟨Z916,Z4526,Z916,Z916⟩,⟨Z1614,(R Z5148 u36 36),Z1614,Z1614⟩,⟨(R Z2619 u59 59),Z7057,(R Z2619 u59 59),(R Z2619 u59 59)⟩⟩,⟨⟨(R u101 (R u65 Z238 65) 101),Z3647,(R u101 (R u65 Z238 65) 101),(R u101 (R u65 Z238 65) 101)⟩,⟨Z1095,(R (R Z4757 u8 8) u72 72),Z1095,Z1095⟩,⟨(R u101 Z1901 101),Z5591,(R u101 Z1901 101),(R u101 Z1901 101)⟩,⟨Z2806,(R (R Z7357 u34 34) u98 98),Z2806,Z2806⟩⟩,⟨⟨Z618,(R (R Z3974 u8 8) u72 72),Z618,Z618⟩,⟨(R (R Z1253 u72 72) u120 120),(R (R Z4850 u8 8) u72 72),(R (R Z1253 u72 72) u120 120),(R (R Z1253 u72 72) u120 120)⟩,⟨(R u37 Z2291 37),Z6792,(R u37 Z2291 37),(R u37 Z2291 37)⟩,⟨(R u121 Z2976 121),(R (R (R (R Z7491 u21 21) u34 34) u85 85) u98 98),(R u121 Z2976 121),(R u121 Z2976 121)⟩⟩,⟨⟨Z752,Z4154,Z752,Z752⟩,⟨Z1507,Z4984,Z1507,Z1507⟩,⟨Z2438,(R (R Z6933 u21 21) u85 85),Z2438,Z2438⟩,⟨Z3208,(R (R Z7618 u21 21) u85 85),Z3208,Z3208⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3417,Z7803,(R u65 Z34 65)⟩,⟨Z935,Z4612,Z935,Z935⟩,⟨Z1646,Z5184,Z1646,Z1646⟩,⟨Z2651,(R (R Z7103 u21 21) u85 85),Z2651,Z2651⟩⟩,⟨⟨Z326,Z3743,Z326,Z326⟩,⟨Z1137,(R (R Z4776 u8 8) u72 72),Z1137,Z1137⟩,⟨(R (R (R Z2058 u102 102) u103 103) u120 120),(R Z5708 u36 36),(R (R (R Z2058 u102 102) u103 103) u120 120),(R (R (R Z2058 u102 102) u103 103) u120 120)⟩,⟨(R Z2858 u103 103),Z7394,(R Z2858 u103 103),(R Z2858 u103 103)⟩⟩,⟨⟨Z668,(R (R Z4006 u8 8) u72 72),Z668,Z668⟩,⟨(R u91 Z1379 91),(R (R Z4869 u8 8) u72 72),(R u91 Z1379 91),(R u91 Z1379 91)⟩,⟨(R Z2350 u38 38),(R (R Z6817 u21 21) u85 85),(R Z2350 u38 38),(R Z2350 u38 38)⟩,⟨(R (R Z3101 u108 108) u123 123),(R (R Z7512 u34 34) u98 98),(R (R Z3101 u108 108) u123 123),(R (R Z3101 u108 108) u123 123)⟩⟩,⟨⟨Z774,(R Z4214 u36 36),Z774,Z774⟩,⟨Z1527,Z5023,Z1527,Z1527⟩,⟨Z2455,(R (R (R (R Z6961 u21 21) u34 34) u85 85) u98 98),Z2455,Z2455⟩,⟨(R Z3258 u123 123),(R (R Z7646 u34 34) u98 98),(R Z3258 u123 123),(R Z3258 u123 123)⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3509,Z7851,(R u65 Z115 65)⟩,⟨Z995,Z4700,Z995,Z995⟩,⟨(R u101 (R u65 Z1698 65) 101),(R Z5375 u36 36),(R u101 (R u65 Z1698 65) 101),(R u101 (R u65 Z1698 65) 101)⟩,⟨Z2689,Z7169,Z2689,Z2689⟩⟩,⟨⟨(R u10 Z478 10),Z3786,(R u10 Z478 10),(R u10 Z478 10)⟩,⟨Z1182,(R (R Z4796 u8 8) u72 72),Z1182,Z1182⟩,⟨(R (R Z2166 u74 74) u108 108),(R Z5776 u36 36),(R (R Z2166 u74 74) u108 108),(R (R Z2166 u74 74) u108 108)⟩,⟨(R u56 Z2875 56),Z7425,(R u56 Z2875 56),(R u56 Z2875 56)⟩⟩,⟨⟨(R u10 Z684 10),(R (R Z4042 u8 8) u72 72),(R u10 Z684 10),(R u10 Z684 10)⟩,⟨(R u27 Z1404 27),Z4904,(R u27 Z1404 27),(R u27 Z1404 27)⟩,⟨(R Z2379 u102 102),(R (R Z6846 u34 34) u98 98),(R Z2379 u102 102),(R Z2379 u102 102)⟩,⟨Z3155,(R (R Z7570 u21 21) u85 85),Z3155,Z3155⟩⟩,⟨⟨(R Z802 u8 8),Z4324,(R Z802 u8 8),(R Z802 u8 8)⟩,⟨Z1543,Z5070,Z1543,Z1543⟩,⟨(R Z2487 u108 108),(R (R Z6982 u34 34) u98 98),(R Z2487 u108 108),(R Z2487 u108 108)⟩,⟨(R u56 Z3275 56),Z7682,(R u56 Z3275 56),(R u56 Z3275 56)⟩⟩⟩,⟨⟨⟨Z176,Z3579,Z176,Z176⟩,⟨Z1026,(R (R Z4740 u8 8) u72 72),Z1026,Z1026⟩,⟨Z1854,Z5405,Z1854,Z1854⟩,⟨(R u56 Z2755 56),(R (R Z7329 u21 21) u85 85),(R u56 Z2755 56),(R u56 Z2755 56)⟩⟩,⟨⟨(R u91 Z557 91),Z3862,(R u91 Z557 91),(R u91 Z557 91)⟩,⟨(R u56 Z1208 56),(R (R Z4817 u8 8) u72 72),(R u56 Z1208 56),(R u56 Z1208 56)⟩,⟨(R u44 Z2226 44),(R (R Z6738 u34 34) u98 98),(R u44 Z2226 44),(R u44 Z2226 44)⟩,⟨(R u121 Z2939 121),(R (R Z7449 u34 34) u98 98),(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨Z713,Z4112,Z713,Z713⟩,⟨Z1476,(R Z4942 u36 36),Z1476,Z1476⟩,⟨Z2412,(R (R Z6888 u21 21) u85 85),Z2412,Z2412⟩,⟨Z3192,(R (R (R (R Z7589 u21 21) u34 34) u85 85) u98 98),Z3192,Z3192⟩⟩,⟨⟨(R Z828 u72 72),Z4424,(R Z828 u72 72),(R Z828 u72 72)⟩,⟨(R u27 Z1566 27),Z5097,(R u27 Z1566 27),(R u27 Z1566 27)⟩,⟨Z2571,Z7008,Z2571,Z2571⟩,⟨Z3302,(R (R Z7737 u34 34) u98 98),Z3302,Z3302⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3375,(R (R Z7764 u34 34) u98 98),(R u65 Z22 65)⟩,⟨Z922,Z4542,Z922,Z922⟩,⟨Z1626,(R Z5156 u36 36),Z1626,Z1626⟩,⟨Z2627,(R (R Z7072 u34 34) u98 98),Z2627,Z2627⟩⟩,⟨⟨(R (R Z271 u8 8) u38 38),Z3665,(R (R Z271 u8 8) u38 38),(R (R Z271 u8 8) u38 38)⟩,⟨Z1109,(R (R Z4761 u8 8) u72 72),Z1109,Z1109⟩,⟨(R u37 Z1959 37),Z5606,(R u37 Z1959 37),(R u37 Z1959 37)⟩,⟨(R u56 Z2811 56),(R (R Z7361 u34 34) u98 98),(R u56 Z2811 56),(R u56 Z2811 56)⟩⟩,⟨⟨Z643,(R (R Z3982 u8 8) u72 72),Z643,Z643⟩,⟨Z1344,(R (R Z4854 u8 8) u72 72),Z1344,Z1344⟩,⟨(R u101 Z2311 101),(R (R Z6796 u34 34) u98 98),(R u101 Z2311 101),(R u101 Z2311 101)⟩,⟨(R u121 Z2980 121),(R (R Z7496 u21 21) u85 85),(R u121 Z2980 121),(R u121 Z2980 121)⟩⟩,⟨⟨Z757,Z4162,Z757,Z757⟩,⟨Z1511,Z5001,Z1511,Z1511⟩,⟨(R u44 Z2442 44),Z6940,(R u44 Z2442 44),(R u44 Z2442 44)⟩,⟨Z3219,(R (R Z7623 u21 21) u85 85),Z3219,Z3219⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3445,Z7811,(R u1 Z38 1)⟩,⟨(R u27 Z954 27),Z4632,(R u27 Z954 27),(R u27 Z954 27)⟩,⟨Z1650,Z5261,Z1650,Z1650⟩,⟨(R u56 Z2658 56),Z7114,(R u56 Z2658 56),(R u56 Z2658 56)⟩⟩,⟨⟨(R (R Z349 u72 72) u103 103),Z3750,(R (R Z349 u72 72) u103 103),(R (R Z349 u72 72) u103 103)⟩,⟨Z1141,(R (R Z4782 u8 8) u72 72),Z1141,Z1141⟩,⟨(R (R (R Z2062 u72 72) u103 103) u120 120),Z5735,(R (R (R Z2062 u72 72) u103 103) u120 120),(R (R (R Z2062 u72 72) u103 103) u120 120)⟩,⟨(R u56 Z2863 56),(R (R Z7401 u34 34) u98 98),(R u56 Z2863 56),(R u56 Z2863 56)⟩⟩,⟨⟨(R u10 Z672 10),(R (R Z4014 u8 8) u72 72),(R u10 Z672 10),(R u10 Z672 10)⟩,⟨(R u91 Z1388 91),(R (R Z4876 u8 8) u72 72),(R u91 Z1388 91),(R u91 Z1388 91)⟩,⟨(R Z2355 u38 38),Z6825,(R Z2355 u38 38),(R Z2355 u38 38)⟩,⟨(R u57 Z3106 57),(R (R Z7525 u34 34) u98 98),(R u57 Z3106 57),(R u57 Z3106 57)⟩⟩,⟨⟨Z778,Z4250,Z778,Z778⟩,⟨Z1531,Z5033,Z1531,Z1531⟩,⟨Z2469,(R (R Z6966 u21 21) u85 85),Z2469,Z2469⟩,⟨(R Z3263 u123 123),(R (R Z7650 u34 34) u98 98),(R Z3263 u123 123),(R Z3263 u123 123)⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3539,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z1005,Z4724,Z1005,Z1005⟩,⟨(R Z1786 u36 36),(R Z5380 u36 36),(R Z1786 u36 36),(R Z1786 u36 36)⟩,⟨(R Z2696 u120 120),Z7301,(R Z2696 u120 120),(R Z2696 u120 120)⟩⟩,⟨⟨(R u10 Z484 10),Z3823,(R u10 Z484 10),(R u10 Z484 10)⟩,⟨Z1194,(R (R Z4800 u8 8) u72 72),Z1194,Z1194⟩,⟨Z2170,Z5796,Z2170,Z2170⟩,⟨(R u56 Z2879 56),Z7431,(R u56 Z2879 56),(R u56 Z2879 56)⟩⟩,⟨⟨(R u10 Z688 10),Z4050,(R u10 Z688 10),(R u10 Z688 10)⟩,⟨(R u91 Z1423 91),(R Z4911 u36 36),(R u91 Z1423 91),(R u91 Z1423 91)⟩,⟨Z2383,Z6862,Z2383,Z2383⟩,⟨Z3173,(R (R Z7575 u21 21) u85 85),Z3173,Z3173⟩⟩,⟨⟨Z807,Z4348,Z807,Z807⟩,⟨Z1547,Z5075,Z1547,Z1547⟩,⟨(R u121 Z2519 121),(R (R Z6992 u34 34) u98 98),(R u121 Z2519 121),(R u121 Z2519 121)⟩,⟨(R u56 Z3279 56),(R (R Z7692 u34 34) u98 98),(R u56 Z3279 56),(R u56 Z3279 56)⟩⟩⟩,⟨⟨⟨Z187,Z3596,Z187,Z187⟩,⟨Z1030,(R (R Z4744 u8 8) u72 72),Z1030,Z1030⟩,⟨(R Z1867 u98 98),Z5441,(R Z1867 u98 98),(R Z1867 u98 98)⟩,⟨(R u56 Z2768 56),Z7337,(R u56 Z2768 56),(R u56 Z2768 56)⟩⟩,⟨⟨(R u10 Z576 10),Z3873,(R u10 Z576 10),(R u10 Z576 10)⟩,⟨(R u56 Z1216 56),(R (R (R Z4828 u8 8) u36 36) u72 72),(R u56 Z1216 56),(R u56 Z1216 56)⟩,⟨(R u44 Z2233 44),Z6767,(R u44 Z2233 44),(R u44 Z2233 44)⟩,⟨Z2946,Z7467,Z2946,Z2946⟩⟩,⟨⟨(R Z720 u74 74),Z4124,(R Z720 u74 74),(R Z720 u74 74)⟩,⟨(R (R Z1494 u85 85) u89 89),Z4949,(R (R Z1494 u85 85) u89 89),(R (R Z1494 u85 85) u89 89)⟩,⟨Z2420,(R (R Z6919 u21 21) u85 85),Z2420,Z2420⟩,⟨Z3196,(R (R (R (R Z7594 u21 21) u34 34) u85 85) u98 98),Z3196,Z3196⟩⟩,⟨⟨(R u65 Z872 65),Z4452,(R u65 Z872 65),(R u65 Z872 65)⟩,⟨(R u91 Z1580 91),Z5115,(R u91 Z1580 91),(R u91 Z1580 91)⟩,⟨Z2582,Z7014,Z2582,Z2582⟩,⟨(R Z3311 u120 120),(R (R Z7742 u34 34) u98 98),(R Z3311 u120 120),(R Z3311 u120 120)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3382,(R (R Z7768 u34 34) u98 98),(R u65 Z26 65)⟩,⟨Z927,Z4550,Z927,Z927⟩,⟨Z1631,Z5163,Z1631,Z1631⟩,⟨(R Z2641 u123 123),Z7090,(R Z2641 u123 123),(R Z2641 u123 123)⟩⟩,⟨⟨(R (R Z295 u72 72) u102 102),Z3690,(R (R Z295 u72 72) u102 102),(R (R Z295 u72 72) u102 102)⟩,⟨Z1113,(R (R Z4767 u8 8) u72 72),Z1113,Z1113⟩,⟨(R u37 Z1969 37),Z5619,(R u37 Z1969 37),(R u37 Z1969 37)⟩,⟨Z2843,Z7375,Z2843,Z2843⟩⟩,⟨⟨Z650,(R (R Z3990 u8 8) u72 72),Z650,Z650⟩,⟨(R Z1355 u89 89),(R (R (R Z4859 u8 8) u36 36) u72 72),(R Z1355 u89 89),(R Z1355 u89 89)⟩,⟨(R u101 Z2320 101),(R (R Z6806 u21 21) u85 85),(R u101 Z2320 101),(R u101 Z2320 101)⟩,⟨Z3052,(R (R Z7500 u21 21) u85 85),Z3052,Z3052⟩⟩,⟨⟨Z761,Z4178,Z761,Z761⟩,⟨Z1515,Z5006,Z1515,Z1515⟩,⟨(R u44 Z2447 44),Z6944,(R u44 Z2447 44),(R u44 Z2447 44)⟩,⟨Z3240,(R (R Z7627 u21 21) u85 85),Z3240,Z3240⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3469,Z7833,(R u65 Z62 65)⟩,⟨(R u91 Z971 91),Z4666,(R u91 Z971 91),(R u91 Z971 91)⟩,⟨Z1654,(R Z5330 u36 36),Z1654,Z1654⟩,⟨Z2675,(R (R Z7132 u34 34) u98 98),Z2675,Z2675⟩⟩,⟨⟨(R u10 (R u1 Z411 1) 10),Z3756,(R u10 (R u1 Z411 1) 10),(R u10 (R u1 Z411 1) 10)⟩,⟨(R Z1145 u85 85),(R (R Z4786 u8 8) u72 72),(R Z1145 u85 85),(R Z1145 u85 85)⟩,⟨(R u121 Z2102 121),(R Z5754 u36 36),(R u121 Z2102 121),(R u121 Z2102 121)⟩,⟨(R u56 Z2867 56),(R (R Z7415 u21 21) u85 85),(R u56 Z2867 56),(R u56 Z2867 56)⟩⟩,⟨⟨(R u10 Z676 10),(R (R Z4022 u8 8) u72 72),(R u10 Z676 10),(R u10 Z676 10)⟩,⟨(R u27 Z1395 27),(R (R Z4887 u8 8) u72 72),(R u27 Z1395 27),(R u27 Z1395 27)⟩,⟨Z2361,Z6835,Z2361,Z2361⟩,⟨(R u121 Z3136 121),(R (R Z7530 u34 34) u98 98),(R u121 Z3136 121),(R u121 Z3136 121)⟩⟩,⟨⟨Z784,Z4280,Z784,Z784⟩,⟨Z1535,Z5040,Z1535,Z1535⟩,⟨Z2476,(R (R Z6970 u21 21) u85 85),Z2476,Z2476⟩,⟨Z3267,Z7663,Z3267,Z3267⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3547,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1014,Z4732,Z1014,Z1014⟩,⟨Z1801,Z5384,Z1801,Z1801⟩,⟨(R u37 Z2703 37),(R (R Z7310 u34 34) u98 98),(R u37 Z2703 37),(R u37 Z2703 37)⟩⟩,⟨⟨(R u27 Z531 27),Z3830,(R u27 Z531 27),(R u27 Z531 27)⟩,⟨(R Z1198 u85 85),(R (R Z4804 u8 8) u72 72),(R Z1198 u85 85),(R Z1198 u85 85)⟩,⟨Z2211,Z5820,Z2211,Z2211⟩,⟨(R u56 Z2885 56),Z7439,(R u56 Z2885 56),(R u56 Z2885 56)⟩⟩,⟨⟨Z699,Z4068,Z699,Z699⟩,⟨(R u91 Z1427 91),Z4918,(R u91 Z1427 91),(R u91 Z1427 91)⟩,⟨Z2394,Z6875,Z2394,Z2394⟩,⟨Z3179,(R (R Z7580 u21 21) u85 85),Z3179,Z3179⟩⟩,⟨⟨Z815,Z4368,Z815,Z815⟩,⟨Z1551,Z5081,Z1551,Z1551⟩,⟨(R u121 Z2532 121),(R (R Z6998 u34 34) u98 98),(R u121 Z2532 121),(R u121 Z2532 121)⟩,⟨Z3283,(R (R Z7696 u34 34) u98 98),Z3283,Z3283⟩⟩⟩,⟨⟨⟨Z191,Z3614,Z191,Z191⟩,⟨Z1034,(R (R Z4749 u8 8) u72 72),Z1034,Z1034⟩,⟨(R u37 Z1879 37),(R Z5464 u36 36),(R u37 Z1879 37),(R u37 Z1879 37)⟩,⟨Z2786,(R (R Z7343 u34 34) u98 98),Z2786,Z2786⟩⟩,⟨⟨Z596,Z3877,Z596,Z596⟩,⟨Z1229,(R (R Z4838 u8 8) u72 72),Z1229,Z1229⟩,⟨(R u44 Z2242 44),Z6774,(R u44 Z2242 44),(R u44 Z2242 44)⟩,⟨(R u57 Z2950 57),Z7477,(R u57 Z2950 57),(R u57 Z2950 57)⟩⟩,⟨⟨Z724,Z4132,Z724,Z724⟩,⟨(R (R Z1499 u85 85) u89 89),Z4963,(R (R Z1499 u85 85) u89 89),(R (R Z1499 u85 85) u89 89)⟩,⟨(R Z2429 u103 103),Z6923,(R Z2429 u103 103),(R Z2429 u103 103)⟩,⟨Z3200,(R (R Z7602 u21 21) u85 85),Z3200,Z3200⟩⟩,⟨⟨Z894,Z4472,Z894,Z894⟩,⟨(R u91 Z1590 91),Z5126,(R u91 Z1590 91),(R u91 Z1590 91)⟩,⟨(R Z2590 u98 98),Z7024,(R Z2590 u98 98),(R Z2590 u98 98)⟩,⟨(R Z3316 u120 120),(R (R Z7746 u34 34) u98 98),(R Z3316 u120 120),(R Z3316 u120 120)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),Z3352,(R (R Z7757 u34 34) u98 98),(R u1 Z10 1)⟩,⟨Z910,(R Z4516 u36 36),Z910,Z910⟩,⟨(R u91 Z1598 91),Z5139,(R u91 Z1598 91),(R u91 Z1598 91)⟩,⟨Z2600,Z7033,Z2600,Z2600⟩⟩,⟨⟨(R u37 (R u1 Z212 1) 37),Z3642,(R u37 (R u1 Z212 1) 37),(R u37 (R u1 Z212 1) 37)⟩,⟨Z1039,(R (R Z4754 u8 8) u72 72),Z1039,Z1039⟩,⟨(R (R u37 Z1888 37) u38 38),Z5569,(R (R u37 Z1888 37) u38 38),(R (R u37 Z1888 37) u38 38)⟩,⟨(R (R Z2803 u102 102) u120 120),(R (R Z7353 u34 34) u98 98),(R (R Z2803 u102 102) u120 120),(R (R Z2803 u102 102) u120 120)⟩⟩,⟨⟨(R (R Z615 u74 74) u108 108),Z3883,(R (R Z615 u74 74) u108 108),(R (R Z615 u74 74) u108 108)⟩,⟨(R (R Z1250 u72 72) u120 120),(R (R Z4846 u8 8) u72 72),(R (R Z1250 u72 72) u120 120),(R (R Z1250 u72 72) u120 120)⟩,⟨Z2276,(R (R Z6783 u34 34) u98 98),Z2276,Z2276⟩,⟨(R u121 Z2973 121),Z7486,(R u121 Z2973 121),(R u121 Z2973 121)⟩⟩,⟨⟨Z739,Z4146,Z739,Z739⟩,⟨Z1504,Z4970,Z1504,Z1504⟩,⟨Z2435,Z6929,Z2435,Z2435⟩,⟨Z3205,(R (R Z7608 u21 21) u85 85),Z3205,Z3205⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3412,Z7791,(R u65 Z31 65)⟩,⟨Z932,Z4594,Z932,Z932⟩,⟨Z1642,Z5177,Z1642,Z1642⟩,⟨Z2647,(R (R Z7099 u21 21) u85 85),Z2647,Z2647⟩⟩,⟨⟨(R Z322 u8 8),Z3727,(R Z322 u8 8),(R Z322 u8 8)⟩,⟨Z1134,(R (R Z4772 u8 8) u72 72),Z1134,Z1134⟩,⟨(R u37 Z1974 37),(R Z5670 u36 36),(R u37 Z1974 37),(R u37 Z1974 37)⟩,⟨(R (R Z2855 u103 103) u120 120),Z7388,(R (R Z2855 u103 103) u120 120),(R (R Z2855 u103 103) u120 120)⟩⟩,⟨⟨Z660,(R (R Z4000 u8 8) u72 72),Z660,Z660⟩,⟨(R u27 Z1364 27),(R (R (R Z4866 u8 8) u36 36) u72 72),(R u27 Z1364 27),(R u27 Z1364 27)⟩,⟨Z2342,(R (R Z6814 u21 21) u85 85),Z2342,Z2342⟩,⟨Z3096,Z7507,Z3096,Z3096⟩⟩,⟨⟨Z771,Z4196,Z771,Z771⟩,⟨Z1520,(R Z5020 u36 36),Z1520,Z1520⟩,⟨(R u44 Z2452 44),Z6958,(R u44 Z2452 44),(R u44 Z2452 44)⟩,⟨Z3251,Z7640,Z3251,Z3251⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3489,Z7845,(R u1 Z89 1)⟩,⟨(R u91 Z982 91),Z4684,(R u91 Z982 91),(R u91 Z982 91)⟩,⟨(R u37 (R u1 Z1672 1) 37),Z5366,(R u37 (R u1 Z1672 1) 37),(R u37 (R u1 Z1672 1) 37)⟩,⟨Z2683,Z7139,Z2683,Z2683⟩⟩,⟨⟨(R u10 Z471 10),Z3780,(R u10 Z471 10),(R u10 Z471 10)⟩,⟨(R Z1170 u21 21),(R (R Z4792 u8 8) u72 72),(R Z1170 u21 21),(R Z1170 u21 21)⟩,⟨(R u44 (R u10 Z2130 10) 44),(R Z5771 u36 36),(R u44 (R u10 Z2130 10) 44),(R u44 (R u10 Z2130 10) 44)⟩,⟨(R u56 Z2872 56),(R (R Z7421 u21 21) u85 85),(R u56 Z2872 56),(R u56 Z2872 56)⟩⟩,⟨⟨Z681,(R (R Z4032 u8 8) u72 72),Z681,Z681⟩,⟨(R u27 Z1401 27),(R (R Z4901 u8 8) u72 72),(R u27 Z1401 27),(R u27 Z1401 27)⟩,⟨Z2374,(R (R Z6843 u34 34) u98 98),Z2374,Z2374⟩,⟨(R u121 Z3144 121),Z7565,(R u121 Z3144 121),(R u121 Z3144 121)⟩⟩,⟨⟨(R Z798 u8 8),Z4308,(R Z798 u8 8),(R Z798 u8 8)⟩,⟨Z1540,Z5064,Z1540,Z1540⟩,⟨(R Z2484 u108 108),Z6978,(R Z2484 u108 108),(R Z2484 u108 108)⟩,⟨(R u56 Z3272 56),Z7676,(R u56 Z3272 56),(R u56 Z3272 56)⟩⟩⟩,⟨⟨⟨(R Z165 u36 36),Z3572,(R Z165 u36 36),(R Z165 u36 36)⟩,⟨Z1021,(R (R Z4737 u8 8) u72 72),Z1021,Z1021⟩,⟨(R Z1817 u103 103),Z5397,(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨(R u101 Z2740 101),(R (R Z7324 u21 21) u85 85),(R u101 Z2740 101),(R u101 Z2740 101)⟩⟩,⟨⟨(R u91 Z550 91),Z3859,(R u91 Z550 91),(R u91 Z550 91)⟩,⟨Z1203,(R (R Z4812 u8 8) u72 72),Z1203,Z1203⟩,⟨(R (R Z2221 u108 108) u123 123),(R (R Z6721 u34 34) u98 98),(R (R Z2221 u108 108) u123 123),(R (R Z2221 u108 108) u123 123)⟩,⟨(R u121 Z2931 121),(R (R Z7445 u34 34) u98 98),(R u121 Z2931 121),(R u121 Z2931 121)⟩⟩,⟨⟨Z707,Z4094,Z707,Z707⟩,⟨Z1447,Z4930,Z1447,Z1447⟩,⟨Z2406,Z6882,Z2406,Z2406⟩,⟨Z3186,(R (R Z7586 u21 21) u85 85),Z3186,Z3186⟩⟩,⟨⟨(R Z825 u72 72),Z4412,(R Z825 u72 72),(R Z825 u72 72)⟩,⟨(R u27 Z1559 27),Z5090,(R u27 Z1559 27),(R u27 Z1559 27)⟩,⟨(R Z2564 u34 34),Z7005,(R Z2564 u34 34),(R Z2564 u34 34)⟩,⟨Z3296,(R (R Z7733 u34 34) u98 98),Z3296,Z3296⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3359,(R (R Z7761 u34 34) u98 98),(R u65 Z19 65)⟩,⟨Z918,Z4528,Z918,Z918⟩,⟨Z1620,(R Z5151 u36 36),Z1620,Z1620⟩,⟨Z2621,(R (R Z7058 u34 34) u98 98),Z2621,Z2621⟩⟩,⟨⟨Z247,Z3651,Z247,Z247⟩,⟨Z1106,(R (R (R Z4758 u8 8) u36 36) u72 72),Z1106,Z1106⟩,⟨(R u101 Z1902 101),Z5596,(R u101 Z1902 101),(R u101 Z1902 101)⟩,⟨(R u56 Z2807 56),(R (R Z7358 u34 34) u98 98),(R u56 Z2807 56),(R u56 Z2807 56)⟩⟩,⟨⟨Z619,(R (R Z3976 u8 8) u72 72),Z619,Z619⟩,⟨Z1307,(R (R Z4851 u8 8) u72 72),Z1307,Z1307⟩,⟨(R u101 Z2304 101),(R (R Z6793 u21 21) u85 85),(R u101 Z2304 101),(R u101 Z2304 101)⟩,⟨(R u121 Z2977 121),(R (R Z7492 u21 21) u85 85),(R u121 Z2977 121),(R u121 Z2977 121)⟩⟩,⟨⟨Z753,Z4156,Z753,Z753⟩,⟨Z1508,Z4985,Z1508,Z1508⟩,⟨Z2439,Z6935,Z2439,Z2439⟩,⟨Z3209,(R (R Z7619 u21 21) u85 85),Z3209,Z3209⟩⟩⟩,⟨⟨⟨Z35,Z3420,Z7807,Z35⟩,⟨Z936,Z4614,Z936,Z936⟩,⟨Z1647,Z5190,Z1647,Z1647⟩,⟨(R u56 Z2652 56),(R (R Z7104 u21 21) u85 85),(R u56 Z2652 56),(R u56 Z2652 56)⟩⟩,⟨⟨Z343,Z3745,Z343,Z343⟩,⟨Z1138,(R (R Z4777 u8 8) u72 72),Z1138,Z1138⟩,⟨(R (R (R Z2059 u72 72) u102 102) u103 103),Z5723,(R (R (R Z2059 u72 72) u102 102) u103 103),(R (R (R Z2059 u72 72) u102 102) u103 103)⟩,⟨(R u56 Z2860 56),Z7395,(R u56 Z2860 56),(R u56 Z2860 56)⟩⟩,⟨⟨Z669,(R (R Z4008 u8 8) u72 72),Z669,Z669⟩,⟨(R u91 Z1380 91),(R (R Z4870 u8 8) u72 72),(R u91 Z1380 91),(R u91 Z1380 91)⟩,⟨(R Z2351 u38 38),(R (R Z6819 u34 34) u98 98),(R Z2351 u38 38),(R Z2351 u38 38)⟩,⟨(R (R Z3102 u108 108) u123 123),Z7519,(R (R Z3102 u108 108) u123 123),(R (R Z3102 u108 108) u123 123)⟩⟩,⟨⟨Z775,Z4220,Z775,Z775⟩,⟨Z1528,Z5026,Z1528,Z1528⟩,⟨Z2463,(R (R Z6962 u21 21) u85 85),Z2463,Z2463⟩,⟨(R Z3259 u123 123),(R (R Z7647 u34 34) u98 98),(R Z3259 u123 123),(R Z3259 u123 123)⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3510,Z7852,(R u65 Z116 65)⟩,⟨Z1001,Z4704,Z1001,Z1001⟩,⟨(R u101 (R u65 Z1703 65) 101),(R Z5376 u36 36),(R u101 (R u65 Z1703 65) 101),(R u101 (R u65 Z1703 65) 101)⟩,⟨Z2693,(R (R Z7294 u21 21) u85 85),Z2693,Z2693⟩⟩,⟨⟨(R u10 Z480 10),Z3787,(R u10 Z480 10),(R u10 Z480 10)⟩,⟨Z1183,(R (R Z4797 u8 8) u72 72),Z1183,Z1183⟩,⟨(R (R (R Z2167 u74 74) u98 98) u108 108),(R Z5780 u36 36),(R (R (R Z2167 u74 74) u98 98) u108 108),(R (R (R Z2167 u74 74) u98 98) u108 108)⟩,⟨(R u56 Z2876 56),Z7426,(R u56 Z2876 56),(R u56 Z2876 56)⟩⟩,⟨⟨Z685,(R (R Z4044 u8 8) u72 72),Z685,Z685⟩,⟨Z1420,Z4907,Z1420,Z1420⟩,⟨(R Z2380 u102 102),(R (R Z6847 u34 34) u98 98),(R Z2380 u102 102),(R Z2380 u102 102)⟩,⟨Z3158,(R (R Z7572 u21 21) u85 85),Z3158,Z3158⟩⟩,⟨⟨(R Z803 u8 8),Z4328,(R Z803 u8 8),(R Z803 u8 8)⟩,⟨Z1544,Z5072,Z1544,Z1544⟩,⟨(R u57 Z2490 57),Z6986,(R u57 Z2490 57),(R u57 Z2490 57)⟩,⟨Z3276,Z7683,Z3276,Z3276⟩⟩⟩,⟨⟨⟨Z181,Z3586,Z181,Z181⟩,⟨Z1027,(R (R (R Z4741 u8 8) u36 36) u72 72),Z1027,Z1027⟩,⟨Z1863,Z5409,Z1863,Z1863⟩,⟨(R u56 Z2757 56),(R (R Z7330 u21 21) u85 85),(R u56 Z2757 56),(R u56 Z2757 56)⟩⟩,⟨⟨(R u91 Z558 91),Z3864,(R u91 Z558 91),(R u91 Z558 91)⟩,⟨(R u56 Z1210 56),(R (R Z4819 u8 8) u72 72),(R u56 Z1210 56),(R u56 Z1210 56)⟩,⟨(R u44 Z2227 44),Z6744,(R u44 Z2227 44),(R u44 Z2227 44)⟩,⟨(R u121 Z2940 121),(R (R Z7450 u34 34) u98 98),(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨Z717,Z4116,Z717,Z717⟩,⟨Z1477,Z4945,Z1477,Z1477⟩,⟨Z2414,Z6889,Z2414,Z2414⟩,⟨Z3193,(R (R (R (R Z7591 u21 21) u34 34) u85 85) u98 98),Z3193,Z3193⟩⟩,⟨⟨(R Z829 u72 72),Z4428,(R Z829 u72 72),(R Z829 u72 72)⟩,⟨(R u27 Z1570 27),Z5100,(R u27 Z1570 27),(R u27 Z1570 27)⟩,⟨Z2574,Z7010,Z2574,Z2574⟩,⟨Z3303,(R (R Z7738 u34 34) u98 98),Z3303,Z3303⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3376,(R (R Z7765 u34 34) u98 98),(R u65 Z23 65)⟩,⟨Z924,Z4544,Z924,Z924⟩,⟨Z1628,Z5158,Z1628,Z1628⟩,⟨Z2630,(R (R Z7082 u21 21) u85 85),Z2630,Z2630⟩⟩,⟨⟨(R Z272 u38 38),Z3666,(R Z272 u38 38),(R Z272 u38 38)⟩,⟨Z1110,(R (R Z4762 u8 8) u72 72),Z1110,Z1110⟩,⟨(R u37 Z1960 37),(R Z5608 u36 36),(R u37 Z1960 37),(R u37 Z1960 37)⟩,⟨(R u56 Z2813 56),Z7364,(R u56 Z2813 56),(R u56 Z2813 56)⟩⟩,⟨⟨Z645,(R (R Z3984 u8 8) u72 72),Z645,Z645⟩,⟨Z1348,(R (R Z4856 u8 8) u72 72),Z1348,Z1348⟩,⟨(R u101 Z2313 101),Z6798,(R u101 Z2313 101),(R u101 Z2313 101)⟩,⟨(R u121 Z2981 121),(R (R Z7497 u21 21) u85 85),(R u121 Z2981 121),(R u121 Z2981 121)⟩⟩,⟨⟨Z758,Z4164,Z758,Z758⟩,⟨Z1512,(R Z5002 u36 36),Z1512,Z1512⟩,⟨Z2443,Z6941,Z2443,Z2443⟩,⟨(R Z3233 u59 59),(R (R Z7624 u21 21) u85 85),(R Z3233 u59 59),(R Z3233 u59 59)⟩⟩⟩,⟨⟨⟨(R u10 (R u1 Z40 1) 10),Z3446,Z7813,(R u10 (R u1 Z40 1) 10)⟩,⟨(R u91 Z964 91),Z4652,(R u91 Z964 91),(R u91 Z964 91)⟩,⟨Z1651,Z5278,Z1651,Z1651⟩,⟨(R u56 Z2660 56),(R (R Z7118 u34 34) u98 98),(R u56 Z2660 56),(R u56 Z2660 56)⟩⟩,⟨⟨(R (R Z350 u72 72) u103 103),Z3752,(R (R Z350 u72 72) u103 103),(R (R Z350 u72 72) u103 103)⟩,⟨(R Z1142 u85 85),(R (R Z4783 u8 8) u72 72),(R Z1142 u85 85),(R Z1142 u85 85)⟩,⟨(R u121 Z2093 121),Z5736,(R u121 Z2093 121),(R u121 Z2093 121)⟩,⟨(R u56 Z2864 56),(R (R Z7411 u21 21) u85 85),(R u56 Z2864 56),(R u56 Z2864 56)⟩⟩,⟨⟨Z673,(R (R Z4016 u8 8) u72 72),Z673,Z673⟩,⟨(R u91 Z1390 91),(R (R Z4880 u8 8) u72 72),(R u91 Z1390 91),(R u91 Z1390 91)⟩,⟨Z2356,(R (R Z6829 u34 34) u98 98),Z2356,Z2356⟩,⟨(R u57 Z3112 57),(R (R Z7526 u34 34) u98 98),(R u57 Z3112 57),(R u57 Z3112 57)⟩⟩,⟨⟨Z780,Z4256,Z780,Z780⟩,⟨Z1532,Z5035,Z1532,Z1532⟩,⟨Z2470,(R (R Z6967 u21 21) u85 85),Z2470,Z2470⟩,⟨Z3264,(R (R Z7651 u34 34) u98 98),Z3264,Z3264⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3540,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1008,Z4726,Z1008,Z1008⟩,⟨(R Z1787 u36 36),(R Z5381 u36 36),(R Z1787 u36 36),(R Z1787 u36 36)⟩,⟨(R Z2698 u120 120),Z7303,(R Z2698 u120 120),(R Z2698 u120 120)⟩⟩,⟨⟨(R u10 Z485 10),Z3826,(R u10 Z485 10),(R u10 Z485 10)⟩,⟨(R Z1195 u85 85),(R (R Z4801 u8 8) u72 72),(R Z1195 u85 85),(R Z1195 u85 85)⟩,⟨(R u44 Z2175 44),Z5799,(R u44 Z2175 44),(R u44 Z2175 44)⟩,⟨(R u56 Z2880 56),(R (R Z7434 u34 34) u98 98),(R u56 Z2880 56),(R u56 Z2880 56)⟩⟩,⟨⟨(R u10 Z689 10),Z4052,(R u10 Z689 10),(R u10 Z689 10)⟩,⟨(R u91 Z1424 91),Z4912,(R u91 Z1424 91),(R u91 Z1424 91)⟩,⟨Z2388,Z6870,Z2388,Z2388⟩,⟨Z3174,(R (R Z7577 u21 21) u85 85),Z3174,Z3174⟩⟩,⟨⟨Z809,Z4352,Z809,Z809⟩,⟨Z1548,Z5077,Z1548,Z1548⟩,⟨(R u121 Z2523 121),(R (R Z6995 u34 34) u98 98),(R u121 Z2523 121),(R u121 Z2523 121)⟩,⟨Z3280,(R (R Z7693 u34 34) u98 98),Z3280,Z3280⟩⟩⟩,⟨⟨⟨(R Z188 u72 72),Z3599,(R Z188 u72 72),(R Z188 u72 72)⟩,⟨Z1031,(R (R Z4745 u8 8) u72 72),Z1031,Z1031⟩,⟨(R (R Z1868 u98 98) u108 108),Z5443,(R (R Z1868 u98 98) u108 108),(R (R Z1868 u98 98) u108 108)⟩,⟨Z2771,Z7338,Z2771,Z2771⟩⟩,⟨⟨(R u44 (R u10 Z578 10) 44),Z3874,(R u44 (R u10 Z578 10) 44),(R u44 (R u10 Z578 10) 44)⟩,⟨(R u56 Z1219 56),(R (R Z4831 u8 8) u72 72),(R u56 Z1219 56),(R u56 Z1219 56)⟩,⟨(R u44 Z2235 44),Z6768,(R u44 Z2235 44),(R u44 Z2235 44)⟩,⟨(R u57 Z2947 57),Z7474,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨Z721,Z4126,Z721,Z721⟩,⟨(R (R Z1495 u85 85) u89 89),(R Z4956 u36 36),(R (R Z1495 u85 85) u89 89),(R (R Z1495 u85 85) u89 89)⟩,⟨Z2421,Z6920,Z2421,Z2421⟩,⟨Z3197,(R (R (R (R Z7595 u21 21) u34 34) u85 85) u98 98),Z3197,Z3197⟩⟩,⟨⟨(R (R Z878 u85 85) u89 89),Z4460,(R (R Z878 u85 85) u89 89),(R (R Z878 u85 85) u89 89)⟩,⟨(R u91 Z1584 91),Z5116,(R u91 Z1584 91),(R u91 Z1584 91)⟩,⟨Z2585,Z7015,Z2585,Z2585⟩,⟨(R Z3312 u120 120),(R (R Z7743 u34 34) u98 98),(R Z3312 u120 120),(R Z3312 u120 120)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3384,Z7775,(R u65 Z27 65)⟩,⟨Z928,Z4552,Z928,Z928⟩,⟨Z1632,Z5165,Z1632,Z1632⟩,⟨(R Z2642 u123 123),Z7093,(R Z2642 u123 123),(R Z2642 u123 123)⟩⟩,⟨⟨(R (R Z296 u72 72) u102 102),Z3691,(R (R Z296 u72 72) u102 102),(R (R Z296 u72 72) u102 102)⟩,⟨Z1114,(R (R Z4768 u8 8) u72 72),Z1114,Z1114⟩,⟨(R u37 Z1970 37),Z5623,(R u37 Z1970 37),(R u37 Z1970 37)⟩,⟨Z2845,Z7383,Z2845,Z2845⟩⟩,⟨⟨Z651,(R (R Z3992 u8 8) u72 72),Z651,Z651⟩,⟨(R (R Z1356 u74 74) u89 89),(R (R (R Z4861 u8 8) u36 36) u72 72),(R (R Z1356 u74 74) u89 89),(R (R Z1356 u74 74) u89 89)⟩,⟨(R u101 Z2322 101),(R (R Z6807 u21 21) u85 85),(R u101 Z2322 101),(R u101 Z2322 101)⟩,⟨(R u44 Z3069 44),Z7501,(R u44 Z3069 44),(R u44 Z3069 44)⟩⟩,⟨⟨Z764,Z4180,Z764,Z764⟩,⟨Z1516,Z5011,Z1516,Z1516⟩,⟨(R u44 Z2448 44),Z6945,(R u44 Z2448 44),(R u44 Z2448 44)⟩,⟨Z3241,(R (R Z7629 u21 21) u85 85),Z3241,Z3241⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3470,Z7835,(R u65 Z64 65)⟩,⟨(R u91 Z973 91),Z4668,(R u91 Z973 91),(R u91 Z973 91)⟩,⟨Z1655,Z5331,Z1655,Z1655⟩,⟨Z2676,(R (R Z7133 u34 34) u98 98),Z2676,Z2676⟩⟩,⟨⟨(R u65 Z443 65),Z3757,(R u65 Z443 65),(R u65 Z443 65)⟩,⟨(R Z1146 u85 85),(R (R Z4787 u8 8) u72 72),(R Z1146 u85 85),(R Z1146 u85 85)⟩,⟨(R u121 Z2106 121),(R Z5755 u36 36),(R u121 Z2106 121),(R u121 Z2106 121)⟩,⟨(R u56 Z2868 56),(R (R Z7417 u21 21) u85 85),(R u56 Z2868 56),(R u56 Z2868 56)⟩⟩,⟨⟨(R u10 Z677 10),(R (R Z4024 u8 8) u72 72),(R u10 Z677 10),(R u10 Z677 10)⟩,⟨(R u27 Z1396 27),(R (R Z4888 u8 8) u72 72),(R u27 Z1396 27),(R u27 Z1396 27)⟩,⟨Z2365,Z6837,Z2365,Z2365⟩,⟨(R u121 Z3137 121),Z7554,(R u121 Z3137 121),(R u121 Z3137 121)⟩⟩,⟨⟨Z787,Z4288,Z787,Z787⟩,⟨Z1536,Z5041,Z1536,Z1536⟩,⟨Z2477,(R (R Z6972 u34 34) u98 98),Z2477,Z2477⟩,⟨Z3268,Z7665,Z3268,Z3268⟩⟩⟩,⟨⟨⟨Z141,Z3564,Z141,Z141⟩,⟨Z1015,(R (R Z4733 u8 8) u72 72),Z1015,Z1015⟩,⟨Z1811,Z5387,Z1811,Z1811⟩,⟨(R u101 Z2729 101),Z7312,(R u101 Z2729 101),(R u101 Z2729 101)⟩⟩,⟨⟨(R u91 Z541 91),Z3832,(R u91 Z541 91),(R u91 Z541 91)⟩,⟨Z1199,(R (R Z4806 u8 8) u72 72),Z1199,Z1199⟩,⟨Z2214,Z5850,Z2214,Z2214⟩,⟨(R u57 Z2915 57),Z7440,(R u57 Z2915 57),(R u57 Z2915 57)⟩⟩,⟨⟨Z700,Z4078,Z700,Z700⟩,⟨(R u91 Z1428 91),Z4922,(R u91 Z1428 91),(R u91 Z1428 91)⟩,⟨Z2395,Z6876,Z2395,Z2395⟩,⟨Z3180,(R (R Z7582 u21 21) u85 85),Z3180,Z3180⟩⟩,⟨⟨Z816,Z4372,Z816,Z816⟩,⟨Z1552,Z5082,Z1552,Z1552⟩,⟨Z2537,(R (R Z6999 u34 34) u98 98),Z2537,Z2537⟩,⟨(R u56 Z3284 56),Z7699,(R u56 Z3284 56),(R u56 Z3284 56)⟩⟩⟩,⟨⟨⟨(R Z192 u72 72),Z3615,(R Z192 u72 72),(R Z192 u72 72)⟩,⟨Z1035,(R (R Z4750 u8 8) u72 72),Z1035,Z1035⟩,⟨(R u37 Z1880 37),(R Z5466 u36 36),(R u37 Z1880 37),(R u37 Z1880 37)⟩,⟨Z2788,Z7347,Z2788,Z2788⟩⟩,⟨⟨Z608,Z3879,Z608,Z608⟩,⟨Z1232,(R (R (R Z4839 u8 8) u36 36) u72 72),Z1232,Z1232⟩,⟨(R u44 (R Z2245 u36 36) 44),Z6775,(R u44 (R Z2245 u36 36) 44),(R u44 (R Z2245 u36 36) 44)⟩,⟨(R u57 Z2951 57),Z7478,(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨Z726,Z4138,Z726,Z726⟩,⟨Z1500,Z4964,Z1500,Z1500⟩,⟨(R Z2430 u103 103),Z6924,(R Z2430 u103 103),(R Z2430 u103 103)⟩,⟨Z3201,(R (R Z7603 u21 21) u85 85),Z3201,Z3201⟩⟩,⟨⟨Z896,Z4480,Z896,Z896⟩,⟨(R u91 Z1591 91),Z5127,(R u91 Z1591 91),(R u91 Z1591 91)⟩,⟨(R Z2591 u98 98),Z7025,(R Z2591 u98 98),(R Z2591 u98 98)⟩,⟨Z3317,(R (R Z7747 u34 34) u98 98),Z3317,Z3317⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p39835 ok39835)
