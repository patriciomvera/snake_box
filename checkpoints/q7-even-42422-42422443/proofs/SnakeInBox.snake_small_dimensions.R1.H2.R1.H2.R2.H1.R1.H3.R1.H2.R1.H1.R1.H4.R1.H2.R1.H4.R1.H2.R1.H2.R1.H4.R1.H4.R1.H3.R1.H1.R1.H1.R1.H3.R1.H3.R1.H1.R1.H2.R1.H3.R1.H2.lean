import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H3_R1_H3_R1_H1_R1_H2_R1_H3_R1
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
private def s34538 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3440927) (lf 9445624786226239815748) (lf 57349)) (node (lf 11208532131) (lf 963856091828633628) (lf 11208532131) (lf 11208532131)) (node (lf 8657575969) (lf 9150621006130030886998) (lf 8657575969) (lf 8657575969)) (node (lf 15638241445) (lf 8117450174931155845132) (lf 15638241445) (lf 15638241445))) (node (node (lf 110512261177481) (lf 3375461) (lf 110512261177481) (lf 110512261177481)) (node (lf 1044928033423917192) (lf 126457260146790) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 1695939) (lf 135800021450778) (lf 1695939) (lf 1695939)) (node (lf 7449927727) (lf 7305793436785970806798) (lf 7449927727) (lf 7449927727))) (node (node (lf 7895918115861830975622) (lf 878294296783290396) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 846777897163571364) (lf 9298023790048298139676) (lf 846777897163571364) (lf 846777897163571364)) (node (lf 6510272537) (lf 5903588682303826657288) (lf 6510272537) (lf 6510272537)) (node (lf 974951) (lf 122058944790596) (lf 974951) (lf 974951))) (node (node (lf 52231030448159) (lf 1035935129162006586) (lf 52231030448159) (lf 52231030448159)) (node (lf 68723570860085) (lf 8265006130714777223212) (lf 68723570860085) (lf 68723570860085)) (node (lf 123710025097375) (lf 1152996279988125704) (lf 123710025097375) (lf 123710025097375)) (node (lf 9408965512754617893054) (lf 8781388857392947822624) (lf 9408965512754617893054) (lf 9408965512754617893054)))) (node (node (node (lf 873787397950718084) (lf 3506485) (lf 999907975236288582) (lf 873787397950718084)) (node (lf 95119098552483) (lf 1144001176435408926) (lf 95119098552483) (lf 95119098552483)) (node (lf 581699) (lf 1153057303420731400) (lf 581699) (lf 581699)) (node (lf 128108608643271) (lf 8560280119092047478796) (lf 128108608643271) (lf 128108608643271))) (node (node (lf 95117487743109) (lf 3408249) (lf 95117487743109) (lf 95117487743109)) (node (lf 12684992677) (lf 1144052853481914492) (lf 12684992677) (lf 12684992677)) (node (lf 7449731143) (lf 999897534573559844) (lf 7449731143) (lf 7449731143)) (node (lf 1056873) (lf 8560280120191559106574) (lf 1056873) (lf 1056873))) (node (node (lf 85232590957988797898440714) (lf 963877533244899358) (lf 85232590957988797898440714) (lf 85232590957988797898440714)) (node (lf 2023615) (lf 9150539910550412492830) (lf 2023615) (lf 2023615)) (node (lf 14832853147) (lf 639585919246123016) (lf 14832853147) (lf 14832853147)) (node (lf 2056315) (lf 127558113624156) (lf 2056315) (lf 2056315))) (node (node (lf 122606218043535) (lf 126457260564582) (lf 122606218043535) (lf 122606218043535)) (node (lf 106115557187757) (lf 8265006135112823734324) (lf 106115557187757) (lf 106115557187757)) (node (lf 53332690051105) (lf 8190993956846249820172) (lf 53332690051105) (lf 53332690051105)) (node (lf 8658067521) (lf 1071944679627030560) (lf 8658067521) (lf 8658067521)))) (node (node (node (lf 1006706695) (lf 3195205) (lf 1153042459476590672) (lf 1006706695)) (node (lf 8412526037914533249156) (lf 109962706681900) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 7822338331541218279556) (lf 1153057303689166860) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 8121032805) (lf 120955809267726) (lf 8121032805) (lf 8121032805))) (node (node (lf 783713206245908614) (lf 3473791) (lf 783713206245908614) (lf 783713206245908614)) (node (lf 16040583343) (lf 963880281621315608) (lf 16040583343) (lf 16040583343)) (node (lf 14295916691) (lf 1044942877702815812) (lf 14295916691) (lf 14295916691)) (node (lf 2023603) (lf 127553684439066) (lf 2023603) (lf 2023603))) (node (node (lf 51129505521691) (lf 878297596391964716) (lf 51129505521691) (lf 51129505521691)) (node (lf 12416622761) (lf 7822284270745919422504) (lf 12416622761) (lf 12416622761)) (node (lf 12839492374438441811996) (lf 6051225685288554807304) (lf 12839492374438441811996) (lf 12839492374438441811996)) (node (lf 114852675792889672658288700) (lf 6936714446720102334490) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 10625756950164884652056) (lf 1135030264486920288) (lf 10625756950164884652056) (lf 10625756950164884652056)) (node (lf 139100905971885) (lf 8486457142587358347328) (lf 139100905971885) (lf 139100905971885)) (node (lf 70925010214945) (lf 5903651734897633214476) (lf 70925010214945) (lf 70925010214945)) (node (lf 1157564759124410592) (lf 882795692287361060) (lf 1157564759124410592) (lf 1157564759124410592)))) (node (node (node (lf 9740061028098481635332) (lf 3293521) (lf 9445804950002544263272) (lf 9740061028098481635332)) (node (lf 7046766631) (lf 1008908580776837178) (lf 7046766631) (lf 7046766631)) (node (lf 8486466154191170060422) (lf 16577495108) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 1049465172316979368) (lf 8191075022739054264334) (lf 1049465172316979368) (lf 1049465172316979368))) (node (node (lf 10109185075051814371347) (lf 126456924602470) (lf 10109185075051814371347) (lf 10109185075051814371347)) (node (lf 434227) (lf 9150341751067296202780) (lf 434227) (lf 434227)) (node (lf 134155184283844) (lf 130853897093200) (lf 134155184283844) (lf 134155184283844)) (node (lf 7852564565) (lf 11006509092) (lf 7852564565) (lf 7852564565))) (node (node (lf 121506840682637) (lf 1026927929101942830) (lf 121506840682637) (lf 121506840682637)) (node (lf 105016045559963) (lf 8265105207707556298792) (lf 105016045559963) (lf 105016045559963)) (node (lf 9298167940976811278492) (lf 7305757404690416893960) (lf 9298167940976811278492) (lf 9298167940976811278492)) (node (lf 16980353213) (lf 999883785980477466) (lf 16980353213) (lf 16980353213))) (node (node (lf 123705863938201) (lf 864774701003046936) (lf 123705863938201) (lf 123705863938201)) (node (lf 4228243487) (lf 1008923977697722454) (lf 4228243487) (lf 4228243487)) (node (lf 1035953273856082082) (lf 9445453618654073847820) (lf 1035953273856082082) (lf 1035953273856082082)) (node (lf 3178765) (lf 9445732855025110859812) (lf 3178765) (lf 3178765))))) (node (node (node (node (lf 286739) (lf 3277089) (lf 1071964470836330564) (lf 286739)) (node (lf 1859747) (lf 1116978479159509020) (lf 1859747) (lf 1859747)) (node (lf 141300197744801) (lf 9372081032898448162936) (lf 141300197744801) (lf 141300197744801)) (node (lf 16443547845) (lf 9445615748240659480588) (lf 16443547845) (lf 16443547845))) (node (node (lf 7379454313395251101828) (lf 3359079) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 12550791341) (lf 1008922874427998292) (lf 12550791341) (lf 12550791341)) (node (lf 14832738501) (lf 1112479278651703328) (lf 14832738501) (lf 14832738501)) (node (lf 140203773452463) (lf 8560172033800502018062) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 10330428900450345598984) (lf 878307490923020316) (lf 10330428900450345598984) (lf 10330428900450345598984)) (node (lf 1098981675319574692) (lf 9150620974244193681436) (lf 1098981675319574692) (lf 1098981675319574692)) (node (lf 8120868889) (lf 630578719991365640) (lf 8120868889) (lf 8120868889)) (node (lf 2023655) (lf 13288210502) (lf 2023655) (lf 2023655))) (node (node (lf 88521357615255) (lf 954870336271843392) (lf 88521357615255) (lf 88521357615255)) (node (lf 35738221977645) (lf 954873083708735532) (lf 35738221977645) (lf 35738221977645)) (node (lf 140202699579599) (lf 9445723832432693313544) (lf 140202699579599) (lf 140202699579599)) (node (lf 70927023841377) (lf 882793493264105504) (lf 70927023841377) (lf 70927023841377)))) (node (node (node (lf 4630585349) (lf 3424567) (lf 8191345269503022563398) (lf 4630585349)) (node (lf 125906229436579) (lf 837761899331797032) (lf 125906229436579) (lf 125906229436579)) (node (lf 1859779) (lf 806229005090111500) (lf 1859779) (lf 1859779)) (node (lf 131407143297191) (lf 8781650055176219508748) (lf 131407143297191) (lf 131407143297191))) (node (node (lf 918828891648401540) (lf 3539321) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 1548461) (lf 7822176175558769311768) (lf 1548461) (lf 1548461)) (node (lf 7449731087) (lf 1153057305299779620) (lf 7449731087) (lf 7449731087)) (node (lf 1007733) (lf 8781650056275731136526) (lf 1007733) (lf 1007733))) (node (node (lf 102814874558611) (lf 878296496611885096) (lf 102814874558611) (lf 102814874558611)) (node (lf 9076653869361316282518) (lf 900814494748737576) (lf 9076653869361316282518) (lf 9076653869361316282518)) (node (lf 14698569883) (lf 84671522357256) (lf 14698569883) (lf 14698569883)) (node (lf 8523833403) (lf 130856782774366) (lf 8523833403) (lf 8523833403))) (node (node (lf 8191210140627843104918) (lf 963886881576763476) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 103916399665309) (lf 1144024268595511348) (lf 103916399665309) (lf 103916399665309)) (node (lf 70925010329681) (lf 84671790792716) (lf 70925010329681) (lf 70925010329681)) (node (lf 70926620958785) (lf 8781641058972081029152) (lf 70926620958785) (lf 70926620958785)))) (node (node (node (lf 4765048839) (lf 3342661) (lf 1071984262045827152) (lf 4765048839)) (node (lf 3154452519) (lf 1116987275252531244) (lf 3154452519) (lf 3154452519)) (node (lf 12027736550504854511682) (lf 882803942785318926) (lf 12027736550504854511682) (lf 12027736550504854511682)) (node (lf 136904835916005) (lf 140747018862606) (lf 136904835916005) (lf 136904835916005))) (node (node (lf 927837191354310790) (lf 107212988088350) (lf 927837191354310790) (lf 927837191354310790)) (node (lf 1071961176664227982) (lf 7896161310237346398232) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 8043744303020015894674) (lf 108863664291910) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 1859795) (lf 103364830920736) (lf 1859795) (lf 1859795))) (node (node (lf 33537319477261) (lf 109964250415148) (lf 33537319477261) (lf 33537319477261)) (node (lf 12953526425) (lf 9371810772940340330536) (lf 12953526425) (lf 12953526425)) (node (lf 139103053766869) (lf 9445426594857286320136) (lf 139103053766869) (lf 139103053766869)) (node (lf 141304224768221) (lf 8117306067439661121562) (lf 141304224768221) (lf 141304224768221))) (node (node (lf 88521357631641) (lf 1144039662764933220) (lf 88521357631641) (lf 88521357631641)) (node (lf 9298023808194401697964) (lf 9298122889031309770816) (lf 9298023808194401697964) (lf 9298023808194401697964)) (node (lf 141302345474209) (lf 693631313797922828) (lf 141302345474209) (lf 141302345474209)) (node (lf 1157564758855778496) (lf 9445615761434799013924) (lf 1157564758855778496) (lf 1157564758855778496)))) (node (node (node (lf 1188972293469052932) (lf 3178845) (lf 1188972293469052932) (lf 1188972293469052932)) (node (lf 57727112224777) (lf 109964048859200) (lf 57727112224777) (lf 57727112224777)) (node (lf 128106595147913) (lf 974928) (lf 128106595147913) (lf 128106595147913)) (node (lf 1630370142700265570) (lf 7231862345302922264590) (lf 1630370142700265570) (lf 1630370142700265570))) (node (node (lf 945853788618670227) (lf 878287699444989976) (lf 945853788618670227) (lf 945853788618670227)) (node (lf 1482931) (lf 900814493943431196) (lf 1482931) (lf 1482931)) (node (lf 122609976631447) (lf 1071977669606621276) (lf 122609976631447) (lf 122609976631447)) (node (lf 16712114405) (lf 130852890460196) (lf 16712114405) (lf 16712114405))) (node (node (lf 990879889489084556) (lf 1144021519413788718) (lf 990879889489084556) (lf 990879889489084556)) (node (lf 138001394393243) (lf 9150593959243499175976) (lf 138001394393243) (lf 138001394393243)) (node (lf 69825498701911) (lf 882780299124572168) (lf 69825498701911) (lf 69825498701911)) (node (lf 141304358985967) (lf 8191345245313766752282) (lf 141304358985967) (lf 141304358985967))) (node (node (lf 106113677861009) (lf 1008889889079164952) (lf 106113677861009) (lf 106113677861009)) (node (lf 12953575583) (lf 1117015866312949856) (lf 12953575583) (lf 12953575583)) (node (lf 64328208785445) (lf 738667310071709708) (lf 64328208785445) (lf 64328208785445)) (node (lf 3293453) (lf 8560172059089269456956) (lf 3293453) (lf 3293453))))) (node (node (node (node (lf 1335429) (lf 3309861) (lf 8781641078763290329156) (lf 1335429)) (node (lf 29140078370853) (lf 864777999537930270) (lf 29140078370853) (lf 29140078370853)) (node (lf 141300197695649) (lf 882803942382665736) (lf 141300197695649) (lf 141300197695649)) (node (lf 9003056068993060733092) (lf 8560181039900245147660) (lf 9003056068993060733092) (lf 9003056068993060733092))) (node (node (lf 106507) (lf 3441003) (lf 106507) (lf 106507)) (node (lf 12483674284) (lf 1117010364996714582) (lf 12483674284) (lf 12483674284)) (node (lf 14832738445) (lf 87968916832288) (lf 14832738445) (lf 14832738445)) (node (lf 131407076245678) (lf 8191246159524894654478) (lf 131407076245678) (lf 131407076245678))) (node (node (lf 101165808427158) (lf 1008913529384468508) (lf 101165808427158) (lf 101165808427158)) (node (lf 1515687) (lf 8264898036627138740254) (lf 1515687) (lf 1515687)) (node (lf 1794139) (lf 8781280757807751200776) (lf 1794139) (lf 1794139)) (node (lf 113643749955258445950943288) (lf 130855172161606) (lf 113643749955258445950943288) (lf 113643749955258445950943288))) (node (node (lf 88521357582479) (lf 1035935129564659776) (lf 88521357582479) (lf 88521357582479)) (node (lf 68723839311917) (lf 9371909854331165917228) (lf 68723839311917) (lf 68723839311917)) (node (lf 9371954918371161194654) (lf 9445804897225986129928) (lf 9371954918371161194654) (lf 9371954918371161194654)) (node (lf 70927023808577) (lf 8781532972581023940640) (lf 70927023808577) (lf 70927023808577)))) (node (node (node (lf 9463472261) (lf 3506491) (lf 8560289158177139441734) (lf 9463472261)) (node (lf 99517145063557) (lf 1026913083681701928) (lf 99517145063557) (lf 99517145063557)) (node (lf 1459212463387459588) (lf 98415686582284) (lf 1459212463387459588) (lf 1459212463387459588)) (node (lf 9076870068535266164902) (lf 9445804899425009385484) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 9961448981879698046982) (lf 3391869) (lf 9961448981879698046982) (lf 9961448981879698046982)) (node (lf 11611185293) (lf 7084324427007554584600) (lf 11611185293) (lf 11611185293)) (node (lf 16040845519) (lf 1112510066856788028) (lf 16040845519) (lf 16040845519)) (node (lf 2023669) (lf 9445804900524521013262) (lf 2023669) (lf 2023669))) (node (node (lf 837756402579759250) (lf 109964250382376) (lf 837756402579759250) (lf 837756402579759250)) (node (lf 3825639449) (lf 7084360464600666636328) (lf 3825639449) (lf 3825639449)) (node (lf 68725987057749) (lf 107761266884616) (lf 68725987057749) (lf 68725987057749)) (node (lf 17114816731) (lf 140753461313646) (lf 17114816731) (lf 17114816731))) (node (node (lf 1318945) (lf 1135023667417153620) (lf 1318945) (lf 1318945)) (node (lf 139100906021021) (lf 1144024268998164538) (lf 139100906021021) (lf 139100906021021)) (node (lf 8657838173) (lf 107761535320076) (lf 8657838173) (lf 8657838173)) (node (lf 141304359002305) (lf 9445732852826087604256) (lf 141304359002305) (lf 141304359002305)))) (node (node (node (lf 13355786375) (lf 3260743) (lf 8781650099156684619868) (lf 13355786375)) (node (lf 15503532199) (lf 864790094165835828) (lf 15503532199) (lf 15503532199)) (node (lf 127008023060679) (lf 1044933529370951694) (lf 127008023060679) (lf 127008023060679)) (node (lf 136904835915945) (lf 7305604285601620901902) (lf 136904835915945) (lf 136904835915945))) (node (node (lf 88520417976457) (lf 107214464483380) (lf 88520417976457) (lf 88520417976457)) (node (lf 4362461225) (lf 9150548914451132366872) (lf 4362461225) (lf 4362461225)) (node (lf 7852433477) (lf 1044943977214443590) (lf 7852433477) (lf 7852433477)) (node (lf 2007157) (lf 120957017227296) (lf 2007157) (lf 2007157))) (node (node (lf 10478164998020239958042) (lf 1026927928967725100) (lf 10478164998020239958042) (lf 10478164998020239958042)) (node (lf 16711622809) (lf 1026930677478359080) (lf 16711622809) (lf 16711622809)) (node (lf 139103322218709) (lf 7231862342004387381256) (lf 139103322218709) (lf 139103322218709)) (node (lf 17249050869) (lf 7305793443383040573466) (lf 17249050869) (lf 17249050869))) (node (node (lf 88521357598865) (lf 1135043458626453624) (lf 88521357598865) (lf 88521357598865)) (node (lf 9298023808193998979228) (lf 9298167925027583557696) (lf 9298023808193998979228) (lf 9298023808193998979228)) (node (lf 140752589668512) (lf 6051252709085342334988) (lf 140752589668512) (lf 140752589668512)) (node (lf 3252619) (lf 8781541981979301953572) (lf 3252619) (lf 3252619)))) (node (node (node (lf 92919001325703) (lf 3342685) (lf 92919001325703) (lf 92919001325703)) (node (lf 128104447402149) (lf 1026926277821235264) (lf 128104447402149) (lf 128104447402149)) (node (lf 1044945627757707400) (lf 15570722920) (lf 1044945627757707400) (lf 1044945627757707400)) (node (lf 16980222125) (lf 8191093037137563779086) (lf 16980222125) (lf 16980222125))) (node (node (lf 10671562903) (lf 109964250251288) (lf 10671562903) (lf 10671562903)) (node (lf 1482805) (lf 9150359765465805717532) (lf 1482805) (lf 1482805)) (node (lf 1108007568553951382) (lf 1071984266676387944) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 16980549845) (lf 120958896275516) (lf 16980549845) (lf 16980549845))) (node (node (lf 990895282853224588) (lf 954870335466537012) (lf 990895282853224588) (lf 990895282853224588)) (node (lf 9224227824150620029082) (lf 9372080988917983051816) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 105785658228184424664186958) (lf 9445615746041636225032) (lf 105785658228184424664186958) (lf 105785658228184424664186958)) (node (lf 141304358756543) (lf 9445732849527552720922) (lf 141304358756543) (lf 141304358756543))) (node (node (lf 7084274890716363292816) (lf 1143997877900525592) (lf 7084274890716363292816) (lf 7084274890716363292816)) (node (lf 17114325179) (lf 1144039663100477540) (lf 17114325179) (lf 17114325179)) (node (lf 13134604255219358924836) (lf 9445471633052583362572) (lf 13134604255219358924836) (lf 13134604255219358924836)) (node (lf 3244303) (lf 8560280145480326545468) (lf 3244303) (lf 3244303))))) (node (node (node (node (lf 1597575) (lf 3309873) (lf 8781695121958818873412) (lf 1597575)) (node (lf 88253503491431971867082756) (lf 1008893187614048286) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 1153027620231151776) (lf 1044933528968298504) (lf 1153027620231151776) (lf 1153027620231151776)) (node (lf 108203214782563847118798918) (lf 1044912086343876620) (lf 108203214782563847118798918) (lf 108203214782563847118798918))) (node (node (lf 1206980094170578948) (lf 3482023) (lf 1206980094170578948) (lf 1206980094170578948)) (node (lf 4094009381) (lf 1144037460319125600) (lf 4094009381) (lf 4094009381)) (node (lf 6376005711) (lf 1112496871106445348) (lf 6376005711) (lf 6376005711)) (node (lf 909417) (lf 999877188910710798) (lf 909417) (lf 909417))) (node (node (lf 1269787) (lf 1135014318951071772) (lf 1269787) (lf 1269787)) (node (lf 1466535) (lf 9371720695450234617886) (lf 1466535) (lf 1466535)) (node (lf 6376087579) (lf 6051171642093026263048) (lf 6376087579) (lf 6376087579)) (node (lf 9445854497302812360888) (lf 15570108496) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 122608365609119) (lf 116561655914580) (lf 122608365609119) (lf 122608365609119)) (node (lf 68723570810909) (lf 1144024268192858158) (lf 68723570810909) (lf 68723570810909)) (node (lf 1843297) (lf 7231763265011608305676) (lf 1843297) (lf 1843297)) (node (lf 8658067577) (lf 9445624766435030515744) (lf 8658067577) (lf 8658067577)))) (node (node (node (lf 13221601413) (lf 3440961) (lf 9445777909713082318918) (lf 13221601413)) (node (lf 125906229436549) (lf 783720902826508332) (lf 125906229436549) (lf 125906229436549)) (node (lf 125908377215173) (lf 1044933529236733964) (lf 125908377215173) (lf 125908377215173)) (node (lf 66527500755045) (lf 103363622961166) (lf 66527500755045) (lf 66527500755045))) (node (node (lf 96216999387271) (lf 3359103) (lf 96216999387271) (lf 96216999387271)) (node (lf 7449468943) (lf 8264979098121896673304) (lf 7449468943) (lf 7449468943)) (node (lf 6510223439) (lf 107764152664132) (lf 6510223439) (lf 6510223439)) (node (lf 2007219) (lf 107762474844186) (lf 2007219) (lf 2007219))) (node (node (lf 981886983952621714) (lf 1035935127954047016) (lf 981886983952621714) (lf 981886983952621714)) (node (lf 8120639529) (lf 900822191330246696) (lf 8120639529) (lf 8120639529)) (node (lf 12839492374438441861204) (lf 122054918258696) (lf 12839492374438441861204) (lf 12839492374438441861204)) (node (lf 2072701) (lf 8117288053041151606810) (lf 2072701) (lf 2072701))) (node (node (lf 53328528793625) (lf 1135024766928781398) (lf 53328528793625) (lf 53328528793625)) (node (lf 106115557073053) (lf 1117002671636545600) (lf 106115557073053) (lf 106115557073053)) (node (lf 70925010313249) (lf 122055186694156) (lf 70925010313249) (lf 70925010313249)) (node (lf 141304224751841) (lf 7231970443788607258660) (lf 141304224751841) (lf 141304224751841)))) (node (node (node (lf 13355901063) (lf 3178833) (lf 9445804943405474496604) (lf 13355901063)) (node (lf 15503581351) (lf 1135006071808557108) (lf 15503581351) (lf 15503581351)) (node (lf 127008023044231) (lf 12013797408) (lf 127008023044231) (lf 127008023044231)) (node (lf 128108474212521) (lf 6936696425724523053070) (lf 128108474212521) (lf 128108474212521))) (node (node (lf 87970662170760) (lf 116561319952468) (lf 87970662170760) (lf 87970662170760)) (node (lf 368681) (lf 7084306414808068325404) (lf 368681) (lf 368681)) (node (lf 120960574963908) (lf 1153057307581481030) (lf 120960574963908) (lf 120960574963908)) (node (lf 8121131061) (lf 140748226822176) (lf 8121131061) (lf 8121131061))) (node (node (lf 103914386186381) (lf 878300895061114926) (lf 103914386186381) (lf 103914386186381)) (node (lf 67624059232283) (lf 1144024267790204968) (lf 67624059232283) (lf 67624059232283)) (node (lf 139103053717661) (lf 8191093033839028895752) (lf 139103053717661) (lf 139103053717661)) (node (lf 17249050813) (lf 8781532969282489057306) (lf 17249050813) (lf 17249050813))) (node (node (lf 123705863954577) (lf 711652313672171544) (lf 123705863954577) (lf 123705863954577)) (node (lf 4362592287) (lf 9372081002112122585152) (lf 4362592287) (lf 4362592287)) (node (lf 7181492323) (lf 8117288045344570212364) (lf 7181492323) (lf 7181492323)) (node (lf 3211529) (lf 8191345250811324891172) (lf 3211529) (lf 3211529)))) (node (node (node (lf 92919001325701) (lf 3277151) (lf 92919001325701) (lf 92919001325701)) (node (lf 128104447385737) (lf 116561655496788) (lf 128104447385737) (lf 128104447385737)) (node (lf 12175328519692063621130) (lf 17181335680) (lf 12175328519692063621130) (lf 12175328519692063621130)) (node (lf 16913105068) (lf 7305757407988951777294) (lf 16913105068) (lf 16913105068))) (node (node (lf 14429642899) (lf 1035935126880305176) (lf 14429642899) (lf 14429642899)) (node (lf 11363716797751741530148) (lf 900818891990007836) (lf 11363716797751741530148) (lf 11363716797751741530148)) (node (lf 6510272597) (lf 1153057310265835630) (lf 6510272597) (lf 6510272597)) (node (lf 16443416757) (lf 140750105870396) (lf 16443416757) (lf 16443416757))) (node (node (lf 18144022421519) (lf 1135014320561684532) (lf 18144022421519) (lf 18144022421519)) (node (lf 35738222026781) (lf 9297969755648862617644) (lf 35738222026781) (lf 35738222026781)) (node (lf 123710025195679) (lf 9445624753240890982408) (lf 123710025195679) (lf 123710025195679)) (node (lf 9445881521099734106334) (lf 7231862355198526914592) (lf 9445881521099734106334) (lf 9445881521099734106334))) (node (node (lf 8265006124671624741008) (lf 837755302262030364) (lf 8265006124671624741008) (lf 8265006124671624741008)) (node (lf 1581121) (lf 8265105231896812109908) (lf 1581121) (lf 1581121)) (node (lf 15369789637) (lf 8560136003903971360780) (lf 15369789637) (lf 15369789637)) (node (lf 3490073) (lf 8117459212916736180292) (lf 3490073) (lf 3490073)))))) (node (node (node (node (node (lf 155653) (lf 3178785) (lf 990899676335702084) (lf 155653)) (node (lf 1351843) (lf 1008892088102420508) (lf 1351843) (lf 1351843)) (node (lf 96718788228421268288241696) (lf 9298276029010826690656) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 134705812644037) (lf 8191237151226128269324) (lf 134705812644037) (lf 134705812644037))) (node (node (lf 110512261243017) (lf 3391845) (lf 110512261243017) (lf 110512261243017)) (node (lf 1044936279962468488) (lf 136352864796792) (lf 1044936279962468488) (lf 1044936279962468488)) (node (lf 1794255) (lf 999897533902471194) (lf 1794255) (lf 1794255)) (node (lf 8523735087) (lf 882783597659455502) (lf 8523735087) (lf 8523735087))) (node (node (lf 1253401) (lf 878297595318222876) (lf 1253401) (lf 1253401)) (node (lf 9002857885867424759972) (lf 1117002669220626460) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 8120885273) (lf 6936606350433440595976) (lf 8120885273) (lf 8120885273)) (node (lf 974935) (lf 127556503011396) (lf 974935) (lf 974935))) (node (node (lf 34636696870927) (lf 1116999922454822970) (lf 34636696870927) (lf 34636696870927)) (node (lf 33539064438813) (lf 8486367059599694495788) (lf 33539064438813) (lf 33539064438813)) (node (lf 140202833862815) (lf 8191345235418162102280) (lf 140202833862815) (lf 140202833862815)) (node (lf 2105473) (lf 9445471644047699640352) (lf 2105473) (lf 2105473)))) (node (node (node (lf 1089541) (lf 3522869) (lf 1044943972181082182) (lf 1089541)) (node (lf 99517145063587) (lf 774711504548495400) (lf 99517145063587) (lf 99517145063587)) (node (lf 1614019) (lf 806222408020246540) (lf 1614019) (lf 1614019)) (node (lf 131407277777095) (lf 8781641047976964751372) (lf 131407277777095) (lf 131407277777095))) (node (node (lf 95118293082253) (lf 3424633) (lf 95118293082253) (lf 95118293082253)) (node (lf 11611185293) (lf 900805697581842456) (lf 11611185293) (lf 11611185293)) (node (lf 5302181903) (lf 1044933530847346724) (lf 5302181903) (lf 5302181903)) (node (lf 860241) (lf 8781641049076476379150) (lf 860241) (lf 860241))) (node (node (lf 85232590957989897410068490) (lf 1008913529518686238) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 1368215) (lf 9150548917749667250206) (lf 1368215) (lf 1368215)) (node (lf 14967070931) (lf 8117206978352254140424) (lf 14967070931) (lf 14967070931)) (node (lf 8523849851) (lf 130856648556636) (lf 8523849851) (lf 8523849851))) (node (node (lf 122608365592719) (lf 136352865214584) (lf 122608365592719) (lf 122608365592719)) (node (lf 106115557187741) (lf 9298023803242437673012) (lf 106115557187741) (lf 106115557187741)) (node (lf 6510338129) (lf 8559928838321111941132) (lf 6510338129) (lf 6510338129)) (node (lf 70926889394241) (lf 1153009474127659040) (lf 70926889394241) (lf 70926889394241)))) (node (node (node (lf 4764803079) (lf 3227973) (lf 1044957166320730192) (lf 4764803079)) (node (lf 8412526040113556504708) (lf 954857688666898476) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 8412634141899923931268) (lf 12013649934) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 7047258153) (lf 122055320911886) (lf 7047258153) (lf 7047258153))) (node (node (lf 927828394321764486) (lf 3539327) (lf 927828394321764486) (lf 927828394321764486)) (node (lf 16040452239) (lf 1008916277895102488) (lf 16040452239) (lf 16040452239)) (node (lf 14698602707) (lf 1112516664463523908) (lf 14698602707) (lf 14698602707)) (node (lf 2056419) (lf 130852219371546) (lf 2056419) (lf 2056419))) (node (node (lf 33537051025421) (lf 878300894926897196) (lf 33537051025421) (lf 33537051025421)) (node (lf 12416622745) (lf 7896071247040891846696) (lf 12416622745) (lf 12416622745)) (node (lf 123709890978005) (lf 6936669400828223897608) (lf 123709890978005) (lf 123709890978005)) (node (lf 14020102025499227422780) (lf 7231862351899992031258) (lf 14020102025499227422780) (lf 14020102025499227422780))) (node (node (lf 10625756967207516225564) (lf 1144037463741677664) (lf 10625756967207516225564) (lf 10625756967207516225564)) (node (lf 139100905971869) (lf 8265105220901695832128) (lf 139100905971869) (lf 139100905971869)) (node (lf 141302345490653) (lf 6936669403027247153164) (lf 141302345490653) (lf 141302345490653)) (node (lf 1157564759124410560) (lf 8117450188125295378468) (lf 1157564759124410560) (lf 1157564759124410560)))) (node (node (node (lf 1188963496369373188) (lf 3342673) (lf 1188963496369373188) (lf 1188963496369373188)) (node (lf 2751766537) (lf 1035930178541109306) (lf 2751766537) (lf 2751766537)) (node (lf 8486466157489704943750) (lf 13289021510) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 1117020816129196200) (lf 8560009904213916385294) (lf 1117020816129196200) (lf 1117020816129196200))) (node (node (lf 10403111059) (lf 136352529252472) (lf 10403111059) (lf 10403111059)) (node (lf 483379) (lf 6641602571436743295004) (lf 483379) (lf 483379)) (node (lf 1761367) (lf 140749501890640) (lf 1761367) (lf 1761367)) (node (lf 7852564533) (lf 120957285662756) (lf 7852564533) (lf 7852564533))) (node (node (lf 121508719763613) (lf 1035935128356700206) (lf 121508719763613) (lf 121508719763613)) (node (lf 138001528627387) (lf 8486466136592473571368) (lf 138001528627387) (lf 138001528627387)) (node (lf 9298154428528259072156) (lf 8117414143935113560072) (lf 9298154428528259072156) (lf 9298154428528259072156)) (node (lf 9445872513900345000124) (lf 1044919782925271066) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 106113677893777) (lf 109961364504600) (lf 106113677893777) (lf 106113677893777)) (node (lf 8523341871) (lf 1035945575461994582) (lf 8523341871) (lf 8523341871)) (node (lf 1876069) (lf 6936714439023520940044) (lf 1876069) (lf 1876069)) (node (lf 3195149) (lf 9445804912619148918820) (lf 3195149) (lf 3195149))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3326241) (lf 1153029265336959044) (lf 77978150488493595035746308)) (node (lf 1351717) (lf 1134992877669023772) (lf 1351717) (lf 1351717)) (node (lf 106115557171361) (lf 806222407751811080) (lf 106115557171361) (lf 106115557171361)) (node (lf 16443547813) (lf 891789697402585100) (lf 16443547813) (lf 16443547813))) (node (node (lf 7379454317793297612932) (lf 3408231) (lf 7379454317793297612932) (lf 7379454317793297612932)) (node (lf 12550774947) (lf 1117009265485086804) (lf 12550774947) (lf 12550774947)) (node (lf 1679557) (lf 1112492472791433248) (lf 1679557) (lf 1679557)) (node (lf 140203773255855) (lf 8781532962685419290638) (lf 140203773255855) (lf 140203773255855))) (node (node (lf 88520954929289) (lf 109964250284060) (lf 88520954929289) (lf 88520954929289)) (node (lf 93696104730989123072213014) (lf 6346436652957855711262) (lf 93696104730989123072213014) (lf 93696104730989123072213014)) (node (lf 8120967193) (lf 8117197971152999383048) (lf 8120967193) (lf 8120967193)) (node (lf 2023639) (lf 120959567364166) (lf 2023639) (lf 2023639))) (node (node (lf 88521357615247) (lf 963877535526600768) (lf 88521357615247) (lf 88521357615247)) (node (lf 35738221977629) (lf 1008916279237279788) (lf 35738221977629) (lf 35738221977629)) (node (lf 140202699579551) (lf 8560289124092278980616) (lf 140202699579551) (lf 140202699579551)) (node (lf 70927023841345) (lf 8117450185926272122912) (lf 70927023841345) (lf 70927023841345)))) (node (node (node (lf 2483134469) (lf 3522871) (lf 8560280150977884684358) (lf 2483134469)) (node (lf 99517413531813) (lf 864783497096069160) (lf 99517413531813) (lf 99517413531813)) (node (lf 1613893) (lf 806234502648332300) (lf 1613893) (lf 1613893)) (node (lf 9076870068535266394310) (lf 9445732841830971326476) (lf 9076870068535266394310) (lf 9076870068535266394310))) (node (node (lf 918828892453732493) (lf 3187075) (lf 918828892453732493) (lf 918828892453732493)) (node (lf 1417357) (lf 7895963151853741735960) (lf 1417357) (lf 1417357)) (node (lf 14966972615) (lf 882808893070671932) (lf 14966972615) (lf 14966972615)) (node (lf 958563) (lf 9445732842930482954254) (lf 958563) (lf 958563))) (node (node (lf 120409073885339) (lf 878300894658461736) (lf 120409073885339) (lf 120409073885339)) (node (lf 1515577) (lf 8264916056523206393896) (lf 1515577) (lf 1515577)) (node (lf 16846119067) (lf 87970057289736) (lf 16846119067) (lf 16846119067)) (node (lf 17114833147) (lf 140752387571806) (lf 17114833147) (lf 17114833147))) (node (node (lf 8191210140627843104910) (lf 1008922877850550356) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 139100906021045) (lf 9298167918430513791028) (lf 139100906021045) (lf 139100906021045)) (node (lf 53332689952801) (lf 87970325725196) (lf 53332689952801) (lf 53332689952801)) (node (lf 8657838145) (lf 9445723845626832846880) (lf 8657838145) (lf 8657838145)))) (node (node (node (lf 9597689991) (lf 3162439) (lf 1153049056546455632) (lf 9597689991)) (node (lf 6912548903) (lf 1135001673762045996) (lf 6912548903) (lf 6912548903)) (node (lf 12027664488512300269574) (lf 891811142040076302) (lf 12027664488512300269574) (lf 12027664488512300269574)) (node (lf 128108608659657) (lf 5903651735997144842254) (lf 128108608659657) (lf 128108608659657))) (node (node (lf 79724190736521) (lf 107213659177000) (lf 79724190736521) (lf 79724190736521)) (node (lf 3154485289) (lf 8265096191712208519192) (lf 3154485289) (lf 3154485289)) (node (lf 1744981) (lf 135802974240838) (lf 1744981) (lf 1744981)) (node (lf 1859763) (lf 107762877497376) (lf 1859763) (lf 1859763))) (node (node (lf 51129505521677) (lf 954870334929666092) (lf 51129505521677) (lf 51129505521677)) (node (lf 16711688377) (lf 954873083440300072) (lf 16711688377) (lf 16711688377)) (node (lf 121510733455517) (lf 720650712538939400) (lf 121510733455517) (lf 121510733455517)) (node (lf 141304224768189) (lf 8191093043734633545754) (lf 141304224768189) (lf 141304224768189))) (node (node (lf 88521357631633) (lf 1117019164512288870) (lf 88521357631633) (lf 88521357631633)) (node (lf 9298023808194401697948) (lf 9371909865326282195008) (lf 9298023808194401697948) (lf 9298023808194401697948)) (node (lf 140752589668572) (lf 8117261023746805940236) (lf 140752589668572) (lf 140752589668572)) (node (lf 1157563659344150720) (lf 891802891542118436) (lf 1157563659344150720) (lf 1157563659344150720)))) (node (node (node (lf 84122371432583) (lf 3195229) (lf 84122371432583) (lf 84122371432583)) (node (lf 7046766601) (lf 954868683783176256) (lf 7046766601) (lf 7046766601)) (node (lf 128106595131529) (lf 2023504) (lf 128106595131529) (lf 128106595131529)) (node (lf 16980418765) (lf 7305649321597894688782) (lf 16980418765) (lf 16980418765))) (node (node (lf 2080579607) (lf 878294296514854936) (lf 2080579607) (lf 2080579607)) (node (lf 1532083) (lf 7822194192156302082076) (lf 1532083) (lf 1532083)) (node (lf 118211661586583) (lf 1112516666208354398) (lf 118211661586583) (lf 118211661586583)) (node (lf 16712114389) (lf 140748495257636) (lf 16712114389) (lf 16712114389))) (node (node (lf 990895282853224602) (lf 878304193998700596) (lf 990895282853224602) (lf 990895282853224602)) (node (lf 12819325083) (lf 9298167911833444024360) (lf 12819325083) (lf 12819325083)) (node (lf 53332690001951) (lf 8117450172732132589576) (lf 53332690001951) (lf 53332690001951)) (node (lf 141304358985919) (lf 8560280126788628873242) (lf 141304358985919) (lf 141304358985919))) (node (node (lf 123705863905425) (lf 1035911486843437080) (lf 123705863905425) (lf 123705863905425)) (node (lf 17114341567) (lf 1135030264822464608) (lf 17114341567) (lf 17114341567)) (node (lf 13134604255219359170628) (lf 8117306059743079727116) (lf 13134604255219359170628) (lf 13134604255219359170628)) (node (lf 3326221) (lf 8781532987974186729532) (lf 3326221) (lf 3326221))))) (node (node (node (node (lf 1597573) (lf 3457321) (lf 9445723865418042146884) (lf 1597573)) (node (lf 55528357437477) (lf 109961767157790) (lf 55528357437477) (lf 55528357437477)) (node (lf 869299194305118368) (lf 1112496869227397128) (lf 869299194305118368) (lf 869299194305118368)) (node (lf 1892455) (lf 9445624755439914237964) (lf 1892455) (lf 1892455))) (node (node (lf 122891) (lf 3285391) (lf 122891) (lf 122891)) (node (lf 12483657890) (lf 1144031962760986710) (lf 12483657890) (lf 12483657890)) (node (lf 1679501) (lf 1112516662047604768) (lf 1679501) (lf 1679501)) (node (lf 139654017433774) (lf 8560181040999756775438) (lf 139654017433774) (lf 139654017433774))) (node (node (lf 101165338640520) (lf 1026927927893983260) (lf 101165338640520) (lf 101165338640520)) (node (lf 1515671) (lf 7084324430306089467934) (lf 1515671) (lf 1515671)) (node (lf 6376104027) (lf 9445363544462503018504) (lf 6376104027) (lf 6376104027)) (node (lf 141303956283625) (lf 140750776959046) (lf 141303956283625) (lf 141303956283625))) (node (node (lf 122606352326807) (lf 1116999922857476160) (lf 122606352326807) (lf 122606352326807)) (node (lf 68723839311901) (lf 9298167914032467279916) (lf 68723839311901) (lf 68723839311901)) (node (lf 9371954918371161129118) (lf 78074720927756) (lf 9371954918371161129118) (lf 9371954918371161129118)) (node (lf 8658083937) (lf 9445615759235775758368) (lf 8658083937) (lf 8658083937)))) (node (node (node (lf 11074084997) (lf 3522875) (lf 8781650087062056714310) (lf 11074084997)) (node (lf 125906229469349) (lf 1035920282936459304) (lf 125906229469349) (lf 125906229469349)) (node (lf 1459221259480481796) (lf 135799081926668) (lf 1459221259480481796) (lf 1459221259480481796)) (node (lf 9076870067985174806694) (lf 84671925010446) (lf 9076870067985174806694) (lf 9076870067985174806694))) (node (node (lf 9961593097067773902854) (lf 3416479) (lf 9961593097067773902854) (lf 9961593097067773902854)) (node (lf 12684992653) (lf 900814493674995736) (lf 12684992653) (lf 12684992653)) (node (lf 14966972559) (lf 999902483382517820) (lf 14966972559) (lf 14966972559)) (node (lf 2056437) (lf 87971265249306) (lf 2056437) (lf 2056437))) (node (node (lf 981871590655615122) (lf 963877533915988008) (lf 981871590655615122) (lf 981871590655615122)) (node (lf 8120639541) (lf 900818892795314216) (lf 8120639541) (lf 8120639541)) (node (lf 53332555767837) (lf 108860778528776) (lf 53332555767837) (lf 53332555767837)) (node (lf 17114816699) (lf 6051252716781923729434) (lf 17114816699) (lf 17114816699))) (node (node (lf 18144022470681) (lf 1008923977362178134) (lf 18144022470681) (lf 18144022470681)) (node (lf 106115557138605) (lf 9150539925943575281722) (lf 106115557138605) (lf 106115557138605)) (node (lf 6510321697) (lf 108861046964236) (lf 6510321697) (lf 6510321697)) (node (lf 141304358969569) (lf 8781695102167609573408) (lf 141304358969569) (lf 141304358969569)))) (node (node (node (lf 10134610055) (lf 3342663) (lf 9445732885811436437596) (lf 10134610055)) (node (lf 11745419427) (lf 109963243552820) (lf 11745419427) (lf 11745419427)) (node (lf 118210990497927) (lf 1153019920428040206) (lf 118210990497927) (lf 118210990497927)) (node (lf 128108608430249) (lf 693632413309550606) (lf 128108608430249) (lf 128108608430249))) (node (node (lf 720655664502898824) (lf 107214867136570) (lf 720655664502898824) (lf 720655664502898824)) (node (lf 385065) (lf 9150593950447406153752) (lf 385065) (lf 385065)) (node (lf 121510330785989) (lf 1112516664597741638) (lf 121510330785989) (lf 121510330785989)) (node (lf 8389599349) (lf 122056528871456) (lf 8389599349) (lf 8389599349))) (node (node (lf 88521223397517) (lf 1116999921515298860) (lf 88521223397517) (lf 88521223397517)) (node (lf 9150449853405299277976) (lf 1035937876733116456) (lf 9150449853405299277976) (lf 9150449853405299277976)) (node (lf 123709890928797) (lf 7305649318299359805448) (lf 123709890928797) (lf 123709890928797)) (node (lf 141304224719069) (lf 882790194729222170) (lf 141304224719069) (lf 141304224719069))) (node (node (lf 106113677910169) (lf 1144050657881211000) (lf 106113677910169) (lf 106113677910169)) (node (lf 1564735) (lf 9371954901322555981888) (lf 1564735) (lf 1564735)) (node (lf 140752589652128) (lf 6936696424625011425292) (lf 140752589652128) (lf 140752589652128)) (node (lf 3514795) (lf 990882084149657636) (lf 3514795) (lf 3514795)))) (node (node (node (lf 110511187370119) (lf 3162463) (lf 110511187370119) (lf 110511187370119)) (node (lf 128104447402121) (lf 1116998270368809024) (lf 128104447402121) (lf 128104447402121)) (node (lf 127556839325832) (lf 16577790056) (lf 127556839325832) (lf 127556839325832)) (node (lf 16913301708) (lf 8781388847497343172622) (lf 16913301708) (lf 16913301708))) (node (node (lf 10268893319) (lf 954870333587488792) (lf 10268893319) (lf 10268893319)) (node (lf 64325524299813) (lf 900815593455075356) (lf 64325524299813) (lf 64325524299813)) (node (lf 1108003719927611542) (lf 1153049059969204328) (lf 1108003719927611542) (lf 1108003719927611542)) (node (lf 16980549813) (lf 122058407919676) (lf 16980549813) (lf 16980549813))) (node (node (lf 1302559) (lf 1026927929504596020) (lf 1302559) (lf 1302559)) (node (lf 1548349) (lf 6862999537914772619308) (lf 1548349) (lf 1548349)) (node (lf 105784551419033653416149022) (lf 8117459179931387346952) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (node (lf 140204578824415) (lf 8781695098869074690074) (lf 140204578824415) (lf 140204578824415))) (node (node (lf 8264866511433774596240) (lf 756690508969213980) (lf 8264866511433774596240) (lf 8264866511433774596240)) (node (lf 12819226783) (lf 1117019164847833190) (lf 12819226783) (lf 12819226783)) (node (lf 15638241507) (lf 7231970430594467725324) (lf 15638241507) (lf 15638241507)) (node (lf 3260687) (lf 8781641074365243818044) (lf 3260687) (lf 3260687))))) (node (node (node (node (lf 1335443) (lf 3375413) (lf 9445777908613570691140) (lf 1335443)) (node (lf 88255274378863047984037892) (lf 1026907586123563038) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 1153027620231119008) (lf 1112516660436992008) (lf 1153027620231119008) (lf 1153027620231119008)) (node (lf 108203214782563847118798886) (lf 1071933684510752780) (lf 108203214782563847118798886) (lf 108203214782563847118798886))) (node (node (lf 1206988890263601156) (lf 3391859) (lf 1206988890263601156) (lf 1206988890263601156)) (node (lf 3020201997) (lf 1117018061578109028) (lf 3020201997) (lf 3020201997)) (node (lf 7449747535) (lf 891811143516471332) (lf 7449747535) (lf 7449747535)) (node (lf 1056879) (lf 1044913185855504398) (lf 1056879) (lf 1056879))) (node (node (lf 32437673631771) (lf 878300893987373086) (lf 32437673631771) (lf 32437673631771)) (node (lf 1466519) (lf 8265006123018195828766) (lf 1466519) (lf 1466519)) (node (lf 14967087323) (lf 6936615357632695353352) (lf 14967087323) (lf 14967087323)) (node (lf 1153058410315284664) (lf 15972810832) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 87421577519247) (lf 117661167542358) (lf 87421577519247) (lf 87421577519247)) (node (lf 68723570745373) (lf 7084387492795500675124) (lf 68723570745373) (lf 68723570745373)) (node (lf 6510338141) (lf 7305550241306580729868) (lf 6510338141) (lf 6510338141)) (node (lf 70926889590881) (lf 990879885126402080) (lf 70926889590881) (lf 70926889590881)))) (node (node (node (lf 13221798021) (lf 3522881) (lf 9445804931310846591046) (lf 13221798021)) (node (lf 6641602578041397330052) (lf 810742500590780460) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 125908377247941) (lf 1112516660705427468) (lf 125908377247941) (lf 125908377247941)) (node (lf 57731273498665) (lf 107761669537806) (lf 57731273498665) (lf 57731273498665))) (node (node (lf 96217938927759) (lf 3383707) (lf 96217938927759) (lf 96217938927759)) (node (lf 11745419407) (lf 7896071238244798824472) (lf 11745419407) (lf 11745419407)) (node (lf 184724396580942) (lf 135802840023108) (lf 184724396580942) (lf 184724396580942)) (node (lf 2056439) (lf 10335420442) (lf 2056439) (lf 2056439))) (node (node (lf 1286173) (lf 1116999921246863400) (lf 1286173) (lf 1286173)) (node (lf 8120639513) (lf 7822257249148155150376) (lf 8120639513) (lf 8120639513)) (node (lf 12839366271999406669852) (lf 127552476479496) (lf 12839366271999406669852) (lf 12839366271999406669852)) (node (lf 70926889361469) (lf 8191075029336124031002) (lf 70926889361469) (lf 70926889361469))) (node (node (lf 53330676293663) (lf 1144031966183538774) (lf 53330676293663) (lf 53330676293663)) (node (lf 139101174472877) (lf 1144024269400817728) (lf 139101174472877) (lf 139101174472877)) (node (lf 8657838161) (lf 127552744914956) (lf 8657838161) (lf 8657838161)) (node (lf 141304224751809) (lf 7305757420083579682852) (lf 141304224751809) (lf 141304224751809)))) (node (node (node (lf 13356032135) (lf 3211601) (lf 8781695136252470034526) (lf 13356032135)) (node (lf 1384489) (lf 864793392700719162) (lf 1384489) (lf 1384489)) (node (lf 8486466157489772093634) (lf 12013830180) (lf 8486466157489772093634) (lf 8486466157489772093634)) (node (lf 136904835670185) (lf 7231844330904412749838) (lf 136904835670185) (lf 136904835670185))) (node (node (lf 87970662154376) (lf 117660831580246) (lf 87970662154376) (lf 87970662154376)) (node (lf 532525) (lf 900812294920142876) (lf 532525) (lf 532525)) (node (lf 134155184283858) (lf 120958292295760) (lf 134155184283858) (lf 134155184283858)) (node (lf 8389566565) (lf 103365099356196) (lf 8389566565) (lf 8389566565))) (node (node (lf 121506572230797) (lf 878307492130979886) (lf 121506572230797) (lf 121506572230797)) (node (lf 11585104751533025091634) (lf 7896161319033439420456) (lf 11585104751533025091634) (lf 11585104751533025091634)) (node (lf 9298167940976811344076) (lf 8781388844198808289288) (lf 9298167940976811344076) (lf 9298167940976811344076)) (node (lf 141304224522429) (lf 891797393983979546) (lf 141304224522429) (lf 141304224522429))) (node (node (lf 123708011454623) (lf 756688309945958424) (lf 123708011454623) (lf 123708011454623)) (node (lf 8523358271) (lf 1008922878186094676) (lf 8523358271) (lf 8523358271)) (node (lf 15504023779) (lf 8191075021639542636556) (lf 15504023779) (lf 15504023779)) (node (lf 3227913) (lf 8781641061171104284708) (lf 3227913) (lf 3227913)))) (node (node (node (lf 110511187370117) (lf 3318163) (lf 110511187370117) (lf 110511187370117)) (node (lf 128105521160329) (lf 117661167124566) (lf 128105521160329) (lf 128105521160329)) (node (lf 1695949) (lf 882803943590625306) (lf 1695949) (lf 1695949)) (node (lf 138553767592108) (lf 8117414147233648443406) (lf 138553767592108) (lf 138553767592108))) (node (node (lf 10671546503) (lf 1116999920173121560) (lf 10671546503) (lf 10671546503)) (node (lf 103916265447589) (lf 7084387479601361141788) (lf 103916265447589) (lf 103916265447589)) (node (lf 8120885333) (lf 5239505895649074839560) (lf 8120885333) (lf 8120885333)) (node (lf 9298276040562678857908) (lf 108864805060676) (lf 9298276040562678857908) (lf 9298276040562678857908))) (node (node (lf 52229017165847) (lf 1144021519816441908) (lf 52229017165847) (lf 52229017165847)) (node (lf 68723839311931) (lf 7084387488397454164012) (lf 68723839311931) (lf 68723839311931)) (node (lf 140202833862871) (lf 990866690986868744) (lf 140202833862871) (lf 140202833862871)) (node (lf 9445881521099734106302) (lf 738678305187987488) (lf 9445881521099734106302) (lf 9445881521099734106302))) (node (node (lf 8265006124671490523280) (lf 864776900026302492) (lf 8265006124671490523280) (lf 8265006124671490523280)) (node (lf 4362575905) (lf 9150548947436481200212) (lf 4362575905) (lf 4362575905)) (node (lf 15369789605) (lf 8781496932788888633356) (lf 15369789605) (lf 15369789605)) (node (lf 3162395) (lf 8191246189211708604484) (lf 3162395) (lf 3162395)))))) (node (node (node (node (node (lf 155655) (lf 3211553) (lf 999906875724660804) (lf 155655)) (node (lf 15235063971) (lf 1026906486611935260) (lf 15235063971) (lf 15235063971)) (node (lf 106115691421857) (lf 9372063005305799114848) (lf 106115691421857) (lf 106115691421857)) (node (lf 134705812644005) (lf 8560172032700990390284) (lf 134705812644005) (lf 134705812644005))) (node (node (lf 6198790635083801870468) (lf 3457381) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 1044936279962452104) (lf 138551888052348) (lf 1044936279962452104) (lf 1044936279962452104)) (node (lf 1794243) (lf 1112511164086730778) (lf 1794243) (lf 1794243)) (node (lf 69826438291503) (lf 8117450176030667472910) (lf 69826438291503) (lf 69826438291503))) (node (node (lf 2214797321) (lf 878300893853155356) (lf 2214797321) (lf 2214797321)) (node (lf 1098981675520925874) (lf 1135017067730141212) (lf 1098981675520925874) (lf 1098981675520925874)) (node (lf 8120967253) (lf 7231754255613330292744) (lf 8120967253) (lf 8120967253)) (node (lf 2040055) (lf 130855037943876) (lf 2040055) (lf 2040055))) (node (node (lf 52228882915343) (lf 1144021520219095098) (lf 52228882915343) (lf 52228882915343)) (node (lf 68723570860077) (lf 9150449846254446313516) (lf 68723570860077) (lf 68723570860077)) (node (lf 140202699612375) (lf 8560280116893024223240) (lf 140202699612375) (lf 140202699612375)) (node (lf 70927023841401) (lf 8117414157129253093408) (lf 70927023841401) (lf 70927023841401)))) (node (node (node (lf 872488965) (lf 3359031) (lf 1071965570347958342) (lf 872488965)) (node (lf 125905424130211) (lf 783718703803252776) (lf 125905424130211) (lf 125905424130211)) (node (lf 1630403) (lf 12013633548) (lf 1630403) (lf 1630403)) (node (lf 128108608413863) (lf 9445723834631716569100) (lf 128108608413863) (lf 128108608413863))) (node (node (lf 774704907479523460) (lf 3449251) (lf 774704907479523460) (lf 774704907479523460)) (node (lf 1417381) (lf 8264843990133075312664) (lf 1417381) (lf 1417381)) (node (lf 7449862223) (lf 1071955128611618852) (lf 7449862223) (lf 7449862223)) (node (lf 1056849) (lf 9445723835731228196878) (lf 1056849) (lf 1056849))) (node (node (lf 102815008792731) (lf 1116999920575774750) (lf 102815008792731) (lf 102815008792731)) (node (lf 2023591) (lf 8412724190796216795166) (lf 2023591) (lf 2023591)) (node (lf 16846151899) (lf 8559928836122088685576) (lf 16846151899) (lf 16846151899)) (node (lf 8389615723) (lf 140752253354076) (lf 8389615723) (lf 8389615723))) (node (node (lf 7010483411371519295630) (lf 138551888470140) (lf 7010483411371519295630) (lf 7010483411371519295630)) (node (lf 139101174472891) (lf 954873084245606452) (lf 139101174472891) (lf 139101174472891)) (node (lf 8657838175) (lf 8781289767206029213708) (lf 8657838175) (lf 8657838175)) (node (lf 8658034785) (lf 8191345248612301635616) (lf 8658034785) (lf 8658034785)))) (node (node (node (lf 1543626759) (lf 3260741) (lf 1071978764487606352) (lf 1543626759)) (node (lf 8412526040113757855876) (lf 1008900884195442732) (lf 8412526040113757855876) (lf 8412526040113757855876)) (node (lf 8412670172895966150788) (lf 806234502782550030) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 66527500738601) (lf 127552879132686) (lf 66527500738601) (lf 66527500738601))) (node (node (lf 927837190414786694) (lf 107212585435160) (lf 927837190414786694) (lf 927837190414786694)) (node (lf 131403384938639) (lf 1117002668952191000) (lf 131403384938639) (lf 131403384938639)) (node (lf 14430134419) (lf 1071964475467087940) (lf 14430134419) (lf 14430134419)) (node (lf 2056403) (lf 140747824168986) (lf 2056403) (lf 2056403))) (node (node (lf 51129237069837) (lf 878304193461829676) (lf 51129237069837) (lf 51129237069837)) (node (lf 16711622837) (lf 8265006128515753967656) (lf 16711622837) (lf 16711622837)) (node (lf 139103322218715) (lf 7305604282303086018568) (lf 139103322218715) (lf 139103322218715)) (node (lf 14020102025498824769596) (lf 7305649328194964455450) (lf 14020102025498824769596) (lf 14020102025498824769596))) (node (node (lf 10625756967207516225560) (lf 1117018065000661092) (lf 10625756967207516225560) (lf 10625756967207516225560)) (node (lf 139100905906333) (lf 8486466149786613104704) (lf 139100905906333) (lf 139100905906333)) (node (lf 123710025212065) (lf 7231817308207136849932) (lf 123710025212065) (lf 123710025212065)) (node (lf 9482770506747171569856) (lf 8191237164420267802660) (lf 9482770506747171569856) (lf 9482770506747171569856)))) (node (node (node (lf 1188972292462395396) (lf 3211609) (lf 1188972292462395396) (lf 1188972292462395396)) (node (lf 7046766629) (lf 1116994971833925690) (lf 7046766629) (lf 7046766629)) (node (lf 128106595147973) (lf 655411) (lf 128106595147973) (lf 128106595147973)) (node (lf 1117020815994978472) (lf 8781370833098833657870) (lf 1117020815994978472) (lf 1117020815994978472))) (node (node (lf 14161207443) (lf 138551552508028) (lf 14161207443) (lf 14161207443)) (node (lf 417827) (lf 6862963500321660567580) (lf 417827) (lf 417827)) (node (lf 6376054855) (lf 140754065293392) (lf 6376054855) (lf 6376054855)) (node (lf 7852433461) (lf 122056797306916) (lf 7852433461) (lf 7852433461))) (node (node (lf 121508719730829) (lf 1116999921649516590) (lf 121508719730829) (lf 121508719730829)) (node (lf 12685107355) (lf 9150548923247225389096) (lf 12685107355) (lf 12685107355)) (node (lf 9298167940976408625308) (lf 8560136001704948105224) (lf 9298167940976408625308) (lf 9298167940976408625308)) (node (lf 2089087) (lf 1071941381092147226) (lf 2089087) (lf 2089087))) (node (node (lf 123705863938193) (lf 954846693550620696) (lf 123705863938193) (lf 123705863938193)) (node (lf 12953575611) (lf 1117010368754810966) (lf 12953575611) (lf 12953575611)) (node (lf 55531981545509) (lf 7231862344203410636812) (lf 55531981545509) (lf 55531981545509)) (node (lf 3244301) (lf 7305793462074738245692) (lf 3244301) (lf 3244301))))) (node (node (node (node (lf 1106053) (lf 3195173) (lf 8191345268403510935620) (lf 1106053)) (node (lf 55528088969251) (lf 756691608480841758) (lf 55528088969251) (lf 55528088969251)) (node (lf 141300197728441) (lf 12013600776) (lf 141300197728441) (lf 141300197728441)) (node (lf 15369543845) (lf 8117459182130410602508) (lf 15369543845) (lf 15369543845))) (node (node (lf 7379454317793767399558) (lf 3424615) (lf 7379454317793767399558) (lf 7379454317793767399558)) (node (lf 102266259734690) (lf 1135023663994601556) (lf 102266259734690) (lf 102266259734690)) (node (lf 13758931085) (lf 87966299349024) (lf 13758931085) (lf 13758931085)) (node (lf 139654017630414) (lf 9445615749340171108366) (lf 139654017630414) (lf 139654017630414))) (node (node (lf 101715631349897) (lf 954870333855924252) (lf 101715631349897) (lf 101715631349897)) (node (lf 1515699) (lf 900812295054360606) (lf 1515699) (lf 1515699)) (node (lf 1549291054145634328) (lf 8190984947447971807240) (lf 1549291054145634328) (lf 1549291054145634328)) (node (lf 2039929) (lf 122059079008326) (lf 2039929) (lf 2039929))) (node (node (lf 105014166282395) (lf 1008913531800387648) (lf 105014166282395) (lf 105014166282395)) (node (lf 68723839311925) (lf 1144024268058640428) (lf 68723839311925) (lf 68723839311925)) (node (lf 9371954918371161194702) (lf 9445732839631948070920) (lf 9371954918371161194702) (lf 9371954918371161194702)) (node (lf 8658083961) (lf 8191237162221244547104) (lf 8658083961) (lf 8658083961)))) (node (node (node (lf 4630618117) (lf 3309881) (lf 8781641079862801956934) (lf 4630618117)) (node (lf 95119098552453) (lf 109962438246440) (lf 95119098552453) (lf 95119098552453)) (node (lf 55531042021381) (lf 891811141905858572) (lf 55531042021381) (lf 55531042021381)) (node (lf 9076870068535266394278) (lf 8781695091172493295628) (lf 9076870068535266394278) (lf 9076870068535266394278))) (node (node (lf 918828892453707908) (lf 3219847) (lf 918828892453707908) (lf 918828892453707908)) (node (lf 103915460010125) (lf 8264898033328603856920) (lf 103915460010125) (lf 103915460010125)) (node (lf 16040714439) (lf 1112496872717058108) (lf 16040714439) (lf 16040714439)) (node (lf 1007715) (lf 8781695092272004923406) (lf 1007715) (lf 1007715))) (node (node (lf 102815008776339) (lf 878304193193394216) (lf 102815008776339) (lf 102815008776339)) (node (lf 4362543157) (lf 7084333443002902364200) (lf 4362543157) (lf 4362543157)) (node (lf 9224371956933029675162) (lf 90169080578056) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 16980599003) (lf 130857453863016) (lf 16980599003) (lf 16980599003))) (node (node (lf 8191210140627843072142) (lf 1035944475614822484) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 103916399599773) (lf 7896071256936496496698) (lf 103916399599773) (lf 103916399599773)) (node (lf 70925010329633) (lf 90169349013516) (lf 70925010329633) (lf 70925010329633)) (node (lf 141304359002361) (lf 8560289137286418513952) (lf 141304359002361) (lf 141304359002361)))) (node (node (node (lf 10134560903) (lf 3211591) (lf 1153052355081388112) (lf 10134560903)) (node (lf 6912598055) (lf 109962840899630) (lf 6912598055) (lf 6912598055)) (node (lf 12027736546106338197510) (lf 98415820800014) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 128108608659625) (lf 6051225688587089690638) (lf 128108608659625) (lf 128108608659625))) (node (node (lf 88520417992845) (lf 107213927612460) (lf 88520417992845) (lf 88520417992845)) (node (lf 4362461229) (lf 9150539907251877609496) (lf 4362461229) (lf 4362461229)) (node (lf 5704933445) (lf 1112510067527876678) (lf 5704933445) (lf 5704933445)) (node (lf 1728691) (lf 108862389141536) (lf 1728691) (lf 1728691))) (node (node (lf 51131384602653) (lf 963877534184423468) (lf 51131384602653) (lf 51131384602653)) (node (lf 12416524441) (lf 963880282695057448) (lf 12416524441) (lf 12416524441)) (node (lf 139103053766813) (lf 8781370829800298774536) (lf 139103053766813) (lf 139103053766813)) (node (lf 16980599005) (lf 8117414153830718210074) (lf 16980599005) (lf 16980599005))) (node (node (lf 106113677910173) (lf 1135033563021803622) (lf 106113677910173) (lf 106113677910173)) (node (lf 9298023808194401632412) (lf 8486511185782886891584) (lf 9298023808194401632412) (lf 9298023808194401632412)) (node (lf 123709958095008) (lf 8191048000041778364428) (lf 123709958095008) (lf 123709958095008)) (node (lf 3162371) (lf 8117459195324550135844) (lf 3162371) (lf 3162371)))) (node (node (node (lf 92918464454791) (lf 3244381) (lf 92918464454791) (lf 92918464454791)) (node (lf 89464347826474012186542088) (lf 963875883037933632) (lf 89464347826474012186542088) (lf 89464347826474012186542088)) (node (lf 127556839325892) (lf 14765416540) (lf 127556839325892) (lf 127556839325892)) (node (lf 16980418733) (lf 738668409583337486) (lf 16980418733) (lf 16980418733))) (node (node (lf 5838725143) (lf 878296495538143256) (lf 5838725143) (lf 5838725143)) (node (lf 1466531) (lf 8264916049926136627228) (lf 1466531) (lf 1466531)) (node (lf 122609976533143) (lf 1071978769118249054) (lf 122609976533143) (lf 122609976533143)) (node (lf 16712114357) (lf 107764756545596) (lf 16712114357) (lf 16712114357))) (node (node (lf 8117414157133615939724) (lf 878307492533633076) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 138001528610971) (lf 9371954888128416448552) (lf 138001528610971) (lf 138001528610971)) (node (lf 69825498701855) (lf 8191237149027105013768) (lf 69825498701855) (lf 69825498701855)) (node (lf 141304358887647) (lf 8781641055673546145818) (lf 141304358887647) (lf 141304358887647))) (node (node (lf 123708011454617) (lf 1116976280136253464) (lf 123708011454617) (lf 123708011454617)) (node (lf 12819325103) (lf 1144037464077221984) (lf 12819325103) (lf 12819325103)) (node (lf 13134604255219359170596) (lf 8191093036038052151308) (lf 13134604255219359170596) (lf 13134604255219359170596)) (node (lf 3162383) (lf 8117459208518689669180) (lf 3162383) (lf 3162383))))) (node (node (node (node (lf 1204359) (lf 3178801) (lf 8560289157077627813956) (lf 1204359)) (node (lf 55528894308389) (lf 954849992085504030) (lf 55528894308389) (lf 55528894308389)) (node (lf 1153027620231151800) (lf 891811141637423112) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 61029942616135) (lf 990868890010124300) (lf 61029942616135) (lf 61029942616135))) (node (node (lf 221195) (lf 3441009) (lf 221195) (lf 221195)) (node (lf 12483674274) (lf 1117015862554853472) (lf 12483674274) (lf 12483674274)) (node (lf 1695823) (lf 1153057305031344160) (lf 1695823) (lf 1695823)) (node (lf 1144045712428351662) (lf 9445624756539425865742) (lf 1144045712428351662) (lf 1144045712428351662))) (node (node (lf 828750302635278472) (lf 1035935127148740636) (lf 828750302635278472) (lf 828750302635278472)) (node (lf 2023609) (lf 7895981169550786134046) (lf 2023609) (lf 2023609)) (node (lf 6241869851) (lf 78074452492296) (lf 6241869851) (lf 6241869851)) (node (lf 141303956185273) (lf 14764703824) (lf 141303956185273) (lf 141303956185273))) (node (node (lf 105014166282383) (lf 1135014321366990912) (lf 105014166282383) (lf 105014166282383)) (node (lf 33538661785629) (lf 9371954890327439704108) (lf 33538661785629) (lf 33538661785629)) (node (lf 9371954918370892693662) (lf 5903597691702104670220) (lf 9371954918370892693662) (lf 9371954918370892693662)) (node (lf 8658083905) (lf 891800692518862880) (lf 8658083905) (lf 8658083905)))) (node (node (node (lf 13221568645) (lf 3309885) (lf 9445732873716808532038) (lf 13221568645)) (node (lf 125905424130181) (lf 1116985076229275688) (lf 125905424130181) (lf 125905424130181)) (node (lf 11953940565910645915652) (lf 1112510063635562508) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 1908841) (lf 87970459942926) (lf 1908841) (lf 1908841))) (node (node (lf 9961593105863866925062) (lf 3441021) (lf 9961593105863866925062) (lf 9961593105863866925062)) (node (lf 1433647) (lf 8264916047727113371672) (lf 1433647) (lf 1433647)) (node (lf 16040714383) (lf 1071960077420576828) (lf 16040714383) (lf 16040714383)) (node (lf 2007267) (lf 90170288537626) (lf 2007267) (lf 2007267))) (node (node (lf 981886983952629915) (lf 1008913530189774888) (lf 981886983952629915) (lf 981886983952629915)) (node (lf 4362543129) (lf 8264952085320225423400) (lf 4362543129) (lf 4362543129)) (node (lf 68725987057693) (lf 9127460872) (lf 68725987057693) (lf 68725987057693)) (node (lf 16846119099) (lf 6936696432321592819738) (lf 16846119099) (lf 16846119099))) (node (node (lf 35736342749213) (lf 1035945575126450262) (lf 35736342749213) (lf 35736342749213)) (node (lf 106115557138589) (lf 954873085050912832) (lf 106115557138589) (lf 106115557138589)) (node (lf 70925010313297) (lf 9395896332) (lf 70925010313297) (lf 70925010313297)) (node (lf 141304358969537) (lf 9445777888822361391136) (lf 141304358969537) (lf 141304358969537)))) (node (node (node (lf 11208351879) (lf 3162443) (lf 8781695135152958406748) (lf 11208351879)) (node (lf 15503515811) (lf 1008905282241953844) (lf 15503515811) (lf 15503515811)) (node (lf 127007083520135) (lf 1153057303823384590) (lf 127007083520135) (lf 127007083520135)) (node (lf 136904835899593) (lf 8559982882616152113166) (lf 136904835899593) (lf 136904835899593))) (node (node (lf 79724123619464) (lf 107215269789760) (lf 79724123619464) (lf 79724123619464)) (node (lf 532527) (lf 9298167903037351002136) (lf 532527) (lf 532527)) (node (lf 134705007206597) (lf 1071965574978715718) (lf 134705007206597) (lf 134705007206597)) (node (lf 8121131109) (lf 127554087092256) (lf 8121131109) (lf 8121131109))) (node (node (lf 103914654638235) (lf 1135014320024813612) (lf 103914654638235) (lf 103914654638235)) (node (lf 1531963) (lf 1117002670025932840) (lf 1531963) (lf 1531963)) (node (lf 139103322218701) (lf 738665111048454152) (lf 139103322218701) (lf 139103322218701)) (node (lf 141304224719037) (lf 8191237158922709663770) (lf 141304224719037) (lf 141304224719037))) (node (node (lf 123705863954585) (lf 1144052856904466556) (lf 123705863954585) (lf 123705863954585)) (node (lf 4362592315) (lf 9298276011418640646208) (lf 4362592315) (lf 4362592315)) (node (lf 1859683) (lf 7231844329804901122060) (lf 1859683) (lf 1859683)) (node (lf 3547567) (lf 999889283538616356) (lf 3547567) (lf 3547567)))) (node (node (node (lf 92918464454789) (lf 3211615) (lf 92918464454789) (lf 92918464454789)) (node (lf 101716168319113) (lf 1135012668878323776) (lf 101716168319113) (lf 101716168319113)) (node (lf 127556839309448) (lf 15973376110) (lf 127556839309448) (lf 127556839309448)) (node (lf 16913301676) (lf 9445471634152094990350) (lf 16913301676) (lf 16913301676))) (node (node (lf 14429659287) (lf 963877532842246168) (lf 14429659287) (lf 14429659287)) (node (lf 93091568025198314593337380) (lf 6862999529118679597084) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 1108007568553853078) (lf 1153057309863182440) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 16443547861) (lf 127555966140476) (lf 16443547861) (lf 16443547861))) (node (node (lf 18144022454287) (lf 1035935128759353396) (lf 18144022454287) (lf 18144022454287)) (node (lf 35738222026805) (lf 7084360466799689891884) (lf 35738222026805) (lf 35738222026805)) (node (lf 105785658228184424664121374) (lf 8191246156226359771144) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (node (lf 140204578824383) (lf 9445777885523826507802) (lf 140204578824383) (lf 140204578824383))) (node (node (lf 8265006124671624773784) (lf 774704907478728732) (lf 8265006124671624773784) (lf 8265006124671624773784)) (node (lf 17114325167) (lf 1144050658216755320) (lf 17114325167) (lf 17114325167)) (node (lf 128108474425541) (lf 7305757406889440149516) (lf 128108474425541) (lf 128108474425541)) (node (lf 3326223) (lf 8781695117560772362300) (lf 3326223) (lf 3326223))))) (node (node (node (node (lf 1597587) (lf 3391797) (lf 9445804930211334963268) (lf 1597587)) (node (lf 88255274414891845003001860) (lf 1116979578671136798) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 1153027620096901280) (lf 1071955126732570632) (lf 1153027620096901280) (lf 1153027620096901280)) (node (lf 108203214782563847118569510) (lf 1152998479011381260) (lf 108203214782563847118569510) (lf 108203214782563847118569510))) (node (node (lf 1206988891270258698) (lf 3252619) (lf 1206988891270258698) (lf 1206988891270258698)) (node (lf 4094009357) (lf 1135043455203901560) (lf 4094009357) (lf 4094009357)) (node (lf 5436465167) (lf 98417297195044) (lf 5436465167) (lf 5436465167)) (node (lf 909393) (lf 1152999578523009038) (lf 909393) (lf 909393))) (node (node (lf 85232590831888008332066826) (lf 878307491057238046) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 1564839) (lf 1144024267119116318) (lf 1564839) (lf 1564839)) (node (lf 14832853203) (lf 7231763262812585050120) (lf 14832853203) (lf 14832853203)) (node (lf 1121531563521933496) (lf 17180917840) (lf 1121531563521933496) (lf 1121531563521933496))) (node (node (lf 122606218076311) (lf 123158725681248) (lf 122606218076311) (lf 122606218076311)) (node (lf 95509714830349899516968988) (lf 9297996781644673400884) (lf 95509714830349899516968988) (lf 95509714830349899516968988)) (node (lf 53332690051153) (lf 639588118269378572) (lf 53332690051153) (lf 53332690051153)) (node (lf 70926889590849) (lf 999887084515360800) (lf 70926889590849) (lf 70926889590849)))) (node (node (node (lf 882795696314450053) (lf 3547567) (lf 999920069864292432) (lf 882795696314450053)) (node (lf 8412526040113757855906) (lf 837764098355052588) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 125908377182341) (lf 1071955127001006092) (lf 125908377182341) (lf 125908377182341)) (node (lf 8121032807) (lf 108861181181966) (lf 8121032807) (lf 8121032807))) (node (node (lf 113810124972175) (lf 3408255) (lf 113810124972175) (lf 113810124972175)) (node (lf 16040452263) (lf 8265006119719660945432) (lf 16040452263) (lf 16040452263)) (node (lf 14430150867) (lf 999906881429028932) (lf 14430150867) (lf 14430150867)) (node (lf 2023651) (lf 120956614574106) (lf 2023651) (lf 2023651))) (node (node (lf 18143888236557) (lf 1135014319756378152) (lf 18143888236557) (lf 18143888236557)) (node (lf 94300641436780481642561560) (lf 8264979106917989695528) (lf 94300641436780481642561560) (lf 94300641436780481642561560)) (node (lf 12839492374438441861148) (lf 130851011411976) (lf 12839492374438441861148) (lf 12839492374438441861148)) (node (lf 14020102025499227619420) (lf 8560009910810986151962) (lf 14020102025499227619420) (lf 14020102025499227619420))) (node (node (lf 35736342732825) (lf 1035951072684589152) (lf 35736342732825) (lf 35736342732825)) (node (lf 139101174472861) (lf 7896161332227578953792) (lf 139101174472861) (lf 139101174472861)) (node (lf 6510223393) (lf 130851279847436) (lf 6510223393) (lf 6510223393)) (node (lf 141304224555201) (lf 8117414159328276348964) (lf 141304224555201) (lf 141304224555201)))) (node (node (node (lf 7305658333200028598407) (lf 3244369) (lf 9445777922907221852254) (lf 7305658333200028598407)) (node (lf 2751782949) (lf 109963646206010) (lf 2751782949) (lf 2751782949)) (node (lf 7896134315035445444742) (lf 12617932860) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 1117020816129425608) (lf 720654011073822734) (lf 1117020816129425608) (lf 1117020816129425608))) (node (node (lf 1812127763) (lf 123158389719136) (lf 1812127763) (lf 1812127763)) (node (lf 532521) (lf 8264898035527627112476) (lf 532521) (lf 532521)) (node (lf 134154714497220) (lf 135804450734160) (lf 134154714497220) (lf 134154714497220)) (node (lf 8389566549) (lf 107763145932836) (lf 8389566549) (lf 8389566549))) (node (node (lf 121508719730843) (lf 109964250431534) (lf 121508719730843) (lf 121508719730843)) (node (lf 94905178124558541550665754) (lf 8265096200508301541416) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 8265136760400524181660) (lf 9445471630853560107016) (lf 8265136760400524181660) (lf 8265136760400524181660)) (node (lf 16980549853) (lf 8560181047596826542106) (lf 16980549853) (lf 16980549853))) (node (node (lf 88521223381137) (lf 774702708455473176) (lf 88521223381137) (lf 88521223381137)) (node (lf 4228341791) (lf 1117009269243183188) (lf 4228341791) (lf 4228341791)) (node (lf 15369789603) (lf 8560009903114404757516) (lf 15369789603) (lf 15369789603)) (node (lf 3293449) (lf 9445723847825856102436) (lf 3293449) (lf 3293449)))) (node (node (node (lf 92919001391241) (lf 3342687) (lf 92919001391241) (lf 92919001391241)) (node (lf 828755251310133384) (lf 123158725263456) (lf 828755251310133384) (lf 828755251310133384)) (node (lf 1679555) (lf 891811142845382682) (lf 1679555) (lf 1679555)) (node (lf 1957999) (lf 8560136005003482988558) (lf 1957999) (lf 1957999))) (node (node (lf 14429708439) (lf 1135014318682636312) (lf 14429708439) (lf 14429708439)) (node (lf 134702591025317) (lf 900825489059872796) (lf 134702591025317) (lf 134702591025317)) (node (lf 5839167513) (lf 76974940848136) (lf 5839167513) (lf 5839167513)) (node (lf 991351) (lf 13153992772) (lf 991351) (lf 991351))) (node (node (lf 34636831121423) (lf 878307492936286266) (lf 34636831121423) (lf 34636831121423)) (node (lf 33539064504365) (lf 9297996777246626889772) (lf 33539064504365) (lf 33539064504365)) (node (lf 123710025162911) (lf 999873890375827464) (lf 123710025162911) (lf 123710025162911)) (node (lf 9445881521099733975230) (lf 8117306070738196004896) (lf 9445881521099733975230) (lf 9445881521099733975230))) (node (node (lf 1335331) (lf 109961632940060) (lf 1335331) (lf 1335331)) (node (lf 8657575997) (lf 9150593983432754987092) (lf 8657575997) (lf 8657575997)) (node (lf 16443580645) (lf 7305793435686459179020) (lf 16443580645) (lf 16443580645)) (node (lf 3195163) (lf 8560181070686570725444) (lf 3195163) (lf 3195163)))))) (node (node (node (node (node (lf 286727) (lf 3244321) (lf 1044942872669454404) (lf 286727)) (node (lf 1368227) (lf 1035913685866692636) (lf 1368227) (lf 1368227)) (node (lf 141300197744829) (lf 9372081019704308629600) (lf 141300197744829) (lf 141300197744829)) (node (lf 128108474179749) (lf 8781532961585907662860) (lf 128108474179749) (lf 128108474179749))) (node (node (lf 7379382255801213173892) (lf 3539301) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 11745468579) (lf 139651399680126) (lf 11745468579) (lf 11745468579)) (node (lf 119860593524930) (lf 1112516661644951578) (lf 119860593524930) (lf 119860593524930)) (node (lf 140203773452495) (lf 8191237152325639897102) (lf 140203773452495) (lf 140203773452495))) (node (node (lf 3825475609) (lf 878304192388087836) (lf 3825475609) (lf 3825475609)) (node (lf 1098979476296319140) (lf 1144024266984898588) (lf 1098979476296319140) (lf 1098979476296319140)) (node (lf 6510256153) (lf 7305541231908302716936) (lf 6510256153) (lf 6510256153)) (node (lf 2089207) (lf 140750642741316) (lf 2089207) (lf 2089207))) (node (node (lf 86441664369572614550798358) (lf 109964250579008) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (node (lf 68723570860061) (lf 9298023798844391161900) (lf 68723570860061) (lf 68723570860061)) (node (lf 140202699612319) (lf 8781641045777941495816) (lf 140202699612319) (lf 140202699612319)) (node (lf 8658083965) (lf 8560136014899087638560) (lf 8658083965) (lf 8658083965)))) (node (node (node (lf 2483101701) (lf 3408183) (lf 1153030364848586822) (lf 2483101701)) (node (lf 125905692565667) (lf 810740301567524904) (lf 125905692565667) (lf 125905692565667)) (node (lf 1728707) (lf 9396215820) (lf 1728707) (lf 1728707)) (node (lf 131407143526599) (lf 8560289126291302236172) (lf 131407143526599) (lf 131407143526599))) (node (node (lf 918820095555379332) (lf 3473785) (lf 918820095555379332) (lf 918820095555379332)) (node (lf 12684992653) (lf 900812294651707416) (lf 12684992653) (lf 12684992653)) (node (lf 6375989263) (lf 1153019921904435236) (lf 6375989263) (lf 6375989263)) (node (lf 1657395038999347280) (lf 8560289127390813863950) (lf 1657395038999347280) (lf 1657395038999347280))) (node (node (lf 120407194837147) (lf 1144021518340046878) (lf 120407194837147) (lf 120407194837147)) (node (lf 2023575) (lf 7084324435803647606824) (lf 2023575) (lf 2023575)) (node (lf 14967070875) (lf 9445372551661757775880) (lf 14967070875) (lf 14967070875)) (node (lf 8389615675) (lf 127558247841886) (lf 8389615675) (lf 8389615675))) (node (node (lf 8191075032088930599054) (lf 139651400097918) (lf 8191075032088930599054) (lf 8191075032088930599054)) (node (lf 103916399665325) (lf 1008916279774150708) (lf 103916399665325) (lf 103916399665325)) (node (lf 6510338081) (lf 9445372553860781031436) (lf 6510338081) (lf 6510338081)) (node (lf 8658034753) (lf 8560280130087163756576) (lf 8658034753) (lf 8658034753)))) (node (node (node (lf 4764852231) (lf 3293509) (lf 1153043558988234832) (lf 4764852231)) (node (lf 1368103) (lf 1035922481959714860) (lf 1368103) (lf 1368103)) (node (lf 1630279) (lf 846775145766289422) (lf 1630279) (lf 1630279)) (node (lf 8121032745) (lf 130851414065166) (lf 8121032745) (lf 8121032745))) (node (node (lf 927837191354318991) (lf 107212853870620) (lf 927837191354318991) (lf 927837191354318991)) (node (lf 131404458745999) (lf 1144024266716463128) (lf 131404458745999) (lf 131404458745999)) (node (lf 14698569875) (lf 1112519962998456388) (lf 14698569875) (lf 14698569875)) (node (lf 2056371) (lf 90170691190816) (lf 2056371) (lf 2056371))) (node (node (lf 51131384569883) (lf 878307491996762156) (lf 51131384569883) (lf 51131384569883)) (node (lf 12953526441) (lf 9150449844055423057960) (lf 12953526441) (lf 12953526441)) (node (lf 123709890977949) (lf 8117261021547782684680) (lf 123709890977949) (lf 123709890977949)) (node (lf 17249050875) (lf 738675006653104154) (lf 17249050875) (lf 17249050875))) (node (node (lf 10625756967207516209176) (lf 1135032463510175844) (lf 10625756967207516209176) (lf 10625756967207516209176)) (node (lf 7084401006900703232156) (lf 9150548936441364922432) (lf 7084401006900703232156) (lf 7084401006900703232156)) (node (lf 141302345490593) (lf 7305604284502109274124) (lf 141302345490593) (lf 141302345490593)) (node (lf 1157564759124213952) (lf 8781532974780047196196) (lf 1157564759124213952) (lf 1157564759124213952)))) (node (node (node (lf 1188972293469052934) (lf 3277145) (lf 1188972293469052934) (lf 1188972293469052934)) (node (lf 31338833158153) (lf 1135009370343440442) (lf 31338833158153) (lf 31338833158153)) (node (lf 110514274869385) (lf 1466448) (lf 110514274869385) (lf 110514274869385)) (node (lf 8255299691) (lf 9445453619753585475598) (lf 8255299691) (lf 8255299691))) (node (node (lf 14161240211) (lf 139651064135806) (lf 14161240211) (lf 14161240211)) (node (lf 417811) (lf 7084324429206577840156) (lf 417811) (lf 417811)) (node (lf 122609976631495) (lf 1112516666074136668) (lf 122609976631495) (lf 122609976631495)) (node (lf 16980582645) (lf 127554355527716) (lf 16980582645) (lf 16980582645))) (node (node (lf 846764701413228684) (lf 1135014320159031342) (lf 846764701413228684) (lf 846764701413228684)) (node (lf 16845873339) (lf 8412724196293774934056) (lf 16845873339) (lf 16845873339)) (node (lf 1826911) (lf 7305793433487435923464) (lf 1826911) (lf 1826911)) (node (lf 115457138711704186634747966) (lf 1153006175592775706) (lf 115457138711704186634747966) (lf 115457138711704186634747966))) (node (node (lf 123708011454621) (lf 963853892805378072) (lf 123708011454621) (lf 123708011454621)) (node (lf 12953575599) (lf 1144031966519083094) (lf 12953575599) (lf 12953575599)) (node (lf 57731139018789) (lf 7305649320498383061004) (lf 57731139018789) (lf 57731139018789)) (node (lf 3260685) (lf 8117450201319434911804) (lf 3260685) (lf 3260685))))) (node (node (node (node (lf 1204357) (lf 3227941) (lf 8560280149878373056580) (lf 1204357)) (node (lf 55528894275619) (lf 774706006990356510) (lf 55528894275619) (lf 55528894275619)) (node (lf 141300197728417) (lf 1112479277041090568) (lf 141300197728417) (lf 141300197728417)) (node (lf 134705543946405) (lf 8191246158425383026700) (lf 134705543946405) (lf 134705543946405))) (node (node (lf 7379454317793767399556) (lf 3539303) (lf 7379454317793767399556) (lf 7379454317793767399556)) (node (lf 11678351522) (lf 1008923973939626070) (lf 11678351522) (lf 11678351522)) (node (lf 1810637) (lf 98417028759584) (lf 1810637) (lf 1810637)) (node (lf 139654017630382) (lf 8117459183229922230286) (lf 139654017630382) (lf 139654017630382))) (node (node (lf 87971199107208) (lf 963877533110681628) (lf 87971199107208) (lf 87971199107208)) (node (lf 1564857) (lf 7822176178857304195102) (lf 1564857) (lf 1564857)) (node (lf 1549304248956256280) (lf 8559919828922833928200) (lf 1549304248956256280) (lf 1549304248956256280)) (node (lf 8658034793) (lf 127556637229126) (lf 8658034793) (lf 8658034793))) (node (node (lf 122606352326811) (lf 1026927930309902400) (lf 122606352326811) (lf 122606352326811)) (node (lf 35738221912093) (lf 8265105209906579554348) (lf 35738221912093) (lf 35738221912093)) (node (lf 8265145767599913156766) (lf 9445777875628221857800) (lf 8265145767599913156766) (lf 8265145767599913156766)) (node (lf 70927023808609) (lf 8560172043696106668064) (lf 70927023808609) (lf 70927023808609)))) (node (node (node (lf 4630814725) (lf 3359035) (lf 9445723866517553774662) (lf 4630814725)) (node (lf 125905692598437) (lf 1008898685172187176) (lf 125905692598437) (lf 125905692598437)) (node (lf 1459221260487139394) (lf 1112497969007476748) (lf 1459221260487139394) (lf 1459221260487139394)) (node (lf 9076843046387410583718) (lf 9445777877827245113356) (lf 9076843046387410583718) (lf 9076843046387410583718))) (node (node (lf 1171471) (lf 3375485) (lf 1171471) (lf 1171471)) (node (lf 12684992677) (lf 9150341748868272947224) (lf 12684992677) (lf 12684992677)) (node (lf 13893165199) (lf 1112497972228702268) (lf 13893165199) (lf 13893165199)) (node (lf 111830139851395718072385586) (lf 9445777878926756741134) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 120409073901723) (lf 878307491728326696) (lf 120409073901723) (lf 120409073901723)) (node (lf 3825639465) (lf 900815594260381736) (lf 3825639465) (lf 3825639465)) (node (lf 1810525) (lf 103363220307976) (lf 1810525) (lf 1810525)) (node (lf 16980598971) (lf 140753058660456) (lf 16980598971) (lf 16980598971))) (node (node (lf 8191210140077751713934) (lf 1117009268907638868) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 139100906021037) (lf 9298023806540972556346) (lf 139100906021037) (lf 139100906021037)) (node (lf 6510321745) (lf 103363488743436) (lf 6510321745) (lf 6510321745)) (node (lf 141304359002337) (lf 8781650066171335786528) (lf 141304359002337) (lf 141304359002337)))) (node (node (node (lf 11208302727) (lf 3227975) (lf 8560289170271767347292) (lf 11208302727)) (node (lf 11745435815) (lf 837768496401563700) (lf 11745435815) (lf 11745435815)) (node (lf 12027736550504384708614) (lf 999897533097164814) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 136904835915977) (lf 7231817309306648477710) (lf 136904835915977) (lf 136904835915977))) (node (node (lf 88520417992841) (lf 107214061830190) (lf 88520417992841) (lf 88520417992841)) (node (lf 385069) (lf 8265105198911463276568) (lf 385069) (lf 385069)) (node (lf 6241820741) (lf 1112511167039520838) (lf 6241820741) (lf 6241820741)) (node (lf 9224480056518695862450) (lf 10738073632) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 51131384569869) (lf 1008913530458210348) (lf 51131384569869) (lf 51131384569869)) (node (lf 16711622825) (lf 1008916278968844328) (lf 16711622825) (lf 16711622825)) (node (lf 123709890928845) (lf 6936714436824497684488) (lf 123709890928845) (lf 123709890928845)) (node (lf 16980598973) (lf 8560136011600552755226) (lf 16980598973) (lf 16980598973))) (node (node (lf 123705863954589) (lf 1144040762276560998) (lf 123705863954589) (lf 123705863954589)) (node (lf 9298010295745849426076) (lf 9150593972437638709312) (lf 9298010295745849426076) (lf 9298010295745849426076)) (node (lf 1153045214564941984) (lf 8559982881516640485388) (lf 1153045214564941984) (lf 1153045214564941984)) (node (lf 3195139) (lf 8191246171619522560036) (lf 3195139) (lf 3195139)))) (node (node (node (lf 110510650499207) (lf 3277149) (lf 110510650499207) (lf 110510650499207)) (node (lf 92919941079177) (lf 1008911879311720512) (lf 92919941079177) (lf 92919941079177)) (node (lf 110514207752328) (lf 14899634270) (lf 110514207752328) (lf 110514207752328)) (node (lf 15369609389) (lf 8117306060842591354894) (lf 15369609389) (lf 15369609389))) (node (node (lf 10268893331) (lf 878307490654584856) (lf 10268893331) (lf 10268893331)) (node (lf 1466515) (lf 8486276978811053899804) (lf 1466515) (lf 1466515)) (node (lf 1108007568553951430) (lf 1153057309192093790) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 16980549861) (lf 12617121852) (lf 16980549861) (lf 16980549861))) (node (node (lf 990895282651873420) (lf 109964250480692) (lf 990895282651873420) (lf 990895282651873420)) (node (lf 16845856923) (lf 9298275998224501112872) (lf 16845856923) (lf 16845856923)) (node (lf 69825364418591) (lf 8560172030501967134728) (lf 69825364418591) (lf 69825364418591)) (node (lf 141304358887615) (lf 8560289133987883630618) (lf 141304358887615) (lf 141304358887615))) (node (node (lf 123708011454609) (lf 1134990678645768216) (lf 123708011454609) (lf 123708011454609)) (node (lf 12819325087) (lf 1117018065336205412) (lf 12819325087) (lf 12819325087)) (node (lf 13134550210374361710628) (lf 8781388846397831544844) (lf 13134550210374361710628) (lf 13134550210374361710628)) (node (lf 3211535) (lf 8560181066288524214332) (lf 3211535) (lf 3211535))))) (node (node (node (node (lf 1335431) (lf 3211569) (lf 8781650085962545086532) (lf 1335431)) (node (lf 55528894341157) (lf 963857191340261406) (lf 55528894341157) (lf 55528894341157)) (node (lf 9445602264933595545760) (lf 1112510063367127048) (lf 9445602264933595545760) (lf 9445602264933595545760)) (node (lf 57731273252903) (lf 999876089399083020) (lf 57731273252903) (lf 57731273252903))) (node (node (lf 1155085) (lf 3457393) (lf 1155085) (lf 1155085)) (node (lf 1417261) (lf 1135030261064368224) (lf 1417261) (lf 1417261)) (node (lf 5436465223) (lf 882803944261713956) (lf 5436465223) (lf 5436465223)) (node (lf 7449944145) (lf 990869989521752078) (lf 7449944145) (lf 7449944145))) (node (node (lf 101165808427144) (lf 1116999920441557020) (lf 101165808427144) (lf 101165808427144)) (node (lf 1564851) (lf 8264916051025648255006) (lf 1564851) (lf 1564851)) (node (lf 8255168603) (lf 5903597689503081414664) (lf 8255168603) (lf 8255168603)) (node (lf 1153058410315284712) (lf 14898937936) (lf 1153058410315284712) (lf 1153058410315284712))) (node (node (lf 122606352326799) (lf 1144021520621748288) (lf 122606352326799) (lf 122606352326799)) (node (lf 68723570810925) (lf 9372062976718496792620) (lf 68723570810925) (lf 68723570810925)) (node (lf 9371950412022486253726) (lf 6051171644292049518604) (lf 9371950412022486253726) (lf 9371950412022486253726)) (node (lf 70927023611969) (lf 8560181050895361425440) (lf 70927023611969) (lf 70927023611969)))) (node (node (node (lf 11074117765) (lf 3350935) (lf 8781695123058330501190) (lf 11074117765)) (node (lf 125906229502117) (lf 1134999474738790440) (lf 125906229502117) (lf 125906229502117)) (node (lf 117111747322053) (lf 999897532962947084) (lf 117111747322053) (lf 117111747322053)) (node (lf 7047274597) (lf 90169483231246) (lf 7047274597) (lf 7047274597))) (node (node (lf 9961593105864873598986) (lf 3539325) (lf 9961593105864873598986) (lf 9961593105864873598986)) (node (lf 3154436111) (lf 900818891721572376) (lf 3154436111) (lf 3154436111)) (node (lf 1071978770998018190) (lf 1112497972765573188) (lf 1071978770998018190) (lf 1071978770998018190)) (node (lf 2007251) (lf 103364428267546) (lf 2007251) (lf 2007251))) (node (node (lf 981886983818403986) (lf 1026927928699289640) (lf 981886983818403986) (lf 981886983818403986)) (node (lf 8120705081) (lf 7084387486198430908456) (lf 8120705081) (lf 8120705081)) (node (lf 68725718556701) (lf 120955406614536) (lf 68725718556701) (lf 68725718556701)) (node (lf 1144052860663316666) (lf 720660608143589402) (lf 1144052860663316666) (lf 1144052860663316666))) (node (node (lf 35736342749209) (lf 1117010368419266646) (lf 35736342749209) (lf 35736342749209)) (node (lf 139101174472885) (lf 1008916280579457088) (lf 139101174472885) (lf 139101174472885)) (node (lf 53332555735073) (lf 120955675049996) (lf 53332555735073) (lf 53332555735073)) (node (lf 141304358772929) (lf 9445804910420125663264) (lf 141304358772929) (lf 141304358772929)))) (node (node (node (lf 13355835527) (lf 3195211) (lf 9445777921807710224476) (lf 13355835527)) (node (lf 11745419399) (lf 1035926880006225972) (lf 11745419399) (lf 11745419399)) (node (lf 127008023109831) (lf 12013748250) (lf 127008023109831) (lf 127008023109831)) (node (lf 136904835899561) (lf 6051252710184853962766) (lf 136904835899561) (lf 136904835899561))) (node (node (lf 87970662170764) (lf 13423370384) (lf 87970662170764) (lf 87970662170764)) (node (lf 4362444841) (lf 6420223628153316507676) (lf 4362444841) (lf 4362444841)) (node (lf 1098999269653364932) (lf 1112519963132674118) (lf 1098999269653364932) (lf 1098999269653364932)) (node (lf 8121131093) (lf 130852622024736) (lf 8121131093) (lf 8121131093))) (node (node (lf 121506840682651) (lf 1144021519279570988) (lf 121506840682651) (lf 121506840682651)) (node (lf 34638710399003) (lf 1135017068535447592) (lf 34638710399003) (lf 34638710399003)) (node (lf 139103322218653) (lf 8117306057544056471560) (lf 139103322218653) (lf 139103322218653)) (node (lf 17249050845) (lf 8560172040397571784730) (lf 17249050845) (lf 17249050845))) (node (node (lf 106113677910161) (lf 702645114417414168) (lf 106113677910161) (lf 106113677910161)) (node (lf 4362592303) (lf 9372062987713613070400) (lf 4362592303) (lf 4362592303)) (node (lf 6913040483) (lf 720652911562194956) (lf 6913040483) (lf 6913040483)) (node (lf 3178761) (lf 1153011673150914596) (lf 3178761) (lf 3178761)))) (node (node (node (lf 110510650499205) (lf 3244383) (lf 110510650499205) (lf 110510650499205)) (node (lf 128105521160357) (lf 1144019868133081152) (lf 128105521160357) (lf 128105521160357)) (node (lf 745551) (lf 16577839214) (lf 745551) (lf 745551)) (node (lf 15302492332) (lf 7231970431693979353102) (lf 15302492332) (lf 15302492332))) (node (node (lf 10671546515) (lf 1008913529116033048) (lf 10671546515) (lf 10671546515)) (node (lf 11363716799950966136882) (lf 7084360458003596869660) (lf 11363716799950966136882) (lf 11363716799950966136882)) (node (lf 9076798001593970114710) (lf 1153052358504087662) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 16443547829) (lf 130854501072956) (lf 16443547829) (lf 16443547829))) (node (node (lf 52229017165851) (lf 1116999922052169780) (lf 52229017165851) (lf 52229017165851)) (node (lf 35738222026797) (lf 8264952087519248678956) (lf 35738222026797) (lf 35738222026797)) (node (lf 140202833862875) (lf 8560181037701221892104) (lf 140202833862875) (lf 140202833862875)) (node (lf 140203773386943) (lf 6936714450018637217824) (lf 140203773386943) (lf 140203773386943))) (node (node (lf 8265006124671624773776) (lf 810733704497758236) (lf 8265006124671624773776) (lf 8265006124671624773776)) (node (lf 17114325151) (lf 1144052857240010876) (lf 17114325151) (lf 17114325151)) (node (lf 128108474425509) (lf 8117414146134136815628) (lf 128108474425509) (lf 128108474425509)) (node (lf 3391763) (lf 891820483728162884) (lf 3391763) (lf 3391763))))) (node (node (node (node (lf 1597603) (lf 3473717) (lf 990900775847329862) (lf 1597603)) (node (lf 88255274414894044026257412) (lf 1134993977180651550) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 565315) (lf 1153019920025387016) (lf 565315) (lf 565315)) (node (lf 131407277777123) (lf 8191345237617185357836) (lf 131407277777123) (lf 131407277777123))) (node (node (lf 9887652997285959254020) (lf 3375481) (lf 9887652997285959254020) (lf 9887652997285959254020)) (node (lf 33538124849165) (lf 1144050654458658936) (lf 33538124849165) (lf 33538124849165)) (node (lf 6375989319) (lf 1112510065246175268) (lf 6375989319) (lf 6375989319)) (node (lf 8657903697) (lf 8191345238716696985614) (lf 8657903697) (lf 8657903697))) (node (node (lf 85232590957989897477251082) (lf 954870333990141982) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 1564823) (lf 7896161313535881281566) (lf 1564823) (lf 1564823)) (node (lf 16846135515) (lf 7305550239107557474312) (lf 16846135515) (lf 16846135515)) (node (lf 1153058410315186360) (lf 122060555403356) (lf 1153058410315186360) (lf 1153058410315186360))) (node (node (lf 122606218076303) (lf 125357748936804) (lf 122606218076303) (lf 122606218076303)) (node (lf 106115557187765) (lf 7896071253637961613364) (lf 106115557187765) (lf 106115557187765)) (node (lf 70925010329693) (lf 8117206980551277395980) (lf 70925010329693) (lf 70925010329693)) (node (lf 8658067553) (lf 1044923081460154400) (lf 8658067553) (lf 8658067553)))) (node (node (node (lf 1105927) (lf 3178821) (lf 1044956066809086032) (lf 1105927)) (node (lf 8412490009117514285188) (lf 864785696119324716) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 8412670172896167502018) (lf 1153019920293822476) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 7047274537) (lf 9530114062) (lf 7047274537) (lf 7047274537))) (node (node (lf 113811198713999) (lf 3441023) (lf 113811198713999) (lf 113811198713999)) (node (lf 12819226767) (lf 954873082366558232) (lf 12819226767) (lf 12819226767)) (node (lf 14698586323) (lf 1112511166905303108) (lf 14698586323) (lf 14698586323)) (node (lf 2023635) (lf 122056126218266) (lf 2023635) (lf 2023635))) (node (node (lf 33537319477275) (lf 1144021519011135528) (lf 33537319477275) (lf 33537319477275)) (node (lf 12953526453) (lf 900825489865179176) (lf 12953526453) (lf 12953526453)) (node (lf 12839492372788973043740) (lf 140746616209416) (lf 12839492372788973043740) (lf 12839492372788973043740)) (node (lf 14020102025499227619388) (lf 8781370839695903424538) (lf 14020102025499227619388) (lf 14020102025499227619388))) (node (node (lf 53330676293661) (lf 1117015865977405536) (lf 53330676293661) (lf 53330676293661)) (node (lf 103915996946589) (lf 8265096213702441074752) (lf 103915996946589) (lf 103915996946589)) (node (lf 8657838113) (lf 140746884644876) (lf 8657838113) (lf 8657838113)) (node (lf 141303956119745) (lf 7305793448880598712356) (lf 141303956119745) (lf 141303956119745)))) (node (node (node (lf 1122313) (lf 3260753) (lf 9445804944504986124382) (lf 1122313)) (node (lf 2751782921) (lf 954865385248292922) (lf 2751782921) (lf 2751782921)) (node (lf 8486430125394151096454) (lf 13154803780) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 1117020816129425576) (lf 8117288046444081840142) (lf 1117020816129425576) (lf 1117020816129425576))) (node (node (lf 5570256915) (lf 125357412974692) (lf 5570256915) (lf 5570256915)) (node (lf 1369129474180087848) (lf 8486258964412544385052) (lf 1369129474180087848) (lf 1369129474180087848)) (node (lf 1098999269653364932) (lf 122057803939920) (lf 1098999269653364932) (lf 1098999269653364932)) (node (lf 8389566517) (lf 108862657576996) (lf 8389566517) (lf 8389566517))) (node (node (lf 103914654638221) (lf 954870335063883822) (lf 103914654638221) (lf 103914654638221)) (node (lf 12819341499) (lf 9150539916047970631720) (lf 12819341499) (lf 12819341499)) (node (lf 9298167940976811344028) (lf 7231970428395444469768) (lf 9298167940976811344028) (lf 9298167940976811344028)) (node (lf 16980549821) (lf 990876586591518746) (lf 16980549821) (lf 16980549821))) (node (node (lf 106113677893785) (lf 783709907710230552) (lf 106113677893785) (lf 106113677893785)) (node (lf 8523341883) (lf 1144030867007455316) (lf 8523341883) (lf 8523341883)) (node (lf 15504007331) (lf 8781370831999322030092) (lf 15504007331) (lf 15504007331)) (node (lf 3326217) (lf 8781650068370359042084) (lf 3326217) (lf 3326217)))) (node (node (node (lf 110511187435657) (lf 3514795) (lf 110511187435657) (lf 110511187435657)) (node (lf 1044936279962468516) (lf 125357748519012) (lf 1044936279962468516) (lf 1044936279962468516)) (node (lf 1794253) (lf 98416626106394) (lf 1794253) (lf 1794253)) (node (lf 8523735143) (lf 8781496933888400261134) (lf 8523735143) (lf 8523735143))) (node (node (lf 14429642887) (lf 878288799225069596) (lf 14429642887) (lf 14429642887)) (node (lf 134702859460773) (lf 8412580074508629049372) (lf 134702859460773) (lf 134702859460773)) (node (lf 8120967255) (lf 5682227753418909384712) (lf 8120967255) (lf 8120967255)) (node (lf 1040503) (lf 120959433146436) (lf 1040503) (lf 1040503))) (node (node (lf 52229017165839) (lf 109964250529850) (lf 52229017165839) (lf 52229017165839)) (node (lf 33539064504349) (lf 7822284272944942678060) (lf 33539064504349) (lf 33539064504349)) (node (lf 140202833862863) (lf 1044909887320621064) (lf 140202833862863) (lf 140202833862863)) (node (lf 9445881518900173848766) (lf 8191093047033168429088) (lf 9445881518900173848766) (lf 9445881518900173848766))) (node (node (lf 2617548835) (lf 954848892573876252) (lf 2617548835) (lf 2617548835)) (node (lf 4362543137) (lf 9150593984532266614870) (lf 4362543137) (lf 4362543137)) (node (lf 15638241477) (lf 882782498147827724) (lf 15638241477) (lf 15638241477)) (node (lf 3490077) (lf 8781541999571487998020) (lf 3490077) (lf 3490077)))))))
set_option maxRecDepth 524288 in
private def p34538 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x477e161828ea3bb0c4c20944f38e1613ca8edc10500c5476615191d784060a4a446c8a5111947566da814f1e29474e1359092a3a3005c11f51cf802e08ea8d6c2c32359473609f8dc8a39704fc75d51c98b6614ea8e3c10500cd4716435885aa38705ac05351bd891246f23edc34908260c7c0894069913a1f6c033c0690002019a8e0c4cf221546fe18f8412a37b108c24351098e1644228ddc841100946e61048020a36f0d4419451b58096032c06251b385861a4a896c51b2259202e41b880aa363065c8b451af87f6070a8d6c295002e03228d5d15d06521c543e551a9a06640942529020a067126c24c9032a34f149424351a5803a121a8d1c527026946861048294a2d3171c8b4519f8eee164a8cec76d0d25466e37886cea31700dc8c5519988521b3a8cbc2a321914656101823aa31f054c8c780a6a3270d2420951918b3e14f28c7c47f026546360078136a31300dc10191888fd720dc3f5518b854602b2404c893101121ae456886aa3130a8c11d51878096036a8c2c51b0eda170c2c95183858643228c0c04b0196030a8bfc04b019e030a8bec161014d45ee012809aa2f31c2c3838596a2ef11fc23d91758e161c1c2c6517383460fd40645171840600828b7c6230d211fee04c87e10fc622ac45687fb0fb204740028064a29f065c8a7516d804a01928b5c5af0b7a3e2a8b4c76d0b25459e01a808a8eab1d2c3aa86cea2cb0144233845ea2c72b1c2858bf4a2c30a848afc203047d457620484110651456e23e915985de0bb40105157a27641d28aac5af0b7a3e928a9c10d010d4546311846508bd453e16180c8a29b0b0c062481990f620628a5c76d0f8145260c58132a28f065c2c7514590c621c425d84770a75450e8a191450b4616bc8295145a28641042cd9046a28716942dd85b120794506007913f892602b289ec48f090d44ee0c88195065144e612590628b2b12340564115869a04522c8c5950906164289bc0f909e1435e38383f121ad1df6383877ca26b0d3c14151338e461bfc3c386830ecd44c6174834306091fb63f688ab0fad44be189830f035d44b62e28560a257107c01684bb086244a6420885aa24f00b4892c09b0976448e3f5883710c544861f5841495a71c1456950ef913a1f6a45cd0ef117142463829090a23f0d44848435d85c6046c1ae511d85c60d7245dc8bb1171446e382834f0e31446628c81850239445e18f841aa22b079c20c511383c61062888d1050135443e3f78841915a2102886d07f0fc1442e20f9107805a441c04c4ad38cb62b4a884c0fd097a13ca883c431220b1fac41b8848a207213c44e87f0907720ec41e88b6905f22ec4174eb9828a3ae2880c2510c5d43fe7658db1027a3ae287ec5f30d9d4356382834f21a943ee30f86cea1f31c1432b8718a1ef1c1486a50f587ea1a42411c14f1de91f563ea882285ef0b8417b47798e0e1cac3bc50f385d20edc19f86f3060943c60c28eb2a1df22ec44f48139132204a451c8a5114543b6377876286130ba418450eb85d20cfc18241ab903a22820d3c1a7063e06aa874c7e3115a201275bceb7028a3bc2873c6f30ec54396379872b0ec5438e3ea883aa1c30fac20d50df9ed6388409e8fa6a1bb1c1437490d906221c6286dc7050dda0d1438c50d98bb618ba40ec8b31039435e399877c911322ec44450d58dce1c6244bc899112d434e0a58eb2a1a31bdc18347f9828a04f476847d38fa61fe2867c2eb0e0e1ccc367430385d20c0a183c2e9060d4336393835b85c60d6a865c72b0ef54326101828ea18f0d345af50c581de044a5afc0f502252cde290813286030ba41804b3195b22cc41bf8b3696931c2c07a84bd09e12b3e38286e9159d2d1e3828b5e96831c2412a85df0c5910765a38b4309f62d0208bc6b30d8a136a087c1170626043a20cc41d061e10625a2cb49168a1e3c5a350c38eae1f2c2ad834f0dd61c72860c039014d42fe3db83eb0ef942f61a68282a1770ac424980370151210e44e8842a1730d1c14190b7863a105238fc34b0e3d219642088ad10c941c601c907088bf109422f50b58e0a2b4a859c039091a02a2569c34f0e3d13861a3834d03f1136626c86b709c12b4635986c509ad0a1617780f720f10a06140831105092b3e1a7871c959b2b3c5668ad109f22b4a5b0c3510e3d2d7e1a8871c96b72d6c5b28b6909f22d7a5adcb5b16c213ec5ae4b5b89fe14145ad4acf95922b3c27d8aca959313fc2828ac8a1631ba438b48178fc622b440b50af81860314044808701fa0fcc1a690788fa3026c3f287d1108610ca856c33f082d42ae3f390a9912621ba853c02704d20192852c2090d9d428e423881190f62042850c5230d9d427e023909d857202d284dc2ab0cf142662938486a0f700ac83d809b8122026a84bc02f212b098c849c04300c94246373871a816b024c05a508f805e09942f3821aa11b0d3413f508b8692106a44dc8b31135212e455884aa113203445687d8904b0c2c40d88bb1049421e02380b4a10b1f84841c8ab0fd942060858328a0ff22ac3fd507d8ffa22b43f7507b84361f94407c89d101d41e63848251065141de1f8873306e141d625a80c8a0e7089411a8020a0e31234221506f8e0e1a24836c2590c6541ae128862ca0d318dc2eb85eca0cf03d4278506580b2118a831c5d70c350886110822d0041) (ReplayFast.packedGroup 6 0x1b3a95ac18b01914ace29486cea5630b0c90c52af9116213c2f652ad891e19cc8f7c75d0e9a47ec8f786cea5574a9c8f452a98536425c953d1f322f54a960c280b2a5470a9433b52a1892600c4068929f855602a294ec4b523014a6e8429086a5331f8c04f5251806a494294bc7510d9d4a5624792938eae19ca948c48b08ce183490d528f8f021f1a8cdc425091611942ff848708be117421f86730c4212f4396919aa51b0104032528b84c64802944c7390ce54a1e01d860d08894a1606281cb01914a0e1f887330f0143f62fe90fca50349dc219527f8bb618b293ec7ad0ec549ee23d8676a4f3030c0298328901f203c3f2809ea46312a491852778bc619da93ac26b00ca485c21852738a2a0482938c5130a7542060869080a4df13b4080523f8a2648fa936c84924d71fac04c5269909620fa933c5e7086549961098432a4c7178c2195261856a486292fc3ed23c121e62b9887910a1429609585290a564294149525d8916182433d86f10889496e3788762a4b3212c3eb5257891617fc33b52558cf6156422252538052210c915525188ce0144043524f8eda1a32926c76d0b190dc639a8370a4970ca4924c0f701f60082923d0830165491626e8562a4871bd426f52418c46116a84cc4b1213148fe2cd853aa47b0144010523b8bc6086a91cc02704c6019291bd217086548d627287d71096112a919d20b0109430624690c0a463010484e51b1840a46c2917c64300c948b6016922b899e10c2461c833118548a62938898a44f1db43e35225806a01442338088a447132c29d52218c2a0bd290fc25b00c948760128098a3cb00b4218516f895a45ba8e0c041016546ce256845ca36317dc30f85e0a3530104031519f808202d28c2c4af00ae03228b8c07f08b945a6023915189ca112a89cc2b9210d44660c288852217001405951078c46117a861c057107942be023844aa0c712bc02b80c2a06701043f08f35a10602d2564c051084a45c2459c48f218522c602590ae915b024488348ab81224702452c0912215227625a91e4913312c48b44893896a46c2448c4b1233d221604a911891071c0489c47678df21372388c50b15911bfe38090628c3b1c0430e46198e02186230dc7010c3510c620f8430886b107c21a442f883e10ba219c41f08651bf637e8710889f1bfc3b34123812a048a090c0950241047e04a811e88931084224444d8842113a17ac4210899047604a811c816f024c05b42e185c20bd217cc2e105f102c604980b08167024c059444b8842112a04cc09101310276048809c813f024404f487f90ce46a243dc4b5236521ce2598f3490cf125c819483d895a454241bc4b1230920ce41e88328617229418547f5906e1fd223cc8ad08f1002e456800a901b22b440647ff90fe1ffa42bc8991109038645980e090ab22cc458484f9166220a19ec87b067920d643d8834905b224c4334829913a213a3e7c8ab0f9d1f3645587cc8fef22ac4394669912219a223cc85708f11f3e42a8478867b20b419e430b90520c2a070c7f701c1002e3e7800a8f9b1f3400550878946024c843521b806a110a88fc705223d44ce1f19132a2031c248805137898a44da865c707219543e61a790f8a1bb192486e50d98e12436285fc707217d2d863828b60a1631c14858471f8e0a1c7a231c42508c5116e212845aa0cb109483247818e0e1e023bdc7070ef5132621384c88e3b1c1438e47198e0a1c6238bc7050e2d110621184408eff1c1c3bf40e985de03a238dc7050e350c1617483048c5f1c24317506d8e1241b2319c7090c6518ae384862aa0d71c24835462d8e1218b2318c7090c611186212846088bb109422e45e18852178221fc423087d111621184448887108c22150678e16419a277c70b09dd13de38584f689e31c2c27844f58e1613d2307c4230c1d47fe25a91fea4330a948644acf8cae2b3a838c42320e121e64498878a42f21043ec460f8076122426a860f088948562568486a3f7147c8fd5171806645c2909c5dd0041180e2fa86030d9d4846244842308e6110a8a3c4b30a3617148a3520f8e5e0a4a905c04d241548363098660a40f0344903520b809e0ca28bec49122f94826258851b0b8a163a903c49102c2481601880a6a40713f403147df906e1f7a047c157166d0236046800d011d4806021916c913704142d981c6904f010c8ed46af86161abc44d8826848b09dc194423d848a004411e51ff80aa0b1406251fd897e14b28fdc51d0d9d1f4601687d0a35346a424f84a12089473613d83289e6f3cdc0a491cc9e6f375c0a18f3690570c2c41e882aa3f341dc8d947fd915a1ff28fbc2a3230547d68fa8147029a3cda8facf9b027e3d7a7c2c34708253da633286630bb618ca7a6c5e30c2611bc3304f358a4e067c7b44dc39e6a374c6e181411bed3cd679a813d02963d3279acf85028a3cd28f9c7d90fc722b43f151f1845e0a028f7c427090d47b62008ef8a3d7108c01d8442a3d300948e9507785d641da437c86f112621127b4c133002a030a6e6cf691c3e051c6e64f698286053c7b44b718e621df23fdc0250ff52dbe5b78b6b0f1e2dc28f3c2bf065147963b782c70d2547761f491dd03590dc617583ef06e1478e18981a89b8337040a4813f029a372a79cc2c320e9370679c814f028e370279ccdd902863ce28f0c2eb06e1)) (q (ReplayFast.packedGroup 6 0x1dbc18981aea21f50842a48acd0a42146c2428409035e0c6c19380fb01ee47ec1048021221e10f4a0554258c4e4192a11cbf3145950862a49420961b103c3e54acd959a157c58694218dea502e23f8672961b2b340fa85210a3e103c9e7841103e611fc33c82ab054a50645fd82bd16191cce36c8732a2cf1f5445b4c7d905e22ba586c0d5283211fc339855f0a42147c9e7851d0a36502c2ff843926ba507413f871d22ce0c6c5fc805109ee31f45f98adb161a046c59c4bf38c8e18fc5f9541f9e0610d441f884921061fac04d8e45210e3842a0ec51d0a3e17fc638935ca83700b48888430a833120ca0bc7090e0e1a32a0ac0272519504e23f80ad00220a4aa05c55f221f147426e507da21e421a641c4830f6a1a3263ecc8318fe31f427285a317c12ff68419086910b4c1c83e888497f70a548d082ed23f52fe634487c0959b07d424185490ea61eec3d8868d28161c46566871117f2140427e8bfc97f32fec2838bfe8e231424388850317f150468438c62a81f482c0454befa81e190c3238beea81f2d543208b50a81b003c0068100a8171c2428e851b09e20c6c8fd862709dd50263f0809aa35b07d49e791aca80f05549f2540582e6163aa01d3750fcd5006885811ca7ff42ac29d53fd85260a3c1f682bd06514fee289849908f14fe63f287e31086216c21884bb099616642af53f7808e0bd22b2c5a30975157e2af847f0ac94fd62d784baa7e70dac1b7877aa7cf1f8c84193e701314fc601693aca7df021c044824f21194fb61558292a7d712d48bf53e9893e13949a6486f886221bc29d53e7800202ca9f2c47f06ca4f8e09b93e180360a4a9efc04308954f762d784cf097644a421853db805a02628dac4b523694f6612c862ca7af0c8c31750bf8e5615ec85f4253804245641298328a7ab1cb424343e387c6113a9e9c00d002e090a9e8c2c7032a031a883c46900a2441a3e8c41f0fa14f3e1f291e0a79b015c25780c4a7971c8c22753c98de61cbc8f0830f07da486418153c78f160f6c20153c587b2100a9e1c3c322614f06395877ca77f003422f51918a2646429dec51b277712c42435211807648429cbc14b272e4e7a9dcc3f70f014ede39c8678a65b4cb424348139026207a9dac5210ab949562ff9254a7674ebc891939ea7631fac8a253af804a4eb60a58098a7574e7425d5255a4aa02b2926c4b12499491e92387d6a75312cc0cb80c2a74b1f8c9d2885b09754e9e26986cea74b010c3f087e5109643bc225850100c54e8e9238858a7431fd4431539f8b6e12ea9cec7df10c5424e84982f4a7371d5c2ad52118c1a48429ccc82910b94e5e8918098a72b47142a050938c76424a40ad0831029177621285dd0bb60084230845f095644da9c9c4ab16914e46255845ea71f0054045538d8a4e06b2915c02924554e2e3f7884108614dbe37b936ea71310cc423884910221f7c10d800700c94e1e2399070a70b1cbc8f05369899e4da29c1c02726814226844821aa53f124c94f50a3a146086a9c0c4cf26ff47244378430a6fb1f7c032537b8bb61b3a9bcc5250a464d729bbc047094602ca9bad0a923914dce3f7886b23914dc63fa932ea6df08dc181530d88d64c328c0d18107e646d29b6c2b9016d4da69b48430916312bc028845f1162117284ec4a921394dae248815b014d4da643792708e670ccc37e43f18e660fc43bd536790aa1cfa9b2d35d26c70dbc39b5361897a136a9afc52b0a524d762fc86090d9d4d6e3fa8870a6b313e422553578a2a472626791c8a6ab13942b953538a12264a9a8c5e320f5473607e84f490cb10c4432850c84e709cc8e6534f8a3644f29a6c13d0a3205dc2b9887510ee1ff4414811d269700142255349a5e6027a9a3c2c701920fdc34a5345829622b2162c2c5058e0ca2960c2032581479e15d91e6a68713f40e041a18342068c19452718b4249c29a0c827008648d624f9234a67f13a4264533d8452008299dc17700ab146408e405380a60154194522189424882456c42111594ce600b8240a66f13ac2645215884a485299ac8090fe54cce01980d7010d4cc602d8328a65f129c0bf80b2a65b10a4956532b8166421404c5329a5e60262993c28f0526093c992c3ed0591441e2569106a637124c98d532380720aac2ca5321851e0044056531f80620344053531d8926462a98dc2ab01594c6615580aaa62f1fb403253158c4a1182989c29b01354c4610485e0a61f1bb4969530d891617fc90d52f1a5e2421a985c6ed06094bee27292faa613139430a8be2915b133c4565307894e061405b53058982136a981c197096645fa980c0cf096a47fc89d917ea5ff033c025914d896a453297ec5c90ac14bee250861508914be601692f785364bb297ac09b25e7441421952f18fde1f8c04d52ef891e19da976d11124cd4bae37b8308a5d3082430852e7847608fc3058304a5cb1d5c33c52e385ea0ad4970c6130d214b7e39c8538a5bb0afc06452dba3f6121a96cc4b52587180496152d785860a5296ac4230916121a93ac4cf24e947ae24591eaa54b129c95252d3868a1c6a968c01b047d47ae30691eaa59f0a6c13192a7a54e4802966c34506094b2e84192c9a4c2421a963c2f5258b440c84352c3a3624ab2960c2a5047d4afe28f852123c14af614d8263257745ec8f9916ca573001c83d52b78e9a) (q (ReplayFast.packedGroup 6 0x2b96244843e95c712440b080aa910b12440b280ac901b13cc9c884f08d8313c4388454b84021214019804f00410e0e1c7839507062e6a06fc0df08122b8c1ba8ae68813037c1bc837f16e90d665f98b550c7a2d4a179c041248e019207dc4990ac9037e5728b7307162dea050c2eb05d20d62035c06b170e2de41ba8b7c80d701ac5bd838116e901ae1bd838d16e500f63ab847f007a1b042a580a10a42147c5fc918b158a01ac07d82ab282501ae207880c807b02845868bf90d820284204806b01be147c290847f01f619e41528be128321bd45fd910f05e617d401e888497f302845fc80de901b0a9c1e844098142037c406854908122fe61a487ca88132034624843d001a311c050854909aa152c204806b01be147c290811306460c9c07891fb26222fe45fd915701f6035420781f69893203426a85490812028406f87cb0822044c193910f1109311e40685490a96028406f90c103d21f2a442c48501df03cc077802088131024406c7570d83028406f855f03be1f2a204c5210a3a037c08580e9006a043403580a10a9213543e084850e0e1dbc887920b004101ae05080df08fe121417782eb05da1ae4204880d110a00d4010806b00e601c4220921b0a922fe436094232839203635c82ed05d60a4c5f085e308120b0c15a80df0206148428d8c47189232e46268cdf18fe00a4020880c9893017c18d8317035e312424e8041016a1fc48778c5718f632f40c285a314320aac06a4c499892313c01484990b46320e2198c71a25212ea62bc02900c5311e35c82ed05d60a4c3658be106ae0a5c20482c3056a1474290851b181a481c88384dd0baa315c6598c5f18e2315c6118c83188d32ce62b8c371966320e0a1912e98e34c1c3f787e3184a312e016809a984f127405a49dd8082010c62548858ea6037a406c0630fda4c1a3a9c30d0636044a2fac2bd05820ca22eac1630eb6157a1acc163081e1d6c1e54357854a1842050c35701be0d44382851d0e3a02840b1840f0eb61f1c2af84dd01ba47ec86782e9079503762fa835881430d5c06f83510e3a1c14887851f0a42121406e8161240e044c862831b063e03c407991fb23c2008430f9413190602840fb40dd86a21c7428e851b20ce1c14887852109062f8432a86490d22116c3469077052617cc16191fb052e120c324868d0f5a1a4415a87050a3a18042ff84dd0abe04ec89780dd18450d6630f931086af1d4c374940a85e70af4160908084bb290c4ee8509149108c683f9083094e446207dd077279e1f1206fc0df0d721ac428f80fb0a9a1474a05935d0bc617f40b0813b046209748fc8efc84bb04ec35191f91e0508c66dd86a31b69037e241852101f6058c118854b20ca1024994910f05260a9414b854d0a96058c0b0813b01bd087e13282631a75037ea059329056a31c46c980dd8a4236a428d85e31b7214449838185110a1fbc004800305ce037c06e87fd101a36bc6128c271b5a047c8fd821f04360d5c1ac85d5065e0bcc12e86aea823178c8fc4c71a816178ca088c710be617fc8fd91f9189131c62f1851d0a3e38fca10935d0d4631c2a10c6a323f23a22a08c52128223aeca0594110bc6147428f85210d4647e4a108c7126ba3d5aa10c5210be617fc63d91faa83f17cc8fd5411a8160ad494c85e30a3a147c28d8c6f26ba47e47805299a60e22143f7800325314ca638587050e2147e60169328a25f44bc0168c5ea373195438851ad81f20082897c09f0fc2420ca088c42a21f0bb410491fa881310245fd50658a42147c07d81630a9a41dc9e787c684630b0c942801723f20a5207dc51f0a42120c07d82c3081208c48d6875728160dc4a168bfa846303ec1548230959b189c231440989061c24383869484630b0c28e852109060a3c148801705da0824062907503ae0dc43ad83d10abe1be48fd90cf0e0a1f1207dc5210a362b34897906501f610241b8840f0eb60f448dc855f04622b1637c8306881303ec28d8521159a11fc149829105da082416081af064e47ec3a9867881f7419428d8521159a03ec56294210ea610242af40fba25e12141b883ef07420a2c15081af03f60c8c07d80f704fa01d40105065959a148428d8485221e4194a0f83ef051649240d7541fa0ca443c56694210ea6507c2af54218a42146c2429421035e0c9c07d80f717f60a1c010541f959a443c83285490813102437587ca8813148428d8485081206bc19380fb01ee00841438bfb285a502a832d10f159a148428d848323720dc41498291002e0bb410482c1035e0c9c07e91fb0ea6157c26a86eb17f241943e581d7010a11bc56051b98a42146c242840f0eb60f441e6855f05d21be41f781af064e03ec07b91b923f5443e28d8521159a44bc0088ac505260dc4207875b07a207ec2af86f92852509c1834ac597c22b3428d852100222b140d78327063650b48fd85f30a362b342908011158a06bc193831b285a47ec2ed848301fa50942f18297221e147428f8691056a1d5c155935d0abe132c011941ea85b1d4c37a855e97c311fc9494ac587e60fbc14a4ac195822f8456184ff15892f86281850117d12b065f08ac10a162f92887d10f0eae157aa13c03301a9508619083f317f5443e56686352842443ca13542b893a02daa14c47f23160284183829307a20dc2a13c5490a3614843e587c70e3a) (ReplayFast.packedGroup 6 0x4f0e37993c2a26f1c2c89b50f98dd243e2550ca9f14ee1e7455054fb860a08f2a7cc521242953de8948432a9eb12ac212934ea9e714840ab8560a9e30f9c16454ef90b653b62de8b7aa9d71d84a6f54e98ec219eaa73c48f0ec253961548678a907123ca415403a8064fc29f0c36527c204c2a71c49d27b943d687a868ca0d7176c326906a8b2b00e42ca521b88ce486a62bc04318ad538624b9428a9bf14840ae8562a9bb063c29381550265536e1af8290a9b30acc05454d78bce47e2881c5a709ca127c2b9509f808e128c881909ea9ab0fb4a1f54d3806609e410194d18c0208faa67c49d27e9533601693dca99712ac24354c98266120c0615203a406112a461c8c30ae948fe267923ea4eb00a493a54c78a8a121a929d2530fc9531624c859d097552a624c94a8a987144c29e5199884e4662a60c02927b952fe158867aa97b27a42818a8ea9771bac38b5469a8d2421aa5cd4890fad52de24b8025274a026aa5ad0ef10ba4fd2a59c2ab216552c60219150a38314ec24c90a9238152be28a814527fd4a1e2459286a95b00d42338440a95720fc42490830fbe02d41698064a76b12449da4371825e0dc2851d0a3086552a62d584baa94f12749cf537da6fa2122a4bc4bd09dd153e25584b10c5510de2a7843709b1230e1ef872906b6230c22741aba92e06ac3995151893e4542a52c48b0c2110ee21d848f09bd4f1e07a81108d171a2c243483b8e4620ec9e347418e4e1d026e1c6e305ed37066e08dc2a9471be489854a1849a1a0437f46458daa1914a4fc3390df906be07e81aea93b20bc866549b8da6191c37e54998dbe0bda41dc83b0e7d525e36c82e086071bcc18154958f760d2c84854938aae174aa48c6e9168d51560a080b0a21b1454a2a910d0139523e1a086f704660c1aa46c6ed2919521ea43811ca91b0d1438e548b868a1bb4181548989464b8aa43c477016552163ac8678a9071d8433c5481884a109c88c547f91ba0082a3ec7ad212144861a587b52241463e0c58153231e029c00a847b018548863758b46a207440c910547b869a0ca2a3cc3b908314d562899354a36b0b0c8da547780660bec13a823a814b00c406880a4a8eb0a9c44242ad82ca0ab2a39c15b015951c614e814f01394c4e0159312a8df0a5c8c15317a62e48c2a36c5230b1951ae02b8020a8d30ad48cb4b73894e2dca156c0370559226e1fd889a855b0ab40565467864609f2a32c3430601491e8e2853c82f313945474045808a05e40594bb98dda44c2031d24700c51e5e3cb8bb8a3a300348e85463802e2d0422f44a1894250a2a30c05108bd517e2ed862aa8bb12440ad9204816305d40e1880510061ff484180b7016211dc002811ca8b7038c0c48132814b057c0525459829a46baa2bc26f040208eaa2ac145023950c61579430a8a7182c2fd86cea8a30eac11e544f8966030aa26c1e5039e418aa25c49b0932405aa24c47f0ced511e1a18112a88b05fc1795443896a015c313845ea12700a442d885910ba210442590ef212610ca832c36505210da6295836920c942be25190aea883182c2fd91faa87f0a948eb543d891e4ef4a1dcb71090d50e6300943789260ac433b52e3808e420c42592e3016950d624982b301554dc68b4804726e2214aa19c51502820472a02c029086116ee2dd84baa15f212c8418047215e02cc2719404a863080ca17c365052550a602182f4a84f17e4304939ba3f6156a033c0671e3549ae300867490e314f49358870a337149c2738f2981ce132277bc6f109b52afe066819720c521b64368843085d143e886809880cf019c55f850e80cf019c287cdbd23360a5c14e86a30d4a0a6c77b8f2d1e623ba430081c58eb219d2033c4971e22019c78284650971019e24b8f1100ce143c24e8e4709323ca483181971dae07140828d3d08d212e63518f2c838b127472384991e52125c7889063033e3b0c0cb8ed702e612e4a1481c5108a10c2287c02f21763ba20e2c809105a07040e2850f027e05041fc870d0f4e3bdc7918f310eb6170c3e540678972127472384971e22126479480cb019a509c76b86a30d4a3cb4798849308ca3c140828029273610c4422884910121f7c033826305ba3ba40e3813b26394e6e26584cf1e4631de28d85c327352afe25c84971e221274723805709323ca424a845d18ee50bc06686a51e62032c76b8f0509323ca425c9427021e041456185c31e4613642678abea85f418c2be8a7c98ef125c788849d1c8e015c24c8f29092a11742738c7518ee00e483894250bba1bd426d91fb23794ffe9ff809ca337127472384971e2212647948057092a1a8c796842518ea31dc8cd8f052836133c9a78f22a853133c791848f09323ca424b8f11099e3c8c28d8425092a121aa13cd35093634f2794cf1709363ca298ac05b26294cc602c9330a84b123422053b582b64ed2a11c07d0229508611887e0a83b03c42c7539180fe0774087532983d201fc087530780721112920c8092383217c25d51a5827a4f6a8abc057095e1172897c4ad2481446607a84f2873b084c10a839ca0cb469409b4cb3941227fc27d8a0098f7003499c4c4f941214145014c4989121112623c49717f716f425d4bf986ee29425f9c48917c300d42224b7d894642ba5bdc49d097501a603487e496e706148e04b53854602a2573c29f013d)))) (q (q (ReplayFast.packedGroup 6 0x58d628d848f0b8658d2afdd0d107911abeafd95008bcb179435756358eae56da829c5b720a558ce2dc903ca45f1fbc3f8884121de48bc219538da71a04daaedc23d25a2576ab18c69f1df1442e0ba910b286544a689494fcac5f538c790562d8866178c33a562b892e12eab14c00522a1589e0a58ef0ac4b133c78a5623829e22aaa08c48f0cea5524a088560ac4315ec23155f3abe645a2b0fd08310b216eab0ed20f24bd586e1c68af8aa7b1b9c3b15191aa7a360c2d48d88a15700b40a790ab0e764642b0cc5c1224d4e9624b93a493c72a0c28489e2abdb126c754520d8bc64832ae9c02d2ba546a6a0d802d23521274af656178b62585639d8540a82304eca085613829622aab08c5230b2d583e234845c97f71f8c42d8bfaa25344a45bd560d8e8e1b3ab05c73907995826274858eab1b184cac6560789f22df2b02c3eb0d25554eaa98eee988b31148438c9aa5c7128c25892e2ac071ae438d46638e121c1433156018b7a449aaffc2e905da08eaafec4b3033e030aafdd12327e157e6843868127ed57de2728fb0abeb052c77155ab85d256aa8edd0ef23b557ce42587e0abe31ee498755efa83657b62839126abd705540f855e985d60bb414a55e7829e050c7af53118c4e4c42af2c6f72261578e02884608bef17dcaf0c6212621306660d8c190651577e99884ed08c5208e4118f2080c7010403155dd8a2614e2aedc3ab026d57660a78f24abaf0a2409a55d5899e355aae9c09b093a011c3f091272836212c9ac51f38d8a13728d4d17b23e646a297ac5e325e9574638287070f91573e8ac9080ab9b063c0aa8365234507de0fd80f103ed572e1c68a3aab93212c8b455c7805a538aae2d2b30271570e3f8882922d135eeadf8d7aab83133c75155bf899e506aaded5a30f9156ee02b845cab7304f40bb8270a5c30b0c97055b7805a156c2b084cb02764412901c4cf1da1434e021920284a7033c025959500664c0c212954721a6094aadac26300d24c4a9a1c4f92685530e2d094c2ab67012c0679595260156c624c85a3224d4cee06d914c8a1f04f4287933a8a2f199c28b87ceab5f096431855ad8a4204e299dc13d267522e645c844eab570cfc19455a98bce20eaad3d41922f153263098448a31f53248c755a58966065c06455a38d12197aad0c49b27b9567e0b99062a993003400780cd0316054ca64559d89e6165aacdd39922a1566638587070b2109ce257845f20c618940ca819104e64204046559785861a428a7c4b3229d44eea5183050de6157a129c425095e4f3483181952276094c12c913708c55656019810d211d564e127827eab230f9c20a558f87fa3e8aac6c2b50d1d562e2de8029092e56269d58826ab0f18a4231557b892e216c42c885d1082212c877957b2809561623a845eab0721049155523896a0b0c43d9523019156062d58574a2bf00dc151915eaaff170c2ad557d8ee61cda31dc63b255f175c957861aaaf74f7c27e8c56aaf3096c11f5577896a1c1c38482c30d2955d6001907f28654dfe267851502824dfa071c0e300412d4e01880cb16a50c061158341077e0c02ab9c02f27b92d4e2488b52aae3012c79c556f89ca1122ab6c27504de0ca2096c0f1065103de07b812caad705dcab255698b564552ab3c01b0475559609f91aeaac7068cab0c2c72309551e2579546aabf1db443d555da26e0082aadc5152ab54c862488165054e4c82aadc1410a7551ce248947284e310042d681c2848b09c4122555981c604e22b9c1770a3215ca8c6c2a706ca05649f29413231a02b2aabd137159104b61f7812d035153e624894f8aaab05240e1555382923b3a869c04b006645623fcc7f921a63af299ec23926794b4600792d0aaa30ba41768242aa9f05240a78f9aa15742ac04f554d8a2a051429e554b884a11c446b554988fe19e2aa3c7090e16015c2315545831604d2aa1ced1029e3b22aa0c4bd09ad441604f9105086154fe24d849920a154f62ce85b51b1954ee2678c6caa7316742da8fb0aa6f1c24231553588da022296dc48f25b549c60a59270aa67123c339553188f619e2849c043212554bea7b94a8aa5b14542898f60823f14640bb811eaa570bbc1758136aa53126c03355279efa051479950538b56170482955258d4a3be2a91c1730eca15d2a90c20324bd423e13a808489431854250480f805a0a6c407908ea56714ac959525f8526497c147551f84864f2433d551d89324f72a74c48f29d1546e23f867aaa33123c3b08562aa2f12cc064551585f608f2a89c6b30d86184293cd13b24f1544638580fd0651543e1e4812507a154363ac93c0aa1704f48fc5509852650fc974512d891e1d840b1912caa0f1bbc3085505829647e2a81c433288b44a4a6250a381e2044241dc02f21451af63c5883a8bbb1af42ee534d893e4d32886c14522194dc625193708813129ca22438387061022a80c497273d53fe258924ea3b700a48ed41ab866606aaa4dc799293545a62519168807b172401e54fd805e499a937c02724cd016602c926e81c30b9c07054d3854a534aa6dc2a929b5536624994d8a94318dca5054578066515a8c7c0cd231d4fde25193f6959b12b456645d58b9217529e4c3ab27914f4625a93d0a453063c91448838c76220a8b9c4b322e50ab624882aca84b00e4a125307891a4c1a562c3431589) (ReplayFast.packedGroup 6 0x59f43b68c2b052e56c465040a18d461a7435280750d9a0c6c1bf80a1194e329489784ad0c46493c27840a18d3a00a413180a10bc610cc42487df00ca001cb42883a81430bac59c82e9166601d435c830d0d9a1994330871b0c4617a465a80a109ae33a42678b4a8bd30dd41c08b3f0f762d5a1bfc6cb0d720c3417582e90c221c74651826316662ce45168b5116aa17a419986fd114220746e1837506fe2cfc0f18ada969b0c3418c827d0d961ae4366831b08de13cc60a86110e3a2fbc6518cd104c6125cabd8b4d16aa13fc25d4c15982a0c3418c827d185a310c84b8c5a988700a43ec87d71082212c219920d29c130b6b3b8c2c982b1b3418d84f300520c3418c827d2d0a30a4a0d87e10fca212c42184330bc6198430994e119363054ada84fd169930f6224861329fd30a6b42809a879f0abc1e74c1d82be50d2176c2ed05de1094a354c199832008c60e8c43187a30a2628c1572cb930f624e968501361f8c42d93dd0b7656c46368c792c6a31ba612c48f27793076b3b8c2500ea4c0cb4295b118dd306602e80751832310c35c86cd0096033c8ac8c1d09ba236260ec04b22b212048bf80cf247a1b3418d930309ee236c242915b099630740e481d50aba54ea60ec4fd11893066b3b967d247a0a5c63195d31849302e13f8084960302d48418aff90b24fd24eed3b1243901764ee8aff1602302c020849d015e108c18c82ed06360bac177943f2cee59f4af48021052e0ad402e80b516621fbc3f887e321de30643518ca29833010401390a7013630e2605c0af08460c6418b830d05da0c6c177802100ba1a8c5988c1896032c04351930d05d650fc6514b01a61a1a8cb3b8c39261a1a8c4ee8aff26261f848418b01247a3342580cc1d210d277657f8b0113ba302c98686a318a127764ee96771845277621182ed05de5a144ee8b3118a209acb3192ba9663122c59849dd80be277461e4b0195fe30a421182ed05de008402b803f2cca2c0461ed6852576096c61e94b718292c06b328b00988b0baca1f4c3d85da0ba43068240985359dc6124b318bfe11942214aff8072309401d8c5b15fe310c598849d00460a6c04d87e12106467c60ec2b52bd12cc601a8c0c960329c4b2c43cf85d60ba43b08163079d2bfe538869d18e929c617682eb25ad01d6b40807480f31e043e0407180f201c40104a51896a41d48c380c693f300b48fc809b02764fe241ac4cf2ab5205608289e8873b122c03bc5ff0ce501d662e8c592cee01d40a48c2480eb27e462c83fb05da0bac14a8317061a104cb3b80752cf6036c06b80b9058658fc528968518b202743f1885b0d4a1a7467b8cc50d5e33a4a54963519d901d64fc807518b20fec17682eb052a0ad4b3e943f062e0c3420996850d960c6439c866d102a0b0c3198aff013a1fa440c883505be1a74351825b183a3294678839d0cc2263c03b8a7095ff59dc528c69d18792056b3b82e901ae29445388aff013a30ac6118215210e205416f4aff8fd21f8440c883521060b7c1ce8c4493f301d462c83fb05da0bac14a82b52cfa50fc18b830d08265a14b3b82e9185a326c0a4809d0fd2206416f869d04b6335416180d72cf659d43368a7080eb31641fd967d05da0bac14a8317061a104cb3b968913f202ec03a8aff1602059cad6817096030bac1748b0115ed2bfe17582ef0276052409f8131185101d6b3b8317061a104cb3e8c5907f65a244fc80db05da0bac14a80bb084a015c8ac8075095e0b0ca1f82ef0cda19c4243968702622bfc0a4813f1b512bfe17582e915ee2cc457f869d042a32924fcc4af084a0bac174967b14a2296c831867106fe121c4fc854d024e05b2b44c4252cfa0bb41758295062e0c34209831905d2035c164967b14a2296c256867106fe121c4fc96878a9a05c2b42c2972cf95a0e23b886ead030aa4b3e567f87f6251ab3ec2ed05d60a4ab3dc2eb05d259e65288a5b070229d260ecc1d04c6329260acc1504c6326ab3bc2ed05d64fb2b3aca2b042a2942b39c423007245629f3c85b27ce2162ad6c2eb05de56b2b37d66f10b2529ab38c031247959be841907f221559b628084baab13122c2329588ac9b125cb26566b891e48529bac7e70a2a4dd2b34c5cd14f948f617682ef084a48f2b33c85916f55996025963e96032c041c08afaacc700fc010407780de01dc8ac56618b7a29ba4fcc2eb05d227e44fb837513f5597e159913eacbb1484a95565b814605c2b2cc69d183956ee2fe92daaabb015c25784252b76518caae47718f961f1c38a8771065118162e687c685fb0bf4302823cacaf00ac9cb4c838bc6320aa0fc5fd283d59562418562a2770d0c89d563bac761f92b29c7612c6d594623991eaac9f1ce42a0564d804a49a2b25c5e32a6559269d2809aac8f1d5c33a557f8a3655fab22c4b3269d56262ff843ea4d316f4ac444a1a4d21282b21c6f3061159063f1885b01f558fe211803522b158f60a18ae780562b9a5fdcbfb013525464a1821512a158a607a84f490ef36c443ac02b1db9047627281770ae6146409f887510ee1ff44149629023930065b186471801541e214847d0cf2541c33b563b908610d2af5cdf9027e37729f4c5a727d1549e0a5952684a70f44a8781688323064412955cf831657aa03dc07b2b9d58e62a6867a9d6f3adc0a1814f1d7958de01688412c59)) (q (ReplayFast.packedGroup 6 0x5ade152943f040619dc33c860b0bf6587439791990d9e14a424356b5805a052c9b456b380524bcc8bd52c7808e128c96356af8e2e42c43738672aa8300c406580a8a8f705fc96b4c0d896a012c8ff808701123034079947aa18b127441f88432106212c42e937716fa15ac25d474384561d0a22aca0908aa5abc5024455941211544f9833915ee191c50589f70dfa1bcc36b89ff218a2b14aa056b18aa21362862c237140327cc16c89f488ab2824463948f13ee1ccc31a863d13fa281c12890d90bb6114422a8a011966140c37a843913ae18441a68083218a41caaa0c9d70a16140c4fe8a03140210e42a89540ad5f1b5432086fcad07133cb4193dcad2f123c28d8757185615842659696ad5b04ec98d56ab849e0b22b06c4b5090d4e562db9395273d57deafb8f98a6cf1b643999367114154e633b86790bfa17ccb064061804e01825e6c73524bd1b2636495391aad1b2613282631b09047624f811c8afb15f48e646c38d921b0c296486d86961c722a0c4cf10da15025e0cbcd178213e45e256a982fe05d47b756a78ca24402836c67d20d95a9610a8ee6ad470c74187827cad4350e47c1569f88464de4243569da6f25122b37c49d2cdd5a6645287e318fa5a62b4dd377274258aab4cc85b2c555a5e09d88a4ad2b064c0cc956cad2712c496a5691891652b2b47c18b22fd5a361d5867aad1743d4a1e5075827a08c43f091a498fb59643f04b87803604e2163c2c720e92de694687d9108249ba5bacb7916ea0e6c1ca8ba296eb2de45c3839916e92de61c7839307162de23a2cc7d22391d0e1a083028d531d0c354874497370ba41a08328972b1eb43bc4b91872e0e145cd4b8f83de104a58cc4830e6d2c5658a8b8f162e15bc5ca4b1597222c542b48b18972315ac2b68b90973b0ddc1c8838917395a260288467006a49440448b4920d6578a997d4a927424cba99cc49326715a1e01c82ab263642cc0b080d8acf71234b3ac0cb2409569602b93cd2b4a036a84ac0272129569e01a846700a2022a6a7cd4f2ad3098ca9cc26b1dcd353e6b282651a9d46763c8919c99db123c6764813866a204aa83c4232a0d526e0d89568a7c30aa49f048b18b6e54e2176c2ed116150562fd941498db124c63642fd84ee0bf243ac02d10e94cb625895a686730ce4a4d4c8f80ea323a3fdc48f2659025604a87fa9167574445955758fde1f8c989486982ea16cc2678515239221bcaba88688acb21642b24879830a14642d18878acc700949d2921ca4d3125c93456599096581ab1dc56b1de558d6023876d09624b1e349868d056a184c9634cf1893a33c2addc49f008633de2d18cf6a7a347fc9e89278a247448ca6745df8586067c2ef515380964c040679152ab5b0a5c4fc5305840600cc02584230c1a4a1c92e802125de4c12acdc0cb2175560e59f8ef8aa7700c498d55178be656eaa65c2ab0cf551ae01c8b30a82b081431385e0a7f305848c553b184c65052932c02921de210c932928ca6f704ac1495089804e422494640c7896a031a9b6d0970fb21f5c87788411096217421893df09f212ea99cc2ab0152121c0088371052520f641e800d16614c7e34690f516e14bf691895830fdd4b7e36486b509b5031e8a682c3002e006424380c706e20a5296bc4a926d949b6014924d892e4f728ebc2a123ad2b9e0a78ae6a44f1d942b84eb99d723bfa906c00f002a02228edc01700220222604c7a718112f563c687950f0e2f52604c7a1181146763c2878f17a1461e1a39590a2b300b4b1d809ea21700b49368434a213124c6744f35a3b61fc26e1c7e5108648b267bd59b097533c62d184bb273245a2676c75725f933a60a9931e99ab4c1c33984cb25bd33462938cb5884a532a652c00f2635328eab2880510061ff4841910a9943012cafe4c9b8956014422f906b01111f3e016841f012214543e787e1167131e60c7808e98ef02a4008925e98eb171c9134c6f8a461494258876d0cf219dc346875126f531b6159948498c700c4a6c4c5d828a487262dc8b70e7d31662f182a90ce9310e2d3956a986f009404f4c2b891e31da2efc04b2a2d095612a85df0c5d2bee0ba937690f3129c272887916f92bde323873295eb0d2c37487bf0e35204e0db93c484db0b84409826c8d9b0a7414d8fb887071b3435c84d681bf037c1c18afb15ea0ddc57b4afb87120df457d4c29985230ac5e78795180930b614c806a98571e4c3d58bd698531e9c3d2878d17a503ce07880f3018529d63c28a7498470c8c188811298330b0c8b748378a3649348848836982b108c24493bc981b03141f980c296af3b54790814b1b752d460199339011515fe394835a8aef15fc2bb8486969b00cc11f83412ada482c0714b3f891e4b9259cc14501312cce0a1829d013d03e626280f901d1289651582d5144920ee1f583e50e6d1b2e02b84af08bd02860af931c80bb028402e8c5e8d8f12748cf46618f4e06aa2f4c4b123390286175805d183250fc050437f89ba156a050cc0d169a0c3418c827d0d4a1a74050847506fe098c63a802900ea1b1c35c8317061a12b48b786230d1a17a438d877d2b46178c21988490fd61f7c614928d187e2afc62945e9895a188c346916f056a1b3418d876d2cee59f453884f1052e118c01f92bb00ca30dc61187d709323cd21bfcca7194a12b4311868d2cee) (q (ReplayFast.packedGroup 6 0x1f8c90e852f0ff216bc25d885b0fc6487401291250a5e5b86aa194312bfb0a6c7634e4b8276122c211849b1c9621cc3fc4e4b9cca4264725544f90e64ac479f4f3b804a16bc29780971e763b2c45593dd2456133c09d8477108a506c35190a9052e14e439c86750c02398c4398a1e9e773b2c01288ab27ba053c0a284991de650c479d510d9d8e16bca27910d1c69513e01285af0536449424c8ed2a21b0094886914d85364492886c29b0936025c02f80db04c64aec01f8005289e57f40b9910d229a3cfab6fc5cd0bd2174ab6ec9f305ba27eaa63c3e50f7a0e9420b45558aaa531ab6dc7ad27815b4e0da93c4ad9b0d2c38c56bf87d62dc2925c3f3249504b61f9812cad131b7c1c682e09d6f0d1475b4be3869a2f8c03e942304160c8c0d58635050556160f2965aa59b0ecca3251ad8dda4b32183c6ed068a0c1a07fc0ff235952960778130a93f215c40f480d897a20329c2c3b1270950d698e84910c1a4a1c2ac94be82cb0594a1a548f801e04caa23c55109ad48363208a82a34716bcaa650d18b5e21c2819c05d18cd2f665ea8c0917b12e5e02b84af2b092d6e02e8cc8968b40cc8bd4a8d968a2dbc3c5879d0f463012533c15f2181292615a8c26948729641ba8a66942f162c1fb80fd0efa1b1427b428d8b6a16e47c441d38b0a2dc2098d4472da62a3414683b5073e0edc1a1968903d2074c202840f21a2523c11c8a17148601cc0984a438abe08e4a4786f7011210e426e842709824cf250bca8d06865a248688239291e07a437b828d05d2285c5cb930b009e022250bca1705d20d0c146839f076a5a240e98405151a4344114823914925b4c521948f16b5290e38594812416008489b91a301f1285eb44828d076607a4b698a49148504c61748089241a013c90581312d7e285a521c2d914854c2e21c84d8a22300b48888434a277109c211847d0ac2137a88ec7372331437e18e827e9e7b11f433c4da987ce106a677c611294a1102642c3eb0ef92ee61f587b508352cee3fc8b3b1b6d2ece39890a0972f101484086bf09b52a660198a98967736ac0a08da8964b0fa41f396ce94931bb4146834314921c6a588c4ab08e11e263cd8789172d2926207811094872914524850514852c3e290851d01d12bce14d95b095b70e7c8eb4a9984de5b3250bd599142d2996018913e943f437c50f8dcf02963cf250fca9921bd285e382870b142e32146778a1f14c92a660a081451bb92a3614683b7076619d2530cf25028a36fa50fca1f14c2046c501879b14152986533879b14c1287e50c879b143d29965048a650236287236ec47d0cf51ac624584448a97288433d428d8a961ac436e824f051a519236ed0f30db9297e46782d311951d1628288e28dbb0d0c98587450dba0d0c358831d082607a42a58a6506861ac418e841303d207b42a5850514c11b763a283430d620c7420981ed15b610543c181d314be14dc36e83870e4e2bcc45a88af114620bc18286f706ba2a342828b110c8a2c92546c3430d620c7420981d303d228721aec3dd06b9297e1a186b1063a104c0f481ed152e1d141a186b1063a104c0f48a988e8b0d0c358831d082607a4a518a8d06861ac418e841303da528c0f48a8915b60d0c358831d082a1e0c20981d30a96528c29a874516422ecc1ee811b070e1c9c88e8833116e0c143688af28e8b2b6c29a83430d620c7420a87830826074c2a594a30da61d1432381e90f0614d4369949f1142215452f8af3870e1d023a2cb0f16760f7408d83870e4e1d143a04adb97721ac41a1831d082607a40ef81ed294644ec50142cb95b62bcc1658ae89217242c01056cf809603021f1c68307c544eeb6789fe989f191ca4f46b1a276528c358841903da07a40ef89ff261e313ab67c50514110a36111822b05191ac617486b106424574b445655892619ca89dc3432d9e44eaad5c47b2ca945562d19154840b0814367513b82761ac41f495ab0a9644ec09896d980360a5289dc13b227651948ec8af0adaf3bbc0a38eba9a8f351c68581431ac52a662828a9c944311ec23f8592942f2a64b6b8a210ad2285a6e6cdcd1de55b5e2b5856d15251ac61a186b0ab570d0c1f386b18d6256aab6ac3e90351095e1f382572b555b4e1a196ceab0f016c2569586ada3373c6fc81471c415b3e0f68110ad9b080411f46b18d620c12a7dc47d090a157275bc6ed29f6522a578ceb715e236bab65c143029e3daa79bcf371ddd2a6654c8a8f0ade28625a0d5e308ba12b45a055ebad9657ac6e756cbad963d3c0a48f3cad97050c09e8f86ad933d5c7f481431c092c2638287070f812b86300866495bf2b84323863d15bd2b86570863f16114e361f4938cad7f1c1c1f595aaa71b4e340d256298bc61904b14568986860442578ceb71b52051c6db4aef8f0a2db231ccaf10c722bba9c6d38d026158a649d86431389152e2a59464a8cf14dc29a89aa8a970d0c1f2854b08254f3e01291248a970a941f28343060a1acc35893cf0dee080c174854b003a2d34089454b83a6077c1a1830507ca1ac4ad586b3279e04cc2a5811297c70d34a11807d28cd18c6223861509ca18c4b148be29937326cb445433805a5afa9a5c53b28664d0c9a556c780564492b62c02f29c55b0e000932ead8316dcb5fc14b2d0527762d789dcad7b056c98d56bb8eae3be2b5cd0f52781) (ReplayFast.packedGroup 6 0xcc01b80130416100c22187830eb21d5c3d887ad0cc21a2e34492188cc3082c1ac92190d1614a40b7907715e214d658180df03562be2221c72b001a0f5c86b8c85063a0c3c1fb82c70c5e43dc06a835914a629745418a6914820df43304403801a12b422e84c324290f5e9e080130e0e1dec5d993ba87a75ca42458442877f2d545a58505169d0ea62149212874f0c743b7862c83771e7c0dd438f87ce0de60f491928543080c15094768603550c6d5408d84ea00cc04691db068608ea170c2e12c4e5d046fb42e1aa86374a071c04d01c50b46325945e825b0d241f3812d065203d42cb41c9876a43aa0dfc2e1293e41a20ddc5310d51044ea4e889e81df2eec0898ba9039206fc5c680ef03762fdc1c9837b160e2ec41808b5905a25d520ddd3c30e862c1c5ac83792ead03be0df8b8d02262ea40e48bf517da03bc1e094a3037503be0df8b8d17ea044c5d480ef114221545dd8bed0f522fdc3e286d31df20e9c1df8bb1160e14d43a041bf83922fd40898ba901de22a487188a110aa227c4178bbb17da1ea419b838f037e2fdc3e28ef907a62c1c1d48bb107aa43321e9c5350d5106fe1c7834305d24f0c58381bf2da6100c58e83d707aa0b5c5cc8bb116b22a1cb9a83ab03a2322a1c7c391071e2fdc9e18b068393458c5f640ef97da5d945dd8bed0f5207245ac80ef05ae2e320e4c4ff03922f9a0ddc50517bd044e5fa8bed17761ea408984ff17ce142c56381bb16b20726863807d150d06ee57b8bf482272fd45dd8bed0a162b1c08986d90f520cdc45088a9103a438c17081bb160e06fcb698403163a0f5c1ea8b9917622a1c07881d128462d64108975883772fd419b86d90226228440e82e11152438c2858ac70f5207240d881bb150e2c745f18b5905a208445cc8b8d0176028c06b41c9a78a100c58e83d307ae0f540e480f117322ec409281a501762a1a089c38b071a2c1c5fb850517be13fc2ac86f12ebd03be282864517be2fc411b8ac480e30d34077807102255d9e09283ef27091d0e1e08742aecb142c563576383be464abb0c641042e06aabafc4db097a2f9a62dc83318b55d76323821103555d6e19f83b308255d661448b8caeaf0b445d8975585122e62ba9d33108c5014e02980c8a9330cc4a4c57518a6e3af2ba7c431005e3b1c76f8eb515f638da489c901120a0854489574d86620bdaba5c34b0e355d260f4908aae8f0cfc1d98414ae8b1a3412c8692ae87122c3068676ae8305346d7573f80560a7c04d573d89161102b9dc2550c5e10a401056158b725852355c7ed251917c63a386728bdf17bc35585f0ae73123c25a9417233247ecb065737aa2e5832b9ac24f02595cce8eb9452ae63301c67645dd891252b426984d52436014423380350906147c602923d0bba1b3ab97d0b129763122b96c40f18e9301ea0f9294980b1c2c384845a94f729ec27f8a8288bf0aa489e951729d110fe244851d0a3e180c21f84d5090647ec31085e1002e117a5e9c85b052e58da3cecc05180e1e745e9572b8cd6121aa8bc4832a2d53963ac94e4ae534de4b4957278a36170c41b855aae4b0cfc1a38240ae47007cb90c3e507ce0a52b8fc47d05665c76b8c86788dbb5c6415786dcae371d1c3a89198ae331d3c3af9198a71300a49c442bb840e0aec1475717ad463e12940d4ab25015c5615584b505860a3c1488017003e03241b896fa9e77098c0138f3aae27033460e5711a862547ab87c31d061e0a0a97ac02d0ec2520c339829725e92b9623284d315c91a1612686850dfd5c360aa93e0875b0eb433d570b893a02cc9d094a6a76f21ac9db853ca7471274a7193f500024e8a934c02724d147062ce851323815c26854885f29895c1e2589489107d5c1614d9126ae071d943494c9b806a326ab80c2c32b49510e23a9442a21b124c88654ab8082127401494aaadff130c2c2852cadfb587433c56fb8926121ab7bc347049e09f208bc117260d5bae12796eb05055bce41f8843215e21742cc962aa3af0d9c8eb47f985361fe476386012bfb3b543518ece9d93139c23147f9abfa0a5c14e96f31d92025c101943f28621fe40b496f7048600cc33a83a5012e036cb7cc2db13f55bde14b829d1d9250c4a1f93c90ce95bd63798304ade753a476456978b865a5a932c04124ca1fc461356f1a87e4864249931d0c020fb49c2867aaddf12fc96a551f891650fc101860d0076547ab76c02d281148de014923725195bae18782c8add30aac59456e780b618a422f56e3856a5b86155828e9b831a7495794e082db05b46e089fca8135224a0454b98de251be25f84daa89f178c94a5317886647962f1910d855619da79fc4930556550279dc041262d3cce2d791249c9703bc08849dd808652e4032487390e6133c8f2884310ba21243f5802d13ba4c4c34e86a329c6506ca628f7f1f5e51bc72548738b5e133c73091e510921fac016852f012e21cc06b93dd2d06506c24d93132dc23cfc9588f329cc300b40a2851510dd21ce26791e510921fac01689dd0b5e4c4c34e86a32d06538c59c813b1c9621cca278f329c97345c72b94d31cc5277604b805f2dc6126424e80db221a392c73089dd08563cea725d6e72dc61274958910c93bb5b8c24e910d012e017c06d852f1d964a1c26589dd028a392ab73d6e309363b5ab72c74f0d9d5b8e2d784bb10b6))))) (q (q (q (ReplayFast.packedGroup 6 0x27725ccca790bda29ec70e80d11b0200a4212902728d21fbc3f8884121de10cc94685e304b629ec8af8e1c958b02bc53c85ed08fa2b1402f8f3b246203543f788410d3a3f5c91593f920812b1653d85ed0d3a36040688e1c94f72c0c53d8a79158a2e560168431283620fc1678bfc958b29e453d8b031e3a2b1c09d848508fa132c5628cf10aba17147954ac7ad324f6a53dc4251e262b1c53c85ed08fa29ec0678b991fae32a46538d5d172a0a5cb8e86a8973329e42f68a7b019e00b4214801909024aa414d8d811842307c3e884970bc61a7489292ad1b22453c8c84a7b958e29e423e84290902314c62a8e7505361f442f18673255a5c6453d8ef8972b1a8c5c6cc4b0fa2506c95387e116ab1b8412f884b1b812b1e2f6801f00261094563902719c63a7406792b11b022c741528b550c0255e49534ac794f211f456382a524ee1f42563c2970d52007c1498ac70c0201748eb842728a62e263518cf4958f11f400f80132d1a090a36ac4251c26121424090c52de638aa29ac48508461acc29a45ed88463c1c21180130bda45f456345ed8bda36fa32dd41719f117b62f68423084a11bc46b45ed9e3a10947898a791712235c23e84970bda196c4718655223e19ca32dc8d7171229e424b85ed0106232c21384252232236c08586350daa196c14e82d70356235409888d08dab0a6c32dc4fb283517b646b86350026006404288c50cb2196c32988df11c623842eb86d506761bf445388570bda0a6c28591269713235c5bcc425084611b25acc4232a952d5667284270d525ccc36e4b4b8d461a748304b1da0961a648264b11933a13e42838b07933652044784b03884a3c4a57cc5070a122da24d7c9ab135e2bde21384250a1613fc479911913512b7e21184d8958f136446c8ac5899e3c923a2c74528fd29eeb118ea494f3108c7834387921225f41c3899484b30024003907f2106096252ec4b3234d28e6245969e93c709a45bc410981d606dc08448a98626445a3e2c0512c1d1ea6290966a8ef70d941548b8705251cb60aa818b27c11b661b282a927c516263008dba8a9f0dbca1f4535891e1b143a692448807127c023817f01660efe99a91ae823b169c08e43018bf6182c306860106ae19e2177c0292a0509660ba9486846b0bbc0739452835b18043068535046a06b41df866d08061ee41ac967d04b10b8618082e1029205346db4403835a08d4300866b0cda59f412c96af06b1096612c9218874f5d1486c868c84b317ec30093d904b2100c86c41ad877e16640d680230c1a18042f18589074e153c807904f0866126463843a78b1201740d680370046003c30686010bc60e9a2c4c6011e310efe30083bf1e320efc0d680370046003c30686010bc601742c483a7874e3c8436c8e052b4238b236ccf211e0647e45ab81451046537476045899e42153e7818433288a3c9a201c66b242a506420143a7874e153c2c444038cd6100c90a872d28a51626258868c8943128421944578f765b321dfc1ad04721834300866b0cda13641df96af292a1d643518eef08ae1516b128efc88af2e245d2838917690efe30681ad09b208d41ac86130e12151422b8589077d153e38480130bf61804335854f090e4f542919452877f136477f83bf0b5e191c5f44589806601740d680230cd6178c219883f1086212c42e84cf1a6e1a5ca7080fb1e463c2c78f8403242a160629294528a8b13642a28efc88af115c5a54545877e589422bc64717b9110e2a28a2c835b19b411a8589088616041ac87090bf61bbc33586012cfa47ec00984870a9e115c11a8589088616041ac8709035a00cc2fd86010cd619b4377967d23f61dec90a86d88ef718bc6118ac08ef359f48fd46d9a7b248622c0c443035a1b642c48757074e00cc01b860101aa3cbc53e8a870f1e2a0a2aaca810c7e28b22a2c6471505115e22b93d709e906b62ab80130aaa1d84008800f0cda06b42c08b372c3906b63b080110cda58742a885570a8a1b642c48757001e180409981ad03b20754858874193c629e20d6c66d0a8a155c864813707da04cc2a88741035a03f426447418aae15143a6866d2cba04dc099945321920fb419381ac8db31d5c30090b10b1200cc11a86d9096a12cc257945f06b23c647878d3b2b763c9a36cc7570c0242c42c48235002617ec335866d0dde121cb3e91fb0e120d6463946a9853a3be22c4c6010c1a14d6019847488871d5c300866b2d5d0f5e51182d314710e9e336967d07ae08e40198235002617ec30686010cd619b437785e30a6a0e9c22184830b12435ca8445898e0e1d64b5b4443a42a11c21d3c72b0e0e00dc00786a90ef24ee43c092830eb21d5c3d895c5074e05bc57880df15be3fa42218df88a6b1c1c5d98b11090d110e3ab87590e561c1c01b800f27724a0cae28af123f10f5e336967d0cd60f5c3958707047208d42fd86010cda1bbc221945287af1cac2fd866b0cda1bbc29a87770eda59f41eb45358cd6004c2bb8707006600dc00685fb0c021bbc354853521960c5c8b98bb3090e03542c48a7b14f91aa63d690f7061e432a29ac7570eb219ac383800f0bf61834377853505d6433c5d996b70b12198626c84c88a6b1834300866d0dde5422221c72b0e0e00dc007820b08862e543bc93b90f024a0c3c187590eae1ec4ae283a702de2bc41ac85348887) (ReplayFast.packedGroup 6 0x98c64c496589f626ca49acc1104c6325a496c01f0026180412042f79ba60bdc38290e508464244987830d069e5c6449590c7125a0dd477642f7a1ca374c4b290b7194e06e423e8429084a445c49a906f0cee197c14487430f4e27144e5898312ee175c19683750dc60bda49ac1b9126a23b288bc935037223b46e9866d216e17f4214801f084e439e8678292a1cb24d44978dd30372439487388eca1cb24d46e9892f12ca06e41fa93c121ca264c873c34f2121439621184270f4a26342bd898b09f62624871c6f1288d374e49a90b70372374c6fb865a9ba724d40dc90e3125d259649a8965125e06e400f95e9052a374c87290c70f4e24ea872c1b921c71e8449e50c78e0a11f421484810e5e47bca9e4965a16e10a400f84812bd20a546e989650e0a195c6fb92ad0e5e54f24b2cdd3003e0a5449a90b7037210a42138965132623b483b90d7219e4fcc86386f10f4a26244c6857b1f31259685b893505aa374c00f8295037212044ad879512d241dc9f986910f4e19444b24df788fa195c3394935803e24d41a38dc11bee432e1548f3ca18f11f424086910c9a19ca6fbc935068e007cb91841519730e941dd8292926b24d449f8df703721e34a4a893a9847017465c4935926a37dc38383eb082a5c641dd967c926b37dc85b81b90846004c00c8425062a0c341a583492e3224ec20c878d0f4a24fc49a8c2303de1994042846e9bef37dc0dc48eb8a0623aa6fbc93d0f321e1c3cf893b127e24d41a58df7177133e667c893ca16f329c2118f028bd713ec4c442f78bd6221c3ea82f6a07750fc39790e69f3313ec4c54ec1803e3706ac88dc1082937e615484149bef07bc4654dd3803e0aa41474dc187ca0a5267cc799127533ce18890b699c715ec2774ca78d4206e2639c7070e564662638c32d2d1114c6298891098ab108c212808108e11b363668df305323792629c423084a32dc30a8cc698831ba43084c3f92ca1e644b346b9861a1ae438c4c2388fa10a424091ef0e5643b260fc1b921ce522c39588ec92af11f4213867712ae1cac87e428d851a400c2e08f8a907712141a5883b082d2c0e58189bf0f3227025fec9190f32245a5ddc49722492c0e3cf87a513a129e62cc912492af255c3c6895291db23b43ca87a713a523b64cb878d1325196e32d89950f32264a32dc7a70f4227422f6c7a7137d1286471879911c909e613c87990f42245c0f3899284f324644e881e70f4e26520dcca79094200b40dc847d0cee178c97984a104f206e423e86770c0219e401693130136329c65497190d51128613c81b90bda11f400f8427187e310432d427991da17b413c8d13005238bc6208c3f084a2c0c0dc847d084e120433b86792a0e178ca29872b074e12847184279837209e423e8bfd1f6a33cc67a971d17752ff6476802d160606e423e86770cf2178c21988490fd61f7c62591d30d52308460f971891db10944768f1297771aa40dc827917fa3be2476cf1d177629e401681b904f2125c9ee88ed0ff21aa4623885b108210cc2f18f25037253a2476c949119a57bc03f88ec97fb1064b3f4bf7a202238227fc9a309fe266a285c8f10a16268a5fac427084a238c28584ff118a446446d41b9855206e25f8d083109657e25f3c63d0c7e24ea5f1c14d08052f761288632976b238433f88e683733c740dc8297176a2f725efc6f304812f762f68279084610946f08f991f26574c71a41b984f23c7403a8ef9052e10a42118481177606e464a8f93005a312c3f288430866178c95696231f5506e678e8bbb04f217b477c8297084a052404e87e310b610641fd88d501b61a745ee80bb123a06e4b1582c3207506e60dc898700fe23ba5eec3fb11aa256c169892f0102261a5ddc5ed1b7d2ed677c85ed04f20fec20c80d711a917b62f68f1c97531be41844947926e191c4e249439286251c1be896c92870ddc1ba89429733264c4778503131529ee0b98f388dab11f400980a90772029a2f6c6d50d3a17b4351827900ea108c212971f1df210643fd83fb11aa261c53d84711dce0204158892f158b0b644a34a7b84f201d434e85ed2e3e106477c86a30ff60fec4c382ab08fa19dc4a3865905b224ba3fdd6a11f691b56155869d0bda09e403a86d48dbb522442c46d5841611f400f84272a0e196e33b8679241e43f22f6c4810cb509e623e85ed14f209e436a80cd01a23a746298c551a4e1a8c75794392e3e39d477c8263053247949c446d594f630fc62086d51c3a1a8c71786010dba11f424096b68dab29e453d85ed084a09e46d380cf1a2638747098497090237c484b87d710961a74a1492e11c6109e62f68423084a09e431a86d501a211c43fd8281158a09944984ac58d463f5a3fdc5ed05624c744a4815302be078c77c898706ee0e441c4897f134a4f244b746d584f229ec3518e1c84f329ec53c848509022e645d48c3f18821b5413c8df1005e10cc2f187fb29c6389213cc42514f62ea47098ac51c6238bc05785ed01aa310461f827908fa007c00984810b121b749618241258e43943394ba994f22e642f680d117522ed4775802908fa0ac49404bb59aba50e46c74ba996062ea453c802f0bda03445cc8ac508fa36445d8c2ab25012ea653c802f08fa1204a44883f262d2e665628a7b14f217b42408425204e387482680d11b0200a45cc8fd704c6)) (q (ReplayFast.packedGroup 6 0x96240dc2a32de11ffe3838bb28f37124ca5f477180a22d0238dc39117211be63ca8c088ddb00b421946eb855e5c42331c35116bd17be152951e8bd70d2c5dc44578dce115a28bc4ad2dcd046e39c811a8943004494f443b8926335220bc2e916990f76ae8877080f7128cb1a407380e601ea1c3c47f18dd0d7618995de8663198c7b4432f828221a2171c5c3106d09b629795268497129428b42158dea10ea0dfc429084a5a9a0a8c3a1026e2cea08dc1b90f3206e40df811b05c630fa08dc1bf02a206e449e821507d61c1c08d841908360c34125805f09425c7c06d424b837e05440dc893d042a0fac08d841b067e25dc36f8425085241bc4e5834719f2092c1a488fb17ce0cac20c8373115200741368211126a51e41d0891713061c9ca4c881b105e0d7449284a101764e32171c1bf02a206e449e821507d6046c20d834705a633e210ac79913a506fe0a8834b0e0a046c49e8429084a085441d8417062e0c741f583e5128e4664987897b130a18cc36886e90702269c56981be842b05441a5811b127a0dcc1718b7915a6193c32a930f0e361b445dc81be8427084c49b892b042e24a20dfc93f139e27244bd832f042a06fa171c93d134e05441a5811b177105462f7865b02a225b436f81b9130e2de456986550c6a193c497898f13220854125869b255d06ce28188ee82a3196c987899302a2262c3b385ea82a3109c214893d0cb6265c19890cf261e264c0dc879b131a0b8c48484250af6285c833891d02a206cc47743318cb6046c987899303721e6c4c682e3090a11f437c85630ba50b8e32d893d132e0b8c4c4899312c23e62171c423084e154c562411b8cb6046c0dc82e30f3e2632171c11b0cb6256c375893d132e25844c58bfd131213f4477411b92b6121423e834b070e1bac0f381ef0ac61bb4171960302350b8e49e88e6823710141b981e7003a1bac0f681ef03b60d2c382801912c20404194824705c6234c987811a85c7007c1d093fd07e1046e00e848502660b8c48d890512e2046cba842e385c60074242813307ba1ffc29b88f3123e0cc44d447ff9d7a046c46443dd85c623fc474890f06630f7419880eb29321c0c41246ed83ce0074009847d03de029c24281db0266166457888c6870f256c49e8485084e12042128387063e0c5c1f583e907ca271c20289c3130a249c2c986ed09ee25ec4dd83812c750e1e79e895b069610540dc848508fa0ee42b089570f3e2444a3386a51e29054632d891d12fa1c9c2118909070e0d7408d88310ffe0544297853709b226224adc95b0f3206e2463caf503ce07bc4634af5803e004c00c801d1222078ca3f439f87ca0cfc1cf841492b706e432d899315ea2c0a49ec1b9127a256a57ac1ef11c5271e242832107ca44723b3c423084e1d9a4bcc1ef0835256e3c6878713a124f60dc895b19721bac4e3930f19c625e4372871f15ea24f44d24ce38f0e06e249ecad30c9e24f24e3c787136124f60dc8787138e25e449e89cd065e085433f88831116207417c4cb98f0e1e4c4e0495b8cb606e43c389948cb70fe40dc865b12b6269456982dd12791bae21184270dd52b1637c84de92e72b144b94ca7958a263260fc8ed0371304e242801d026e221c0994bfd83d623525efc6f109af108c21384d6958b1eac3ca89c28bdb1eac2f649738f26265a4b0c427084a338a4adc7a103711bae37584dc92b31bc426e4957890a1bac89d4955803e004c3778bde92a3007c65c494f876e42b24a3c48112830f9cb02493592aa1e644a948878b06435a440caf1118d1f56b1489468a6b3ae46d84279994e108c13c8f0286d3108c0098019084a54d4aa54357803e0aa414942f788461094237427986ae11f417b86730bfa5d2c23e82f70ce617f433c8357084e0da43ea827921fa0c846fc42798a6a09e23eac423184514d623e8679074206e458184850e6e0fac20d81ef09410da623e867906ae06e42118481062a0c348cc827907720acc205836921fe2ff213cc1b91606121423e8013003a106488a81ef03b604cc053853515e209e217bc35705ee096c0dc847d0846004c3ea8881110e24d418a830d2e32255c20c86cd015a078c054493586ae0bdc0dc82d905a6254c4a088cd0f4a36a40f7894e910f11f43ea867705ee096c44083570026006424084250696437432a82d905a6221c4a088cd21ea5644ba4808b1269221e1ab834b0e0a0bdc0dc842305b20b4c34d8941198a5c64ac847d586ae007c1dd87d5069637023eac357077633cc17b825b0cda329c0dc84290902109432f88870c661a4c1f395912e8e0cac4a887d513921e344e2495192ee1e344bd488785ee096c3368357085210941f5906f2e8e24b4169842312c2256410a8edc86af0d5c1548c13158a0bda440c01f002653421abcc1305ee0d5c56245ef8cb606e21abc1b90bde0d5c152948b0cb517be1ab8c1305ee329c0dc8429084a19b44c782d30d3625cc4ad820b0bde22044448883132241bc4a8435798260bdc653896d065e0d5c336898f0fab085437185ef110e1f5417c435788fa19cc60981b90852108c32d86e91ba60d5a4b9c1b908521204174948b0cb623b43368c1f0e0e4ab24a8d30f11d9084e4a88211042625ca6e9c9870caa196a64bc47d0ce5304e16e82f6982311f421484230cf219cc1578c40926b108c49a97191826) (q (ReplayFast.packedGroup 6 0xddc2bf896e86ef0ddc4bf89a709020e244a482890cda1a4c4ae899f11ee1a144d0457f8e860b6c4a4437786ea0ddc4b7874312910f6e1ed82d505b625744a482890afe25fa1c9c339037e268c32b83930f061ebc3db89a5130e1b4c19b86fd114220743228341069a25bc478838d2931195e21484250c6a18f488089a08c8b0ce40df89a307261edc4c380a70dae01f432b86452179195e19c80a70dae01f40df89a307261edc4c386570c0209f4322c24f0c891b5e0df89a306720e4c3db8987066e1ebc3c186d713321bdc32b81bf13460ce41c987af134a1b4c3db8987066e1e0c31a86fd1142215421484270dea433c4bf872706f61cfa37bc9a50da611f42148423084a44044d0863d0dfa227c453888910ae1bdc4cf86f51192184237bc425085244044d094a120d2257410595928daf23c428489a28caf10a4212865d20de191616a895c8727029c0dc87a7130e07bc1a390e0837f06fc4d387b302361bdc4d241bf86720d3c0df89a50f7242420dfc339037e268433f85990e72046c3c3872306ba1efc4cf89870db618dc1ed93cb117a23044278855112e41a439f873d0d4e00bc1c99682867324c419c89a30c8a269408d87bf05ba261a322c3391346029c00f87b903721bdc4d38795130e07bc1a58da9298e0a5219cc931014e007c009870d0c8e0ce4332899f0dae269432281b90f4e1e344c389a703de0fac4a7896f04825a92322c7830f5e19144d388cb113e195c4d046d788fa4a2219cc3390372046c3c689a5134e1bbc8198c72867324c43c184d7130e1ef43db89a5134e1b4c19c8723113e228445d8855226625741f389a50e7e269405381ef08fa007c0098019003a0dcc1bc8b8f01160cfc06d896f073219e4051890a89af0b74498444f8dfa1b5c46d8998822713ec2848b06814f044c0dc84d7014e235422787a711c61bde3738c73061a51f2227c1130372135c46a879511cd044e089878f014e135c46741138e8a029c3d788e7089e044c309878f0e8a029c3d7878307b6220c469872911a22ed431e86f6889f1d1405387b911c5044e3a280a70f72044c47143d585d21bcc3674113923a2384227878f0e8a029c3d7878309ae044c44188f711a6239c468867d07aa22e2467c1130e86220a227c745014e1ebc3c787090de610a421382e90d9e1cbc46e87210f06109446c889f1176239c1f1844f20da233a46cc0a70e121bcc214842705d21b3c3a4878f066e1e0c21186fd0dae2b4446c491d8e8a029c3d786351196238248dc389128923ee18a96f491eb1cac373927c91e703f45ef859291a7234c14488f28e8b135c3a281b92ba2029c819971a91bb0f6c1ea8984919b254c4a584fb129917b62f6898d0f4a264a3a2c74511b920c64188ca691070b6c46645058daa26bca40850512c91e3e26b88d48e8b135c3d588d48aa32bc448644d791ea029c3a288d90de2004c00f8019003a135c2a8947f11061e3c1878ec09107007c00e80130032220c053478f91ea029c3a288d90de206e420a830d069631cc471878f11cd23d64a880a691cb0c54190841291b7108c21390e2919710a421283a10c551d160538429003e004c2138019003a1d140dc88cb0e0e1cac46d947f20661e9436786e711c5236e05388cb217e236c39587070852109c81986cf0dce13ec47148cb8e8a06e405388e70f1a52544714745814e007c0098019003a1ef43dd874491071ef43dd891a8d031a0c3404881864a0c64b8d4657911219fc441436988fa19cc9b78678814f029c4658369014e044c19f847d05b223341d9936f0ce50da605388cb0cae238c47288d106d218d408d878311ea0b644668a5f0512220247ac0a711960b644668a5f11a223941c0828911a5237e0f6908a86d3029c1b448d7805a4d22462cbe71272191c4e54657814e325c32b86e90026006404480850caa2d1a32bcc9716b2195446b43a180260064240801d084a5d14b9d868c8227232c16e88d4814f11f433986792196029c1a0936e814f195c23e86790512239423e867306ba247c053865702361f0c212842920de238c470863d02361e0c08988d4814f195c12788c5068e09fc31a96f711ca046c3c1847d0026006433986791bee19644718087259a23440538373074222069b3872711a5029e1f380130032021c0538485003a104cbb18289026e33b444048c591ca046c3c18429084a082c64b835d045e08cc47188cd11a20e5c0d586350c7a2fda45fc6370c7a271245cc7290def22e43994657890223d434988f711ca239c46788e102361e1c89988bf111a228ca5088df06ba1f0c3e088e30da618f437e87330676234446282e90dee07b479e88372eb50d7632b835c91eb239408d88f50f6e1ed448e48f7885210945ee48f591aa23ce16a88ce904b0c4c19182828dab26bc36a85090a0e26fa36ac8f7104a23ea2c9c59311ea1b5447945938b261b5428089aa8b2726cc28389a881fb12142138481084a13bc27980fd0b25247e36f86d312ed1b5627e84f911ed029e23e8013014e1b54bb1491d803e004c00c801d1235044e47188d3066e1bf41ea837b0225246e5fa947e8cb7196c08d89949223046c49e89d486bb11f41ae88c9845e19e2434c56b13751a0634089ce907719fc4b1435d8852108c620431b86360d7241bc3eb138d20c62cc8972904b141457b4259827a) (ReplayFast.packedGroup 6 0x109c26e415191d624ca08dc01f02a20fac19983c10f6e237c4b0811b1372274428188fc87830ccc36a81bf2652029a1aec3b92cb50cce0a8801f0f6a046c4d8834b07d6029c1ae974906650ef6127869086770cec4d889190a66270219dd4670a622432199c8fd0a0e27020a8c423084a06fc0a8846c84272d5c8fc8dba82a3084c053801f12221efc0df864503de121423e80130902007433986790bfa192c27f868d06760f042b18333077a0f8cb2f815087c7029c10981ef003e1734240868d08260f8c17083130196113ca78817309e61a044b3853712bd13ce72393a31e350f0600f80a7090a109c1dc80a3206623940b3936321f90ef600f848508fa04ec2b1838b9e2a0d5e34e8f228677084c053801f08fa19e40f782ab01b5084e0df80a70bda084a199c91711d214244864213803e121423e855b04261b5217bc313237d084e00f89110846109417b821306661c4c2364333803e0d2c27f841308fa3044192c6550ce5084e48880a7090a0074068840f03c6075c0998af10aa2231c28388e88373109c2128505135e1b544df84f9223226da0d9c655037d04260408282803f15bc00f8109036620c40dc41b3803e15bc0df80a705ee01fc3ab88f2821304241de80a703c640cc20c88e52e35042600f8423084e04244ac94fa821306fc0538423084a15fc00f856f11e5007e00f82e90de657c408483c103660c1418a971a8367007caf8810907825bd40dc801f2be215bc19f88ec826f3bbc8938dae821306fc2b7801f02120074322801311b643cc23e80ad0de6121447681b903660c1418a83570e5e1d2409b855115e223a428489168367007c46d90f30ade06cc47681b905d210a421387550e160b6c46641b3803e06fc32288db21e61bcc477898903664b4c9a941b38c8a43cc37982e90852109c21287b9132606cc4c5870b09e61d54189830482130cec00f83c305d223ecb8d401f837e108c212846f0212155c05381e5090a120400e85d30b9a1d640b5801f027245e4175971a803f06fc05380810212155c0f285d30eb256143de813b0b321ce4bb386491dde01d400f85e30a8232c4b8d4109837e191421184250cae084c192872f2d622434482890911d21b941c5832d2e9a20843e982f700be042427e88ff0afa243a192c1bf04260ccc32b856f064a18cc0dc848111da1a6c5bc8f1b0c9e1a32319c74b0e925b5c78a432584261a943a381b8842740cc32b856f0d060c9460f401f803e004c120864904263b6a192c481064a505cb8d43258c660c94b8d46338852109431986830d0a1d64199866d003e497a342c1bf075f029c211842508da11bc040865e8667195c0538485003a54ac09b81330e5e0764341833305120ebc155856f037e029c06d808111da06e4342875705c11a1648082d312050cce242801d014e04cc0ec847d002602b4242801d0266029c00f833301ad1a0e38286e72331195e0538485003a07bc3de8657026e0e9420c4657814e07bc3de86570ec2174a32bc0a703de1ef432b801f2c39195e1dd841886770cec0534649928625f448d896a87170e2c1ba89068adf06fc0538423084a15bc040846e8c8b029c2f6c423084a15fe03f846e8adf15bc214801f084e15fc2fe866d21cd15fe383857f00ba5c6c35281b88aff1c1c2bf8429090217b463392ac8bdb1c1c39583570426007405384850c8a244c6338f1523325c6cb8c96d70dce06e40998c130bda075c20c46458e0e029c242801d078a028cac2816f02e2072c0f188f5027217b4175971b037115fe383872b06ae15bc496857f2e3606e43528ee08aff017464e456f837e029c211842508e2315481983370e0e1cac1ab919912aa15bc3ea8ee70426029c3a8875d2e3206e42bf89131e423bd4411814d1b76034476a457f814e028cac2817103c617b22b7c6e70f5a1ae4639456d8dbe31c48b3873e8a1747d4777450182b2597a27fc317106d113e242842709021094ace43e386220c745c743db868e3e1411790de87ab0ae41c9c02d25e10e3e1bc89c310d2249a1bcc379124615a449043798ada15bc4d94377890a120407e858c86bb029c4bc865a86af10a421383d48673121419c433b83ca524a19cc6f522750cde3778c72866702ec14741bf866e0ccc0df899d130e1eac0dc87cb08fa0b74498835d0ce50cde8198333130e06fc4ce87ab03725744b8d4333837e2674199833920660cda19cc333134e06fc4ce879303721eec4d1848106722574349868305a60b3c49889490cae23dc3a189a112de0934399889f111222ec30d86ad07c50ce619981bf133a1e4c0dc87590f76029c1c7850a866f1ec463981b90dce1e944d14333837e2674199833712ba0ce423e8357051219e219cc9a502361ed41f580a706f2142a19bc9a502360ccc3da81bf133a142c19983eb066e0b4c4984337814e11f403e81e92326036c1598678866706fc242848101fa16344cd83331342269c4ce8569014e1204346867f208a14042de88f103d23eba199c0fd08fa0ccc46586490ce50cce27f899c837f0ce40df89a307260ddc19b833b0666261c478896f0ece04c44cc80f509f6266a1bbc9a3134e1e340dc8657014e0ddc4c381ef0f7a0d1c4d286d30e461bf444f88a111762154899895d07ce104c1b9873e86ef268c4d3878d0372195c1fc87c3089e227c444882f07b6)))) (q (q (ReplayFast.packedGroup 6 0xde600984330862178cb0392951f6e399c25a968b0d190da6766827906f20da4247805f00ea1a8c34e86a50706183494391eb0c1e134c239839923624a543398c95256d0e6694a8fb687070e643ab8f8286d31a8c1b48ddd1f1e1fe4b5986a50bc64a547da436987060da4247849700ea180435283250cee4a5414b8de11f263254ae992d91ccd0c96352869d064a377c7db81bb0ff229e21c1c6a300863de46e881b90ff21f8495d941b16aa5aca1bcc27907060de21ccc39d1dcd0e0ea1a8ec686f31a8c34e86a50ff61d5c1bc82b1167d0de61bc807519123de47738f812caa178c2f9843305ce52ac72b437980523b2a13ccecd04f20e0c1bc438f8d3a0cda1c1c383004a36aa1c1c4971b561fe479943799bb200943fc964886d300940148dd484f33b34199836904f20b941bc90950d461f5c877884b10ba1a94a7094c51f6a184ca7f8fac86f30da4172837684f30da402f82791d8d0da61998ecd06d20de424b833886f3009c24b936d1f150da602f836900523de485d82b1230603621b4c36906ee1a8c9268f8e86ef1a8c7d34369892e50e47be94c11ef10d76155833ba60e132c24985950cf604ecb274339a96a425219bc6a31f650cce34e8ed6864b1a747c843038d3a3ea2175d39d29890b9e00984b5091e5cdc95642e58556495a153c747252d09e615891eb24ae11ca128c2e505ce1f320dfc2510c9a43620ddc75728220a5ca2789f883731fe462541b3854e42ca089c0cd14cd04263c58791153903f61cc83951495029e00983f1184a435a051c0132875007e5f790d906b100761c6856c80330a3c86492e880270064009811308fa0c9419b40198026044c00f8279014e108c24087ad0f720ddc07e80190c9e1a3400e83170632331465e83e3071e02ec164401d8026044c00f82790f721eb407e8705014e108c21284030afe164a00cc01f04f2004c3dc87ad01fa1b9c38280190e3a164c18684028033044c053842300fe11d2009c11308fa108c2128019002619cc325846c80270064009801f04f21f2c05181130c8a23e44e580130032007c13c87c312c2140c4da40198026028c26b80191322007417482eb12ea0dd44c0401d8146006400e89bd003e09e43a8848508461204b8d8c730e1645d44e789b50ad232fa00ec0a30032272c00f82790846236c61189ad2e361c2c27d89b48033007c13c84230e12308cb8d4013803e09e400987bd0eae0064384801c8033007c13c80130f62028c4e787590eae1ef400c801d82125c6a00cc01f014e121421184810e1645d44728cbf03ae0de2009c113014e11f40dc86790ce606fc19981bb00260e844624013837211f400f82790ce606fc19986790f6e1c1c24284290846004c00c801d084a18acb9d8769063246640d9855b06060cec77f43038606029a0ddc1b908fa007c13c8673037e0ccc33c87b70e0e029c24284290846109466081bb0c561da48cc81b30ab6403c19d830383c60c0a0ddc01f04f206e40df847d0cf21edc05180a70852109c4e6897503760e641c089151302078c86781b3060506ee05189cb003e09e43c181b9037e25d439988a110aa27343db89bd08fa19cc1998679084606ec7f489ad07720ce2199c0a30226007c13c87830852109c31a85fd0c96433c4e589cd12ea2604393838126cd06e60898645037106fe19f847d0cf20ecc1b441b98846109c199847d0ce6028c089835d037e192c0dc89ca86bb028c089801f084610942388d310c0219643258edd04c624e20dfc01f08463c0c08980a70102232c46241b991f214244d64109884606e2051c109070606fc00f8279014e11f42118427084a317c7818c611df65c6ca9c8673014618046d8887706ba16645dd8efc86bb11f433985fd014e007c13c84850846109c3e581e306fe0d72084c8bf0c6a044c053810917ce0e8604091f0870706fc309801f08460cdc77e8383084a007c2118efb092e11f413c8c5f18c25c6c3398601084e54e424285631dfe0cec2cc82ab10ee44946d843838226108c21384dd0dea0eba19bc423084a11b40894303814e121423e855b06b9084601289dc83730e0c0dc41bf852e06fc23e8676837f0a5c23e8679037e096c14b801f04f2108c00984270e8e08445f395ff0c02330ca294211803e09e43ac8747052e108c21384812a0e5a1487e8337062a505c6638c990606084433f897a837f0e8414b8113003e09e423e84230cf206fc32c8cc119865c6a0dfc47d052e19e4b428613003e09e42118481066e5c6c34681bf127d135e00f82790eb2108c6558cad2e350e8614b81098c6a007c13c847d0852108c213848117ce19e4a8386ef0eb208cc084941707425c6c3d890cf0c9232aa084c01f04f2220431a8113014e314cb8d830d0211113e152867a87c71a0441d896882270f8c4cc811307c62664588801f04f21efc4c3844f159e135a227c01f04f21ee464b41138226268a201c01f04f2108c21386f109be1d248cc43e3884e108c199c4dd03671bd40d941bf8cfe331a0d9cadf003e4a5413c41518b3a5a6a08dc4972c564e6417a401f803e11f433981b30666007c08d865b037e191432c86550f9625841f182dd02a224ea1f1c11b173106ce199801f0236196c0d987c287833c3c7938e4508063b52199c423084a11b40df411b88fa007c08d83330dea19ca199c11b0846) (ReplayFast.packedGroup 6 0x2164841885b1082124c01882b3015a55040ac84cf2e9d213e1ab83830fa71a74774439984ce213ca8083990fa5213eac58d0a87332174877842b008600a490f839890770fec8f64837a01e1fec6b740e3896a038a418c80b28b120be258941721420e3a410cd050ff63792400c75121f51f766b58fc3212a1f743eb88191096538430988011fce31b435290129003009c13183fb05320b7c35282b520261a442f484b5201a102474247fbaa024e7484a47d58d3a41523e9c69d1a211f3676e885d21de425469847ab8d3a40423c7cf3f1d42011c997904f00f61dd635290568ecf365c023932f291212c46f6442d8bc610b4b2796548eab00c40658c0c8e970aa40e247498c26493a3a2c0d9253d1d0e79f8e448e771a746c347378d3a388a399cdeb212e342a394c4b10cad099e1338ecc8dbb144ca9145058b464492212d4cf09621b7213cc4b12811099e1338279084a1a8c35285051cc50c0e92e836684cf09e41338303084a1ca439984890dae4a1c30685498a9219ca399c7290ff21a8c1bb848b0dae4a1c2889743099616bc15793ff029e3e1a394c0750e52122435186a50dae324c7da851d0a3e4d7494a47298ff2125c35183771dce16bcb634425884a4c3418147278d2602ec51040e3837e565a009c01301c51c4e0098a5c88bf004c22f470d80265caa038c01300e11c0600992488dfb004c92546f78026529207fc01301fd1bce0098e4a8dcb004cb7d46d78026583236ac01326711ae600996448aef004c2bb44178026105a039c01300e51ab6009933c8d0b004c96d468380264d3a340c0132879196e00993d48cb3004c9de46578026469a32ac0132131193e009913c890f004c839438f8026121a110c01304410086009802084f30c0c13c838f1a55193626586b0871f4c341c746498eea1cda1afc76d0b990afe1af82bf05210d9e00982a929ca12d4b0682c329b60a4414783670412095436786950a46028a1b8c013009612d4b0682c31e720dc414a864584aa1a42133c26704f23404181930d0c671a8c6ee462b854a4c121bcc7610c1d0c964588faa86070de419283030ec23b2c307c4970c1e0a5cb2589f88c1f58dc42d962b0b325042181c3031d95164e157926a86070c0c43984970ff206e4352941b224e574c3f08e5f109612d42c9430390e60c0a2f6c0e528a50c961928eca8adb027496587e08aa302743f1885b092e4fd2192c32504f20de42a8856d0bda01d43fc86a30d4a1f44ae985e3252a399c7da8c9525b117b635194d30bc321cc7d34593892e3eac8aa876d09f25324346456da9a60e3a2a8c4970ff21a74a0d91270372353463e92b11a2d0de61338daa864b3b2c1338dab1d8e15b42478875092e15441928593053e5cfc3f288430866178c339874d0eba0de22c9c07519163e1c3fc82e72ba639622b6d54324062292173c013091e583417395170d6a187c88785e08aa353f442487eb2e7e312c14b869f2b0514de0098c24884f179c14f88d6870700bc9264379a836125c893802d18961f944218c7d0b3206ec3f0884b00ea1a7419286a51f6a399c1bc861f2e71099e2128031253e3b341338383066614dc60a8cf11da50e0e766842704ce154429b80d900623b2c1c1820b05622cfc2b6457fa59621622b6c6a50d461fea1c1c013184a12441558b3f28e63acc2b6802f0d4a19dc1c18fb08adb3dfc7c181850b525a6a2a8c49105561a7435286790eae3eda133c26718da1a9476c44d790b2420ca34426789ae109c06c85510026124c84c856d261a00c4768826710b60aac98d813b1da6144c2ce93b68adb14dc766856d0d463b52133c6a304cd15b60098493213215b42be8859298a3b4a2bec493055619dc2fe85f32106212ca44908727ee2df424182b50c26138cb7082910d1e006c33090ce8adf4e84a62456d9f163e948628377092650e47be8569805e4c5a2a8c53706063b342a091391dad15068418859299d14de2138e348a6308c442c45059f6a33c403d8fac89ff1cec2da924716f513ce3518ee689bf148c87e4151830a054226bc42701b200c40b5931a898f2f34149448580261234b0683e30a3a147c9ae938681e7004ca2e84b52302012c018929d23fe42ec61281a906260c9c07983e31815049e009929d092658340939204850f0a1cb6744818a26167429e447d80261244259851b090d10a626785af10dd109e79f842584f234aa211c013006e4864a1f8203286e02fc05c96fb00421cd4201c4c728a50f8e00984932c1a12d461282e72a2e187cb2a929507c35ae43464267a98a3eb20c3c49727ea0196013804308422164128885900ca212c38094e081db2fc442c40658126009c02184970842216c42c885d2106212c877908726ee53849ef8065049a0f840768267061620ac400888f0c36176423c93fb0a2a061a1d9cbf115fd0ebe02190831096309cac694e087431db41d343998052017c42d88591082212c2198f4d29c10e0e2f190c508650da628e84d31e510cdeb3693de84f3004c1c18ecd092e0da484a87d710964f7c13c86a30d3a1a9419b8c25073217fca588fac87334a54afb4337866e17fc1cc438386d23b3484a87d910824b3c01382790706375421985e30d4a4a546f0438386d23b3413c90950fae212ca70861321de21743ec8841004e125c34e84bb0d4a0de47c982ab167d)) (q (ReplayFast.packedGroup 6 0x125c986928709964e7c42d886b2ab633fc107c52725a905f60708267001601146db8dbb2a02216c435817c841b053444d417d80be036c2db84b3250e132c0be814d0a76144496a417d8c0e017c6d7810f055e0714082885481c3099c005804501c205f470294d31a0905f600580451b76534c1cc40e1ab1636c2022c07501c250e4022811ba17647ac0658472808b330c02240e184ce566ca1c958b1a75034e60d8045884642ea005c267023603b42ab8dbb0b7a002c03a8571008a0384069930d1a1a4dc467d40d380be041406985ff021e4a542e889e881c3380c9b88d98808b146c25891bd1b3201ec3528e08801736ec62388590cfa01d436485711b26311c42d8841005e10c426687cd10b2212c84188610b7a125c2108093008e5a6c57d9087008a2df49fb825102fa1c0c27e84fb049a1bfc445888f01c220ac005820d041e0ffc19e46c98ece15c625a941705cd0f8e29083e28aaf03b4286c69d1b79121615494e887c7057436c40ed823603b4079c7dd0aae099c07983e304ce4dc42b88f2687c74dc478040f38fba155c13380750a1a0f8c36487dd0aae099c03a87431c8a01d40798c1b09091d0e02f938310423a9a364c2670aae1f7403a850d07c615c603a81b50bfe4c341ce80d9260e156486043e387c63a2480a9383106d0f8e03a83e3270601d40da8d1d006251d473b96bd0e910f8e65f83e31d0d143677387550b7a15c4286930d0e8514362728039020a52c4428882d0a1a132c2ff8c488ae306d4738455784ce15c42ab8047265e1b222b8c267109e1f742b8958b0ff515c6017849100ea06d42b8815b0a42390ca54885b108210c426593b50ac61d5c2e84571805e01d40da81a71c8616aca54952f10b6178c4208571252a174441d8419163605dc719484f80ea3b9c0da8e36906f46d46b7482199d6121480a47fb80ea34ec72280f3819603ca3eec4910cb11d567348c9907c51d0e68c8c0f07c51b2629b8ee48ad301d406c81b5aaee0f8a076c11b036a03b434e8f05109e02bcb4340ed823606d42b4826701da53b22b4c2671dd2155e0ac87cc872b106441d8bb6836b124413382ab0eaa4b9415581b5072a155c36487431a75155e2b48d30872b0aac248826700be043c2de810525de19e4a41875d06120e5401c85950d9217e42ac847319dd0e562378ab315862adc2e885570d722a8c1ca8e76836b0aac133958b036a1a0c3e685e324f51d5677387551dba1b2624886c88eab562c3aa47cd805e53dc623444b8002112c2728ee48f1f146c259838e8eab124471b95411a591b2601c9254836b06d42e085ab1d563cfc6c641b5805e58ac42d8841036915f65928f848ae31d841599475004658b229ec5c10b563f8209cd377210e05cc15a96d9027111261b29065052602ec5c3442f8962195c417442da80a4254b2c87d6878b003c9c7433b8962196c41741b5886605662f1910c8237099c08d842d085e05640da833b261a122c1e28da326e259bc71386551b9d0f169868c3b0916099c24b939f10b21fdc42d886b0b6e01d402586d70a220eec7138a7b22050eee24586d70a224c34b94865517c2287c911433b892e4e7c42c87f7109616dc19d8d99096a0f041dd8e028783144c272857108921d94309868c8777125c9cf885906763664352955f1c110cee9b881bda91212c470141b5904206d477392691a1d06d606d85b724ae0e7419d875907760f142e98a6f140606f40da89e9143203c408a82dd145d0cee1ce8739092e4e7c42d886b0b6e0cec0a6853d2986144467e969324d237b219dcd030ff6378a0acc2670b6e125c03a84930d9200c42be8755273e216c43583c10566597caa0833b02b23914023966f2e165aa464397288783099c3c7814d092e4e7c431880b10b2212c42d886b0b6e0feca2c81c702e64a747228b7d09fa14ec288969307811e3e24b939f10c6202c42c884b10b61ff443584930b6e1e3c73e93712cde3bcc32a8f4e8f1f124c065967b253a1b5c093813b02e614449a58f4e8eab124c661846d0eaa3a249b8966f202a19547ab457d892e4e7c42c930d236a15f471d47499c9e047474346c984ce16dc3648ee708e620dc838942510ee1824a3746c984ce16dc24b939f10b621ac36480390bfe495c1ce843b0d620acc39c85110a26132cb499395029a3bca364c267092e1f349cf442f885a046c133842f1c4238046f5930d1a16009c84a93410fae387c42586a5096253843a48e24885f099c217878f261a3bfa217c26700ea10bc8078ce705021b24239803907a616f42e68b4e885f099c17287dc885b046c133842d085e2204441930d1b75220e08d842d085e36c2440cdad24d233f242ac5d313d110be21787d50d3a213e9868f2c8fab1a7478245699e7e38ea217c267085e3b9c9348d3a885f099c24b939f10b621ac2db87cd0bfe0d72216c7370faa0b943d5411b892e099c42785690b6e540442c884b085a4f74000802f023645443098ded0962522434882c31b2d10b613395010b6e10ac2168c6d10aa174c26c846f099e2f6a216c49304ce540442c884b10b6210443585b7092e4f742678001005e10bcaad9151085a053477986551e8121de24986d7071e036425896688ad3213c2b48db690d312c470f45698926099c623958b10b6216442085691aae46d47378047265e52242588fd890ab) (q (ReplayFast.packedGroup 6 0x6f2059c18701660d746ab931300560a6c3f0908310964ddc24b912504f22df42b58d8286bb061c05994cf10b61f8c9898d2c830f02cc02286a501e7344c03d80f2816702cc0c38047259e3f0c7739257052e4aec8bd82d32535061e02394cf10b621743f190ef02fb45ec16c916c816701140598deb27621f5c425948922d221a2059c67d088e002c0d8817d0d4a02ca0bec093030d02ce0228df100f602ca079ccf11a1903b60228cfc816733c46f64045808a03b40ad8491231602cc0768097088e03cc0228447231e0d72079c6a30aad02ce02280ed02b612448c5804501da111c059918f01e502ce059804501da056c29086a3008a025c223800b19da05f2079c6a301e50d760ad852105561b948a08c79096d02ce02280ed02b654ec1ae80ed008a011c24b80af02b6124415580b301b202aa1aec0ed008a056c99140b382b61484676920709224c74155931b15c645040118b3702e60764059855d25de1fbc3f884cb0bc6210487784350d4a35c491c8fc8868b42541ae93aa84a348d484a406f84064864a1f812906d6008402782c880cb00dc280931d21760ac431a8203232e50fc15e8129004201bc036801f23120d14973404580ca011498e815304a10e862ff8d24808b14ec3aa83a101da025c2238045231e390429dc6a301da025c2238045221214ec35180ed012e111c30d804487430e8412845ef86de04e21d0c6a301da054c99183a101da054c02f931b00460044b7082b5210e1fc487793b10a7617bc7e143a181da0e8430dc03902a64c6a1d0c49301da02bc67483a08bdf4c6c88680110bc65b8421982b520f90e861d08d368bb3179ca974531819a2b8a151d6390dad03b62988065092203b415682a309fd03b604b84470d4603b2298c06502c20194222c49105564c6c008843ba9065bf21ffc6a51ce905f63528e4880eb1a5c7914065812e111c126807500ca0344a59406580ca05f475e43b3819a42ea1d8c4b1098e0e3a0bec075007212340328d3702be17bc155929f26363bc4771925d019a04ec84a8e410d3a1f5c11883ff1e463c7c2f1817c80eb019403a8efe856f01ec7e4417981ca55b20afc15f2cbd044e841884b210e4fdc15b85d90c36223433440658d46019403a85ef28723c0a032c097088e093435192a100ea01941d8805d092e044c75a83391a51044e34e849702264fd428a885b10b22174435884b21de538484a86131dba3b9c77494ff0bfe3bac2da843a8227124c6988d3b1a7a345401c85ff02260e7422286f102f10ec61d88ebf2b7634a21d8c497076234e419c8ee4876314542ce94c510b621ac38180431a6234ec2ff843a80cb025c223824d0d4601921c1c5312989019695081b100ea0e0c03284970765019624b93f50126019476e82e51dcd0eb6169928c870734c469d8d290a2a17fc2d794cf10b621ac21d407580ea1f32102c3b10759054639484b10cf60e3c1e1875f0a4608141214075888e054404b80450d2e111c0a8838304ce125c9cf807510b621ac2db87dd2b3620d471947dd812e111c0a880450706099c24b939f212601d468a91f71a790e0e1c187cd812e111c0a880450eab18d43a44383812e111c0a8804504ce125c9cf885b21262104a7e8eb51a5a59bc0188e370196124ca6c91c282a305441c186a328723c8237fc0d121750546936815089ff080cb7e415187064c7485d813b02be03340688d290a2a345469781510d3a13fc69c8d3d00f634fa1c1c7550dfe0e0a3b3c2ab2df91bfe02184970dfe3b8a3aad26d070510b62388a2c87074a843aa8383085a34523aac42d1a2a33c469c47498d463c821c1c69d0706361c03d87438d4a362239bc0d1253d1c0e24b8cf68dff425c3ec87d721de2104425885d280a4d64b1546c98a6e362a303c75716125cc22bfc6a51b2114ee04b8447008a0e8429d8d310d3a5c4c2bf97151f8d15feb8980cd212a43bc42e94c52e2a405c9d4800d253d14ee04b8447008a49b4216c69d2e2610b226bc2ab09425bf2216d7151a790e861d0842d092e347419c8e68885b125ca608d1487430e846988edd221a178c84a82630fae420c84382b5059e5b840fe908887ff425413182990fae422484181fd2dc6421a1d0d26d07070e0c69643998546080c8cb84c7017e0e3a0bec17d0cf50d76a55842c867b12c41d04251812e111c126c6a3008905f603d87290ec505e6258872906761d8c30f924e82374c0c80640d38d3a1a9480e40458016011413380d300eb15fca8040458016011403a8d9300164ac402240e1856a2942069c00b008a36dc03ac26700ea034c24b84d7273d034ea1c8493008e4cbc827865500f63dac82b81750b825a6a03ad1f728723912022c045001601d424b82670e6e4e7c42c90832592364a03ac0750d3a3cb203ad4d301b242ea022c26701a616dc005804500ea038408d817d04a24c3494380db292e05e20bece27261a343208dc26701a6002c02280750086540442c884b22a236e2069c00b008a1cdc03ac35700ea046c133950110b621ac2db860706b901d61ab807502fa50e4acd80d282fb099c03a90bb02fa0934a1b85e3067a330c211433d805254ba126d58b202905f6133950110b621ac158931d027605f4a61873924d505f6ac58f0082f317340bc4045801601146db80e102fa0934128c62b1a1d093613385b70966) (ReplayFast.packedGroup 6 0x166435281bb1fc632a41738e7484f3031434e849701260174967829b224e574c2cc86a5037636446c78c2105ce349a062c69d0126111c13c82f5018a0a5c14e82e304f6099c3578fdb1cde3ef416190651e9204f48fc85e30d4a0652171c29d052e2e5456386a5059e421c3f7908310822164376962b0bc614cc0ca427b818a0a74049869d04f20bd47738497005a017435282cf05b60b649ee8fdb193e39bc7ee8fbd26020b0c207827b165906567ee81c51f790316049869d04f20bd4773849700ba111c89395d30fa21a942f1819518961f84425941b092e00b417180c527ba3f7217ac497088e4c4c14d87e3224e574c42d86a505ea0f0413385b72952415475090572abe413a1e0d5d3092e449c1d083afa5fe39121d0cead20aa4c0c2ce905a85eb125c14d9313224e1a943e887e11096017422381950bc6574ca0d8497224e00b417180c522864c0c9ee8ea4818b125c893859905ea012c06784b5113a47fc062941724f209ec38a84112b790bd6a0d8497224e133cad884f9187a3a7a171d5c12606133cad8905084f31a7404982791dce183c3b087570d4a3f8c35483392ba639d213cc69d092e024c223829b224e1a940ca84470126574c2478497224e16640dd860f0ec209e417183392b6214dc75542e39d6256c4981905e84f341841b88eae832b16f413340938d3a06540498f04837b1d1c3e141958d3a06540de80931e5a4b3c9868d3c837b024c3e941958126046e34e80dd808a36f2049c0dd092e111c04981bd04f200ac967829b02360b8c0ca91250b7a099c981833920290b8e19c8d6e8237037413c829b259e00ac04981bd092e0b8c0ca91250b5e046c8b542e3892e3ccc6b5427981ba024c0de8ee7067212d424b84471f8616bc25d885b10b21f8c42587f704f20f047e2930304ce4eb400092e105e909e67e185af008a125c2238d5105c659347e2827904cd06f624b8447037a00ac14d83a1075e0a6c967802b032a01742b886c8874306f498987e310b60a6c967802b092e111c1d083afa24a16f497f82668743125c0ca85bb224a01742d78d85182e360c6c4848b0dae0e74a7f87130a4620020decee706724c3425a849705c6122c92b839d052e1ce4a5b8d571ab216bc32a84bb037a3502171c4972b76168c6ab84bb10b2212c3fb83c0812703740498497088e0e84734802b053644940ca86a50b5e3a1c7468e8505c630aa1d0c0dd0126125c223842109120e8471b802b26260a6c3f1885b032a16ec9868ea71d5e1d5cb9343a1875e4b3c35283a1252a349a1d7cee7075e3462210c4971c6e00ac967931305361f8c42d8421261a3ccc7504421892e4fd46914195892e141206ec093008a111c00580dd1b3238146f284b5032a0ce47004195808a125c2d784bb10b221743fb90ef212a3414981917f0842380a06ec4470016011406e8da31dce12d425b8e21032a389c8a3930309c610d46874195808a12d425b8e21091230e461d84470ace13942d184351a1e00d4025917f019e4c048a98195239a043454780850b92076c5698e2f014629b45488791152512de02284970b5e12ec42c885d0fee43bc84a8d0f260645fc713842182e64d5206ec42101ba0ce602e857081bb111c005842125fe011405980dd067233f40228497212a43bc42e86a527ea389219cc339032e53fc449932d0c3e11fc292852300ba20bc30184798ea219ca19cc045092e387c19c8d0c81bb011406e86a51a26139421a40dd896a017424585ff0ce64b54a0b889d0be21d443ac82c301ba1b3c25f85290d6247840088294884b1a946d34421808a10946cf84891b2e108432c8da0884301142728421086b125c84a925927bd10960228d97092e16bc25d885d21de4254210d30d19f50d763f087f72a450ade271922684f3009489284bb0d9a216cae687e318ba3d0a049c093056e3b9c210802b06ba0a6c678827920290d7677384890056011c24b931305361f843f190831096216c05a82b519e2196402e8489092e111c67585bb29da44949fb905d04ce16643098757007a4a54347855b0c1217e43b493a6856f024c1ae8421261a111c67882b704ce1094a76885b10b21f8c841931315f63d0c2478654884b125c7e2802b05362fea15bc4250a3612c42e290af0d4a1f8498982b6884b33c4780442181260114223800b084a108402288790d4a3714704852102ae33b2212ccf1091219640228db8884314dc701436b8022022a1aec35d01260dac21092cf00560a6c67882791ad9108667885371f890dae02e848906d64b3c2ff839d252a1d7406e842f19e21a946c6436b86d60ebe01293a522f60a5c92b436b99e230546ac435d808a024c023835d1bca341484a87d70a6e212c8a88e0286bb111c0058045012602cc67e8045015e0354023849704c6425401382f30fae05cc841884b016a4f7c15a84e3241217fc1ce83af252a1d349e08c852d462892059c0451b59024e049835d01663b9c015829b19e209e482740b386ba024c059930d1f8600ac14d8cf104f240321aec09306ba061c773435d99e2024c059930d030e10947e241bda38a55320c3d1232625044e29585ee812701146db80b3012619f40228497084201740c38c3b1c0a122c01a8cf11c4e19546e785150b5e533c42d885910d611e408987252e52193429c4187808a33c4a678859261a)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x190451a4533aad209946aa4497ae2a111c1598336886b002c6da437989165a4c39485232e521b3c96f930686cf002c71f435780524df4219433789261b5c25a82c32cfa5c54abb91df06ce419400b82550d6e1acc2968f390b0e1a5206ec31d21b243d2049c4932a8101d603a8f20808b34a40a28d468017002c2f880dd008a00949d2809282fb12d498f86d681270cdc02280dd22f60a5c0be809300161a8c14e8fe90c024bba19bc6a302fa024c0058f030c0212120bec04501ba05f442086ed0bc61f8c625829725de024a0bec4970fb2213442d833718ad01162a4809301ba183c3ab83790a66024c0be80dd0c1e1d5c022869d0afd05f604980dd0c1e1d5c02e804500161a8c3528d8f1a4e308496c40938aa2024c2f7817d0d4a1eac21a901282fb0d5c06e817d2ba60a5c16c927b042117be2f780dd012618ac936827a8bdf024c315926d0d7d024e3588045012634c22a8c00b0d5e1544742869d256240422a8c6af01ba17bc13d862b0aa11c563ff85908aa31abc2f7804501ba35ac6af829d0aa11abe35785ef24da0374005820b0d462e3434e829d1fe64ac473d46af81ba01140058497299a348c958873a8bdf17bc35786bf81ba3ae4a18800a8d5f17bc00586af055e1ac40be86750eb2002c34e86a520b24ac4752417d808603742f186ed10921fac3ef817c8d63011469b46af80160374022814524da1aba049c09301b91abea188d288bdf17bc2a4862bacc603722f7c0dd27b61f9487787e110960114452802d092e434c4568d368a93011469840ed81ca1ab2022c69d008901ee0a58f22808b0174076930d008a01ec25c44218d46415203dd30d00f6002c30683a1a52a1a8c3528f2e80f74c3435888590d461a94a67905700f633c4827404580160e843069287261a122c25c800b008a111c94a86970842002c35185ee88434a5413384191076152436b80d70a6e1744b3043a180164a1c265930d01ba111c21086bf0e4a1abc13383a10c563a8c0a78e7e8743027435187eb20aa0e848a246af8e2a1aba392c29d0c5639fa38ac14b02923fca357c09d0d461fac82a85bd22891086005848b088e125c06e84210d5e4c343518e448d5f56cc35d86ae88434a1c265848b261a183413387030ce61ce421086a31d411c0e24592870c1a1b5c25f848b09b61bc433946bf8dd6002a357d5b3096a1b5c98186bf2d1e14b213dc14f1dd903b600594d3075e03b413d80dd06f2183c3ab8533aba61a94354427b81da1a8c06e860f0eae017400584470a6609ec13385ef8d4a3abc67a95b28a671a94830427b81ba183c3ab80dd092e09ec797829d2c3103b607683af8d463c0a076c0ed0d460374ae98297158e2e5414e86a5059e421c3f7908310822164376962b0bc614cc33a8ff10eb2415a076c44701da099c25c86a3075d03b606e86a301da4154357901881db002c07692b11d1103860d8945907f605cc07082de81db037400586af25623a8206ec69d01da0372126c48f29d503b6126852f01da002c02287030d46162494a93710d4a17ba381c0450e2a002a34bc2af29d1180e34f8e24849b111c07681b10499046e15781c481db046c076800b008a125c35888590d4616ec2c492951b7d046e022800b0e2a046a076c0451b6e03b4a67885921061a5c076c0450c06046c22382670016125c02e87252362180407680430e061ccc6cf8e011c3e55ec2dd8e25112611fc19dd40b0ea20cea399c04524da36c2392c0450236002c95886688e2b4ac46c947138d463882364c59d2bb91ac68418697a10e0ad490c800a8cd31a8c6d1464589a64a1a30dc2a525dd03b600594d301d9180e00585f1854a5d0a2f7ce2b0a6e3892181d57706060dc22e2c2a920c915ae24787572526172430485f908724e6a181c48b05520c0a2abd52f1b4114ee34f8e748a73356c73993031fbd13e6245865489c7062c9f5400b8d46002a25bc4d326ba1da43e087c708221c7221accf100f64032218c85d01f510860a593948783053c8e043458bc61bb2001c5150242000c59c4339858619148ef42f58a3612cc96a42e78a3e0e3a171d61f1c4909ee1bc8ef484f306fc33a40f3891619da062c59d202d02ce1c68a52812700b4926400b818a02cc0628093008a125c017800b01e64db468740f38126031434e86a50016011413c827b01e6344213dc497068909e613c802f092e09ec3ec90ef10822174218962b27ba011468584f9086909ee0178045092e09ea13cc04505cd002e34e8093088e031400580451b761a940178045092e0bd419c82e319e20f0403d827887834f7470f42e3808a125c17143398d4a0bd4017804501ba0ce421985e3252a33c429b8e2a8673011486297071b710bd60178045092e0b9c17192ff01c50b9e6de83391b250b8e9ee8e2284f74f743994279a7ba3892071d3dd1b3d0316049827904f6031417195d2818b1a940498497005a4f74049869d018a09e413d82e7053a0a5c77384471cde3f6c0ca84b50586038c16782d90d22192c59742e7a8362e34aea427b8126125c01680c504f21a749ee849726260a6c352941b224e1f8442592cf1b0e3624ad884f9187a360a13cc0c5012609e413d95d3052e1a9416782d9210e1fbc3f8884121de1bb490085e32c8e357213dc2791dce1a74049827b053a1a9430787612d7509ee24b805d224e) (ReplayFast.packedGroup 6 0x33b427a94d300ca191474c84e50b4a11b45f290b5261e2d848588b5080cb002c032844d053a0f8c777444d801611343ff4065891e01923ffd0070d42402a226c02d0899169674c92870c1a525c94a869729763a743228eef0b4a0ff45488bc703de2ffa21dc21108760d9a3efc1431d7510ee2478203054a10ea1b3c6e106ce10043ef47fb9e321a8478e40d1808e03423efc00b1e2e002cae487e126263b823eec4832d7e1a4a39dc297053a097a387c48f2b6d1b8605292ff06f310041bc800b0e7638fa322ce9b0e1e3a721bcc00b1d9e029410883790c8a1b8424786d70a42002c22384e50b4e4d347a98c7f06051b8624786590016111c8028cdf060519169868c230ae10de6108848f00160de432c864503723e74af98e5c8c8b123c32c864526e20d9a322c00b0e763a621bcc3790422123c00586d70a6e14849588f7b1faa4fa47a3444da4c24bc21bcd3130fca210ca7e800b1e320de42b3821126261f94421802d0866178c94a85d10536506c3f0884b091e025c00592f50afe106422680d714de581c72e85bf1d3911365388570880314dc1084379a6261f9442194fd0fc20a6c0168211091e025c00584332836178c94a85371f3a410c66f90470ae2100497a80d71d321064b2c83398ba229ba12fd4831ddd02960058d3500864af400580a50672002c05282111aaa123c69086591afa48648b482b5258904564128114814b084400580a504be3c6400591e925561f6414b829d2c6e1d84777425f8086123c005867d0c6a4bd4777829d18964a9cb59941b0fc21f9412f86e1109643bc9578c5709fa1132052c2110016111c052837924223b821bcc00b1dc20e743a6875d0c8a46c46358c670d9d0d5e14e8eee86734ac46aa425b83322242108c00b1e2a0d5c00183390422011c0058efd24ae4c3414b8d3522f61f9487785f10ff508461ab83390006002c1bc8d3525523b8430082a5287e49ac93d96ed04220a7412d94511ddd0de6005837906ad0ce61ab8003001638fc25a87dd1a6a010c01287df1dfa495c1ce92d5052e026c3f290ef06721fee91c8ee08fbf002c95492b11dc11f76005835700064c3477e837986f23b84392cdc326250de6a69800286af002c78a837900061c941ab84348f9b421c15a96e10e6f004498d4357a872002c7708d3506ae0b9477e435784c6011c1ab472586f210d4018800b0e4a3aec3e687371d9d1f3628a800b00064c3477e814126e62bea2dcc4010b72070a392c0310926442432a85011d9e3c5c3928eee8f230aa43c886770a5214ac87e479182aa1b622bac59f1c390de61bc8791086a124c001800b1c7e34d436b87cd1dfa17fc98384bf0ae91f360058ee104c6010c1abc15906ad1e460058e3f236a36d23aad0fd221915d62ff839d1dee4c1a225c4b502e602ecb818574824f38fc6da80cb024d0de6001800b287236d219cd4b9250d0346ae192a48007002c0018f1480cb1834951400380163c64225800300720aac0328339015e002c22380d108e60a04299870316523bbc14c8ee081a300e494f80d105564974b3b800b18d60de439dc00b1d9e4dc478b470382be0364a6c444b80ca0ce4057800b088e112c239873a8c730a3c33b81fd26a1112e2258339086a002c31c8eef029e02743f090831096421c15a86a11e3a45a42f48f168c73112c00180350672019421a848b0016111c15494e524ba1c5c770826526261f848419087056a0a3c148906503fa095483d85e3040a18e42b6c1451d75112e032843500160a6c770406580060194158974280cb0ce400584350ada1bac001c00b1e2a002c78c83390016019421a844b00063f0498987e1109645a497190048007002c2b6800b243250fca1882b506aa3d4c84381450fde1f8c3fe80028897002c97c8ee124320ad484387ef108248b2032c065014b002c77e406580ca111c2368339008e002c0528eef0556112c140853316520a6493a8d54889701940528031253e03441558a650926111c23683390946002c0b586550e0619e488687510bc6006415a90870fde1fc4420882929fa112c21947038b9a444c2bf9143176d0296032833900160acc3818031014a140475d832f1d9d1cee06a87548adb3bbc14e814f0ad91c0e057800b0a66111c2388281145a03640af802300225b8415a90870fe243bc8e98d3480cb0ac485d931d006e124c19c80af00ca03640af849782a613fa032c2b1092619e498e8447232e4764160806527090ce60058447092e1cec19c8e9b0e063b9c98987e521de1e446bf853324010ce60058e3f0e76125c38187cd0016111c3508339096a4aac6aa8d8126261f84425887b05861db43488d7d0c26127cab747cd888e1cec3c8d66506051cee24b800b088e1cec81f8e9b200e0ce4adf473b892e002c3e68e970e763a0c4569623028a1e423e6c447092e002c95883390f9a002c3e9d5bf1df91f367e992f920050ce625a829706710c0e01a848b06051e4677794311ca51d8e6bd8d688eab0a042998a2c8e773a0c97c8e6c8e673a5c74195051cb91adea8986b68e4b16845f146b78d8614b435b86108d7f435ca1f45778aee028a358c72b0f5e1d8a357c6092dde136a315c7af2781125e24b83668c1f179c13493888bdf4d7c1c7457f8afe3bba299d5690a6635fa2bfc83b2b1d15462728bc2892f125c21a45499462)) (q (ReplayFast.packedGroup 6 0x1f1c3e58611168e1dbc56681af03e916c620084ad05e200f424e87a9220e12dc2d886690d463b9c14d8c4b0fc6216cad885370b764172334c6a31b7500f601e864e8b6316c429b86a31dce3d5cb64901528424c4a2d2c84725d90bc620084b70cd20bc4883882b109e441c415884d220e20ac97c8e3685e30bc433484010b4a441cae386a31dce0a6cad886a5209e113482b482dab0e0ca22d2c66905e2100488384b70e2616943518ee71eae4c4c35281450fc2406c118844d2029169638994cf10b21714b869083056a05cca15433b856a1712178c6690802441c25b82f10b4a20b2178d10705e2127402e84ad2b8e20dc62587e10fc6420c42d86a32b6216ec3e89127209e415c2f185990bd21db415a868d2856189c19d42f18d9a0bc22d2c5a5109f39bc97c8ea08b4b1694426c7251dcd16962d2829b1c6d169671b85a51c71211e14f9630906f0a6c14e8fbc905b19a42009107096e1b34178882b8d463a22178d10705e21c4e351900e85e3448c04d809d0056053c7dc421da9fa211c40885e7005e56a410e829705e20f42364c2a9280e5392334c4b70802441c2d884f30cd25b14389461f9bd64e8c6cb45b18d463812200c7cd0b62100400184b71b661b2424792f5000620b430f882b106b1a9474a482d85360a747dd482b893a000c62587e310b6187cad885370b7640d230fc5c90c3d1b266d98e811f7e4c4c3f085371ff632dc02e86a520025cc409d815704623d422d8c003096e20dc2008003096e1b242d8882a8c3f1d5c01e870e8b63000c27985b10536312a2d8c02d0fca1f8c421885b24ce10cc74985e3093a4a542dd856a8803000c25b882d0c3e3f2c7fb80031c160a6c62587e72152407c26791110bc620d4777884d204e16c420094af1eb510060018ccb19921002426c0031c160a6c26791110bc61d2a41ac4cf0006053c91f9021106a585c81348358962053c0018ccb199248a42e385e90eda3d6cba285150a7e1ce416091ab0ce6064c510461f800612dc426884f005a20d400184b7105a2134427805d00060a6c62587e10fc6420c42d87251d1e1274ad885bb0fa2449c814902f0bc6166425885e90eda0ad4346942b0c3e0cee0b9889914420cea427ce811f7e061c7fc484d9b3637f470696c51bcd20b600184b7105a20de7e58e0b20464be47fb482d800612dc364882b005a20b441ace6b29c63f32416c02d00064be474994e3205520ae3518ffc8d931a8c70844b78d9212dc414c5dd2cd512de36480031e124c3425b86a319a512de01a930d00ba12dc410c6a50ad71a8c81c44b7a52a15ac2e487570c1212dcb9e4801a1b21a3a364c48b0d92119c02894ad243646cc30493608feb145c3f9cb492b4e09fc18984f08d931b243e6c0031e111b26001930d0d921e46351902a8d93000c98684f31b664c34364849d0d463a4a3aec0031b651b26015829b1e65196624c849d1d21191694a8b3f0bc60a5c46b461390b621ac36445a5829e128a1c3c4b1070e0e3a27fc7010651135e90580e50041128e2f388d6893f103c2e5444d8eb25cb2223c2af2a29111624785210dad10d628a842888030aa4a03879080cb124c155806502a602aa032c49309ad011e0158ee08007011c03294390802000a151c6d728820a8a200c03705622214a39849309fd0dc610182a52c3a19d20a3c1471b9108463b487c080cb019421a4047808e084213cc02f270109462589417092659dc1558126827312d4161887b05521a44a6d950d04f1049e39490fd0ced011e032800b091e011c09c85210caa1b5c73681270016348474c804304a104e6032804702720dc40058e3f06f30b0c990971486e3123c0058d9d1bd2342461880270ae2196470c8e1723a6127c3eb884b2852184c25a95968273011c032800b0272059601894751dde123c32c92071e7e0aac72e8e6d1ca6069c74c8b3f02ee0a641bc41398016111c6ce8c31022715c4068c4b5091e0dc416182a929ca1214a6d82bb0d02436434a40a7891e0aac22296fd02c2036425040478946123c032800b008e195405380d11afa3f5470b802704c6056c1798173194a2cda068c00b01a2056c1559141166e05ccae1937681a337a4684802704c652c492c928c814f123c32a800b0b4a029c226800b26e2375a053c48f19d2002c0ab852119da387405386a11c31029e005848f19d230cc0ab852119da31448b488530fea4ddc8438113027205cc15a80a7011e1a3c073861f0d9e43f43ae8672808f02bc2478065001619140688659008e036478b800b02ca3bbc2478659015e069c052937705561fcc59f8a0f10121002023c48f00ca19140688659001605840238d7d1faa009c131928d0fae420c3e6404780ca123c0688161008e128c98d80112dc20ad4ae180b481a3002c6e480d10cb2385a322c0af091e01940058645240e19640d38801014a4ddc3f988090dc1200600580650c8a00c4a3a8eef091e19640579207034e3f547b08f9d053205d41b346e1806251d4777920705560d9c59f84008c8b002c6e480d10a6e385a2d2ce17089b00c4b5e443bad0e0aac2388b2888030a647a38f7b1fae04fc138436780620d9c98d43e38566520a1bcc57f0832284458982ab01ad0d9e1558031253e2cfc889857f162502960bf90f080cb002c22380a504220de4370840106ce10ec290815728b6) (q (ReplayFast.packedGroup 6 0x16ec73e814d085118ce3518e628a7b12dc19c83770062441c091849d0a7a1ea4a3a8537034e18cc3518ee72d5220ac41b47fd900a200c3fe9083280120de29b87a9220e3dbc01894751de616f49209564905700bc29b85ab2a5e178c94a87f5907610642e88b1a8c67048c19c853d06ee14dc88386a31f5a168c88380310f523acc29b8fad2cce5ab4118453d896e0ce488386a31dce00bcb17453b89260acc29d44b786720ddc25b805d07a638ea25bc33906ee124c90a8031220e048c25b87a928ea14dc2ee886f0d463d5c7f490152d5204fc2d582311006559225bc49d06ee017419c910702460f4c25b86a3201e16dc29e8f5702ea1a9480d8c6d19463fa229ec5b7220e330c249805d095a04642dd86550f9a3fa40bf814d235e202442f94a68a77485435b9448896f017444083d3806212dc25683d2896f124c90a910700a252b423384bf0fea46ca213d21b08ce30149af43778672441c09183770f52109c25b853d0c6614ec72a91a50fc6216ca5485371d4d14ee29d92f91c9914ee09e91f90c8a179c29d4633805a395c97b8e628aaf21243f593128a7b12dc213833906ee441c25681230d06365c6d185e7005e155c6ca44b7884e0ce488384b6884f0ddc29b8633084e0ce41bb87a9024620ac29e8837220e1ea4b54849d2bd64f9c32294a90b4b1a9482e453d891e4bd424e85a5109e05d409e93e70c8a14f45bd484f893a3d047a5814902fe4f9ca54482b8c66109c19c83770f52441c0918eb310563eb43fc95b09057123c97a85a51efe3ddc0a18829a8424f6a2d2c02d093a179c2d28b3f0eae56b2319c3770a6e109c19c83770f52441c09181a70c661a8c7738e272d5200bc2d580d714321744389d44f2a5d109e1bb8537110a220c24e833906ee1ea488386a31dce5aa40158427202a3d5c287813d000a4caa213c82906710dde19c910706ee109c389882b0c3e213a415c3771b251c4e2138377024636544398e5e8c3f00b4b6045d9805e214a25bc8791055109e19c842706ee017488388771055109e1bb8123084e366472d8e691d0a3a1c0158499272d109e357833886ef0ce4883849d06ee1c4c21385d90c3e222c25b8ee710eb16f4b8244b7893a12dcb0094ed052e216c3f193db234a04ec7a493e50ca9187e2db94332d8a36b22ecc71306ee127419c91070c3e176443a8ee7209e22262d5970490eb0ce488383770e26187c2ec949b16f6216c3f1884127b653f4afa44278e260ddc24e8339220e109c444888b10ea3b9c7f8829f2c0121d643a94ee911737ac25b8e209113441c2db943311125b147734889a94e2164841885b108221aca7e94e3099e378c000814d184e585415a85e91be1109e38983770672441c30f85d9084e3b9c8278ff12e7e05fc2d581490fce20248d7442790ea216ca548ef31fb2052421348758fc621049ed94fd02923ef22eccdeb1c42387c01785d88c3f1c4c1bb85b728665b146f6817f0c3d1c4e19c910710f21c4c1bb8879110a127443a9396910b21e46d847cda02a1f347b743778672441c091888306ee5b14ae38dd091070ce409188791103441c43748798672441c09184670a2e035c928908d244921de256803507a7119c60283d28863210c218486f8d463e3a357c4ad091652b4357921a90ab00bc6ed8ddd10a7511493347cd891617bc90d43398f9a000c19c8e3c880316dc0a096828673048c133833909260174429930d000644342f185fd0be610bc2008fbf1f9e5b0ca97440184ce000c77d8f0d005e54ba19cc12304ce214c9868003067239ac6cd8e8105365804adf849510aa196219cc0030246214c2008de7261a3efc016849d04ce5804a7182971f9a520c06b8338880312740018267261a21bc01584010552520c14d939710d11006015849d04ce000c14d840101361f9c3f1880910b621dc29b94a710d121de0a4849d0b7a58047fd817f235d21be001826710de21dc2de8e0d0bc614dc24292950ba2106441d80d714dd21de6fe802f29ee53b2437d6c51bf90ce6133848f25ca14dc20c85bd10760ce2434ce0d2c023fe2429c8530f9921860bf836690ab1a0c747485380063b7c0018e3d0246099c00186a310a6384424982ab10aa31b4352903890ab099c00185bd19a601747f7829907f61a9433c90390eae0e1c2e69031170205fc8ee8b1690a716f4428c49d109b00ac8a6484787f655523ffc3fb0b6e51547ae8655206205fca2c933528551b2694a90388b7700c428044b78b7a44a2200cfe52c0237d2091d2a1024506be13285e7053641ec0fe82a9285d048e0d784b70246100477e88371b69100620081230f5206bc88384ad096e3bbc01e87ff1b6a16ec7738f47053a050c10e45bb9dde0bc474d8f63028658f43f082310a6e410a178c5e7053e1f4210ec4a31dc1048e0d78e3f0b7606bc200910705e2048c10e8e190d423872091d10702460876770910725f23c62091c759081e11346f48e191c2a385c0178265099e144c2cd94fd10de20fc09d907f05521b241e6821d1b920d540048185024516ee0d78eef0802441c6da82f10b763b9c81f829f2b7d16ee97c96231fa50bc625b8efd035f06bc20082f1220e12b401e86a30b631a9475741af88020bc48838051096e16c40d786690b7620de24792f48b771a8c352901a835f1d840b1912d0f524a542e4840f285a) (ReplayFast.packedGroup 6 0x52c3f390a902463d6c28a81390006034405b8cc902c9048e0018e0b0246177c8104123800600ac80f92ff1f2a4eb43f390a90296332c66484b50a2649c42658123027347247fb4123891617bc5f040d1816e3cfc0688123220e13ca091c003016e034402e8de702723efc01686a31dce15c47e6827102463d12138c0d1000602dc6f381391f7e01743518ee70ae23f34271861f04cd04e602e81648247051421a40d1816e3cfc05b812301a204e413c8303036200ac883931305361f943f1884310b6499c1978537143e09c4352955f20ad09c60158270865f52a4adf87d10d4a413c2f1929520b90c0e09c8279016e034488384b502824c4c3f1885b0d4652a480a86a52abe406a13cc1390056034488380b704f20c0c981853726261f9442192670bc10c0e13c8139005602dc068931305361f944219267220e4bfcad88fac84f3034405b86a3220e12d497f8f8f02834b542ee86ae82730344883866881a302dc00181390a6e0344352955f205d0346068802f04f20504b60826684e316dcb414139816e0504133827901a200bc215812300ba000c989829b0fca210c933813904e215c4814849910d109c6ad8903082734c4c3f388090fc21fdc02584b5000619f42db814b06060b0cab8887b0d2205cc1fb81c104e2040c09c82a92a1a19d48ef864b06d50c0e0a585b7005e4c4c3f2884324ce1f9c40487e10fee41fc8188f5d093214640bb811f2b7255ac461427981a200bc05b814104ce048c0018dc704f214dc2008e0c84f300bc02e8e0f09321a8c708857127ba383209fc80b2ad5034605b81410006034429b813f1ff24c343c8413f8006099c13c93130fce42a4404805d0b6e052c351813f261a0b0c0018a510bd205cc2dc9000827f14dc7fe8cd30775034600180b702460504133827900ba4c4c3f087f72ae205cc068930d0ae221ec7a88ffb1ff21d9428a84992b01034602e813f060603447fc413fa6261f8c42d86a3027d09e602e8dfd02cb4c341814141a5fe02da09fd4c52061048e05b85df027e048c05b84450282441c3518165209e388424c888882cb16dc13c93130fc21f9c4048165058655c42e2817328b23bca0b2c7f70b6e012c0b24279a20e00bca8e8e268283048c05b84450096000c0a093130fc21f9c3fb8809058655c42e2817304e240a47f685ab108d09c62db94591de6059624c86dc8283048c05b84450006012c7078e0d093216ac28982c32ae2548c2e2817310fa20c46fa413f816e177c09180b7088a046402e804b096a04fc8839547084e1a8c70287cd0282403a09fc445009612d400186a3027e4c346fe8ffb1ff2050698984990b56144c1ae413f80ba334c708902b20623ff414d85b70296144c24580350bde19349ff4123816e111427184b504ce109c2ef84e304ce441c43781230bc200bc93388490fd606e2091c8551bb102de0918339028202dc3d4837704e200c4a3a966b0a6e3bbc28881a702ca3d1c7368fd5027e05d425387fd0dc1059619c8141016e1ea4138816502460ce40a080b70f520ddc138853704f2069c0ba803128ea3bbc14c836684f314dc0d3803128ea3bbc7298f6105322182138c377067202dc3d48141024614f413882f10a6e1ea406b81a704f10bc67a3813d1bd109e63d4910704f204f497c8f6284f31ea48838e191b3a372470b85e702ea099450d8a0d2cd62b3c50e85a71432284c2a18083142a14244ec4271816e14dc29e8377067202dc3d4814104e23d1c6f48e6d20ea3f52138c53d06ee0ce405b87a90282441c01782711b3a3a6c7298e990a1e00244074271867202dc3d4853d06ee050488382f10bce09e48fc848f1b92385c0ba8519094e1ff413894e51c390bc670c8f6320ea410a13cc1230672050405b83770a7a3bbc3d481a7220e179c06b82f11dde37240ba826505320fec50d8a0d141e0f6c50840b7816e050478a40b7816e00c41e983770282048c13c850b0c663d1c1978e6c8a1704ecb2f850a8c670f4c0178339016e124c90a851127020dda13cc0b709260f4c1bb81410b761954777814d04f239b47ea817f0b4246bc402886b247d09e61bb8141016e16ec777814d09260ce490a851104f20f4a05bc3d306ee050419c9107016e18cc7e98e15207e3d7c2f3950a8c6702dc1e9837702820ce488381230c663b9c70c8f63143e00bc9ba93ac8c6702dc1e98377028218cc016814b0e661b647a347338296535a36cc515270118ce05b83d306ee05046f48dc9005e4dfa05bc3d302820ce488380b71fa6385419dd2f9207d02de1e9837702820ce488380b72c26386205bc3d306ee050405b8633067622ac6f446338a4e050409d814d0db23bba19dc3d30bce47e40a08db4816f0f4c1bb8141016e37a4b5a8fd4816f0f4c21581410246179c05b87331b3902de1e98377028218cc0a5814d1c2e3bbc0bf80b7107e53f205bc4a721060cec05b463387a6179c8fc83d3005e0ddc0a093691c2d0f4e0a083390a7a59c41e98efc8a7b050443c8efc896f3bf4213c051091658fc21392d486ef05040918ece82830ce4883812306ee124c01892150a7a05043d494750a6e069c31986a31dce395473e8ea7053216ac0bb82ab2636151c58b41418a7a12dc19c8377092648542889107024618cc3518ee71d4200bc4018e55028210a2401d1071dce00bc24992150a22)))) (q (q (ReplayFast.packedGroup 6 0x4e6256803f00ba09e409c42698552288a09cc03f0226002409c853702471a8c6c541138246000c0898db2824700fc02e84ad04f2048a0d7d1fb2cd5048e3348113807e01740018113035e15c4134826d0932009c0919257052e1412091c1231d0109b624c8027053645ec89287e50b3216a487781bb27623a520d7c113007e123c0018269035e0adc36b86a304d90ade351851d0a3e01747fe8cd326ba0ada0d7c1af05365acc2f182b78d4a1b22134c11304d200fa136c1231d2509a600185371e19044e01f805d095a09b408982790d461ea414d8499004e45ec13491250fc24a542d490831d5e2dcc7ba4113807e12b402e811304f3188c34690f504e3505c247838f180e1a02089c03f04e21a8c256848f071e14dc28f851d19d6044a138c53725f23c9a136c03f053601740b282698bc6098c02a4165aa8e12b498892ac8227017480a935d252a169202ad2b9257500fe004803f1a5a00fc771803f00aa36b205bc3f92c15015601f800300aa3b7a04ac02529c5015601f8055012a02dc2794095807e05940048c192e0212b4ab482c3279a025406d40b7a2de20f415a8e690a821b1a02ac025007e547405b805509e612b401286230d1a1db4a7183fe80ab009402a40b7983213ca04ac057230a4ad40b980951e950156a718e70807f002401f8055016e044c35182691b06361441e8af31ad509a62568d850c461a343b68742835f10c49374113822604e402a411380aa048c3518112830f3a8441e8e848227002401f80b7095a044cb808ea10c461a343b686a51d49044e74f8c19209d02de3518113016e015401f8009030e349441e829b2b7e3472089c6a302250616a4285ca8227044c2ce8499109a0152091c0412579044e2d780b70012035402a803f095a044c091883d0c461a3439288511d0e1db43528e8c82470a044288ea704c628bc2e385b08227015405b803f024620f40c2811301c2396a0c2c8ab029621ca091c0b702460384731412380aa044e08295b481c71e6454a40b780aa048c02a803f00121a8c05b97011b160a6c86195bf1ad902de351803f00aa0024b8082c300124f348c2916f01b605cc0c595691ede02560a285150129015601f800900aa342c0718d9f093a01040898e1f016e38848b782b5184e420c2b240b78226387c020849d004e30d4256805d04d2429c17987d90fae061442090831b9649bc05a869f1c020ad471292d5091617bca05852b0a5202da089c041093a12b40898e2122de188c15a868d184e1db417141138082127485387d7210602d415a85e90c05038e02a803f0d463064710405581c6144c2ce84990d4600fc02a8057095a531442c87f71b76188c0d7868c81c716bc004803f00aa1a8c071883d2e02389a071c11304c600fc02a86a3022600240718c191c4e0a0423a8b4f0d4a171c71740e3895a0024136883d25aa55a414080e284db098c00480db20c647fc02b84ad04da28b451784750b9a188c2c1868c84db002406d84ad050209f41a686230d1a118c2c58ddb0b9a20520b2c4990b3a531442c87f70a260b0c0b241af856e118a0b2d3cd089646120a0c0db0b9e28ba071c0db20c628bc2bc85cc80ab00fc2568113004e1a8c0708da3107a188c02a868d01c636843b6842481c712640714113801233f202acd99093a010402a8e03022638148b782b51601044e02090a70d3e1f5c7049083149217a202ac041093a0154702916f056a15bc05a40b78ea21b3c3138690807f1d7405b8003022600246b9813920524c4c3f290ef0536098c8e392bb04ce00fc8a740b780121d7408980b70246098c14d92bb007e05048a7933a8283000c78641238b3a126442640b7800600ac98987e310b6048c39294c5016d048e98987e5108600ac9338122816f35d46b384f9016d044e004800302264c4c3f290ef028235cc9d88e8e82830a6cadf800326261f9c8548139030e3a04748848b0caa39443518e93073a1ce48d14139ac824c4a091d3130fc6216c0158d67091653146ba86550d4602da089cd9b1c1a341c070c49d27ea4e749d840d185d64ec205bcd451ace35dc1ce81450a2a1ce4868405585d6429a004c0b71e7e034405b812301c2111429b8141001201547a382f11faa46943f388092b7219147eb40558282048c00480b701c214dc0898445220e034414d80551ec2410c09e84a280ab0504091800926261f9c40487e5108600b405b80e1088a044c88380d125f23d8cadc904b24c64a52004c14101c2044c05b966b0bba14dc2228123220e03447a990051f82401c09e817700560a6c132809f0fd21f84408907f0d420154805800924764a52070c1230362034409c8141005a03840b28fd31e8e09b436c4165828203440898139220e0cec09c81410246034408980e126261f9c854910702961ccc9ab8f6281c3050409181390226034405b8ee11e2a441c07085df1e2d038698987e710121fa440c829b0b423c6413281af01c105060688db481c30384777413981a23b8409c829b0056048c0b281b10226034405b8b3b013e1f9c854827102823bf4b32887684e309c478a4141816e044c06884b502824012138d27109965a4477e41658226034405b84b5096d04e605b811301a212d40a08dfe8247034405b92ff1d9d044e06880b70006332408980d100063f2c05b8e0b0056407c97f8f95275a) (ReplayFast.packedGroup 6 0x31b44588493242a0a04ab4812f231a1ada097c2b31656124c33d8b67042e2cd41e183ab282500fe01f812f0012000c699412f807a04bc24984b1071e148c128803d00ba04bc24984b1071e148c394803f0012000c0ac86a319a64d7415580f282b30564140821e84f30a649c441598d463fba097c143007e00f40048003025e09e40ac8e8f06060b947fc4303804e0bc62498bb082b300f4172815885d7184ca624159800600f40ac80d1056f009c2498bb11ff505667408e9102b20bba13cc7910502124c10f803904f20aac8598595056e0794171859d04c60a6459542e38d4640c213cc2810436087e238826305325ba2097cfed01c239e201fc143007a087c256805d001200fc01c82ab253e4c6c07980d903ca072cacc8a38807f002401e8493043e19541348281007e04bc23a82ab1a760a641328b28843f00f40a1827904d2087c01c803f09264854256800905564a7c98d84c724ba036409d81e503c6072c00b830905d60a6417184c30a5a196c39a8c2c85c712b423182e3162a34e2175cd631a363bcc1c18d4284d3124c90a84ad0c4609a4346801720ee4fb213cc143007a01740048271043e086e155821a843f00fc004812f001211d4140803d05320aac10f8b2884e3124c90a85290a5612b4a0b8754825f1a8c6b2403f807a124c90a805d001200fc0a1812f0e520aac1d88c7704be004498d81e50396061eacc818684bf03640b580aa84b306643bb8590830f0e1c12f412f807a09c4a35803f028655a4249921504f2178c3518493242a0aac26381fd28d610ac12c8187025e4222171c68920ee0a4215bc0d9238509e698394b92ca909c601f803d092648541388269002e1d9a138c03f007a09b624992150d6e4432134c4ad0c461a3423187312dfd097e33b90ed2a91086e859859503eb054c06c4143ae2a00f2097c2991fe100fe01e849304be00fc377909a807f050c01e8493242a14ac256941700ba14a412f90fd043600fc09d8527004e002495985db21ea1a3405182690cda1ec4358913f0156003406c8acd0612419c0fa8173025e037c7798d4f09320bcc73b8e7d10a639ea134c4932135050e01e8493242a14ac256941700ba14a412f90fd0bc6086c13486ef0cf20a5c0a183ae84d300f40048493242a14ac256941700ba14a412f90fd0436510c959425fa21a00f212cce4501a23c9a10dc4ad282e031e24985ef221900fe2569417007a124c90a85290a56149c02e8009043619dcaa485e321fa1bbc39c92b30bb61a4415a9443018e00fc0a19265053239ea10dc2ab007907fe3518774828755a49c440c7a82e01742f78529256643f42ed8691056a031c24e8041016a1fbc3f8886b21de429c80a8481201d031e7428e872e12120201fc02708662114854873909023c9c4f18e42807b00f401f8ee0807b00fc0018f09007e12b401e86230d1a43d40a18c3104e200fc00481431a12031c6ce8041007a20f46ff8e152456485c91c41438286539c01e803f053620f404d4143807a050c256862321ea1a348198270828700fc777829f007a188c8b7883d0c6a002400180c701aa050c131876282cb4acc90a4143ae7e1fa440c829f056a19f415e82df07fa1a9c44a888d028628cc523827d06820a2452b837514c5050e30e861903fe175c83d4045808a28ea063cc190079026e3e98f14808b28f41ba8a3e807b00fc6da803f001200f42998281013601141758a71091e1b5c28e851f2a8e4d740b2403d805601143d4825f095a00fc0048eef053e031c299828101aa14dcb35851f0a3a09a41368143013e27cc3f487e10a9a151c40882790d420adc94a8b09007a178c9ae821b189a096464742b79d3a08c482342799d3608c4821426d8f523aea134cf531d0640140a194211665031e022848f018e002401f84ad01b600f43fd4045807e36d40048281007e14cc15b80d504d2011204dc0d504d1011604d8009050200fc29982b701aa09e4022826c84f33bbc01582e31d2e3d7c13c8b3285c73bbc0a7826d82de27ca04dc009050200fc29982b701aa026c134c29b04d1026e17584ad00120a0401f8533056e035496a848b013640fc66d8cdd0bde28c42a486730c6e1b9c1718a328137002415b828101aa00fc2998eef05d6053c4f9800901aa12b496a812b14520a6c015809b0fd2206401f8eef09161954a0b82f105be28ac15a826d0fb90bc61ba837b144e590c51b426dabd2468413642b78536015c175848b00120a0401f8533056e0bc41978303091653943509040860700fc7af80091dde050c06382c31e72036c0eb81cb06050cbe00484ad05860cba178c2eb00120a0401f853305e2122c16182a90c710bc601f8eef029e122c02b84ad0012031c1618f3901b64a1456b81d705e10cbe02b93cd256a036a181cad705e30b5456c42eb84be00fc77e426d891609b2171c627256509b62f784792565097e01f800904da0b8c70c82eb052e0a6412f42eb8c1e3422171d2f9056f00fc78c426d807e36d41368009007e34d213cc7e521de4a32136c03f04da155c937426da07e044e14d925322f500fe0018113007e3b7a09cc029245d00fe256803f00ba09e42798113807e01740048003022604e4683802b04da15c468f849d0536449435285991af24a540dd85ff1acd09b60048003022604e43518d768273002409c811319f9)) (q (ReplayFast.packedGroup 6 0x1e0c1c384ad0012082c170817120662814200970f036a0d3c1a08347141227dc4fd864103560e241ff440193e60b641ffc2a513e90a160e9828487fb12b4a0b96df0b9a1bf43b68126807b145c01e43db88ea27f21e9c7c70f961dbc8db43bd904636ea1c3c38706f200241b38033077709d41d8d6f5043d0e8e07c8020871b0e7ca1f438786ce0e0e004837d80664b021bdc0090066087a1bcc00906ef0a9433a436b895a074cab041378b323bbc77984990976216c3f1809d026e37ca05dc5cd2dbe1db405d812686cf00241aed2b101a90cee19d8c030f4e2f4219dc7a10f3e1e645e74339974e2e942838ab6866f2c14b0d8afc82132a840848a7514e50cbe5b78aef16d10cb69588008814f0bc40534325805a4412181c5252af90be602c85ca85e72a0c3c28a8685e31e748ce8c030f162f3a16bc70b2a6d029e0538ef88283173c06d814114de0b5c52242e3837a4a5c3e142c385860df45fc42c3949e0e2452d42b794e61e3453b427988ea1d02120c311040206d412042718a92191c3218a9a84db47fc93c4269824a50fa12fd67914860dec1c68a4e84a31f2c3b49296843f080c152824284375b44b658f4f028a3fc20a3c1471ddd07fe19484750a2d06d641281b5050507f625681d30eee049a0e9c3f707e61a4a0dad0790779061e152800882bf27dc50289fb0dc60cb417c881f103a215c4509069140e18a489a8a090f4e11520a3d5e7028e38520acce150aea385a0a1d2b30265049e256868d08a2165a091c47508b901aeaec8dbe807f00fc035871b17460df45d74117822e47e478340019c7200045bd41179c56382471282ef1a2503ce5828ae907222bf205acbd517b21be43cc8bd6814f029c05a8bab07122f42047c08f0b52167480991f91c49023e0478e1f23f2403205ac39707222e82053cb7717260e345c0400190b621643f19083184e000402080991a05023e2da8f2a807f0fe45ce806a807b544499891b2804f414c19240098006002401f8f08801300f401383e3001200f401394f909264854134803d06f2009e01e8493242a12b400480270c461a3487a808f056631b433b815903a615dc2fe81270a4644bc26d87532371023e01e80272cee057a013c009007e34d401f8ee1007a009c01f8009011e1c0c01c80a71c7d023e047803d004e31b401f80090a660a04249921500ae5c4c079967303fe087c2e780b50872043c8a190b1155a2be45ae40f3811e015c01e802718da0acc01f80090a660a04249921523be0b0c79c801104120a44b2f853b2ece08141d185870af218443748a8d1e39023e01e918d004f00fc770803d011e050c013803f1dde00242998493242a0aac26380f303fa178c71f8299211102d608b91fd260d023e01e96770286009c0048493242a0aac263825f0022128498d81cb03ca09b43948186804f050c013803d0012086a013c03f028600f424992150a4e023c777812302a60024299931b00225b8415a8027016a06d474140b58082129c94687ed016906d674d85e704f1048e004803d0926036415584a126f602aa053cefd004e278c78c408f804e3a6480289e3208500fe047800304e200f401f81230012354c02e81b51cd609447df802905e1023e0048271000634cc01f803d02460f8c02e81b50012029c0018271007e00f40918009011e094601f803d024601740da80092d0d023e0ad80270a6e01740da865904a2098c15b8e8108120bcc155826702e6450404742b780ba06d40ad8521004e124c15b8ced176220d215bc49302b615a498c412384e2000c76f803d007e0f8c138803d007e00240018281056e35846bb829904ca048c21d42b7800609c401e803f0246002435182811fde0a64131843a84e300f401f83e3007a00fc091800909264854a7c82698a3e124c15584c718ee004406c81612635048e01e8379007f000c01f8edf007a09a463682b300ba124c90a8123024e0562134c003007e3b7c01e805d0246057e1388268824713cc01fc15f007a017401f82b30246049c63680031041085e3af86ce82bf017401f812303fe00f4159815f024f124c258838f0a46505c09341ff807a0acc24984b10cee505c51c415f807a124c09184b1071e1ca401f82b300ba002433c875f105e189c3468585025f11d422d41238012000c0978d33001204bc69b8009007a00fc6368493242a0564140812f23220acc09180390b2a49740af813b0b9e043c38b8d39238234ec1328af91559048e6368493242a05640918d3b0bb234c2097c003025e3c2c097803d007e0acc249800303fe495c33b85e3042e09441778efa84a30adc74842178566124c33b8c6d096a1b5cb89931f0b9e22c40df864b04c62d3a0ffc12f007a00fc159800903fe00e419b870283ff04bc01e803f18da0acc2498009000611c4140826303fe5c4c171821701a23a020ffc5cf11622d3a097c03d007e31b42498009242a0564140812f0072057c2e787490072057c6368493242a056415981fe843f00e4159925d09264854a37942483ff098c4588595027600e492e90b3169e4e4438b8aad0d463c9c57c91c0825f00f401f8c6d092648540ac81ff007a00fc6368493242a0564159812f2e26085c71d86a301a2405210bc027250219dc2f182ef0d4a3aaa097c03d007e31b4249921502b200242e7812e82b312b4311931e825f) (q (ReplayFast.packedGroup 6 0x1ae09c806a82cb4cc4256845d09b2450c5af8339169e2fb45c58be917d61e1cbae4073891611d40008009055e0f4433a860b06e612b403981652432465434493be82cb06c43e387c303ca1c741958a85150e29a452986df0d7901ce00080090926122c0394153816a045a039c5cb055e0f4409d86750bc601ca09cc7a50f262a7a071ca950c8e28ba039d14321620cec08b406b81c62a5a000c00900020ac42499215263a01cc0a9806b23b10456020813916e501ce00480730c16000498e8493282a12b4819941702ca05aa039d10d000101c60138f1c800312b408a80090c160004019818701d2014416b807121d625041389595082a05bc08581ed00e608bcb3e956c80e700cc30580e900a20224256805105ae01cc108945682df00240288033095a0b5c3068085045e0894b3e956d002605bc57884d901fe32ca038c1150012182c0008033030e03a4038826881d32d1c0288acf010901c60d5810b001200cc02881cb044a020c8d98071098a089c07441cb8012182c0289595060a00cc0e541ab80120144aca8033095a0b5c3059415010a09bc11782252cfa07c40b781ab00264acc243866b065208d4094864883e300cc0f881d30e0255b2134c18700120004019811505c205c413496dd04ea0894379426982e20b84028800900660214043930b090e089c07c8cb2844f12b402882d705090846113866f0cda0844256805105ae00cc91e8021080648520c3c001022a061c00480510c160c14189823704521ab413484ad00a20b5c00482858a9e08d2134c0e90d8a497a073c0e7046a1da4171418780020024019818700fa072e1529194830f00041348051001200cc08a860b282a061c0b781cb03ca06ac91e847f0cde4654040848723660b344489136830f0024256805105ae061cb3e834304ea0204243946123660b342628285226e03e4a29852706da04d21a1c009068300cc8ca42cd895a014416b8033011646cc11280ff2ad909c601984132326423a134c0092562035a0f3c60b282a10ba0e6c7cb06be1f0a0d5c4ad00a20b5c91e816481fb1c743e1406b8e6a5482000c009022a182c3069415095a505c035813b030e00044a09763206605c40b790eb063207340f392b304ba5714386921906de465415e9453001a09a4135915d2d9a03f4273858e81fb04cc0b881e7190a03f45258a450f1206aa135c4eb020109a630685e31dde1a8c2c491f91fd104de18c91948267078c06d400180d600240b781330012045409b83670d5a182c11991ad000212b4a0a9417206601ac0b792b3030e1834110836f28a609a43304117822e3c72134c45308b20d642c4829d148104de000811506ce12b40049415282e40cc305806b02de4acc38681870c1a09c407ec47514a60e5c54240018012505408a860b095a505c819806b02de0d9c959870d02e218340fb8c751de603f4777817102761664a268137000211d41668a6881fb00243068eef08ea168c53e408f811e0cec08b406b895a505c0048115206609a40048187022a182c03590eb095a40cc18c836704d60d0407e8a59073628ea1a0c9f713ea0e5c505426b9dde0d0c500425d801e559a035c009206612b4a0b811504d2045412e95e5001208cc8d68367030e1834110837904d60b841de81fb03e201ac1a0921880d701ac44382b686830d043e14379801218340fb96dd0f8648641de83418d1211d41ac425d86ce00248198187095a505c08a826904ba3bbc1a083438d460ef21a0d6f913e90c66b878347036909a633596b684bb2dd413889fb071227da0afc021026704a4a1f4115822a014400483870266057cb7a837682bf00cc13a8343010904ce1bd8115826612b400490332e1e06d41a08379022a42d485c838702be05c40b7826909c20a9490c93d30632097415bc2b70f4e1e5454f425d82665c3c1bc84ad001240cc0da838702be04540b782a5287e0dbc92d834d216a09743548dbe863312b431586892c41057e09984ad001240ccb8781b50682045485c83870416057c1de86a3058747547774271947e572c525426b93f6282c1c889f4844350fc00441f7aa4a3bba0d5ca4514463cbc13591911e3904ce1bc811500120a9481d823c822b12b4004941703560454019805102660d341378083236603d49e381f7247a45720fbc115035600240198133069a020c02891b3278e0ec433a8c75226e0882099c00906fa04560d584ad022a42f41a6970f063206d208ac009022a10041bc4115801206ac2569417282a04540b7903306ee1d449e192b3047a19c490a4115801206ac08a875122620ffa08ac387035604542569417281619cc63a848b206607dc0998475002a44dc8d941f78f9607dc1e986632b0d04ce0ea813315e20f6a08ac2e102e21f6c08a96dc83570e1c0048379035600cc02883bb010907e600d84c883570de42568387001206ac1388411084e05bc21881f8808b0b0c022443180121ee42f8827989b209e2208c7b108225d14141442784e25c3c41281ab06f212b4a0b83870012082c0fd87af0f725d145cd85f108ea057c1de8425a41a29fa138c379070e09c4212816e83f309a40fc44258ea212b4a0b8009282a40cc959921525aa19c423a8409945a0b64520427183560de41c3800904e207ec200d0f307ff0a9411e427186f20e1c00487b90be20f6c13883bc8357) (ReplayFast.packedGroup 6 0x21c09381fd02f2433a08bc4ad00a20b5c0198117011202140fe81d52102049c2bd9586822f12b402882d7006607940f581d907a20f3404581270d5a433c0fe857b01ca20b2086c27505f6102c086835281c70054013866b0012182c00084ad022e038c38e812f1282452c20d412f801200cc028915b0cd6124c23f860b095a0b5c94882af282a04c40a08233025d0506256805100660214088813789da5072098c49308fe12b400480d70e4e1dcca2984e72b0e06842c7412f87a20f2426c825302d228848cd90ce822f00cc028915b08fe12b416b844d04b6045c858877328a6139cac3858f210204dc0c9956d0652102c1a94027800204bc013849f0b99009e004860b004e005438e84ad025e2504019805122b619ac23f82d7252204c420d87c102a61da40a041318002072c097410b821604c4a2b90808397103c091c123036b1a843528f18804f04bc004801525220004206840b0926009c3508122825f002400a803300a2456c335847f0c1612b416b929101c61c7409785cb0f86054c3b4876f0283136400d820128a64cdc194412f8012182c071871d0cd61f2c8a1833b0247050478e40e3800200241508014804f178c1098f02802b002400082af002a19dc09184ad0012505400082af002a40cc013812f01c60696a0b86750ebe5b92071c2af095a139cac3828301c5048e00a800900020abc17d93d3062a40cc2458027282a12b433a875f0e9e1b3c2738122802b002430684750012009c00a9033095a30140d24015801218340978027095a19ac8199417002a25040e581b503a5072e000812f081610342e94015895a505c00490330cd611fc306812f004e00540da81cb03a74cc409141cb83a61ddc2cb41b5895a505c004860d0af6139c0e5869328a60fb4181401580120004a18800900020abc17d866b002a0f442498168802b00043358009055e0bec1e883c908fe182c306812f004e5054256844d02aa07840e790b108ea0d4c26c81b50b2e46cc8678015099106d6256857b01f21a3422c8486825f002400082af025e19dc09780272066079c00441a5a42a061e2918580830b0d1c223416faa1e0692097c493030e036c0048001055e04bc819802722ee11fca0a84ad0cea1d7c3a786cf09ce561c2c781d3030a06d4194819d02dd061601384ad22ee00240009033025e0abc33a875f282a1d3c36784e7091606120e5c4ed03fd06ae86d90b50479061e0048001025e40cc0139177091611fc1579415095a19d43af874f0d9e139cac3858f04b2064c194818585f64f4c091416f967605a4500413785f608a411c84fe825f000400480272066045c8bb877328a6139c256848b24321a240974117a2ee11fc256858d09ce5cca01ec3a5287d009e08b800900020abc0139485095a40cc09b867b0e9e0edc642803d047904de00480012066045c15784ad02de06b41db813682df00240008027055e19e201ec3470079059659d8a02822f045c0048001055e009c0c24117804e002400082af022e19da0a0c6a31e5d045e0048001022e00dc9588702822f002400082af004e050408b94850c1a178c09c4141801250c400041178012000415780270cee002400082af004e52142568117242a4c7c958814082b316b42cf8f9a828300240d682af0e06050486d90f92329050606a82b727821a24b878140822f0024000860d2562002408b80a101aa11d45428a7d0f4629a208bc0d9217605a459d8a0b14061e8c4fd406b8b8222c42d48fa4804f002400082af095a009c3a7866b0eb201ac1db8c85047a5d141a3828280d7002400080270eb21afc01380010eb2172c03540e388fe4b448e884c9086e1172035c00900020abc013875f0cd61d64039849300d6036c15b807114de0b6c5224073a1b6446c11e406b8002009c2568009092640cc3ac866b08fe0abc03590f7007a08f41e195db228630a40398add05b22bb2035c001004e12b400484932e8a1d64335848b055e0dcc22382fb21aa42f403581fb0276450c6148117148a2a54bb08a5480d70024249835c807b5c3c412828320f2093c34a40278012000401e8adb001200041578675007a08e4114823305f60ba42f184ad282e122c249847f004e054c035408f8b9e023c08b80e30675054e3b4876f28a64cc401080e5098a20b2035c00100120abc23f8493091619d42f1803d05f608cc01390d721b60f3409d85cb00d5050651282d907ad01ae2f1811722860cea013c4ad282e5d14349806b0c0a173c86d8c291e3a009c0a0406b80d652343e1406b85d2436c05a806b027629841e68f1d07da0ca4a2d85351d7a35241778f708273045c039ca611d8900f60048001055e19d42f184ad0916124c819803d06325c3c0da83d107920d3c1a6813b00d6435c09c87cb03ca09e2035c7c302a500f6004903300020abc33a84ad282e122c12e807302ca25040358159081a1da4a2984752662145c01e8329021e09aa0acc5eb0b9e106c4548c8506921b1410a86c081c70a348fc815880d7059424980730012000415786750c16178c245806b0b9a103415786750c161c743e0406b81b6173cb66806b022e01c40718b5682cb124c039800900020abc1e88139a86205a2039c00900020abc12e90330cea182c245837300e61014205840f0e321afc25694172e8a0ca409c81db11be0be209cc47502c9))))) (q (q (q (ReplayFast.packedGroup 6 0x172c8a180a680e7000423990db0012020c000800301fe043486b8073055e448412f810a821b03fc00491eb01060004105867d021a0d2cb6686d10d6a06ac15790b919e656443178a7f085a2934124863b1501043607f800921b6082c00eca8514a62a1c53487230f160072039d0db00e608f4359970f0ef9042e7f786a31ddd03fe00480830f360d72041c00901d2020a077c0ef014646743cb40bb85e62a12051cbed17d61e145f4408f985e32dc6658ccd00e2333a041c0030002178c004860d01e6020c23880f9096a03741d390d716e2028c337808f0632007c05d91fe81e7408c6bb902b20620bbc7fe40bb8c1a11c407c85e301b604ccaa281b50271023e000953101ba0e9c3be86c521ae505caa4800300121834238808301f2182c2fd85e3017647fc317808f03ee00fc11983591c2235dc7fe829d2d65023e1e483cd05f604ec136808e817711c407c85e301b603fc1148239021601f405d80f32262079456040f3aa8a03cc0a386a30435042e1e6924303ba0794277871081ff0f2401f807c81f303545428a830f3203c62b590268107002404180e989260ac433c40838012182cb6690db0002437430684710bc6000c04182af0cde05f4059c0d5150a29a4059807c8107002430596cd21b6000430685e3000654c41d390d701060f2403e40bb81fe13da041d0db2d9a00fa03eceef1bea3fb47798fe500e300b4a814001801200040388c45095a188c346872b21ea505c300941500fa0c6c3b682450cbe4c3c3738c7b1d921b3a03ec4ad0c4643d434694170c0245bca0a93c10c565b6c3d895a304a209dc12284eb2ea501c60008009002b0a94935400180120054019923d000101ae0f181ef0ac10166247844e800312b400a805105ae0024000848f282a47bc90a80278a3e1474a29844e802b0024000848f00b200240008015004e10641579482804f40cc000848f0012009c02cd2950eae0c02013c009000201c403580090f5201640134071802a000400494150d2e1d84156860b01b606bc382870702122e24672401580120054035c2a525de000202cc32100b1005600482a50012182c0009415002a0c8418b81ae802b0054004860b00021ea4a0a80590ef259ac00040598d764784a1f40278c1650540d74015801200041e7860b0c1a50542568475180a1a12000c009095a000400a8027023603e40358059030a01c202cc0090236174c01982af2aa212b402882d7282a01643bb810b00fa1b3c273946c80fb0abc17f875f07920fbc2a540598012046c2e9805904ea00cc1579551153212b402882d7282a0ca433a875f0e9e02ec3674059801200cc1579551153212b402882d7282a111c11e92d105fe01f402c80850222428c2768715026d0166256805105ae035cab181a106520164276917080fb0abcaa8849302a24c72035c0090002009c08d80f900d6173c00a812301e20c7c074807d152a043404194bd09e212f4097410d80120004013811b01f201ac2e7801501e203a453e807d80120abc040807d00a2002433b836b09264cca074c0f1061e0c7c07c801500a2002401980e902220212074c009000203c4013830f063e048c08d80f9002a4a4408684d901d104360048033061e0c7c028810d0222022a086c31f00a212b422884f109864854249934701ad03c60048001004e005401982af2aa212b402882d725225054078956d2aae19d43af874f0d9e0394a24866081e300240008027023603e403585cf002a00cc1579551153212b402882d7282a111c11e92d106520bfc0868c63010a03c433a83c302860592086c00900020abc00a8027153212b402882d7006655442238329021a03d48b8410d801200549488027000200cc157955109b22a64256805105ae111c1948123023603e42e78711004e002400082af002a00ccaa884ad282a13ac0d240f9801200540198001055e009caa88a99023612b402882d72522505407c84d903560434096812721020ca40c9805901ca0692093c4ad0eee066408586cf09ce5842085c74f06c60c0a07cc009000200540138033055e554454c811b095a014416b810b01f21014840956d0b96049c028803304460ed407f870108ba02040f9412f952a27a42848a8881f3002400080270236172c07c412d85fe1d7c37d40f9801250540008015095a014416b8027021603e401982af2aa2055409682ff04464acc20b8361031a04d2096c15500660abcaa8824307a20f1c00d875f06c2050c0c4956c81f3048c0858009002a00cc25680512522049c111802101f2117404184d90e21049e00480150066009c10f4123802a00240198001004e046c08bd0db043d042e004801500660004013916080e3250420d406b80e201ac0ac96331f3902960528e871f1a05d47aa40a5814a396c0bb8e4e81d3173c071c1110e2102ee0728ac8804f00040138009055e521409140278012182c256801500a20b5c019800108fe19ac8ad802701c6042cb6f85d30eda5d1405d871d039a250409682cd04060ff205dc027002a038c004800108fe19ac019805122b6042c2e9876d0c160abc189830f05f610340e680e906a20b3409380bb02dd042e30584ad00a20b5c01982af282a1134858810d022e250408581ef03b6021c0428127090e55b43b985ec822f12b402882d70066045c119848707920f440f081cf03ca) (ReplayFast.packedGroup 6 0x1343ab875901161bfc335866d20463a4c8158fef1f2e0fec3ff82d3059e2c9a045d31d217619ac336807d892e0362022c0092562000404581bf001208cc026833d00062d6c00e866d0c1a178c3a387590eae023c03e8acf00a601cc3b787c90d1e0fb402280df03ca035a029c60d01aa014a045c00100121834236800300022d6c00e8739009a1d5c004860d067a178c3ac807d011606b4336801f0147000c0008b5b003a01340048759035a19b48d691948117408c8188ffd1c2240ac289802d0b3a053c438401f803e0c44045408d86322fba029c4710bc603cc02981bf0885022e10092e680b332dc6578059185d01ce0539452809b000c000804d01e1016614e87d080a72a0c31e8a80803b0004004801d096202340048053089e0024180805380120ddc245800900a6022c00e800100b219bc38387770ee6514c0538341014e00cc11486f708da01ca029c00900a6113c02980bb0039014e029800108e6022c38f801d0962000c18c8bef0145014e249800108e6022c38f800300a603c406d8a850f322a0a029c0b50012007400080590ee61c1ca2984b101160c643bb847f08e61c7c00180530622007c0514053832e12c49e8805303de582416240bb801217ec305842e816b0024000808b003a000c2fd860d0c1611c4b6680b501f1022e00e84b100020024045808d8eda0e9c1bb408b80120ddc00480010c1a11b400492b10012182c2fd808b003a12c40009417074e03743b99453016a029c04640b5892610ba046c0b5003a12c400080dd282e002404580d7054a023205ac009003a12c4a0b8001074e1dcca2980dd011602d413a826f2ada5a54905908109d2039408040b5800600040458009003a12c4a0b8187016a19bc1c740b58962505c1d3877328a6061c06e8341011a436c05a8311003e3c3a05ac0332416503c35681eb03a213142c740b384ce3e52051c04d2071022e00492b100020024086808b0012000400e84b10006028c3cd8675045a08acb8780f9048244d2051c08b00120004001822f21f219e424980f881170024045879b00e1022e004860b0bf60074045866f085d022e33c849301aa1022041c31d07d60f9c400401d80120a9400e407181aa29a416e8a2c803b007400080090cea19e4a98941701ba020c051807100b21da4a2980a70c1643ac1a040718012007433a86792a62505c00080dd00b21da4a298083014e5d0c038846d011501c60518009003a19d433c9531282e000406e80590ed2514c04180a70926178cba18b3f000601c41a091ad0f9611b4019808d003e07ac188940e8147002400e86750cf254c4a0b800101ba01643b494530106029c0514071a0463844815903100e23ff2053c03304ea089426b956c811700240418033003a54c4a0b8675000219e406e8493167e023406b804b01160734004860b168d02360198089011a482a051c009010600cc00e9531282e19d4000867900b21da4a2980dd232a08a417d920b0042039419482bd2431020e000801d0cea19e402c85e32a620024ba18b3f000611c407980830f6a0c6405340838106000400e86750bc62cfc004974308e219e424980a30466020c0018001003a19d42f18b3f00125d0c07984710cf2016424980a70cea178c0049743235a028e000800900064ac405940838006000400e86750bc62cfc004974301e611c433c8059092654c404187b50632103c06d844281070024ba1800108e219e4249808301b629a416d8a408107000c000801d0cea178c59f80092e8603cc33c8493014608cc04140a78d160d62051c01d0012000c00086750bc62cfcba180f308e219e402c87690926028c00482fb0cea54c4a0b945324321a242aa80d5017203b416240a38012000c00086750bc62cfcba180f30cf2124c041c3d10276055495880831c1e341c6cd8dc7022a37f2041d1f91df5007600482a50039013635086a52045007600e848f0cf1007600480e900124ac4026801d0012028c35f80090066020c1c6821e8107000c000800900663c4c04181088147002435f80030012000400e804d01ae3c4c01980a303de4b04040821f21b603fa051c01d001200cc02680830b96450c1784083822e0022026c0090d7e000c000804d0012183485880f108da02ea026c0090d7e0132039c033281e022c19f91ce809b0004004860d08da00040048003216201cc196804c80e7183414b82af045e03c405380b519e6007a026c0d700120004858860d0bc6000c026823300e607bc8a180a31e2501ce039807d01e22dd407781e5066d01ce1e881e501de3c4a026c0030002178c004860d01ae023c00e90b10c1617ec01980730106078c0eb81ef03d20cfc1cf83c50116503cae2804d04ae101416580f1028e37342d480a28107000485880031e26172c0774073806608ec00b808b03d207741e8808280b311ec1d3401d801201cc000921108e2042c00e80588217123c0008009000642ec156931d0562058488980d90dae0a8c2a387050e0e03bc66c401d8012182c2fd800100e64844238848f0416000c95880d5003a1c1c86b91fb071e54c434380f9055e47c411b8a812d9a10b431f825f1fdd007606a810b21b65b3400e4073800201cc004810d8be211c2039c07321ae088207fd143014501ce07f80730002000c085c0bb01e1029e708902b20623ff48558fee8107)) (q (ReplayFast.packedGroup 6 0x5a3c00e4087893200b400580cf2b624f7414d8f0b01d23b8a038c071001e00043ea8001010e02d4053869d20bd035614e8eec816b1274af640a78b9206ea043c4990b4656c425d829710b658dc3b087570d5101c6007800100e23c040168087093602269ee8f1e810f4144a718ea880e3003c00080710fa901d634e86a3203101c60078499005a01c4ad893dd053a0a6c7928ef1010e3b8a038c02d001e126400093dd00e9003e00780711dfa3c740448601252902262e4848f0eae53cc5848001016a19cc77785e3053a1f7c8ac84cb0236156a038cf171dfa045478e8071019e062c8318f091e2a139401684cf0b36588c4328eef0206029a043c7590b25003e78b8115001e3bf404380f9019e035477787df053a03c2043c52102ae33b407c400f9dfa045400f800f00e3043478a400f8096033c0c5906308da003c0198087011209bc78c80711e11003eb478483019e012c0c580c127de003c8a4813b02aa3bbc14e821d1e31045678e810b022a38fc2e487571612045c09381232009049e15c85c9091e1d5ca798b090246308c7a997310276058c1ab9298824717243ab8b09252a1cec387811b98ce507a08bc5c9091e1d5ca798001208a40246708f652e6204ec4144115a9a60454802903d0e4a3f5208acefd1e2a133c2cd8ee10a260a6c88893ff0bc6053c3a58eee821700040858f1a821b133c2cd8e611d75042e34c8f1882131a8c830410184f63bfa004c009258103fe04f881705bd03e60008b1c81e71a6482540f1a89e235a03cc0ed00f102e63848460816b058c2e4875b081e02d43e38307017103be9038db481db1f2c1f587c081d3064483140e78db61cfa072c3110591037e0058db281bb014426084bd0ee2008206ac5c902c6103c05a85d5244207ea05dc47b295902e694183ca816b17243ad8b0c81572c94bb140a7881e573a043c04b019e021a051c03108d2032c17640959dee5622026c48b24360134b48408f8c1219ca00ec01d1b7902362a3864e81170aac041c15b0a42123c53280ab2282036459b80bd0dc901ceadc90e923490196aa38cd6807b033403240278d361a9400fc0011e35007679181451d850056247802680134864a6a96aa800711ec3394001865a007400494390006000400f8b5b2362180400a803d040650fc1b88073054a4864a6997210e5e505ca2480d501061ec43a887bb0d1a1b3c045827720f2194c209818928b607240ef8243281a12f43a0408b854a43ac11e4083873e461c11e407dacee108a032cc1d00c901ce23d92a280e319f4318406d840a478202cd68108bd014e232843e809b10e464d40458b5e5a0a00fc0090be2002400e94d3003a01142589417003e00248d88601000600045ad804d0bd21db423780530cca1f0c17182770a46080c152961d0bea06742748596809b007402284b1003e0024a1c80d500060004300806d00b201cc0268071243101ce3468651056d01b600f8009003a1804036804d2b464862036c01f00120074a1c80d50006000402982b700b3409c7098e95200235e435491a8808b002400e86010c3600540228053003e002400e943901aa0164001800116b60074004827724321804152927b282e17d4101961d00da01c6344846f0cb901b600e80090c0249eca24868d0f92194c2e684d928b607843a0405980a6002400e8601000211bc332404580060004004801d2872014c06a8044802b002400a801c80a7007c026c009054a002400e860124d619dc93d848f11ea1a343288eb70479007e004801d287203540018001236218045ad82af0b261a5c08d944924f6505c0d2801f009a0074000846f00122b840018b5b09b2014c1228777056e3c4a029c0e5267d0136987909104ee08f200fc01d00121804001800102361a5ca1c80d5003e011602286bf056d0116813902f1c263a5480080951af1007e00e80090b26180408d82af24f60f84328801d001218041578593047a0eaca1f401d801217c40048003000201345ad801d0eae1d6402284570f7a01c4236801f286e01b406a842514fa408c2d7902a803f000c000807108da01345ad801d008a115c3a387590eae1ce4004866d035a0cf4041805300b2007c8118ffd205640c426782ea80e30134001800116b6007402287b10eb2002425a889d282e0e9c346825500e200ccad99725082501c6000804d00062d6c00e80450f6212d41d3845708e20234787406d81160e0a02cc5e316b60d1c03984130dfe0162029c66b0cda01f402940458012000c0008b5b003a01343ac804500da01c4045c03304060a9490c961d24f60b0400994172ad901c600492b1000600045ad801d009a01b40388009008a50dcb2880d508e229a421290231ffa3a4c7088d7705b646a2038d70f104a1eb41a7913520f2093c347406d801201141be800100120114a1b92b108e601c2022c00300022d6c00e804d0eb21d5c004866d0cd6011485d931d011606fc051808f016a01f437f806d014e121a05ad31d217612d40668691014e02e4243408f811e334a053c5fb01ce05aa03ed31d00fa42ea051cacf01170114000804d067a000c5ad801d0cd600240d6866d0c1a178c3ac8757011612d4aa083a708e203cc47a801e81170024000804d00062d6c00e81ad0cda18343ac80a3011611b400f408f8d46332a045c009008a000c0008b5b003a) (q (ReplayFast.packedGroup 6 0x1d7c06a83ed26c24c5416440e9855212ac02a84650bfe122c96a8c052bc201c433d8523042d01560038db1000e0aa4352869d203a07142f186011f8e098c14d8054818b0004062805d000e03a407c85ff252a1a7407d40f98d3a3a2a074d547095e193ca0f95e125590316074805d018a119459885ff2b120034af080b901f21a741ce80d51b4903e62328b31001a02e4ac484cb0d3a03e406a839c81f339fc75183c11d510356378848b095e455c96a865b097a4acc29640c5800e36c401280d52896449434e80c50f5503a602e9529000e03a406d80f909564b54232852702d903e634e87ab1c0e4ecc7c840e98956001c08b8527031e4b5426c9179233603e4152943f0c0217dc90c836f0d9e0bf407483f10b2e13b48f38e3a822f03e4300837081f3001c34e81170d9a381c07c93ce822f12ac96a9589073a148c77b40f98b5e1eaa05dc15b0a42523c9b5406ba34a05d4035409baa8e0acc24984ab0cae000488686e50576148c87e805ba4fe2e5a02cc2ab00b1001e34e800701f1016600b805b05264c94147400781be001ca73809b00b21a740038029022e04bc06c80bb0866178c24782ab0942532c041961c8177000442194ab10ba02eca548ea8825f016404d869d000e058498e80010d4a3cc402e80010b924a5430385e301ba55a491b4117a9ea001a02cc00700b20f8c04dc69d022d016602c84af2a8e001c02e842b019a0aac093864f0106131ca0f801100ae12bc00084750135016600384af00b204b6a1f92190c9e0fb495f405980b21a740008dfb000e37bc13182992712178c24780010d4a19cc3ab8e30824f0aac977411780b2045a091c0011e45046ea62939f1f5d033625780cd024d016602c80df8016000434e8f1080b3000402c869d01be048c72340df805245ec3f090830fca43bc07f869d01bd03ee3528eb080b304b434e84af2a8e001c35c829d052e000435186a500b2126407d811b10b6594c3544059a0b60164779412dad66178c34e80070d72000435292952b62417a091c029093a048616782d90d56467a07fc3ad0d8d001e34e800102463c8a002c29d243a1f8483f87e91022098c95e80ff000e001410c8375024104a60669713095e049e36a906282475304000952882371d5c0dd859909762f4c8934117800236f208ac4ab021b124c32b910d09be1b9203ec07d2175042e01c94750556031c327925d221e131a073c4ab018e039a05cc70b017103c615480f081cf0aac07341038076486430682a504065bac11f40f9800234f2079d28304bd03c6b4e92d481d31d4433a40e78072497424684ab25aa195c29184c7002e082416b86ce81bf000472340bb80023992055cca10a4e112200dd681055217141b282930036081c10482c929e20c8418783f30ef6571423f875f2bf619ea053c04b0afa02ac042406f829a1684053404fa63a00cc037816a8033124c018931b0556443433c87510c220064a8483ed270a0b24094804f0751029e0bf83bf28f50226233805122ca578c40680ba80e312ac32b406ba10a4b5a007c027001d007e0179139099e4e2a007d2a1003e003c000806b00e24c345a540719b7e000404484ab0d064c0c038869d1d6101c634e90592b8e4072035c00100e201ac00f800100e2002c98680a6819f002c7884071803e0004286800f003e017406780710002037a038c05109560b5c2e3807081bf01d498180df01bb1a7406e40dfad2e1a7401686a329c6415206ec6a31d59033e00f80df003e002c000800f260638f424e869d00163ffc01693dd2d2e40b2053c69d0d4640da00fd2a1003d026e22e9463074501c623487c501e2518200fcdb5001e007c09d80710a3633b478e4071803e003c16195cd0ada3c5200fc001001e4c0c038912d1dde0a7400f904d01ce00048268e9d057253d4053401f80024c0c04d80e9003d026e981912d29ea033a038c001001e4c0c04d837300e23a7482690412b9a3d9c06e900b01cf4c3407940dd8a2a12a49ed87cf0fc21f9c333908320fe42a484e92d7000a060c939835b099e20cc885853f116e039a038c00f260601c404d8f151dfa1d6406e8c592215026e0079303013601c6043801fa61a01c400f409b81363bba078c4ed09ce1884078409b853a026a078c62522ba0a9c1ee40dd899e3bf2067ceef053a000478d8f091c7e0f5477e40a7a016409c70e83931d39003e950800e80d701340358086801f003c05380dd019d03a6035804c81bb4c3400080dd009a01ac5a540dd80164c3405a40cf814e003c005930d010e02d63518f0e80d71774245930d0b921d5c676806b03ba22ccad340a7801e4c3408540719e3201c47844087891600d49868467295a486c30480dd09b501c684f8e3e803b0c8c3f9400f801e0074000850c803b36d4007c001001e0174038801d016a002c043869d1ffd021e007800100ba01c400e80b510fe021c053808980163c4a043c02d00ba02d400080890016000402e80b510fe021c2d1902f099e44aa05ac04b019e11a4aa382728113002c43f93dd2051021e01684990b464f74ad884bb052e0a7414d885b10821bb42f1927b038a0654b478370803b003c0008075001e01c406780af0002017c00e887f09361264074905b25f214e200ec001003a003c0538b4a803b01c4007800100ea00b4043808908ee125424d953f0852) (ReplayFast.packedGroup 6 0x284057867d00a501760078157036202ec02e40b182aa02c20abc0af0362011400781570243048400c4053854a50fc90c8203264e0fb40294157836202bc022809702ad048601682b9095204845a24157817603e2053c3b9014d006ea18801a80ab123c02a411b8a523ca202ec05d25fa046a05dc5f100c502c6007801880c70034005800f00e20064aba92308053003c0064023808a002c0589687016200a425481b1028203649b580bb004605cc03180188283041400c40b1806251d409896bd07f60ae40a080d1055602c459f85bf01cd00a625480f900320344082802902ad056684f80a482af05d4031404180823cd4918404580220034022800b00ae058400c931d02ab3cec0384005800a15120a9c005058505460028532808f00140234147800a15fa0a1c0052a59050600291ca827f001479b4139800a554a09bc0052a9d04d60029048826700146404131800a3bba097c0051c3504a60028fa0824f00146464123800a324208dc0051a11045e0028dd6822b001478c410d800a40f2085c005208d04260028f9c820700146b440ff800a3fda07dc0051f1103e60028efc81eb001465d40f1800a31a2077c0051e2d03a60028f1a81cf001478e40e5800a3192070c0052089037e002904c81bb00147b140d5800a3e8a069c0051ea503460028eba819f00147a340cd800a31fa063c0051ec103160029042817300147cf40b5800a412a056c005204902960028f08814700147e5409b800a408a044c0051c15020e002902680f700146a54075800a3f02038c0051dc101960028de880bb00146ff4059800a386202bc0051c7d011600280ee8033001469a4011800a3c52006c0051d9d002e6da800580ea01640168057000a1a74000807b008a001434e8122800b1a74008800d000a11a400c86cb0c4212bc000800b00ca0174028c64f283e4ab2006c00d00ea002c34e801100020014038886729a60142038c6b90031003603a8005001e1a74000800d0ff23e4403886a51f6d01d634e80190002001400880df014636f202cc69d00b1006634e80011c8e001400c94d30021016600080588033006402b80ad0032015c24e807510ea020a03ac49d00ae002c34e801900a200040068fc70f564c4c2de87e10fce420c40494f5202e05fca1582d529ce55547f54051800200347e888751ffd006604d80510d3a015c00080df0032388ca76885910c6202c0524019800a006423480570d3a01442de80270362000403a8e310ba200c4a3a839480eb01d434e8089005e123c02b85bd093a1d5c05a8c83299502d603a869d00a20224017805700021c4c71440198d3a003401380af0002001405c801902110146028809b80ea1274ab980838d3a0222028c69d00ba0004002808301be014425582d729ea043471140838d3a0004210800b29ea02d203ac69d00020034703869d001a0004041901100ae01d4062901702fe16ac00280310362127408d966f0135020e02b80010d3a0034057807501060316006800100163ffc663805d022902b60a588ab00ae1a7424e8001001a595c7e340a5800a00c4052800120a205fc98d813b046246bc7b685011fe5029600085b70b56414204dc8631eb2202c28094591fd502260008ee8810716f4002803128ea06c400682ab01062cfc05281a70fe901c600095b12d2e3eba02bc05700020cca02dc493263633440b540599e0a0036000869d001a033a02ac7570b92156a00ed2eb061213545f9400d800a4c3402a848908ce1774a56921b2522134c2fc800f00b60034ad3906b2bc60074044400d88ce00d402c800d278e03d4188862d0111003600695e280b7122465a4059a8c64e4c3b840558d3a015202bc00f0009015606780870009003693f83110de5001606f800500021a7469e4007967605a44eb4005800a0174006800680a703949734007800e0046000869d0971001e00390bb263a07d440d4007800e0044000946b05562cfc0694011800e51ac00880010d3a1eac7458fc701a2405a008c00100b212ac16b810c801b0014155800100ba551c25782bb0dca0034093810b283e016a006c0052a8e01f409484af0dca0aac15d80570926000402e800d2ad20a0400880c70072497402986c30b9a45543168b2b08c6130c278852d06261c8432d87350e621c745b58b3d16da0cbc5b4838507be43343698c5a80a712bcaa380f101cd0046029800d801a001ca3584af0dca551c24982ab00021a9434e87ab221a19e480e90170bfa17cc3ac859d298a4acc0668feb10c63d6409f8f90801b51ac24982ab00e2334455f809b24be00440b580ac800b00340028001015e014c08180b900821a8c95e8ee6800b0004006805d00aa001405cc69d0d4638b2002c00101ba551c25792d5000a147c28e935d0741001625792d5000a0aa400086a52a921d645a54005895e4b5428895470916000434e86a32d6e41547fa8ee728e2053c3f1885b000a531482d4005804a122c00095a519a20ad40028f7280ab0034029c007075d0036003805500ba03142328b31001a02e42ff95e12b1217c406a805300021a7471180e11bdd014e0298ae509aa4b54367874d0005035659885ff0046122c33b829722f61f843f2908321de03fa062c0010fa9015600080c500ba0aa4074805508ca2cc42ff95890916003400895e1090a19ec05c828f0526)))) (q (q (ReplayFast.packedGroup 6 0x3c02b85d0803b00d4244844108d606d40278131006a12245f980252cca003c030804900b606a429092870eae17e4304801d0ac6049401f92d5017a029c12f403faa6200fc472868480b712240cf851b0b86157423e8166809301846158049091252b401a844108d6026c00086990159012624494ad09ea01840278035088211ac00780492bfa0fec0984049806a1224220846b001e57f409880350912110423594ad17e60094b32800f0092000494387570bf21824168806b11ca1efc20987b7068e47ec02d806d09ca019a036cc010c7a18fc5b2405b80b6046c9b2406b826201ac2728bc500da1ecc5678bcb168619fc31f813480db2f243e19283175a018c1c09465173d01ae06280678d320382031cbc7157614245de4049804a003c03380630b4e031402486e90e3a0c4486c8bc10c2a55c407040498e2201fc0244067a326104c1a5871080c72efc5e184fb09fa2f3ca488abc80c3013c24494ad001e10640a380d50106015c27a85d10216169c2a840578d720092027c04f00ae122400780e70eb6537cabf81a880af122401a844108d606d2027c489004a1e3c0274053801a002c09e80d0809f00d4244844108d62fcca5680252cca012c27a804f00a61c4403f80c309061d842ad405389121c14b9786e90eb6156c58783a923f5013e244800f29ca1742026c081001e013402780531646142458f4053866a0f640db881301d6049c09180b3017220e4185824704c2185c86c8b62809f020403f82dd15550136040807f001e0134027805305ba2aa2029c503036e2c82027c0b309ca0422026c4fd09f60b74557404994d629cc27d8a6c808b0114545850313c9011627e84fb13d9010685182870de500be2489674800f06c404b802f000e04fc98987e510860102003c00701a1010e02484cd09a21792020c009000200149318484800f000400384a500cd00f6004803980020012012c00900ad008e0a48324803700240024011a6ba1dac0de40078b4e05dc9ed87e10fce1fdc404857326862292002c0570022008c01e8025000a01040054005800a00342d9803d0282043cb4082a9003612cc96a85270a46001c01c925d09b64c1cb9e85ff26f2551c239400781b6001a00dc6eb0b9a006c02185ff02a20a045564043855216540d9918d057e122c33d874f260e47f403686e5017e0a4200dc0db00350016012800d000a00f2020c2b301250016021800509b216cc08781411596174ca728493001500960748041009a0092020c025001a00f402085150b660aa402280ab2c26034a022c51109b217340a18449000a2a22020c14b280603e2012c00d0296025c087814101b6013c012801b00a605a2012c5b30296584c0818025020a4ebc3f287e721de202441381c12b3e03fa01ec03d0082010e79f800a80830034098814d0282010408783fb0b6601840a0813107f605342d981c7100e43bc022804300fa17c407a404380860b940a8828108e62a9a021c04302050116022801880c30aacb3b8131095e551c372805d0a4e17345528abd156a429409584190ea22ae41c28ad480bb0aac0b58737098d010606d804080b7031406e811d0135010e03a80ff04c6010c0304045841a46ec915403d8262025c0b88137007a013c02280e9014a4d1407c804da61a0132022d6230089013e06d810f13ae011e0a0800c807b04c409b829d013a1f9c8548809012e05c401e808709b200342d9945901f205cc002940326ae461457585112bae034201ec29d013a1f9c404803d041a0032022c12901f64c3434c80b8807b025c03d80db0b66418c0b9884680470044011803d2e26002a01ec0e9004601143759431007a0342022c023001e0064022872d01a10116027804716721f948778071008a12bc15492d5009a17fcac4951b097e0252027c04f007b051401e404f8e5a034c08980ce8047008c1d9800b002204c42f8814f007b22ac07c402381d2008c01e800a8047008c0388011001e013c00c40538966083a027c13115ce1f948778045a5160292011c071095e011496a8023009b1a6408a40238916008cac44045812e04c40a980f9053e00141924041826205c41fd89fb0fb6275a01dd3f1037100260008008806f14841c74023897e3bdc04784da803f026c13280a2803717344f485a70b660432004c0e900a6002404b8023003e0042004c009001601ac068801f0016002401b867d015e006c00881310272123c14e93db07aa1f84052908319a251ec0774023803e02bc011401f803e00242d984cf0082034200fc045001210ac29784d9099e00dc057803b0b7604c403780ef008a02bc01b8009099e10ac29784d9007600c433e804f00b601c400f80a4808b00242d984cf008200dc057842b0a5e1364267867d001603440a5801b02e2035c4ff403b81b2043c0a089e4801303e40048039012e00dc0578745261a0114057803b010d002600480370cfa02bc06b805d00320134022405da61a0062022c159022901060ba955b26b64b5a004c041001200dc25480af05724bf402e804480830104004403b8a5e008a004c0f9015e19f40aa803b0c1a002202ec7f91689014e006803780a600dc007812080a706c401b809700c602ec0ab852f095249840298025233e1fbc3f18099012e02bc33e8101003614d2029c1b1006e025c05d800f020500de058805d006e) (q (ReplayFast.packedGroup 5 0x1e01e81b1003200940028007005e00c406584910ab202a4053847d06e6082c0028ba9004a06c4004825e801f169c07740098096002414496ce801303dc1458020800f009435c848f0002009414c80050996002c07480ef029200ac04f87e10fce212c4048c4301a200dc25780a525f60454986832501f100160008009000a003c00680350016001c01a801f004a003c0258167002201c4019820302bd0046012800f000e04ec00880f927b61f9c404841f00ae03bc04880e90fc2092c4258035003e123c0b38037095e029407880e502620fec2d38847038e47e44529151030205ec0838042803f001c008801f003603e4014802502ba034415486b901de01cc59f80e6803f00d40054007806a002c0048005004a007c0038131053a00b40078139013e1f9c404848f0d72003407480ef00721d5c34d80e6807356ac2af80370b3255ac0684007802203e400480050076003c2478761007209342b180c7019a3acc099851f0a3a1214a298006807700d4007811900a6007c01f803b29ce0e2a01dc00d00761f843f3907f101242a407782a9023e05dc2d094c306aa02dc0e1403f8012001401cc51b2a31001e00380ce806b3cfc012401f802203e2009cb53004900460048039006a12245f994ad088211ac008801306260094007831f083600d4b97832321b2007c17a800f0efe174461480b50d32037a00fc02509125994ab8832706460c4c0d0817c8027009401a8489088211ac79f800f17e600449438313064609fc3ab83272cca17e430491fb0ac6007c38e831f007e04c420981670336004caac96cf051601fcafe83fb00820a6414e806480832e145bf8509156100fe24494e4803f0c9cb3285f90c1247ec3ab831f062600d432780bf24660104a98401d891200fa008c48917e60094b32801d0642004400f803f8eae509a00fc03509121104235972f004a0044a56804b003a007c27a830f001e038a008c0250096007400f800f0022174200fc4b303464b72008c489002200d4220846b17e60074187840700921224a5685c309ea004400e84070f0600941b9830f063a00d4220846b17e6003c02592870c1209fc38e8111010a013420e8063003e13940774011803a1224a568025001e00fc2e184f5009e016c1fc875709120c84b328bf30bf218248fd8563061e00d4220846b0e3a1f0c00883f506d25b3c065816680b70c3c01a8489088211ac5f9803f004a012c02782c70c121c7419096650bf247ec18e928704fe1d5ca5690d900b60f9c1f287b701922c649ae81f90529016e2e1806b003e1072027c03f091200d4220846b17e60c3c1f4804987ee1d5c30480fc807f) (ReplayFast.packedGroup 4 0x4e00988e505ee40cc00f841307ca0fa414a80170055000e01a8131000a000401b80030b92170c01c8029006200b44f5803b027200644eb89e10aa6006c17b8045004613d44f3403b825e045c33f83fb00421edc4f84039806600a6003800c80370234001c7570002123c07687c10006015c00d40038eae000424780290906000c03c855b073a1bd48f940378c964a5401ac02701cd008600381b100620082019c05f01b500c602f810e805f017c1414009891e0022009c34b002500b602f8046804b5574012402b81820092014c4b30049008e2578024804304144f0401fa3ce009200dc2e70f01006616d82dd00d230da009c311068e0cc2008c025000212cc341801a8013504414b8c4b0fca210c1a28672800b004400480251e7e0aac15d8019002606c4002800906e6009424984b30d0601741c7400580e20fec00281b106e6098c14c80d101de05dc00f8b2716265a8c8f1827c803f5c5c17b96d5161500660048373004a124c1cc90ba80270aac0128001001a14c400d4011807a00948c7808a801300f4a738130800f0004002813129ce006a002c019000e00f40388009000a17c407c400980260a74005400580020fec00980050996009402583730362008c097812d287e534c90c82a5095e0fb402c80bf2b5e022413886151705))) (q (ReplayFast.packedGroup 3 0xd2000c017091e000403b80050016005c00480f88003009c08a8017091e005407386730ace000400c8439087a0094a2f9497014a4c2407440199612123c2ad9533003a147c304830d0e3a01e200ac0270ace005c24780e7003200543059294802b00042478015003621b403c401b8d8a147c1bf40159612000424787cb0f8e1c74186830f002a1e048f9855a80330004339951300f21ba438e830f06964a3a00bc7570069004e127802e8007000401a875700ae000c2e480790d8a1acc28f8055073a1372001c0050072015c01a87570002000c24786730c0217cc975801711ca40cc009802300a1005e09880f30f85) (q (ReplayFast.packedGroup 2 0x1c019805700121e0c0058105006227bc00687bf0f6e000c4f689f10da61c8c39e88b5115e228c45d8c4f2266276c4ef8347002500360d88007006204140028033001e27a2005c001036204c41fd8005000e00cc0104009800206c409883fb000a001c019841900410006000801101dd0006000800d0b92) (ReplayFast.packedGroup 0 0x1e94e70a5e005c00081b1000a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok34538 : (runProg 6 (evenMask 217) (s34538,get4 s34538 0) p34538).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012556.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H3_R1_H3_R1_H1_R1_H2_R1_H3_R1.H2 := by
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
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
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
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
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
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z324 := (m.lowC 6 0 [7, 4, 14, 22, 38] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z381 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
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
  have Z583 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z584 := (m.upC 11 0 [15, 27, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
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
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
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
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z731 := (m.upC 14 0 [15, 10, 46] (by decide))
  have Z732 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z733 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z734 := (m.upC 14 0 [15, 30, 46] (by decide))
  have Z738 := (m.upC 14 0 [12, 6, 30] (by decide))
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
  have Z763 := (m.upC 14 1 [12, 10, 46] (by decide))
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
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z799 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z801 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z802 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z803 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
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
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z830 := (m.sepC 16 (by decide))
  have Z833 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z859 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z862 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z868 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z887 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z892 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z911 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z913 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z916 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z918 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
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
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z973 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z977 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z996 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1003 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1069 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1073 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1089 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1092 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1106 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1109 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1112 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1126 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1129 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1130 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1141 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1188 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1189 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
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
  have Z1258 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1269 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1270 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1284 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1295 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1296 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1325 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1331 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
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
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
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
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1457 := (m.upC 28 0 [29, 12, 60] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1477 := (m.upC 28 1 [29, 30, 60] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1483 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1489 := (m.upC 28 1 [30, 12, 60] (by decide))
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
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1626 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1636 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1890 := (m.upC 36 1 [37, 32] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1894 := (m.upC 36 1 [38, 32] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1898 := (m.upC 36 1 [32, 44] (by decide))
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
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2131 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2175 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2209 := (m.upC 42 1 [40, 46, 10] (by decide))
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
  have Z2249 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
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
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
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
  have Z2403 := (m.lowC 46 0 [47, 44, 42, 38, 62] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2417 := (m.upC 46 1 [47, 38, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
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
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2561 := (m.upC 49 0 [57, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2564 := (m.lowC 49 0 [48, 51, 53, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2578 := (m.upC 49 1 [51, 53, 57] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2581 := (m.upC 49 1 [51, 57, 33] (by decide))
  have Z2582 := (m.upC 49 1 [51, 57, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2584 := (m.upC 49 1 [53, 57, 33] (by decide))
  have Z2585 := (m.upC 49 1 [53, 57, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2587 := (m.upC 49 1 [57, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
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
  have Z2714 := (m.upC 52 0 [54, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2854 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2868 := (m.upC 55 0 [54, 63, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2876 := (m.upC 55 0 [51, 63, 39] (by decide))
  have Z2877 := (m.upC 55 0 [51, 63, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2879 := (m.upC 55 0 [63, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2915 := (m.upC 56 0 [57, 60] (by decide))
  have Z2916 := (m.upC 56 0 [57, 48] (by decide))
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
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3174 := (m.upC 61 0 [63, 45, 29] (by decide))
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
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3196 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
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
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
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
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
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
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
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
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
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
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3988 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3992 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3996 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z4000 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z4004 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4016 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4020 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4024 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4028 := (m.poolC true [7, 49] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 50] [32] 0 1 (by decide))
  have Z4040 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4060 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4064 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4088 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4096 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 50] [32] 0 1 (by decide))
  have Z4112 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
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
  have Z4168 := (m.poolC true [13, 49] [32] 0 1 (by decide))
  have Z4172 := (m.poolC true [13, 50] [32] 0 1 (by decide))
  have Z4180 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4204 := (m.poolC true [14, 25] [32] 0 1 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4220 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [14, 42] [32] 0 1 (by decide))
  have Z4228 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4264 := (m.poolC true [19, 25] [32] 0 1 (by decide))
  have Z4268 := (m.poolC true [19, 28] [32] 0 1 (by decide))
  have Z4272 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4284 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4288 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4292 := (m.poolC true [19, 49] [32] 0 1 (by decide))
  have Z4296 := (m.poolC true [19, 50] [32] 0 1 (by decide))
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
  have Z4344 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4348 := (m.poolC true [21, 49] [32] 0 1 (by decide))
  have Z4360 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4372 := (m.poolC true [22, 25] [32] 0 1 (by decide))
  have Z4380 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4388 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4400 := (m.poolC true [22, 49] [32] 0 1 (by decide))
  have Z4404 := (m.poolC true [22, 50] [32] 0 1 (by decide))
  have Z4412 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4420 := (m.poolC true [22, 62] [32] 0 1 (by decide))
  have Z4424 := (m.poolC true [25, 28] [32] 0 1 (by decide))
  have Z4428 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4432 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4436 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4448 := (m.poolC true [25, 49] [32] 0 1 (by decide))
  have Z4452 := (m.poolC true [25, 50] [32] 0 1 (by decide))
  have Z4460 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4472 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4476 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4496 := (m.poolC true [28, 50] [32] 0 1 (by decide))
  have Z4504 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [28, 62] [32] 0 1 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4520 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4524 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4528 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4532 := (m.poolC true [31, 49] [32] 0 1 (by decide))
  have Z4536 := (m.poolC true [31, 50] [32] 0 1 (by decide))
  have Z4544 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4548 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4552 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4556 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4560 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4564 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 49] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [35, 50] [32] 0 1 (by decide))
  have Z4580 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [41, 50] [32] 0 1 (by decide))
  have Z4612 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [42, 50] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [42, 62] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [47, 50] [32] 0 1 (by decide))
  have Z4664 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [49, 59] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [49, 61] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [49, 62] [32] 0 1 (by decide))
  have Z4700 := (m.poolC true [50, 59] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [50, 61] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [50, 62] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 50] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 49] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 50] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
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
  have Z4792 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 50] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 50] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 50] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 28, 35] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 28, 41] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 28, 50] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 28, 59] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 49] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 50] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 42, 62] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 49, 59] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [14, 41, 42] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [14, 42, 59] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 47, 49] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [19, 42, 50] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [31, 42, 50] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [35, 42, 50] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5958 := (m.poolC false [3, 6] [24] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 9] [24] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [58] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [24] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [58] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [24] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 45] [58] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 51] [24] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 51] [58] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 54] [24] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 63] [24] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 63] [58] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 6] [24] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [24] 1 0 (by decide))
  have Z6035 := (m.poolC false [5, 9] [58] 0 0 (by decide))
  have Z6038 := (m.poolC false [5, 12] [24] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [24] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [24] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [58] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 39] [24] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 39] [58] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 45] [58] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 46] [24] 1 0 (by decide))
  have Z6086 := (m.poolC false [5, 51] [24] 1 0 (by decide))
  have Z6088 := (m.poolC false [5, 51] [58] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 54] [24] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 63] [24] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 63] [58] 0 1 (by decide))
  have Z6102 := (m.poolC false [6, 9] [24] 1 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [24] 1 0 (by decide))
  have Z6126 := (m.poolC false [6, 29] [24] 1 0 (by decide))
  have Z6130 := (m.poolC false [6, 33] [24] 1 0 (by decide))
  have Z6134 := (m.poolC false [6, 34] [24] 1 0 (by decide))
  have Z6138 := (m.poolC false [6, 39] [24] 1 0 (by decide))
  have Z6150 := (m.poolC false [6, 46] [24] 1 0 (by decide))
  have Z6154 := (m.poolC false [6, 51] [24] 1 0 (by decide))
  have Z6166 := (m.poolC false [6, 63] [24] 1 0 (by decide))
  have Z6168 := (m.poolC false [6, 63] [58] 0 1 (by decide))
  have Z6170 := (m.poolC false [9, 12] [24] 1 0 (by decide))
  have Z6174 := (m.poolC false [9, 15] [24] 1 0 (by decide))
  have Z6178 := (m.poolC false [9, 17] [24] 1 0 (by decide))
  have Z6190 := (m.poolC false [9, 29] [24] 1 0 (by decide))
  have Z6194 := (m.poolC false [9, 33] [24] 1 0 (by decide))
  have Z6196 := (m.poolC false [9, 33] [58] 0 1 (by decide))
  have Z6198 := (m.poolC false [9, 34] [24] 1 0 (by decide))
  have Z6201 := (m.poolC false [9, 39] [24] 0 0 (by decide))
  have Z6202 := (m.poolC false [9, 39] [24] 1 0 (by decide))
  have Z6203 := (m.poolC false [9, 39] [58] 0 0 (by decide))
  have Z6204 := (m.poolC false [9, 39] [58] 0 1 (by decide))
  have Z6210 := (m.poolC false [9, 45] [24] 1 0 (by decide))
  have Z6214 := (m.poolC false [9, 46] [24] 1 0 (by decide))
  have Z6218 := (m.poolC false [9, 51] [24] 1 0 (by decide))
  have Z6220 := (m.poolC false [9, 51] [58] 0 1 (by decide))
  have Z6226 := (m.poolC false [9, 54] [24] 1 0 (by decide))
  have Z6228 := (m.poolC false [9, 54] [58] 0 1 (by decide))
  have Z6230 := (m.poolC false [9, 63] [24] 1 0 (by decide))
  have Z6254 := (m.poolC false [12, 33] [24] 1 0 (by decide))
  have Z6258 := (m.poolC false [12, 34] [24] 1 0 (by decide))
  have Z6262 := (m.poolC false [12, 39] [24] 1 0 (by decide))
  have Z6264 := (m.poolC false [12, 39] [58] 0 1 (by decide))
  have Z6274 := (m.poolC false [12, 46] [24] 1 0 (by decide))
  have Z6276 := (m.poolC false [12, 46] [58] 0 1 (by decide))
  have Z6280 := (m.poolC false [12, 51] [58] 0 1 (by decide))
  have Z6296 := (m.poolC false [15, 17] [58] 0 1 (by decide))
  have Z6308 := (m.poolC false [15, 29] [58] 0 1 (by decide))
  have Z6317 := (m.poolC false [15, 39] [24] 0 0 (by decide))
  have Z6318 := (m.poolC false [15, 39] [24] 1 0 (by decide))
  have Z6319 := (m.poolC false [15, 39] [58] 0 0 (by decide))
  have Z6336 := (m.poolC false [15, 51] [58] 0 1 (by decide))
  have Z6348 := (m.poolC false [15, 63] [58] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 33] [24] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 33] [58] 0 1 (by decide))
  have Z6366 := (m.poolC false [17, 34] [24] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 39] [24] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 45] [58] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 46] [24] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 51] [24] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 54] [24] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [24] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 63] [58] 0 1 (by decide))
  have Z6494 := (m.poolC false [29, 33] [24] 1 0 (by decide))
  have Z6496 := (m.poolC false [29, 33] [58] 0 1 (by decide))
  have Z6500 := (m.poolC false [29, 34] [58] 0 1 (by decide))
  have Z6512 := (m.poolC false [29, 45] [58] 0 1 (by decide))
  have Z6514 := (m.poolC false [29, 46] [24] 1 0 (by decide))
  have Z6526 := (m.poolC false [29, 54] [24] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [58] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 39] [24] 1 0 (by decide))
  have Z6540 := (m.poolC false [33, 39] [58] 0 1 (by decide))
  have Z6550 := (m.poolC false [33, 46] [24] 1 0 (by decide))
  have Z6552 := (m.poolC false [33, 46] [58] 0 1 (by decide))
  have Z6554 := (m.poolC false [33, 51] [24] 1 0 (by decide))
  have Z6556 := (m.poolC false [33, 51] [58] 0 1 (by decide))
  have Z6562 := (m.poolC false [33, 54] [24] 1 0 (by decide))
  have Z6564 := (m.poolC false [33, 54] [58] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 39] [24] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 39] [58] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 45] [58] 0 1 (by decide))
  have Z6584 := (m.poolC false [34, 46] [58] 0 1 (by decide))
  have Z6586 := (m.poolC false [34, 51] [24] 1 0 (by decide))
  have Z6588 := (m.poolC false [34, 51] [58] 0 1 (by decide))
  have Z6594 := (m.poolC false [34, 54] [24] 1 0 (by decide))
  have Z6596 := (m.poolC false [34, 54] [58] 0 1 (by decide))
  have Z6600 := (m.poolC false [34, 63] [58] 0 1 (by decide))
  have Z6606 := (m.poolC false [39, 45] [24] 1 0 (by decide))
  have Z6608 := (m.poolC false [39, 45] [58] 0 1 (by decide))
  have Z6610 := (m.poolC false [39, 46] [24] 1 0 (by decide))
  have Z6622 := (m.poolC false [39, 54] [24] 1 0 (by decide))
  have Z6626 := (m.poolC false [39, 63] [24] 1 0 (by decide))
  have Z6628 := (m.poolC false [39, 63] [58] 0 1 (by decide))
  have Z6660 := (m.poolC false [45, 51] [58] 0 1 (by decide))
  have Z6666 := (m.poolC false [45, 54] [24] 1 0 (by decide))
  have Z6676 := (m.poolC false [46, 51] [58] 0 1 (by decide))
  have Z6682 := (m.poolC false [46, 54] [24] 1 0 (by decide))
  have Z6688 := (m.poolC false [46, 63] [58] 0 1 (by decide))
  have Z6694 := (m.poolC false [51, 54] [24] 1 0 (by decide))
  have Z6698 := (m.poolC false [51, 63] [24] 1 0 (by decide))
  have Z6700 := (m.poolC false [51, 63] [58] 0 1 (by decide))
  have Z6710 := (m.poolC false [54, 63] [24] 1 0 (by decide))
  have Z6712 := (m.poolC false [54, 63] [58] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 46] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 6, 9] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 29] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 34] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 45] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 63] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 12, 29] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 45] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 12, 63] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 45] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 45] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 45, 46] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 45, 54] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 45, 63] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 46, 63] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 6, 9] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 33] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 45] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 46] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 29] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 46] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 29, 34] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 54] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 46] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 54] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 45] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 45, 46] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 45, 54] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 45, 63] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 46, 51] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 46, 54] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 46, 63] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 54, 63] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [6, 9, 12] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [6, 9, 29] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [6, 9, 33] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [6, 9, 34] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [6, 9, 39] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [6, 9, 45] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [6, 9, 46] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [6, 9, 51] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [6, 9, 54] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 12, 15] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 12, 17] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 12, 34] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 12, 39] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 12, 51] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [6, 15, 46] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 45] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 17, 46] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 29, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 29, 34] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 29, 45] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [6, 29, 51] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 29, 54] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 45] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [6, 33, 46] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 45] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 34, 46] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 39, 45] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 39, 46] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 45, 46] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 45, 51] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 45, 54] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 45, 63] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [6, 46, 51] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 46, 54] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 46, 63] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [6, 51, 54] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 54, 63] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 12, 29] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 12, 45] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [9, 12, 46] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 12, 54] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 12, 63] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 15, 45] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [9, 17, 46] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [9, 17, 54] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [9, 29, 46] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 29, 54] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [9, 33, 46] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 33, 54] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 45] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 34, 54] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 34, 63] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 45, 46] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [9, 45, 54] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 45, 63] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 46, 54] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [9, 46, 63] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [9, 54, 63] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 54] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [12, 17, 29] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [12, 17, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [12, 17, 39] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 45] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [12, 17, 46] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 29, 45] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 29, 51] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 33, 39] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 33, 46] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 33, 54] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [12, 39, 45] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 39, 54] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [12, 39, 63] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 45, 46] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 45, 51] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [12, 45, 54] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [12, 46, 51] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [12, 46, 63] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 51, 54] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [12, 51, 63] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 45] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 46] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 54] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 33, 45] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 33, 54] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 45, 51] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 45, 54] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 45, 63] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 46, 54] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 46, 63] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 54, 63] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 29, 34] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 33, 46] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 45] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 46] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 39, 46] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 45, 46] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 45, 54] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 45, 63] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 46, 54] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 46, 63] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 54, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 54] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [29, 45, 54] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [29, 51, 54] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 45, 46] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 45, 54] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 45, 63] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 46, 54] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 54, 63] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 45, 46] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 45, 51] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 45, 54] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 45, 63] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 46, 63] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 54, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 45, 46] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [39, 45, 51] [] 0 0 (by decide))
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
  have Z7838 := (m.poolC false [45, 51, 54] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [45, 51, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [45, 54, 63] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [46, 51, 54] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [46, 51, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [46, 54, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [51, 54, 63] [] 0 0 (by decide))
  intro h8 h10 h24 h36 h38 h44 h56 h74 h85 h88 h104 h108 h118
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u10 := negOk (f:=f) (i:=10) (fun eq => h10 ((cell (p:=z) (x:=9) (s:=0) (by decide) (by decide)).mp eq))
  have u24 := posOk (f:=f) (i:=24) ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mpr h24)
  have u36 := negOk (f:=f) (i:=36) (fun eq => h36 ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := posOk (f:=f) (i:=85) ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mpr h85)
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u118 := posOk (f:=f) (i:=118) ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mpr h118)
  have u1 := Z1
  have u65 := Z2
  have u21 := (R u85 Z1042 85)
  have u27 := Z1360
  have u91 := Z1361
  have u37 := Z1871
  have u101 := Z1872
  have u117 := (R u118 (R u101 (R u85 Z2736 85) 101) 118)
  have u54 := (R u118 Z2753 118)
  have u120 := (R u56 Z2859 56)
  have u57 := Z2912
  have u121 := Z2913
  have u69 := (R u101 (R u85 (R u65 Z239 65) 85) 101)
  have good : Claims4 f s34538 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3463,Z7740,(R u1 Z3 1)⟩,⟨(R u65 Z859 65),(R Z4760 u8 8),(R u65 Z859 65),(R u65 Z859 65)⟩,⟨(R u24 Z1626 24),Z5829,(R u24 Z1626 24),(R u24 Z1626 24)⟩,⟨(R u118 Z2580 118),Z6995,(R u118 Z2580 118),(R u118 Z2580 118)⟩⟩,⟨⟨Z186,Z3775,Z186,Z186⟩,⟨(R Z1038 u88 88),(R (R Z4863 u8 8) u36 36),(R Z1038 u88 88),(R Z1038 u88 88)⟩,⟨(R u101 Z1894 101),(R Z6264 u104 104),(R u101 Z1894 101),(R u101 Z1894 101)⟩,⟨(R u56 Z2813 56),Z7128,(R u56 Z2813 56),(R u56 Z2813 56)⟩⟩,⟨⟨Z560,Z4128,Z560,Z560⟩,⟨(R Z1354 u74 74),Z5146,(R Z1354 u74 74),(R Z1354 u74 74)⟩,⟨(R u44 Z2230 44),Z6716,(R u44 Z2230 44),(R u44 Z2230 44)⟩,⟨(R u57 (R u27 Z3014 27) 57),(R (R Z7252 u10 10) u74 74),(R u57 (R u27 Z3014 27) 57),(R u57 (R u27 Z3014 27) 57)⟩⟩,⟨⟨Z734,Z4496,Z734,Z734⟩,⟨Z1507,Z5457,Z1507,Z1507⟩,⟨Z2417,(R Z6862 u104 104),Z2417,Z2417⟩,⟨Z3263,Z7409,Z3263,Z3263⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3569,(R Z7771 u104 104),(R (R u65 Z34 65) u69 69)⟩,⟨Z910,(R Z4783 u8 8),Z910,Z910⟩,⟨(R u37 (R u1 Z1672 1) 37),Z6028,(R u37 (R u1 Z1672 1) 37),(R u37 (R u1 Z1672 1) 37)⟩,⟨Z2623,Z7023,Z2623,Z2623⟩⟩,⟨⟨Z285,Z3859,Z285,Z285⟩,⟨(R u85 Z1126 85),(R Z4903 u8 8),(R u85 Z1126 85),(R u85 Z1126 85)⟩,⟨(R u37 Z1970 37),Z6382,(R u37 Z1970 37),(R u37 Z1970 37)⟩,⟨(R u56 (R u24 Z2877 24) 56),Z7159,(R u56 (R u24 Z2877 24) 56),(R u56 (R u24 Z2877 24) 56)⟩⟩,⟨⟨Z643,Z4224,Z643,Z643⟩,⟨(R u91 Z1389 91),Z5282,(R u91 Z1389 91),(R u91 Z1389 91)⟩,⟨(R u101 Z2311 101),(R Z6740 u104 104),(R u101 Z2311 101),(R u101 Z2311 101)⟩,⟨Z3105,(R (R Z7279 u10 10) u74 74),Z3105,Z3105⟩⟩,⟨⟨Z768,(R Z4572 u36 36),Z768,Z768⟩,⟨Z1528,Z5601,Z1528,Z1528⟩,⟨Z2439,Z6896,Z2439,Z2439⟩,⟨(R u56 Z3279 56),(R Z7466 u104 104),(R u56 Z3279 56),(R u56 Z3279 56)⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3633,(R Z7807 u104 104),(R u1 Z89 1)⟩,⟨Z933,(R (R Z4803 u8 8) u36 36),Z933,Z933⟩,⟨Z1760,Z6100,Z1760,Z1760⟩,⟨(R u56 Z2658 56),(R (R Z7047 u10 10) u74 74),(R u56 Z2658 56),(R u56 Z2658 56)⟩⟩,⟨⟨(R Z347 u69 69),Z3884,(R Z347 u69 69),(R Z347 u69 69)⟩,⟨(R u85 Z1189 85),(R Z5013 u36 36),(R u85 Z1189 85),(R u85 Z1189 85)⟩,⟨(R u121 Z2100 121),Z6554,(R u121 Z2100 121),(R u121 Z2100 121)⟩,⟨(R u121 Z2938 121),(R (R Z7184 u10 10) u74 74),(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩,⟨⟨Z675,Z4316,Z675,Z675⟩,⟨(R u91 Z1422 91),Z5364,(R u91 Z1422 91),(R u91 Z1422 91)⟩,⟨(R Z2355 u38 38),Z6765,(R Z2355 u38 38),(R Z2355 u38 38)⟩,⟨Z3181,Z7309,Z3181,Z3181⟩⟩,⟨⟨(R Z799 u8 8),Z4668,(R Z799 u8 8),(R Z799 u8 8)⟩,⟨Z1544,Z5720,Z1544,Z1544⟩,⟨Z2455,Z6917,Z2455,Z2455⟩,⟨(R Z3311 u120 120),(R Z7523 u104 104),(R Z3311 u120 120),(R Z3311 u120 120)⟩⟩⟩,⟨⟨⟨(R Z162 u8 8),Z3694,Z7851,(R Z162 u8 8)⟩,⟨(R u24 Z996 24),(R Z4842 u8 8),(R u24 Z996 24),(R u24 Z996 24)⟩,⟨Z1815,(R (R Z6196 u10 10) u74 74),Z1815,Z1815⟩,⟨(R Z2696 u120 120),Z7077,(R Z2696 u120 120),(R Z2696 u120 120)⟩⟩,⟨⟨(R Z429 u10 10),(R Z4032 u8 8),(R Z429 u10 10),(R Z429 u10 10)⟩,⟨(R u57 (R u27 Z1258 27) 57),Z5085,(R u57 (R u27 Z1258 27) 57),(R u57 (R u27 Z1258 27) 57)⟩,⟨(R (R Z2169 u74 74) u108 108),(R Z6622 u104 104),(R (R Z2169 u74 74) u108 108),(R (R Z2169 u74 74) u108 108)⟩,⟨(R u57 Z2954 57),(R (R (R Z7207 u10 10) u74 74) u104 104),(R u57 Z2954 57),(R u57 Z2954 57)⟩⟩,⟨⟨Z712,Z4400,Z712,Z712⟩,⟨Z1476,Z5390,Z1476,Z1476⟩,⟨Z2379,Z6830,Z2379,Z2379⟩,⟨(R u118 Z3204 118),(R Z7372 u104 104),(R u118 Z3204 118),(R u118 Z3204 118)⟩⟩,⟨⟨Z816,(R Z4740 u8 8),Z816,Z816⟩,⟨(R u27 Z1570 27),(R Z5761 u36 36),(R u27 Z1570 27),(R u27 Z1570 27)⟩,⟨(R Z2537 u117 117),Z6945,(R Z2537 u117 117),(R Z2537 u117 117)⟩,⟨Z3372,Z7560,Z3372,Z3372⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3472,(R Z7746 u104 104),(R u1 Z15 1)⟩,⟨(R u85 (R u65 Z875 65) 85),(R Z4765 u8 8),(R u85 (R u65 Z875 65) 85),(R u85 (R u65 Z875 65) 85)⟩,⟨Z1642,Z5872,Z1642,Z1642⟩,⟨(R u118 Z2584 118),Z7000,(R u118 Z2584 118),(R u118 Z2584 118)⟩⟩,⟨⟨Z190,Z3784,Z190,Z190⟩,⟨(R u85 Z1070 85),(R Z4869 u8 8),(R u85 Z1070 85),(R u85 Z1070 85)⟩,⟨(R u101 Z1936 101),Z6296,(R u101 Z1936 101),(R u101 Z1936 101)⟩,⟨Z2850,Z7133,Z2850,Z2850⟩⟩,⟨⟨(R Z586 u10 10),Z4148,(R Z586 u10 10),(R Z586 u10 10)⟩,⟨(R Z1358 u74 74),Z5184,(R Z1358 u74 74),(R Z1358 u74 74)⟩,⟨(R u44 Z2239 44),(R Z6723 u104 104),(R u44 Z2239 44),(R u44 Z2239 44)⟩,⟨(R u121 (R u91 Z3040 91) 121),(R (R (R Z7257 u10 10) u74 74) u104 104),(R u121 (R u91 Z3040 91) 121),(R u121 (R u91 Z3040 91) 121)⟩⟩,⟨⟨Z751,Z4520,Z751,Z751⟩,⟨Z1511,(R Z5464 u36 36),Z1511,Z1511⟩,⟨Z2425,Z6873,Z2425,Z2425⟩,⟨Z3267,(R Z7445 u104 104),Z3267,Z3267⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3575,Z7782,(R u1 Z39 1)⟩,⟨Z918,(R Z4787 u8 8),Z918,Z918⟩,⟨(R u101 (R u65 Z1704 65) 101),Z6038,(R u101 (R u65 Z1704 65) 101),(R u101 (R u65 Z1704 65) 101)⟩,⟨Z2639,Z7029,Z2639,Z2639⟩⟩,⟨⟨(R Z296 u69 69),Z3864,(R Z296 u69 69),(R Z296 u69 69)⟩,⟨(R u118 (R u85 Z1130 85) 118),Z4943,(R u118 (R u85 Z1130 85) 118),(R u118 (R u85 Z1130 85) 118)⟩,⟨(R u37 Z1974 37),Z6400,(R u37 Z1974 37),(R u37 Z1974 37)⟩,⟨(R u57 Z2915 57),Z7165,(R u57 Z2915 57),(R u57 Z2915 57)⟩⟩,⟨⟨Z650,Z4256,Z650,Z650⟩,⟨(R u91 Z1393 91),(R Z5317 u36 36),(R u91 Z1393 91),(R u91 Z1393 91)⟩,⟨(R u101 Z2320 101),(R (R Z6748 u10 10) u74 74),(R u101 Z2320 101),(R u101 Z2320 101)⟩,⟨(R u57 Z3118 57),(R (R Z7285 u10 10) u74 74),(R u57 Z3118 57),(R u57 Z3118 57)⟩⟩,⟨⟨Z773,Z4592,Z773,Z773⟩,⟨Z1532,(R Z5616 u36 36),Z1532,Z1532⟩,⟨Z2443,(R (R Z6901 u10 10) u74 74),Z2443,Z2443⟩,⟨Z3283,Z7477,Z3283,Z3283⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3641,(R Z7813 u104 104),(R u1 Z104 1)⟩,⟨(R u27 Z941 27),(R Z4810 u8 8),(R u27 Z941 27),(R u27 Z941 27)⟩,⟨(R Z1786 u36 36),Z6130,(R Z1786 u36 36),(R Z1786 u36 36)⟩,⟨Z2675,(R (R Z7052 u10 10) u74 74),Z2675,Z2675⟩⟩,⟨⟨(R Z352 u69 69),(R Z3984 u8 8),(R Z352 u69 69),(R Z352 u69 69)⟩,⟨(R Z1199 u88 88),Z5021,(R Z1199 u88 88),(R Z1199 u88 88)⟩,⟨Z2112,(R Z6570 u104 104),Z2112,Z2112⟩,⟨(R u121 Z2942 121),(R (R Z7191 u10 10) u74 74),(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨Z685,(R Z4332 u36 36),Z685,Z685⟩,⟨(R u91 Z1426 91),Z5372,(R u91 Z1426 91),(R u91 Z1426 91)⟩,⟨Z2361,Z6778,Z2361,Z2361⟩,⟨Z3187,Z7314,Z3187,Z3187⟩⟩,⟨⟨Z804,Z4692,Z804,Z804⟩,⟨Z1548,Z5730,Z1548,Z1548⟩,⟨Z2477,(R Z6924 u104 104),Z2477,Z2477⟩,⟨(R Z3315 u120 120),Z7530,(R Z3315 u120 120),(R Z3315 u120 120)⟩⟩⟩,⟨⟨⟨(R (R Z167 u8 8) u36 36),Z3742,(R (R Z167 u8 8) u36 36),(R (R Z167 u8 8) u36 36)⟩,⟨Z1005,(R (R Z4849 u8 8) u36 36),Z1005,Z1005⟩,⟨Z1854,(R (R (R Z6203 u10 10) u74 74) u104 104),Z1854,Z1854⟩,⟨(R (R Z2722 u21 21) u54 54),Z7085,(R (R Z2722 u21 21) u54 54),(R (R Z2722 u21 21) u54 54)⟩⟩,⟨⟨(R Z455 u74 74),Z4052,(R Z455 u74 74),(R Z455 u74 74)⟩,⟨(R u121 (R u91 Z1284 91) 121),(R Z5092 u36 36),(R u121 (R u91 Z1284 91) 121),(R u121 (R u91 Z1284 91) 121)⟩,⟨Z2209,Z6666,Z2209,Z2209⟩,⟨(R u121 Z2974 121),(R (R Z7213 u10 10) u74 74),(R u121 Z2974 121),(R u121 Z2974 121)⟩⟩,⟨⟨(R Z719 u74 74),Z4420,(R Z719 u74 74),(R Z719 u74 74)⟩,⟨Z1483,Z5400,Z1483,Z1483⟩,⟨Z2388,(R Z6840 u104 104),Z2388,Z2388⟩,⟨Z3239,Z7383,Z3239,Z3239⟩⟩,⟨⟨Z820,(R Z4744 u8 8),Z820,Z820⟩,⟨(R u91 Z1585 91),(R Z5771 u36 36),(R u91 Z1585 91),(R u91 Z1585 91)⟩,⟨Z2561,(R Z6951 u104 104),Z2561,Z2561⟩,⟨Z3378,Z7693,Z3378,Z3378⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3495,Z7757,(R u65 Z22 65)⟩,⟨Z894,(R Z4773 u8 8),Z894,Z894⟩,⟨Z1651,Z5990,Z1651,Z1651⟩,⟨Z2591,Z7005,Z2591,Z2591⟩⟩,⟨⟨(R u37 (R u1 Z201 1) 37),Z3805,(R u37 (R u1 Z201 1) 37),(R u37 (R u1 Z201 1) 37)⟩,⟨(R (R u85 (R Z1092 u69 69) 85) u117 117),(R Z4880 u8 8),(R (R u85 (R Z1092 u69 69) 85) u117 117),(R (R u85 (R Z1092 u69 69) 85) u117 117)⟩,⟨(R u101 Z1940 101),(R Z6319 u104 104),(R u101 Z1940 101),(R u101 Z1940 101)⟩,⟨(R (R Z2855 u117 117) u120 120),Z7140,(R (R Z2855 u117 117) u120 120),(R (R Z2855 u117 117) u120 120)⟩⟩,⟨⟨(R (R Z614 u74 74) u108 108),Z4164,(R (R Z614 u74 74) u108 108),(R (R Z614 u74 74) u108 108)⟩,⟨(R u91 Z1380 91),Z5201,(R u91 Z1380 91),(R u91 Z1380 91)⟩,⟨Z2276,Z6729,Z2276,Z2276⟩,⟨Z3074,(R (R Z7263 u10 10) u74 74),Z3074,Z3074⟩⟩,⟨⟨Z755,Z4536,Z755,Z755⟩,⟨Z1515,Z5487,Z1515,Z1515⟩,⟨Z2431,Z6883,Z2431,Z2431⟩,⟨Z3271,Z7451,Z3271,Z3271⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3595,Z7787,(R u65 Z62 65)⟩,⟨Z923,(R Z4793 u8 8),Z923,Z923⟩,⟨(R (R Z1734 u36 36) u38 38),(R Z6070 u104 104),(R (R Z1734 u36 36) u38 38),(R (R Z1734 u36 36) u38 38)⟩,⟨Z2645,Z7036,Z2645,Z2645⟩⟩,⟨⟨(R Z321 u8 8),Z3874,(R Z321 u8 8),(R Z321 u8 8)⟩,⟨(R u118 Z1140 118),Z4955,(R u118 Z1140 118),(R u118 Z1140 118)⟩,⟨(R u101 Z1998 101),Z6512,(R u101 Z1998 101),(R u101 Z1998 101)⟩,⟨(R u121 Z2930 121),Z7172,(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨(R Z665 u69 69),(R Z4276 u36 36),(R Z665 u69 69),(R Z665 u69 69)⟩,⟨(R u27 Z1397 27),Z5341,(R u27 Z1397 27),(R u27 Z1397 27)⟩,⟨Z2341,(R (R Z6754 u10 10) u74 74),Z2341,Z2341⟩,⟨(R u121 Z3143 121),(R (R Z7292 u10 10) u74 74),(R u121 Z3143 121),(R u121 Z3143 121)⟩⟩,⟨⟨Z777,Z4616,Z777,Z777⟩,⟨Z1536,(R Z5671 u36 36),Z1536,Z1536⟩,⟨(R u44 Z2447 44),(R (R Z6907 u10 10) u74 74),(R u44 Z2447 44),(R u44 Z2447 44)⟩,⟨Z3294,Z7482,Z3294,Z3294⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3647,Z7835,(R u65 Z118 65)⟩,⟨(R u91 Z971 91),(R Z4827 u8 8),(R u91 Z971 91),(R u91 Z971 91)⟩,⟨Z1799,Z6154,Z1799,Z1799⟩,⟨Z2682,Z7059,Z2682,Z2682⟩⟩,⟨⟨Z390,(R Z4000 u8 8),Z390,Z390⟩,⟨(R u24 Z1206 24),Z5033,(R u24 Z1206 24),(R u24 Z1206 24)⟩,⟨(R u44 Z2131 44),Z6586,(R u44 Z2131 44),(R u44 Z2131 44)⟩,⟨Z2946,(R (R Z7196 u10 10) u74 74),Z2946,Z2946⟩⟩,⟨⟨(R Z694 u10 10),Z4348,(R Z694 u10 10),(R Z694 u10 10)⟩,⟨(R u91 Z1430 91),(R Z5376 u36 36),(R u91 Z1430 91),(R u91 Z1430 91)⟩,⟨Z2367,Z6796,Z2367,Z2367⟩,⟨(R u118 Z3195 118),Z7353,(R u118 Z3195 118),(R u118 Z3195 118)⟩⟩,⟨⟨Z808,Z4724,Z808,Z808⟩,⟨Z1552,Z5736,Z1552,Z1552⟩,⟨(R (R Z2486 u104 104) u108 108),Z6932,(R (R Z2486 u104 104) u108 108),(R (R Z2486 u104 104) u108 108)⟩,⟨Z3322,Z7537,Z3322,Z3322⟩⟩⟩,⟨⟨⟨Z175,Z3749,Z175,Z175⟩,⟨Z1019,(R Z4853 u8 8),Z1019,Z1019⟩,⟨(R Z1867 u104 104),(R (R Z6218 u10 10) u74 74),(R Z1867 u104 104),(R Z1867 u104 104)⟩,⟨(R u118 Z2799 118),Z7090,(R u118 Z2799 118),(R u118 Z2799 118)⟩⟩,⟨⟨(R u91 Z544 91),(R Z4084 u36 36),(R u91 Z544 91),(R u91 Z544 91)⟩,⟨Z1307,Z5099,Z1307,Z1307⟩,⟨(R Z2219 u108 108),Z6694,(R Z2219 u108 108),(R Z2219 u108 108)⟩,⟨(R u121 Z2978 121),(R (R Z7242 u10 10) u74 74),(R u121 Z2978 121),(R u121 Z2978 121)⟩⟩,⟨⟨(R Z723 u74 74),Z4436,(R Z723 u74 74),(R Z723 u74 74)⟩,⟨Z1496,Z5417,Z1496,Z1496⟩,⟨Z2403,Z6847,Z2403,Z2403⟩,⟨Z3247,Z7391,Z3247,Z3247⟩⟩,⟨⟨Z824,(R Z4750 u8 8),Z824,Z824⟩,⟨(R u91 Z1592 91),(R Z5778 u36 36),(R u91 Z1592 91),(R u91 Z1592 91)⟩,⟨(R Z2567 u54 54),Z6958,(R Z2567 u54 54),(R Z2567 u54 54)⟩,⟨Z3385,Z7719,Z3385,Z3385⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3550,Z7764,(R u65 Z27 65)⟩,⟨Z904,(R Z4777 u8 8),Z904,Z904⟩,⟨(R Z1656 u88 88),Z6014,(R Z1656 u88 88),(R Z1656 u88 88)⟩,⟨Z2615,(R Z7012 u104 104),Z2615,Z2615⟩⟩,⟨⟨(R (R Z269 u8 8) u38 38),Z3830,(R (R Z269 u8 8) u38 38),(R (R Z269 u8 8) u38 38)⟩,⟨(R u24 Z1106 24),(R Z4888 u8 8),(R u24 Z1106 24),(R u24 Z1106 24)⟩,⟨(R u37 Z1960 37),Z6364,(R u37 Z1960 37),(R u37 Z1960 37)⟩,⟨(R u56 (R u24 Z2866 24) 56),(R Z7147 u104 104),(R u56 (R u24 Z2866 24) 56),(R u56 (R u24 Z2866 24) 56)⟩⟩,⟨⟨Z618,Z4184,Z618,Z618⟩,⟨(R u91 Z1384 91),Z5221,(R u91 Z1384 91),(R u91 Z1384 91)⟩,⟨(R u37 Z2291 37),Z6734,(R u37 Z2291 37),(R u37 Z2291 37)⟩,⟨Z3100,(R (R (R Z7268 u10 10) u74 74) u104 104),Z3100,Z3100⟩⟩,⟨⟨Z760,(R Z4556 u36 36),Z760,Z760⟩,⟨Z1519,(R Z5550 u36 36),Z1519,Z1519⟩,⟨Z2435,Z6891,Z2435,Z2435⟩,⟨(R u56 Z3275 56),Z7460,(R u56 Z3275 56),(R u56 Z3275 56)⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3616,Z7793,(R u65 Z68 65)⟩,⟨Z929,(R Z4799 u8 8),Z929,Z929⟩,⟨Z1752,Z6086,Z1752,Z1752⟩,⟨Z2649,(R (R Z7042 u10 10) u74 74),Z2649,Z2649⟩⟩,⟨⟨Z332,Z3880,Z332,Z332⟩,⟨(R u24 Z1158 24),Z4995,(R u24 Z1158 24),(R u24 Z1158 24)⟩,⟨(R u56 Z2019 56),(R Z6538 u104 104),(R u56 Z2019 56),(R u56 Z2019 56)⟩,⟨(R u121 Z2934 121),(R (R Z7178 u10 10) u74 74),(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨(R Z670 u69 69),Z4296,(R Z670 u69 69),(R Z670 u69 69)⟩,⟨(R u27 Z1403 27),(R Z5353 u36 36),(R u27 Z1403 27),(R u27 Z1403 27)⟩,⟨(R Z2350 u38 38),(R (R Z6759 u10 10) u74 74),(R Z2350 u38 38),(R Z2350 u38 38)⟩,⟨Z3158,Z7301,Z3158,Z3158⟩⟩,⟨⟨Z784,Z4644,Z784,Z784⟩,⟨Z1540,(R Z5714 u36 36),Z1540,Z1540⟩,⟨Z2451,(R (R Z6912 u10 10) u74 74),Z2451,Z2451⟩,⟨Z3302,Z7512,Z3302,Z3302⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3689,Z7842,(R u65 Z129 65)⟩,⟨(R u91 Z980 91),(R Z4836 u8 8),(R u91 Z980 91),(R u91 Z980 91)⟩,⟨Z1811,(R (R Z6174 u10 10) u74 74),Z1811,Z1811⟩,⟨Z2689,Z7071,Z2689,Z2689⟩⟩,⟨⟨(R (R Z404 u88 88) u104 104),(R Z4016 u8 8),(R (R Z404 u88 88) u104 104),(R (R Z404 u88 88) u104 104)⟩,⟨(R u56 (R u24 Z1214 24) 56),Z5077,(R u56 (R u24 Z1214 24) 56),(R u56 (R u24 Z1214 24) 56)⟩,⟨(R (R Z2165 u74 74) u108 108),Z6600,(R (R Z2165 u74 74) u108 108),(R (R Z2165 u74 74) u108 108)⟩,⟨(R u57 Z2950 57),(R (R Z7201 u10 10) u74 74),(R u57 Z2950 57),(R u57 Z2950 57)⟩⟩,⟨⟨Z705,Z4372,Z705,Z705⟩,⟨Z1457,(R Z5381 u36 36),Z1457,Z1457⟩,⟨Z2374,Z6801,Z2374,Z2374⟩,⟨(R u118 Z3199 118),Z7360,(R u118 Z3199 118),(R u118 Z3199 118)⟩⟩,⟨⟨Z812,(R Z4734 u8 8),Z812,Z812⟩,⟨(R u27 Z1559 27),Z5752,(R u27 Z1559 27),(R u27 Z1559 27)⟩,⟨(R u57 Z2499 57),Z6940,(R u57 Z2499 57),(R u57 Z2499 57)⟩,⟨Z3352,Z7552,Z3352,Z3352⟩⟩⟩,⟨⟨⟨Z181,Z3754,Z181,Z181⟩,⟨Z1031,(R (R Z4859 u8 8) u36 36),Z1031,Z1031⟩,⟨(R (R u37 Z1888 37) u38 38),(R (R Z6230 u10 10) u74 74),(R (R u37 Z1888 37) u38 38),(R (R u37 Z1888 37) u38 38)⟩,⟨(R (R u118 (R Z2803 u117 117) 118) u120 120),Z7119,(R (R u118 (R Z2803 u117 117) 118) u120 120),(R (R u118 (R Z2803 u117 117) 118) u120 120)⟩⟩,⟨⟨(R u91 Z554 91),Z4104,(R u91 Z554 91),(R u91 Z554 91)⟩,⟨(R Z1331 u10 10),(R Z5117 u36 36),(R Z1331 u10 10),(R Z1331 u10 10)⟩,⟨(R u44 Z2224 44),Z6712,(R u44 Z2224 44),(R u44 Z2224 44)⟩,⟨(R u121 Z2982 121),(R (R Z7247 u10 10) u74 74),(R u121 Z2982 121),(R u121 Z2982 121)⟩⟩,⟨⟨Z729,Z4464,Z729,Z729⟩,⟨Z1503,Z5441,Z1503,Z1503⟩,⟨Z2412,Z6855,Z2412,Z2412⟩,⟨Z3258,Z7401,Z3258,Z3258⟩⟩,⟨⟨Z828,(R Z4756 u8 8),Z828,Z828⟩,⟨Z1606,Z5789,Z1606,Z1606⟩,⟨(R u118 Z2573 118),Z6988,(R u118 Z2573 118),(R u118 Z2573 118)⟩,⟨Z3437,Z7735,Z3437,Z3437⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3469,(R Z7742 u104 104),(R u1 Z5 1)⟩,⟨(R u85 (R u65 Z862 65) 85),(R Z4761 u8 8),(R u85 (R u65 Z862 65) 85),(R u85 (R u65 Z862 65) 85)⟩,⟨Z1629,Z5850,Z1629,Z1629⟩,⟨Z2581,Z6996,Z2581,Z2581⟩⟩,⟨⟨Z187,Z3776,Z187,Z187⟩,⟨(R Z1040 u88 88),(R (R Z4865 u8 8) u36 36),(R Z1040 u88 88),(R Z1040 u88 88)⟩,⟨(R u101 Z1895 101),Z6274,(R u101 Z1895 101),(R u101 Z1895 101)⟩,⟨(R u56 Z2815 56),(R Z7129 u104 104),(R u56 Z2815 56),(R u56 Z2815 56)⟩⟩,⟨⟨Z565,Z4136,Z565,Z565⟩,⟨Z1355,(R Z5154 u36 36),Z1355,Z1355⟩,⟨(R u44 Z2233 44),Z6720,(R u44 Z2233 44),(R u44 Z2233 44)⟩,⟨(R u57 (R u27 Z3015 27) 57),(R (R Z7253 u10 10) u74 74),(R u57 (R u27 Z3015 27) 57),(R u57 (R u27 Z3015 27) 57)⟩⟩,⟨⟨Z738,Z4504,Z738,Z738⟩,⟨Z1508,Z5459,Z1508,Z1508⟩,⟨Z2418,Z6869,Z2418,Z2418⟩,⟨Z3264,Z7410,Z3264,Z3264⟩⟩⟩,⟨⟨⟨Z35,Z3570,(R Z7772 u104 104),Z35⟩,⟨Z911,(R Z4784 u8 8),Z911,Z911⟩,⟨(R u101 (R u65 Z1692 65) 101),Z6030,(R u101 (R u65 Z1692 65) 101),(R u101 (R u65 Z1692 65) 101)⟩,⟨Z2626,Z7025,Z2626,Z2626⟩⟩,⟨⟨Z287,Z3860,Z287,Z287⟩,⟨(R u85 Z1127 85),(R Z4911 u36 36),(R u85 Z1127 85),(R u85 Z1127 85)⟩,⟨(R u37 Z1971 37),Z6386,(R u37 Z1971 37),(R u37 Z1971 37)⟩,⟨(R u56 (R u24 Z2878 24) 56),Z7161,(R u56 (R u24 Z2878 24) 56),(R u56 (R u24 Z2878 24) 56)⟩⟩,⟨⟨Z644,Z4228,Z644,Z644⟩,⟨(R u91 Z1390 91),Z5289,(R u91 Z1390 91),(R u91 Z1390 91)⟩,⟨(R u101 Z2313 101),Z6742,(R u101 Z2313 101),(R u101 Z2313 101)⟩,⟨(R u57 Z3106 57),(R (R Z7281 u10 10) u74 74),(R u57 Z3106 57),(R u57 Z3106 57)⟩⟩,⟨⟨Z770,(R Z4580 u36 36),Z770,Z770⟩,⟨Z1529,Z5606,Z1529,Z1529⟩,⟨(R u44 Z2440 44),Z6897,(R u44 Z2440 44),(R u44 Z2440 44)⟩,⟨Z3280,(R Z7467 u104 104),Z3280,Z3280⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3635,(R Z7808 u104 104),(R u1 Z92 1)⟩,⟨Z934,(R Z4804 u8 8),Z934,Z934⟩,⟨Z1761,(R (R Z6102 u10 10) u74 74),Z1761,Z1761⟩,⟨(R u56 Z2660 56),(R (R Z7048 u10 10) u74 74),(R u56 Z2660 56),(R u56 Z2660 56)⟩⟩,⟨⟨(R Z348 u69 69),Z3886,(R Z348 u69 69),(R Z348 u69 69)⟩,⟨(R u85 Z1190 85),(R Z5014 u36 36),(R u85 Z1190 85),(R u85 Z1190 85)⟩,⟨(R u121 Z2102 121),Z6556,(R u121 Z2102 121),(R u121 Z2102 121)⟩,⟨(R u121 Z2939 121),(R (R Z7186 u10 10) u74 74),(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨Z679,Z4320,Z679,Z679⟩,⟨(R u91 Z1423 91),Z5365,(R u91 Z1423 91),(R u91 Z1423 91)⟩,⟨Z2356,Z6768,Z2356,Z2356⟩,⟨(R Z3182 u54 54),Z7310,(R Z3182 u54 54),(R Z3182 u54 54)⟩⟩,⟨⟨(R Z801 u8 8),Z4672,(R Z801 u8 8),(R Z801 u8 8)⟩,⟨Z1545,Z5725,Z1545,Z1545⟩,⟨Z2464,Z6921,Z2464,Z2464⟩,⟨(R Z3312 u120 120),Z7525,(R Z3312 u120 120),(R Z3312 u120 120)⟩⟩⟩,⟨⟨⟨(R (R Z163 u8 8) u36 36),Z3696,(R (R Z163 u8 8) u36 36),(R (R Z163 u8 8) u36 36)⟩,⟨(R u24 Z1001 24),(R Z4844 u8 8),(R u24 Z1001 24),(R u24 Z1001 24)⟩,⟨Z1817,(R (R Z6198 u10 10) u74 74),Z1817,Z1817⟩,⟨(R Z2698 u120 120),Z7078,(R Z2698 u120 120),(R Z2698 u120 120)⟩⟩,⟨⟨(R u65 Z443 65),(R Z4040 u8 8),(R u65 Z443 65),(R u65 Z443 65)⟩,⟨(R u57 (R u27 Z1267 27) 57),Z5089,(R u57 (R u27 Z1267 27) 57),(R u57 (R u27 Z1267 27) 57)⟩,⟨Z2170,(R Z6626 u104 104),Z2170,Z2170⟩,⟨(R u57 Z2955 57),(R (R Z7209 u10 10) u74 74),(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩,⟨⟨Z713,Z4404,Z713,Z713⟩,⟨Z1477,Z5392,Z1477,Z1477⟩,⟨Z2380,Z6833,Z2380,Z2380⟩,⟨Z3207,(R Z7373 u104 104),Z3207,Z3207⟩⟩,⟨⟨Z817,(R (R Z4741 u8 8) u36 36),Z817,Z817⟩,⟨(R u27 Z1571 27),(R Z5763 u36 36),(R u27 Z1571 27),(R u27 Z1571 27)⟩,⟨Z2541,Z6948,Z2541,Z2541⟩,⟨Z3373,Z7566,Z3373,Z3373⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3475,(R Z7747 u104 104),(R u1 Z18 1)⟩,⟨Z883,(R Z4766 u8 8),Z883,Z883⟩,⟨Z1644,Z5958,Z1644,Z1644⟩,⟨(R u118 Z2585 118),(R Z7001 u104 104),(R u118 Z2585 118),(R u118 Z2585 118)⟩⟩,⟨⟨Z191,Z3786,Z191,Z191⟩,⟨(R u85 Z1073 85),(R Z4873 u8 8),(R u85 Z1073 85),(R u85 Z1073 85)⟩,⟨(R u118 (R u101 Z1937 101) 118),Z6308,(R u118 (R u101 Z1937 101) 118),(R u118 (R u101 Z1937 101) 118)⟩,⟨Z2852,Z7135,Z2852,Z2852⟩⟩,⟨⟨Z596,(R Z4152 u36 36),Z596,Z596⟩,⟨(R u27 Z1377 27),Z5193,(R u27 Z1377 27),(R u27 Z1377 27)⟩,⟨(R u44 Z2242 44),Z6725,(R u44 Z2242 44),(R u44 Z2242 44)⟩,⟨(R u121 (R u91 Z3041 91) 121),(R (R Z7259 u10 10) u74 74),(R u121 (R u91 Z3041 91) 121),(R u121 (R u91 Z3041 91) 121)⟩⟩,⟨⟨Z752,Z4524,Z752,Z752⟩,⟨Z1512,(R Z5466 u36 36),Z1512,Z1512⟩,⟨Z2427,Z6874,Z2427,Z2427⟩,⟨Z3268,Z7447,Z3268,Z3268⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3579,Z7783,(R u1 Z41 1)⟩,⟨Z920,(R Z4788 u8 8),Z920,Z920⟩,⟨Z1712,Z6046,Z1712,Z1712⟩,⟨Z2641,Z7030,Z2641,Z2641⟩⟩,⟨⟨(R Z297 u69 69),Z3866,(R Z297 u69 69),(R Z297 u69 69)⟩,⟨(R u118 (R u85 Z1131 85) 118),Z4944,(R u118 (R u85 Z1131 85) 118),(R u118 (R u85 Z1131 85) 118)⟩,⟨(R u101 Z1995 101),Z6494,(R u101 Z1995 101),(R u101 Z1995 101)⟩,⟨(R u57 Z2916 57),Z7166,(R u57 Z2916 57),(R u57 Z2916 57)⟩⟩,⟨⟨Z654,Z4264,Z654,Z654⟩,⟨Z1394,Z5320,Z1394,Z1394⟩,⟨(R u101 Z2322 101),(R (R Z6749 u10 10) u74 74),(R u101 Z2322 101),(R u101 Z2322 101)⟩,⟨(R u121 Z3132 121),(R (R Z7286 u10 10) u74 74),(R u121 Z3132 121),(R u121 Z3132 121)⟩⟩,⟨⟨Z774,Z4596,Z774,Z774⟩,⟨Z1533,Z5636,Z1533,Z1533⟩,⟨Z2444,(R (R Z6902 u10 10) u74 74),Z2444,Z2444⟩,⟨(R u56 Z3284 56),Z7478,(R u56 Z3284 56),(R u56 Z3284 56)⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3642,(R Z7814 u104 104),(R u65 Z115 65)⟩,⟨(R u27 Z945 27),(R Z4811 u8 8),(R u27 Z945 27),(R u27 Z945 27)⟩,⟨(R Z1787 u36 36),Z6134,(R Z1787 u36 36),(R Z1787 u36 36)⟩,⟨Z2676,Z7053,Z2676,Z2676⟩⟩,⟨⟨Z380,(R Z3988 u8 8),Z380,Z380⟩,⟨(R u24 Z1202 24),Z5022,(R u24 Z1202 24),(R u24 Z1202 24)⟩,⟨Z2117,(R Z6572 u104 104),Z2117,Z2117⟩,⟨(R u121 Z2943 121),(R (R Z7192 u10 10) u74 74),(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨Z686,Z4336,Z686,Z686⟩,⟨(R u91 Z1427 91),(R Z5373 u36 36),(R u91 Z1427 91),(R u91 Z1427 91)⟩,⟨Z2362,(R Z6785 u104 104),Z2362,Z2362⟩,⟨Z3188,Z7315,Z3188,Z3188⟩⟩,⟨⟨Z805,Z4700,Z805,Z805⟩,⟨Z1549,Z5731,Z1549,Z1549⟩,⟨(R (R Z2482 u104 104) u108 108),Z6926,(R (R Z2482 u104 104) u108 108),(R (R Z2482 u104 104) u108 108)⟩,⟨(R Z3316 u120 120),(R Z7531 u104 104),(R Z3316 u120 120),(R Z3316 u120 120)⟩⟩⟩,⟨⟨⟨Z172,Z3743,Z172,Z172⟩,⟨(R u24 Z1008 24),(R Z4850 u8 8),(R u24 Z1008 24),(R u24 Z1008 24)⟩,⟨Z1860,(R (R (R Z6204 u10 10) u74 74) u104 104),Z1860,Z1860⟩,⟨(R u118 Z2796 118),Z7086,(R u118 Z2796 118),(R u118 Z2796 118)⟩⟩,⟨⟨(R u27 Z518 27),Z4060,(R u27 Z518 27),(R u27 Z518 27)⟩,⟨(R u121 (R u91 Z1293 91) 121),Z5093,(R u121 (R u91 Z1293 91) 121),(R u121 (R u91 Z1293 91) 121)⟩,⟨Z2211,Z6676,Z2211,Z2211⟩,⟨(R u121 Z2975 121),(R (R Z7214 u10 10) u74 74),(R u121 Z2975 121),(R u121 Z2975 121)⟩⟩,⟨⟨(R Z720 u74 74),Z4424,(R Z720 u74 74),(R Z720 u74 74)⟩,⟨(R u85 Z1487 85),Z5401,(R u85 Z1487 85),(R u85 Z1487 85)⟩,⟨Z2389,Z6842,Z2389,Z2389⟩,⟨Z3241,Z7384,Z3241,Z3241⟩⟩,⟨⟨Z821,(R Z4746 u8 8),Z821,Z821⟩,⟨(R u91 Z1586 91),(R Z5772 u36 36),(R u91 Z1586 91),(R u91 Z1586 91)⟩,⟨(R Z2562 u54 54),Z6953,(R Z2562 u54 54),(R Z2562 u54 54)⟩,⟨Z3380,Z7695,Z3380,Z3380⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3512,Z7758,(R u65 Z23 65)⟩,⟨Z896,(R (R Z4774 u8 8) u36 36),Z896,Z896⟩,⟨(R Z1653 u88 88),Z5992,(R Z1653 u88 88),(R Z1653 u88 88)⟩,⟨Z2594,Z7008,Z2594,Z2594⟩⟩,⟨⟨(R u37 (R u1 Z207 1) 37),Z3823,(R u37 (R u1 Z207 1) 37),(R u37 (R u1 Z207 1) 37)⟩,⟨(R (R u85 (R Z1093 u69 69) 85) u117 117),(R Z4882 u8 8),(R (R u85 (R Z1093 u69 69) 85) u117 117),(R (R u85 (R Z1093 u69 69) 85) u117 117)⟩,⟨(R u118 (R u101 Z1941 101) 118),Z6336,(R u118 (R u101 Z1941 101) 118),(R u118 (R u101 Z1941 101) 118)⟩,⟨(R (R Z2856 u117 117) u120 120),Z7141,(R (R Z2856 u117 117) u120 120),(R (R Z2856 u117 117) u120 120)⟩⟩,⟨⟨(R (R Z615 u74 74) u108 108),Z4168,(R (R Z615 u74 74) u108 108),(R (R Z615 u74 74) u108 108)⟩,⟨(R u91 Z1381 91),Z5211,(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨(R u37 Z2278 37),Z6730,(R u37 Z2278 37),(R u37 Z2278 37)⟩,⟨Z3089,(R (R Z7264 u10 10) u74 74),Z3089,Z3089⟩⟩,⟨⟨Z757,Z4544,Z757,Z757⟩,⟨Z1516,Z5492,Z1516,Z1516⟩,⟨Z2432,(R (R Z6884 u10 10) u74 74),Z2432,Z2432⟩,⟨(R u56 Z3272 56),Z7452,(R u56 Z3272 56),(R u56 Z3272 56)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3596,Z7789,(R u65 Z64 65)⟩,⟨Z924,(R Z4794 u8 8),Z924,Z924⟩,⟨(R (R Z1735 u36 36) u38 38),(R Z6072 u104 104),(R (R Z1735 u36 36) u38 38),(R (R Z1735 u36 36) u38 38)⟩,⟨Z2646,(R (R Z7037 u10 10) u74 74),Z2646,Z2646⟩⟩,⟨⟨(R Z322 u8 8),Z3875,(R Z322 u8 8),(R Z322 u8 8)⟩,⟨(R u118 Z1141 118),(R Z4956 u36 36),(R u118 Z1141 118),(R u118 Z1141 118)⟩,⟨(R u101 Z1999 101),Z6514,(R u101 Z1999 101),(R u101 Z1999 101)⟩,⟨(R u121 Z2931 121),(R (R Z7173 u10 10) u74 74),(R u121 Z2931 121),(R u121 Z2931 121)⟩⟩,⟨⟨(R Z666 u69 69),Z4284,(R Z666 u69 69),(R Z666 u69 69)⟩,⟨(R u27 Z1398 27),(R Z5342 u36 36),(R u27 Z1398 27),(R u27 Z1398 27)⟩,⟨Z2342,(R (R Z6755 u10 10) u74 74),Z2342,Z2342⟩,⟨(R u121 Z3144 121),Z7293,(R u121 Z3144 121),(R u121 Z3144 121)⟩⟩,⟨⟨Z778,Z4624,Z778,Z778⟩,⟨Z1537,Z5677,Z1537,Z1537⟩,⟨(R u44 Z2448 44),(R (R Z6908 u10 10) u74 74),(R u44 Z2448 44),(R u44 Z2448 44)⟩,⟨Z3296,Z7484,Z3296,Z3296⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3651,Z7836,(R u65 Z125 65)⟩,⟨(R u91 Z973 91),(R (R Z4828 u8 8) u36 36),(R u91 Z973 91),(R u91 Z973 91)⟩,⟨Z1800,Z6166,Z1800,Z1800⟩,⟨Z2683,(R Z7060 u104 104),Z2683,Z2683⟩⟩,⟨⟨(R Z401 u104 104),(R Z4004 u8 8),(R Z401 u104 104),(R Z401 u104 104)⟩,⟨(R u56 (R u24 Z1208 24) 56),Z5039,(R u56 (R u24 Z1208 24) 56),(R u56 (R u24 Z1208 24) 56)⟩,⟨Z2148,Z6588,Z2148,Z2148⟩,⟨(R u57 Z2947 57),(R (R Z7197 u10 10) u74 74),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨Z699,Z4360,Z699,Z699⟩,⟨Z1446,(R Z5377 u36 36),Z1446,Z1446⟩,⟨Z2368,Z6797,Z2368,Z2368⟩,⟨Z3196,(R Z7354 u104 104),Z3196,Z3196⟩⟩,⟨⟨Z809,Z4728,Z809,Z809⟩,⟨Z1553,Z5737,Z1553,Z1553⟩,⟨(R (R Z2487 u104 104) u108 108),Z6935,(R (R Z2487 u104 104) u108 108),(R (R Z2487 u104 104) u108 108)⟩,⟨Z3337,(R Z7540 u104 104),Z3337,Z3337⟩⟩⟩,⟨⟨⟨Z176,Z3750,Z176,Z176⟩,⟨Z1025,(R Z4856 u8 8),Z1025,Z1025⟩,⟨(R (R Z1869 u104 104) u108 108),(R (R Z6220 u10 10) u74 74),(R (R Z1869 u104 104) u108 108),(R (R Z1869 u104 104) u108 108)⟩,⟨(R (R u118 (R Z2800 u117 117) 118) u120 120),Z7093,(R (R u118 (R Z2800 u117 117) 118) u120 120),(R (R u118 (R Z2800 u117 117) 118) u120 120)⟩⟩,⟨⟨(R u91 Z546 91),Z4088,(R u91 Z546 91),(R u91 Z546 91)⟩,⟨Z1325,(R Z5105 u36 36),Z1325,Z1325⟩,⟨(R Z2220 u108 108),Z6698,(R Z2220 u108 108),(R Z2220 u108 108)⟩,⟨(R u121 Z2979 121),(R (R Z7243 u10 10) u74 74),(R u121 Z2979 121),(R u121 Z2979 121)⟩⟩,⟨⟨Z724,Z4448,Z724,Z724⟩,⟨Z1500,Z5431,Z1500,Z1500⟩,⟨Z2404,Z6850,Z2404,Z2404⟩,⟨Z3251,Z7393,Z3251,Z3251⟩⟩,⟨⟨Z825,(R Z4752 u8 8),Z825,Z825⟩,⟨(R u91 Z1596 91),(R Z5780 u36 36),(R u91 Z1596 91),(R u91 Z1596 91)⟩,⟨(R u118 Z2568 118),Z6982,(R u118 Z2568 118),(R u118 Z2568 118)⟩,⟨Z3386,Z7721,Z3386,Z3386⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3563,Z7765,(R u65 Z31 65)⟩,⟨Z906,(R Z4778 u8 8),Z906,Z906⟩,⟨(R Z1657 u88 88),Z6016,(R Z1657 u88 88),(R Z1657 u88 88)⟩,⟨Z2616,(R Z7014 u104 104),Z2616,Z2616⟩⟩,⟨⟨(R (R Z270 u8 8) u38 38),Z3835,(R (R Z270 u8 8) u38 38),(R (R Z270 u8 8) u38 38)⟩,⟨(R u24 Z1107 24),(R Z4891 u8 8),(R u24 Z1107 24),(R u24 Z1107 24)⟩,⟨(R u37 Z1961 37),Z6366,(R u37 Z1961 37),(R u37 Z1961 37)⟩,⟨(R u56 (R u24 Z2868 24) 56),(R Z7148 u104 104),(R u56 (R u24 Z2868 24) 56),(R u56 (R u24 Z2868 24) 56)⟩⟩,⟨⟨Z621,Z4204,Z621,Z621⟩,⟨(R u91 Z1385 91),Z5261,(R u91 Z1385 91),(R u91 Z1385 91)⟩,⟨(R u101 Z2304 101),Z6737,(R u101 Z2304 101),(R u101 Z2304 101)⟩,⟨(R Z3101 u108 108),(R (R (R Z7270 u10 10) u74 74) u104 104),(R Z3101 u108 108),(R Z3101 u108 108)⟩⟩,⟨⟨Z761,(R Z4560 u36 36),Z761,Z761⟩,⟨Z1520,Z5587,Z1520,Z1520⟩,⟨(R u44 Z2436 44),Z6892,(R u44 Z2436 44),(R u44 Z2436 44)⟩,⟨Z3276,(R Z7462 u104 104),Z3276,Z3276⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3619,Z7796,(R u65 Z71 65)⟩,⟨Z930,(R Z4800 u8 8),Z930,Z930⟩,⟨Z1755,Z6088,Z1755,Z1755⟩,⟨Z2651,(R (R Z7043 u10 10) u74 74),Z2651,Z2651⟩⟩,⟨⟨Z334,Z3881,Z334,Z334⟩,⟨(R u85 Z1186 85),Z5004,(R u85 Z1186 85),(R u85 Z1186 85)⟩,⟨(R (R (R Z2033 u8 8) u36 36) u38 38),(R Z6540 u104 104),(R (R (R Z2033 u8 8) u36 36) u38 38),(R (R (R Z2033 u8 8) u36 36) u38 38)⟩,⟨(R u121 Z2935 121),(R (R (R Z7180 u10 10) u74 74) u104 104),(R u121 Z2935 121),(R u121 Z2935 121)⟩⟩,⟨⟨Z671,Z4304,Z671,Z671⟩,⟨(R u27 Z1404 27),Z5354,(R u27 Z1404 27),(R u27 Z1404 27)⟩,⟨(R Z2351 u38 38),(R (R Z6760 u10 10) u74 74),(R Z2351 u38 38),(R Z2351 u38 38)⟩,⟨Z3174,Z7302,Z3174,Z3174⟩⟩,⟨⟨Z787,Z4648,Z787,Z787⟩,⟨Z1541,(R Z5716 u36 36),Z1541,Z1541⟩,⟨(R u44 Z2452 44),(R (R Z6913 u10 10) u74 74),(R u44 Z2452 44),(R u44 Z2452 44)⟩,⟨Z3303,Z7513,Z3303,Z3303⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3690,Z7844,(R u65 Z130 65)⟩,⟨Z989,(R Z4838 u8 8),Z989,Z989⟩,⟨Z1812,(R (R Z6178 u10 10) u74 74),Z1812,Z1812⟩,⟨Z2693,Z7072,Z2693,Z2693⟩⟩,⟨⟨(R (R Z405 u88 88) u104 104),(R Z4020 u8 8),(R (R Z405 u88 88) u104 104),(R (R Z405 u88 88) u104 104)⟩,⟨(R u56 (R u24 Z1216 24) 56),(R Z5078 u36 36),(R u56 (R u24 Z1216 24) 56),(R u56 (R u24 Z1216 24) 56)⟩,⟨(R (R Z2166 u74 74) u108 108),(R Z6606 u104 104),(R (R Z2166 u74 74) u108 108),(R (R Z2166 u74 74) u108 108)⟩,⟨(R u57 Z2951 57),(R (R Z7204 u10 10) u74 74),(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨Z706,Z4380,Z706,Z706⟩,⟨(R Z1469 u21 21),Z5382,(R Z1469 u21 21),(R Z1469 u21 21)⟩,⟨Z2376,Z6804,Z2376,Z2376⟩,⟨Z3200,(R Z7362 u104 104),Z3200,Z3200⟩⟩,⟨⟨Z813,(R Z4735 u8 8),Z813,Z813⟩,⟨(R u27 Z1560 27),(R Z5754 u36 36),(R u27 Z1560 27),(R u27 Z1560 27)⟩,⟨(R u121 Z2516 121),Z6941,(R u121 Z2516 121),(R u121 Z2516 121)⟩,⟨Z3353,Z7555,Z3353,Z3353⟩⟩⟩,⟨⟨⟨Z182,Z3756,Z182,Z182⟩,⟨Z1035,(R (R Z4860 u8 8) u36 36),Z1035,Z1035⟩,⟨(R u101 Z1889 101),Z6254,(R u101 Z1889 101),(R u101 Z1889 101)⟩,⟨(R u118 (R Z2804 u117 117) 118),Z7122,(R u118 (R Z2804 u117 117) 118),(R u118 (R Z2804 u117 117) 118)⟩⟩,⟨⟨(R u91 Z555 91),Z4112,(R u91 Z555 91),(R u91 Z555 91)⟩,⟨Z1344,Z5127,Z1344,Z1344⟩,⟨(R u44 Z2226 44),Z6713,(R u44 Z2226 44),(R u44 Z2226 44)⟩,⟨Z2998,(R (R Z7248 u10 10) u74 74),Z2998,Z2998⟩⟩,⟨⟨Z731,Z4468,Z731,Z731⟩,⟨Z1504,Z5443,Z1504,Z1504⟩,⟨Z2414,(R Z6857 u104 104),Z2414,Z2414⟩,⟨Z3259,(R Z7403 u104 104),Z3259,Z3259⟩⟩,⟨⟨Z829,(R Z4757 u8 8),Z829,Z829⟩,⟨(R u24 Z1620 24),Z5793,(R u24 Z1620 24),(R u24 Z1620 24)⟩,⟨(R u118 Z2574 118),Z6990,(R u118 Z2574 118),(R u118 Z2574 118)⟩,⟨Z3441,Z7736,Z3441,Z3441⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3470,(R Z7743 u104 104),(R u1 Z9 1)⟩,⟨(R u65 Z866 65),(R Z4762 u8 8),(R u65 Z866 65),(R u65 Z866 65)⟩,⟨Z1635,Z5851,Z1635,Z1635⟩,⟨Z2582,Z6997,Z2582,Z2582⟩⟩,⟨⟨Z188,Z3780,Z188,Z188⟩,⟨(R Z1041 u88 88),(R (R Z4866 u8 8) u36 36),(R Z1041 u88 88),(R Z1041 u88 88)⟩,⟨(R u101 Z1898 101),Z6276,(R u101 Z1898 101),(R u101 Z1898 101)⟩,⟨Z2824,Z7131,Z2824,Z2824⟩⟩,⟨⟨(R u44 Z583 44),Z4140,(R u44 Z583 44),(R u44 Z583 44)⟩,⟨(R Z1356 u74 74),(R Z5155 u36 36),(R Z1356 u74 74),(R Z1356 u74 74)⟩,⟨(R u44 Z2235 44),Z6721,(R u44 Z2235 44),(R u44 Z2235 44)⟩,⟨(R u121 (R u91 Z3029 91) 121),(R (R Z7255 u10 10) u74 74),(R u121 (R u91 Z3029 91) 121),(R u121 (R u91 Z3029 91) 121)⟩⟩,⟨⟨Z739,Z4512,Z739,Z739⟩,⟨Z1509,Z5461,Z1509,Z1509⟩,⟨Z2420,Z6870,Z2420,Z2420⟩,⟨Z3265,Z7438,Z3265,Z3265⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3572,(R Z7774 u104 104),(R u1 Z36 1)⟩,⟨Z913,(R Z4785 u8 8),Z913,Z913⟩,⟨(R u101 (R u65 Z1698 65) 101),(R (R Z6034 u10 10) u74 74),(R u101 (R u65 Z1698 65) 101),(R u101 (R u65 Z1698 65) 101)⟩,⟨Z2630,Z7026,Z2630,Z2630⟩⟩,⟨⟨(R Z294 u69 69),Z3861,(R Z294 u69 69),(R Z294 u69 69)⟩,⟨(R u118 (R u85 Z1128 85) 118),Z4914,(R u118 (R u85 Z1128 85) 118),(R u118 (R u85 Z1128 85) 118)⟩,⟨(R u37 Z1972 37),Z6394,(R u37 Z1972 37),(R u37 Z1972 37)⟩,⟨(R u56 (R u24 Z2879 24) 56),Z7162,(R u56 (R u24 Z2879 24) 56),(R u56 (R u24 Z2879 24) 56)⟩⟩,⟨⟨Z647,Z4244,Z647,Z647⟩,⟨(R u91 Z1391 91),Z5292,(R u91 Z1391 91),(R u91 Z1391 91)⟩,⟨(R u101 Z2316 101),Z6744,(R u101 Z2316 101),(R u101 Z2316 101)⟩,⟨(R u57 Z3110 57),(R (R Z7282 u10 10) u74 74),(R u57 Z3110 57),(R u57 Z3110 57)⟩⟩,⟨⟨Z771,(R Z4584 u36 36),Z771,Z771⟩,⟨Z1530,(R Z5608 u36 36),Z1530,Z1530⟩,⟨(R u44 Z2441 44),Z6899,(R u44 Z2441 44),(R u44 Z2441 44)⟩,⟨(R u56 Z3281 56),Z7474,(R u56 Z3281 56),(R u56 Z3281 56)⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3637,(R Z7810 u104 104),(R u1 Z99 1)⟩,⟨Z935,(R Z4806 u8 8),Z935,Z935⟩,⟨Z1763,Z6114,Z1763,Z1763⟩,⟨Z2662,(R (R Z7049 u10 10) u74 74),Z2662,Z2662⟩⟩,⟨⟨(R Z349 u69 69),(R Z3976 u8 8),(R Z349 u69 69),(R Z349 u69 69)⟩,⟨Z1193,(R Z5018 u36 36),Z1193,Z1193⟩,⟨(R u121 Z2106 121),Z6562,(R u121 Z2106 121),(R u121 Z2106 121)⟩,⟨(R u121 Z2940 121),(R (R Z7187 u10 10) u74 74),(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨Z680,Z4324,Z680,Z680⟩,⟨(R u91 Z1424 91),Z5366,(R u91 Z1424 91),(R u91 Z1424 91)⟩,⟨Z2358,Z6770,Z2358,Z2358⟩,⟨(R Z3184 u54 54),Z7311,(R Z3184 u54 54),(R Z3184 u54 54)⟩⟩,⟨⟨(R Z802 u8 8),Z4684,(R Z802 u8 8),(R Z802 u8 8)⟩,⟨Z1546,Z5727,Z1546,Z1546⟩,⟨Z2465,Z6922,Z2465,Z2465⟩,⟨Z3313,Z7526,Z3313,Z3313⟩⟩⟩,⟨⟨⟨(R (R Z164 u8 8) u36 36),Z3726,(R (R Z164 u8 8) u36 36),(R (R Z164 u8 8) u36 36)⟩,⟨(R u24 Z1002 24),(R Z4846 u8 8),(R u24 Z1002 24),(R u24 Z1002 24)⟩,⟨Z1847,(R (R (R Z6201 u10 10) u74 74) u104 104),Z1847,Z1847⟩,⟨(R Z2699 u120 120),Z7080,(R Z2699 u120 120),(R Z2699 u120 120)⟩⟩,⟨⟨(R u65 Z447 65),(R Z4044 u8 8),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R u57 (R u27 Z1269 27) 57),Z5090,(R u57 (R u27 Z1269 27) 57),(R u57 (R u27 Z1269 27) 57)⟩,⟨(R u44 Z2175 44),(R Z6628 u104 104),(R u44 Z2175 44),(R u44 Z2175 44)⟩,⟨(R u57 Z2956 57),(R (R Z7210 u10 10) u74 74),(R u57 Z2956 57),(R u57 Z2956 57)⟩⟩,⟨⟨Z717,Z4412,Z717,Z717⟩,⟨(R u85 Z1481 85),Z5394,(R u85 Z1481 85),(R u85 Z1481 85)⟩,⟨Z2381,Z6835,Z2381,Z2381⟩,⟨Z3211,(R Z7375 u104 104),Z3211,Z3211⟩⟩,⟨⟨Z818,(R Z4742 u8 8),Z818,Z818⟩,⟨(R u91 Z1580 91),(R Z5765 u36 36),(R u91 Z1580 91),(R u91 Z1580 91)⟩,⟨Z2551,Z6949,Z2551,Z2551⟩,⟨Z3375,Z7688,Z3375,Z3375⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3489,Z7754,(R u65 Z19 65)⟩,⟨Z887,(R Z4768 u8 8),Z887,Z887⟩,⟨Z1645,(R (R Z5962 u10 10) u74 74),Z1645,Z1645⟩,⟨(R u118 Z2586 118),Z7003,(R u118 Z2586 118),(R u118 Z2586 118)⟩⟩,⟨⟨Z192,Z3787,Z192,Z192⟩,⟨(R u85 (R Z1089 u69 69) 85),(R Z4874 u8 8),(R u85 (R Z1089 u69 69) 85),(R u85 (R Z1089 u69 69) 85)⟩,⟨(R u101 Z1938 101),(R Z6317 u104 104),(R u101 Z1938 101),(R u101 Z1938 101)⟩,⟨(R (R Z2853 u117 117) u120 120),Z7136,(R (R Z2853 u117 117) u120 120),(R (R Z2853 u117 117) u120 120)⟩⟩,⟨⟨Z608,Z4156,Z608,Z608⟩,⟨(R u91 Z1378 91),(R Z5198 u36 36),(R u91 Z1378 91),(R u91 Z1378 91)⟩,⟨(R u44 (R Z2245 u36 36) 44),Z6726,(R u44 (R Z2245 u36 36) 44),(R u44 (R Z2245 u36 36) 44)⟩,⟨Z3052,(R (R Z7260 u10 10) u74 74),Z3052,Z3052⟩⟩,⟨⟨Z753,Z4528,Z753,Z753⟩,⟨Z1513,(R Z5472 u36 36),Z1513,Z1513⟩,⟨Z2429,Z6877,Z2429,Z2429⟩,⟨(R u56 Z3269 56),Z7448,(R u56 Z3269 56),(R u56 Z3269 56)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3586,Z7785,(R u1 Z42 1)⟩,⟨Z921,(R (R Z4789 u8 8) u36 36),Z921,Z921⟩,⟨Z1732,Z6066,Z1732,Z1732⟩,⟨Z2642,Z7032,Z2642,Z2642⟩⟩,⟨⟨(R Z298 u69 69),Z3868,(R Z298 u69 69),(R Z298 u69 69)⟩,⟨Z1138,Z4945,Z1138,Z1138⟩,⟨(R u101 Z1996 101),Z6496,(R u101 Z1996 101),(R u101 Z1996 101)⟩,⟨(R u57 Z2923 57),Z7168,(R u57 Z2923 57),(R u57 Z2923 57)⟩⟩,⟨⟨Z656,Z4268,Z656,Z656⟩,⟨(R u27 Z1395 27),Z5329,(R u27 Z1395 27),(R u27 Z1395 27)⟩,⟨Z2325,(R (R Z6750 u10 10) u74 74),Z2325,Z2325⟩,⟨(R u121 Z3137 121),(R (R Z7288 u10 10) u74 74),(R u121 Z3137 121),(R u121 Z3137 121)⟩⟩,⟨⟨Z775,Z4604,Z775,Z775⟩,⟨Z1534,Z5655,Z1534,Z1534⟩,⟨Z2445,(R (R Z6903 u10 10) u74 74),Z2445,Z2445⟩,⟨Z3291,Z7479,Z3291,Z3291⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3644,(R Z7817 u104 104),(R u65 Z116 65)⟩,⟨(R u27 Z954 27),(R (R Z4816 u8 8) u36 36),(R u27 Z954 27),(R u27 Z954 27)⟩,⟨(R Z1788 u36 36),(R Z6138 u104 104),(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨Z2677,Z7054,Z2677,Z2677⟩⟩,⟨⟨Z381,(R Z3992 u8 8),Z381,Z381⟩,⟨(R u24 Z1203 24),Z5026,(R u24 Z1203 24),(R u24 Z1203 24)⟩,⟨(R u44 Z2119 44),Z6580,(R u44 Z2119 44),(R u44 Z2119 44)⟩,⟨(R u121 Z2944 121),(R (R Z7193 u10 10) u74 74),(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨Z687,Z4340,Z687,Z687⟩,⟨(R u91 Z1428 91),(R Z5374 u36 36),(R u91 Z1428 91),(R u91 Z1428 91)⟩,⟨Z2365,Z6791,Z2365,Z2365⟩,⟨(R u118 Z3192 118),Z7347,(R u118 Z3192 118),(R u118 Z3192 118)⟩⟩,⟨⟨Z806,Z4704,Z806,Z806⟩,⟨Z1550,Z5733,Z1550,Z1550⟩,⟨(R (R Z2483 u104 104) u108 108),Z6927,(R (R Z2483 u104 104) u108 108),(R (R Z2483 u104 104) u108 108)⟩,⟨Z3317,Z7533,Z3317,Z3317⟩⟩⟩,⟨⟨⟨Z173,Z3745,Z173,Z173⟩,⟨Z1013,(R Z4851 u8 8),Z1013,Z1013⟩,⟨(R (R Z1865 u104 104) u108 108),(R (R Z6210 u10 10) u74 74),(R (R Z1865 u104 104) u108 108),(R (R Z1865 u104 104) u108 108)⟩,⟨(R u118 Z2797 118),(R Z7087 u104 104),(R u118 Z2797 118),(R u118 Z2797 118)⟩⟩,⟨⟨(R u27 Z531 27),Z4064,(R u27 Z531 27),(R u27 Z531 27)⟩,⟨(R u121 (R u91 Z1295 91) 121),Z5095,(R u121 (R u91 Z1295 91) 121),(R u121 (R u91 Z1295 91) 121)⟩,⟨Z2214,Z6682,Z2214,Z2214⟩,⟨(R u121 Z2976 121),(R (R Z7238 u10 10) u74 74),(R u121 Z2976 121),(R u121 Z2976 121)⟩⟩,⟨⟨Z721,Z4428,Z721,Z721⟩,⟨Z1489,Z5402,Z1489,Z1489⟩,⟨Z2392,Z6843,Z2392,Z2392⟩,⟨Z3245,Z7386,Z3245,Z3245⟩⟩,⟨⟨Z822,(R Z4748 u8 8),Z822,Z822⟩,⟨(R u91 Z1590 91),(R Z5773 u36 36),(R u91 Z1590 91),(R u91 Z1590 91)⟩,⟨(R Z2563 u54 54),Z6954,(R Z2563 u54 54),(R Z2563 u54 54)⟩,⟨Z3382,Z7699,Z3382,Z3382⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3545,Z7759,(R u65 Z25 65)⟩,⟨Z898,(R Z4775 u8 8),Z898,Z898⟩,⟨(R Z1654 u88 88),Z5994,(R Z1654 u88 88),(R Z1654 u88 88)⟩,⟨Z2600,(R Z7010 u104 104),Z2600,Z2600⟩⟩,⟨⟨(R u37 (R u1 Z212 1) 37),Z3828,(R u37 (R u1 Z212 1) 37),(R u37 (R u1 Z212 1) 37)⟩,⟨(R (R u85 (R Z1094 u69 69) 85) u117 117),(R Z4886 u8 8),(R (R u85 (R Z1094 u69 69) 85) u117 117),(R (R u85 (R Z1094 u69 69) 85) u117 117)⟩,⟨Z1958,Z6348,Z1958,Z1958⟩,⟨(R Z2858 u117 117),Z7144,(R Z2858 u117 117),(R Z2858 u117 117)⟩⟩,⟨⟨(R Z616 u108 108),Z4172,(R Z616 u108 108),(R Z616 u108 108)⟩,⟨(R u91 Z1382 91),Z5214,(R u91 Z1382 91),(R u91 Z1382 91)⟩,⟨(R u37 Z2285 37),(R (R Z6731 u10 10) u74 74),(R u37 Z2285 37),(R u37 Z2285 37)⟩,⟨Z3096,(R (R (R Z7266 u10 10) u74 74) u104 104),Z3096,Z3096⟩⟩,⟨⟨Z758,Z4548,Z758,Z758⟩,⟨Z1517,Z5493,Z1517,Z1517⟩,⟨Z2433,Z6886,Z2433,Z2433⟩,⟨(R u56 Z3273 56),(R Z7453 u104 104),(R u56 Z3273 56),(R u56 Z3273 56)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3603,Z7790,(R u65 Z65 65)⟩,⟨Z925,(R Z4796 u8 8),Z925,Z925⟩,⟨(R Z1737 u38 38),Z6080,(R Z1737 u38 38),(R Z1737 u38 38)⟩,⟨Z2647,(R (R Z7038 u10 10) u74 74),Z2647,Z2647⟩⟩,⟨⟨(R Z323 u8 8),Z3876,(R Z323 u8 8),(R Z323 u8 8)⟩,⟨Z1148,Z4959,Z1148,Z1148⟩,⟨(R u101 Z2000 101),Z6526,(R u101 Z2000 101),(R u101 Z2000 101)⟩,⟨(R u121 Z2932 121),(R (R Z7174 u10 10) u74 74),(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨(R Z668 u69 69),Z4288,(R Z668 u69 69),(R Z668 u69 69)⟩,⟨(R u27 Z1400 27),Z5345,(R u27 Z1400 27),(R u27 Z1400 27)⟩,⟨Z2345,(R (R (R Z6756 u10 10) u74 74) u104 104),Z2345,Z2345⟩,⟨(R u121 Z3150 121),Z7296,(R u121 Z3150 121),(R u121 Z3150 121)⟩⟩,⟨⟨Z780,Z4632,Z780,Z780⟩,⟨Z1538,(R Z5708 u36 36),Z1538,Z1538⟩,⟨Z2449,(R (R (R Z6909 u10 10) u74 74) u104 104),Z2449,Z2449⟩,⟨Z3297,Z7485,Z3297,Z3297⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3661,Z7838,(R u65 Z126 65)⟩,⟨(R u91 Z977 91),(R Z4831 u8 8),(R u91 Z977 91),(R u91 Z977 91)⟩,⟨Z1801,Z6168,Z1801,Z1801⟩,⟨Z2687,Z7064,Z2687,Z2687⟩⟩,⟨⟨(R (R Z402 u88 88) u104 104),(R Z4008 u8 8),(R (R Z402 u88 88) u104 104),(R (R Z402 u88 88) u104 104)⟩,⟨(R u56 (R u24 Z1210 24) 56),Z5040,(R u56 (R u24 Z1210 24) 56),(R u56 (R u24 Z1210 24) 56)⟩,⟨Z2160,Z6594,Z2160,Z2160⟩,⟨(R u57 Z2948 57),(R (R Z7198 u10 10) u74 74),(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨Z700,Z4364,Z700,Z700⟩,⟨Z1447,(R Z5379 u36 36),Z1447,Z1447⟩,⟨Z2369,(R Z6798 u104 104),Z2369,Z2369⟩,⟨Z3197,Z7357,Z3197,Z3197⟩⟩,⟨⟨Z810,Z4732,Z810,Z810⟩,⟨(R u27 Z1554 27),Z5750,(R u27 Z1554 27),(R u27 Z1554 27)⟩,⟨Z2488,Z6936,Z2488,Z2488⟩,⟨Z3339,(R Z7541 u104 104),Z3339,Z3339⟩⟩⟩,⟨⟨⟨Z179,Z3752,Z179,Z179⟩,⟨Z1029,(R Z4857 u8 8),Z1029,Z1029⟩,⟨(R (R Z1870 u104 104) u108 108),(R (R Z6226 u10 10) u74 74),(R (R Z1870 u104 104) u108 108),(R (R Z1870 u104 104) u108 108)⟩,⟨(R (R u118 (R Z2801 u117 117) 118) u120 120),Z7094,(R (R u118 (R Z2801 u117 117) 118) u120 120),(R (R u118 (R Z2801 u117 117) 118) u120 120)⟩⟩,⟨⟨(R u91 Z548 91),Z4092,(R u91 Z548 91),(R u91 Z548 91)⟩,⟨Z1329,Z5115,Z1329,Z1329⟩,⟨(R Z2221 u108 108),Z6700,(R Z2221 u108 108),(R Z2221 u108 108)⟩,⟨(R u121 Z2980 121),(R (R Z7244 u10 10) u74 74),(R u121 Z2980 121),(R u121 Z2980 121)⟩⟩,⟨⟨Z726,Z4452,Z726,Z726⟩,⟨Z1501,Z5432,Z1501,Z1501⟩,⟨Z2406,Z6851,Z2406,Z2406⟩,⟨Z3252,Z7394,Z3252,Z3252⟩⟩,⟨⟨Z826,(R Z4753 u8 8),Z826,Z826⟩,⟨(R u91 Z1597 91),(R Z5787 u36 36),(R u91 Z1597 91),(R u91 Z1597 91)⟩,⟨Z2570,Z6983,Z2570,Z2570⟩,⟨Z3390,Z7728,Z3390,Z3390⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3564,Z7768,(R u65 Z32 65)⟩,⟨Z907,(R Z4781 u8 8),Z907,Z907⟩,⟨(R Z1658 u88 88),Z6022,(R Z1658 u88 88),(R Z1658 u88 88)⟩,⟨Z2619,(R Z7015 u104 104),Z2619,Z2619⟩⟩,⟨⟨(R (R Z271 u8 8) u38 38),Z3854,(R (R Z271 u8 8) u38 38),(R (R Z271 u8 8) u38 38)⟩,⟨(R u24 Z1109 24),(R Z4901 u8 8),(R u24 Z1109 24),(R u24 Z1109 24)⟩,⟨(R u37 Z1962 37),(R Z6370 u104 104),(R u37 Z1962 37),(R u37 Z1962 37)⟩,⟨(R u56 (R u24 Z2869 24) 56),(R Z7151 u104 104),(R u56 (R u24 Z2869 24) 56),(R u56 (R u24 Z2869 24) 56)⟩⟩,⟨⟨Z640,Z4212,Z640,Z640⟩,⟨(R u91 Z1387 91),(R Z5276 u36 36),(R u91 Z1387 91),(R u91 Z1387 91)⟩,⟨(R u101 Z2307 101),Z6738,(R u101 Z2307 101),(R u101 Z2307 101)⟩,⟨(R Z3102 u108 108),(R (R (R Z7271 u10 10) u74 74) u104 104),(R Z3102 u108 108),(R Z3102 u108 108)⟩⟩,⟨⟨Z763,(R Z4564 u36 36),Z763,Z763⟩,⟨Z1526,Z5596,Z1526,Z1526⟩,⟨Z2437,(R Z6893 u104 104),Z2437,Z2437⟩,⟨Z3277,(R Z7463 u104 104),Z3277,Z3277⟩⟩⟩,⟨⟨⟨(R Z87 u74 74),Z3620,(R Z7803 u104 104),(R Z87 u74 74)⟩,⟨Z931,(R Z4801 u8 8),Z931,Z931⟩,⟨Z1758,Z6094,Z1758,Z1758⟩,⟨(R u56 Z2652 56),(R (R Z7044 u10 10) u74 74),(R u56 Z2652 56),(R u56 Z2652 56)⟩⟩,⟨⟨Z335,Z3882,Z335,Z335⟩,⟨(R u85 Z1187 85),Z5005,(R u85 Z1187 85),(R u85 Z1187 85)⟩,⟨(R u121 Z2093 121),Z6550,(R u121 Z2093 121),(R u121 Z2093 121)⟩,⟨(R u121 Z2936 121),(R (R Z7182 u10 10) u74 74),(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩,⟨⟨Z673,Z4308,Z673,Z673⟩,⟨Z1420,Z5356,Z1420,Z1420⟩,⟨(R Z2353 u38 38),(R (R Z6762 u10 10) u74 74),(R Z2353 u38 38),(R Z2353 u38 38)⟩,⟨(R Z3179 u54 54),Z7303,(R Z3179 u54 54),(R Z3179 u54 54)⟩⟩,⟨⟨Z789,Z4656,Z789,Z789⟩,⟨Z1542,Z5717,Z1542,Z1542⟩,⟨(R u44 Z2453 44),(R (R Z6915 u10 10) u74 74),(R u44 Z2453 44),(R u44 Z2453 44)⟩,⟨Z3306,Z7516,Z3306,Z3306⟩⟩⟩,⟨⟨⟨Z139,Z3691,Z7845,Z139⟩,⟨(R u24 Z990 24),(R (R Z4839 u8 8) u36 36),(R u24 Z990 24),(R u24 Z990 24)⟩,⟨Z1813,(R (R Z6190 u10 10) u74 74),Z1813,Z1813⟩,⟨(R Z2694 u120 120),(R Z7074 u104 104),(R Z2694 u120 120),(R Z2694 u120 120)⟩⟩,⟨⟨(R u1 Z417 1),(R Z4024 u8 8),(R u1 Z417 1),(R u1 Z417 1)⟩,⟨(R u56 (R u24 Z1219 24) 56),Z5081,(R u56 (R u24 Z1219 24) 56),(R u56 (R u24 Z1219 24) 56)⟩,⟨(R (R Z2167 u74 74) u108 108),(R Z6608 u104 104),(R (R Z2167 u74 74) u108 108),(R (R Z2167 u74 74) u108 108)⟩,⟨(R u57 Z2952 57),(R (R Z7205 u10 10) u74 74),(R u57 Z2952 57),(R u57 Z2952 57)⟩⟩,⟨⟨Z707,(R Z4384 u36 36),Z707,Z707⟩,⟨Z1470,Z5383,Z1470,Z1470⟩,⟨Z2377,Z6805,Z2377,Z2377⟩,⟨(R u118 Z3201 118),Z7366,(R u118 Z3201 118),(R u118 Z3201 118)⟩⟩,⟨⟨Z814,(R Z4736 u8 8),Z814,Z814⟩,⟨(R u27 Z1565 27),(R Z5758 u36 36),(R u27 Z1565 27),(R u27 Z1565 27)⟩,⟨(R u121 Z2523 121),Z6942,(R u121 Z2523 121),(R u121 Z2523 121)⟩,⟨Z3357,Z7556,Z3357,Z3357⟩⟩⟩,⟨⟨⟨Z184,Z3757,Z184,Z184⟩,⟨(R Z1036 u88 88),(R (R Z4861 u8 8) u36 36),(R Z1036 u88 88),(R Z1036 u88 88)⟩,⟨(R u101 Z1890 101),Z6258,(R u101 Z1890 101),(R u101 Z1890 101)⟩,⟨Z2806,Z7124,Z2806,Z2806⟩⟩,⟨⟨(R u91 Z557 91),Z4116,(R u91 Z557 91),(R u91 Z557 91)⟩,⟨Z1348,(R Z5138 u36 36),Z1348,Z1348⟩,⟨(R u44 Z2227 44),(R (R Z6714 u10 10) u74 74),(R u44 Z2227 44),(R u44 Z2227 44)⟩,⟨(R u57 (R u27 Z3003 27) 57),(R (R (R Z7249 u10 10) u74 74) u104 104),(R u57 (R u27 Z3003 27) 57),(R u57 (R u27 Z3003 27) 57)⟩⟩,⟨⟨Z732,Z4472,Z732,Z732⟩,⟨Z1505,Z5452,Z1505,Z1505⟩,⟨Z2415,(R Z6858 u104 104),Z2415,Z2415⟩,⟨Z3260,Z7405,Z3260,Z3260⟩⟩,⟨⟨Z830,(R (R Z4758 u8 8) u36 36),Z830,Z830⟩,⟨(R u24 Z1621 24),Z5799,(R u24 Z1621 24),(R u24 Z1621 24)⟩,⟨(R u118 Z2578 118),Z6992,(R u118 Z2578 118),(R u118 Z2578 118)⟩,⟨Z3443,Z7737,Z3443,Z3443⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),Z3471,(R Z7744 u104 104),(R u1 Z10 1)⟩,⟨(R u85 (R u65 Z868 65) 85),(R Z4763 u8 8),(R u85 (R u65 Z868 65) 85),(R u85 (R u65 Z868 65) 85)⟩,⟨Z1636,Z5852,Z1636,Z1636⟩,⟨Z2583,Z6999,Z2583,Z2583⟩⟩,⟨⟨Z189,Z3783,Z189,Z189⟩,⟨(R u85 Z1069 85),(R (R Z4867 u8 8) u36 36),(R u85 Z1069 85),(R u85 Z1069 85)⟩,⟨(R (R u101 (R Z1904 u69 69) 101) u117 117),Z6280,(R (R u101 (R Z1904 u69 69) 101) u117 117),(R (R u101 (R Z1904 u69 69) 101) u117 117)⟩,⟨Z2849,Z7132,Z2849,Z2849⟩⟩,⟨⟨(R u44 Z584 44),Z4144,(R u44 Z584 44),(R u44 Z584 44)⟩,⟨(R Z1357 u74 74),(R Z5156 u36 36),(R Z1357 u74 74),(R Z1357 u74 74)⟩,⟨(R u44 Z2236 44),Z6722,(R u44 Z2236 44),(R u44 Z2236 44)⟩,⟨(R u121 (R u91 Z3038 91) 121),(R (R Z7256 u10 10) u74 74),(R u121 (R u91 Z3038 91) 121),(R u121 (R u91 Z3038 91) 121)⟩⟩,⟨⟨Z747,(R Z4516 u36 36),Z747,Z747⟩,⟨Z1510,Z5462,Z1510,Z1510⟩,⟨Z2424,Z6872,Z2424,Z2424⟩,⟨(R u56 Z3266 56),Z7440,(R u56 Z3266 56),(R u56 Z3266 56)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3574,(R Z7775 u104 104),(R u1 Z38 1)⟩,⟨Z916,(R Z4786 u8 8),Z916,Z916⟩,⟨(R u101 (R u65 Z1703 65) 101),(R (R Z6035 u10 10) u74 74),(R u101 (R u65 Z1703 65) 101),(R u101 (R u65 Z1703 65) 101)⟩,⟨Z2632,Z7027,Z2632,Z2632⟩⟩,⟨⟨(R Z295 u69 69),Z3862,(R Z295 u69 69),(R Z295 u69 69)⟩,⟨(R u85 Z1129 85),(R Z4942 u36 36),(R u85 Z1129 85),(R u85 Z1129 85)⟩,⟨(R u37 Z1973 37),Z6398,(R u37 Z1973 37),(R u37 Z1973 37)⟩,⟨(R u56 (R Z2880 u54 54) 56),Z7163,(R u56 (R Z2880 u54 54) 56),(R u56 (R Z2880 u54 54) 56)⟩⟩,⟨⟨Z648,Z4252,Z648,Z648⟩,⟨(R u91 Z1392 91),Z5316,(R u91 Z1392 91),(R u91 Z1392 91)⟩,⟨(R u101 Z2317 101),Z6747,(R u101 Z2317 101),(R u101 Z2317 101)⟩,⟨(R u57 Z3112 57),(R (R Z7283 u10 10) u74 74),(R u57 Z3112 57),(R u57 Z3112 57)⟩⟩,⟨⟨Z772,(R Z4588 u36 36),Z772,Z772⟩,⟨Z1531,(R Z5610 u36 36),Z1531,Z1531⟩,⟨(R u44 Z2442 44),Z6900,(R u44 Z2442 44),(R u44 Z2442 44)⟩,⟨(R u56 Z3282 56),Z7475,(R u56 Z3282 56),(R u56 Z3282 56)⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3639,(R Z7811 u104 104),(R u1 Z101 1)⟩,⟨Z936,(R Z4808 u8 8),Z936,Z936⟩,⟨Z1765,Z6126,Z1765,Z1765⟩,⟨(R u56 Z2665 56),(R (R Z7051 u10 10) u74 74),(R u56 Z2665 56),(R u56 Z2665 56)⟩⟩,⟨⟨(R Z350 u69 69),(R Z3980 u8 8),(R Z350 u69 69),(R Z350 u69 69)⟩,⟨Z1194,(R Z5020 u36 36),Z1194,Z1194⟩,⟨(R u121 Z2109 121),Z6564,(R u121 Z2109 121),(R u121 Z2109 121)⟩,⟨(R u121 Z2941 121),(R (R Z7188 u10 10) u74 74),(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩,⟨⟨Z681,Z4328,Z681,Z681⟩,⟨(R u91 Z1425 91),Z5370,(R u91 Z1425 91),(R u91 Z1425 91)⟩,⟨Z2359,Z6773,Z2359,Z2359⟩,⟨(R u118 Z3186 118),(R Z7312 u104 104),(R u118 Z3186 118),(R u118 Z3186 118)⟩⟩,⟨⟨(R Z803 u8 8),Z4688,(R Z803 u8 8),(R Z803 u8 8)⟩,⟨Z1547,Z5729,Z1547,Z1547⟩,⟨Z2471,Z6923,Z2471,Z2471⟩,⟨(R Z3314 u120 120),Z7529,(R Z3314 u120 120),(R Z3314 u120 120)⟩⟩⟩,⟨⟨⟨(R (R Z166 u8 8) u36 36),Z3729,(R (R Z166 u8 8) u36 36),(R (R Z166 u8 8) u36 36)⟩,⟨Z1003,(R Z4847 u8 8),Z1003,Z1003⟩,⟨Z1848,(R (R (R Z6202 u10 10) u74 74) u104 104),Z1848,Z1848⟩,⟨(R u37 Z2714 37),Z7081,(R u37 Z2714 37),(R u37 Z2714 37)⟩⟩,⟨⟨(R u65 Z450 65),(R Z4048 u8 8),(R u65 Z450 65),(R u65 Z450 65)⟩,⟨(R u57 (R u27 Z1270 27) 57),Z5091,(R u57 (R u27 Z1270 27) 57),(R u57 (R u27 Z1270 27) 57)⟩,⟨Z2207,Z6660,Z2207,Z2207⟩,⟨(R u121 Z2973 121),(R (R Z7211 u10 10) u74 74),(R u121 Z2973 121),(R u121 Z2973 121)⟩⟩,⟨⟨(R Z718 u74 74),Z4416,(R Z718 u74 74),(R Z718 u74 74)⟩,⟨(R u85 Z1482 85),Z5397,(R u85 Z1482 85),(R u85 Z1482 85)⟩,⟨Z2382,Z6839,Z2382,Z2382⟩,⟨Z3233,(R Z7376 u104 104),Z3233,Z3233⟩⟩,⟨⟨Z819,(R Z4743 u8 8),Z819,Z819⟩,⟨(R u91 Z1584 91),(R Z5767 u36 36),(R u91 Z1584 91),(R u91 Z1584 91)⟩,⟨Z2557,Z6950,Z2557,Z2557⟩,⟨Z3376,Z7691,Z3376,Z3376⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3491,Z7755,(R u65 Z21 65)⟩,⟨Z892,(R Z4769 u8 8),Z892,Z892⟩,⟨Z1648,Z5976,Z1648,Z1648⟩,⟨Z2587,Z7004,Z2587,Z2587⟩⟩,⟨⟨Z193,Z3792,Z193,Z193⟩,⟨(R (R u85 (R Z1091 u69 69) 85) u117 117),(R Z4876 u8 8),(R (R u85 (R Z1091 u69 69) 85) u117 117),(R (R u85 (R Z1091 u69 69) 85) u117 117)⟩,⟨(R u118 (R u101 Z1939 101) 118),(R Z6318 u104 104),(R u118 (R u101 Z1939 101) 118),(R u118 (R u101 Z1939 101) 118)⟩,⟨(R (R Z2854 u117 117) u120 120),Z7139,(R (R Z2854 u117 117) u120 120),(R (R Z2854 u117 117) u120 120)⟩⟩,⟨⟨(R (R Z613 u74 74) u108 108),Z4160,(R (R Z613 u74 74) u108 108),(R (R Z613 u74 74) u108 108)⟩,⟨(R u91 Z1379 91),Z5199,(R u91 Z1379 91),(R u91 Z1379 91)⟩,⟨(R u44 (R Z2249 u36 36) 44),Z6727,(R u44 (R Z2249 u36 36) 44),(R u44 (R Z2249 u36 36) 44)⟩,⟨(R u44 Z3069 44),(R (R Z7261 u10 10) u74 74),(R u44 Z3069 44),(R u44 Z3069 44)⟩⟩,⟨⟨Z754,Z4532,Z754,Z754⟩,⟨Z1514,Z5481,Z1514,Z1514⟩,⟨Z2430,Z6880,Z2430,Z2430⟩,⟨Z3270,Z7449,Z3270,Z3270⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3589,Z7786,(R u1 Z45 1)⟩,⟨Z922,(R Z4792 u8 8),Z922,Z922⟩,⟨(R (R Z1733 u36 36) u38 38),Z6068,(R (R Z1733 u36 36) u38 38),(R (R Z1733 u36 36) u38 38)⟩,⟨Z2644,Z7033,Z2644,Z2644⟩⟩,⟨⟨Z300,Z3873,Z300,Z300⟩,⟨(R u118 Z1139 118),Z4949,(R u118 Z1139 118),(R u118 Z1139 118)⟩,⟨(R u101 Z1997 101),Z6500,(R u101 Z1997 101),(R u101 Z1997 101)⟩,⟨(R u57 Z2929 57),Z7169,(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨Z660,Z4272,Z660,Z660⟩,⟨(R u27 Z1396 27),(R Z5330 u36 36),(R u27 Z1396 27),(R u27 Z1396 27)⟩,⟨Z2329,(R (R Z6753 u10 10) u74 74),Z2329,Z2329⟩,⟨(R u121 Z3138 121),(R (R Z7289 u10 10) u74 74),(R u121 Z3138 121),(R u121 Z3138 121)⟩⟩,⟨⟨Z776,Z4612,Z776,Z776⟩,⟨Z1535,Z5661,Z1535,Z1535⟩,⟨(R u44 Z2446 44),(R (R Z6906 u10 10) u74 74),(R u44 Z2446 44),(R u44 Z2446 44)⟩,⟨Z3293,Z7481,Z3293,Z3293⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3645,Z7833,(R u65 Z117 65)⟩,⟨(R u91 Z967 91),(R Z4826 u8 8),(R u91 Z967 91),(R u91 Z967 91)⟩,⟨(R Z1789 u36 36),Z6150,(R Z1789 u36 36),(R Z1789 u36 36)⟩,⟨Z2681,Z7058,Z2681,Z2681⟩⟩,⟨⟨Z384,(R Z3996 u8 8),Z384,Z384⟩,⟨(R u56 (R u24 Z1205 24) 56),Z5029,(R u56 (R u24 Z1205 24) 56),(R u56 (R u24 Z1205 24) 56)⟩,⟨(R u44 Z2128 44),Z6584,(R u44 Z2128 44),(R u44 Z2128 44)⟩,⟨(R u121 Z2945 121),(R (R (R Z7194 u10 10) u74 74) u104 104),(R u121 Z2945 121),(R u121 Z2945 121)⟩⟩,⟨⟨Z691,Z4344,Z691,Z691⟩,⟨(R u91 Z1429 91),(R Z5375 u36 36),(R u91 Z1429 91),(R u91 Z1429 91)⟩,⟨Z2366,Z6795,Z2366,Z2366⟩,⟨(R u118 Z3193 118),Z7349,(R u118 Z3193 118),(R u118 Z3193 118)⟩⟩,⟨⟨Z807,Z4708,Z807,Z807⟩,⟨Z1551,Z5735,Z1551,Z1551⟩,⟨(R Z2485 u104 104),Z6928,(R Z2485 u104 104),(R Z2485 u104 104)⟩,⟨Z3319,Z7534,Z3319,Z3319⟩⟩⟩,⟨⟨⟨Z174,Z3746,Z174,Z174⟩,⟨Z1018,(R Z4852 u8 8),Z1018,Z1018⟩,⟨(R (R Z1866 u104 104) u108 108),(R (R Z6214 u10 10) u74 74),(R (R Z1866 u104 104) u108 108),(R (R Z1866 u104 104) u108 108)⟩,⟨(R u118 Z2798 118),Z7089,(R u118 Z2798 118),(R u118 Z2798 118)⟩⟩,⟨⟨(R u91 Z541 91),Z4080,(R u91 Z541 91),(R u91 Z541 91)⟩,⟨(R u121 (R u91 Z1296 91) 121),Z5097,(R u121 (R u91 Z1296 91) 121),(R u121 (R u91 Z1296 91) 121)⟩,⟨(R Z2217 u108 108),Z6688,(R Z2217 u108 108),(R Z2217 u108 108)⟩,⟨(R u121 Z2977 121),(R (R (R Z7240 u10 10) u74 74) u104 104),(R u121 Z2977 121),(R u121 Z2977 121)⟩⟩,⟨⟨(R Z722 u74 74),(R Z4432 u36 36),(R Z722 u74 74),(R Z722 u74 74)⟩,⟨(R u85 Z1493 85),Z5415,(R u85 Z1493 85),(R u85 Z1493 85)⟩,⟨Z2401,Z6844,Z2401,Z2401⟩,⟨Z3246,Z7388,Z3246,Z3246⟩⟩,⟨⟨Z823,(R Z4749 u8 8),Z823,Z823⟩,⟨(R u91 Z1591 91),(R Z5776 u36 36),(R u91 Z1591 91),(R u91 Z1591 91)⟩,⟨(R Z2564 u54 54),Z6957,(R Z2564 u54 54),(R Z2564 u54 54)⟩,⟨Z3384,Z7701,Z3384,Z3384⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3546,Z7761,(R u65 Z26 65)⟩,⟨Z901,(R Z4776 u8 8),Z901,Z901⟩,⟨Z1655,Z6008,Z1655,Z1655⟩,⟨Z2604,(R Z7011 u104 104),Z2604,Z2604⟩⟩,⟨⟨Z247,Z3829,Z247,Z247⟩,⟨Z1095,(R Z4887 u8 8),Z1095,Z1095⟩,⟨(R u37 Z1959 37),Z6362,(R u37 Z1959 37),(R u37 Z1959 37)⟩,⟨(R u56 Z2865 56),(R Z7146 u104 104),(R u56 Z2865 56),(R u56 Z2865 56)⟩⟩,⟨⟨(R (R Z617 u74 74) u108 108),Z4180,(R (R Z617 u74 74) u108 108),(R (R Z617 u74 74) u108 108)⟩,⟨(R u91 Z1383 91),Z5215,(R u91 Z1383 91),(R u91 Z1383 91)⟩,⟨(R u37 Z2290 37),Z6733,(R u37 Z2290 37),(R u37 Z2290 37)⟩,⟨(R Z3099 u108 108),(R (R (R Z7267 u10 10) u74 74) u104 104),(R Z3099 u108 108),(R Z3099 u108 108)⟩⟩,⟨⟨Z759,Z4552,Z759,Z759⟩,⟨Z1518,Z5507,Z1518,Z1518⟩,⟨Z2434,Z6887,Z2434,Z2434⟩,⟨Z3274,Z7457,Z3274,Z3274⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3613,Z7792,(R u65 Z67 65)⟩,⟨Z927,(R Z4797 u8 8),Z927,Z927⟩,⟨Z1749,Z6082,Z1749,Z1749⟩,⟨(R u56 Z2648 56),(R (R Z7039 u10 10) u74 74),(R u56 Z2648 56),(R u56 Z2648 56)⟩⟩,⟨⟨(R Z324 u8 8),Z3879,(R Z324 u8 8),(R Z324 u8 8)⟩,⟨(R u24 Z1154 24),(R Z4981 u36 36),(R u24 Z1154 24),(R u24 Z1154 24)⟩,⟨(R Z2009 u104 104),Z6536,(R Z2009 u104 104),(R Z2009 u104 104)⟩,⟨(R u121 Z2933 121),(R (R Z7177 u10 10) u74 74),(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨(R Z669 u69 69),Z4292,(R Z669 u69 69),(R Z669 u69 69)⟩,⟨(R u27 Z1401 27),Z5352,(R u27 Z1401 27),(R u27 Z1401 27)⟩,⟨Z2348,(R (R Z6758 u10 10) u74 74),Z2348,Z2348⟩,⟨(R Z3155 u117 117),(R Z7299 u104 104),(R Z3155 u117 117),(R Z3155 u117 117)⟩⟩,⟨⟨Z783,Z4640,Z783,Z783⟩,⟨Z1539,(R Z5710 u36 36),Z1539,Z1539⟩,⟨Z2450,(R (R Z6911 u10 10) u74 74),Z2450,Z2450⟩,⟨Z3300,Z7488,Z3300,Z3300⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3663,Z7839,(R u65 Z127 65)⟩,⟨(R u91 Z979 91),(R Z4833 u8 8),(R u91 Z979 91),(R u91 Z979 91)⟩,⟨Z1808,(R (R Z6170 u10 10) u74 74),Z1808,Z1808⟩,⟨Z2688,Z7068,Z2688,Z2688⟩⟩,⟨⟨(R (R Z403 u88 88) u104 104),(R (R Z4012 u8 8) u36 36),(R (R Z403 u88 88) u104 104),(R (R Z403 u88 88) u104 104)⟩,⟨(R u24 Z1212 24),Z5074,(R u24 Z1212 24),(R u24 Z1212 24)⟩,⟨(R Z2164 u108 108),Z6596,(R Z2164 u108 108),(R Z2164 u108 108)⟩,⟨(R u57 Z2949 57),(R (R Z7200 u10 10) u74 74),(R u57 Z2949 57),(R u57 Z2949 57)⟩⟩,⟨⟨Z701,Z4368,Z701,Z701⟩,⟨Z1450,(R Z5380 u36 36),Z1450,Z1450⟩,⟨Z2371,Z6800,Z2371,Z2371⟩,⟨(R u118 Z3198 118),Z7358,(R u118 Z3198 118),(R u118 Z3198 118)⟩⟩,⟨⟨Z811,(R Z4733 u8 8),Z811,Z811⟩,⟨(R u27 Z1558 27),Z5751,(R u27 Z1558 27),(R u27 Z1558 27)⟩,⟨(R u57 Z2490 57),(R Z6938 u104 104),(R u57 Z2490 57),(R u57 Z2490 57)⟩,⟨Z3351,(R Z7545 u104 104),Z3351,Z3351⟩⟩⟩,⟨⟨⟨Z180,Z3753,Z180,Z180⟩,⟨Z1030,(R Z4858 u8 8),Z1030,Z1030⟩,⟨(R u37 Z1879 37),(R (R Z6228 u10 10) u74 74),(R u37 Z1879 37),(R u37 Z1879 37)⟩,⟨(R (R u118 (R Z2802 u117 117) 118) u120 120),Z7118,(R (R u118 (R Z2802 u117 117) 118) u120 120),(R (R u118 (R Z2802 u117 117) 118) u120 120)⟩⟩,⟨⟨(R u91 Z550 91),Z4096,(R u91 Z550 91),(R u91 Z550 91)⟩,⟨(R Z1330 u10 10),Z5116,(R Z1330 u10 10),(R Z1330 u10 10)⟩,⟨Z2222,Z6710,Z2222,Z2222⟩,⟨(R u121 Z2981 121),(R (R Z7246 u10 10) u74 74),(R u121 Z2981 121),(R u121 Z2981 121)⟩⟩,⟨⟨Z728,Z4460,Z728,Z728⟩,⟨Z1502,Z5436,Z1502,Z1502⟩,⟨Z2411,Z6852,Z2411,Z2411⟩,⟨Z3257,Z7400,Z3257,Z3257⟩⟩,⟨⟨Z827,(R Z4755 u8 8),Z827,Z827⟩,⟨(R u91 Z1598 91),(R Z5788 u36 36),(R u91 Z1598 91),(R u91 Z1598 91)⟩,⟨Z2571,Z6986,Z2571,Z2571⟩,⟨Z3403,(R Z7733 u104 104),Z3403,Z3403⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z3568,(R Z7770 u104 104),(R u65 Z33 65)⟩,⟨Z908,(R Z4782 u8 8),Z908,Z908⟩,⟨(R u37 (R u1 Z1666 1) 37),Z6026,(R u37 (R u1 Z1666 1) 37),(R u37 (R u1 Z1666 1) 37)⟩,⟨Z2621,Z7022,Z2621,Z2621⟩⟩,⟨⟨(R Z272 u38 38),Z3858,(R Z272 u38 38),(R Z272 u38 38)⟩,⟨Z1112,(R Z4902 u8 8),Z1112,Z1112⟩,⟨(R u37 Z1969 37),Z6380,(R u37 Z1969 37),(R u37 Z1969 37)⟩,⟨(R u56 Z2876 56),Z7158,(R u56 Z2876 56),(R u56 Z2876 56)⟩⟩,⟨⟨Z642,Z4220,Z642,Z642⟩,⟨(R u91 Z1388 91),Z5277,(R u91 Z1388 91),(R u91 Z1388 91)⟩,⟨(R u101 Z2310 101),Z6739,(R u101 Z2310 101),(R u101 Z2310 101)⟩,⟨(R Z3103 u108 108),(R (R Z7278 u10 10) u74 74),(R Z3103 u108 108),(R Z3103 u108 108)⟩⟩,⟨⟨Z765,(R Z4568 u36 36),Z765,Z765⟩,⟨Z1527,Z5600,Z1527,Z1527⟩,⟨Z2438,Z6895,Z2438,Z2438⟩,⟨(R u56 Z3278 56),(R Z7464 u104 104),(R u56 Z3278 56),(R u56 Z3278 56)⟩⟩⟩,⟨⟨⟨Z88,Z3632,(R Z7804 u104 104),Z88⟩,⟨Z932,(R Z4802 u8 8),Z932,Z932⟩,⟨Z1759,Z6098,Z1759,Z1759⟩,⟨(R u56 Z2654 56),(R (R (R Z7045 u10 10) u74 74) u104 104),(R u56 Z2654 56),(R u56 Z2654 56)⟩⟩,⟨⟨Z336,Z3883,Z336,Z336⟩,⟨(R u85 Z1188 85),(R Z5012 u36 36),(R u85 Z1188 85),(R u85 Z1188 85)⟩,⟨(R u121 Z2096 121),Z6552,(R u121 Z2096 121),(R u121 Z2096 121)⟩,⟨(R u121 Z2937 121),(R (R Z7183 u10 10) u74 74),(R u121 Z2937 121),(R u121 Z2937 121)⟩⟩,⟨⟨Z674,Z4312,Z674,Z674⟩,⟨(R u91 Z1421 91),(R Z5363 u36 36),(R u91 Z1421 91),(R u91 Z1421 91)⟩,⟨(R Z2354 u38 38),(R (R Z6763 u10 10) u74 74),(R Z2354 u38 38),(R Z2354 u38 38)⟩,⟨(R Z3180 u54 54),Z7305,(R Z3180 u54 54),(R Z3180 u54 54)⟩⟩,⟨⟨Z793,Z4664,Z793,Z793⟩,⟨Z1543,Z5718,Z1543,Z1543⟩,⟨(R u44 Z2454 44),(R (R Z6916 u10 10) u74 74),(R u44 Z2454 44),(R u44 Z2454 44)⟩,⟨Z3309,Z7522,Z3309,Z3309⟩⟩⟩,⟨⟨⟨Z141,Z3692,Z7848,Z141⟩,⟨(R u24 Z995 24),(R Z4840 u8 8),(R u24 Z995 24),(R u24 Z995 24)⟩,⟨Z1814,(R (R Z6194 u10 10) u74 74),Z1814,Z1814⟩,⟨(R Z2695 u120 120),Z7076,(R Z2695 u120 120),(R Z2695 u120 120)⟩⟩,⟨⟨(R u1 Z424 1),(R Z4028 u8 8),(R u1 Z424 1),(R u1 Z424 1)⟩,⟨(R u24 (R Z1222 u8 8) 24),Z5083,(R u24 (R Z1222 u8 8) 24),(R u24 (R Z1222 u8 8) 24)⟩,⟨(R Z2168 u74 74),(R Z6610 u104 104),(R Z2168 u74 74),(R Z2168 u74 74)⟩,⟨(R u57 Z2953 57),(R (R Z7206 u10 10) u74 74),(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨Z711,Z4388,Z711,Z711⟩,⟨(R u85 Z1475 85),Z5387,(R u85 Z1475 85),(R u85 Z1475 85)⟩,⟨Z2378,Z6829,Z2378,Z2378⟩,⟨(R u118 Z3202 118),(R Z7371 u104 104),(R u118 Z3202 118),(R u118 Z3202 118)⟩⟩,⟨⟨Z815,(R Z4737 u8 8),Z815,Z815⟩,⟨(R u27 Z1566 27),(R Z5760 u36 36),(R u27 Z1566 27),(R u27 Z1566 27)⟩,⟨(R u121 Z2529 121),Z6944,(R u121 Z2529 121),(R u121 Z2529 121)⟩,⟨Z3359,Z7559,Z3359,Z3359⟩⟩⟩,⟨⟨⟨Z185,Z3763,Z185,Z185⟩,⟨(R Z1037 u88 88),(R (R Z4862 u8 8) u36 36),(R Z1037 u88 88),(R Z1037 u88 88)⟩,⟨(R u101 Z1891 101),(R Z6262 u104 104),(R u101 Z1891 101),(R u101 Z1891 101)⟩,⟨(R u56 Z2811 56),Z7126,(R u56 Z2811 56),(R u56 Z2811 56)⟩⟩,⟨⟨(R u91 Z558 91),Z4124,(R u91 Z558 91),(R u91 Z558 91)⟩,⟨Z1351,Z5142,Z1351,Z1351⟩,⟨(R u44 Z2229 44),Z6715,(R u44 Z2229 44),(R u44 Z2229 44)⟩,⟨(R u57 (R u27 Z3012 27) 57),(R (R Z7251 u10 10) u74 74),(R u57 (R u27 Z3012 27) 57),(R u57 (R u27 Z3012 27) 57)⟩⟩,⟨⟨Z733,(R Z4476 u36 36),Z733,Z733⟩,⟨Z1506,Z5455,Z1506,Z1506⟩,⟨Z2416,(R Z6859 u104 104),Z2416,Z2416⟩,⟨Z3262,Z7406,Z3262,Z3262⟩⟩,⟨⟨(R u1 Z833 1),(R Z4759 u8 8),(R u1 Z833 1),(R u1 Z833 1)⟩,⟨(R u24 Z1623 24),Z5820,(R u24 Z1623 24),(R u24 Z1623 24)⟩,⟨(R u118 Z2579 118),(R Z6993 u104 104),(R u118 Z2579 118),(R u118 Z2579 118)⟩,⟨Z3456,Z7739,Z3456,Z3456⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p34538 ok34538)
