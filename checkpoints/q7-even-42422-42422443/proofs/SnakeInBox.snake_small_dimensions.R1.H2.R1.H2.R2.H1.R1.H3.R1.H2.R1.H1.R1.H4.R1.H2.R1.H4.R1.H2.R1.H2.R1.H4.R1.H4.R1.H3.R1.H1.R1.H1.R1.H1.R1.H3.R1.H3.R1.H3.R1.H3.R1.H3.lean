import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1_H3_R1_H3_R1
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
private def s11193 : Store4 := (node (node (node (node (node (lf 57349) (lf 1564839) (lf 2007267) (lf 1605700)) (node (lf 1206988891270258698) (lf 1859779) (lf 3178761) (lf 1206988891270258698)) (node (lf 2080595983) (lf 8255135771) (lf 3252619) (lf 2080595983)) (node (lf 59927477755949) (lf 62129454227497) (lf 900818892795314216) (lf 59927477755949))) (node (node (lf 7158066364012550996100) (lf 104466222637210) (lf 2039929) (lf 129755660517446)) (node (lf 11812323468) (lf 110514207752328) (lf 3195173) (lf 11812323468)) (node (lf 55528357437477) (lf 8634112179769926238370) (lf 963877532842246168) (lf 55528357437477)) (node (lf 130304812884109) (lf 16846282987) (lf 78074452492296) (lf 130304812884109))) (node (node (lf 13221798021) (lf 139100906021037) (lf 1711436586065756220) (lf 13221798021)) (node (lf 954862087519273106) (lf 1941709) (lf 3473719) (lf 954862087519273106)) (node (lf 8412526040113757855876) (lf 130307766132901) (lf 109964250431534) (lf 8412526040113757855876)) (node (lf 8781505959783715618958) (lf 9298240007368016167116) (lf 1163278) (lf 8781505959783715618958))) (node (node (lf 1188972292462395396) (lf 12819325087) (lf 2089199) (lf 1188972292462395396)) (node (lf 711654513434574986) (lf 5704933445) (lf 3293511) (lf 711654513434574986)) (node (lf 92919941079177) (lf 61029808136231) (lf 963886881576763476) (lf 92919941079177)) (node (lf 16174686381) (lf 62129856946281) (lf 107763145932836) (lf 16174686381)))) (node (node (node (lf 1106053) (lf 8120639541) (lf 8389566565) (lf 1900648)) (node (lf 1171471) (lf 7822338331541218279556) (lf 3326217) (lf 1171471)) (node (lf 10671579279) (lf 16913170588) (lf 3219847) (lf 10671579279)) (node (lf 59926403915789) (lf 136904835916005) (lf 9150611973642008690728) (lf 59926403915789))) (node (node (lf 2483134469) (lf 68723839311931) (lf 8523849851) (lf 2483134469)) (node (lf 1269907) (lf 12175328519692063621130) (lf 3408169) (lf 1269907)) (node (lf 88255274378863047984037892) (lf 59930430971941) (lf 109964250284060) (lf 88255274378863047984037892)) (node (lf 61027123601455) (lf 62129722662957) (lf 84671790792716) (lf 61027123601455))) (node (node (lf 2617319431) (lf 139100905971885) (lf 16980599021) (lf 2617319431)) (node (lf 10671562903) (lf 5302181903) (lf 3408193) (lf 10671562903)) (node (lf 11745435815) (lf 134706081079461) (lf 1135014320561684532) (lf 11745435815)) (node (lf 62126769446959) (lf 9298226494919463764140) (lf 129751902421006) (lf 62126769446959))) (node (node (lf 13490135177) (lf 4362592317) (lf 17114800321) (lf 13490135177)) (node (lf 4093878299) (lf 16443416773) (lf 3359079) (lf 4093878299)) (node (lf 101716168319113) (lf 131407143526599) (lf 1135032463510175844) (lf 101716168319113)) (node (lf 8855301943827497320616) (lf 13577312605488510992432) (lf 129753378816036) (lf 8855301943827497320616)))) (node (node (node (lf 1138823) (lf 16711622837) (lf 16712114405) (lf 108863462883376)) (node (lf 11745353871) (lf 12027736546106338197510) (lf 3260685) (lf 11745353871)) (node (lf 532509) (lf 14362984606) (lf 3359103) (lf 532509)) (node (lf 97318390243469) (lf 8855486620552901755048) (lf 7084333445201925619756) (lf 97318390243469))) (node (node (lf 1122437) (lf 68723839311925) (lf 16980599019) (lf 1122437)) (node (lf 12147990675) (lf 1695939) (lf 3457327) (lf 12147990675)) (node (lf 125905692598437) (lf 107598678076773038304280612) (lf 1026927928699289640) (lf 125905692598437)) (node (lf 97318524477583) (lf 13429734148749317144620) (lf 96766418878476) (lf 97318524477583))) (node (node (lf 4764852231) (lf 8523358271) (lf 16980484285) (lf 4764852231)) (node (lf 1253401) (lf 13893165199) (lf 3195205) (lf 1253401)) (node (lf 15503581351) (lf 9003074085041039229092) (lf 116561655914580) (lf 15503581351)) (node (lf 11216124835161333678124) (lf 69826572574767) (lf 129752707727386) (lf 11216124835161333678124))) (node (node (lf 122891) (lf 12953559225) (lf 16980517057) (lf 122891)) (node (lf 12684861595) (lf 14430036119) (lf 3244397) (lf 12684861595)) (node (lf 6789194545579406164104) (lf 1908841) (lf 900812294920142876) (lf 6789194545579406164104)) (node (lf 12416622757) (lf 16175177961) (lf 127554355527716) (lf 12416622757)))) (node (node (node (lf 1335435) (lf 12416524441) (lf 16980549845) (lf 108864805060676)) (node (lf 11879440521) (lf 110514274869385) (lf 3211535) (lf 11879440521)) (node (lf 15235063971) (lf 15504023779) (lf 878296495538143256) (lf 15235063971)) (node (lf 130304007577741) (lf 16040960235) (lf 9150621013826612281444) (lf 130304007577741))) (node (node (lf 11074117765) (lf 95509714830349899516968988) (lf 1144052860663447738) (lf 11074117765)) (node (lf 12147957893) (lf 1053955576194154634) (lf 3309873) (lf 12147957893)) (node (lf 8412526040113757855906) (lf 130307497681061) (lf 1026927928967725100) (lf 8412526040113757855906)) (node (lf 855780697969049742) (lf 139104396091627) (lf 7231862345302922264590) (lf 855780697969049742))) (node (node (lf 11208351879) (lf 12953575599) (lf 1720444884832075838) (lf 11208351879)) (node (lf 12416393353) (lf 14430150867) (lf 3342661) (lf 12416393353)) (node (lf 57727112224777) (lf 9003074085041038983332) (lf 131954818703472) (lf 57727112224777)) (node (lf 12953460911) (lf 9372026984762366017742) (lf 129752707727386) (lf 12953460911))) (node (node (lf 1269899) (lf 581699) (lf 139654621692096) (lf 1269899)) (node (lf 1286285) (lf 712729) (lf 3375473) (lf 1286285)) (node (lf 1417261) (lf 66528037642343) (lf 900825489059872796) (lf 1417261)) (node (lf 1396149973103722518) (lf 1085498367919587504) (lf 1441840) (lf 1396149973103722518))))) (node (node (node (node (lf 286725) (lf 1564823) (lf 2056403) (lf 127556503011396)) (node (lf 9887652997285959254020) (lf 1613893) (lf 3211529) (lf 9887652997285959254020)) (node (lf 2080563215) (lf 16980287645) (lf 3375481) (lf 2080563215)) (node (lf 59926672416781) (lf 66527500738601) (lf 1026930677478359080) (lf 59926672416781))) (node (node (lf 872488965) (lf 137451705696443) (lf 1693419988130267192) (lf 129757942218856)) (node (lf 11812323464) (lf 127556839325832) (lf 3227941) (lf 11812323464)) (node (lf 55528894308389) (lf 1876069) (lf 1026927927625547800) (lf 55528894308389)) (node (lf 1062952877965025444) (lf 1126030764565946594) (lf 90169080578056) (lf 1062952877965025444))) (node (node (lf 1105927) (lf 106115557073053) (lf 1711436586065690684) (lf 1105927)) (node (lf 954862087250788484) (lf 1679501) (lf 3522875) (lf 954862087250788484)) (node (lf 3154452519) (lf 134705812644037) (lf 878304193998700596) (lf 3154452519)) (node (lf 1450033) (lf 9298240007368016167084) (lf 8560172033800502018062) (lf 1450033))) (node (node (lf 1188972293469052934) (lf 17114325179) (lf 17114816751) (lf 1188972293469052934)) (node (lf 837755303000948874) (lf 14295916741) (lf 3162443) (lf 837755303000948874)) (node (lf 101716705222821) (lf 13208364209916567371814) (lf 1117009268907638868) (lf 101716705222821)) (node (lf 12953460905) (lf 62129856946225) (lf 108862657576996) (lf 12953460905)))) (node (node (node (lf 1204357) (lf 4362543145) (lf 8389566549) (lf 1933420)) (node (lf 9961593097067773902854) (lf 8412634141899923931268) (lf 3178765) (lf 9961593097067773902854)) (node (lf 10671546511) (lf 16913105052) (lf 3391869) (lf 10671546511)) (node (lf 59927477723149) (lf 136904835915945) (lf 8855473075661373751336) (lf 59927477723149))) (node (node (lf 4630618117) (lf 33539064504365) (lf 8389615675) (lf 4630618117)) (node (lf 1728659) (lf 1695949) (lf 3424553) (lf 1728659)) (node (lf 88255274414894044227608580) (lf 57731139018789) (lf 878296496611885096) (lf 88255274414894044227608580)) (node (lf 61026184060943) (lf 68727060930605) (lf 90169349013516) (lf 61026184060943))) (node (node (lf 4764803079) (lf 1564735) (lf 2072821) (lf 4764803079)) (node (lf 14429659287) (lf 7449731087) (lf 3440961) (lf 14429659287)) (node (lf 15503532199) (lf 130307497435301) (lf 109964250529850) (lf 15503532199)) (node (lf 62126769446953) (lf 9298240007367613317292) (lf 8707908115977032499214) (lf 62126769446953))) (node (node (lf 13490266249) (lf 4362575929) (lf 17114734785) (lf 13490266249)) (node (lf 33537051025421) (lf 1745093) (lf 3309929) (lf 33537051025421)) (node (lf 128104447385737) (lf 1071984270166999206) (lf 1135039060579942512) (lf 128104447385737)) (node (lf 1482805) (lf 132507192107241) (lf 96768029491236) (lf 1482805)))) (node (node (node (lf 1335431) (lf 12953526441) (lf 16712114389) (lf 127555160834096)) (node (lf 7600842271574514024582) (lf 7896134315035445444742) (lf 3293453) (lf 7600842271574514024582)) (node (lf 532505) (lf 17047339166) (lf 3383707) (lf 532505)) (node (lf 130304007577765) (lf 9150666052578913616040) (lf 8855464071760653877294) (lf 130304007577765))) (node (node (lf 11074084997) (lf 68723839311901) (lf 16980598971) (lf 11074084997)) (node (lf 14295670931) (lf 1925327) (lf 3178801) (lf 14295670931)) (node (lf 125906229502117) (lf 130307766132963) (lf 878300894926897196) (lf 125906229502117)) (node (lf 105015240155279) (lf 13429788193594314407980) (lf 1146892) (lf 105015240155279))) (node (node (lf 9597689991) (lf 4228341807) (lf 16980549869) (lf 9597689991)) (node (lf 3825410057) (lf 1958095) (lf 3227973) (lf 3825410057)) (node (lf 1384489) (lf 8707908163813707907236) (lf 117661167542358) (lf 1384489)) (node (lf 11216124835161333661736) (lf 110621361578709332567834702) (lf 107762474844186) (lf 11216124835161333661736))) (node (node (lf 221195) (lf 12953559217) (lf 16712081601) (lf 221195)) (node (lf 1286299) (lf 118211594469526) (lf 3309933) (lf 1286299)) (node (lf 8560081976655523119240) (lf 62129454243941) (lf 8412471988117571960860) (lf 8560081976655523119240)) (node (lf 12685058213) (lf 132507057856689) (lf 129753378816036) (lf 12685058213)))) (node (node (node (lf 1335443) (lf 1414197357364863002) (lf 16980549813) (lf 127556503011396)) (node (lf 11879424137) (lf 128106595147913) (lf 3244303) (lf 11879424137)) (node (lf 124255955353763) (lf 15772459235) (lf 878300893584719896) (lf 124255955353763)) (node (lf 103915460010125) (lf 15906726115) (lf 9150666049822886068324) (lf 103915460010125))) (node (node (lf 13221601413) (lf 106115557187765) (lf 2072701) (lf 13221601413)) (node (lf 14295670941) (lf 1679557) (lf 3391797) (lf 14295670941)) (node (lf 8412490009117514285188) (lf 125909316706469) (lf 1080971124496269356) (lf 8412490009117514285188)) (node (lf 1071961176731410598) (lf 139104127639725) (lf 90169483231246) (lf 1071961176731410598))) (node (node (lf 13355835527) (lf 12953575583) (lf 210015244730430) (lf 13355835527)) (node (lf 101165338640520) (lf 14430134419) (lf 3162439) (lf 101165338640520)) (node (lf 57727649128457) (lf 1892455) (lf 136352865214584) (lf 57727649128457)) (node (lf 106114751766697) (lf 8855513644349823500462) (lf 130852219371546) (lf 106114751766697))) (node (node (lf 1155085) (lf 1614019) (lf 138555110064320) (lf 1155085)) (node (lf 1548445) (lf 991317) (lf 3482023) (lf 1548445)) (node (lf 33538393350181) (lf 62129454243881) (lf 1026930676673052700) (lf 33538393350181)) (node (lf 1564857) (lf 1007733) (lf 129754184122416) (lf 1564857))))) (node (node (node (node (lf 155655) (lf 1368215) (lf 137455329886418) (lf 129755526299716)) (node (lf 11611119757) (lf 1459212463387459588) (lf 3227913) (lf 11611119757)) (node (lf 87421577519247) (lf 16913170636) (lf 3449251) (lf 87421577519247)) (node (lf 33538124849165) (lf 66528037642281) (lf 8486529186987256873000) (lf 33538124849165))) (node (node (lf 2483101701) (lf 1548349) (lf 16712114409) (lf 130857453863016)) (node (lf 11812307080) (lf 127556839309448) (lf 3309861) (lf 11812307080)) (node (lf 55528894341157) (lf 59930162520133) (lf 1116999920173121560) (lf 55528894341157)) (node (lf 1062952877965025420) (lf 1941613) (lf 1114120) (lf 1062952877965025420))) (node (node (lf 1006706695) (lf 139101174472877) (lf 1711436585663037500) (lf 1006706695)) (node (lf 954862087519223940) (lf 15906480269) (lf 3309885) (lf 954862087519223940)) (node (lf 6912548903) (lf 128108474179749) (lf 109964250480692) (lf 6912548903)) (node (lf 62125695688749) (lf 8855504637150434525356) (lf 8707745986390446866446) (lf 62125695688749))) (node (node (lf 1188972293469052932) (lf 17114325167) (lf 17114833089) (lf 1188972293469052932)) (node (lf 1286173) (lf 1745107) (lf 3318163) (lf 1286173)) (node (lf 97318121808009) (lf 131407277777095) (lf 1117010368419266646) (lf 97318121808009)) (node (lf 16174686377) (lf 62129856913457) (lf 1343524) (lf 16174686377)))) (node (node (node (lf 1335429) (lf 12416622761) (lf 7852564565) (lf 1949806)) (node (lf 9961593105863866925062) (lf 8412670172895966150788) (lf 3195149) (lf 9961593105863866925062)) (node (lf 12819095695) (lf 138552693850268) (lf 3416479) (lf 12819095695)) (node (lf 11068532865974057410596) (lf 136904835899593) (lf 9150620980841263448104) (lf 11068532865974057410596))) (node (node (lf 4630814725) (lf 68723570860085) (lf 8523833403) (lf 4630814725)) (node (lf 14161240211) (lf 1679555) (lf 3457321) (lf 14161240211)) (node (lf 125906229436579) (lf 64328745918533) (lf 878300894658461736) (lf 125906229436579)) (node (lf 61026049777679) (lf 68726792429613) (lf 90169349013516) (lf 61026049777679))) (node (node (lf 1543626759) (lf 4362592315) (lf 16980549821) (lf 1543626759)) (node (lf 14429642899) (lf 1695943) (lf 3522881) (lf 14429642899)) (node (lf 11745419427) (lf 134705543946405) (lf 1135014320964337722) (lf 11745419427)) (node (lf 11215908654132681343016) (lf 1957999) (lf 90170288537626) (lf 11215908654132681343016))) (node (node (lf 7379454317793297612932) (lf 4362575921) (lf 16980582641) (lf 7379454317793297612932)) (node (lf 4093878285) (lf 2007253) (lf 3178861) (lf 4093878285)) (node (lf 128104984289417) (lf 1044962122311188646) (lf 1026930676404617240) (lf 128104984289417)) (node (lf 1387172460663054372) (lf 16175194349) (lf 107763145932836) (lf 1387172460663054372)))) (node (node (node (lf 1597575) (lf 12953526425) (lf 16712114357) (lf 129754184122416)) (node (lf 9597722761) (lf 8486430125394151096454) (lf 3326221) (lf 9597722761)) (node (lf 1297071879068287000) (lf 139652339712158) (lf 3408255) (lf 1297071879068287000)) (node (lf 103915728511117) (lf 1925227) (lf 1080989268317175908) (lf 103915728511117))) (node (node (lf 13221568645) (lf 68723570810925) (lf 17114816747) (lf 13221568645)) (node (lf 12147990681) (lf 1925315) (lf 3211569) (lf 12147990681)) (node (lf 125906229436549) (lf 128108474425541) (lf 878304193461829676) (lf 125906229436549)) (node (lf 131403519221903) (lf 13429788191944845590572) (lf 129751768203276) (lf 131403519221903))) (node (node (lf 13355786375) (lf 8523341871) (lf 16980484285) (lf 13355786375)) (node (lf 204809) (lf 1695887) (lf 3260741) (lf 204809)) (node (lf 26940786647049) (lf 9003056068993060733092) (lf 125357748936804) (lf 26940786647049)) (node (lf 11879702701) (lf 140203773485231) (lf 108861986488346) (lf 11879702701))) (node (node (lf 1155211) (lf 869299194305118384) (lf 139654890193136) (lf 1155211)) (node (lf 12684861595) (lf 712789) (lf 3285391) (lf 12684861595)) (node (lf 8560118005452542083208) (lf 66527500755045) (lf 8855193845887406506012) (lf 8560118005452542083208)) (node (lf 16443154597) (lf 16175177905) (lf 130852890460196) (lf 16443154597)))) (node (node (node (lf 1597587) (lf 105016045559963) (lf 16443547861) (lf 129755526299716)) (node (lf 9530605704) (lf 128106595131529) (lf 3162395) (lf 9530605704)) (node (lf 1351717) (lf 15369789603) (lf 109964250251288) (lf 1351717)) (node (lf 130304812884133) (lf 16846266603) (lf 9150666050922397696102) (lf 130304812884133))) (node (node (lf 1351813) (lf 139101174472891) (lf 68727732019261) (lf 1351813)) (node (lf 810733705035399300) (lf 15906480325) (lf 3359031) (lf 810733705035399300)) (node (lf 8412526037914533249156) (lf 134706081112293) (lf 1116999921515298860) (lf 8412526037914533249156)) (node (lf 1071953480082833550) (lf 132507057823917) (lf 8560027918612425900046) (lf 1071953480082833550))) (node (node (lf 1122313) (lf 17114341567) (lf 17114816751) (lf 1122313)) (node (lf 85232590831888008332066826) (lf 963886882651390098) (lf 3211591) (lf 85232590831888008332066826)) (node (lf 89464347826477860678582308) (lf 61029942616135) (lf 138551888470140) (lf 89464347826477860678582308)) (node (lf 11879686313) (lf 9372026984762365821102) (lf 96768029491236) (lf 11879686313))) (node (node (lf 1206980094170578948) (lf 1630403) (lf 3252619) (lf 1206980094170578948)) (node (lf 12684861581) (lf 696345) (lf 3391859) (lf 12684861581)) (node (lf 26941055082509) (lf 66527500754985) (lf 1080973872201596956) (lf 26941055082509)) (node (lf 1515687) (lf 1007715) (lf 1540156) (lf 1515687))))) (node (node (node (node (lf 286727) (lf 104465954029718) (lf 8121131061) (lf 1622086)) (node (lf 7527046286980775231620) (lf 1459221259480481796) (lf 3293449) (lf 7527046286980775231620)) (node (lf 105014032031887) (lf 14228750492) (lf 3187075) (lf 105014032031887)) (node (lf 59927477723173) (lf 13282196226605860044900) (lf 8855464068462118993960) (lf 59927477723173))) (node (node (lf 4630585349) (lf 35738222026805) (lf 136905574121656) (lf 8781713156148537688168)) (node (lf 1237139) (lf 876635) (lf 3375401) (lf 1237139)) (node (lf 88255274414894044227608610) (lf 59930430971973) (lf 109961632899100) (lf 88255274414894044227608610)) (node (lf 1433647) (lf 68727060930661) (lf 129751499767816) (lf 1433647))) (node (node (lf 1543577607) (lf 139101174472861) (lf 16980598973) (lf 1543577607)) (node (lf 954862087519273092) (lf 7449731143) (lf 3350935) (lf 954862087519273092)) (node (lf 6912598055) (lf 134706081079493) (lf 1026927929504596020) (lf 6912598055)) (node (lf 62125695688745) (lf 9298240007368015970476) (lf 127552879132686) (lf 62125695688745))) (node (node (lf 11342651529) (lf 1581121) (lf 17114800369) (lf 11342651529)) (node (lf 1946378253) (lf 14295916741) (lf 3391845) (lf 1946378253)) (node (lf 128104984289445) (lf 128108608413863) (lf 1080989267981631588) (lf 128104984289445)) (node (lf 16174817457) (lf 62129722695729) (lf 127554355527716) (lf 16174817457)))) (node (node (node (lf 1597573) (lf 12416622745) (lf 16980582645) (lf 107763951239216)) (node (lf 9961593105864873598986) (lf 1630279) (lf 3244301) (lf 9961593105864873598986)) (node (lf 855771350710796430) (lf 17047404750) (lf 3539325) (lf 855771350710796430)) (node (lf 103915728511141) (lf 136904835899561) (lf 9150666016837537234984) (lf 103915728511141))) (node (node (lf 9463472261) (lf 68723570860077) (lf 17114833147) (lf 9463472261)) (node (lf 12147957907) (lf 1925325) (lf 3391789) (lf 12147957907)) (node (lf 99517413531813) (lf 59930162274341) (lf 109964250382376) (lf 99517413531813)) (node (lf 11142328850567662002214) (lf 13429788193594314408036) (lf 8707601870102859120652) (lf 11142328850567662002214))) (node (node (lf 2617368583) (lf 4362592303) (lf 2072813) (lf 2617368583)) (node (lf 14429708439) (lf 16040714439) (lf 3547567) (lf 14429708439)) (node (lf 15503515811) (lf 9003074085041039229124) (lf 109964250579008) (lf 15503515811)) (node (lf 11216124826914795126824) (lf 62129856897071) (lf 1261594) (lf 11216124826914795126824))) (node (node (lf 106507) (lf 11806208975238779568176) (lf 16980582593) (lf 106507)) (node (lf 10537361549) (lf 14430134471) (lf 3195245) (lf 10537361549)) (node (lf 128105521160329) (lf 1071983720075411622) (lf 6420178592157042720796) (lf 128105521160329)) (node (lf 12685090997) (lf 132507192107185) (lf 108862657576996) (lf 12685090997)))) (node (node (node (lf 1204363) (lf 16711688377) (lf 16980549861) (lf 130853695766576)) (node (lf 11879440525) (lf 128106595147973) (lf 3162383) (lf 11879440525)) (node (lf 11208532131) (lf 6913040483) (lf 3473791) (lf 11208532131)) (node (lf 130304812916909) (lf 7449976939) (lf 8855473108646722584676) (lf 130304812916909))) (node (node (lf 1155205) (lf 95507501207548606221221916) (lf 17114816699) (lf 1155205)) (node (lf 14295474329) (lf 1925259) (lf 3244337) (lf 14295474329)) (node (lf 6641602578041397330052) (lf 130307497681093) (lf 109964250415148) (lf 6641602578041397330052)) (node (lf 131404458745999) (lf 13429788193594314358828) (lf 84671925010446) (lf 131404458745999))) (node (node (lf 10134610055) (lf 12953575611) (lf 2089087) (lf 10134610055)) (node (lf 10268893321) (lf 16040714383) (lf 3293509) (lf 10268893321)) (node (lf 57727649128485) (lf 9003074083391570215076) (lf 126457260564582) (lf 57727649128485)) (node (lf 11879702697) (lf 140203773452463) (lf 127553684439066) (lf 11879702697))) (node (node (lf 1171595) (lf 565315) (lf 139654890127552) (lf 1171595)) (node (lf 12684861581) (lf 991319) (lf 3309935) (lf 12684861581)) (node (lf 8560118009301034107016) (lf 57731273498665) (lf 7084333436405832597532) (lf 8560118009301034107016)) (node (lf 1098981675520925860) (lf 16175145137) (lf 103365904662576) (lf 1098981675520925860)))) (node (node (node (lf 1597603) (lf 138001394393243) (lf 16443547829) (lf 130855037943876)) (node (lf 96766553849992) (lf 127556839325892) (lf 3277089) (lf 96766553849992)) (node (lf 29140078370853) (lf 15504007331) (lf 954870333587488792) (lf 29140078370853)) (node (lf 130303739076749) (lf 16040943843) (lf 76974940848136) (lf 130303739076749))) (node (node (lf 1613957) (lf 139100906021045) (lf 14020088513050675347516) (lf 1613957)) (node (lf 954848893111255172) (lf 13758931085) (lf 3408183) (lf 954848893111255172)) (node (lf 8412526040113556504708) (lf 130307766132933) (lf 1135014320024813612) (lf 8412526040113556504708)) (node (lf 1071961176731410574) (lf 139104127590573) (lf 8707601871202370748430) (lf 1071961176731410574))) (node (node (lf 1188963496369373188) (lf 12819325103) (lf 2089211) (lf 1188963496369373188)) (node (lf 6862900449933387776138) (lf 1744981) (lf 3227975) (lf 6862900449933387776138)) (node (lf 89464347790445215167578120) (lf 61029808365639) (lf 139651400097918) (lf 89464347790445215167578120)) (node (lf 12953460909) (lf 1974385) (lf 103365099356196) (lf 12953460909))) (node (node (lf 1206988890263601156) (lf 1728707) (lf 3318163) (lf 1206988890263601156)) (node (lf 1302559) (lf 991257) (lf 3539315) (lf 1302559)) (node (lf 59926672416805) (lf 66528037642341) (lf 6420241643651337650206) (lf 59926672416805)) (node (lf 1515671) (lf 1666398940121808978) (lf 129754989428796) (lf 1515671))))))
set_option maxRecDepth 524288 in
private def p11193 : Prog := (q (q (q (ReplayFast.packedGroup 6 0x6c00680c28d8b02140d246c381960bca2e5c2bb0519171608a80ff0b19088e071822301c1170e00d813c8b7f0aec01a828c8b7b03ec00545b98b8616e42de83270b7d170e2e1832b065e172a2e1c5c50652170a360c2c301fa021a254c19309511afe015807e8d070fb4254440780561a0a104c4070411137e01584de8d7b00f405e46a9807a1aa405f46bb83060f8c1d9445980a2023a0f7c0d903de02f21e5c02b00f90f0e1e182af079510c621882b884ab095422c46b98012004c09f44cd85360154266465f84f60aec15c44a380520ca425144af84ee197a254c399078d06360ae818d095e12a235bc029031201fa35ac3ef05ae0f6a23fc47f09c11ace21d8304898b0c5c069833182ba0cc426284a88d6300dc07c80868d5f03bc2fd463f85a618fa33dc5b109010f161e583c5086219ea259c39d07360b9e17482e686230b5418844a38762128c03f4319892e12ca14ac319059a0a52331c277064e0f9c33141338266002a356c39907b91aae08485fa8d47107c35146a9814e081a353c00700c1129625281288d4b0144164808a8d4704cc0fb46a1835601c2318c0e3041e0382211c2cb0c61082610484228d3f0c2c1838419086210122cec32f0b391a7614c84c68d3700c417584fd017e031420f80d903ed16761cb859c8d3312f4041469785ca19f216dc2db05e51a5607986938152038a348c02309ff1984241848d09fd1a3e055850985de0b72096c12d0041041e1638508820b041c082468d8cfa0ae232ec65d0cc113de13e84f6886f03cc21b468b806601b40b280a084470984111458f80a20b2408080e70116163c03e46898582114c176830c8d0f0c34071820f84c21912064c299007e0bac05f80c50192083c06d450781aa141a342c02b064e1a0e25e807c899b0b3c2664681806e021a27bc39909ed19fe0be807e897b12f406e467d873a19ee1cd84048cf3023c0d3835b07b5031e202839d0571030619f84fc8017031c00580c08cef197403f4675858219ce22783c08933126424680808ce301041a5828c8cdf0cac06e466d89b6120231fc461061d16c624b808a876b10ec1da450d85a60ae2285c41d06a10b9e17384048a130d740474507808a017a27fc02300f913f615d803f05d60a3227dc297098d0a4e167829280b70b4402d8092886f02a405f4263886e098c11144cd86ca0a5225bc06f099911f613b84b6852301bc27d428784ee11f20b7c03102dd0a1613b828481bb09dc143408f84f20a42039c07301b901c6038808e811701c4045407d80de01f2040c06f0101020e037808289cf0b3c2d844cf85a618fa261c4cf0985128628484a089cb143427e44e38a1a142a262c50d09cd12be28684ae8983139426242a98a0e0aa21ffc4ff07fd0aa627182a883f313040fc44bf897e07e2335c0350515144e03a851281bf01e406f40e380f2038a2c6c0770b19024e03b809281c301e407042dd84fe0b72043c075010d0a2613d8288852709f4149432185020c82146c27b05190a2e13d828a869b09ec02082bb05d20d3414644f7859e0ae21a1c4e509ed0cd619a8343080919a613d82a30515145e13d85168ccf00f409d447d80560624197847c8a2f0a8c28b466588760c8c1db438786ba0e1a331c28709a7134c1d844c784f6145a244c4c70911177e0c485de8cc3012c32d414183d6069409cc141001a04e2082c105040d197e015847c8ca703b4329465d89061236284848c8cb7035402f4659880a192414082b88caf09b40e844fd89fa0ffa32ac03701de02a4062465381d216a2326c1a70c8303fc320450184f60a7428b44b780560c9c23e448581aa018a032c2bb0c99018e032800100c5080e101827483a7074c2428501096d193613d864d0609194617482e30c91193e13d803f0519193617482e30c920ae2325c221087119261d0839f0809190603b86408c8f04f40f882068c8b10cc11146438502101210ac21504e913d606c8206892b131c24a449f89ea127a320c09300a6029231fc461062517ee03c80a901c11776011807e889b008c0304447888e113420245b186ca0a5c14a44b989ca12e20b7c16f01b201b228bc03f05760bac14444f389ca13ca289c2bf010d144628084848a1f1264277c50909dd07ee03a80a0821f07fc0fd810e8a0b144c28844d18a12134227dc277099b00ac266807c89d3033c16cc2d905e5137e13b807f099b0a1425ec495098e136224dc4df0a02126a25dc4cd099e143a256c14b06d9129e0ae81f9097a129a255c4fb0959100618c836c86d7143425d43598a0a12aa1a9c51309d10c7e21b8404837f17742fd81890b6106f60de8201037d053e0a7831f06d508661a9840106b105d610c80db040a05d2275c41d069d11fe23f84ea89a713c4258c50109a50a5613e829482ef145c27d84b082e705cc0fe81768c7b0f9c31c463b84ee0c9c013828688fb01fc247847d09a60a1a31cc327076118de13b832f005a0a1a31ac3990571129626b84e5094918ce02886318356023203fc06f00fd18be01681550c5b012c030408d80e20232315c02d02ae0cac09444db8a0e136a2cec3e3076112f628984bc8b1f122c24bc507092d1276283849c894713cc272849288831404251440b881611022c6c2d701250f5e1eb815106dd0dde1bb859d070216321bbc37306ee163a314c31706c5) (ReplayFast.packedGroup 6 0x17f407680830916123c24b84b10c6e05042dd80e10d490146143804300360124028816d005601fc257848b0646136c1fb839107260d6c36f807100da17d2038c5bb08b217ba036c0430092137c16f86d1005601fc248849f0916125c257832d006205b41b8801b00ba070c02a836700da05bc2fe85bb01a203b41658207009a092c070811500e209ac0d681f9097e12ac1b5815f03da1602070c0ff020217ec2e6405180560a6c2fa85bb0bde0b2c2c7805100fe173424580a901e6042c070409385920b4c33c40498bbe006e024804302ca006c04940918bf603fc352401b8952010c0b28179026e0584191801b03e6116c019840701ca039c05e81ef01ae173c103821d0d29015e06e828506460b7c01e818f03e603ec3434013807a004c02b8646808f17ec34a820f01e1010e2d280910c7613642448043074a0a0c342847d01ca05e40c585fd01ce12a4023815300c6034408285ce8123010c3044047807a07cc0b081370036046427580c4808716940d280910092011c015807f091e144416a8043034a0244024802b095e0c8c03f848f0a22011c0d981b10cc2181c0ea8163040e0bc41884047895e0c8c07f8371038606a42fe802b00fe124424f848f0a220a1c0234049850e1792023c0ed01aa1b4c2428115008e01241058269094d02460488167095102460c585fd095202440b08323080e039c0f4c5fb0b9d02460bc818b0bfa07a404881a483d30fdc0d3409387660582021c043012506a60b38160834f09cc0f441a580f602720b5c3270c110116022867a82d30cbc19385e6801b006c00680c482c3063c371410b81fe16c207ac0f5061504160f9869e81e303cc18640678bf2042c033807b0149019e085802b00ce03c408285f3097a19fa05fc0fb017d05062f884cd0bdd03c63058067065e1792033c10b0c16060c257810b0c16060c26f810b0056182c3668491093e124c26084b909e60c9419683270646060c033803300f60b7c170860902d618341cb83e309aa1aec2fe81a501da09b42e1843d0272069c0d483ff03d6130c11b821b01e20b5432040678216182c0c18067095d04160c184ae80cf042c015860b0d9a124424f8493098212e41938323030601ec26f82df04720e9c033816b09ae0502033c2df05ae00cc03d857902a605a40b081050bae019c2fe826d01e219340e6457980f613540a0c5fd01da050211cc10b0306137c16f802b0d9a124424f849309720c9c191805300f6182426b85fd05fa08e226bc03302d61352033c0670b1908e6076826d0b8a170a0a0c5fd04da050411c44d583e603ec34985bc887f0e5c1f08638847b095c11e864487cf0f8c1f3862487ab0a0408c802087670c8c257417d82fa17a20f8c1f10015042e32a86570bf2042c35585ce82171694305810b087e1792085c5a50c160b54141807705861ac407c803902f217f413680e90d4e135c26a84f3093e042c13e82b9072a035408a80ff0616016c189843b07aa0ecc1f1860c82170b54150857906160c1c23282e506260c3c08582f28d4f03e416185a5004e0a1416f8306887f009c31b832f02fe055426c843f09121a9a262c36109891b9e01386608b8b069c2e245d181d21742372c46308711af616180f906191a4e00d80c48d0f031400d813e81df03bc3494657814a195604a85b281e309b407482fd022902fe01880d7014e02fa071c0f101c5170e0c086568b7b04f409d81f30349097e06280670b85041608285fa8377097c0dd458d83e616f21acc65501de0b0c35883590d0d06de0db810d0b191a7e05480f10d790d9634f82b884b7096c13a40df81de037a09ac39906c904b609a812c82c7058c0f88138879306142f243b985820f0c1dc83c88d6b065c36d40c78582031a159c2c106090aae15582b283cb079409c41078096041a20fc0a901e200f40f980c4821304242fd41f7883e07da1b2c3650d6910fe016843e8193032426344a38312128a369c0270cb507be01881ee8bbf062c2ef46b5836a1ad2337c0250cdd18a61b986288da300c4368445b80661b4a128c25108b51166164845889a7134c06e46c985aa043413280928d630b0c3584039858600e215fc2bf0d91032e06582d885670acc1e346e383e604e236dc2c10db51abe22783c2826f00f409b45138076144a2fdc0f30bf519ae14c866a8b3b05fc2ce463381ea0c3224dc0510592126c31940af815e0082021c0430cb5190e13f86428d0f0b0c07c80a90d0e1aba355c0ef0d5519a601f86688c9f0af43274671857a19c2252c03505320a2221fc4a501b90ec61cb83e10761037e05480de8857102421583a7087d18a60a383cf0c511b8620d81f6895306242f2422180f2088222dc42908b5109e1f784a887bf0f7c0f44211882a084421346df842210540fb46dd859219e21acc249061905761ac815c8443097c11046db88aa0f1a36cc27d04fe1b0a36bc0510937126c083431980e20c640e840fd82f6195a01cc0fd007119fe014867e8dab039c03e419b8632073a01cc0390336021a081c051020d01360268103011519ee33d805e8cdb0b1c047462d809618b43368106826f07cc09b46d382c2045c09b46d1814e035c061434986920ce4202467980a2125c26d867901190ee616083b90619023e025808e8d9f055403046cd830601fa365c45107851b2601d828c8d8f)) (q (ReplayFast.packedGroup 6 0x1482143c27f056209f4067c2f3019e0c4a098c2b5055a0a0413d8287082204c41e3834e823f047c29f82b70a75047e08f83ab075215a2137c3cf0c4d0936126822904dd0a1e140827b0555092e12e824a80b30bec143401380b2004a0d4c2bb03510816140827d04090a8613e827b04af01a415040dd81ba14c429681250a55092e15a825704950966140827b08220d5a036c25900d90ade1d38538823f159c1d6856a81bb037408f81210a8d0ace007801d01850abe2178642855710441aa42a984f6180211ac55b045f0bdc2a9422d8a3a0bfc2ad414b82960dba115c22b0a6615241178542845708ac29a82350a9908ae115822d0a7d0a6e13e827b053d0a6617a82fd0aa61b6428e4297872e05a426942958ac60a1e13f827d05fe0bdc28f86c30ac1088e03c80d2815b02b4111425b81760c2a056c0ad069109260a8840107b1084e12c81d9042904be124812e83b7084c0ed8274821f043c12d415187b205441ee4273857a0a220dfc2e505da19620bec1bf02fa16d20dfc17d037d08fe22a823e841f09cc107428588620c3211fc6db04e608fa141c2e306c909e617186490cbd087e1cb821e84ef05fc2fb42738d121a5a032c2d700c9017e14e805e80cb0c0c032419983321ac2135c39907de1ad210fc3e1094507f615e803f043e1a3c0fe426986e201c2130c1ab059602320fec34703f9092e21c8642847f083c36d41bf837e05fc2d54239814a05040504237805e1b020bec17d037d087e15e828c843b149c294802084370f4412a420f855e0c32106c6530bf9081e038860283ef081c1bb859b041a16620f6c1df0ccd02e609681f6815f02e405741c1858603e41758306825f04bc0f6414982920702095c07705ae18d2093c2af060d000e0958003024d046e18e811a841b0dec2c44207840e08342c383750b1508361c1837d0b2d081e1c2837906fe1612102c38b0959048e09185e6834b03dc0d241fd84f61a320fcc6d702dd069616281a483df08a413784bb085507b610686e08367110c1fd844481b707f410280da82b705540ad85e680a30aec028416d867205b2066c0cd05b506460c886b083630094367419f833e1ac20b6c11902770da40b6400989ce002409d419b82fe04a20c1c2cb0d4105f60c1817c811b066c04641ad85d60d620c4c66b0532015414a8188819302a40644051806a02a407982eb0d36014431941a9857e144c1df830c8343068436041a583421a020cbc49708450636259865e82cf19440b341898cd6142c252416f82021a92028c0fb0152014434a416d87360c820b5c63f09d2133a0b3c27b057614320b0c2c1089e1a0a0a7c399058214320a0c09900cd04ee15e833f052e0a2a085c1c3020f02240504105858203ec22a830c81c702142b740d78cde01c2069c2c109ed034616083c508a60f0a03fc04300fe181a060c323076a0c12047c0a9043e038a03fc5b300de09f403b82d105d613f415d865f06361a3c182844b021501be00d860080bf0d140b540438086050202bc14f0275010e04b8043051e026402b8601057a0304334834b0c1204142f24057813216cc02f806f00ae0a3c28b40578c16015c07a85e480df16cc2fe80ed0d21017e021860080af059c1a28160809b131c27e83450545010e04b816d0506015c02682830132010c0c48197044a009c02582c7038603ec22a80d101ae120c26e84d9089a017c083808f092a034c1b0807f00de06320b6c0270506012c16382790132070c2fe816f009a010c07684b70796101c245848f081a136c2888107011e113402f836106be034c0b68330831301bc2f9416f8bfa009c02582c704f2070c08e816f074a16cc07684b70796101c245848f081a136c2888107011e1134262805e82df02642d980430c15013602685ac80af009c02b84d909121b9a0b6c28300dd05ae02082bb0515058e1fa86ae82bf0aec02085cb06461acc1d740e185820382085c431080901be04b804d8c02042c03b814100de182c02681050c1101be2fe85b3005a03b432e83ca809b115407d819705820fcc02686b505560ccc19e806e828302642d24105804a0412085c5e50c02025c04c863709b2122400d86e70b3d04160ac862c81eb009433081890ced03c6194859481bb14cc091853881a300ac24684d100fa037414280e501a1038622a80f481b315f41c0857081af037414280d186460b7c1dc40c7879217f2038c071009e024626f82df0117113c15940718c12013c03883f302f203b420383230d5d01c630485fd009e03ec1f98179009a115416086b506660cf415582b700df0ad418682e5018d014611f80c4809f006c305404d87e61b2a024c4970121006e0288049003600ac2fe80ed0106123c258816b01b901260218099009e010c02484cd0c0d012602880430092006c25784df0bfa0c8c1968325009a013e0218049006605b402884af064600ac26f82df07ee013c2e0858f086e173a027c02b00fe122c26d806907220d6c22c85c0809b18340b6807b07ee181c02782e10099013e14d80550d1501361cb802b00fe124424f848b092e03b413b806f01a2035c06c806907221704165860705520d9c103824b009a01c42e7404d809a0404180811501161394135804f097d01c62fd82610d2901b612e83dc80a3006c0c585fc8093010c04c80430036012402883710056) (ReplayFast.packedGroup 6 0x1422015c0f700ee0b04004842703f500660a881b907b9004636386d109e9002603c86070126179405485b30056006404f80110012020a050c0710c01006600881350141004601580b5013e00ac0088018815f001c0d840198c0216cc01585a50056006405a809e803309ac2fe81850d7e123c25880d6802309ac1f7839901ee0064058801700220d1c19b8221015e112437240b1803203dc0088017059e0e6416086ad07b6118c1b480af08a61074182401981ee0064008801707320b041e08453089204ec057c40505de0a4c16e82e305490286052802b816a02a4015809380ea034a015c0a9044600ac050820c805702bc05484cd012600ac2d640938b66028406380930c1102be054869d0c01028613580a0815301e4303402b8242058419181790055024e195802a80f301e416280750732036a03cc0a900f2064c0b0408384d2180203cc0a907320fbc35a808300f203da041c5fd015e16a42e68185005202a41f783990ca6020c2458093016a16da057c5b307320b0406d807705a602a41f785fd01d6031c2e086dd0916020c01485e481530e6416080a90b6601d406d40a980f602d4050409d80f6027201ec07901520082009c119007a01dc00983d5027a02bc05880b3024d04c609885a4826705ec2f2413182b6184c0ac85ea811f01e40548041031e07cc04783d506761ae205cc2bb05d6011a006c2eb0019029e05380b8801b063c006412f809e1812047c08f05ce107a096c2ed0d2d003609b80fb03e60032032c0770576010403240bb833a02ea090c2c107da0482095c39d019502ee1f686ca80cb0b5c03282a3069a0d1413c828c80d3131c03480ba824f07c4354412585a6049204ec089013904961d080ca82470b4c161807501b60e8407c81bf024d04861cc8672802b05e43608014823f0b5406541138776083a088c1010631003e0078284815f003c05740b9801e02e207bc00f029d0376007812c81b7003c28640cb801e0ae2010c00f0041030e0b5830680cb003c15d82d700ee0a2c144833b00ca0a0a05ec1950d8102ee35882eb01f204cc27e40b785d603e40d440b5801e0b04095408782de178a02cc0f3015218c4161830a803f039c24c816e803b13bc1d8400f801e0aa200ac18704ed003e0078087002a11dc05a801d084a044200ec01d002b09ec13e8015053e021c1f883f7055a0c2c07c8238803b021c23d800f801e005415082b6801f021c00a8059001e007405d80b7055a0ad40438059022610741e080bb002a032c23a825d05be03941488121023e007c0f181d9034e17fc131822a803f003c00f8121027e030c13880f70b5e05f406e853d00d605c417f80db0179030e13e821501860b64155412183be090c3624113810e032c23a811188be190a065c059010e0ad4156841308d2092c18580fb01e6192c32140bb855a096a02cc0bb00b20a8400a40bb88d2005415080bb00b1030e0ff82028177021c007801d018611cc15a84150c8610e411d8217003e003c00e80c3082a0af436f80bb049609d40f181ec817b146c28c81250a4502ee140827b071a0d3a043c2b1010e0a1a05bc2a10179021e164801504f609f412b842f010e0aca05ac29b0029021e140827f05b500560908087002a119c05a40158a9e157c00a80b58ab608b413e82fb0aa2032c1174015803e003c00a801d08da157405b8233046208742a280b50a3a02ec17e8550816f11b42ae82510a2a138c214801f001e005400e840b0aa20444089821d016e1472090c0870a9e048423b8479081e0a0413f8447080a10cc2a582270a8a007c0078015003a0444089821d016a1472090c0870a9e0ad4156828104fe04bc2ae847b028604841d283c102621044297831f0416152c114824d0992138c0d941218286021c2a7812f08f61574140827b04fe04840988411069e0964297831f06e20e2408e820b0a96155c126814502ba132a090c143025e021c2a7855908f61574140801f001e09fc13e8555074e10240a3852f04160e0430a81210aae0f5c2a0824f03de152c18f8415084a048a090c5550ab214bc1c082b505620d6c18b814507220cc4090853703aa15041ed826e828f04bc2ae8559074e050c043847b040a155c1b9861503ae150431483cf06a613e41f44143825e021c2a7855908f60ab415a828104fe070c0e581c90a5e150409882650782019c0a4845d080a104c14c8550825f021c2a7828104fe0abc223841b0a8a089c17a4087846a119411a8471046a157c2ac846f0ab60ad41588177010e15041ee83d1038e0714297853705c2052c09785570a8a051c104850306a614141b183fd0435021e11a8143010e11bc0d74087855a003c123824508a2021c11c4177846a05dc237828104fe111c0d7c213045905de2af85590562050c15a854107ba0f4430b4143846a070c0f381d903c615642a0852f028608f42a5825308ca157c1e8842d04aa05dc0d7423585e211a41168235055a09f4065830485eb098c2a5423585e211a411a42f185620a1e143830e85c30a0413e837106f212b42ab41238a8a04f409142db88361012113c2270bf90b2620c82ae858f184c1f38622857b0ad415683c10d460f1a015c02b0d3104c61c78130852b17e40d585c082970a0413e814a80b30a5417e80590a490ade239846b050e0aae15582f905fe1592155c52505ee))) (q (q (ReplayFast.packedGroup 6 0xb430580990b4a008c01c80e700fa06d402d80ff0036180424984f3000a005401f80310576036c0b3839500f1005630584a900590016000802d01ce182c04c85a5004601f4248849f01aa045413381b5091e1444245849d092613cc02080150cb61214002815300e60a9c03c815f02f20f7a00bc0010c1600b401980990b4a0a3c00d8601006e005c07a80650b9900de00080990b4a00b40118036807300cc2e7403781ce13fa016c02d0b65005e0008033002d00d619581590ae500ce0848000806301dc000402f8bf200b604b8000805706942fe40278096009c13681d300c100a62d28025801a0bac000800d0c02050416082e505da19f4010401585ae01dc00a402180ee047a00fc2c100ee02d200cc2d1032601dc16080b5025619f41a481f503ca0342006c001001a022c0a0400d801a1802008c0950001003600680bf001a07fc2df800100a601dc05386d0801b00d415d84a50b7e0004029800d040201dc16a81b70d92043432f83150636033417980210806046c33883a2801b000401a82bb05120a7425285bf00ee0b54045800d0cbe0c1418d844b06a21014055805300ee008406e81170021000600085c0802f176c02185d4800f0554003400d88060034067830e801b10d4065400b82aa00942888441015d000600b800900021834044800d0386028c00c80f90586030c00c82c30d6203e403a8031001a070c167812501b606fc1cf868f0d7a101420b84470836068c12f800a8033042c006c01702460032009c1c10c0100362d9800d009e17e2006c60b0026006430085f902ca00a434e801f031600342fe401f8b9e007c3034029811e02e200cc0190026180402880b1095200a435b808101ce1732014c48b092e00a404385cc805300a42e7858f0c0d006600980190a02187200cc0130032017c300401980260004280861f0bda133401486b70c32163c24580490ba5004e00c85a50c02013401180130a0e120c2e7848d0da900662d280230a0e120c246860b0952177200bc60d00030004017807b011200ca000c60b005a005c044807b000200e41f181ab05961ac40bc85fd04da006418c4017802e08e40154033833e0002015c601005e005c044802b00d2028a015c02f00f600aa017c017020d00b600b85f8803303fc08081e8802f00b404e805d005e005c02f8371014200b200bc02d006e081c01b802d007604bc1e686010582064c0b2803300f60fd42278163002e0f1c203839d00320394056820c8033064c00c403b80de00b201bc60902ca1a7430382bb03f2173c175800d008d00be01786090b4a00b403885010c0100be01b802f005a18042f2832b080e039c07685cf01c217f201bc0370d3a169201bc371098e0a8c028860703f2173a017c02f005a013c302821f0bc100be01680370d3a00ba01bc02d005e01440168037043e18840fc85d8806f17bc0fc85cc805f169c10f85a2802f0dc41918057002d00b62d981910057022400040178646005c1088138803b069402c4017864607da00ac2e904f1001e136817b039900062d98001000e1ac4051819500b1001e165804480030004280802f0136001c00a8017044a016200ac5f9002a005e2fe81a10c15005614a83cd037a04cc13685cf044a040407480b3021e020a003c09b05860e9430085f90d6203e40d1800701de090418540078bca021408085ce800300042e080070c12067c00a809b0bf200e42fe826d07ca06ac16586b102f2074418c84b501fe040427785fb0bb210fc2e9401580d2001e0c880a28003170400b80a3002e000400e8609005e06842fe82cb0bf206ac1f2801502ae05ec07e808d096a001c250862b0c01005601781a10bfa09b4358805902f204442e64001802e0f341fc801d043200bc00085e7058e184c311861b006e06ac0b4808500aa164c07f8101007a175a000c3cd07f208640178001002a00ac1f281570c3a0cac2ca806b0b0d005630a860f002a00b2000c5ed0bd617cc0008179030208dc2fe401d814602dc00e803b016200de1e683f90c120b2c01b835d0936040c30a84dd09c20e5c1f08329002a13bc1a180bb076e0f4c210843b08ae11d201bc6110056188200ec0b70bce02c42f5849b0bdd005e0cc8017013616ec00e82190b72171c2d082a502b203542c181750ad900762dd809b0b4203542e4803b017a17f40c385c702b20ca4031801d090500b61f0802d052d005e04d80c1054a086401b86b101f202f40f081dd0bfa01642f28609002e174415283e101e1030616581ad008b17942d285cf01aa0094080804480030e5c331863d0002065c276402b82ae0f940bf802b00020982015c15703560f940bf802a81770e1c23f8102805709840e78007005612d205ac2cd019502ce071857e8057128401540b185760622057c0af025100661fa801881530b0c03a80cb01f2044c358401381e6004a01ec03701be00f40a681ba813f0b340fe4093807e193c139833f054502162ce850f0305020e2c880850aed01e615d80c10b9501b615f8665061100ae0ab83290335004e06485fa8013004c1f5800906820e6433a401981f608fa009c44f0025005e06c857a8027005c004839905a600ac1f6846100da09240a883d9017601e41e1836d0032076c009407987de064c1e1402b87da118423b401781ee0024015844908a6005c0b6840505ca) (ReplayFast.packedGroup 3 0xcd4151400b8d6205e400384fd064600a400584f101f20bac05b860b07c601b2003c0290c02008c004803102aa18bc24384810972136c016802b02f6001c013860d079e19b2018c5e50c02008c0cf802d8b66007e014805d00f60082000c01f000100160028130801f00c40074023800200140334021800a029200dc2d70001006600285f8802f00140b9401585a20002002c0010062001416a8015031a026404f8092802b180400a8001000a002416080210c1a1794021812d0c0e1a3c00c4015800a00b408e8015018e024200ac00500020b04010812d0209001600280010c1600b403d807f0c19001600b86070002)) (q (ReplayFast.packedGroup 2 0x9401080050046004a002c0110b4a1ac407c8009016e00bc00e802b033e180400b80050c1a173c30485e507ca03a42ba83bd0069000e00c801f0b66001c014805d051e01342f286b102f203e400382eb098e13f419182bb007e00a4025805d051e05540d884830942000c0f580c50156002c306801b001e) (ReplayFast.packedGroup 0 0xc3038015000a180401180a9004200143008023001a04b4000400589f6))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok11193 : (runProg 5 (evenMask 217) (s11193,get4 s11193 0) p11193).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012556.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1_H3_R1_H3_R1.H3 := by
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
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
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
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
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
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z324 := (m.lowC 6 0 [7, 4, 14, 22, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z582 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z583 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z673 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z674 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z685 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z726 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z770 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z798 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z859 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z878 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z909 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z918 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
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
  have Z977 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1012 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1106 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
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
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1157 := (m.upC 22 0 [23, 30, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1182 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1205 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1208 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1225 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1230 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1233 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1235 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1239 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1241 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1243 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1244 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1246 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1247 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1249 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1331 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1360 := (m.pinC 26 0 (by decide))
  have Z1361 := (m.pinC 26 1 (by decide))
  have Z1377 := (m.lowC 26 0 [27, 24, 30, 18, 10, 58] (by decide))
  have Z1379 := (m.upC 26 1 [27, 30] (by decide))
  have Z1380 := (m.upC 26 1 [27, 18] (by decide))
  have Z1381 := (m.upC 26 1 [27, 10] (by decide))
  have Z1387 := (m.upC 26 1 [30, 18] (by decide))
  have Z1388 := (m.upC 26 1 [30, 10] (by decide))
  have Z1390 := (m.upC 26 1 [18, 10] (by decide))
  have Z1393 := (m.lowC 26 1 [27, 24, 30, 18, 10, 58] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1483 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1885 := (m.upC 36 0 [44, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1890 := (m.upC 36 1 [37, 32] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
  have Z1894 := (m.upC 36 1 [38, 32] (by decide))
  have Z1896 := (m.upC 36 1 [38, 52] (by decide))
  have Z1899 := (m.upC 36 1 [32, 52] (by decide))
  have Z1903 := (m.upC 36 1 [52, 4] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2162 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2296 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2442 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2454 := (m.upC 47 0 [43, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2558 := (m.upC 49 0 [53, 57, 33] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2578 := (m.upC 49 1 [51, 53, 57] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2581 := (m.upC 49 1 [51, 57, 33] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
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
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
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
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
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
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2827 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2915 := (m.upC 56 0 [57, 60] (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2954 := (m.upC 57 0 [56, 49, 41] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2974 := (m.upC 57 1 [56, 59, 49] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2980 := (m.upC 57 1 [56, 49, 41] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3142 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3167 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3188 := (m.upC 61 1 [60, 63, 29] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3196 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3240 := (m.upC 62 1 [63, 60, 46] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3326 := (m.conC 4 (by decide))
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
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z4064 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4072 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4088 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4100 := (m.poolC true [11, 49] [32] 0 1 (by decide))
  have Z4112 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4150 := (m.poolC true [13, 35] [4] 1 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4264 := (m.poolC true [19, 25] [32] 0 1 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4292 := (m.poolC true [19, 49] [32] 0 1 (by decide))
  have Z4320 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4324 := (m.poolC true [21, 28] [32] 0 1 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4348 := (m.poolC true [21, 49] [32] 0 1 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4360 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4424 := (m.poolC true [25, 28] [32] 0 1 (by decide))
  have Z4432 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4448 := (m.poolC true [25, 49] [32] 0 1 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4476 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4508 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4556 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4560 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 49] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [35, 50] [32] 0 1 (by decide))
  have Z4576 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4580 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4612 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [49, 55] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [49, 61] [32] 0 1 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z5015 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 49, 55] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z6417 := (m.poolC false [20, 39] [24] 0 0 (by decide))
  have Z6418 := (m.poolC false [20, 39] [24] 1 0 (by decide))
  have Z6419 := (m.poolC false [20, 39] [58] 0 0 (by decide))
  have Z6420 := (m.poolC false [20, 39] [58] 0 1 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 12, 39] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 20, 39] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 33, 53] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 39, 53] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [12, 17, 39] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [12, 20, 39] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [12, 20, 53] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 33, 39] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [12, 39, 53] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 39, 54] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [20, 39, 45] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [20, 39, 46] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [20, 39, 54] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [20, 39, 63] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  intro h8 h16 h21 h36 h38 h44 h48 h72 h74 h80 h85 h104 h108
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u21 := negOk (f:=f) (i:=21) (fun eq => h21 ((cell (p:=z) (x:=20) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := negOk (f:=f) (i:=36) (fun eq => h36 ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u48 := posOk (f:=f) (i:=48) ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mpr h48)
  have u72 := posOk (f:=f) (i:=72) ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mpr h72)
  have u74 := posOk (f:=f) (i:=74) ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mpr h74)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u10 := (R u74 Z459 74)
  have u27 := Z1360
  have u91 := Z1361
  have u37 := Z1871
  have u101 := Z1872
  have u112 := (R u48 Z2435 48)
  have u47 := (R u48 (R u44 (R u16 Z2442 16) 44) 48)
  have u46 := (R u48 (R u44 (R u16 Z2448 16) 44) 48)
  have u40 := (R u48 (R u44 (R u16 Z2453 16) 44) 48)
  have u64 := (R u48 (R u44 (R u16 Z2454 16) 44) 48)
  have u57 := Z2912
  have u121 := Z2913
  have u25 := (R (R (R (R Z6417 u21 21) u40 40) u85 85) u104 104)
  have u89 := (R (R (R (R Z6418 u21 21) u40 40) u85 85) u104 104)
  have u59 := (R (R (R (R Z6419 u21 21) u40 40) u85 85) u104 104)
  have u123 := (R (R (R (R Z6420 u21 21) u40 40) u85 85) u104 104)
  have u110 := (R (R (R (R (R Z7606 u21 21) u40 40) u46 46) u85 85) u104 104)
  have u111 := (R (R (R (R (R Z7607 u21 21) u40 40) u47 47) u85 85) u104 104)
  have u128 := (R (R (R (R (R Z7611 u21 21) u40 40) u64 64) u85 85) u104 104)
  have u109 := (R u111 (R u110 (R u101 Z2304 101) 110) 111)
  have good : Claims4 f s11193 := ⟨⟨⟨⟨⟨(R u1 Z3 1),(R u91 Z1387 91),(R u121 Z2932 121),(R (R (R (R Z7589 u21 21) u40 40) u85 85) u104 104)⟩,⟨(R (R Z271 u8 8) u38 38),(R u101 (R u65 Z1704 65) 101),Z3351,(R (R Z271 u8 8) u38 38)⟩,⟨(R u16 Z726 16),(R u37 Z2296 37),Z3854,(R u16 Z726 16)⟩,⟨Z1110,Z2660,(R Z5342 u36 36),Z1110⟩⟩,⟨⟨(R u65 Z34 65),(R (R Z1494 u85 85) u89 89),Z3052,(R (R Z7773 u40 40) u104 104)⟩,⟨(R (R (R u72 Z403 72) u80 80) u104 104),(R (R Z1866 u104 104) u108 108),Z3489,(R (R (R u72 Z403 72) u80 80) u104 104)⟩,⟨Z896,Z2537,Z4092,Z896⟩,⟨Z1141,(R u101 Z2740 101),(R (R Z6740 u40 40) u104 104),Z1141⟩⟩,⟨⟨(R u65 Z71 65),Z1535,(R (R Z3181 u46 46) u64 64),(R u65 Z71 65)⟩,⟨(R u74 Z508 74),(R u110 (R u101 Z1939 101) 110),Z3577,(R u74 Z508 74)⟩,⟨Z935,Z2580,(R Z4384 u36 36),Z935⟩,⟨Z1199,Z2800,(R (R (R (R Z7099 u21 21) u40 40) u85 85) u104 104),Z1199⟩⟩,⟨⟨(R (R Z164 u8 8) u36 36),(R u91 Z1591 91),(R u128 (R u111 Z3245 111) 128),(R (R Z164 u8 8) u36 36)⟩,⟨(R Z666 u109 109),(R u44 Z2119 44),Z3649,(R Z666 u109 109)⟩,⟨Z1018,Z2613,Z4592,Z1018⟩,⟨(R u72 Z1243 72),Z2860,(R (R Z7491 u21 21) u85 85),(R u72 Z1243 72)⟩⟩⟩,⟨⟨⟨(R u65 Z19 65),(R u27 Z1398 27),(R u57 Z2951 57),(R (R (R (R Z7608 u21 21) u40 40) u85 85) u104 104)⟩,⟨Z300,Z1760,Z3359,Z300⟩,⟨(R u111 Z765 111),(R (R u110 (R Z2378 u109 109) 110) u112 112),Z3868,(R u111 Z765 111)⟩,⟨Z1114,Z2675,Z5405,Z1114⟩⟩,⟨⟨(R u1 Z41 1),Z1504,(R u57 Z3106 57),(R u1 Z41 1)⟩,⟨(R u74 (R u65 Z437 65) 74),(R (R u37 Z1888 37) u38 38),Z3509,(R u74 (R u65 Z437 65) 74)⟩,⟨Z906,Z2554,(R Z4152 u36 36),Z906⟩,⟨Z1157,Z2766,(R (R Z6924 u40 40) u104 104),Z1157⟩⟩,⟨⟨(R u1 Z91 1),Z1544,(R u110 Z3192 110),(R u1 Z91 1)⟩,⟨(R u91 Z544 91),(R u37 Z1971 37),Z3615,(R u91 Z544 91)⟩,⟨(R u91 Z967 91),Z2585,Z4464,(R u91 Z967 91)⟩,⟨Z1210,Z2804,(R (R Z7149 u40 40) u104 104),Z1210⟩⟩,⟨⟨(R u72 Z185 72),(R u16 Z1609 16),(R u128 Z3297 128),(R u72 Z185 72)⟩,⟨(R u16 Z674 16),(R u110 Z2160 110),Z3784,(R u16 Z674 16)⟩,⟨Z1029,Z2632,Z4688,Z1029⟩,⟨Z1249,(R Z2881 u64 64),(R (R Z7498 u21 21) u85 85),Z1249⟩⟩⟩,⟨⟨⟨(R u65 Z24 65),(R u91 Z1424 91),(R u121 Z2974 121),(R (R Z7652 u40 40) u104 104)⟩,⟨(R u72 Z334 72),(R Z1788 u36 36),Z3376,(R u72 Z334 72)⟩,⟨(R u48 (R u16 Z793 16) 48),(R (R u111 (R Z2430 u109 109) 111) u112 112),Z3880,(R u48 (R u16 Z793 16) 48)⟩,⟨Z1133,Z2696,Z5420,Z1133⟩⟩,⟨⟨(R u74 (R u65 Z63 65) 74),Z1513,(R u121 Z3136 121),(R u74 (R u65 Z63 65) 74)⟩,⟨(R u74 Z491 74),(R u101 Z1894 101),Z3540,(R u74 Z491 74)⟩,⟨Z922,Z2563,Z4292,Z922⟩,⟨Z1180,(R Z2776 u38 38),(R (R Z6959 u21 21) u85 85),Z1180⟩⟩,⟨⟨(R u1 Z101 1),(R u27 Z1560 27),(R u128 Z3199 128),(R u1 Z101 1)⟩,⟨Z565,(R u101 Z1997 101),Z3633,Z565⟩,⟨(R u91 Z980 91),Z2589,(R Z4556 u36 36),(R u91 Z980 91)⟩,⟨(R Z1225 u8 8),Z2815,(R (R Z7329 u21 21) u85 85),(R Z1225 u8 8)⟩⟩,⟨⟨(R u37 (R u1 Z207 1) 37),(R u128 Z1645 128),(R u128 Z3305 128),(R u37 (R u1 Z207 1) 37)⟩,⟨(R u74 Z703 74),(R u111 Z2214 111),Z3813,(R u74 Z703 74)⟩,⟨Z1036,Z2647,(R Z5078 u36 36),Z1036⟩,⟨(R u74 Z1347 74),(R u128 Z2896 128),(R (R Z7542 u40 40) u104 104),(R u74 Z1347 74)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),(R u91 Z1428 91),(R u121 Z2978 121),(R (R Z7733 u40 40) u104 104)⟩,⟨(R u72 Z385 72),Z1848,Z3384,(R u72 Z385 72)⟩,⟨(R u65 Z866 65),(R u121 Z2516 121),Z4064,(R u65 Z866 65)⟩,⟨Z1137,(R u101 Z2729 101),Z5854,Z1137⟩⟩,⟨⟨(R u65 Z67 65),Z1526,(R Z3155 u109 109),(R u65 Z67 65)⟩,⟨(R u74 Z499 74),(R (R u101 Z1904 101) u109 109),Z3550,(R u74 Z499 74)⟩,⟨Z931,Z2574,Z4348,Z931⟩,⟨(R Z1195 u85 85),Z2781,Z7085,(R Z1195 u85 85)⟩⟩,⟨⟨(R u65 Z126 65),(R u91 Z1584 91),(R (R Z3233 u59 59) u64 64),(R u65 Z126 65)⟩,⟨(R u74 Z605 74),(R u121 Z2093 121),Z3641,(R u74 Z605 74)⟩,⟨Z1005,Z2593,(R Z4576 u36 36),Z1005⟩,⟨(R u72 Z1235 72),Z2853,(R (R Z7374 u40 40) u104 104),(R u72 Z1235 72)⟩⟩,⟨⟨(R u101 (R u65 Z238 65) 101),(R u37 (R u1 Z1672 1) 37),(R u128 (R Z3315 u112 112) 128),(R u101 (R u65 Z238 65) 101)⟩,⟨(R u110 (R u74 Z715 74) 110),(R u48 (R u44 Z2230 44) 48),Z3826,(R u110 (R u74 Z715 74) 110)⟩,⟨Z1095,Z2652,(R Z5138 u36 36),Z1095⟩,⟨(R (R u27 (R Z1377 u25 25) 27) u59 59),(R Z2908 u104 104),(R (R (R (R Z7570 u21 21) u40 40) u85 85) u104 104),(R (R u27 (R Z1377 u25 25) 27) u59 59)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z6 1),(R u91 Z1388 91),(R u121 Z2940 121),(R (R Z7593 u21 21) u85 85)⟩,⟨(R Z272 u38 38),Z1712,Z3352,(R Z272 u38 38)⟩,⟨(R u16 Z729 16),(R u110 Z2374 110),Z3858,(R u16 Z729 16)⟩,⟨Z1111,Z2662,(R Z5376 u36 36),Z1111⟩⟩,⟨⟨(R u1 Z36 1),(R (R Z1495 u85 85) u89 89),(R (R Z3074 u59 59) u64 64),(R (R Z7812 u40 40) u104 104)⟩,⟨(R (R (R u72 Z404 72) u80 80) u104 104),(R (R Z1869 u104 104) u108 108),Z3491,(R (R (R u72 Z404 72) u80 80) u104 104)⟩,⟨Z898,Z2541,Z4100,Z898⟩,⟨(R Z1143 u85 85),(R Z2748 u85 85),(R (R Z6798 u40 40) u104 104),(R Z1143 u85 85)⟩⟩,⟨⟨Z88,Z1540,(R (R Z3182 u46 46) u64 64),Z88⟩,⟨(R u74 Z509 74),(R u110 (R u101 Z1940 101) 110),Z3596,(R u74 Z509 74)⟩,⟨(R u27 Z941 27),Z2581,Z4424,(R u27 Z941 27)⟩,⟨Z1201,Z2801,Z7133,Z1201⟩⟩,⟨⟨(R (R Z166 u8 8) u36 36),(R u91 Z1592 91),(R u111 Z3251 111),(R (R Z166 u8 8) u36 36)⟩,⟨(R Z669 u109 109),(R u110 Z2148 110),Z3661,(R Z669 u109 109)⟩,⟨Z1026,(R Z2616 u59 59),Z4612,Z1026⟩,⟨(R u72 Z1244 72),Z2863,(R (R Z7492 u21 21) u85 85),(R u72 Z1244 72)⟩⟩⟩,⟨⟨⟨(R u65 Z21 65),(R u27 Z1399 27),(R u57 Z2952 57),(R (R (R (R Z7609 u21 21) u40 40) u85 85) u104 104)⟩,⟨(R Z322 u8 8),Z1761,Z3372,(R Z322 u8 8)⟩,⟨(R u111 Z768 111),(R (R u110 (R Z2379 u109 109) 110) u112 112),Z3874,(R u111 Z768 111)⟩,⟨Z1115,Z2682,Z5408,Z1115⟩⟩,⟨⟨(R u1 Z42 1),Z1505,(R u57 Z3112 57),(R u1 Z42 1)⟩,⟨(R u74 (R u65 Z441 65) 74),(R u101 Z1889 101),Z3510,(R u74 (R u65 Z441 65) 74)⟩,⟨Z909,Z2557,Z4256,Z909⟩,⟨Z1158,Z2768,(R (R Z6946 u21 21) u85 85),Z1158⟩⟩,⟨⟨(R u1 Z92 1),Z1553,(R u128 (R u110 Z3196 110) 128),(R u1 Z92 1)⟩,⟨(R u91 Z548 91),(R u37 Z1974 37),Z3616,(R u91 Z548 91)⟩,⟨(R u91 Z971 91),Z2586,(R Z4476 u36 36),(R u91 Z971 91)⟩,⟨Z1219,Z2805,Z7167,Z1219⟩⟩,⟨⟨(R u72 Z186 72),(R u16 Z1618 16),(R u128 Z3299 128),(R u72 Z186 72)⟩,⟨Z679,(R u110 (R u74 Z2161 74) 110),Z3799,Z679⟩,⟨Z1031,(R Z2642 u123 123),Z4716,Z1031⟩,⟨Z1307,Z2886,(R (R Z7504 u40 40) u104 104),Z1307⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),(R u91 Z1425 91),(R u121 Z2975 121),(R (R Z7663 u40 40) u104 104)⟩,⟨Z352,Z1813,Z3378,Z352⟩,⟨(R u48 (R u16 Z796 16) 48),(R (R u111 (R Z2432 u109 109) 111) u112 112),Z3881,(R u48 (R u16 Z796 16) 48)⟩,⟨Z1134,Z2699,Z5573,Z1134⟩⟩,⟨⟨(R u65 Z64 65),Z1516,(R u121 Z3138 121),(R u65 Z64 65)⟩,⟨(R u74 Z495 74),(R u101 Z1896 101),Z3545,(R u74 Z495 74)⟩,⟨Z927,Z2568,Z4320,Z927⟩,⟨Z1182,(R Z2777 u38 38),(R (R (R (R Z6963 u21 21) u40 40) u85 85) u104 104),Z1182⟩⟩,⟨⟨(R u65 Z115 65),(R u27 Z1564 27),(R u110 Z3201 110),(R u65 Z115 65)⟩,⟨(R u16 Z582 16),(R u111 (R u101 Z1998 101) 111),Z3635,(R u16 Z582 16)⟩,⟨Z989,Z2590,(R Z4560 u36 36),Z989⟩,⟨(R Z1227 u8 8),Z2827,(R (R Z7354 u40 40) u104 104),(R Z1227 u8 8)⟩⟩,⟨⟨(R u37 (R u1 Z212 1) 37),(R u128 Z1647 128),(R u128 Z3308 128),(R u37 (R u1 Z212 1) 37)⟩,⟨(R u110 (R u74 Z704 74) 110),(R (R Z2220 u108 108) u123 123),Z3816,(R u110 (R u74 Z704 74) 110)⟩,⟨Z1038,Z2648,Z5082,Z1038⟩,⟨(R u74 Z1350 74),Z2898,(R (R Z7543 u40 40) u104 104),(R u74 Z1350 74)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R (R Z1473 u21 21) u25 25),(R u121 Z2979 121),(R (R Z7744 u40 40) u104 104)⟩,⟨(R u72 Z391 72),Z1854,Z3385,(R u72 Z391 72)⟩,⟨(R (R Z878 u85 85) u89 89),(R u121 Z2519 121),Z4072,(R (R Z878 u85 85) u89 89)⟩,⟨Z1138,(R u101 Z2732 101),Z5857,Z1138⟩⟩,⟨⟨(R u65 Z68 65),Z1527,Z3158,(R u65 Z68 65)⟩,⟨(R u74 Z504 74),(R u110 (R u101 Z1936 101) 110),Z3564,(R u74 Z504 74)⟩,⟨Z932,Z2577,Z4356,Z932⟩,⟨(R Z1196 u85 85),Z2788,(R (R Z7087 u40 40) u104 104),(R Z1196 u85 85)⟩⟩,⟨⟨(R u65 Z127 65),(R u91 Z1585 91),(R (R (R Z3234 u47 47) u59 59) u64 64),(R u65 Z127 65)⟩,⟨(R (R Z616 u80 80) u108 108),(R u121 Z2106 121),Z3642,(R (R Z616 u80 80) u108 108)⟩,⟨Z1008,Z2594,(R Z4580 u36 36),Z1008⟩,⟨Z1238,Z2855,(R (R Z7375 u40 40) u104 104),Z1238⟩⟩,⟨⟨Z247,(R u101 (R u65 Z1692 65) 101),(R u128 (R Z3316 u112 112) 128),Z247⟩,⟨(R u110 (R u74 Z716 74) 110),(R u48 (R u44 Z2235 44) 48),Z3830,(R u110 (R u74 Z716 74) 110)⟩,⟨Z1106,Z2654,(R Z5151 u36 36),Z1106⟩,⟨(R u91 Z1379 91),(R u57 Z2915 57),(R (R Z7575 u21 21) u85 85),(R u91 Z1379 91)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),(R u91 Z1390 91),(R (R u121 (R Z2945 u89 89) 121) u123 123),(R (R Z7594 u21 21) u85 85)⟩,⟨(R u72 Z287 72),(R (R Z1734 u36 36) u38 38),Z3353,(R u72 Z287 72)⟩,⟨Z761,(R (R u110 (R Z2376 u109 109) 110) u112 112),Z3861,Z761⟩,⟨Z1112,Z2665,Z5403,Z1112⟩⟩,⟨⟨(R u1 Z38 1),Z1500,(R u128 Z3089 128),(R (R Z7813 u40 40) u104 104)⟩,⟨(R (R (R u72 Z405 72) u80 80) u104 104),(R (R Z1870 u104 104) u108 108),Z3495,(R (R (R u72 Z405 72) u80 80) u104 104)⟩,⟨Z901,Z2547,Z4112,Z901⟩,⟨(R Z1145 u85 85),Z2753,(R (R (R (R Z6810 u21 21) u40 40) u85 85) u104 104),(R Z1145 u85 85)⟩⟩,⟨⟨(R u1 Z89 1),Z1541,(R (R Z3184 u46 46) u64 64),(R u1 Z89 1)⟩,⟨(R u74 Z510 74),(R u101 Z1941 101),Z3603,(R u74 Z510 74)⟩,⟨(R u27 Z945 27),Z2583,(R Z4432 u36 36),(R u27 Z945 27)⟩,⟨Z1205,Z2802,Z7134,Z1205⟩⟩,⟨⟨(R (R Z167 u8 8) u36 36),(R u91 Z1597 91),(R u128 Z3294 128),(R (R Z167 u8 8) u36 36)⟩,⟨Z671,(R u110 (R u74 Z2150 74) 110),Z3756,Z671⟩,⟨Z1027,Z2626,Z4640,Z1027⟩,⟨(R u72 Z1246 72),Z2866,(R (R (R (R Z7493 u21 21) u40 40) u85 85) u104 104),(R u72 Z1246 72)⟩⟩⟩,⟨⟨⟨(R u65 Z22 65),(R u91 Z1422 91),(R u57 Z2954 57),(R (R (R (R Z7610 u21 21) u40 40) u85 85) u104 104)⟩,⟨(R Z323 u8 8),Z1763,Z3373,(R Z323 u8 8)⟩,⟨(R u111 Z770 111),(R u110 (R Z2380 u109 109) 110),Z3875,(R u111 Z770 111)⟩,⟨(R Z1117 u21 21),Z2687,Z5409,(R Z1117 u21 21)⟩⟩,⟨⟨(R u1 Z45 1),Z1507,(R u57 Z3118 57),(R u1 Z45 1)⟩,⟨(R u65 Z450 65),(R u101 Z1890 101),Z3512,(R u65 Z450 65)⟩,⟨Z918,Z2558,Z4264,Z918⟩,⟨Z1167,Z2771,(R (R Z6951 u40 40) u104 104),Z1167⟩⟩,⟨⟨(R u1 Z99 1),(R u27 Z1554 27),(R u128 Z3197 128),(R u1 Z99 1)⟩,⟨(R u91 Z554 91),(R u111 (R u101 Z1995 101) 111),Z3619,(R u91 Z554 91)⟩,⟨(R u91 Z973 91),Z2587,Z4508,(R u91 Z973 91)⟩,⟨(R Z1222 u8 8),Z2806,(R (R Z7312 u40 40) u104 104),(R Z1222 u8 8)⟩⟩,⟨⟨Z191,(R u16 Z1620 16),(R u128 Z3301 128),Z191⟩,⟨(R u16 Z685 16),(R u110 (R u74 Z2162 74) 110),Z3810,(R u16 Z685 16)⟩,⟨Z1034,(R Z2644 u123 123),(R Z5015 u36 36),Z1034⟩,⟨(R (R Z1331 u10 10) u25 25),(R u128 Z2887 128),(R (R Z7523 u40 40) u104 104),(R (R Z1331 u10 10) u25 25)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),(R u91 Z1426 91),(R u121 Z2976 121),(R (R Z7664 u40 40) u104 104)⟩,⟨(R u72 Z380 72),Z1814,Z3380,(R u72 Z380 72)⟩,⟨(R u16 (R Z798 u8 8) 16),(R u111 (R Z2434 u109 109) 111),Z3882,(R u16 (R Z798 u8 8) 16)⟩,⟨Z1135,Z2700,(R Z5775 u36 36),Z1135⟩⟩,⟨⟨(R u65 Z65 65),Z1518,(R u121 Z3142 121),(R u65 Z65 65)⟩,⟨(R u74 Z497 74),(R u101 Z1899 101),Z3546,(R u74 Z497 74)⟩,⟨Z929,Z2570,Z4324,Z929⟩,⟨Z1184,(R Z2778 u38 38),(R (R Z6968 u21 21) u85 85),Z1184⟩⟩,⟨⟨(R u65 Z118 65),(R u27 Z1571 27),(R u110 Z3204 110),(R u65 Z118 65)⟩,⟨(R u44 (R u16 Z583 16) 44),(R u111 (R u101 Z1999 101) 111),Z3637,(R u44 (R u16 Z583 16) 44)⟩,⟨Z1001,Z2591,(R Z4568 u36 36),Z1001⟩,⟨(R u72 Z1230 72),Z2847,(R (R Z7362 u40 40) u104 104),(R u72 Z1230 72)⟩⟩,⟨⟨(R u101 (R u65 Z227 65) 101),(R Z1653 u80 80),(R u128 (R Z3311 u112 112) 128),(R u101 (R u65 Z227 65) 101)⟩,⟨(R u110 Z707 110),(R u48 (R u44 Z2224 44) 48),Z3823,(R u110 Z707 110)⟩,⟨Z1039,Z2649,Z5084,Z1039⟩,⟨(R u74 Z1353 74),(R u128 Z2900 128),(R (R Z7544 u40 40) u104 104),(R u74 Z1353 74)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z1476,(R u121 Z2980 121),(R (R Z7745 u40 40) u104 104)⟩,⟨(R (R (R u72 Z401 72) u80 80) u104 104),Z1860,Z3441,(R (R (R u72 Z401 72) u80 80) u104 104)⟩,⟨Z883,(R u121 Z2523 121),(R Z4084 u36 36),Z883⟩,⟨Z1139,(R u101 Z2734 101),Z5863,Z1139⟩⟩,⟨⟨(R u74 (R u65 Z69 65) 74),Z1530,Z3167,(R u74 (R u65 Z69 65) 74)⟩,⟨(R u74 Z506 74),(R u101 Z1937 101),Z3572,(R u74 Z506 74)⟩,⟨Z933,Z2578,Z4360,Z933⟩,⟨(R Z1197 u85 85),Z2792,Z7091,(R Z1197 u85 85)⟩⟩,⟨⟨Z141,(R u91 Z1586 91),(R u128 Z3239 128),Z141⟩,⟨Z640,(R Z2112 u109 109),Z3644,Z640⟩,⟨Z1011,Z2600,(R Z4584 u36 36),Z1011⟩,⟨(R u72 Z1239 72),Z2856,(R (R Z7489 u21 21) u85 85),(R u72 Z1239 72)⟩⟩,⟨⟨(R (R Z269 u8 8) u38 38),(R u101 (R u65 Z1698 65) 101),Z3322,(R (R Z269 u8 8) u38 38)⟩,⟨(R u110 Z717 110),(R u48 (R u44 Z2236 44) 48),Z3835,(R u110 Z717 110)⟩,⟨Z1107,Z2656,(R Z5153 u36 36),Z1107⟩,⟨(R u91 Z1380 91),(R u57 Z2923 57),(R (R (R (R Z7580 u21 21) u40 40) u85 85) u104 104),(R u91 Z1380 91)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),(R (R u91 (R Z1393 u89 89) 91) u123 123),(R u57 Z2950 57),(R (R (R (R Z7597 u21 21) u40 40) u85 85) u104 104)⟩,⟨Z298,(R (R Z1735 u36 36) u38 38),Z3357,Z298⟩,⟨Z764,(R (R u110 (R Z2377 u109 109) 110) u112 112),Z3866,Z764⟩,⟨Z1113,(R Z2668 u36 36),Z5404,Z1113⟩⟩,⟨⟨(R u1 Z39 1),Z1501,(R (R Z3102 u108 108) u123 123),Z7849⟩,⟨(R u74 (R u65 Z434 65) 74),(R u37 Z1885 37),Z3508,(R u74 (R u65 Z434 65) 74)⟩,⟨Z905,Z2553,(R Z4150 u36 36),Z905⟩,⟨Z1148,Z2764,(R (R Z6860 u40 40) u104 104),Z1148⟩⟩,⟨⟨(R u1 Z90 1),Z1542,(R u128 Z3188 128),(R u1 Z90 1)⟩,⟨(R u74 Z511 74),(R u37 Z1970 37),Z3613,(R u74 Z511 74)⟩,⟨(R u27 Z954 27),Z2584,Z4448,(R u27 Z954 27)⟩,⟨Z1208,Z2803,(R (R Z7148 u40 40) u104 104),Z1208⟩⟩,⟨⟨(R u72 Z184 72),Z1606,(R u128 Z3295 128),(R u72 Z184 72)⟩,⟨(R u16 Z673 16),(R u74 Z2152 74),Z3776,(R u16 Z673 16)⟩,⟨Z1028,Z2630,Z4680,Z1028⟩,⟨(R u72 Z1247 72),Z2872,(R (R Z7497 u21 21) u85 85),(R u72 Z1247 72)⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),(R u91 Z1423 91),(R u121 Z2973 121),(R (R Z7644 u40 40) u104 104)⟩,⟨(R Z324 u8 8),Z1765,Z3375,(R Z324 u8 8)⟩,⟨(R Z771 u80 80),(R (R u111 (R Z2429 u109 109) 111) u112 112),Z3879,(R Z771 u80 80)⟩,⟨Z1132,Z2688,Z5412,Z1132⟩⟩,⟨⟨(R u65 Z62 65),Z1509,(R u121 Z3132 121),(R u65 Z62 65)⟩,⟨(R u74 Z488 74),(R u101 Z1892 101),Z3528,(R u74 Z488 74)⟩,⟨Z920,Z2560,(R Z4276 u36 36),Z920⟩,⟨(R Z1170 u21 21),(R Z2774 u38 38),Z6956,(R Z1170 u21 21)⟩⟩,⟨⟨(R u1 Z100 1),(R u27 Z1558 27),(R u128 (R u110 Z3198 110) 128),(R u1 Z100 1)⟩,⟨(R u91 Z557 91),(R u101 Z1996 101),Z3620,(R u91 Z557 91)⟩,⟨(R u91 Z977 91),Z2588,(R Z4516 u36 36),(R u91 Z977 91)⟩,⟨(R Z1224 u8 8),Z2813,(R (R (R (R Z7324 u21 21) u40 40) u85 85) u104 104),(R Z1224 u8 8)⟩⟩,⟨⟨(R u37 (R u1 Z201 1) 37),(R Z1628 u64 64),(R u128 Z3303 128),(R u37 (R u1 Z201 1) 37)⟩,⟨(R u74 Z702 74),(R u111 Z2207 111),Z3811,(R u74 Z702 74)⟩,⟨Z1035,(R Z2646 u123 123),Z5059,Z1035⟩,⟨(R u74 Z1345 74),Z2889,(R (R Z7531 u40 40) u104 104),(R u74 Z1345 74)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),(R u91 Z1427 91),(R u121 Z2977 121),(R (R Z7665 u40 40) u104 104)⟩,⟨(R u72 Z382 72),Z1847,Z3382,(R u72 Z382 72)⟩,⟨(R u65 Z859 65),(R u57 Z2490 57),Z3884,(R u65 Z859 65)⟩,⟨Z1136,(R u37 Z2703 37),Z5853,Z1136⟩⟩,⟨⟨(R u74 (R u65 Z66 65) 74),Z1521,(R u121 Z3144 121),(R u74 (R u65 Z66 65) 74)⟩,⟨(R u74 Z498 74),(R u101 Z1903 101),Z3547,(R u74 Z498 74)⟩,⟨Z930,Z2573,(R Z4332 u36 36),Z930⟩,⟨Z1194,(R Z2779 u38 38),(R (R Z7060 u40 40) u104 104),Z1194⟩⟩,⟨⟨(R u65 Z125 65),(R u91 Z1580 91),Z3211,(R u65 Z125 65)⟩,⟨(R u74 Z593 74),(R u101 Z2000 101),Z3639,(R u74 Z593 74)⟩,⟨Z1002,Z2592,(R Z4572 u36 36),Z1002⟩,⟨(R u72 Z1233 72),Z2850,(R (R Z7373 u40 40) u104 104),(R u72 Z1233 72)⟩⟩,⟨⟨(R u101 (R u65 Z233 65) 101),(R u37 (R u1 Z1666 1) 37),(R u128 (R Z3314 u112 112) 128),(R u101 (R u65 Z233 65) 101)⟩,⟨(R u74 Z714 74),(R u48 (R u44 Z2229 44) 48),Z3824,(R u74 Z714 74)⟩,⟨Z1041,Z2651,Z5104,Z1041⟩,⟨(R Z1355 u89 89),(R u128 Z2903 128),(R (R Z7567 u21 21) u85 85),(R Z1355 u89 89)⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z1483,(R u121 Z2981 121),(R (R Z7746 u40 40) u104 104)⟩,⟨(R (R u72 Z402 72) u104 104),(R (R Z1865 u104 104) u108 108),Z3472,(R (R u72 Z402 72) u104 104)⟩,⟨Z894,(R u121 Z2529 121),Z4088,Z894⟩,⟨Z1140,(R u101 Z2738 101),(R (R Z6723 u40 40) u104 104),Z1140⟩⟩,⟨⟨(R u74 (R u65 Z70 65) 74),Z1533,(R Z3180 u64 64),(R u74 (R u65 Z70 65) 74)⟩,⟨(R u74 Z507 74),(R u101 Z1938 101),Z3574,(R u74 Z507 74)⟩,⟨Z934,Z2579,Z4364,Z934⟩,⟨(R Z1198 u85 85),Z2797,Z7092,(R Z1198 u85 85)⟩⟩,⟨⟨(R (R Z163 u8 8) u36 36),(R u91 Z1590 91),(R u128 (R u111 Z3240 111) 128),(R (R Z163 u8 8) u36 36)⟩,⟨Z665,Z2117,Z3645,Z665⟩,⟨Z1012,Z2606,(R Z4588 u36 36),Z1012⟩,⟨(R u72 Z1241 72),Z2859,(R (R Z7490 u21 21) u85 85),(R u72 Z1241 72)⟩⟩,⟨⟨(R (R Z270 u8 8) u38 38),(R u101 (R u65 Z1703 65) 101),Z3326,(R (R Z270 u8 8) u38 38)⟩,⟨Z724,(R u48 (R u44 Z2242 44) 48),Z3841,Z724⟩,⟨Z1108,Z2658,Z5208,Z1108⟩,⟨(R u91 Z1381 91),(R (R u57 (R Z2929 u25 25) 57) u59 59),(R (R Z7585 u21 21) u85 85),(R u91 Z1381 91)⟩⟩⟩⟩⟩
  exact refute (finish_target 5 217 (init4 good) p11193 ok11193)
