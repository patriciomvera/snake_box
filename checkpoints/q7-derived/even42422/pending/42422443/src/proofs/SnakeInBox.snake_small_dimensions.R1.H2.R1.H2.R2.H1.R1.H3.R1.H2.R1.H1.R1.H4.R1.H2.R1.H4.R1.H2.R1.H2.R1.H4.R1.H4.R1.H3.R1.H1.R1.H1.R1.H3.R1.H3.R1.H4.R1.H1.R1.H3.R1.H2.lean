import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H3_R1_H3_R1_H4_R1_H1_R1_H3_R1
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
private def s37809 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3178785) (lf 57349) (lf 57349)) (node (lf 6641602578041397330052) (lf 9150359765465805717532) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 12953575611) (lf 1112511164086730778) (lf 12953575611) (lf 12953575611)) (node (lf 16846282987) (lf 8781370833098833657870) (lf 16846282987) (lf 16846282987))) (node (node (lf 122891) (lf 3211625) (lf 122891) (lf 122891)) (node (lf 33538393350181) (lf 8855464068462118993960) (lf 33538393350181) (lf 33538393350181)) (node (lf 745539) (lf 1112511166368432188) (lf 745539) (lf 745539)) (node (lf 16175194345) (lf 1062957274534608922) (lf 16175194345) (lf 16175194345))) (node (node (lf 10805780631) (lf 123155503644696) (lf 10805780631) (lf 10805780631)) (node (lf 11216124826914795126824) (lf 1135039060915486832) (lf 11216124826914795126824) (lf 11216124826914795126824)) (node (lf 1826911) (lf 8559982879317617229832) (lf 1826911) (lf 1826911)) (node (lf 1121531563521933496) (lf 8707863092075386617892) (lf 1121531563521933496) (lf 1121531563521933496))) (node (node (lf 122606352326799) (lf 138550545711156) (lf 122606352326799) (lf 122606352326799)) (node (lf 12953526425) (lf 806222408020246540) (lf 12953526425) (lf 12953526425)) (node (lf 134705812644005) (lf 8191048000041778364428) (lf 134705812644005) (lf 134705812644005)) (lf 70926889590897))) (node (node (node (lf 1204359) (lf 3309873) (lf 1204359) (lf 1204359)) (node (lf 1384489) (lf 9150611967044938924060) (lf 1384489) (lf 1384489)) (node (lf 35737953509409) (lf 135802840678432) (lf 35737953509409) (lf 35737953509409)) (node (lf 139104396091621) (lf 9445525677347623534606) (lf 139104396091621) (lf 139104396091621))) (node (node (lf 9961593105863866925062) (lf 3391859) (lf 9961593105863866925062) (lf 9961593105863866925062)) (node (lf 15906218149) (lf 1035937877001551916) (lf 15906218149) (lf 15906218149)) (node (lf 14430150867) (lf 129755526299699) (lf 14430150867) (lf 14430150867)) (node (lf 111830139851395718072385586) (lf 8560027928508030550048) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 120407194837147) (lf 139648446742556) (lf 120407194837147) (lf 120407194837147)) (node (lf 1080969475564880040) (lf 9298240002412830916708) (lf 1080969475564880040) (lf 1080969475564880040)) (node (lf 140202699612375) (lf 8191093033839028895752) (lf 140202699612375) (lf 140202699612375)) (node (lf 8389615677) (lf 1071964475265761328) (lf 8389615677) (lf 8389615677))) (node (node (lf 35736342732825) (lf 16107765872) (lf 35736342732825) (lf 35736342732825)) (node (lf 9224227824150620029082) (lf 999897532962947084) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 15638257831) (lf 882795696313630732) (lf 15638257831) (lf 15638257831)) (lf 141304358904033))) (node (node (node (lf 1613957) (lf 3350935) (lf 1613957) (lf 1613957)) (node (lf 97318121824393) (lf 8855211866882985787432) (lf 97318121824393) (lf 97318121824393)) (node (lf 9445602264933595545776) (lf 107763146350628) (lf 9445602264933595545776) (lf 9445602264933595545776)) (node (lf 110620845065368920025317422) (lf 8707908115977032499214) (lf 110620845065368920025317422) (lf 110620845065368920025317422))) (node (node (lf 12147957907) (lf 3211649) (lf 12147957907) (lf 12147957907)) (node (lf 26941189316623) (lf 9371981911925203976236) (lf 26941189316623) (lf 26941189316623)) (node (lf 14967038103) (lf 1112519965682810988) (lf 14967038103) (lf 14967038103)) (node (lf 9224480056518695862450) (lf 9445579730438756728864) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 2214830093) (lf 98967321215016) (lf 2214830093) (lf 2214830093)) (node (lf 12685058213) (lf 720650715156185096) (lf 12685058213) (lf 12685058213)) (node (lf 794657) (lf 8781496930589865377800) (lf 794657) (lf 794657)) (node (lf 1153060609606975676) (lf 8560289152679581302844) (lf 1153060609606975676) (lf 1153060609606975676))) (node (node (lf 864779649745649816) (lf 136354743648356) (lf 864779649745649816) (lf 864779649745649816)) (node (lf 139101174472891) (lf 1112485874513608718) (lf 139101174472891) (lf 139101174472891)) (node (lf 13282196226605860028456) (lf 8707709956493916209164) (lf 13282196226605860028456) (lf 13282196226605860028456)) (lf 9482770504547611443392))) (node (node (node (lf 1122313) (lf 3277149) (lf 1122313) (lf 1122313)) (node (lf 8560118005452542083208) (lf 1035937876733116456) (lf 8560118005452542083208) (lf 8560118005452542083208)) (node (lf 14362935430) (lf 999897535378866224) (lf 14362935430) (lf 14362935430)) (node (lf 62129856946281) (lf 8560027925209495666714) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 2080563219) (lf 131954818023491) (lf 2080563219) (lf 2080563219)) (node (lf 12819226767) (lf 9298185939426093072448) (lf 12819226767) (lf 12819226767)) (node (lf 745555) (lf 5903597689503081414664) (lf 745555) (lf 745555)) (node (lf 1040503) (lf 8191147092427720228900) (lf 1040503) (lf 1040503))) (node (node (lf 52229017165851) (lf 125355869110316) (lf 52229017165851) (lf 52229017165851)) (node (lf 2023615) (lf 999873890375589896) (lf 2023615) (lf 2023615)) (node (lf 59930430972003) (lf 9445804897225986129928) (lf 59930430972003) (lf 59930430972003)) (node (lf 9445881521099734106334) (lf 1153049061110055016) (lf 9445881521099734106334) (lf 9445881521099734106334))) (node (node (lf 55528088969251) (lf 8265096191712208519192) (lf 55528088969251) (lf 55528088969251)) (node (lf 7084401006900703232156) (lf 1062947927880466446) (lf 7084401006900703232156) (lf 7084401006900703232156)) (node (lf 136904835670185) (lf 9445795892225754628108) (lf 136904835670185) (lf 136904835670185)) (lf 3260685)))) (node (node (node (node (lf 548869) (lf 3293473) (lf 548869) (lf 548869)) (node (lf 8412526040113556504708) (lf 9150449837458353291292) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 12819325103) (lf 1112519960179884058) (lf 12819325103) (lf 12819325103)) (node (lf 1941613) (lf 882795696447848462) (lf 1941613) (lf 1941613))) (node (node (lf 1206988890263601156) (lf 3244397) (lf 1206988890263601156) (lf 1206988890263601156)) (node (lf 59927477755949) (lf 9298239969427482083368) (lf 59927477755949) (lf 59927477755949)) (node (lf 1925339) (lf 1071960077420576828) (lf 1925339) (lf 1925339)) (node (lf 16175194289) (lf 8707863086577828479002) (lf 16175194289) (lf 16175194289))) (node (node (lf 12416458905) (lf 86871887822876) (lf 12416458905) (lf 12416458905)) (node (lf 106114751783085) (lf 8265105231896812109908) (lf 106114751783085) (lf 106114751783085)) (node (lf 69825364451359) (lf 6051252706886319079432) (lf 69825364451359) (lf 69825364451359)) (node (lf 8523833403) (lf 8781713118765142343716) (lf 8523833403) (lf 8523833403))) (node (node (lf 122608365592731) (lf 138550948364346) (lf 122608365592731) (lf 122608365592731)) (node (lf 16711622809) (lf 806232303625043980) (lf 16711622809) (lf 16711622809)) (node (lf 130307497435301) (lf 9445426597056309575692) (lf 130307497435301) (lf 130307497435301)) (lf 70926889394241))) (node (node (node (lf 1089541) (lf 3424565) (lf 1089541) (lf 1089541)) (node (lf 26940786647049) (lf 9298239962830412316700) (lf 26940786647049) (lf 26940786647049)) (node (lf 106115691421873) (lf 1112516662047604768) (lf 106115691421873) (lf 106115691421873)) (node (lf 1135039063399416036) (lf 8707709957593427836942) (lf 1135039063399416036) (lf 1135039063399416036))) (node (node (lf 11678113926) (lf 3252619) (lf 11678113926) (lf 11678113926)) (node (lf 103915728511141) (lf 8265096202707324796972) (lf 103915728511141) (lf 103915728511141)) (node (lf 14430134419) (lf 130855038509166) (lf 14430134419) (lf 14430134419)) (node (lf 2007251) (lf 6936768493214165762080) (lf 2007251) (lf 2007251))) (node (node (lf 981871590655615122) (lf 98966650126366) (lf 981871590655615122) (lf 981871590655615122)) (node (lf 417827) (lf 9298276037806919712880) (lf 417827) (lf 417827)) (node (lf 1144037465621479638) (lf 9445471630853560107016) (lf 1144037465621479638) (lf 1144037465621479638)) (node (lf 8389566573) (lf 8781650074967428808752) (lf 8389566573) (lf 8389566573))) (node (node (lf 10625756967207516225564) (lf 131955623329876) (lf 10625756967207516225564) (lf 10625756967207516225564)) (node (lf 68723570860085) (lf 1112518859728715788) (lf 68723570860085) (lf 68723570860085)) (node (lf 1908841) (lf 8781388846397831544844) (lf 1908841) (lf 1908841)) (lf 141304224751841))) (node (node (node (lf 1543577607) (lf 3547567) (lf 1543577607) (lf 1543577607)) (node (lf 97318121808009) (lf 900818892795314216) (lf 97318121808009) (lf 97318121808009)) (node (lf 680003) (lf 1044933530847346724) (lf 680003) (lf 680003)) (node (lf 140203907735787) (lf 9445795893325266255886) (lf 140203907735787) (lf 140203907735787))) (node (node (lf 10537345157) (lf 10469531676) (lf 10537345157) (lf 10537345157)) (node (lf 61026184060943) (lf 1035937877135769646) (lf 61026184060943) (lf 61026184060943)) (node (lf 5839167513) (lf 5682227753418909384712) (lf 5839167513) (lf 5839167513)) (node (lf 7852433461) (lf 1071964474192019488) (lf 7852433461) (lf 7852433461))) (node (node (lf 88521223397517) (lf 123156577386536) (lf 88521223397517) (lf 88521223397517)) (node (lf 516135) (lf 738665113665699848) (lf 516135) (lf 516135)) (node (lf 15101321377) (lf 1062957273326649352) (lf 15101321377) (lf 15101321377)) (node (lf 2089087) (lf 8707908141265799938108) (lf 2089087) (lf 2089087))) (node (node (lf 1008911880453079192) (lf 138554572243056) (lf 1008911880453079192) (lf 1008911880453079192)) (node (lf 139100906021037) (lf 1112492471583473678) (lf 139100906021037) (lf 139100906021037)) (node (lf 136905372803303) (lf 1044942875085570060) (lf 136905372803303) (lf 136905372803303)) (lf 3318163))) (node (node (node (lf 9740061028098481635332) (lf 3211615) (lf 9740061028098481635332) (lf 9740061028098481635332)) (node (lf 12550791341) (lf 1144024267790204968) (lf 12550791341) (lf 12550791341)) (node (lf 1646789) (lf 1062947930162167856) (lf 1646789) (lf 1646789)) (node (lf 62129856913457) (lf 882802294323019802) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 14429659287) (lf 1135030259721961539) (lf 14429659287) (lf 14429659287)) (node (lf 131404458745999) (lf 9298276011418640646208) (lf 131404458745999) (lf 131404458745999)) (node (lf 14967070931) (lf 882783601417109512) (lf 14967070931) (lf 14967070931)) (node (lf 2089207) (lf 9445525689442251440164) (lf 2089207) (lf 2089207))) (node (node (lf 52229017165839) (lf 139649520484396) (lf 52229017165839) (lf 52229017165839)) (node (lf 9076653869361316282518) (lf 1044909887320383496) (lf 9076653869361316282518) (lf 9076653869361316282518)) (node (lf 64328745918501) (lf 6936615359831718608908) (lf 64328745918501) (lf 64328745918501)) (node (lf 9408965512754617893054) (lf 8707908159957497610334) (lf 9408965512754617893054) (lf 9408965512754617893054))) (node (node (lf 88253503491431971867082756) (lf 9150593950447406153752) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 9298010295745849426076) (lf 1152999578522771470) (lf 9298010295745849426076) (lf 9298010295745849426076)) (node (lf 9150634525732254580904) (lf 6936669404126758780942) (lf 9150634525732254580904) (lf 9150634525732254580904)) (lf 3211535)))) (node (node (node (node (lf 155659) (lf 3227941) (lf 155659) (lf 155659)) (node (lf 11745435815) (lf 1135017067730141212) (lf 11745435815) (lf 11745435815)) (node (lf 17114325167) (lf 1112479278651703328) (lf 17114325167) (lf 17114325167)) (node (lf 13429734148749317144620) (lf 8781388847497343172622) (lf 13429734148749317144620) (lf 13429734148749317144620))) (node (node (lf 94568470126724) (lf 3162479) (lf 94568470126724) (lf 94568470126724)) (node (lf 59926403915789) (lf 9372080988917983051816) (lf 59926403915789) (lf 59926403915789)) (node (lf 7449731087) (lf 122058944790579) (lf 7449731087) (lf 7449731087)) (node (lf 17248952557) (lf 9445777885523826507802) (lf 17248952557) (lf 17248952557))) (node (node (lf 1269787) (lf 13423050780) (lf 1269787) (lf 1269787)) (node (lf 106114751766697) (lf 8855464099248444571744) (lf 106114751766697) (lf 106114751766697)) (node (lf 105785658228184424664186910) (lf 8191075019440519381000) (lf 105785658228184424664186910) (lf 105785658228184424664186910)) (node (lf 16980598971) (lf 8191201142220318539824) (lf 16980598971) (lf 16980598971))) (node (node (lf 8191075032088930599054) (lf 131954281152576) (lf 8191075032088930599054) (lf 8191075032088930599054)) (node (lf 12819341499) (lf 806241099718197260) (lf 12819341499) (lf 12819341499)) (node (lf 8707908163813707907236) (lf 882793497290342412) (lf 8707908163813707907236) (lf 8707908163813707907236)) (lf 70926084087873))) (node (node (node (lf 9463472261) (lf 3473719) (lf 9463472261) (lf 9463472261)) (node (lf 31339370061833) (lf 9372080982320913285148) (lf 31339370061833) (lf 31339370061833)) (node (lf 106115557171361) (lf 1112519960582537248) (lf 106115557171361) (lf 106115557171361)) (node (lf 1135039063399366828) (lf 1044942875219787790) (lf 1135039063399366828) (lf 1135039063399366828))) (node (node (lf 1812127763) (lf 3219847) (lf 1812127763) (lf 1812127763)) (node (lf 130304812916909) (lf 8855446056262632734764) (lf 130304812916909) (lf 130304812916909)) (node (lf 696403) (lf 1044957171353976926) (lf 696403) (lf 696403)) (node (lf 2023635) (lf 8707655924293503942688) (lf 2023635) (lf 2023635))) (node (node (lf 1286173) (lf 117658348077086) (lf 1286173) (lf 1286173)) (node (lf 1466531) (lf 806221308240166920) (lf 1466531) (lf 1466531)) (node (lf 1843297) (lf 8560081958509419560968) (lf 1843297) (lf 1843297)) (node (lf 141304224768189) (lf 8781713125362212110384) (lf 141304224768189) (lf 141304224768189))) (node (node (lf 123705863954589) (lf 138552827412566) (lf 123705863954589) (lf 123705863954589)) (node (lf 35738221912093) (lf 693632411363393550) (lf 35738221912093) (lf 35738221912093)) (node (lf 62129454243881) (lf 8191147079233580695564) (lf 62129454243881) (lf 62129454243881)) (lf 141304224555201))) (node (node (node (lf 10134560903) (lf 3293515) (lf 10134560903) (lf 10134560903)) (node (lf 128104447385737) (lf 7896071247040891846696) (lf 128104447385737) (lf 128104447385737)) (node (lf 116561655931012) (lf 1071955128611618852) (lf 116561655931012) (lf 116561655931012)) (node (lf 140203773485231) (lf 6936696432321592819738) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 12147990661) (lf 16107044931) (lf 12147990661) (lf 12147990661)) (node (lf 11879702671) (lf 9298167918430513791028) (lf 11879702671) (lf 11879702671)) (node (lf 8120967253) (lf 6936606350433440595976) (lf 8120967253) (lf 8120967253)) (node (lf 16712114357) (lf 8781650066171335786528) (lf 16712114357) (lf 16712114357))) (node (node (lf 103914386186381) (lf 136350717116456) (lf 103914386186381) (lf 103914386186381)) (node (lf 1515687) (lf 846751500763291656) (lf 1515687) (lf 1515687)) (node (lf 6913040483) (lf 8707863076682223829000) (lf 6913040483) (lf 6913040483)) (node (lf 115457138711704186634616894) (lf 9445795918614033694780) (lf 115457138711704186634616894) (lf 115457138711704186634616894))) (node (node (lf 6644080675) (lf 139654889193596) (lf 6644080675) (lf 6644080675)) (node (lf 139101174472885) (lf 135802840530958) (lf 139101174472885) (lf 139101174472885)) (node (lf 132506789388489) (lf 8560289126291302236172) (lf 132506789388489) (lf 132506789388489)) (lf 3211529))) (node (node (node (lf 92919001325701) (lf 3342687) (lf 92919001325701) (lf 92919001325701)) (node (lf 12550791331) (lf 9150539916047970631720) (lf 12550791331) (lf 12550791331)) (node (lf 1646729) (lf 1153018270220443696) (lf 1646729) (lf 1646729)) (node (lf 70926084186161) (lf 8781442897289941483546) (lf 70926084186161) (lf 70926084186161))) (node (node (lf 14429708439) (lf 1135043453861691459) (lf 14429708439) (lf 14429708439)) (node (lf 62125695688749) (lf 1117015866312949856) (lf 62125695688749) (lf 62125695688749)) (node (lf 16846119067) (lf 8781289765007005958152) (lf 16846119067) (lf 16846119067)) (node (lf 8121131113) (lf 8707709969688055742500) (lf 8121131113) (lf 8121131113))) (node (node (lf 86441664369572064459407374) (lf 131953073193006) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 4362543145) (lf 1062947927477813256) (lf 4362543145) (lf 4362543145)) (node (lf 128108474425509) (lf 8707502790911056789516) (lf 128108474425509) (lf 128108474425509)) (node (lf 70927023841377) (lf 9445804944504986124382) (lf 70927023841377) (lf 70927023841377))) (node (node (lf 88255274414894044227608580) (lf 8264898035527627112476) (lf 88255274414894044227608580) (lf 88255274414894044227608580)) (node (lf 4362592303) (lf 720660606197432346) (lf 4362592303) (lf 4362592303)) (node (lf 7449976939) (lf 8781343811501069385742) (lf 7449976939) (lf 7449976939)) (lf 3326223)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3178801) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 15503515811) (lf 9298167905236374257692) (lf 15503515811) (lf 15503515811)) (node (lf 35738222010401) (lf 1112492472791433248) (lf 35738222010401) (lf 35738222010401)) (node (lf 132507057873125) (lf 8191147080333092323342) (lf 132507057873125) (lf 132507057873125))) (node (node (lf 94568470126724) (lf 3309935) (lf 94568470126724) (lf 94568470126724)) (node (lf 11879686285) (lf 9371756731943835041836) (lf 11879686285) (lf 11879686285)) (node (lf 1966280) (lf 127556503011379) (lf 1966280) (lf 1966280)) (node (lf 141303419314353) (lf 6493992592248802672672) (lf 141303419314353) (lf 141303419314353))) (node (node (lf 85232590957989897477251082) (lf 125354795368476) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 864788446912544936) (lf 9372026976508780085344) (lf 864788446912544936) (lf 864788446912544936)) (node (lf 123710025195679) (lf 9445453616455050592264) (lf 123710025195679) (lf 123710025195679)) (node (lf 16846250171) (lf 9445579739234849751088) (lf 16846250171) (lf 16846250171))) (node (node (lf 8191210140077751713934) (lf 14228717652) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 16845873339) (lf 107761535180812) (lf 16845873339) (lf 16845873339)) (node (lf 1892455) (lf 8781370831999322030092) (lf 1892455) (lf 1892455)) (lf 141304359002353))) (node (node (node (lf 1155205) (lf 3391803) (lf 1155205) (lf 1155205)) (node (lf 89464347826477860678582308) (lf 7084324435803647606824) (lf 89464347826477860678582308) (lf 89464347826477860678582308)) (node (lf 141300197728417) (lf 1112485875990003748) (lf 141300197728417) (lf 141300197728417)) (node (lf 69826438324271) (lf 8560289127390813863950) (lf 69826438324271) (lf 69826438324271))) (node (node (lf 1728659) (lf 3383707) (lf 1728659) (lf 1728659)) (node (lf 130303739076749) (lf 9150611975841031946284) (lf 130303739076749) (lf 130303739076749)) (node (lf 134154714497220) (lf 1112518865902731368) (lf 134154714497220) (lf 134154714497220)) (node (lf 2056371) (lf 8191201133424225517600) (lf 2056371) (lf 2056371))) (node (node (lf 33537051025421) (lf 138549069316126) (lf 33537051025421) (lf 33537051025421)) (node (lf 103916265447589) (lf 806229004821676040) (lf 103916265447589) (lf 103916265447589)) (node (lf 8657838175) (lf 882808890184925192) (lf 8657838175) (lf 8657838175)) (node (lf 141304224653501) (lf 1044942878306795580) (lf 141304224653501) (lf 141304224653501))) (node (node (lf 106113677893785) (lf 138553498501216) (lf 106113677893785) (lf 106113677893785)) (node (lf 95509714830349899919622172) (lf 738668407637180430) (lf 95509714830349899919622172) (lf 95509714830349899919622172)) (node (lf 66527500738601) (lf 9445525676248111906828) (lf 66527500738601) (lf 66527500738601)) (lf 9482770506747171700960))) (node (node (node (lf 11208351879) (lf 3342681) (lf 11208351879) (lf 11208351879)) (node (lf 128105521160329) (lf 9298023796645367906344) (lf 128105521160329) (lf 128105521160329)) (node (lf 15503909065) (lf 107763951099952) (lf 15503909065) (lf 15503909065)) (node (lf 1144046262788374702) (lf 8781370839695903424538) (lf 1144046262788374702) (lf 1144046262788374702))) (node (node (lf 954862087250788484) (lf 774711499381112872) (lf 954862087250788484) (lf 954862087250788484)) (node (lf 105015240155279) (lf 8855446067257749012544) (lf 105015240155279) (lf 105015240155279)) (node (lf 1549291054145634328) (lf 8707493781512778776584) (lf 1549291054145634328) (lf 1549291054145634328)) (node (lf 16443547861) (lf 8781713116566119088160) (lf 16443547861) (lf 16443547861))) (node (node (lf 12684861581) (lf 102266124582956) (lf 12684861581) (lf 12684861581)) (node (lf 1466535) (lf 107761266745352) (lf 1466535) (lf 1466535)) (node (lf 15772475619) (lf 8781695088973470040072) (lf 15772475619) (lf 15772475619)) (node (lf 141304358887615) (lf 1071978770259099742) (lf 141304358887615) (lf 141304358887615))) (node (node (lf 15235063971) (lf 8264916047727113371672) (lf 15235063971) (lf 15235063971)) (node (lf 103915996946589) (lf 1112511163281424398) (lf 103915996946589) (lf 103915996946589)) (node (lf 128108474212521) (lf 8707908114877520871436) (lf 128108474212521) (lf 128108474212521)) (lf 3326217))) (node (node (node (lf 7379454317793297612932) (lf 3359079) (lf 7379454317793297612932) (lf 7379454317793297612932)) (node (lf 128655344124076) (lf 8855446054063609479208) (lf 128655344124076) (lf 128655344124076)) (node (lf 128106595131529) (lf 107764756480051) (lf 128106595131529) (lf 128106595131529)) (node (lf 141303419363565) (lf 8781496940485470027802) (lf 141303419363565) (lf 141303419363565))) (node (node (lf 18143619768329) (lf 94568200896536) (lf 18143619768329) (lf 18143619768329)) (node (lf 35737416605737) (lf 1117018065336205412) (lf 35737416605737) (lf 35737416605737)) (node (lf 1567305452923551772) (lf 6493947543058389352456) (lf 1567305452923551772) (lf 1567305452923551772)) (node (lf 141303956185273) (lf 1062957275205697572) (lf 141303956185273) (lf 141303956185273))) (node (node (lf 122606352326811) (lf 105565196386356) (lf 122606352326811) (lf 122606352326811)) (node (lf 12416622761) (lf 1071931486091722760) (lf 12416622761) (lf 12416622761)) (node (lf 134706081112293) (lf 6051225687487578062860) (lf 134706081112293) (lf 134706081112293)) (lf 70927023808577)) (node (node (lf 125906229469349) (lf 9150341751067296202780) (lf 125906229469349) (lf 125906229469349)) (node (lf 4228341791) (lf 806241100657721370) (lf 4228341791) (lf 4228341791)) (node (lf 15906726115) (lf 882793497424560142) (lf 15906726115) (lf 15906726115)) (lf 3293467))))) (node (node (node (node (node (lf 90117) (lf 3211553) (lf 90117) (lf 90117)) (node (lf 8412526040113757855906) (lf 7896071240443822080028) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 12953575599) (lf 1062947928685772826) (lf 12953575599) (lf 12953575599)) (node (lf 1958123) (lf 9445453619753585475598) (lf 1958123) (lf 1958123))) (node (node (lf 221195) (lf 3309929) (lf 221195) (lf 221195)) (node (lf 26941055082509) (lf 9150611973642008690728) (lf 26941055082509) (lf 26941055082509)) (node (lf 876611) (lf 1044938479656304700) (lf 876611) (lf 876611)) (node (lf 132507192074417) (lf 1071964473789366298) (lf 132507192074417) (lf 132507192074417))) (node (node (lf 10268893321) (lf 131951596797976) (lf 10268893321) (lf 10268893321)) (node (lf 11216124835161333678124) (lf 1144046260170244208) (lf 11216124835161333678124) (lf 11216124835161333678124)) (node (lf 69825498701911) (lf 8707556831907562078216) (lf 69825498701911) (lf 69825498701911)) (node (lf 1153058410315186360) (lf 8707908128071660404772) (lf 1153058410315186360) (lf 1153058410315186360))) (node (node (lf 122608365609119) (lf 105565599039546) (lf 122608365609119) (lf 122608365609119)) (node (lf 16711688377) (lf 1112467182681440268) (lf 16711688377) (lf 16711688377)) (node (lf 128108474179749) (lf 8559982881516640485388) (lf 128108474179749) (lf 128108474179749)) (lf 70926889590881))) (node (node (node (lf 1335431) (lf 3326257) (lf 1335431) (lf 1335431)) (node (lf 22542605918217) (lf 8855473069064303984668) (lf 22542605918217) (lf 22542605918217)) (node (lf 70922862469153) (lf 1044923081459916832) (lf 70922862469153) (lf 70922862469153)) (node (lf 132507057823917) (lf 882808890587578382) (lf 132507057823917) (lf 132507057823917))) (node (node (lf 9961593105864873598986) (lf 3424627) (lf 9961593105864873598986) (lf 9961593105864873598986)) (node (lf 12684992653) (lf 1080973873275338796) (lf 12684992653) (lf 12684992653)) (node (lf 14698586323) (lf 129755526881388) (lf 14698586323) (lf 14698586323)) (node (lf 2023669) (lf 8707601881097975398432) (lf 2023669) (lf 2023669))) (node (node (lf 120409073885339) (lf 92369580261406) (lf 120409073885339) (lf 120409073885339)) (node (lf 1080969475564863656) (lf 9298276031209849946212) (lf 1080969475564863656) (lf 1080969475564863656)) (node (lf 122610245099679) (lf 8560027915313891016712) (lf 122610245099679) (lf 122610245099679)) (node (lf 8658067565) (lf 1153029268558577712) (lf 8658067565) (lf 8658067565))) (node (node (lf 53330676293661) (lf 16644636792) (lf 53330676293661) (lf 53330676293661)) (node (lf 1548349) (lf 1044933529236733964) (lf 1548349) (lf 1548349)) (node (lf 16040911075) (lf 8191093036038052151308) (lf 16040911075) (lf 16040911075)) (lf 141304358904001))) (node (node (node (lf 13221798021) (lf 3375425) (lf 13221798021) (lf 13221798021)) (node (lf 128104984289447) (lf 9150359772062875484200) (lf 128104984289447) (lf 128104984289447)) (node (lf 9445602264933595480224) (lf 135802840711204) (lf 9445602264933595480224) (lf 9445602264933595480224)) (node (lf 110621361578709332567638062) (lf 8781695092272004923406) (lf 110621361578709332567638062) (lf 110621361578709332567638062))) (node (node (lf 14295441555) (lf 3277185) (lf 14295441555) (lf 14295441555)) (node (lf 61026184060967) (lf 9298239971626505338924) (lf 61026184060967) (lf 61026184060967)) (node (lf 1108007568553951382) (lf 1153051258992459884) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 8121131061) (lf 999906880153960480) (lf 8121131061) (lf 8121131061))) (node (node (lf 4093911069) (lf 102265856147496) (lf 4093911069) (lf 4093911069)) (node (lf 16443154597) (lf 1112477078017802248) (lf 16443154597) (lf 16443154597)) (node (lf 8657838113) (lf 9445579717244617195528) (lf 8657838113) (lf 8657838113)) (node (lf 1153060609606910140) (lf 8707863105269526151228) (lf 1153060609606910140) (lf 1153060609606910140))) (node (node (lf 1008894837821505688) (lf 139653278580836) (lf 1008894837821505688) (lf 1008894837821505688)) (node (lf 103916399665325) (lf 846754799298174990) (lf 103916399665325) (lf 103916399665325)) (node (lf 132506789404901) (lf 8781496932788888633356) (lf 132506789404901) (lf 132506789404901)) (lf 9482761497348356702400))) (node (node (node (lf 9740061028098481635332) (lf 3293533) (lf 9740061028098481635332) (lf 9740061028098481635332)) (node (lf 8560118009301034123400) (lf 1080973873006903336) (lf 8560118009301034123400) (lf 8560118009301034123400)) (node (lf 15436677254) (lf 1112511165563125808) (lf 15436677254) (lf 15436677254)) (node (lf 70926084202605) (lf 8707601877799440515098) (lf 70926084202605) (lf 70926084202605))) (node (node (lf 10268893331) (lf 138551887888451) (lf 10268893331) (lf 10268893331)) (node (lf 16040583343) (lf 9150666030031676768320) (lf 16040583343) (lf 16040583343)) (node (lf 1007707) (lf 6051171642093026263048) (lf 1007707) (lf 1007707)) (node (lf 974951) (lf 8560081973902582349860) (lf 974951) (lf 974951))) (node (node (lf 18144022421519) (lf 131952938975276) (lf 18144022421519) (lf 18144022421519)) (node (lf 1368215) (lf 999897532694511624) (lf 1368215) (lf 1368215)) (node (lf 59930162520101) (lf 5903597691702104670220) (lf 59930162520101) (lf 59930162520101)) (node (lf 9445881521099734106302) (lf 1071986466840494188) (lf 9445881521099734106302) (lf 9445881521099734106302))) (node (node (lf 55528357437477) (lf 9150539907251877609496) (lf 55528357437477) (lf 55528357437477)) (node (lf 9298023808194401697964) (lf 1112518859862933518) (lf 9298023808194401697964) (lf 9298023808194401697964)) (node (lf 9150666052579048063176) (lf 9445804899425009385484) (lf 9150666052579048063176) (lf 9150666052579048063176)) (lf 3293453)))) (node (node (node (node (lf 155655) (lf 3326241) (lf 155655) (lf 155655)) (node (lf 8412526040113757855876) (lf 9298023790048298139676) (lf 8412526040113757855876) (lf 8412526040113757855876)) (node (lf 12819325087) (lf 738678303241830432) (lf 12819325087) (lf 12819325087)) (node (lf 68727060930667) (lf 8191093037137563779086) (lf 68727060930667) (lf 68727060930667))) (node (node (lf 1206988891270258698) (lf 3260781) (lf 1206988891270258698) (lf 1206988891270258698)) (node (lf 59926672416781) (lf 9372026945722454507560) (lf 59926672416781) (lf 59926672416781)) (node (lf 1917146) (lf 1112519962461585468) (lf 1917146) (lf 1917146)) (node (lf 141303419347177) (lf 8781650062872800903194) (lf 141303419347177) (lf 141303419347177))) (node (node (lf 12416393353) (lf 92369446043676) (lf 12416393353) (lf 12416393353)) (node (lf 132503030849709) (lf 9150548947436481200212) (lf 132503030849709) (lf 132503030849709)) (node (lf 69825364418591) (lf 6493974564656153624584) (lf 69825364418591) (lf 69825364418591)) (node (lf 17114833147) (lf 9445795905419894161444) (lf 17114833147) (lf 17114833147))) (node (node (lf 122606218043535) (lf 139650460008506) (lf 122606218043535) (lf 122606218043535)) (node (lf 1531963) (lf 1112477078286237708) (lf 1531963) (lf 1531963)) (node (lf 134705543946405) (lf 6051252709085342334988) (lf 134705543946405) (lf 134705543946405)) (lf 70926621089889))) (node (node (node (lf 872488965) (lf 3359031) (lf 872488965) (lf 872488965)) (node (lf 57727649128485) (lf 9372026939125384740892) (lf 57727649128485) (lf 57727649128485)) (node (lf 106115691421857) (lf 1062947929088426016) (lf 106115691421857) (lf 106115691421857)) (node (lf 1080994218402152620) (lf 8781496933888400261134) (lf 1080994218402152620) (lf 1080994218402152620))) (node (node (lf 11678236815) (lf 3408249) (lf 11678236815) (lf 11678236815)) (node (lf 97318390243469) (lf 9150539918246993887276) (lf 97318390243469) (lf 97318390243469)) (node (lf 14698569875) (lf 135805659545710) (lf 14698569875) (lf 14698569875)) (node (lf 2007219) (lf 882802294725672992) (lf 2007219) (lf 2007219))) (node (node (lf 981886983952629915) (lf 102265185058846) (lf 981886983952629915) (lf 981886983952629915)) (node (lf 417811) (lf 9372063014101892137072) (lf 417811) (lf 417811)) (node (lf 1008928926708973726) (lf 6936768480020026228744) (lf 1008928926708973726) (lf 1008928926708973726)) (node (lf 8389500989) (lf 9445732861622180626480) (lf 8389500989) (lf 8389500989))) (node (node (lf 10625756967207516225560) (lf 138552693194836) (lf 10625756967207516225560) (lf 10625756967207516225560)) (node (lf 68723570860077) (lf 1071955127001006092) (lf 68723570860077) (lf 68723570860077)) (node (lf 66527500755045) (lf 9445471633052583362572) (lf 66527500755045) (lf 66527500755045)) (lf 141304224751809))) (node (node (node (lf 2617319431) (lf 3162443) (lf 2617319431) (lf 2617319431)) (node (lf 128104984289445) (lf 900822191330246696) (lf 128104984289445) (lf 128104984289445)) (node (lf 811075) (lf 1112516662316040228) (lf 811075) (lf 811075)) (node (lf 132507192090799) (lf 9445804900524521013262) (lf 132507192090799) (lf 132507192090799))) (node (node (lf 12147990681) (lf 11274838056) (lf 12147990681) (lf 12147990681)) (node (lf 61026049777679) (lf 1117002670428586030) (lf 61026049777679) (lf 61026049777679)) (node (lf 8120967255) (lf 5903588682303826657288) (lf 8120967255) (lf 8120967255)) (node (lf 16980582645) (lf 1153029267484835872) (lf 16980582645) (lf 16980582645))) (node (node (lf 103914654638235) (lf 125355600674856) (lf 103914654638235) (lf 103914654638235)) (node (lf 93696104730989123072213014) (lf 1112479277041090568) (lf 93696104730989123072213014) (lf 93696104730989123072213014)) (node (lf 141302345490593) (lf 1071964472581406728) (lf 141302345490593) (lf 141302345490593)) (node (lf 70927023726687) (lf 8781695117560772362300) (lf 70927023726687) (lf 70927023726687))) (node (node (lf 1008911880453062808) (lf 139654083887216) (lf 1008911880453062808) (lf 1008911880453062808)) (node (lf 139100906021021) (lf 107761669398542) (lf 139100906021021) (lf 139100906021021)) (node (lf 132506789404873) (lf 1062957273595084812) (lf 132506789404873) (lf 132506789404873)) (lf 3416479))) (node (node (node (lf 1188972293469052934) (lf 3277151) (lf 1188972293469052934) (lf 1188972293469052934)) (node (lf 15772016813) (lf 7896161319033439420456) (lf 15772016813) (lf 15772016813)) (node (lf 15638012101) (lf 1112518862144634928) (lf 15638012101) (lf 15638012101)) (node (lf 70926084202545) (lf 8191147086930162090010) (lf 70926084202545) (lf 70926084202545))) (node (node (lf 10671546515) (lf 1144037459110920259) (lf 10671546515) (lf 10671546515)) (node (lf 8781505959783715618958) (lf 9372062987713613070400) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 16846151899) (lf 8190993954647226564616) (lf 16846151899) (lf 16846151899)) (node (lf 2023655) (lf 882808892063973412) (lf 2023655) (lf 2023655))) (node (node (lf 52231030448159) (lf 105564793733166) (lf 52231030448159) (lf 52231030448159)) (node (lf 4362543157) (lf 1044933528968298504) (lf 4362543157) (lf 4362543157)) (node (lf 13134604255219359170596) (lf 882783601685544972) (lf 13134604255219359170596) (lf 13134604255219359170596)) (node (lf 2105473) (lf 9445777922907221852254) (lf 2105473) (lf 2105473))) (node (node (lf 88255274414894044227608610) (lf 9298239960631389061144) (lf 88255274414894044227608610) (lf 88255274414894044227608610)) (node (lf 9298023808193998979228) (lf 1153019920428040206) (lf 9298023808193998979228) (lf 9298023808193998979228)) (node (lf 9150666052579047833768) (lf 882790198889627662) (lf 9150666052579047833768) (lf 9150666052579047833768)) (lf 3244303)))) (node (node (node (node (lf 286739) (lf 3309861) (lf 286739) (lf 286739)) (node (lf 11342766215) (lf 8855401011470265925660) (lf 11342766215) (lf 11342766215)) (node (lf 17114325151) (lf 806241101060374560) (lf 17114325151) (lf 17114325151)) (node (lf 13429788193594314407980) (lf 9445471634152094990350) (lf 13429788193594314407980) (lf 13429788193594314407980))) (node (node (lf 10470137988) (lf 3211631) (lf 10470137988) (lf 10470137988)) (node (lf 59927477723149) (lf 900815594528817196) (lf 59927477723149) (lf 59927477723149)) (node (lf 16175079625) (lf 122058945486942) (lf 16175079625) (lf 16175079625)) (node (lf 141303419347121) (lf 8781713113267584204826) (lf 141303419347121) (lf 141303419347121))) (node (node (lf 32437673631771) (lf 116558702215196) (lf 32437673631771) (lf 32437673631771)) (node (lf 132503030833321) (lf 9150612004428334268512) (lf 132503030833321) (lf 132503030833321)) (node (lf 105785658228184424664121374) (lf 8560009900915381501960) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (node (lf 17114816747) (lf 8560136023695180660784) (lf 17114816747) (lf 17114816747))) (node (node (lf 8191210140627843104918) (lf 136352327729216) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 105016045559963) (lf 1112485874379390988) (lf 105016045559963) (lf 105016045559963)) (node (lf 9003056068993060733092) (lf 8191075021639542636556) (lf 9003056068993060733092) (lf 9003056068993060733092)) (lf 116061638510497148659695712))) (node (node (node (lf 1122437) (lf 3506487) (lf 1122437) (lf 1122437)) (node (lf 57728186064937) (lf 900812295054360606) (lf 57728186064937) (lf 57728186064937)) (node (lf 141300197728441) (lf 1153019921635999776) (lf 141300197728441) (lf 141300197728441)) (node (lf 1957999) (lf 1062957273729302542) (lf 1957999) (lf 1957999))) (node (node (lf 5570224147) (lf 3391869) (lf 5570224147) (lf 5570224147)) (node (lf 130304007577741) (lf 9150593961442522431532) (lf 130304007577741) (lf 130304007577741)) (node (lf 958549) (lf 1062971569863491678) (lf 958549) (lf 958549)) (node (lf 2023603) (lf 8781442900588476366880) (lf 2023603) (lf 2023603))) (node (node (lf 18143888236557) (lf 123155906297886) (lf 18143888236557) (lf 18143888236557)) (node (lf 1466515) (lf 1112466082901360648) (lf 1466515) (lf 1466515)) (node (lf 794719) (lf 8707655911099364409352) (lf 794719) (lf 794719)) (node (lf 139105067180221) (lf 9445795912016963928112) (lf 139105067180221) (lf 139105067180221))) (node (node (lf 106113677910169) (lf 139652339056726) (lf 106113677910169) (lf 106113677910169)) (node (lf 68723839311917) (lf 806232303759261710) (lf 68723839311917) (lf 68723839311917)) (node (lf 66527500754985) (lf 8560081960708442816524) (lf 66527500754985) (lf 66527500754985)) (lf 141303956250817))) (node (node (node (lf 11208302727) (lf 3342667) (lf 11208302727) (lf 11208302727)) (node (lf 101716705222793) (lf 8265006128515753967656) (lf 101716705222793) (lf 101716705222793)) (node (lf 125357748953220) (lf 1153019921904435236) (lf 125357748953220) (lf 125357748953220)) (node (lf 140203773452463) (lf 882793498229866522) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 810733705035399300) (lf 109961632309276) (lf 810733705035399300) (lf 810733705035399300)) (node (lf 16040468655) (lf 8265006138411358617658) (lf 16040468655) (lf 16040468655)) (node (lf 6510256153) (lf 882782501905465352) (lf 6510256153) (lf 6510256153)) (node (lf 16980549861) (lf 8707908125872637149216) (lf 16980549861) (lf 16980549861))) (node (node (lf 10805813389) (lf 138549740404776) (lf 10805813389) (lf 10805813389)) (node (lf 1515671) (lf 846775145363636232) (lf 1515671) (lf 1515671)) (node (lf 15504023779) (lf 8781650052977196253192) (lf 15504023779) (lf 15504023779)) (node (lf 115457101795695841518534718) (lf 9445804925813288452156) (lf 115457101795695841518534718) (lf 115457101795695841518534718))) (node (node (lf 10699552943005363372067) (lf 6346382606463792283672) (lf 10699552943005363372067) (lf 10699552943005363372067)) (node (lf 106115557073053) (lf 999877188910473230) (lf 106115557073053) (lf 106115557073053)) (node (lf 132506789388457) (lf 8707863078881247084556) (lf 132506789388457) (lf 132506789388457)) (lf 3227913))) (node (node (node (lf 756688309476966532) (lf 3514795) (lf 756688309476966532) (lf 756688309476966532)) (node (lf 15772115119) (lf 8265105207707556298792) (lf 15772115119) (lf 15772115119)) (node (lf 15638012041) (lf 1153019922709741616) (lf 15638012041) (lf 15638012041)) (node (lf 70926084153393) (lf 9445525683944693301274) (lf 70926084153393) (lf 70926084153393))) (node (node (lf 14429642887) (lf 1144050653250650179) (lf 14429642887) (lf 14429642887)) (node (lf 35737416622121) (lf 1135030264822464608) (lf 35737416622121) (lf 35737416622121)) (node (lf 1126021967331868826) (lf 9445372551661757775880) (lf 1126021967331868826) (lf 1126021967331868826)) (node (lf 8658034793) (lf 9445579732637779984420) (lf 8658034793) (lf 8658034793))) (node (node (lf 88521357615255) (lf 136351119769646) (lf 88521357615255) (lf 88521357615255)) (node (lf 4362543129) (lf 1112518859460280328) (lf 4362543129) (lf 4362543129)) (node (lf 130307497681093) (lf 8781289767206029213708) (lf 130307497681093) (lf 130307497681093)) (node (lf 70927023841345) (lf 8781713156148537688168) (lf 70927023841345) (lf 70927023841345))) (node (node (lf 125905424130211) (lf 8412471988117571960860) (lf 125905424130211) (lf 125905424130211)) (node (lf 4362592287) (lf 806232304564568090) (lf 4362592287) (lf 4362592287)) (node (lf 7315742819) (lf 6051252710184853962766) (lf 7315742819) (lf 7315742819)) (lf 3162395)))) (node (node (node (node (lf 1106053) (lf 3211569) (lf 1106053) (lf 1106053)) (node (lf 11745419399) (lf 9371954881531346681884) (lf 11745419399) (lf 11745419399)) (node (lf 35738221944865) (lf 107762877358112) (lf 35738221944865) (lf 35738221944865)) (node (lf 139104396091627) (lf 8560081961807954444302) (lf 139104396091627) (lf 139104396091627))) (node (node (lf 1171471) (lf 3408241) (lf 1171471) (lf 1171471)) (node (lf 15906250925) (lf 8265006130714777223212) (lf 15906250925) (lf 15906250925)) (node (lf 1966304) (lf 127556503625832) (lf 1966304) (lf 1966304)) (node (lf 16175145137) (lf 6936714450018637217824) (lf 16175145137) (lf 16175145137))) (node (node (lf 85232590957988797898440714) (lf 131951865233436) (lf 85232590957988797898440714) (lf 85232590957988797898440714)) (node (lf 8855301943827497320616) (lf 9298276029010826690656) (lf 8855301943827497320616) (lf 8855301943827497320616)) (node (lf 140202833862871) (lf 6493992579054663139336) (lf 140202833862871) (lf 140202833862871)) (node (lf 16846119099) (lf 999906881227702320) (lf 16846119099) (lf 16846119099))) (node (node (lf 1318945) (lf 14362935382) (lf 1318945) (lf 1318945)) (node (lf 138001394393243) (lf 107764153155596) (lf 138001394393243) (lf 138001394393243)) (node (lf 13208400238713586335782) (lf 9445453618654073847820) (lf 13208400238713586335782) (lf 13208400238713586335782)) (lf 141304359002305))) (node (node (node (lf 11074117765) (lf 3522875) (lf 11074117765) (lf 11074117765)) (node (lf 97318121824421) (lf 900814494748737576) (lf 97318121824421) (lf 97318121824421)) (node (lf 141300197695649) (lf 846775147242684452) (lf 141300197695649) (lf 141300197695649)) (node (lf 69826438094895) (lf 8707863079980758712334) (lf 69826438094895) (lf 69826438094895))) (node (node (lf 10403111059) (lf 3408255) (lf 10403111059) (lf 10403111059)) (node (lf 130304812884109) (lf 9298185928430976794668) (lf 130304812884109) (lf 130304812884109)) (node (lf 1761367) (lf 1071984266676387944) (lf 1761367) (lf 1761367)) (node (lf 1859795) (lf 8560136014899087638560) (lf 1859795) (lf 1859795))) (node (node (lf 1946378253) (lf 139648580960286) (lf 1946378253) (lf 1946378253)) (node (lf 12685090997) (lf 1112473779482869768) (lf 12685090997) (lf 12685090997)) (node (lf 6510338081) (lf 8191201120230085984264) (lf 6510338081) (lf 6510338081)) (node (lf 139104664527037) (lf 1062957276816310332) (lf 139104664527037) (lf 139104664527037))) (node (node (lf 123705863938201) (lf 139653010145376) (lf 123705863938201) (lf 123705863938201)) (node (lf 95509714830349899516968988) (lf 806234502782550030) (lf 95509714830349899516968988) (lf 95509714830349899516968988)) (node (lf 66528037642281) (lf 882808890453360652) (lf 66528037642281) (lf 66528037642281)) (lf 9482770506747171700928))) (node (node (node (lf 1171591) (lf 3178845) (lf 1171591) (lf 1171591)) (node (lf 6789194545579406164104) (lf 9371810772940340330536) (lf 6789194545579406164104) (lf 6789194545579406164104)) (node (lf 15503794311) (lf 107764153450544) (lf 15503794311) (lf 15503794311)) (node (lf 1144046262788341934) (lf 9445453626350655242266) (lf 1144046262788341934) (lf 1144046262788341934))) (node (node (lf 954862087519223940) (lf 109962437615656) (lf 954862087519223940) (lf 954862087519223940)) (node (lf 131404458762415) (lf 9150593972437638709312) (lf 131404458762415) (lf 131404458762415)) (node (lf 1549304248956272664) (lf 8781280757807751200776) (lf 1549304248956272664) (lf 1549304248956272664)) (node (lf 16443547829) (lf 9445804910420125663264) (lf 16443547829) (lf 16443547829))) (node (node (lf 846764701413228684) (lf 105564659515436) (lf 846764701413228684) (lf 846764701413228684)) (node (lf 1466519) (lf 107764153122824) (lf 1466519) (lf 1466519)) (node (lf 15504007331) (lf 9445777875628221857800) (lf 15504007331) (lf 15504007331)) (node (lf 141304358756543) (lf 1153043563551916126) (lf 141304358756543) (lf 141304358756543))) (node (node (lf 1368227) (lf 9150359763266782461976) (lf 1368227) (lf 1368227)) (node (lf 139100905971885) (lf 1044913185855266830) (lf 139100905971885) (lf 139100905971885)) (node (lf 136905372803273) (lf 8781695091172493295628) (lf 136905372803273) (lf 136905372803273)) (lf 3178765))) (node (node (node (lf 900812294652502150) (lf 3408231) (lf 900812294652502150) (lf 900812294652502150)) (node (lf 128655344107682) (lf 9150593959243499175976) (lf 128655344107682) (lf 128655344107682)) (node (lf 15638012041) (lf 107764757454908) (lf 15638012041) (lf 15638012041)) (node (lf 16175194349) (lf 9445579727140221845530) (lf 16175194349) (lf 16175194349))) (node (node (lf 1677910025) (lf 98966247473176) (lf 1677910025) (lf 1677910025)) (node (lf 62126769446957) (lf 1080990367828803686) (lf 62126769446957) (lf 62126769446957)) (node (lf 1567320846489042972) (lf 6936669400828223897608) (lf 1567320846489042972) (lf 1567320846489042972)) (node (lf 1153058410315284712) (lf 1071964474460454948) (lf 1153058410315284712) (lf 1153058410315284712))) (node (node (lf 88521357582479) (lf 13423247412) (lf 88521357582479) (lf 88521357582479)) (node (lf 12416622745) (lf 1112519958971924488) (lf 12416622745) (lf 12416622745)) (node (lf 130307766132933) (lf 6493947545257412608012) (lf 130307766132933) (lf 130307766132933)) (lf 70927023743073)) (node (node (lf 125905424130181) (lf 7084324429206577840156) (lf 125905424130181) (lf 125905424130181)) (node (lf 8523341883) (lf 1112485875318915098) (lf 8523341883) (lf 8523341883)) (node (lf 16846266603) (lf 8191075022739054264334) (lf 16846266603) (lf 16846266603)) (lf 3326235))))) (node (node (node (node (node (lf 155653) (lf 3244321) (lf 155653) (lf 155653)) (node (lf 8412490009117514285188) (lf 8265006121918684200988) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 12953575583) (lf 1112518860668239898) (lf 12953575583) (lf 12953575583)) (node (lf 1925347) (lf 6493992582353198022670) (lf 1925347) (lf 1925347))) (node (node (lf 1155085) (lf 3178861) (lf 1155085) (lf 1155085)) (node (lf 59926672416805) (lf 9298185926231953539112) (lf 59926672416805) (lf 59926672416805)) (node (lf 876635) (lf 1062952878165819452) (lf 876635) (lf 876635)) (node (lf 17248952559) (lf 1153029267082182682) (lf 17248952559) (lf 17248952559))) (node (node (lf 88520954929289) (lf 136349643374616) (lf 88520954929289) (lf 88520954929289)) (node (lf 11216124835161333678120) (lf 1135043458961997944) (lf 11216124835161333678120) (lf 11216124835161333678120)) (node (lf 53332690001951) (lf 8781343808202534502408) (lf 53332690001951) (lf 53332690001951)) (node (lf 8523849851) (lf 8781695104366632828964) (lf 8523849851) (lf 8523849851))) (node (node (lf 87421577519247) (lf 123157785346106) (lf 87421577519247) (lf 87421577519247)) (node (lf 12416524441) (lf 806229005090111500) (lf 12416524441) (lf 12416524441)) (node (lf 134706081079493) (lf 8707556834106585333772) (lf 134706081079493) (lf 134706081079493)) (lf 70926889590849))) (node (node (node (lf 1335443) (lf 3375413) (lf 1335443) (lf 1335443)) (node (lf 26940786663433) (lf 9150620974244193681436) (lf 26940786663433) (lf 26940786663433)) (node (lf 96718788228421268288241712) (lf 1044933530578911264) (lf 96718788228421268288241712) (lf 96718788228421268288241712)) (node (lf 139104396091565) (lf 8191201123528620867598) (lf 139104396091565) (lf 139104396091565))) (node (node (lf 96217938911367) (lf 3473779) (lf 96217938911367) (lf 96217938911367)) (node (lf 15906349229) (lf 1117002670294368300) (lf 15906349229) (lf 15906349229)) (node (lf 14295916691) (lf 129755526389868) (lf 14295916691) (lf 14295916691)) (node (lf 2056437) (lf 8781388857392947822624) (lf 2056437) (lf 2056437))) (node (node (lf 120409073901723) (lf 94568603549726) (lf 120409073901723) (lf 120409073901723)) (node (lf 434227) (lf 9372063007504822370404) (lf 434227) (lf 434227)) (node (lf 140202699612319) (lf 8707601867903835865096) (lf 140202699612319) (lf 140202699612319)) (node (lf 70926889492541) (lf 8560289146082511536176) (lf 70926889492541) (lf 70926889492541))) (node (node (lf 53330676293657) (lf 16913072252) (lf 53330676293657) (lf 53330676293657)) (node (lf 35738222026805) (lf 1112516660705427468) (lf 35738222026805) (lf 35738222026805)) (node (lf 16040911015) (lf 8560027917512914272268) (lf 16040911015) (lf 16040911015)) (lf 141304358772929))) (node (node (node (lf 1105927) (lf 3408193) (lf 1105927) (lf 1105927)) (node (lf 128104447402121) (lf 9371720700947792756776) (lf 128104447402121) (lf 128104447402121)) (node (lf 9445602264933327044768) (lf 999889283538378788) (lf 9445602264933327044768) (lf 9445602264933327044768)) (node (lf 110621361578709332299202606) (lf 9445777878926756741134) (lf 110621361578709332299202606) (lf 110621361578709332299202606))) (node (node (lf 14295474323) (lf 3309953) (lf 14295474323) (lf 14295474323)) (node (lf 34637904994319) (lf 9298023799943902789678) (lf 34637904994319) (lf 34637904994319)) (node (lf 6510272597) (lf 1153052358504087662) (lf 6510272597) (lf 6510272597)) (node (lf 8389566517) (lf 1044942876427747360) (lf 8389566517) (lf 8389566517))) (node (node (lf 4093878285) (lf 105564391079976) (lf 4093878285) (lf 4093878285)) (node (lf 9002857885867424759972) (lf 738665109102297096) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 8657838113) (lf 999906878543347720) (lf 8657838113) (lf 8657838113)) (node (lf 1139548161054703804) (lf 8781650081564498575420) (lf 1139548161054703804) (lf 1139548161054703804))) (node (node (lf 8265006124671624773784) (lf 139653412798566) (lf 8265006124671624773784) (lf 8265006124671624773784)) (node (lf 139100906021045) (lf 846775145766289422) (lf 139100906021045) (lf 139100906021045)) (node (lf 136904835916005) (lf 9445579719443640451084) (lf 136904835916005) (lf 136904835916005)) (lf 3162371))) (node (node (node (lf 1188963496369373188) (lf 3342685) (lf 1188963496369373188) (lf 1188963496369373188)) (node (lf 8560118009301034107016) (lf 1117002670025932840) (lf 8560118009301034107016) (lf 8560118009301034107016)) (node (lf 126458200129670) (lf 1044933531652653104) (lf 126458200129670) (lf 126458200129670)) (node (lf 62129856946225) (lf 8781388854094412939290) (lf 62129856946225) (lf 62129856946225))) (node (node (lf 10671562903) (lf 139651399532611) (lf 10671562903) (lf 10671562903)) (node (lf 16040452239) (lf 9298239982621621616704) (lf 16040452239) (lf 16040452239)) (node (lf 745499) (lf 6493893499862860808200) (lf 745499) (lf 745499)) (node (lf 974935) (lf 8707655926492527198244) (lf 974935) (lf 974935))) (node (node (lf 52229017165847) (lf 136350985551916) (lf 52229017165847) (lf 52229017165847)) (node (lf 2023591) (lf 999873892053663752) (lf 2023591) (lf 2023591)) (node (lf 59930430971941) (lf 6051171644292049518604) (lf 59930430971941) (lf 59930430971941)) (node (lf 9445881521099733975230) (lf 1153051260133310572) (lf 9445881521099733975230) (lf 9445881521099733975230))) (node (node (lf 55528894308389) (lf 8265105198911463276568) (lf 55528894308389) (lf 55528894308389)) (node (lf 9298023808194401697948) (lf 1071955127135223822) (lf 9298023808194401697948) (lf 9298023808194401697948)) (node (lf 9150666052579048063144) (lf 5903651735997144842254) (lf 9150666052579048063144) (lf 9150666052579048063144)) (lf 3326221)))) (node (node (node (node (lf 286727) (lf 3391779) (lf 286727) (lf 286727)) (node (lf 6912548903) (lf 1035937875927810076) (lf 6912548903) (lf 6912548903)) (node (lf 17114325179) (lf 806234503990509600) (lf 17114325179) (lf 17114325179)) (node (lf 68727060930661) (lf 8560027918612425900046) (lf 68727060930661) (lf 68727060930661))) (node (node (lf 9887652997285959254020) (lf 3309933) (lf 9887652997285959254020) (lf 9887652997285959254020)) (node (lf 33538124849165) (lf 9298275998224501112872) (lf 33538124849165) (lf 33538124849165)) (node (lf 7449862223) (lf 1153024870713393212) (lf 7449862223) (lf 7449862223)) (node (lf 16175177961) (lf 8707908122574102265882) (lf 16175177961) (lf 16175177961))) (node (node (lf 101715631349897) (lf 94568469331996) (lf 101715631349897) (lf 101715631349897)) (node (lf 132503030849705) (lf 9150593983432754987092) (lf 132503030849705) (lf 132503030849705)) (node (lf 105785658228184424664186958) (lf 6936696422425988169736) (lf 105785658228184424664186958) (lf 105785658228184424664186958)) (node (lf 16980599019) (lf 9445804912619148918820) (lf 16980599019) (lf 16980599019))) (node (node (lf 122608365592719) (lf 13423345728) (lf 122608365592719) (lf 122608365592719)) (node (lf 11585104751533025091634) (lf 806234502648332300) (lf 11585104751533025091634) (lf 11585104751533025091634)) (node (lf 9003074085041039229124) (lf 6493974566855176880140) (lf 9003074085041039229124) (lf 9003074085041039229124)) (lf 70926621089857))) (node (node (node (lf 2483101701) (lf 3408183) (lf 2483101701) (lf 2483101701)) (node (lf 31338833158153) (lf 9298275991627431346204) (lf 31338833158153) (lf 31338833158153)) (node (lf 141300197744801) (lf 1112518861070893088) (lf 141300197744801) (lf 141300197744801)) (node (lf 1135039063399415980) (lf 9445579720543152078862) (lf 1135039063399415980) (lf 1135039063399415980))) (node (node (lf 95668115988614) (lf 3449251) (lf 95668115988614) (lf 95668115988614)) (node (lf 130304007577765) (lf 8412724198492798189612) (lf 130304007577765) (lf 130304007577765)) (node (lf 981902380739747986) (lf 140750643159168) (lf 981902380739747986) (lf 981902380739747986)) (node (lf 2056439) (lf 8191147090228696973344) (lf 2056439) (lf 2056439))) (node (node (lf 981886983818403986) (lf 105563719991326) (lf 981886983818403986) (lf 981886983818403986)) (node (lf 1482931) (lf 9372081028500401651824) (lf 1482931) (lf 1482931)) (node (lf 1144037465621479582) (lf 882802293115060232) (lf 1144037465621479582) (lf 1144037465621479582)) (node (lf 114852675792889672658419772) (lf 8707908134668730171440) (lf 114852675792889672658419772) (lf 114852675792889672658419772))) (node (node (lf 10625756967207516209176) (lf 123159664394326) (lf 10625756967207516209176) (lf 10625756967207516209176)) (node (lf 35738221977645) (lf 1112519959240359948) (lf 35738221977645) (lf 35738221977645)) (node (lf 57731273498665) (lf 6936768482219049484300) (lf 57731273498665) (lf 57731273498665)) (lf 141304224686305))) (node (node (node (lf 1543626759) (lf 3195211) (lf 1543626759) (lf 1543626759)) (node (lf 101716168319113) (lf 900825489865179176) (lf 101716168319113) (lf 101716168319113)) (node (lf 125908377215173) (lf 1062947929356861476) (lf 125908377215173) (lf 125908377215173)) (node (lf 132507192058031) (lf 6051252716781923729434) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 14295474329) (lf 1638467) (lf 14295474329) (lf 14295474329)) (node (lf 11879702695) (lf 8264979113515059462196) (lf 11879702695) (lf 11879702695)) (node (lf 6510272537) (lf 6051162634893771505672) (lf 6510272537) (lf 6510272537)) (node (lf 16712114405) (lf 8560289137286418513952) (lf 16712114405) (lf 16712114405))) (node (node (lf 10537361549) (lf 126455112319016) (lf 10537361549) (lf 10537361549)) (node (lf 1515699) (lf 806241099449761800) (lf 1515699) (lf 1515699)) (node (lf 17248821409) (lf 1153029265874223112) (lf 17248821409) (lf 17248821409)) (node (lf 115457138711704186634747998) (lf 9445777904215524180028) (lf 115457138711704186634747998) (lf 115457138711704186634747998))) (node (node (lf 1335331) (lf 138555109113976) (lf 1335331) (lf 1335331)) (node (lf 106115557138605) (lf 107764153171982) (lf 106115557138605) (lf 106115557138605)) (node (lf 132506789404841) (lf 1071964472849842188) (lf 132506789404841) (lf 132506789404841)) (lf 3383707))) (node (node (node (lf 1188972293469052932) (lf 3293535) (lf 1188972293469052932) (lf 1188972293469052932)) (node (lf 12550774947) (lf 8265096200508301541416) (lf 12550774947) (lf 12550774947)) (node (lf 13490495625) (lf 1071955129416925232) (lf 13490495625) (lf 13490495625)) (node (lf 70926084186217) (lf 8560081968405024210970) (lf 70926084186217) (lf 70926084186217))) (node (node (lf 14429642899) (lf 1080989262411497539) (lf 14429642899) (lf 14429642899)) (node (lf 1450033) (lf 9372081002112122585152) (lf 1450033) (lf 1450033)) (node (lf 14967070875) (lf 8559928836122088685576) (lf 14967070875) (lf 14967070875)) (node (lf 2023639) (lf 8191201135623248773156) (lf 2023639) (lf 2023639))) (node (node (lf 52228882915343) (lf 13423198254) (lf 52228882915343) (lf 52228882915343)) (node (lf 3825639449) (lf 1044909888327450632) (lf 3825639449) (lf 3825639449)) (node (lf 130307766132963) (lf 8190993956846249820172) (lf 130307766132963) (lf 130307766132963)) (node (lf 70927023841401) (lf 8781713150650979549278) (lf 70927023841401) (lf 70927023841401))) (node (node (lf 88255274378863047984037892) (lf 8264852999531353325596) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 1564735) (lf 1152999578523328526) (lf 1564735) (lf 1564735)) (node (lf 9150666052578913616040) (lf 8559982882616152113166) (lf 9150666052578913616040) (lf 9150666052578913616040)) (lf 3260687)))) (node (node (node (node (lf 548883) (lf 3326245) (lf 548883) (lf 548883)) (node (lf 15503532199) (lf 8412724189696705167388) (lf 15503532199) (lf 15503532199)) (node (lf 1581121) (lf 1112485875721568288) (lf 1581121) (lf 1581121)) (node (lf 13429788191944845590572) (lf 6936768483318561112078) (lf 13429788191944845590572) (lf 13429788191944845590572))) (node (node (lf 11543879812) (lf 3260783) (lf 11543879812) (lf 11543879812)) (node (lf 11879686309) (lf 8264952087519248678956) (lf 11879686309) (lf 11879686309)) (node (lf 16107962568) (lf 122058944995422) (lf 16107962568) (lf 16107962568)) (node (lf 16175177905) (lf 9445795899922336022554) (lf 16175177905) (lf 16175177905))) (node (node (lf 85231410240267290920763402) (lf 117658213859356) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 132504104607917) (lf 9150666047623862812768) (lf 132504104607917) (lf 132504104607917)) (node (lf 123710025195735) (lf 8707583853505326350344) (lf 123710025195735) (lf 123710025195735)) (node (lf 17114816731) (lf 8707709976285125509168) (lf 17114816731) (lf 17114816731))) (node (node (lf 8191210140627843104910) (lf 138551351017536) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 138001528627387) (lf 846775145632071692) (lf 138001528627387) (lf 138001528627387)) (node (lf 9003074083391570215076) (lf 8560009903114404757516) (lf 9003074083391570215076) (lf 9003074083391570215076)) (lf 116061638510497148122693696))) (node (node (node (lf 11074084997) (lf 3522871) (lf 11074084997) (lf 11074084997)) (node (lf 57727649128457) (lf 8264916051025648255006) (lf 57727649128457) (lf 57727649128457)) (node (lf 106115557105825) (lf 1153057305031344160) (lf 106115557105825) (lf 106115557105825)) (node (lf 69826572574827) (lf 1071964472984059918) (lf 69826572574827) (lf 69826572574827))) (node (node (lf 1237139) (lf 3416479) (lf 1237139) (lf 1237139)) (node (lf 103915460010125) (lf 9298167914032467279916) (lf 103915460010125) (lf 103915460010125)) (node (lf 14295916741) (lf 1153057309192093790) (lf 14295916741) (lf 14295916741)) (node (lf 2056419) (lf 9445525687243228184608) (lf 2056419) (lf 2056419))) (node (node (lf 33537319477275) (lf 131951999451166) (lf 33537319477275) (lf 33537319477275)) (node (lf 1482805) (lf 806222407751811080) (lf 1482805) (lf 1482805)) (node (lf 8657838175) (lf 8781442887394336833544) (lf 8657838175) (lf 8657838175)) (node (lf 141304224719085) (lf 9445804919216218685488) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 123705863954585) (lf 131956428636256) (lf 123705863954585) (lf 123705863954585)) (node (lf 68723570810925) (lf 720654013691068430) (lf 68723570810925) (lf 68723570810925)) (node (lf 66528037642341) (lf 8707655913298387664908) (lf 66528037642341) (lf 66528037642341)) (lf 141303956119745))) (node (node (node (lf 1122439) (lf 3211609) (lf 1122439) (lf 1122439)) (node (lf 128105521225897) (lf 8855301938875533361192) (lf 128105521225897) (lf 128105521225897)) (node (lf 1026937276696404100) (lf 846775148047990832) (lf 1026937276696404100) (lf 1026937276696404100)) (node (lf 1144046262788374758) (lf 8560009910810986151962) (lf 1144046262788374758) (lf 1144046262788374758))) (node (node (lf 954848893111255172) (lf 1080949679992627228) (lf 954848893111255172) (lf 954848893111255172)) (node (lf 97318524477583) (lf 9298167921729048674362) (lf 97318524477583) (lf 97318524477583)) (node (lf 8120868889) (lf 8190984947447971807240) (lf 8120868889) (lf 8120868889)) (node (lf 16980549845) (lf 8781695102167609573408) (lf 16980549845) (lf 16980549845))) (node (node (lf 12684894365) (lf 139649252048936) (lf 12684894365) (lf 12684894365)) (node (lf 2023609) (lf 846751504722788360) (lf 2023609) (lf 2023609)) (node (lf 15772459235) (lf 9445732839631948070920) (lf 15772459235) (lf 15772459235)) (node (lf 141304358985967) (lf 1044957172494827614) (lf 141304358985967) (lf 141304358985967))) (node (node (lf 11208532131) (lf 7084252369413516525592) (lf 11208532131) (lf 11208532131)) (node (lf 139101174472877) (lf 999897533097164814) (lf 139101174472877) (lf 139101174472877)) (node (lf 136904835899593) (lf 8781650055176219508748) (lf 136904835899593) (lf 136904835899593)) (lf 3260681))) (node (node (node (lf 900803497552822404) (lf 3375461) (lf 900803497552822404) (lf 900803497552822404)) (node (lf 102266259734690) (lf 9150548923247225389096) (lf 102266259734690) (lf 102266259734690)) (node (lf 15638012101) (lf 1153018270221000752) (lf 15638012101) (lf 15638012101)) (node (lf 13577380161132323242032) (lf 882808891392884762) (lf 13577380161132323242032) (lf 13577380161132323242032))) (node (node (lf 7895918115861830975622) (lf 85772107743256) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 62125695688745) (lf 1035953272043389028) (lf 62125695688745) (lf 62125695688745)) (node (lf 8389402715) (lf 5903651732698609958920) (lf 8389402715) (lf 8389402715)) (node (lf 8121032761) (lf 999906880422395940) (lf 8121032761) (lf 8121032761))) (node (node (lf 88521357615247) (lf 139649654702126) (lf 88521357615247) (lf 88521357615247)) (node (lf 3825541145) (lf 1071931485487259656) (lf 3825541145) (lf 3825541145)) (node (lf 130307497681061) (lf 9445372553860781031436) (lf 130307497681061) (lf 130307497681061)) (node (lf 70927023808625) (lf 9445804952201567518828) (lf 70927023808625) (lf 70927023808625))) (node (node (lf 125906229436579) (lf 8486258964412544385052) (lf 125906229436579) (lf 125906229436579)) (node (lf 8523358271) (lf 720660610760835098) (lf 8523358271) (lf 8523358271)) (node (lf 8255283307) (lf 6493974567954688507918) (lf 8255283307) (lf 8255283307)) (lf 3195163)))) (node (node (node (node (lf 1204357) (lf 3244337) (lf 1204357) (lf 1204357)) (node (lf 15503581351) (lf 8486529180390187106332) (lf 15503581351) (lf 15503581351)) (node (lf 70922862567473) (lf 107764153319456) (lf 70922862567473) (lf 70922862567473)) (node (lf 132507057873069) (lf 8707655914397899292686) (lf 132507057873069) (lf 132507057873069))) (node (node (lf 9961448981879698046982) (lf 3482023) (lf 9961448981879698046982) (lf 9961448981879698046982)) (node (lf 12684992677) (lf 9371810775139363586092) (lf 12684992677) (lf 12684992677)) (node (lf 16107962568) (lf 127556503134312) (lf 16107962568) (lf 16107962568)) (node (lf 17248952497) (lf 882795697655808032) (lf 17248952497) (lf 17248952497))) (node (node (lf 85232590957989897410068490) (lf 136349911810076) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 1080961229026328744) (lf 9372063005305799114848) (lf 1080961229026328744) (lf 1080961229026328744)) (node (lf 123710025162911) (lf 6936714436824497684488) (lf 123710025162911) (lf 123710025162911)) (node (lf 2072701) (lf 1044942877501489200) (lf 2072701) (lf 2072701))) (node (node (lf 35736342749213) (lf 15034024032) (lf 35736342749213) (lf 35736342749213)) (node (lf 12819325083) (lf 107761535737868) (lf 12819325083) (lf 12819325083)) (node (lf 15638257891) (lf 6493992581253686394892) (lf 15638257891) (lf 15638257891)) (lf 141304358969585))) (node (node (node (lf 13221601413) (lf 3277117) (lf 13221601413) (lf 13221601413)) (node (lf 92919941079177) (lf 8264916056523206393896) (lf 92919941079177) (lf 92919941079177)) (node (lf 141300197630113) (lf 107763145793572) (lf 141300197630113) (lf 141300197630113)) (node (lf 110621361578709332567834702) (lf 8781650056275731136526) (lf 110621361578709332567834702) (lf 110621361578709332567834702))) (node (node (lf 14161240211) (lf 3441023) (lf 14161240211) (lf 14161240211)) (node (lf 8707709976289488437388) (lf 9371972904725949218860) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 14967038163) (lf 1153049059969204328) (lf 14967038163) (lf 14967038163)) (node (lf 1859763) (lf 8707709967489032486944) (lf 1859763) (lf 1859763))) (node (node (lf 4093878299) (lf 94569274638376) (lf 4093878299) (lf 4093878299)) (node (lf 12416622757) (lf 720650710592782344) (lf 12416622757) (lf 12416622757)) (node (lf 70925010329633) (lf 8560136001704948105224) (lf 70925010329633) (lf 70925010329633)) (node (lf 1153060609606975724) (lf 1071964476071067708) (lf 1153060609606975724) (lf 1153060609606975724))) (node (node (lf 123708011454621) (lf 126459138850916) (lf 123708011454621) (lf 123708011454621)) (node (lf 106115557187757) (lf 738668412200583182) (lf 106115557187757) (lf 106115557187757)) (node (lf 13282160193960349040680) (lf 8191201122429109239820) (lf 13282160193960349040680) (lf 13282160193960349040680)) (lf 9482770506747171569856))) (node (node (node (lf 1237127) (lf 3195229) (lf 1237127) (lf 1237127)) (node (lf 8560118009301034123428) (lf 1008916278968844328) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 15503908999) (lf 107763951657008) (lf 15503908999) (lf 15503908999)) (node (lf 1144045712696983726) (lf 6493992588950267789338) (lf 1144045712696983726) (lf 1144045712696983726))) (node (node (lf 954862087519273092) (lf 109962706051116) (lf 954862087519273092) (lf 954862087519273092)) (node (lf 11745419407) (lf 9298167925027583557696) (lf 11745419407) (lf 11745419407)) (node (lf 1794139) (lf 9445363544462503018504) (lf 1794139) (lf 1794139)) (node (lf 16443416757) (lf 6936768495413189017636) (lf 16443416757) (lf 16443416757))) (node (node (lf 1302559) (lf 13423181868) (lf 1302559) (lf 1302559)) (node (lf 1564839) (lf 107761267302408) (lf 1564839) (lf 1564839)) (node (lf 1053968771944571042) (lf 8781713103371979554824) (lf 1053968771944571042) (lf 1053968771944571042)) (node (lf 140204578824415) (lf 1062977068562481256) (lf 140204578824415) (lf 140204578824415))) (node (node (lf 1859747) (lf 1135017067461705752) (lf 1859747) (lf 1859747)) (node (lf 139100905971869) (lf 1044933529370951694) (lf 139100905971869) (lf 139100905971869)) (node (lf 136905372803241) (lf 9445777877827245113356) (lf 136905372803241) (lf 136905372803241)) (lf 3195149))) (node (node (node (lf 900812294652502148) (lf 3424615) (lf 900812294652502148) (lf 900812294652502148)) (node (lf 128655344124066) (lf 9298167911833444024360) (lf 128655344124066) (lf 128655344124066)) (node (lf 745551) (lf 107764756963388) (lf 745551) (lf 745551)) (node (lf 132507192107185) (lf 999906879751307290) (lf 132507192107185) (lf 132507192107185))) (node (node (lf 2214797321) (lf 105563317338136) (lf 2214797321) (lf 2214797321)) (node (lf 62126769446953) (lf 1117019164847833190) (lf 62126769446953) (lf 62126769446953)) (node (lf 1567320846086340636) (lf 882790198486974472) (lf 1567320846086340636) (lf 1567320846086340636)) (node (lf 9445854497302812360888) (lf 1153029267753271332) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 122606352326807) (lf 123157382692916) (lf 122606352326807) (lf 122606352326807)) (node (lf 16711622837) (lf 1153019920025387016) (lf 16711622837) (lf 16711622837)) (node (lf 130307766132901) (lf 6936669403027247153164) (lf 130307766132901) (lf 130307766132901)) (lf 70927023743041)) (node (node (lf 125906229502117) (lf 900814493943431196) (lf 125906229502117) (lf 125906229502117)) (node (lf 4228243487) (lf 107764153270298) (lf 4228243487) (lf 4228243487)) (node (lf 1941739) (lf 8560009904213916385294) (lf 1941739) (lf 1941739)) (lf 3440927))))) (node (node (node (node (node (lf 286725) (lf 3277089) (lf 286725) (lf 286725)) (node (lf 8412526037914533249156) (lf 8855301932278463594524) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 17114341567) (lf 1071955127940530202) (lf 17114341567) (lf 17114341567)) (node (lf 2056427) (lf 6936714440123032567822) (lf 2056427) (lf 2056427))) (node (node (lf 1206980094170578948) (lf 3195245) (lf 1206980094170578948) (lf 1206980094170578948)) (node (lf 33538393350157) (lf 9150666016837537234984) (lf 33538393350157) (lf 33538393350157)) (node (lf 12175328519692063621130) (lf 1112518862949941308) (lf 12175328519692063621130) (lf 12175328519692063621130)) (node (lf 141303419363505) (lf 8560289133987883630618) (lf 141303419363505) (lf 141303419363505))) (node (node (lf 10805780617) (lf 138548666662936) (lf 10805780617) (lf 10805780617)) (node (lf 11216124835161333661736) (lf 1144050658216755320) (lf 11216124835161333661736) (lf 11216124835161333661736)) (node (lf 69825498701855) (lf 9445426594857286320136) (lf 69825498701855) (lf 69825498701855)) (node (lf 8389615675) (lf 9445777891021384646692) (lf 8389615675) (lf 8389615675))) (node (node (lf 122606218076303) (lf 136351925076026) (lf 122606218076303) (lf 122606218076303)) (node (lf 16711622825) (lf 1112473779751305228) (lf 16711622825) (lf 16711622825)) (node (lf 134706081079461) (lf 8781343810401557757964) (lf 134706081079461) (lf 134706081079461)) (lf 70926889525313))) (node (node (node (lf 89070240841860) (lf 3391797) (lf 89070240841860) (lf 89070240841860)) (node (lf 57727649128487) (lf 9150666010240467468316) (lf 57727649128487) (lf 57727649128487)) (node (lf 96718788228421268288241696) (lf 1044923082466983968) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 139104127590573) (lf 8560136005003482988558) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 10604372102) (lf 3539315) (lf 10604372102) (lf 10604372102)) (node (lf 15906218125) (lf 1135017068803883052) (lf 15906218125) (lf 15906218125)) (node (lf 14698602707) (lf 135805525327980) (lf 14698602707) (lf 14698602707)) (node (lf 2007267) (lf 9445471644047699640352) (lf 2007267) (lf 2007267))) (node (node (lf 837756402579759250) (lf 95668115193886) (lf 837756402579759250) (lf 837756402579759250)) (node (lf 483379) (lf 9372081021903331885156) (lf 483379) (lf 483379)) (node (lf 140202699579551) (lf 8781388844198808289288) (lf 140202699579551) (lf 140202699579551)) (node (lf 8658067517) (lf 8707863098672456384560) (lf 8658067517) (lf 8658067517))) (node (node (lf 10625756950164884652056) (lf 17047289982) (lf 10625756950164884652056) (lf 10625756950164884652056)) (node (lf 68723839311931) (lf 1062947927746248716) (lf 68723839311931) (lf 68723839311931)) (node (lf 9076870068535266394278) (lf 8707601870102859120652) (lf 9076870068535266394278) (lf 9076870068535266394278)) (lf 141304224751857))) (node (node (node (lf 1006706695) (lf 3440961) (lf 1006706695) (lf 1006706695)) (node (lf 101716705222821) (lf 8264925063722461151272) (lf 101716705222821) (lf 101716705222821)) (node (lf 9445602263833815416992) (lf 999889285216452644) (lf 9445602263833815416992) (lf 9445602263833815416992)) (node (lf 132507192090855) (lf 8781713106670514438158) (lf 132507192090855) (lf 132507192090855))) (node (node (lf 14295670931) (lf 3342721) (lf 14295670931) (lf 14295670931)) (node (lf 61027123601455) (lf 1026930677881012270) (lf 61027123601455) (lf 61027123601455)) (node (lf 8120885333) (lf 5239505895649074839560) (lf 8120885333) (lf 8120885333)) (node (lf 7852564533) (lf 1062957274937262112) (lf 7852564533) (lf 7852564533))) (node (node (lf 10805813403) (lf 13423149096) (lf 10805813403) (lf 10805813403)) (node (lf 466983) (lf 806234502379896840) (lf 466983) (lf 466983)) (node (lf 17248821471) (lf 1044942874817134600) (lf 17248821471) (lf 17248821471)) (node (lf 1153060609204256956) (lf 9445732868219250393148) (lf 1153060609204256956) (lf 1153060609204256956))) (node (node (lf 1008911880453079196) (lf 136355548954736) (lf 1008911880453079196) (lf 1008911880453079196)) (node (lf 103916399599773) (lf 846754803257671694) (lf 103916399599773) (lf 103916399599773)) (node (lf 128108608659625) (lf 999906878811783180) (lf 128108608659625) (lf 128108608659625)) (lf 3227907))) (node (node (node (lf 1188972292462395396) (lf 3162463) (lf 1188972292462395396) (lf 1188972292462395396)) (node (lf 11745468579) (lf 1135017068535447592) (lf 11745468579) (lf 11745468579)) (node (lf 15436791942) (lf 1112516663121346608) (lf 15436791942) (lf 15436791942)) (node (lf 70926084202601) (lf 6936768489915630878746) (lf 70926084202601) (lf 70926084202601))) (node (node (lf 10268893319) (lf 1080987063388209219) (lf 10268893319) (lf 10268893319)) (node (lf 131403384938639) (lf 9372026958916594040896) (lf 131403384938639) (lf 131403384938639)) (node (lf 6376087579) (lf 6936615357632695353352) (lf 6376087579) (lf 6376087579)) (node (lf 2040055) (lf 8781442902787499622436) (lf 2040055) (lf 2040055))) (node (node (lf 34636831121423) (lf 138550008840236) (lf 34636831121423) (lf 34636831121423)) (node (lf 2023575) (lf 1112511162878771208) (lf 2023575) (lf 2023575)) (node (lf 64328477483045) (lf 6493893502061884063756) (lf 64328477483045) (lf 64328477483045)) (node (lf 9445881518900173848766) (lf 1153052359644938350) (lf 9445881518900173848766) (lf 9445881518900173848766))) (node (node (lf 55528894341157) (lf 9150548914451132366872) (lf 55528894341157) (lf 55528894341157)) (node (lf 9298023808194401632412) (lf 1112519959374577678) (lf 9298023808194401632412) (lf 9298023808194401632412)) (node (lf 8855486620552901755048) (lf 6493947546356924235790) (lf 8855486620552901755048) (lf 8855486620552901755048)) (lf 3162383)))) (node (node (node (node (lf 548871) (lf 3195173) (lf 548871) (lf 548871)) (node (lf 11342766243) (lf 1117002669220626460) (lf 11342766243) (lf 11342766243)) (node (lf 12819226783) (lf 738678307805233184) (lf 12819226783) (lf 12819226783)) (node (lf 13429788193594314408036) (lf 8707601871202370748430) (lf 13429788193594314408036) (lf 13429788193594314408036))) (node (node (lf 95118293049477) (lf 3342701) (lf 95118293049477) (lf 95118293049477)) (node (lf 59927477723173) (lf 9372062974519473537064) (lf 59927477723173) (lf 59927477723173)) (node (lf 6375989263) (lf 1153057306910392380) (lf 6375989263) (lf 6375989263)) (node (lf 132507057856689) (lf 8781695098869074690074) (lf 132507057856689) (lf 132507057856689))) (node (node (lf 828750302635278472) (lf 105563585773596) (lf 828750302635278472) (lf 828750302635278472)) (node (lf 132504104607919) (lf 9150593984532266614870) (lf 132504104607919) (lf 132504104607919)) (node (lf 105784551419033653416149022) (lf 882793497021906952) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (node (lf 16980599003) (lf 882808892869279792) (lf 16980599003) (lf 16980599003))) (node (node (lf 7010483411371519295630) (lf 123158187999296) (lf 7010483411371519295630) (lf 7010483411371519295630)) (node (lf 11585104751532957909018) (lf 1112479277309526028) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 9003074085041039229092) (lf 6936696424625011425292) (lf 9003074085041039229092) (lf 9003074085041039229092)) (lf 70926620958785))) (node (node (node (lf 2483134469) (lf 3424567) (lf 2483134469) (lf 2483134469)) (node (lf 57727112224777) (lf 9372062967922403770396) (lf 57727112224777) (lf 57727112224777)) (node (lf 106115557171377) (lf 1071955128343183392) (lf 106115557171377) (lf 106115557171377)) (node (lf 1135037413930598572) (lf 999906878946000910) (lf 1135037413930598572) (lf 1135037413930598572))) (node (node (lf 1204243) (lf 3187075) (lf 1204243) (lf 1204243)) (node (lf 103915728511117) (lf 8486511174787770613804) (lf 103915728511117) (lf 103915728511117)) (node (lf 1744981) (lf 140754065850496) (lf 1744981) (lf 1744981)) (node (lf 2023651) (lf 8560081971703559094304) (lf 2023651) (lf 2023651))) (node (node (lf 981886983952621714) (lf 13423067166) (lf 981886983952621714) (lf 981886983952621714)) (node (lf 1532083) (lf 9372081032898448162936) (lf 1532083) (lf 1532083)) (node (lf 1144037465621446814) (lf 8191147077034557440008) (lf 1144037465621446814) (lf 1144037465621446814)) (node (lf 141304224768237) (lf 9445777897618454413360) (lf 141304224768237) (lf 141304224768237))) (node (node (lf 106113677910173) (lf 131955757547606) (lf 106113677910173) (lf 106113677910173)) (node (lf 68723839311925) (lf 1153019920293822476) (lf 68723839311925) (lf 68723839311925)) (node (lf 66528037642343) (lf 882802293383495692) (lf 66528037642343) (lf 66528037642343)) (lf 141304224686273))) (node (node (node (lf 9597689991) (lf 3260747) (lf 9597689991) (lf 9597689991)) (node (lf 128105521160357) (lf 7822284270745919422504) (lf 128105521160357) (lf 128105521160357)) (node (lf 125358554284229) (lf 1112518861339328548) (lf 125358554284229) (lf 125358554284229)) (node (lf 140203907735727) (lf 6493974574551758274586) (lf 140203907735727) (lf 140203907735727))) (node (node (lf 14295441541) (lf 15033172035) (lf 14295441541) (lf 14295441541)) (node (lf 12819243183) (lf 8265006135112823734324) (lf 12819243183) (lf 12819243183)) (node (lf 8120885273) (lf 6493884492663606050824) (lf 8120885273) (lf 8120885273)) (node (lf 16712114389) (lf 8707863089876363362336) (lf 16712114389) (lf 16712114389))) (node (node (lf 12684861595) (lf 131952670539816) (lf 12684861595) (lf 12684861595)) (node (lf 1564857) (lf 1112485874110955528) (lf 1564857) (lf 1564857)) (node (lf 140752589668512) (lf 8560289124092278980616) (lf 140752589668512) (lf 140752589668512)) (node (lf 115457138711704186634747966) (lf 8781713131959281877052) (lf 115457138711704186634747966) (lf 115457138711704186634747966))) (node (node (lf 2617548835) (lf 139654620758136) (lf 2617548835) (lf 2617548835)) (node (lf 106115557138589) (lf 107761669955598) (lf 106115557138589) (lf 106115557138589)) (node (lf 136905372803301) (lf 1153029266142658572) (lf 136905372803301) (lf 136905372803301)) (lf 3178761))) (node (node (node (lf 92919001325703) (lf 3318163) (lf 92919001325703) (lf 92919001325703)) (node (lf 15772115117) (lf 8412670153098246389800) (lf 15772115117) (lf 15772115117)) (node (lf 1908937) (lf 1112519961656279088) (lf 1908937) (lf 1908937)) (node (lf 62129722695729) (lf 8707655920994969059354) (lf 62129722695729) (lf 62129722695729))) (node (node (lf 10671546503) (lf 1135039055815114819) (lf 10671546503) (lf 10671546503)) (node (lf 35737416622125) (lf 1080987069293920352) (lf 35737416622125) (lf 35737416622125)) (node (lf 14698569883) (lf 8707502788712033533960) (lf 14698569883) (lf 14698569883)) (node (lf 2039929) (lf 8560136017098110894116) (lf 2039929) (lf 2039929))) (node (node (lf 86441664369572614550765582) (lf 123156980039726) (lf 86441664369572614550765582) (lf 86441664369572614550765582)) (node (lf 8120639541) (lf 1112516660436992008) (lf 8120639541) (lf 8120639541)) (node (lf 128108474425541) (lf 8559928838321111941132) (lf 128108474425541) (lf 128108474425541)) (node (lf 70927023841393) (lf 9445795937305731367006) (lf 70927023841393) (lf 70927023841393))) (node (node (lf 88255274414894044026257412) (lf 900812294920142876) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 4362592315) (lf 1153057303823384590) (lf 4362592315) (lf 4362592315)) (node (lf 1925227) (lf 8707556835206096961550) (lf 1925227) (lf 1925227)) (lf 3293455)))) (node (node (node (node (lf 548899) (lf 3375401) (lf 548899) (lf 548899)) (node (lf 11745419427) (lf 9150593952646429409308) (lf 11745419427) (lf 11745419427)) (node (lf 35738356162593) (lf 846775146974248992) (lf 35738356162593) (lf 35738356162593)) (node (lf 13429788193594314358828) (lf 882802293517713422) (lf 13429788193594314358828) (lf 13429788193594314358828))) (node (node (lf 11544002701) (lf 3285391) (lf 11544002701) (lf 11544002701)) (node (lf 12685025453) (lf 9150395803058917769260) (lf 12685025453) (lf 12685025453)) (node (lf 1835208) (lf 135804585803870) (lf 1835208) (lf 1835208)) (node (lf 17248952553) (lf 9445804907121590779930) (lf 17248952553) (lf 17248952553))) (node (node (lf 85232590831888008332066826) (lf 123155772080156) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 132504104607913) (lf 9298240000213807661152) (lf 132504104607913) (lf 132504104607913)) (node (lf 140202833862875) (lf 8781370829800298774536) (lf 140202833862875) (lf 140202833862875)) (node (lf 17114816699) (lf 8781496952580097933360) (lf 17114816699) (lf 17114816699))) (node (node (lf 8191210140627843072142) (lf 139650862661696) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 12685107355) (lf 1112492471449255948) (lf 12685107355) (lf 12685107355)) (node (lf 9003074085041038983332) (lf 8707583855704349605900) (lf 9003074085041038983332) (lf 9003074085041038983332)) (lf 116061638501487749844697152))) (node (node (node (lf 13221568645) (lf 3359035) (lf 13221568645) (lf 13221568645)) (node (lf 57728185999369) (lf 8265006123018195828766) (lf 57728185999369) (lf 57728185999369)) (node (lf 141300197728433) (lf 806241101328810020) (lf 141300197728433) (lf 141300197728433)) (node (lf 69826572574767) (lf 1153029266276876302) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 1269907) (lf 3359103) (lf 1269907) (lf 1269907)) (node (lf 130304812884133) (lf 8486529189186280128556) (lf 130304812884133) (lf 130304812884133)) (node (lf 16443416773) (lf 1062977067421630568) (lf 16443416773) (lf 16443416773)) (node (lf 2056403) (lf 882808891795537952) (lf 2056403) (lf 2056403))) (node (node (lf 2214830107) (lf 136350046027806) (lf 2214830107) (lf 2214830107)) (node (lf 11363716799950966136882) (lf 1112467182413004808) (lf 11363716799950966136882) (lf 11363716799950966136882)) (node (lf 6510338081) (lf 9445525674049088651272) (lf 6510338081) (lf 6510338081)) (node (lf 141304224719037) (lf 999906882033008700) (lf 141304224719037) (lf 141304224719037))) (node (node (lf 123708011454623) (lf 136354475212896) (lf 123708011454623) (lf 123708011454623)) (node (lf 95507501207548606221221916) (lf 1112477078420455438) (lf 95507501207548606221221916) (lf 95507501207548606221221916)) (node (lf 62129454227497) (lf 8781442889593360089100) (lf 62129454227497) (lf 62129454227497)) (lf 141303419248833))) (node (node (node (lf 10134610055) (lf 3227993) (lf 10134610055) (lf 10134610055)) (node (lf 128104984289417) (lf 9150449844055423057960) (lf 128104984289417) (lf 128104984289417)) (node (lf 125358554259588) (lf 1112492473865175088) (lf 125358554259588) (lf 125358554259588)) (node (lf 1080995317913796782) (lf 8707583863400931000346) (lf 1080995317913796782) (lf 1080995317913796782))) (node (node (lf 954862087519273106) (lf 109961766527006) (lf 954862087519273106) (lf 954862087519273106)) (node (lf 131403519221927) (lf 8855401031261475225664) (lf 131403519221927) (lf 131403519221927)) (node (lf 8120967193) (lf 8559919828922833928200) (lf 8120967193) (lf 8120967193)) (node (lf 16980549813) (lf 9445777888822361391136) (lf 16980549813) (lf 16980549813))) (node (node (lf 103914654638221) (lf 95669054717996) (lf 103914654638221) (lf 103914654638221)) (node (lf 1564851) (lf 1112492471180820488) (lf 1564851) (lf 1564851)) (node (lf 15369789603) (lf 8707908112678497615880) (lf 15369789603) (lf 15369789603)) (node (lf 141304358887647) (lf 1062971571004342366) (lf 141304358887647) (lf 141304358887647))) (node (node (lf 1351843) (lf 7822194189957278826520) (lf 1351843) (lf 1351843)) (node (lf 139101174472861) (lf 999877190588547086) (lf 139101174472861) (lf 139101174472861)) (node (lf 136904835899561) (lf 9445732841830971326476) (lf 136904835899561) (lf 136904835899561)) (lf 3293449))) (node (node (node (lf 900812293645844612) (lf 3391845) (lf 900812293645844612) (lf 900812293645844612)) (node (lf 128654538801314) (lf 8412724196293774934056) (lf 128654538801314) (lf 128654538801314)) (node (lf 13490495625) (lf 1153057306105086000) (lf 13490495625) (lf 13490495625)) (node (lf 132507192107241) (lf 8560136011600552755226) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 1253401) (lf 92369177608216) (lf 1253401) (lf 1253401)) (node (lf 62126769446959) (lf 1080989268317175908) (lf 62126769446959) (lf 62126769446959)) (node (lf 1567320846489043028) (lf 6051225685288554807304) (lf 1567320846489043028) (lf 1567320846489043028)) (node (lf 113643749955258445950943288) (lf 1044942876696182820) (lf 113643749955258445950943288) (lf 113643749955258445950943288))) (node (node (lf 105014166282395) (lf 102266661453876) (lf 105014166282395) (lf 105014166282395)) (node (lf 12953526453) (lf 1071955126732570632) (lf 12953526453) (lf 12953526453)) (node (lf 125909316706469) (lf 5903651734897633214476) (lf 125909316706469) (lf 125909316706469)) (lf 70927023808609)) (node (node (lf 125905692598437) (lf 8855193845887406506012) (lf 125905692598437) (lf 125905692598437)) (node (lf 4228341807) (lf 1112477079225761818) (lf 4228341807) (lf 4228341807)) (node (lf 16040960235) (lf 6936696425724523053070) (lf 16040960235) (lf 16040960235)) (lf 3277083)))) (node (node (node (node (lf 1335429) (lf 3260721) (lf 1335429) (lf 1335429)) (node (lf 15503515783) (lf 8855464061865049227292) (lf 15503515783) (lf 15503515783)) (node (lf 70922862567457) (lf 107762877915168) (lf 70922862567457) (lf 70922862567457)) (node (lf 139104127639781) (lf 8781442890692871716878) (lf 139104127639781) (lf 139104127639781))) (node (node (lf 9961593097067773902854) (lf 3359091) (lf 9961593097067773902854) (lf 9961593097067773902854)) (node (lf 11611185293) (lf 1026930677746794540) (lf 11611185293) (lf 11611185293)) (node (lf 5704933395) (lf 135805256892520) (lf 5704933395) (lf 5704933395)) (node (lf 9445818464107210014896) (lf 8191093047033168429088) (lf 9445818464107210014896) (lf 9445818464107210014896))) (node (node (lf 102815008792731) (lf 138548935098396) (lf 102815008792731) (lf 102815008792731)) (node (lf 1080969475564880044) (lf 9150666049822886068324) (lf 1080969475564880044) (lf 1080969475564880044)) (node (lf 140202833862815) (lf 882795696045195272) (lf 140202833862815) (lf 140202833862815)) (node (lf 8389615725) (lf 1062957276011003952) (lf 8389615725) (lf 8389615725))) (node (node (lf 35736342749209) (lf 15302459492) (lf 35736342749209) (lf 35736342749209)) (node (lf 16845856923) (lf 135802840514572) (lf 16845856923) (lf 16845856923)) (node (lf 16040927463) (lf 6936714439023520940044) (lf 16040927463) (lf 16040927463)) (lf 141304358969569))) (node (node (node (lf 1351813) (lf 3309885) (lf 1351813) (lf 1351813)) (node (lf 128104447402149) (lf 8412490009113151242280) (lf 128104447402149) (lf 128104447402149)) (node (lf 7121298999747529801888) (lf 107764153352228) (lf 7121298999747529801888) (lf 7121298999747529801888)) (node (lf 110621361578709332567834670) (lf 9445732842930482954254) (lf 110621361578709332567834670) (lf 110621361578709332567834670))) (node (node (lf 10537345171) (lf 3539327) (lf 10537345171) (lf 10537345171)) (node (lf 1433647) (lf 9150620983040286703660) (lf 1433647) (lf 1433647)) (node (lf 14430134423) (lf 1071986465699643500) (lf 14430134423) (lf 14430134423)) (node (lf 1728691) (lf 8781496943784004911136) (lf 1728691) (lf 1728691))) (node (node (lf 33537319477261) (lf 95668786282536) (lf 33537319477261) (lf 33537319477261)) (node (lf 134702591025317) (lf 806232303356608520) (lf 134702591025317) (lf 134702591025317)) (node (lf 1056865) (lf 8707709954294892953608) (lf 1056865) (lf 1056865)) (node (lf 9445872513900345131196) (lf 1153029269363884092) (lf 9445872513900345131196) (lf 9445872513900345131196))) (node (node (lf 123708011454617) (lf 131956697071716) (lf 123708011454617) (lf 123708011454617)) (node (lf 106115557187741) (lf 806241099852414990) (lf 106115557187741) (lf 106115557187741)) (node (lf 13282196226605860044840) (lf 8560136003903971360780) (lf 13282196226605860044840) (lf 13282196226605860044840)) (lf 9482770506746634698944))) (node (node (node (lf 1368199) (lf 3244381) (lf 1368199) (lf 1368199)) (node (lf 8560081976655523119240) (lf 1026930677478359080) (lf 8560081976655523119240) (lf 8560081976655523119240)) (node (lf 15436792008) (lf 135802840809520) (lf 15436792008) (lf 15436792008)) (node (lf 1974385) (lf 882795697253154842) (lf 1974385) (lf 1974385))) (node (node (lf 2080579607) (lf 109963645575226) (lf 2080579607) (lf 2080579607)) (node (lf 16040452263) (lf 9371954901322555981888) (lf 16040452263) (lf 16040452263)) (node (lf 778331) (lf 5682236760618164142088) (lf 778331) (lf 778331)) (node (lf 991351) (lf 882802294994108452) (lf 991351) (lf 991351))) (node (node (lf 18144022454287) (lf 123156845821996) (lf 18144022454287) (lf 18144022454287)) (node (lf 1564823) (lf 135802840481800) (lf 1564823) (lf 1564823)) (node (lf 1876069) (lf 9445795890026731372552) (lf 1876069) (lf 1876069)) (node (lf 140203773386943) (lf 1071984267817238632) (lf 140203773386943) (lf 140203773386943))) (node (node (lf 1351717) (lf 7896161310237346398232) (lf 1351717) (lf 1351717)) (node (lf 139100905906333) (lf 1044913186862333966) (lf 139100905906333) (lf 139100905906333)) (node (lf 132506789159081) (lf 8781713105571002810380) (lf 132506789159081) (lf 132506789159081)) (lf 3244301))) (node (node (node (lf 106507) (lf 3457383) (lf 106507) (lf 106507)) (node (lf 1417261) (lf 9371954888128416448552) (lf 1417261) (lf 1417261)) (node (lf 876623) (lf 999902483382517820) (lf 876623) (lf 876623)) (node (lf 141303419363561) (lf 1044942876025094170) (lf 141303419363561) (lf 141303419363561))) (node (node (lf 3825410057) (lf 13423018008) (lf 3825410057) (lf 3825410057)) (node (lf 11215908654132681343016) (lf 1117024662405972080) (lf 11215908654132681343016) (lf 11215908654132681343016)) (node (lf 1567320846488993820) (lf 8191047997842755108872) (lf 1567320846488993820) (lf 1567320846488993820)) (node (lf 1153058410315284664) (lf 8560289139485441769508) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 105014166282383) (lf 131953475846196) (lf 105014166282383) (lf 105014166282383)) (node (lf 12953526441) (lf 1153057303420731400) (lf 12953526441) (lf 12953526441)) (node (lf 134705812644037) (lf 882790198755409932) (lf 134705812644037) (lf 134705812644037)) (lf 70927023611969)) (node (node (lf 125906229436549) (lf 7895981168451274506268) (lf 125906229436549) (lf 125906229436549)) (node (lf 8523341855) (lf 135802840629274) (lf 8523341855) (lf 8523341855)) (node (lf 16040943843) (lf 8707583856803861233678) (lf 16040943843) (lf 16040943843)) (lf 3490079))))))
set_option maxRecDepth 524288 in
private def p37809 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x128436050cd8abe1702450c8a10d4141fe01c814d016e036a439c2e50c0643323ffc8730ffd280e2678a02910f221c458907ea1f7436c36050f98abe184287bc8970fa943d64c88493131943ce11a90f181fa01aa877c1610a7643b607e81a6a13f061c83547d38f7e427c32c406d91521f4c035c06d000201aa875c47521ad43a61af843ea1cf1f4c454881ca1cb1f8484081aca1c7010422b50e18086437286fc681092943760eb8206a1b7181424550d98c0e181436050d78d2e12523f9c7f3115e200286ac2e520f5202e420880aa1a7122c868c6010bfe1b02867c41b0351433613e80230159432e21683690df21f0a864c6010915431e29f84f69f373e6c44350c589da04aa861c1dd04f941562a59054a1830e2c13c50bf806a0434126807c8d4f1a9c35a8744a17b1a1485dc7570cb142e63658744a16f1b5436050858076421285ac603216142ce07b8062a1630a7c4eb50af83ae09d2856c0fd035942ae0eb8200a153052404950a7870210fa852c53509f5428e2a69030a143041c03a509f857e427620a8302a137008c8365099803a04b284bc29f1fd1425625784fca12700ec0eb9076a12313b4097508f8a8e126a846c04f0151422e44583b9107b225c41e47e590821f92844c33501ee034a843c0230151421614f8098a10719fc3aa8658a103225c403507f90360c0a82cc60304fa416413c507d9162217283dc6030cb141e6301848aa0ef0a7c100507585ca41ce30189d6a0e3050c27d506f809e029a832c02b20c941b6301827ca0d702dc834c4ed0251419e0158088a0cb11fc82750638dda1ba4294506183ae009a82fc3590d7a169a82ec0870fb61f7445788b10fe61f4408b800b00cd416e01580668fef225c3fb505983ae0af282bc1d704f941563ab852ca0a700dc03c47318e621cdc360505184563f6a827d045011141363958293028a184c7c1808aa097184c824c88d10c510b6216843b06d1411e1998331004d41167c18612a08708a40f44fd9805608d47ec50418b3e11ac231503f85ca02a2410c86f104140f612c810b00f140ee0bd817f06d12236437888ca0730e1408750378e2a1ba43d085170ec11926324848aa06b03b426150078dd2103480347658dd21d92819c38704c540c6342849a8fcf1f9c45787cea05f04ec6c6485390a6121a2f0c6e70bc140b645487d28e071b9c1c185db0e0540ae3738702a05322c44434fb18dce3ec2805d00b066d409e1c48fb0a04b0d4c1a7818e9173210c45bc8b9116d408e273816d022d40861af844494e73e1c3ed45e18bc229ca414c8ad105120de45c8836a03f174c8064827827633d23e5c7cb104e0cda80ec56d0d8106560ca8336a0371b9c2eb86fca0331b4c310873c9f2f1adc3a048178822195a11cc23906963e5c40b4fe386963f8c3fe4337864a0cda80bc6e90e161d8280ac6250e8522ae3698740832b4024455419183220d7c0ca5013834e40463ee900f9162200a806c6d30c42163435a873c913b1b5c3a0487f913a21fa44fc6e70da20df437e47cd8f9a227c350500b908a402645a8826a00f1c5c3b2482b8f9a20ac1a54879917221e21a2c32d06890fde1fb90058e0e0e36193838ca0071c2c3b149db8bfa275e0eb82768e8f276c26889d68e871d1c3528742a0031bb407484a10985295e37386cd13c529463698745149f1ad42c745978daa1d122adc34b1f2e210a10cc6eb0432156c2d3459194ae29442638a4e888f164435385968887111c1a7844294b7296c529877714ad2c6656f8b190f1a2c727ffc34f06ba09827fecae316521dcc5954ffb82f23fe605b81289fef00f40494ff58db216327f9c38504c53fc60a98fec9fdf03347f6c0390125220e087818306d11f263e488829fd70ae47f4c03b01293f9e1c187029fcb00f42294fe3915a20ba7f0c6e714e529d601e809494e70e1c381426584ca0d7c3b34a718b82221c458888094db1bb4324848b094e148438a84c306be1d924f4c6a50d6e12e2155c2ab0129279e074810e84cb1ba426186b70ec1097e12f835104c9278e1c3870093c327844f189e7098a27a2535c3890e0527964f28a7514f6131453849e593ca29cc2638a6c93cb132c2688a6a93c3277c4f284c713c1277e26584d113bd3f7e10e85530b4d3f7636686fa9fb700bc1418fd981123f5e1808fd58fba22c440d4f7f814e02a403b807501e2103c1c28f7e9fa70b4c32b4fd18fc2218644b88609f9f128c3604fcd805a08bc0334fcb8bfa122a7e4c5f709153f1e153862a9f8b1a5424d481390de204a7e1c4e90d813f061c98177024d3efe33d85f70c553ef616480a09f7713b42454f81805e3e040444fb98d0212627dbc72b0c29022603f80889f6b007c7d54fb38d1a18aa7d8c6cb0dfd3ebe00f8fad854e0252050c08101413eae14c80949f530b440544fa78046007c12b80769f4b0e1c12d4fa380ee01d47d0c38504b93e7e1c084449f3b22d44504f9b91621f427ccc6650c213e5e45c882a9f2b092403b4f9380463e462cf84629f1f094403b4f8d8cf612627c5c7db1f1322bc3f34105820a0da27c3c8af0fe53e163fa88b10fd13e0e446886f0fc53e060f687df102322a440840c9817e03240134f7f8dd608541b44f7d881a1c5c1d04f7b83e607ec0134f79842a169a12ac0e90985090e12a824306d13dde1b583a50849) (ReplayFast.packedGroup 6 0xb9413e52218d76130a90fc4f1073e04b290ec48f13bd486e14d862aa43301042295217a3321f9c031521586fa1bfa909c25f128d48460128204a41f162489c40dd83d20cd406bc0dd003a035a906c2a10409482e14192098452419c903d14720b5481615f92038bfa0a6c13b5201801a3e028ffc61f091547f627786c0a3f70b944ed51df8bee0ab48ef51cb8bfa0a6c8e551f98bfa18aa8fbd1450119472601b91c8a3eb090403951f38e6a1b028f8c4a70a42130a159c2b314e942de235857b0916118c230844f0c521674250870f216d47be0238066a3db010c2c48456a3d71f0c3e091e98e161da238bc40d0e2e1da280ec5792039479e3348fd8a3cb154c2d3482d90fe20b28f1c0a700ae0da28f0c4a10985477e33e862aa33312448cc51dd85a2276a3fdc8530ff6045a8edc4e50235043626f84f8820b043408251af89be46ba8ecc7e5010d1a3e347857d0c55475e0668450a3ab0afc4ed51d38812445a8e8c5850c5e1b5422b51cf8c5e473636a8740a3971a3c2bd862aa39311b48e3c05500e914a63ab852887431c6c1d051c586d203ae07580ef004d470e7c4809ea3831fdc3f6809ea37f1c8c3388616a37b1aec2ca51bb853245728dcc59f08bd46de27584c2a36b157c22951b388a246c636c858ea35f14cc27c51ad80aa009a8d5d0f908a546a639186710c25469e2af81eca34b00b41148066a347035436d81fd06f60d128d0c4d910ae217a8cfc85b09f146761ba8072a3370a6453a4091807202428ccc0471f79465e2448654a32b051c7fc48358d4208b441a519383aa009a8c8c4e50231463e25a86c0a31b1d4c1c688bf907622fa8c5c6132313121427d48b5828e22d28c3c5770b161b0282ac4ed20a946163ab87bea2eb00fc8ba5183806e01542368076a0ef3e1c2729077022d460626f8832a1073e1c272811b20ef0054417505f8056021a81ec59f0cad40d6023809ea0470a2c8334f7f820204241b44f77808e01924efc0470141231602d903e9187016c05648b5816e0352459c16d109a22c6005809e84a717c41648642848309041298368915f016c05348ad808e1f6c7c480a0915301548304239805608e2453c03b20ed220e0728882914b013c7bf48a38c02420a450c03320792136041902284cb1ba413246f789ae277a2cdc6e30b350e3e193838e8dbf1b7c37b47518dc21d423a6c6e10e991d4e37087528e9f1b843a7411d8106047208ac0830229046e041811a8233020c08c41178106045a051c08101450276040809c813f020404f484987de3dda043c07f010d022e03f808a811b01fc046483b909220ea420c8ad10992036456880c902b210440a47fb90821fea3f8c8410fe120ce4588832901f22c44074897916a22820e9c8b503a5224645a88b290ef22d443b4839916a20e2437c86f118920fe437883e90cf225c46140199152006242bc8a910ad20be457882e8f8b22bc3e24851915e2242427c8af10cd1a8645386a0909b228c350484b914a1a82243c84f090d20ce426848690632144243482f9096121a1a5c833069520b6418834a901b20bc1a547c7905a0d2a0e9c80d03a500663e380188f8b1f1400c5027806e114a80dc6e7204d1c0e3d98702895312a481a50038dd2400a7f3c387203529ae3738a6a9fbb1b9c7ee4fdf8dce3f9a4f1c6e713c53de63758fde8ec31ba43b047698dd21da23b1c6e90ec51c0637387008dfb1b9c37e46fb8dce1bea3b3c6e90ecd1bfe37386fe94af1bac7bc45a78dd6169a12ac6ed04a9130e37684c28d671acc82f49db8542276a2ebc5d714ad45fe02d8fa8a2fb190c289917b912a21ae44b886aa2f30094136812ca2ef0a544eb517586d2042419e80d2a2e70a54102512781121f763ee88b1224d45c63a58b2aa2df1bcc4e3516d859e0e748615061806a41828b5c295040145a62ab802685ab0b541b4489990de22628b3c56f0afe1b028b2c74b0c85458e388827aa2c302043e887e900ca027c07b815d03850dd6028805306d108e682d806506ea08e28afc1cd22b92bc601880928fb321043ec407d8de62bc203dc07b003601f28aec60305a609da8adc72b09f5456607e854103593e761a586a11f3a20b2105c24f06d1080e105801f04050b9e02c82e70151455e25184f2a2ab1d0c4ca5153a092185242ec85d1162200c0d4425984b20da241ac34b109220d285cc7bf21721f023fac8b10fe943de0358807a1ee201a861c6052185454602c82dd0159453e27d914d835a403e807885ca297452c6c781371af9452e0a0813b1ca1452611a806aa28f1f448a2c8b10fb9450e6468c8f06d145060fb825ea27f108c89ec723132944ee87a898ea273010c22951378e463cfa7bec32f1ef944d626984fca2670dfc0e551318e2a1d92897c72b0c2544b6015823501123f54183505d80564172546ca8d14fa1ddc548512b9faa0c0a894c2e106d1449e3e88064a24b1bcc6e85113880a444c0cb43a1865e102c1d0427384e6122a891c143028a04f46bb51218e4e265288fc72b132944762a39030a237265c4c78777132544662a184faa22f0cbc1d0511585ca180c13b511386a610fa888c235060d443e20d8302a21b1f7445887d1221703f4032510984de122a883c29f220b075c13d487d915a21f2881c60304f1208e4208822a203071c0e18381088143fe19e8200a1fb)) (q (ReplayFast.packedGroup 6 0x2229d5d27f0d814ea62119382a74f12849d2c0f109854e8e2e18f78a74304c48d7539f82ea22ba9cec46908a14e6e27d91d9a3b221929ccc5470d221252998d33101194e5e11a905aa72b0604457539394e6021a217c42f048e0c8a9c8c141271f4cc4045538d8e0a1d32921c05f2485496602e9258a71700f422b5389809620aa9c3c025003e0362554cab309aa2aa29c2c1d70411437686e82bca70715140d6538180b611829bfc35f069e043a48ac2031df1078e0f181e50775244e48e8913098e2452893c047224d4df6238937b80aa01da9bcc03f01b24dde0128206a6eb177c12f5373806e115a036c06d0fbd4dc60b69034a6df0a34046536d8daa1cf29b5c51f08261d9a067ce091c66159471840c3819e030c01346f789861bda9b4d18715fb010c22b4a6195fa29942d78a60a6cf0ab4975535b808e470c033534ba6b64d2a9b2d34d1b69449e0159126a6c710e40e340e381ce038c013536186ea009a9afcbbb008e2d1a16fc2df05c60da29aec22b15014d6e145934ca6b315946e453579c663d5c74088b39f0e3e2424788b2a3ef19e4975484da46a21343f4800523ed4d560768026a6a7130c23353518b46119a587cb0f1b594d3e14982911db94d369a68f15051a3b929a6c28705063bc29a5d3411b824d261408da6a68f103c205906ca68b0d343805343846a08ac692534185160a141448d9e8dbf1b0c36f4a238b66288a57ec5bb0b622bf299fc489267b1bac3748654a677122404c801f04f52c3e1478d9c961b01742314b0b807e034a584c0b501a527862b28c3e909b48d47c2884c8def278437b8b09099a13245864b099616134c58746f789aa1bdc2678b08a54f00fc06b80d5065a4a9a52fca5f26762bdc2dc8afea67716dc2dd8af894bf298c53285b514bd4ce63428494a66f0a2c3328612a66b22c408b53338276139408b53319fa213e2997c05508c14cb6181881b103245147c480890002027293ec2c924f94cae099828b01154ca6244812504f94c9e1ce839f0ec54c4e0a081a7100620048a28f892626021a077c0ef01ca01d2992c74b0a254c8e1c28260a08b41140465321886a0c7a98fc2a7263b17f413d531b88e2125a98cc175014d4c5e08593158676034a989c001013d4c46012827aa61f02dc1cb812ca61b1d9c3b0834f0d4a1bfa985c64d0e1f08742d34217804e411c10b83688e1b1c34387848aa6130e2408753078036008c10442e985d205fc055530588e601547c853038f821efc36589e2a57b00bc2b292bca603180c8bb52ff8802445a97ec05b01514bee382874ea5f31c8c76352f79da61c8c76b52f58f3210443279002a5e71b5c3889117069e10244ed8344a5e31dcc977c3f5084d4bb61f984268c9319243b14af595ea299453085ab14bd2bd697685b90b662bd2976cafd0b5a2be2975c5f70c594ba63858764a5cf11bc22784510b864b9600d8462a5c71a3424a50a589be4292954c08102da139c954809ea5c300bc1488088a5bf000404352dd85224b6e2b28f80a5b3104c3b452d7905e221430942ab80760aaa946d28d1ff14b56244862aa5a712dc8c752d189da05347fc52cf80564b360a08086a387470c3e752cb895e4b2609d84e509f1121e24392c790c213da7fdc1471ff5179637385e4a45718c4315870d24554a168d784df25094b1621e8322a58705742964815902a223a960d0290c214afe01592bd8c224aee7c18088a573139441952b7a4661b0295acf8910314ace2a98462a56316841b452af89da065a956c889111e40b4408882303da0c1c00681a100c54aae2fb8658a5531fc442951a3807a468a92fc6db24bd488e3019222a54f02d41b452a5801a019a951c711222d062e0c580a6a543002c031529f8aa61b0293fc4eb24fd4a7627584e9250d4a6e4468830a53319bc18050c19f0e430408c51a3816e41fc8d18098a4bf07f41a2523d81fa497a23cc47924794a5e287929589761182949c2c90145229602a8463114a11827dec4911f794a46391854309fd1b7e1b786dea51f057408b528d881604b2945d0490219156e2ad8424a51313c427792878ae616143604f9d89c63e72942c861090d4a0e086925725031fc4432527f8c0e122a93ec15f0922028c93dc64111321fba93cc15f2069497e023925e9f3317c47cc526b809e3ea212cc24504b1467e272926b0a6e3e1c8cf5277891a20ba16ac0a705aa02a2906c1d7241944a616e9128a4eb13240d342d5881e0b52086c537021949ce15f80a8a4e302dc096526f8fa2451482f44ad817212f4256483b89be20ea936c1f5004d20ee246850e8d4320ec350526b82c2139c08b526980ae01641b45267873a04ba932d22d09151fce272815f022e1fcc0d351c189ca057c8e08116a4c7042c1ba5261a1a23eea92fc1690a76495c92ec1a724b742043f6525980be0da292bc48f02d2027a7c5c09f1f16021a8b9c1d722e549562fb8fbaa4a703f47bb52518c063eea927c27704f60844926c40905d5492e29a84f6a493167c2f35247854e0262922c7e700cd490e2d08464a4830a0c044523f83ba157290ac6d1242948f62bd9026a47700cc03a523986fe097291bc2cd04ed48d6247816d014548ce06986dd01a948c62cc85bca45f0de41a2522d8bf648ae2fc86c0a2e31bcc8b8522983ba164a913c71d09ed48962fd848aa447) (q (ReplayFast.packedGroup 6 0xfc0eb8209040208842e9901f0262053c0aa80871d023b1c3ed8f8727f60e2c13d82750c06181415f869f0b1a0c1439b9420a7f7139408d93f9015e38cc859c05b004d407e01f81d7068208041108209103a372c015930f1d0204ec27280870fb61f7c7c3902d203e0e2c08d80af001642cc069501f87c20fa43d7901ea2230c5c78f881d1b9600ac40d914522220224043827f050e04c409d8f3b1d024fec9d754138672093c10051119036451418b8f1f103a372c01592411df121b60a68fec903b50a476394271d0221b471983171e3e444477c803b103a3d8c8cc82c90fde2084a099415829a026240ed1111df250a476383171e3e197c34286811eca3d742118235216a0c14a0d881ca16b0afc85a5111a8523b1ca138e8110da38cc02383171e3e197c114802d282a3d8c34286811eca3d742118039282e444440e902d285b03f4031541784fe0a0404c81511e75505601683171e3e08a4a148ec710da38cc023865f23320b243f787eb0fda20848169081060a018c21181a5033e3d94a0a9416a853509c74083171e3e21b4719865f0292024c04b803b04fe3be411494291ec650ae8cc82c9284950a618b8f1f1df208a40d180610d02484aa13d423062e3c7c4368e33284e46647b186851fe23b1c2219120a6e3123c9b854278072508c79d886d1c66509c76381530125509e3f690810fde208418b8f1f0cbe057c20d93e50a863d9434286971ec63d7416482350609509695a8300a84705647f6541780720c5c78f886d1c661a1404c8f630592505aa10c41507c5507e01d82b50129507620d915890db425c43653eb883a4faaa0dd02d21e121b67f88ec70346125c29883171e3e016c97e88af08c6118415f815d0c9a12ec28e8f631eae123426f850f10da21c4410880b282e505404b540d80b622bc230815d0976143a9bac549092d068ea0d831700c24dd4a068ef90346372c18b8f1f005a08a432f92411fb61f7c15f902d00ce011402380a91c65068e18b8f1f04523fc4763894b283a01ac3eb8821283e251420d81a31e760564485541f862e3c7c32f8415060e09fc14081e7012e3cec1e78940a8370c5c030937528363be2a0ec0fd1d8d506e18b8f1f0452506624989488f971f1c36387caa82f0c5c78f865f04fe504c18082291df1505609890cf02b23ceaa09c3171e3e197c13f82b5221e3cea452c471194600cc45246438c860282a08c39d04e9503e07b81aca2433cec7b28743083e4482a06c5d1088d4eee14c93ba82c701340b1809ea387470c032540981ee07129b5c0b7232a13bc81bd2330972035218bd40f062e504248ac9a314d623fa18bd36b1a92011c3448f630922503c187830b057e502448a869d1eca1a6c7ae8317131a251c050822f0fd21fbc3f58ef9228a226481682ab1b9600ac032940d0bde021c24581a1206e3b1c4d385490e963d5aa06c9471eba197c32085b3281a268aa07c91526d6352434e8f650d363d7418b940f062a251c1178ef9281a4ffaa07c3191eba503c4a3541185a238caa06c89f1fba080aa04c915092d190e3f788990c854bd6011821908c5245634e8f650d363d74379849326d6352434e869b062e5024185830f1eca3d74a0692f5045e227c7ee8914a5eb26dc4c9877f0f12273c97a89cca813124c34e8f65062e504418c87032811504634d8f5d26d63524249869d1eca0c5c18a940d281f08bc14a8ef8a81b25444a489450df61e243658952a8170a649f854098a7e26da9b5c31726d611c403d5407806a45caa02c0311f55500e2cc940188e24fce02a8462a6d71a6c34e8f651eba29ac37981071d8e15144d19327892626da553c8710fe2027a18bd3271d8e4fcc6a481070d123d8c34e8f650d363d749938ec7062e2a9c0e581c1092615249b58f571fc24ff63a586f3160d2a9e18993f31a924fd46e582491df21a747b293271d8e055479d87430e4e0a342388aa6a7e74ff471986891ec61a6c34e93271d8e0c5c18993f3008e12447b28f5d044200ac033935b0fa205748a280870262071c7f0849327ff1bcc4d153fd861a4bf29fdc397016e122409653f989ca057c08c5327862e0c4c186865f0d361a743449326a7ef423471953f580620252993d3271a9211c402a846314ae08642ac8276a64f4bf47198221008e4c9c9f9cdcb27e300e404a53279ec61244015935b02be3a040ae905b0f9e3e2492b8f5709da4c9c097802504e94c9e2768f65072e4c9c79d852d083e43d29f7c2c927db3f5c04553eb8e4e0ee29f4c15f0352200c40087f51f12028c04e847d0016045a9f3c0bb02e604a29f2c143219d4f8e019827f05060a1c77c8f3b03ae09449f0c34104014f7e9ef827f0506275c77c53df8112022c01781451df23cec9eec29d13ad4f6e02d8f90a7b3053c84f41d5847a075410053d7816a040c06c53d58276045a9e9c3e307c21c7409884fb27a33f4404553cf856e17f49d753cd8b0e15d4360517d814e02a40ae82bf22f94f2e0d888aea7931cac2f89044a78f08342cdc5510b354f161ea874282cf059c81a53c3872e09e29e0c46f092a146c8dc53bf8d1a12629dec2a122094eee1688095003602a215dc2bb012d4ee62728137022d4ede0a1853709be456a9dac03127670a8c04a53b1827e023294bc4df109e3e2429b925702d2011494b53af83ae0e5c13d53ad8516) (ReplayFast.packedGroup 6 0x1b2c37d475188221d9a382c7730e0a1d428face2d02da3d1a0bec17d030647d2890c13727d1190e2488642a11310449744a7389ca4f54539808aa0c31c243a84a358056011c937806693db19f49b348a588de3e42368c6d111490c5e18b8116914b0df4380431788fa027a0d1c7390c59047e6518ca7062e3c7c0d18d49114a3b1c9878f650846047c719804f20de42344f680ef092611ec7ae85450de61c0e4c78703136d03be207807500ee03bc085821106d127b60d180331a91207e03b80ef04b1047e04d83171e3e2294763930f1eca108c4f68f5702d214f451a8dcb023e3a0409981a926ae200208fc8a51d8e28d46e5930f1eca0c5c78f8423023e207c79d8443050e256a40fc11f13da22947638f5702d228d46e5930f1eca418418b8f1f0846197c1cb881f27120a0c77c93af146f1224950481f857e0b2413c86031ec5047e4f688a51d8e3d5c0b48a351b964c3c7b2853d062e3c7c211865f04fe4cb415f82c91ec6047c3408f5d04fe0c5c78f88a51d8e4c3c7b284230cbe0e5c14e906d1df200940e6801f005e08ac183881b103e45144079081011a07a40d581312111047e6e583171e3e2294763930f1eca108c79d844320b204fc496811f121d27b618b8f1f114a3b1c9878f650846068c6a4865f27be4f8c9fb8e81062e3c7c4528ec7261e3d942118603146a372c09989ed04fe0a0c77c89d7057e15149f44a35862e2294763930f0346352401893f501264ed49c9912093db229476393f71d0204cc04293df062e3c7c9878f650846068c6a4805508e241e423085150a46151451a89ed146e0f4c0ad53f7a7be0c5c78f88a51d8e4c3c7b284230346352432f925127c73d8c34f849105924e2413f93f527c6372a9efc8a51d8e057c74081a31a920154238846324a20c5c98781a31a921a7c2e6932f806601da987c6851ec6068c6a483171e3e4c3c15f82c927ed4c3e9878f570a8e505a987c8a51d8e14ec0d18d49261e41843428f6303463524a0188a51d8e197c9ef816901461fbc3f6889910d61904242850f09764cbaa10c3071faa022a452c8a51eae1524a0bd3df092d45ee10e82eaa0c3068c6a4848f261d229628093df114a12348308f62914b068c6a493df09be14cc28083171e3e197c02a88a508c2118c71984bb0b3241847b182c90c8a1d2c7b286970a9a25bc985821d0d760bac1af84c28c8b19148bd850ca0c3329c0d18d4900aa11842548463062e1a042d286470916129c83084c304aa0d4c12e807aa813268c9fdca6b1fc201ea553caa70a1d4fbe3f88870a7bf068c2388d48a7a70e141b4539387a6110a9c4c0a3256a0c0a987c8a51c651e5620e87270f294a3e0a0808a822b057c09980a30fd245143fa8087000a0452939c03506720934100437186020dc418152459e760a1c6e55241805e4902888c235128d43069229198994b0d0410149fd86d244a41c88274903b08a414183068347444418b8f1f103a372c32f8ca3194e068c79d8287028a419c3f187db107e3e244fe8f63233238cc6528f5d0d2e3d9420e872727d60c1c18183bb0716088411482bf066a430c77c81d7007e081c13e85810c0e1b0405c90b2994b197c18b8f1f103a372c0d18f3b050e419c3ed8f8913fa3d8c8cc8e3319433f6402d927293fb0c5c78f881d1b96068c79d82870cbe1a043428f5d1eca107489641c5872e049a0d1c3171e3e068c0e28229053a3be20e2c3171e3e20746e5911104fe197c180830707e20afc83387e110c21f7c81687db1f0e1f8c40983a3005601fc6528ca1053a3be486089fd25423a0409d84e5038a09f483685ef1ec64fbc1618e33261e018c022800b251e02b2987c4e51f0e0dcc987880d10561ff441286c903d2004c00b8117105e067c246816e8d930cdc36486c509f94c3e05880df022d4a860a7930e93fb0e8c0158ca5194200940e6801f1f0207a419a836b0d8e0cdc412901f00c603dc4fe80d309ca053c74050c1853a3be413f83a300563294650848909ba071413e8025039a007c7c081e9066a0dac3638337104a27f4031901f80924e224fec0f701a603640988155095e3b1c0d2938e838b105413f802b07160e5c1e183c71d0204ec08c811b02ba002c03180f7033e035c76384af038a0c16298938e83470c1440e8dcb254213742449111062e3c7c015865f21820afc4fe89d704ee09e49e193df1c663be40d1802307163a043ed87df008e0a0c230813b1f0e4d5c81683070a464fe428a8063082a407ca048ec6a18320746e592a1062e3c7c01580610cbe43047ed80210036008c02d805f1df209ec7198341275e0e2c10093071d02174c7f9813b1616021c0aa87db1d8e3e1c9fc52a1862e3c7c11082291df20d0401f90aaa18320746e583171e3e00ac32f8fdb1df200fc0eb93af04f6009c740838b015e04ec9c9811a93fb016c40e8dcb005602b40ae89fd0276021c86087da93fb4f0c7404305903a372c88883171e3e197c1828ef9034608a41418fdb060e407c9878e81027627f280fc02b24821f7c81687db1f0e08a4098814f02aa3a0476384e5203e0e2c08c811b033e4a8280fc421005649043ef902d0fc6204c20a83f1057e0a0c11483a3194a328413a8279039a180c0f681e91ec61b1c19a833705864f4c41281a510561cde0248062860b20746e59111062e3c7c015865f0682)))) (q (q (ReplayFast.packedGroup 6 0x752382c3f50e0941861fd9060a75f16b49e35309853a4eba979c3c525e503a60749308a0ab05e482a53bd8bfa4ef291fc03d08a13f9e302923e89531bb42544f858d9a3f9a08ecf85023951ae4e789970f0a2742a34c4350645519602a84711e8d509e23793bea82f03940cb53fb8a923f129f1c47109314f861bb8444a65f19943205315816e4bd4013531389be143a933c471288948be1cb9311024d05ce05b83a1086a051c9508397052e12249ef827b07c209e40b98023003e0cec10b50438a6a4c926e2c03f1b8940de0ae81c49f8304ec19544bf81d212fc81b4f538db6163279fc2d327850cae195832723b5205e40b86549e33154c2e38a569d83122c38c812e9cf73dfc98a41c5816e0712716c03f27c137161a091931efe2c2a6a1c03d0131323e23b9026991b11b401893f300ee1734a25432586520c948214999a4fe400240fc66f0c210e860a58fc083f30a5c1c882cf04e907ce2fe839104f1030e1d08d4300aa07e44cc8dc5245e3cfc1d08d4308ee125c29893751d8212646468c8f006e03bc716902708a21b6440f807500ee03dc989815f1cf613b424586190aaa163c0f980c283f33cfc1d08d4308ee125c0fc89991b8a14c46468c8f006e03bc7168451095e11f4248938f1ea6509ca1a8f18a45f0e846a18f3f08ee499c2a7849683f30e846a18f3f08ee409c01b84510db226646e28131028204ec7608e7b020e02dc03d80d303f248ba933c3a11a86428602a906f88e23e5601990a09e8f00d47ca481f8742350c23d8c8f191a00cc7a38e2d009e41bc846840f103d450e23d84989e8f0e846a1803308f63d1c7608107238d3d1e4cc8dc5265e3c641d08d4308f6505c3ed8f8900aa4c144508f5309220b24051815d02be39ec05b9143252e3d1a8a1c3a11a86015423d846108c613042d0914309da499a997c3a11a8647d612b847b00aa4cba4cdc3890dfd26664cc83a11a8611dc79f4999a8ca39ec1d08d430062323c646899915e24dd40778f4723ea14cc49781b11339266676094651cf60e846a18031191e32349f18af127f603bc4d18e2d02be24bc0c884970a3a266c26384cf1332033447f5465829a5192a33c2a727e951961d08af11a85518e346849aa8bb01b40445161808e4582a0dc04724ad457e26f84fa8d1f0ab42fe868ea1631b4c38887409ea3506c3ef43a187423cfa7a6d10902593bce0a6909e8743457c01e83a11f563c62418c4691fc9103636786fa87433bcc4188f4d046a51748af803d07423d4453a8ff704fe04c4234939d1fca125c257855f0a6242d440d90b106020afc20650b5a0fa40a427c84850c21103683c8603007a3f9422886d90b1e1ad42a990c30cba10343b284ed1ef942c685890b5060142c613f80990c0641e4858910705c61c6c09191169de720c47a6823528ba0bb48af83a100c21a7ca3190971de5518e17681df231f097c4a74831a2be00f423a92311fca1144779855f0afe15bca2f8f5307423d4401682291062323c646848b0c0e463aa30c063001a07b2418c5f1050a323c64684dd09461b0427584f11f323d1c73d8889111a123404188111062005c0f6545f88ea3ee2a2ec3a11ea2197c3378f4d28b711d424c54598abe3e62a1ec55f243148c623a9230a867180c3418fd2a463160c89c515f9b8a457c23483a109321a6c9738f19287a509c2e685c322723bcc15e9432a2bf11a41d08f5100563d348af8ef32272010c2af845128b21264a2b865f1e3208d49d687e30f9248c4a1e545988d23d348af8ef30086114489c858b0aee5164a1ec46308be2c3402d84a11c5a130c9ba943ca8b3323c64685a700be464c23084a50d8249fc25454578d1212628afc3a11ea208bc8af54558a3e1d927fdc4ed1ff5514e23a92e2a39f11d42bd845287430e848e785fd0c5618b42c294518e1a1d028e7c3a108d2323c646868d0cf64bd42fe827b091609dc204871b222e13bc94391cf089d513e2fe8276874311a413f94451e32512c32f868d0cf6188c30e8f4d1ea64bd42298fe5003637142458fd9057e0b2413e8e2d015a4ca41d0544d891e4a5aa25c46909315126257944780824e72a22c6950931510e01b846d08a151062348494824b04941d04aa782d2123c29b84df154d50f676092cf0fbe40b4a1e543f816e04baa1ecec1287700ac9295439891e027aa1bc69b093949de26f9276a2bf1594148802f01121f8c446915f1ea64b762f886610c21457e96e8291005e02243f187df205a208400681df0c1202148af82bd286e019c6a154379e7e50d634492a588ee126294cc7df205a4a928afc603039a457c13b8f19057e4a62a19c229127950c60208450a85f11d490c542989ba41e2a13c28b05063d449078ef2a82f4b3c9478f3f1a860a2c1418477204e3d442c48ef2a7ef0a0c04653e3806211ec9f1807b27ee01d29f1c0311f563234647803115e211ec0778fb927ea01549f153f7808a3234647803108f603bc7168fb91ea64fd413f822104ae3c641648fbd0fde208424c865f06014f8e7a98f191c5a0b244b68267019103be027906f01de42323a7c3fb0e120e3445f874ea7bf02dc093519380be464a980c54d09351946328848aa2970b4c98046c78d8e0cda891d12322954f5641b9004a6cf20dc41253578d8a0cda2eec5dd1fc11eae3d583831f614c3e072818ea4df) (ReplayFast.packedGroup 6 0x4072992c49109ce05b49925361852a092401a9595280e075c10090ff0db6163435786b50aaa474c13b80b7059e4d82931c03300ee498c03d5591880e196216bc2d72b2156662a3849cab2f1bac37385eaab2b0cb41988200ab27061c0534fd38c063f4aac8c2db06d1563e1c88a4aab1b485410153c3852e4f0a16cc42f05b20da2ac5c55909155626169906ca21b05048868086ab0f1d5c83dc2d320f5009601f8341194a38b401281d91fea036a18dc69906354f0e9508489278540468088086ab0b1ea490a431b886e0c6aac1c74922361de43bf89b6a9cf1a8c35686e929cd47ae197833104f9278e8f5930313c61a943b45581887a1a7418f555d828e5572abfc72529dd55f62cf91b9161a195440b84c30d6e1d92abdcc0718120da2abcc72329dd4aee95d8616a2bb0a5c8ae55778a3619522f4c5950bd155d643084fcaae71adc39e45718ae21672321c74b0c8516762ce8fe6a80f0924a03557196de2dac1b4556fa4b21304233556d8be2198c307556b8be2198430754db83ae534c0aa834103f2091c11d8f7f29b60da28e1c047238555a6012801f01b5559e12594d2aacb198c39189c8aac7121427b524988de4922ab0c6631391557e26f8d3aaabb02dc8ba555b8cc64f22aacc5490935555e2a4849caaab0cf492c54ef8cc653baaa9c69b2aa311bc24c554fa0ce451c7bb5541886a55027a3c0551e8d553637386e90f81552e357858c994b0aa4652554982f2052c1cb90c48473124402387db0fbe3e24816809f014208e40325547aa8e072aa9ec2d32a79551e07281c6a93b1a74aa24759855252721fec6990b3e1d6458683fd04851d6634c8758aa8b153424e554388e64deaaa0c2a906454f260a293c8aa7f04ec51a553d852e0c7a3acc59f1f2217ac586805f0df20da41fec2db0eb2196a11cc0df07fa0b2c11c54338b3e50caa9dc6992a731534a9bc46f093944660a086e38e464462370c6e10dc618f2a9ac03301dd54cea4c805b0066411c07754bb868252ea06ec00d01b921ce7be8872aa6308a40369240a4eb4ebc382863e898b131493a552f8266069aa96c14122bf14dc8af551baa36130aa7cc0b529f154ae7cc888f0fca4eb2a94c1d9004d18d631a850c9faf3f5c9d65527a0ea346aa92c60704ed04ae0ba812aaa470cbc198906c9f1f00d47c75515aa2a42a2a90c9e90b2d547e05c84b882574c241cb814b091204aaa8ed0490c2d546e25080d4aa330574457551789760574989551580364c62a89c0a70042034c1bb81c0aa230cf406b550f8dda1ba4297550d85121cac30b546f85ca51baa85c259020a01eaa84c72b027a13ea82ccf7d20b1541e0a581c4aa0b0fac13483e4aa0717c493b55018e5653128a6c537276e050c8a654ff8716046aa7ec4070ecd53de338854329ed53ee2d28466a9f302dc0c954f788461c8c3cb49e78952036c06a837b13cd53d60ec855ca117107484554f382ba0462a78c38b077153be2f88612a3170a243958143231549c60a69270a9db157c9c254eb81f21f1aa74c1d7053a0ce410454e78e8a1eea51bca37261102ee05d8026a9cb0cb41988206a9c700149dc54e1800a467aa6fc32d06621aac35e858d040d53760198103016a0352a6dc0b5161508f6126823d06d153660a7812ca9af03941b4510f8512443aa69c1d729a5535601380b52251534e14e8e2ca9a30584a6752b1853a41d2450c47311424ac423150ff806a093487f5385853a4e12a67c135219d53363ab90d4a25f0a2489754cb8952009aa64c12504f908fe272823ea98f19c42119099237d53160d6900f09fd4b5e2f8866525ad422e14486710e4a422c30954c3a132185aa60c34107c508fe09b84f8841708fc10554bf917e1c1299dc16109ce143a84cd4bf060d412e9db872b20950546151839702a24cec84c8098a97f40a440d54bd8e962b9aa5dc0b7029e2c2aa46c083291950fe276943ea9730e5c1f354b7895222a2a5ac405087d52ce2118306a963050c29b93b7201e433aa57c641295b214444254ab827e06a2a54c543083e06a2936c04f006a411a16cc2d90156101418f41ff83fe49b2908c01d2421529e19683310411529623785a6a94750fc0ad54a19fa202320c5c0570315527e272813b09f552761a08155086a0faaa4dc4890c590b5602c82d4a9331bac376949780b6119aa4ac1451d7d524e25084b8a923139426f8cfea43717f490d548f82820432a46c4e7105d522e1019307061a02a2a44c4e702c20462a43c333065e04b2a42c13b1c99520e2fe8628a90312bc9c7547f83ae474aa3ec0b7029e00fc1a080daa8f713c48fe51d384f6474c13b547984124bcc317522f8bfa48baa3bc5fd0c5d51d6244862ea70b00fc1a09384a8e700fc1045471a32645d2a37c18101550d1636d8344a3c71a9435a8592a07740ec8f1546d8dda03c41b453f98e724ba22f2c6eb0bc90c7618e831f06fe09829ebc5fd04f64ef49145165891a459225fc6670e96272a076c0ed097d4dae0a3936aa7930a4c9e452a9891e4aa28e0c13723811fce09b87f2a107020c8415077810641da539c13b14e54af614892bca347468c9c5519f826e467a129c66504a5413603f904c991b01546464325805a0c929d8c13727f14d3e01593b0a62f0a2c9a7432980664c5a0e9c32903a507ce15281f2a78f00cc9eb41d5806a)) (q (ReplayFast.packedGroup 6 0x4a1c2458f0309ba13b42f88e61105e1f6cb28568d8036017c8f28452ad17188c24c42398fb63e2411c56898bfa5a1e302858e8473466411c4299a8464a7c7828eef1fe200e47f6814d1d42025473096871c1a057c14c568780b600e404a8fed029a39840988ff11d423bbc94f8f05014e02a40ae82bf04fe21749dd82a71dc63c0c20d85f10cca41dc40c8302a713061cafb8269015544be2f88665225d0a6613f885d05320a9c7718f030592106c3329388ad0b1994887529fa53e3b8cb3a8ef6ad07061c29656758d12512a94fd29f1b4a59d47f88ea0a667025400f91d2a53f41e42768e61253e44747818f070e4614fc99951858a96461294fd07909da3984244867b253e18a438e93330a6259ba94fcc4b18924a7477b467989d213ac24487570cf247dc31586550e6a4a7ab40cff11b4959d677b84692ce959fe39c91f6aceb066c176911d1f1a3c1c78184230e4659c46d296752cfb1d0c2218994aceb0a8c53a8ef6ace30a2c94787e30fc2223443091a9090a446242ed6712cea38342478eff10ba4dd4750485dacea38342488f052ce2515c771848f1dfe59ec78384230a8649443018e6102be04dc42e93e91e060afc33d84952ca61962b3dc5472671217623e85430846217437156798a624ce2b3ad6751dfe12344628f04acef323c8d89442aceb59c4b39c8af092e14749c0567188d23bdab37c67b093559b694e848aacd704ec82f5333a93e216c4328f870fca594477b800500564ccc6918c4b1892578c23b8e0d02be05b475093751dfd59a6221895aaccf14eca685665854e4fc2b31c02b0119535604587e30fc222344309189a31218529b9c72b0526022c3f187e1111a218427d95ed090a12bc9b986148f67075ca6a45cf8f66173c37e56618b9e3f72575caeb050e0a0c7754aeb9e1e0a3476f4adf8d7e1aac25c4adb8b12323a3c8cadf0f222b6c3be8b1c8f231dec3c88aea95bf1e343c5877515bd597e01f83410411039e07280e7014d59763b68994acb7560c4dd455d8bf21572b2cc723209d595e054840f014d5956384838caca7145c24556518276021ab27c04702be470400291c2a873011ca1c493f929e251417b893e9e8f11b47a3564d80b6118ab25c32f066605d40a38126ac931aac35f832d066612e406d563589da0cbc1999634ac8f0cc4196803f040d5916117822b1699590e0ab82baac8308a47ed563f86620ccc859563d8456252ab19c35906ae58cab1dc32f065a10d415483e0ac73407c421562f857e0b24b17563788d6114ab1ac179025d47ae2fe91eaaa470afca9156338bfa0bac8f5563186620cbc911562f86620cbc8368cbeac5b20a445e4071856e0f8a037c07100de009ab15c57b0c514ad695a82feac5304840ad562784fe4c72b0bc043056e585ab12c2a5263b0cc4197931c95a70d341ad832d06662b4ab11c29f2c430d641ab8331065e09d413d860305d5587e197832d12f325e44c183a9132958765bb822918a14c7e198832f263d586e24284fcac3300f48235589a05a3f32848c32f0666300c8488cb2a35b00c48d6548786620cbcac452af86ae0d6c1978333024e4abca43561786620cb42c48208ac2b0cbc199815d02be05a45fe90911925584e198832f05364c72b08c2bf20d9575e12495d6a35b0cc419991acabd30154b084ad5809e57a2424c36b074a402c42448fb81fa23ea569c10f01a52b36197832d15a62b3456a83a515a12b36197832d074e0ebc5664ad3865e0cb45678ad307522b72b08c033208d583e06a837b01b5532e02d94caa9b303f4117806aa9974e0497a94ca956f2adc6d1439b816e0e6ca6c55ed828657b2b06c6612099582e93b87daac131f0c3df86f90eb60da2b03c4af28f9530615494c0aaff0a4cabf45598ab2169a19fc33f0b02080ab02cfd109fd580ea698d38ac0302dc0ad55ff8172036aafec02d221557ee1c5812eabf34bcc06d55f7830e50faafac6630e461d2c5808b03a02e2c0aaf9c0b729b157c627281370dc555b6391956cabdf1a6c24c55ed8e5613faaf5c14d1fed205640a8610abd300dc82355e79fee00cc03a80cd247d04e609c936f805e4dbaaf2d07710b54dce2af9372abc700dc23b80eeabc3159451f55df952a28f40f28aacabbb0a4c1488eeaabb71abc2c955d9970e2e141b4520385a2480aaebc0352b292ade3a58daa947f2adc51f85b31571575665f8cc106d13e5e3548f96a6a71afc3599352aba71d2c4dd55d1985630b41b455cf8e22573a9c3c5930db61b649c355cfa5e6445c1e580d28bd31b9c37586a30d5e17a257dc15506820f82413c141104d29865308aff15f616cc53155cd8db212e435d8592ab974abc09655c98d3a5562961c7492585571e24891c2ab8b091c11d8368a8230b3ca0848b182be22c49dc55c3828a050475e55c1ab4e18aaadfc05508e2118210bc21704360da2adec397025d569e2fe95a6ab7704ec4595163a2c6474aadcc29b0c5956de0a081451bed56d61c5943eab67055421a81caab631c9c85255af86260c3413b55ad8e224f348e984ef091556ae34a921aa21b011c88655a9891e470aad3c3970c5a1cec9eb55a582823d4404355a380664df2aa1c2572a85568609d8e56a56f077407292b6ab3f057c9dc447388e61182acec2cf03e5566e27692a0a33b040c8ce5407a54202dc90f92d509de) (q (ReplayFast.packedGroup 6 0xa9c776c30527e236f275cd61b1e823c4433983051b7a0bb475c87231e863fac776822b29924fd412f894f0926251aa64ceb90e463d0c18282a71b793ae61828dbd29923fc475c5679938e3f844a74eb99e22586c7a083051b7a3fac776822b0ce61dac1768eb90886108c4ca8945132218949fa825ea9931dac78882ed29920c14b58561b860a36f47f895510d2e1a340618f430e463c4417694c99d72108cb3e53a78a7e26e286fc655102e44c285bc6812aa13d1634b84989c4b00f48e74c7f853e4fd2520c72313490c165208f41060a34ec7888c7f0452586c7764c7f9e6e29047a0846f18fe3d147c8859f1903006caa2845098ff3cdc63f8f431e2229047a092311dda49043ed8f890fc62084446828308de0c1469d86651f324664180855f1c4a0afc2279381274e230a63fca411e82320463f868d239e006c2fe90b694833cdc1828d3b0056021478890df1e8a53247a1828b0cde4eb43f1888d08d22904021913908a2157c2578617237e59e40618eb92d6b153499c4a419e223d0c3378d3b046a16a41768eed04be0af42b28a41237e1a1406154c9a1be3d141828d3b1e2208d433d96a71dda532492086730fbe030c8168469092a15348788eb8ad4f11a490754c9a1be3d1433d83051a763c4411a85a905da097c2348a62a8b3108c06150df8b523c44319866908d24bd486f8f43241e3bb482882bf059238942fe88c32992122a86fcf11060a34ec01584690cd20a2c2f893ad257a1f8c77690bf911a516489c43059e22320463f83052d6e3d0485f8f450cd2437c7a1828b266e17c4442904f1f1200047de8f372bc6389286fd6b721be3d02b02c9e9239942feb5b8f41217e437eb5a8f36a17f437c75c90a301865adc7a08305010a3c441768f430e860a2c4b382bd2d7642fc81596a6a1bf58147a190df2d7711dc79b560582820c1478885411e6e11dc01b8adb08a23bb4257960524815adeb5b8f4308f23cdab5bc47b060a021478882ed0c120a2c86f8eb9262e1d0c4b382bd2c3748c479b50df9e220a2c1828141251e1f8c3f0888d10c2437c79b53378be24cda86fd027006e157c2288615095e586a182cf1105da3cdc23b9027006e157c22884af2d6e3d0491884791dda36947a192410e461f8c061888d262e3e6475c8f450282437c1829078ad7313749c756b79e6e11dc01b8451095e320463f95e31c4a409c2af8f112d6e3ae40a096791e862b6c7768283045649047c087db001a3e247de8f450cf641e424a830589ba0c12b3cc1411e220a2c391866f251e030c3f1888d0c223e642428f452cf24e3ab5bcf3708ee5ad47a187230186153424b56b5990231fcaf18e2508ee3c4456d8f8d1dda3d14b54c66905924142a59c67329653c4678896a91e6d5ace34a944aad535aa4234944b092e1a742a756b19fe236f2b57c2910cc617c4b2c55ef88ea57bab56cfdd081a438ab55c7230cda2722b54cf37008211a4a25939d288a527434d840d1e86030c3a18f410e465a9e37989ccad4b11d486f56a38fce4522b50d03f0c060b94011848b01560494836569f88de437a949c49125255a062389534a707108c07e9382a74719349d1554588be509658691e0a6d711a424b534d8a3a478279fc2971e7d4c5e23d91058d2e55127fec29d22093eae17e893c9e0f041c0aa81c09e0b3c147ae8f650ce63c7a782cf051e3a19b47914f058ce219bc7b04f038de619b457f4eff828a4dba77bc02f01113bbe26b85c09dc73fd436c86bb09713a863278e6188221d8a706d3591b41369698b934c965f102413d4b2d965a2cbc7fe4d2395d251aa597cb2d165d2ba65748ffd165a348a574c7750efa1dbc5744b2f8f0e2cba596c78d0ef22cb2691c7750eda2b92596c78516591afe1ad86bf0985312e148828b1dbd312608f85651b412176a1280a08cbb00cc9b5429990ba3a8432e8da5053221b4730429985323bfc0b0865d1b4a00e4b3294231e063bbca588fab1dc52176b40865d9dee11a4b508d232d465a7c70682991dfe21746258c490082114422984af096a12dcb4d8ea1092e1534783885b10ca5a947c487e51e0a50e49b889df010e43440ae8e61057e04c48ca93df09e2401c32e86c09e0f0a6477f969f1c1a010422884af2d363a8424b854d1e0e14cc25a845309be312c62491af09ee051409d87231dde3984781839b250d5a9614c8eff2d3e38340208451095e5a6c75096a11a465a8c625885b10ca3e243f293712332021c7308ee3028a05cc77756a185323bfcb4f8e0d08ee00dcb5056a3ad3e383414c8eff005200ac69184772d431144257969b21423a82b4fcef705324c2e2349221a702016c2318499115e02a4078922126155a7605380ab0036086c7bf9513207510b6108842cad37523c0a0928310ca0004b4cc7e525995a5e1518d42873713c41cd5695991e11b402a92b32ced5a4e2af938aad23168c8d85687806e409c22886d92d0d5a3e0ae92d08cbb154c32e54a388e21252862d4a32189491e01c924682a700e40a99246919b01542318f1900ed0a6677b80410532348c4668e6109da323c23b848b08a212dcb4448cd8532348c466929f88ee4dd2466c8cd000a000414c8d2310ba312c6248ea12382578c70642998532369401588cd88d249fc02082991b4a01fc94f8f0510ba312c62488cd08a2114c25b84b52d12) (ReplayFast.packedGroup 6 0x3c8c4388f2b18e631dc02080ef08ea31d62288453069712d4a6540ef9b7221c47958f2f01de3ad47fd8e7302764a7c69b834b1e6611a49ca920f1c423ba4638c22f14690d2e4388f2b1ff639cc09d860910e23cac94f8d371e5e15240208c7318ee11a49ca939d08a6125471084b5096e1a7c51a90d3045e13ac8c38ee881df3cbc6dc88711e5631cc63b80ef1e660d2c3ffc04108ee323c22886d9253a12d4932434b9b7234dc96787df205a43c411796a71dd103be797887118ea31c40778d37259e1f8443090810fbe40b401581410a8203f4929910b21e245640d3804b009208dc1f9882b0696210c3ff842502e21caca4f40ef8c120504020847701de3ba4148854108a25a1c25796b9091503be23b8141008221c47958c7318ee15040778c8f08a2388436c8577096a1b049b984eb0186122c1cd85ef0c0239cc8e08f34a33f04dc8774dc5891e050494b48719e4621c475a8c7318ee01042348451095e37147399283235e467c42d8d37289a5a0471052838282050cb5e8db8a33f0104234845310e23ad491e8c851c4137162348871008211442578eb518e631dc8cf8137001646bc94188651c42202cb4090ef1a6d21c643890a11fe234dc6dc802b2d963c8c0208451095e3714739813b235e21943f296509b8b010422981471e6637140618743028a1cac5084dc5896e12d42808c7318ee0e6c36085532a8921c6280942710e23884b65922090e3509c2478dc51a6e00cc02a84712142118475a84bb0a6e05a4989886910e21fd43f888b11ce602dc0138f8d25e9371624784df1b8a36e47f88eb50a6e05a481a87e90fda41f43fa908110d65b3c73981372d86457ab67cff11d6a053415d80c3028648f26e2cdc52d9711a47914dc5808e509c7978c7318ee5b2c75a8dc51f124dc4a1c8e7302ba465427884ef1e465b36020928708a537160158c7318ee1f6c3e79651010e39cc0a280b701860e846e28fcd1dd15b2ea2687db259d5b2602091cead8f11bc24b56c5a8465a82b61c1612912144c0d381a907f60e9c1b98425108620dc19f56c1a89a216ab5ec151018551fe2fe947ead77112c0e887c4acab13c42779166aa671294251812c92af31cc63b8956a99749fc8b354a5829a4212329c6531ef15176196837906d147a620891e8a5df0fe480246df8f3a3a82361c36b20164bba0cac6c3032a1b7a9d1c35106c6043a9a6c0c7268236946d65333854e4cca985c691211d4b7e25784f6a53300dc236805500f14926924928d845208d414c52499a7a08ac68e4eed806e3bb2574c74915d148be3409248a34711c4a99517d854a48ba217c2a9085d417610e94a49e9f05348d142538922094a2aec5750ab9173e1c185ce9e9302dc946433f87f65952127c24f067d3cfe56a95e2895b13a42564f3b8c063cfa78ac6cf29253bc6078934c9d7b12348be4dc582aa3712714c08320b9191624686449b831c4c2454d3f857e41ca646c7c90fad321697e964d274612624abd6bd08bd031e79d8c85018e00f422889571fde23fa4abc0c712ae34fc07e96ba990b11a479d40c792ae34fc79d92df1e2a370401580c7190a48c47a4823528ba4b7c78a89571a7e3cec64292311e9208d46e080c7005603f475e80890fbe40b48f78e29272a4c2a642cc850abe370406389571a7e00ac96f8f151de208a49208c87a5323e02642cdc125be321415e8f3b285e255c69f92df1e2a32147788229018e097c49e4c859e7626662349138818f255c79d92df04fe3694918804303ae266422b820504120de41318213018e009a4cccf3b25be3694918804304fe321c642858b0aee2664714907508d24e049ce94cb09424eaa4ccd2df1b4a3cec2bb858b1e2a255c69f92311e9208d40eb804304fe00ac6438c8523de011c3e78f891f7a3d3c83c8603191a4e724abcf3b25be321c642803708ee323c22886d912ae09fc9fa8dc11b4a15dc0eb89991e9e41e43018c8d894609ec38d86c092af3cec647803712ae37049fa8c8d2d825a52829c541271d255e6438f3b190a255c01b847708a2323c36c8055280211842a984a12cee1b04454927f0951266679d803708ee114464786d9190e32143198055280211842a98f190942414c4cc86c0ad8307dc9be4957a5be3c546438f3b190a578c714808508ee48c415e96c1253e4c5c1828fb901863d3c164874b12ae1d444b456c19e76321c64295e31c5200dc23b8451095e323c75e84b522ce5a6c93f8304a287500401891430b9a4df2a04c6f328114b7e79d92df1d7a11a4a2596750d361a747a480c30de6245469f8037119a323a48ac0fd12295afe25a9166a5bf11a4a25949d0d36030c7a486f32d5a268a94bd297154e1f6c96f56bd8aa64eaab5dcff11d7950de2379436a4af123c0408f89105e003c92b56b785ce0ba481d56b18a8e0c12450c055114159f626f92cf0a6e50363ed884f2819586e2f8848d265d470609d849102be41dc3ed92cd000200148e054c983120e74a1f529b9ff639d22aec1d90b4615727a1c0b9230d3d0623583fc9e6f458c3174f118e36434a75cc5f125363e626dec6bb0b1d34ee14281ec860b3ae406183051b7a3cdc01e8d3b1ddb11dc647944b0d0a233269dd61b1e823c4469d82351e6e3bb41828dbd05da11a47f29141128d3ae63b58eb929923d0c3a193a78e464e9aa64c3051b7a))))) (q (q (q (ReplayFast.packedGroup 6 0x2e8c81187e30fb622347c4967d0c214b060238331065e08d4b08885d060211fc960881aab4357ccad095a98abe0d641ab834d06b655c42b28b472a6a2d6aad0c331065e56845d190230fc61f6c4468f892b5259f623f961113bd57ce2af8bdd0aca572e5dd9535179956a6ad091a9197956862af85652c8e0cc41978b8d131358447ec4981869a0d64344868104c619ecb18865f177e31a46328b911312011c83387e30fb622347c48c5b13024af43088c370abe54d602194e493030cc4197847f1301543e4a8894d0b56252aa7dd6312c414dce33d8b70a48b4a341ac8357069a0d6cab8822b168d47f6392841d14b144de01d94e493131a245a64981ac220282443c725083a221c30b43a593020e944c4510d97d62f14877c41d2c3d1806820801b08d646e4300845108a612848b350b38b0a217a837c9b713721db44dd45038dd2140a6dcc47b08ee111a6c1c76d12a932d6201830f088930062038764964736e43918db494430504ad04937abe60e6c8fe4503aa1e140a3c1ca211b06050472a45038dce1bb42818c01196a1e0c49b42d586ca0b52510c137027636524c3cccf1b6608bc6ce491f8de6360a3c1c9871442044c48b8783123d28864c487831309261e4998783127124de48e8987022624da50ec53f0a66375a4fac1bf0f6e11124f9c9f3164628824f9ca1d13e616ac4fa4a1d8b6616e450e47458d6e1d127dcc7b1088528c6030810e941f247c490876d1239283652285b9157926ce3c18771145d24c65068a0e8a17076436045078a0e39d409b8eb68a0f050c09e8e528a0b1c3444e45038a16141449d85031261141628285071365286e3bb8a309433285c50c876d14353e3e02f94fa9e471a7424d4f17826e37a2789c24124c5142e4dd89ad0a1624ca76ec295215d289637386e90f71288e3939137018d27e64fc8ebb026e39da4fcc143027a39522d8c5b113f227d42d789f693f316ec51145b193f2289c2d88a24941b27bc2d98a0c964f1ddc3c18b269d53315c0c74e67837e043a695c76d14fd2c9651e85b915652c8e51285ad13f12c4e5928b230ee22c4a62bd5cb024d306602c80a8972f0a4c39594d4922b24545c58143172d24560a0814518310d1626389c684274914144828b1b7507fe0ff8344841f084c10740c5818a3aa47f889148e1f1c3c23349159e1e010448a8d2b018a3aa462b91cf1e264dcc24b920f0a9a3b7412f80c32d5a08bc6d6c6f314c9315e6d68c571cce04ec78780c51d523e3c0638f0f122a34ac6d6802b018a3aa423a945f2462125c24c8f17269a153432f85f12b52411262bcf0f00823c8c62b847508a2114c24c85c32a89315e62b8f0f018a3aa47c7cf1308d2031c24b854d01861d0cb568e158e46385262bcf0f0082315c62a937308a2114c24c84b50c324a1c278848a9e473c3c0628ea91ddb15249b54e158de62c1248ac055018a41bc754465d820e1972062d3730189241e015910c818b03141828e15018e3bb469580fd1e1e512c24b865f0a8e030c3a189150e46241c7898fb924623c8c78b8edd269a36b42f8802f209d3bb6062830500aa1184a008e15018e125c24c85470a2a197c061848b0e4617bc323869f228617347c78dad26fa4d340a08029208938569cc9427092e3c4c48a8d2b00aa1184371c5151f9503160628d2b0a02066c24b854f1dda3c3a062c0c51c2a506c3f487ed228a42049678dad10da3fb4733813121dd0316062830509be4dcc8598dad028254d469592cf0fc22184b3e80c70dc6030cb4b8f451e255a5e2d49220acfb03149b990b31b5a54d469583051f1a3c5c246967caa6b4dcc62b8c552a6942ce062830509be14dcb508f170932197c7878ff714ea48fc7f2813104fe0a9c257855f018e17c427c90490c2109ceb4c8864818b03146d682731e1e050462b8f3f1a564b3c2a087e110c2512427c427389ba139473381872bee09cc05540c59e1e315c62a8ff7007a49fcb4b84b7096a031436081dd21655ae62a3869ead2f00f49ce568190ca202c0d348a189825324450460b8c16457aad6c54721d544d62729135293d432629f8723293d087e22f84610aa6087c36091e509e24322ad4c723018555d60238aa6a6e711a47874915818616a42a48ea90de6245294bc1692b514a0e34880c6a4cb17f415093bd03ae18acad6862ca4571bec7ee86cb0c51474e967814121c946260b49292a2070b4c881420f841e009a389c7130ec13cd61a081d49e67084417546dd8086075c8bb82952a4a18148c393690d821b741044f2f87ae1d0a0f8c5fd04f107ae0168062800f07c400381ea9e571c6c8e94f239fde48fa75ac4751fc931ce6398ec4949f1a9452746bb8d761ad42794e73a0fa40a48c44d37aaea222a63bc51d0a32119c2ac848a98e73b1c4abc5651d391176254845d004d07960f282988577056415d487186ba0d3c12d485fa53a4992403c8891f3103be07788711e5631cc63b8ff11d6a3c8c2a088071a6e1ffc647847727ea3ccc2af923f0932508c13f84af0cbe030caf6872b2a39201e0778ff11d6a3c8c2a08039012a21b47fb94231ce604c406184e5054e3ccc39584fb10be215c23489568fe704dc3f9815f000a069c403925292af3c8c0778ff11d6a03f42a088711e5648fc7f284af096a12dc26c84bb12ad3ba625a84b7245538860ac969681df) (ReplayFast.packedGroup 6 0x4fc40478fec856b0ad45be408f8076023cb1f42b58452314a097cc5b110e00ec15a812f1722016cb0c45dfa12e30da15acc6d0d721aac1ac8357069a0cbc2f88c690d1a1a449de931d2c4a1acc632876301de1bf412e86230c4a31542208af509262b342ef8b27162504be01d82b5025e197c5a688a70d1a4afc63448a7910e00ec3598c5b10ef11a4b26412f8076221c3558359069a04bc634868d0d221acc63286fd056a098c2efc55f15ea11a462d42b595aa316a097c12f0abe50bc62d412f8abe0d641a68c650aca30dc62d8c8f04c654d201dc8870cbe1ae41ac835706620cbc19982eb0bbe00ec6368bbf09220ad463485f12bd22d3402388a710ee2e44833802b0fc61f6c3ef88991f1240b404f815d04fa12240978bf924f24dc46098c610a9214b43a487630c7a1a5c63285ad23dd21de2af913710ee3ad462d48a78076197c15a8c69110e31b42f895e9169a4afc5c896212c460a8c43b869713c121de35e86ab18b6163c418447f8d66500215ac8872c6500ee01d940106b20d5c44382eb056a11fc8f58be088ff0ad401d847f06b20d5c44382eb0cbe0d341ad8877046a011c64191eb2ba921de15a803b08fe16a41ac8357110e0bac35c86ab069a2ddc5b882c90d221d8c37e8b7d10ee124c4b789730eee25d215ac03b08fe16a42ef835906ae221c175865f056a229c4c08b772b522cc42f88611110a223c7c487e51f7a0004044498186620cbc11a8047190632a45d590670fc611a4446846304fa006c2f791aa914f2f9459a95f3170220668338f831f310ad601d847f0bbe588c2d488870cbe491415a88190aca31449af8c82903318242d486ab0d7a163c922894a856b18242d486ab0d7a163c4188bcc8077177c1ab88870cbe1ae435985c90b861a5c346876300762fac5f082b5166a26f45f285f1170200ac833904f0fc62084ae58551845220743b98785151d0ad66478bcc8077221c1ac86b30d1a1a5c2e185cb0b32177c1ab865f069a0d6c01d91ad00aa15446478461056a330c5d389812ba24dd435f42b5910e197c65482c9092217c43208893228a26245cd403b910e1acc34686970b86172c1ac835705d6197c01d8b7716fa2dc41648819056a2cc47f28b5a80770d5c35c88870d661a5c3b1868d0bbe0d64175865f069a0cc41ad832f0076575466288a71756588413e8a930bde322420e8ac89527419c3f1882106b20d5c1758331065e588413e829d0bde58745648ac70601229e35985c30b963f94654447f910e197c1ac8357069a0d6ca00847f0d2e32ec5ee9571059212448cc804710ba1fa4922914520ce588c5d1447f910e58cc453888708de1a7a01dc0470592320c23f8303045200ea4decbe117d61ae43558357069a5884b1182a31776110439f8bc5045247f215ac5f125822a4a01dd1990fd21fbc8a290291132419c01d8c532af2313201dc03b0be2094c15a8baf21f244da15ac77329dd00ee6618ba7083a00ec06382b52b29229e1ab888728020d6417588a719762f74164896c914f0d5c35c88870ec6177c1ac82eb0cbe1aac1a68331065e0cb434689bd2c4209f42f78ac5059258bc5bb8cc5158e2b245d588a705465874220873f19121c9452c4ac996ee00ac82780890e4a1f8c6448821053a58741834ac785e6107464482a3175600ac827877312a92b161ac8357110e0bac4b64a93968e00bc8278ef70fc6208444c83030ee6094a40ccb7116fa1ae43558357069a2d4c220873f158911fe023835706b20d341ad881b103240a47c4919901425754662847f235126f63468357110e197c1a68be517c22fac59a85f1137a1104b1082a3170200acb2c49bd910e1a3432f8be50d721aacb1089bd17760a7488649bdac422cd40168be10d721aac4de8b81054644324dec5f12cb22faa43bcac915262b2c31185ab158d177e44385df069a0d6413188772801177e44388770d721aac1ab834d0d2e1a344de85df18da331496084410e7e43bc64452c1853a5882562c41d0e4a2b122efc88710ee26f49188c5b0cbe221c43b85d30bbe1a5c34689bd065a118c98380450442320c1ab86b90d560d3414e8441221b1cfc8864c838592124442e49bd86b20d34a00825a90ef17343594551806a53921b7c55110f621dc2b5419586de0652443c887263e4b0444386810d7a1aac1ac834d06620cbc4de9373196e1a243428c6904c61bf411a8c830b1e41b4326950e937b521c4de4c83865a424a4ded2c10d02221c3428c83069a0d6413186bd0d5626f44f0941f0b1e30dcb2295238aca252a4f0c0ef0d721aac1ab834d065e0cb4220873f18aa1c941d2961e937b0d3435586fd06b2098c35c8357065a2784a0f84410e7e26f411a8951128225144a983af0f0a030a4f0c6bd0d5649142c7894b13c24cb623489469907221c34286810d7a1aac6328c83283e163c4188c9a99071ae4355873f190526f65be90ef16a516ce4f089bd12c2270418985b32a1d4b068d6888699070bb41a68357088232f48778c82910f0cc41978887280219348365091866622a24c4cef7187d2606b178423265a05740af81692121221e342867b0d1258c4340865f1302221c5d38cb726e62f84b178fd8910f0d341ac826306ae0d6cad089892ae22cc45be952320a2221c5a38b53053a53ea4c4c331065e4b045ee898917014b06198832f2582)) (q (ReplayFast.packedGroup 6 0xad413081e5007609fc35c86ab06ae0d34197832d196e31345d386970502031c187c09702ae1cf422283e286170ad401d828b0506589c62642b5807609fc98e82b5061600ec13f8331065a0c3c2e99472861f0ad418581e5007609fc19682030ba2170cb2696208617079401d827f06b20d34131830a856b077c130803b04fe00d4aca825104ea32dc14585511745098601d827f263a09842d481e5007609fc35e86ab06b20d3415a8c69052230dc1858263006a529cb108ad50b190ad613085a903ca00ec13f8359069a0a2c14185ab189909862d481e5007609fc1ac834d04c209d415a830f0aa22e342d5d621061649b4131455180760a240f2827f06b20d349fa82630616508c61d430f83ca177c5c842b583ca00ec13f8359069a31345d3830b27ea098a13ad6270075098601d827f263a079401d826118d22e9c1409423018d09860f2803b051e0a1406294231721079601d827f0d721aac198832f065a1a5434e940b056a077c2a88ba703ca09d418782608aa300ec34d869528160ad42a886ab0d7a077c2c7834d0d3a1bf41ab86b90d121d8c359827f06620cbc1488cc304ea0c341878af50926560ca8789c50b5a270a2a8cba3052232da15ac69b0d2a00ec13f8331065e0ad42a88c4c856b1a7434a86b90d561cf434a869b007609fc198832f056a15462a8830b8d7a1aac198832d0402080c021858c856b502c01d827f06620cbc19681e507c60c3c13a41e583ca0a441498c3a83cb2e341478b94811f0a4461f403b811e0ad401d88870d7a1ae43558357069a0cb434d86950d3a1acc65b8cc30ec61bf497e8877061a0c2c2c685b3040607942d58a3e8b672a845608abf09261ddc557447f8056413a130c73d07c504be02d93810b96119a047c03b0d3600ec15a808f06164bf2047c03b056a49ac0478a75025d023e304803b0d7a1aac198832f011e163c2c680430b65023e1a686ab00761a7437e82b5110e1acc9358359065a522c13081e5011e32f4af08c5283cb2ae45218a97157e16b40f2408f80760ad49358359069a0cb4a45826106ae1ae4443869d0ec6023c55e8a99148a28340f2408f80760ad49358359069a0cb4a4582610d561a7437e88870d66023c2f886090cbe1d2c3b6877708fe56a43928af509262c92392c32f065a0a645d18cb1005a577c82295f70a921e0a23fc6ab0d721cf455d42b58076221c15a869b08fd0cfe15f8315915a419a15ac315056a010c01d8331065e0cfc2d9d5950aa30c3413a433f852a00ea15ac03b0d2a047c15a808f0be20c5401d869d0cbe0cc41978b5b17362f34656802b20ce124402387db209e3e2439280a118f60afc1548274862b00ec34a8315023e00ec34d834d110e1acc355869d0dfa1a5435e858f062a16cc64d431580761a6c34a80410d561af42c7831388d2114a15ac2b5233600ea15ac03b0d3604be01d88870d7a1ae4355835906ae0d343598b5b19361a5434e82ab0b1a328c3b186fd195a098461f95e115ea08bc18a82af09261cfc15a408f8076221c355834d0d361a5434e86fd011e0c4c19f82950d7a1aac097433f86ae0d6c1ac834d2baa32ec35986bd0d56575c2c795e118a10c4e443803b0d36023c34a86bd0d560924097c58f191e32a2047c88700761a7434d834d0d561bf434a8cbb0d661af4198832d011e124c1898af50b1e04bc2c6431380760cc41978312811f221c5bb803b06620cbc0478313861a0c4c13a408f910e00ec34d8cbb06620cb4047822f18a232a4097c04322d5023e443803b0d3a331434d834d0d561bf41ab86b90ec61a540478315147a29143bb8a42811f33141ab86b90ec61aac52d82b50e7e0a5c51e878f148500ee443808f0d1a1acc01d94012c9a124c97e834d06b2023c34682630d561a4437e83570d72221c3b1812f0cbe0cbc15f931f277a4c74b1292450c4a110415a8baf197a3f645be42b594b62a343b987850f122c72047c03b110e197c15a8cbf011e0cfc34b8cc300b64e5497e846f263232cc15f964d2702300c273874b0b3212ec29a8644811f04bc04782b5174e0d5c1ad8359069a574401d865f2c7e00a419f869708de330cb2684230b86173404487e310420c0c15f908d16e22074b238c4c867f023c15a8ba7025e00ec443865f0d6632dca008ca116e10ad604782b5110e1a5c359803b067e21dc5cd433f910e0cfc2a888a7092d154609788870d2e1acc01d865f0d560d341ad85f12c7e016c23380290152029c9a987010a4e4eb482782bf0fc61c744108550914f11a46544551a13a1ef219fc6970076151c2499220856b04bc01d88870cbe1ae41ab834d0ec6229c4b784450aa2331461982b50fc64a3a15ac2b515aa32b215ac88d266e1c7441085f100fe0d641a6832f065a2df401590230fb64f2406183e3053a0ad412d88cb128625541839277297e0cfa2a8d67106ae1ae43b18c2f0aa21f8c8338b3f15aa30722a8c34d06ae11143558359065e0cb44468821266e55fc7cc871d182e157c1f1829d181a3074647825b167e1bfc2a849818a6e4c4a4b9c47b092d25be01d896f0926152435f938092df221cb63869e914f221c34f808f0cbe2eac5d788a7057e25cc4c0896f092d26062f88549174225d68b294ad2af125ce0478357025e0d342228b89175e108c35c86ab0e7a44f24b7c4751735229e97e803a811f) (q (ReplayFast.packedGroup 6 0x3de4234846325ea017c13d839105d528fe2bd8c11263a17f4a2781f1004608641cc92870916129c23349e1a63a15ec60885fd09164a744f0887704323de4a2749e18cf60b9497590d503e64fe233ac13b00cd15e634685790cea18b219cc27f0bfa18bc4f0828304fe0a1c19c87391d4e1cec399871d18224c742fe8a3d00ce52142728a3f04f60e2c50684e5000a00a48ed8e9d1f0e115c42d9094947f304400f81dd0d823a7425a8456947b0e5c13d81dd126d28ee2728a0d8a7e4e6a4f0c27f05060a1c9c283398bfa3a6c31781d728e617f431593bd0e221a4444e40679ca60ce4727806713c2395c14582891aee388472849e18672393c033827f138a393414182811aee0aec72849c58bfa4ef40eb8589008651e2033c0671ca5270e33d93e2921719a411a942a90bb595c0c947b384be28ea033c06717ee2fcc42e8469138639644858c8f006e4fcca2195bf0b461ecc36c84a10d8249fc0eb845c921711a467a9219121635dc42e8e570672393c81187df205a1f8c44680671caa19bc7ec82bf046a270c72c846917ee2fcc2af86110bde41e44e28e4d1f02003482d49c5808615dc2c5905708a21c6c7e749c388d20ce472780671caa217472b866f121635dc2f889c319ea408c95e87e3217e39324e1c85d1cae17c423483391c9e019c72a866f17ee2fccaf18c8f27e637942af859905921244a578f9890bb2fdc42e8f3f00ce0ce47278cf51caa11a4907825f222121766f289bd1cb22174b538e4c90bb124419c8e4f0592019c72a8669121635dc115802f285621741808cf5001a206c647880f234d26f633d944a93133f743798a8692df0d3c175490b807a019c72a83391c9e11a49ce8fe5190a379436e8cf5046a25bc4c4890b0cde395c907825f054e28ea4c4c04700ce395419c8e4f046a197c3428c831cb125be67a80671caa0ce472782351cb610343798a6522822a92485caa32282298a482c05f0b4a118a465c67b0cb11b7623480552bcd019e03386dd1c9919de33b955080cf019ca138e56915b011c86048a78b3e5512429c4df237e1c8c29a92c711151736332942a80cf394c0338d770b9a450c67a45cd80ce35dc2358fe5247e0ce472782290b9a39643328c85285637922e6c46b17ee2fcc7c886012372017424584a1236e459a033c3391c9e00bc4298cf520ce08a43ef902d0b9a39640338e53008a41022e6c3391c9e214c67a82290cca3f6c15f90670fc6208440e83f1111a3e642af8e530fb63e248cc8de5266e1f7c8168813005e2fc45fa953100ce0dcc0068045203e11a40f480ad1086438c9c0964d075e3bc421384950f12173452e4853a60a39640178e53006e0ce472796370abe54aa396c29120cd0ce619c872c8f67323c2a996768673214c72b87b30d1239642f883391c9a1a6c72a865f2579226e33092bc91233ed48dd4887808e3f3219cc3392296396219cc3390dbb48c4729433990a6395c2f88633055635dc5fb8bf31caa1984a328cf51ca611a4021913908a24bd42af92bf0dba118c58683390526394219cc2a903f24964ae2833921551b760218f7923ca1b74252919285a3480c168908690a71a543d9d44b1ca51cfe00d84608e5b502c6bb472584a2534a37fc04108ae12b485946c58e564e6a35cc22f1d4519d639986c08c4f16249c245dface648822e9c90b12360bf448745d1807e1eca2e5c40f238916b620794d681e703cc9aa435787964a8a13ac713202e18b2122c4af2d25041606a80d90682056a03bc6330ed6199c3a58b0280a701dc02980512a1501de03a8077048a0412047c30f03ca023ca058b9a811f0c3caf48b5b005616b4651808f18f60a4c3958145011a1f844308275192658d45fe91352a9e4e545e64275861e023c63d81452bd22d6c01585ad19460a4c04687e110c21cac0f2803b0d720d5c28084df2b6213ec6568531087a42e4a438768811f079421a830f2bd22d6c01585ad194609d464985492b66055407b963b038e023c0c0954f179909d60f284350076140413a849a8b671c749cd4275861e16b4651803b0d721aac1ab834d0a9a1bfc65687650e7a09d22d6d61303c916ae1ac8357069a0d6c09b95d88b1f17c424888528aa30a449c743318eae42e213ac72304e90ad607e890484c3239c41941e583ca0ad45a641e583ca30dc1978261277a31a2130c1e5186e00fc0f28c37061e0184304826106b20d3413194de861f00eca2542b583ca424461b41e5abd2079213acae9165a2bb20f2c1e518ca098601d955083cb077c0f286bd0d5616a4b2282610b1e164c31384690b521aac35e858f0c120d641a6825b00760cbc196827514c21acc3198a491496298c5338a650d8a1c1c1d487810cea1cb4448889a84eb1aac9a242618b520d640ef834d04b600ec3558c5b08d21c0452f41e583be00ec35e86ab06b20d340f28c6504ba4c74634858f0aca09d4b228a810cc2098213ac1e518ca4c74634856503be1aac35e858f27ea2e441488471153d0986a7d8c6c83cb00eca2d8c5a807700ec0f28261056a319413a8c69066230dc148828f17220c3c0624331807609fc198832d28e6079415a826118ca00ec13f8331065a174c185c03f04010ad601d827f263a0c2c15a8261007615441428289171a0a6461d830f83ca00ec13f86b90d560d5c1a6832f065a1a5c18745518616) (ReplayFast.packedGroup 6 0x47ae05b90691e4d474625a839b22cd471684a8d429f8749fc7e14fcfa0f249fc7e751bb9c42031a8a9c72b007a48fc22984af0abe454caf651b79c420312838c72b20e146ce0a88d38a35b12bcaf651aba67e418a8d3c5fd054a0e5c8e889369f8f17f47e35179883651628b5c2e504ed3f0e99e8fc309151a2e39c868b0c593c5e0a18f16a2cb020c95c44f589ea183a55dc2db15760c828b1c39904f50c6e14b831aa2b71c34279450b856e142c31746878d0e561a40ac5ef0c21120e00b8483102a07b2795cf2b04f544f615196a0a26f17f45244d8f85220a3c6c7479b880e1e6c9745131828a3ada888c41d060d44363918792a1fb00ac6c850fb828a456a87cc6a909e543de39791f2a1df051c9ef50e98b321d2c33584bb0c8943968d99026a18305b4247813b1f1517e62fc848aa17f13c486950b98db243f284ed5bf2802323ca218f1920024a62311c72b0c45281620f81351409425605b803902523d240cb917901d542463b9877913992ba62f8866515d1423607e90f722b1421e2088216937f44c46e087648b7326fc2dc89c6a0e712bc22750579ab208ac693502f828240bc033504180420ca41ba502588d21184b46845ea04309f41e182769caf0dac72b49d784ee275c9144fdb8cc23ce27ebc66f22593ed636c86289f570a247754a4b851e292a629c14118a53e7e20d90e49e9705647134f3f86a643a2797c66f0cca3d2a787c35506c2110277bc3df20293bc614484a49d6b0d541b0843e89eb13d44194e679aae1cac69e4e5b837e3e7a72cc0c71b4a4d249b24e57875e4d5a72ac35306c6098a729c4092779394636d85929c9f1b0445980c487df1c1c1f783a7071939363958dba9bcb1cac6c74cc386b6330a18bc133062d16ae0a085aa93eb0e044fa4c1985ba30624e2c3811ccd0fde15089c487570eac1fb47b18f623cba291c4a70a4508e601582389aef5534b044cf7854a569a67ac1092a25330e1a9956e997b155c9c34cbb8dce539a659c143295132c634093c0994305b40334c9b8a3a064a642c41328a931b636a86d701b5100e201959098d33fec7344c6598ca3c3c2118eb698cb107420f8eaa98c32bac6dd8daf0502368262dd4a109f5315609d8e7498a705a47c54c51a03a18a2624c235115930ee90a80d88b1b1b4c2c64317802600347c38f89062d30de1a9902088e701542394c33829605d48be48cb8bee232a60bd25b219d304e06b951f01a52ff63489300862f057c18b4bf9866602f49e64bf79f76130a5fac4eb27992fce7d5896297e348fc7f284af0abe547427e4beb8cca0a2c64182c900023f5a5dfc46b23712e8eab191a88b5b0e142d64ba1811e0c3c60e4aab882a197c17e893e8e8f075c14e927281771d1c26984d71555014602880ba972313b4b414b8d889a2d3636c8b3b894612e259cc405080602aa592c0df07e620aa366c7ad20290c461bf83110881173e36685ce86db2c941b64b2da4b2119a324cdc10c912c9e93480ac86db0db49ab4b25a7aa20921e6c377079a110258ed0252969087632a821d0cb118ae2c4862a962749fc87d4b038b064e1257ac6910c552ba68cc82c9092249ea540c41b027e5082521cc491b91188e272813d051e547427d439599fa0e54a2545ad842216b21cac041028a33ec1ca86950d1a1a4467c8d011a0e5ab429f86f30c4e33dc12f82830456290c53d86230926114a1cac0410262209c0a28cfb150233dc9ce84af072a2ba2576c70d0e792ba69c2844d092d0e566818ae9008215342a484931a0e0e5467f845319f22ae62af88529503340c32f8ab90e46341c34b86851a022a046824ab9805e04c40a28cfb1a062ba402083131a06197c2af92ba93cf3e448dc801b13cd142e399873b23da162425a850b15710fae1a082b707d50e5659d8b39086a0aa43ac8cfd15f60e5438884b70e792ba659d8b3904fe0a2c1488cf919ee4e144598cfd230e12d41ca4ad588724612566cf890be220bc0078fbc95971d2c4aa4ac9853a41ca563c6ed0dd6117a562c2c92c812b068a58e5e8cfb19f49754abf8b4653d255ec739054a47da466c47111992aee200840320d92ae615b965e955f137c391924a954b076c16e944e954708a401688ac8a47148c9d24aa1883a0a04181448789be12342434a9f878e51da54cc5f70cf648aa54bd57723712a4e23485de913717c444d4a8f85163e64442888f1f121f947de800127592a1e26f939a950317c495e4a5b806e2332525c2850189173614282290b9929268b1862c88530534923439586820104ab480db2cbe38b405c80b5230e5714214839507c104760b6937109ce04724b7c21112de098a2acd39d08d2128c25090791e32117a252c33904fe365c25280c705023fa475144a58672508c6cb433986720a2c14380c705063a8c9c2828b06720a1c06382831d4622cc6158c2d1d8e010c918918708d24e7425084a3094a117c83c848b2326156251fd4d3016a08f2459c60707323ff219cc27f263a17f419c8287050622cc4eb857d277a162415f838b1d6e3084984839900ce4f344f08ec30916129c51f8df923f63de4a4b4a3f827648d40b687e90fea46424f0c4e9091522ce98e8c111d363a744f08df3147e41e433d92eb09ba4a7438e87330e723a7c9438ea709de14d4033948509f622cc42d4a3f93c215ec2fe82ed147e)))) (q (q (ReplayFast.packedGroup 6 0x323c53a918308da25aa9aec56526b94c960b494b0a62703f4893446d83ee11b2984c5f12c15453620d914ca5b7137c299872b09ed16ee1cf85baa583137c8295203a002034a06ec0f701b946d69f79312a2c7487c969401380263e0255fd0d1157d446e7aa85651de9432e8da8a8ea173057ca67482d851608ac96d46418952546a1ffc46b0b3e50945df420d92d6510a026c28b0cca17c41648491151e2fac7de825325260dc4320820d275e01341ff882ca1234bd422e5057a5261fc42c747619d4a05046d447138e261d847eac71509152b9e38e902e955741f44604aa19dfe3f545504a07854a17f450395c095531c9c55441f18e2e1d440f84a2b9dfe3f449a24a078296501a4c9d3710f234fbc99247818f26131c28647778eee1e0205dc0bb13251e3ea2d848a8eef405c2db43b58f220ed43bb878f0efe2caa3bbc3b50f222b9c3bb8ae292e316d478e493f944e28ac5034199927e25c4555819892e326441798970a05f17f4150862c9f5708e48334f2b93b61d9e7298f328dfb1d9c3b0834f0d4a1bf23bdcf2b0ef6271c3bb89ca9e5726ec4db87751369360e14393ea9a570bb47d54bf585424b02592d25126112c66946905695bb02148174ad182825252501c32f140528267ee8a08959f590ca54450bac2e142a566c6ed21712ad62448f2a85ab0d6416a45798c0e458a2b6c56d0af1289651290ca953f02045664105807e041203bc50100ed2a061438a8094472a7c88b43a98ed6288a1b6c3a906d9296e1b98b2492d7113452d458f8102163a16ac36305a9066617a896a81d703ac0cc4aa9828a4e6a546c35506ca098a516c42327d1280e38d84ab0d8127661bb820293272aa44ec478d8f1a38bc761815f1cf91e366508df902c237aa3c0ca030f021e1c3c689cc8f03264c3c08994943713a45fa4a09913e3f8410149cfa236560cb2d878f139d1e2eb308a188edb271c4e5876d13911dee3c5877b139d1de64c89203139116de2db87790f1a1df44e74779938e1de44e54a039392271c3c2899093ab27545018a08943351ac848965d132527064a98d8312a126ce5468d2b14f525e620989be92ef28644d98a1b145916ee05b947b025916e6ac1946a8b6f26444c98775132d16d62da85b90b7616dc4e043a592f20e941d383af12ed2a6e0eb82a104112a56209840f0cb11f0638688aa8a971d5c2a587c0876b1e4458c8b150ef22b621d9c24724b23dea1d6ca9507662b441d68adc87670ed41d98ace952b2a5455a83af1535544e023848f23de1f9e3f380a0aa23106c890550baa16294aa0ac0392829543e20992e8aa1729f43b98a7eaa1300348d24e7b82aa39eaa7dc7df205a47ba659c7271966107c0ae95fb077153d614194ef84560a9449e43959ff60e52a73d2d30959539694486289c5304ec2728e28a9bf12ec28654d789ba16ca629c04718a5217642e80a688db4c1423654bf89ca414a4c0c7e110c242043ed884f028205a42478981291d4cd640188010fea3e2499a4f8b80163e2a8ced19d06d152d601985caa6934d2417f54afa726246a8e4c4c526252606262898084bb09741a984c29f430dd42e5446d88da47248c189051f412c2601f834102aa040458453f9a7f2335a9b7c14526de3f448d754ad8d46576a998c4b3096221028b1c2a522c5083e107825ca137139409d933094571de45154f7da2d60b9486a903f1efa426a8cec033233952a61538a490292025a8b5c5f7207e0a948b54ca182d2328289ac13b2269529e0ba90eea7d705149f554a18846150c0d45497aca24b34033548b845e54fa819c9472066268a829c14120a5521e19a83baa8f3478c35d84f30d52164a9fcd3f9045633323aac75d0eaa153aa3bc0b9016e13caa39d0072779423611a814308364232a2dc70d21f343e43a0545989721b543145289a512122aa2ac22f1dc944463399110a49349240625451807e0364b0092a28b6b253c4a585b512a150ae36a9450a8430084093541d8de6268ca07d327138d4fe69468986a7cf0d341ac82632b294f7605b830f00860aa41a0929b2a5215dc98353d585260a2c06253c182760e52593c1c7039616b418f4217842e2c9a012c2a900494e967fd8e7ea5370e6c969947c8a1747b425b84b5245a16242854a3f828a04ec94d83048e8f49b406345cb816e009a0eacc1906d103d61a0803f03ae180c14e8ffd0e8e4f740ea839105be172c1ba8a3f01c603cc07a4f4383ae22cc9c28f43004d08ce1198421060d4e1e2729508a3f30a848fc5377803a4dda2fdc5fb24f54dce25984b1112d45ae011916aa6cb348423c8f00a6c3057483b532185624c829afd65126ab5524740487390e643529a9cffb1af14d2611082fd281e01e29a2c1452b614c7e30190ba9f57292c7d54331a4fe0cc2984d0790c063caa963cd1f0aca352254fc3cb153d1a6634c92c4a583075c89b4f37854e17f47d78f3694930a9c2fe8faf14914aee1428281018d4ae626e848aa3d747ac737432b86562ec2953d14b19e14a8ea8892a6a5334f9caae527b89d6122a939c44324422632936c603261149ae12295eca4d30924a699360a49705346f851b3a36633f2923c4ed1f9549160a1941ca453529468151f7a3ee3972910d17901de107c06252038ee6272a147c28f0e56050c73951fd89ba4a828fbd2d11dc147ce72f81511dd5) (q (ReplayFast.packedGroup 6 0x121e0208487095e4e72243c5f10c66512c23490250d3a4dd424b82651b56368c55b853111ca1c8c24346a1a6a6368a22ad65508a911ae235804118e91676ab595891111115623580410b3a4b4c22a40658e5644d4032438f8d420e3ab17ce9d2c4f2a8c7554c279a5a2d645ae954f1a91308e6138c231da6553c757561f983e306c763954f1d5556ce44d8ec6a3872a8c78e889b1e3d458601591611df2451404495dd086a56cc0e380f702ba00ac8e1489f913e103406b561d8522449a620ce99151e3a8a61ecc41187a3b7caa78ef896934a344564b459a3634945a48b452a9d586664c954f1eb9585e149808cac2303cc2615217805a011c1149216aa4708bca91509188e256fc8489400ac17578c89c5609aaee56fa26dc6f309b5580623b94449903320423155fd8abe58da321cdaf1b96371c3218dceabf711a489c8043204a4e742bb84a1098657ce1b185a71619330e6618368abc715dcabb40e381c6043a8cec16923391bb614a86ecabc311d42bd844ea4fb4a5c8e1919d82be3602646c7cf2bfa334a641c02d19190c661158669050a0c640008c829037372c6bf85f124f90c6611582c90cd20a1440d42cd83ae0a5487f8319059e0b348ce431983ae0a5418c55dba33203f4b51420d841a323aaeccd0f1d8e173474e4643859217c432155d79af62a8c6bc40c99b5e2a8c6d0407580aa11c403a92f5019145be333916e8ddb436c37647918a721e42783d0d90915206e6418301001a3c1c40d51718cce45c2aead29f213932363798c8caba3369c6b28ae919993236117856500d232342e04fff9ffe278aadac15d2b691a4e34992c4964f10f4962954d164d05f65ff817cab9739bc0a691ea804b053c01255c188e63a029a0d4d327a94106062872701dd3c1e4078d3a8b2b1a8c35785950bc905f6af4803302f92c3e9a08b0e964b26ec3a789848307075c14f8b2482fb10d47838155020e060c820817caa5f057ca974f8b82be3e2aadcc86f0f2d56c69b987c6ab53597c78c8e2cab4f17ecb6655a1a5ea52d2acac219246e4792ac8c6d91625475e02091d6872b04ec1ca45099f121422a92cd3d0aca3472a8fc957129552a6176825f2951546ea0f8ebaaa1354240f64d3f9a7e028285dc1d718320a74a7489fc8b3709fc17c8d43026245621b7c36f0b3507ae02281ea8cb71d5c85d865b09121164294545d8b3e546a8c7c2ed251a463a926c59f23722c34261439d82ea43bc0a3839d2d3933d6053801b19e919162cc8644a41b17f4011805f04f64934a2740dd8452469406e806a95370a849de89db241a2a6c552840928b918d64278634a5ff061c4574393872643ba18cd5251dba4bfc18c463589be18d493b5185aa3e461233fc7570cfe195219ec03f13b62a6c19e85d0a9db064c0789380a10f1ba484354e3a296347aa5cc89b1a114f4693f84ad157d49e60af925d24f13d4e0638f3b1d011bb68b98f5321550f8e38b83e288cb1bb42325335a70e46da55fd369230e12dc55f92d28e8b1aa43a25311828604f403341298952130c277812892df49fc96942058086276c2c482a103ae25bc10247f5a28a1fd4a7192cc8c17182c92b4bbfa66a069a1f0c14b086a0a5c1cb8bbf07c21b5c39e860726214e2e38e922d8bfa56e28d0cac70eb9443e38c910e910703f46cb475d8b0a1d7237fc0d52c1e4e8c44145f98bf61bfc2fc92d2895b12d42564f41a8f64652315c29b0bfa010c2c489db0c560c348b943b383ae07e414b93851e8638b401083b2977f052ca5c4a51847259aa307d4ed0c1d1d7691692888d734684af646838526558a300c6b91da5179e386859714a24e2a121c24308d62b1c7a042438d0611ac5df859f158e130425e86010caa205c3ae824322ce179a7a0c68308d63d049e85587852636f28f6d5692cbd3ba68f685891dd1539e2bb94e7230d560e2358fe50ade48fc5df83ff2aef49fc566525789be495aab8d14b1c110e4e1c98f7ea21f1c6c245468b854a17f434548a18cca44bc164888f1046443a239c8a108e5305e0a18537182d10062008405287d431627690c4a98708ac2b294c2982f05a460b9188aadf13942c75563a09a12146de555d850e0a2c0635311a622487aaa7c28b009a022291ad233167603527c7cf8f0952464a3c8c791246901363f1804d0fb544ae143912b01155516399862caa7f14fc27c4b1f8de6159458f55358aca46fa564c2df159154ae0aa8742aa531d0c1cd873caa3f10e4062551d9ca645ea215c43108560da27c5c13b14e600147c5417982f2052c0e3551b8c0619529fbc02f27ed31560a28c549e573cac9065517818a054473454cf829e246a009c291002629ca232c6eb08c952c633093c8a9534a34531404d904222647c4804ca0b30b9482c90d4a92b0a141458da0a8d7328404f41358a7604d2a2dc66f060d04d624784e7026a3fe699a94ce832f3fe47a494dd032d40f630182e5207950963f480091065190622f8b0d0c8114262848a9ea6bb19bc9ae53f9891e314a0e1c1470385314e0158c52a7df4d0c6ab450984a6142494953eb99da15946714d3b8456159469d53d18c0255f29d7d3812a2e230a94ccf492531471694693f88f770534a3d91c48ca7194c3dd52038952480c06d4f4380863d0a841c38b2105460e135848a9b7b05149e890fa92d71aa46de446da886) (ReplayFast.packedGroup 6 0x9fc78085fd0af63eca31ec2c908ea323ca2193170abe1b642b78a8f128e11e401b806126ca313c6268f0b0f22014c73181771e8113d644a8069097e1d445d084f514ba2adc52396c901de28ac062874b08ea2b1c2998b2b132618f4737845587361154950463d88ea12442f882910e5a198c3f192bf1132157c31e96370b324b9255bc02f148e03bcb5796c91e4d297623a8ee11a3630e426f8533008e00ac8608e5d008258dc22891cf23a23b944bad5870189251e92087db1f123ef40228f94912b12fc319886788d24bd4812804108a21284b084751928e1d4427a88672d920b2452388951546336466e85f1050a19944ba489599aa17346e948678ea25b246d8853309be1d4423a84911b6a17c452380ef1646198c3a58c810b3218f4449889520fa21ac43387818f022aba523c54d21d51d464a384f504be1d44551825f0c66261c6d88533148e1534077874b08d240941328a68948f11a452e47518c6633546678cd709be14cc164822b0cd2120c66c87510a9a33743a58469204a3204322c4bb0c891d4666a863314f2291c348875119ba1d2c53f44838cd208ac2488081050a159475c80090905251e2488d9d1b46137c29984f5199a46643f6886b08d2236c4a391cf25c6006c2a68461156e537a4a3c4691b3a57442cc8c8091b7097c946894689eb18ccaea44bf80d2152494f84bf08ea56b4a298495007613d446d802f168a2a8c07796af18d611aa5a2c475165649043ed8f891f7a011423185c3285d2cae0178d3314e35abc07748db8a92514c94f84910dbe00ac46d82c923320c543f4934b05164514aa496511cc5236e2a4945308ea56b477280ef0a7e1c8c46946df9a362d1469280292bfa2a3a27ac54928a656b494f84f50dbe2a8c2a495ad28a611d40778b230a7e234e24a8af30e1a406439e86d5089d1b7e2488ccf19b233742f88285235222147c48851153e4a4c12984dd258513d62a494532b5a4a7c6ce8ccd1b4e36ac8cc87e9205255b42af942e897f4a7c034825f09ea1b7c4698a71154615245d088db18ce12fa46dc22f11b529c694f8a712d522dac5b784be94e300bc94f8ba1169e3f2c26e84ed253a33e49e096510fc2218423490e3273212bca9f80ee91a71b7c94f88d300562d245d08c39097d234e3198b47169611a481284bd2b4d1b7e36f88d315461b7c46985490a0229c479685f105221cb423487e3092a223432f943d0c2129c60178491045e226c638935b026204ec0ae91ea91a74a7c46996a92482355c5b68b690099234e94f8d31113634ca36fd29f0922020414c86a100562d247728ffb0be219848268e5d018a139409d965102aa1f6c23488d3105d1a8668d8b451a4a00a423490ca89eb4a7c12f854909ea1a8436f8aa3253e097c27a8549130e236e234939914ba14fc07746dfa53e15246678cd7059208ac2349399092a337429f86f314f6291c9378fdf0bf61b7ca8546a184be3674666928d08d24e6452e853f1b5513d694f86a114e22a8c94f86a114e2011c12f8549092202044c38db31b6a17c42b2866108d2297446d8fcd0fa240a427a4a71a53e333c66c831919ad1a866ce8ccd1b4e46643f88b4900121a842c744bf8bfa49fc23489e12d9905f60158b4880d30bb45d080691656554c0be8a711ffe00bc34a84bf1eaa327c8508d471dde011c7b090c1145639fc5038f38897f3ffc01786950c6644348508eef261a221c1178c710fa2544c0a29145057e419c990827f018609d425f530d96be35345158d392b5617f40b992c5a8f2122a8b0c22f128d44367ff8c9721423514638813b147e05cc73e4fff85321a543198ef51dde458477e4a71a58a00bc5388f5d1eaa327c26f85332142351c02390c12b0e39fc0b98f3894e34c3429990a114e23ffc08f8f651a92199c379822f2cf13ffe29985f10522159433092dd257e222c6a688670de61d2c8864a71888e1244319854d087a1a745388fff04fe0c8415f83151a924b1c3308b10a61b3d5c2f882910aca198495f90a11a894b1614c8c431dea3be429986612142347c023802b21821a0c72f81731dd5458633386f30e96271c98689ca9ddf15347e2417da7f61524777802f0a924fec7fd849102fa3d7473f85f1052204ec04687e30fb6223483b957902ba3d84850843d1a8e072407b912682fb4fecaac802f1ff6140432f811f0be20a442b292dd257e223c3f2808d027628fc0be93c09ddf124414c8ef90be219848508d1f22c241340aa8eea963f1c8c58f856524de2c822c2c585096e438a63ac6f3264d2caeaa98eed2d6623b2538c54d087a3ffc96248ed808222062348a712739121e4e3926f139101a624380690d2a4fec44090a1284e3f142a68dc719a618cc6e78dc90cce1bcc3a5822f053609d45958fe115152206b598069890e31d48508069110223b4aa98dd891db01a46e4869b08de52743198dc72bea373a440c5a9088e372c2d493590cc2334c11788e51b8e373c299854d0d3a2c42034cffb0a9250dc6e484471b964d643308cd3008e00b411788e51b9e1a744768b1126a61f444408eef00d1239633086f311c955ae34d9558a6a712442f891651afd31d6020944b08d24e7434d937514e3114c8d8855319012396538956c890f121c34a88e4890f369c24382990d362396a258da0890f02042d484871b411a8627284df0d41))) (q (ReplayFast.packedGroup 6 0x1984ae48dcf141214fc39186f3162a2c6c806965f0e852b162389374954348c4afd4a71946e0312531d3d520cd297635186a90d4a12dc9b44993881a3f7457e48d7848e42aa3c8c4df0a66561a3a8c129246218cc77695fa8dbf051c0e346378a9a1a7459345cd895a49fc9b490db25a504a60949427017a014c2e68e9d005e587c029834b017a17342488e9d1d8614cc26f802f0c6e3b1c1488d0f008e0c54ac390c1057e264c75b4637a3ea04a22e6c053069604a423a84bfaaa2125c34b854e86370afc9e1412d90b646ba05ec0531b22014c09480bd2d92365a05ec053069604a46c588e51996011c23a8d930b9a363434d84950a9e320425f94490a662e245c584910c6e0e5ca17857f0b8e595418d848b057e436405080bd1f1204b442d93a08c6f17c423a84df092237946c784f710c6216c4468f89109e184c30a80a10abe18dcb1b850d00364a5225fc12900a60d2c6c988e5199617c423a804700ce064465088d7255104a61a58053097e04a43c887510dbe3a723a8c79102521d4474e4a0788e20154ad0479182521e4401788e5140e30a46128ecd1a26011c86080670bfa0104234928908a5281eb548a0704be342c50ec46922c1281e31984691902251e2fe95ab053656523c8c633181a3a7c4728d09008e00ac8608067008211a4812939d08a612848d04129928e1e444a3802f140e308cb4a8128940f00bc248969502523b347698d1309be14cc1488047062a36f486082bf1d76264e9e18066825318cc23492f5204a00bc2488993045e226c51a935b008204c4510815d01e604a24c9c89b1a29251e31988671d3912fe1a580531b1612fc4a38d8d1326332c4728d90932700b45a449479b22364c6ca863311ca332c016822f08d24bd4902951291cb18cc84e44bf9b26137c6ca8d8b1b2e120c6c68d911b2a362c6cb85650cc218ccb4a8469199608bc4728d9b0d3a2bdc5318f1919010d2e02984bf0696251c4c98e9d140e2874b138d0e943b264c74e8a0708f64e643468c21183a3aac76582c90cd617f493f8aa113c2122c75b901d054a4b52503c2ed1742308430049939d3a00bcb0f8e9d1d8e1a6c01796af1d9625ce2a39536928f0d2c0298d908c0356ac2fe927f13c240721a5c4bf2d92014c25f834b128e56b423a8601005e25cc24c865f1326281c5628eb0940f00bc2e68a7093272d0459e8d152a9e342a4b9d5ad05da2e844b98c2d08d525ce1768ba1005e5abc61a846a8c03251cad68475181e302c7538ea31a12198c391802b2a9e180474c4947ab5a323ca2184790abe15bcaf78c41128e2a3c6159608928f00bc5d08c151d6203bc2f882910cc61c8c82293c915ba18f68e880c4869712fc02996c91b1656b46cd834b199611d46cb85cd0cc61c8c6c686018d362c04386873d26da15fc227434b97122e2c647834b288512fe02984bf0c023a7431e87910dbf1b7c76286951a1e31c40a2813b2b563adc67b80668f2356cc762463d80a612fc3008e9d0c7a1d4693386df9d8a5aa4755463d98e63b1401786331d8e0a4496e888f0fca023409d847100aa00cc98a80668c0312fc029863300d218f430086df08d2409437184968dbf18cc32ec46928961916b5c84968c0318cc300869508d2409437184948c0300bc23486011da65abc0bb8ed68c0300bc248889b1a2a1804638935b026228840ae906a8c7b304460680410c7a11a425690b308a518f614c80691a12010401584910c663a8c2f8866108d24bd49ce84532362157c2aa92bf1f7609fca42949700ce09ec84187da897f014c6c88d8b097e363431e8aa3199518f65c48b8b191e5a542fcd29d0bf112fe6ca8069199608bc25f8d970d2a13d46cd86670de611a45318fe115fd13d62349398897f08bc2b288e51b3605f623481778d3a5662034c6330419014e03484bf0c7a05f43a88645059212440298177005e0a0c92083150fb6309c6a28b5f16b656ec3468cfd140e518c69c854d145635320bbc4911a3e3bd46218c3f008e00ac18a90c1187a2bac27a8e5e80a70b2423d9317128e3bd46218c3f1dfa1e4472f80330cba05dc029464582fa368436f9317143a0b246e38dcf09be19ac3a595bf0c8a50023a8c069097e18f40be8ba11b5e428476f802f1a5a317c78d8047218239a423787511e3e1a349718a070a9a031451580ee8ea300bcb57910501dd13d63468a0682fb05f48508daf092234b478e8edf09ea00ac8e1822f028e4d6c51a815d028a45f4062463d897e01a42a4863d132625cc52e8750956f40747d94a5d8592124452e802f05060c54a318c2694bb347c01594631879264e31e84bf00d225cc6d785491a5a3b7c4c994631e3d264e01585492d5e03bc23790d692e715244b9463d897e18f40bed0a10ea205f444ac28305921244b5483151a8d05f60be8d1e8ea3368436fcaa319a518f625f8069214236bc76f8ffb09eb34b478e948b1cd112fe0348491010212fc3a8889509ea0b2431e86df0506264c26f853324820c543ed87e11f1256ec54f88611f7a4a4c007815d24ee17bc52e95e10d1a12bc913962a94bb340c5b98b71008229748ca499385060b242489241062a2d845b2804d2d92354236fc9932d920b2424886df008e00ac18a90c104fe0a2c143934d1cc601049509621189e2976b2a963693270b242488c471a42311401583152a9e) (q (ReplayFast.packedGroup 6 0x33642fe95ab128e59b457f443d966601042a084910c6617c42349025273a4bd407984af096a12dc86c8bf70763332413ac13702be579411f40518d5e155c028916d1e2508ee2b286610c4508069c3815f2bc9025e2a38d4480a7025c100819b013602140294239807e317c73480c5016e2c241d0947080a7014c11d863303fd080611d819b0136025c042875100a608043478eef0056011c11c8695055a282413a90c1055d0cfe8ec91ae855f0bb404789db059e0abc51b94d316122ffcae242759eaa45bc7ad42018476066c04d8097010a014c1568751047218cc34a83b10d1e3bbc50482751a8e35348b88d44812f08ec04d8633067e025c0ffc03f0bfa0a849de89db03ae3cac20487670aea161c17594d304020d941a8821b03fe0526501848a812f08ec0cd809b017a590c2fe82a71f5e2b3c53a8097289e09ec3468149165e445c8f18f36867f08ec11c819b013618cc34a833f05560ab434787511dde282413a8dc71b9245c46e743b1855a1a54124869328d20aba19fc23b0d2a066c04d8acf01790abe34a93bd2b5642c4817423b9fe208ea130c157055e025a11dd0a10472066c248809b0ea2014c11d8dcb1a923d5c023802b04c23c7c16490c1062a3a0451b821284c3066c04d87510476372c8508d490056047c11c8f5700a6124426f853304c2092caa0833f018e2aa47b242618336026c3a8823b04723d5c6e590a11a9200ac02390c11d0202dc0a38053007e328c653811f0c66464c2c79235093604040848f7f138a153481583a11eca1d0c3898d228477066c04d80530ea2428411c8491076208ec47780470056098426f85332182561c321843d11e1190e53180c518f231f4026443d85920a2c18a4261992a3244aa78f1a84770ec411d85f10336026c3a890a1047212440408dc719a636bc26f8533008e466433286430fd2153434b8260876308ec0cd809b00a61d4485082390922092c34d9541076210f4015833f0e861a6426f85332b0e55940614699860a556c7ad443d84723514a9d88e2867f10f434c832104fe0cfa1d8c19b0136014c11d824b0d3655043a88dbb0e5611bca4e8dcf0e86558211dc5f10336026c0298751214208e41d88833118223bc023802b04763c6c86088f1946e39a2460c4910102371c6698daf1b92137c8cc9425189120ce460883309be14cc477823b12e923be5118d2c9183334c6d78dc90426242a1d8c19b0136014c11c8633076210d415488c102aa1d641a08afb11cf1c4439e86d50da647b2460c2a9086a153434e95812a820b3c4f143b18762066c04d80530ea208e441984df0a6623043a195871e72030c14a87230de628244e648e39a9a34e49a290492afd230626f854d0d3a26d4ac38fda906717c47aa960d06090ec62f8819b0136014c3a88239092202043198dc71b92137c299866107620aa44718dcf14121c8c3a586f30f26230441988f1202e23ca471c2ed011e055431b43b18cc2066c04d87510472371c29984df0be212440408e4d1b760ec46e787430e961bcc3c988c1106623a4471849311dd0ec626f85f10a9a10f434e8ad911ce49dc442885b0c260ec427d48b98c664242456c5fd266508e67f882388bcb44bc3958d3684a70b242f8866504a6184c1b8830325e222e4382457d8afa47e22b8c5fd24fe3eec57b434b8be24cba11cc19b013615c411c8751069642844f98b490d1a15f45b2802b115a08842f28b6096cb2d7c5b0c68d0bfa0a8498e926513c215b25a4c19b013615c411c82c90ea20d2c85084911446466401583150fd2084c145914526bd288e6a485f10cca2fac82682212c0527ce0cd809b0ae208e41648751069642842488b4913e646640158c49062a1fa414391451e725944aa48e7e93e70bb404d86331a8e2d7c5ad85fd277a075c4ed82a124fe122c4f08fbb249e2cbca8e93cd28ea4f0451189f315ea49ba5a4c19b013615c411c8751214208ec6a48b5d16b20a2c0268395872a022a11dc02b18923274b0c4239a142066c04d834b0ea215c4047823b0b52077cab58c5d18b234b411c802b2ca231a25a2c2931f55037601680dc8a1312442844b41854a501a59ec061231d2cae14294c28b771ab42dd46ed80821bb2593c14d21291806b098600960300bcb574a6b891e51aa1ced64b0739160635b8580913f29ac44f4aff88d2320257bc2a128fd2bae176934a95d3122486f4a9f8cf63df252ec6ab14b9295e0ed923685ab0d4416a4a51828632ca10fcac7043d1bb6b1291a68adb15b47d9458f828e4a622c0c6ad217d0c362488a9e8477124411d8d2d1e3a00ac7fd8e690276594451a87db04423e244ef82bf29a6276c06294b11e3d08ee0ef8ffb0476351c64c8c9d14a239fa11dc6330b0255647fd803f27f6152411d829503ae122455a9177061a534a11dc50120c61bb486d8221048e08ec1868a57146a3b746618391147d160614a8ffb27f615246a493c12b9228246a6853f0e461bcc58d952b142d15c63a8812915d62b142c7846f158e1524a318b9b19a6372c8cc8ae90fd21664814846308be44bc01184bd1b7622cc14e85710d821604b2f458f958a0bb43198dc9173e2e6c669890b1892466413f800900521fc47fd8d7f09ca163c6e581d70bfa4834245924f004e286c9084aeb8ea204a4575956b1b5d2bae6d781d7052a4fec2a48dc91b96) (ReplayFast.packedGroup 6 0x2b1c97a845301e6128436c859c8f9f2b1ca3d8f06859f0a5c05b92a127860e6c0a78397091213bc1678c5727be09ec1b392b6852b01a40b1890705291c6603094650529180604585cd9f064b72217d5e904810a5614a806902c610bc2e681410e32351c34d8d1f005e4b343f088611a9248b438e915f1a8a2d7c30047198a820504187871908ea472c5b980412c6e11442b784af25a65a6c93f8d508e330c3c14c8b6f1aae00bc2fe86952b5648b4b36871d150e353a2fcd47b0915173603481630a8217342fc91f5005e15040a087cf0e323d723e7c6951eb91c6691694d70c0b56ac8ff922c8bf347d414c45cd8282323ca2195ef095e1b6414c9689005e4b343f08861257213e2217c29500d2058c2f8842f0b9a1a6c2fc8d1f25c22c043ed8d4d24ae25cc6a245f980d2058c2f891c10a820a5421785cd0d360c3c23a85f925c20a4458087db0fc2495c430804108a212bc82995ed09ba181495082cd0929181667f95ad1a0d17e623a8b4b008258dc228856f095e4b4cb4d927f1a41173603485f1052a058c14c92e116021f6c6a38d5b24ae1a746a78547288110be8fa806902c617c48e0829925c20a4458087e30fb6223492b842f1ec23d5434e8547294510beaf48609006e323c23b90e50abe01443088e911d0e197cacc4295885e0a5403481630bfa1a54933848b245a137438e8d1f005e05042a0939a885f0a542d48633061e11a48128041273a114c25a831d15fe130c1b191e4863b01042298ac70bf10b2e1589544852b16a4034816300a6124431982cb052a00cc02a847125ea48ec2e580f7063a3a04510854102be13945df431d8be2226c8e08e5e859716a4319804108d240949ce8453096a46c42a98555161a130c2458515092d0a5668f889b1a91058e034808500a6026c094816305963b1414a868f1d8d0a5602981630596026c03482951d8a02140948c1f1836077cab38b451d6d0b2e0348085013604a40b18053059616a41768ba118420a6a165c2950b5201a40238061010a026c094803f02c6014c2488ec70be219840eb82cb0442091c82d8a3501c61f443e78131228a3e2483389df05260afc75b917706824e143028ff501ad0b2e01f94d322e63adc2af8293257d0906124824124d10a6ea328695007e075c9328719085e038a14ac16300d2021404d812900a65194687416380d2021404d812924620bb45d082ca814311a4afd927f29ce44e2034d40b02c60a6c5cd80690b9a2e7c24880fd0a821a4c6bf831d1b42011c8ea80a10fd640b4035822105291f6627784f1279a4b5218ec0690b9a0a6c0b1802d092203f42a086931afe4a5c9238dc685370a6c15981628537058c3158163092201a42e68041239e1a5407e85410d260c3c2fe829b2b56295c3ec802d008e018418e82bf0fce494a3eccb8f251235e22e6d40b0b9a014c6c84719807e1a542fe95ab277a276c932922d059e122c2c3857519ee280cae745cd82c60acc0b1809b0c5602f20b1d40b02c5091639581430a8200b492987d120fa0a3c12284fe8833075c55a85cc82c701a4029849102c610644418d9717522e9c2a086931b9636149ee80c7028648f40b38dd302ba13b4256943f091611a438c8767a30e44e220cc16300d2124420c8b9b0ece03f42a08693173e35fc3ec824b05291f6603487670832124407e85410d2635fc5cf80531736058c0308dc90cc2190c01f81d7052a091c071476780a610646c84751a7ba52ec1b38355021d10660b1923106370c3c165c0430c6611a49ce95fb2c1640920b1c09b00d2124409480fd0a821a4c18d81631752372c5d38d85008211d405b845308a215bcb2a91d125a6031c0a1816702ba3b020b3d25d2069058e04d85f106361244034812901fa1504349804700c21d446d08b9d173235fc646802d016e3e2492b92532b8e058c05081671b8e1f443ea815d059613b4834907d21024a840989159083236ea3a8c46f158e1a6c2488069013604a407e85410d260104187939d092a114c25a84b70ade1b043a8876723a200b4235927c8ea30104229855f013604a407e85410ea200b492992970fa240a4147956d05991d466cf81430e561d423b3cb8f23a235e23a8c70d1422475c4ee431b892201a404d812901fa1504349863306361a646e5459da1b22fda18dc49100d2026c09480fd0a821a4c02380610c66167434c8da11afe32347c4831b01411a6607e804108d24e748128453095e12d425d91b109b2154c2aa8859161a1f645fb9253005a35e22cec069008e1a646d08dc91c1a39342ce4699892201a404d812901fa15043498633008211a49ce902508a612bc25a84bb236213642a9855510aa2c3483e8bf72bda35f2349c13724f11066af6828f20e2106425984b10ac63e72321c90311fe124c4804295807e0a540eb90ab0b965044aaa42418d3611ecacb8240859b5ac406141f9829e2d02034c069055607e491882cc83f301a415581f9059b334c5cd8b9f0483092401f829503ae534c166941121fe3e8211dc2ad1dd107e603482ab1e8e2ccc1878633052a075cafd83b30b9a13b455a4069a81601a4af791f519a501a6a05806919a6502c6d0809b025215049338033281637245cf8b9b0c66372c02a95bf280242449be8219098209042e581f91afe08ec6dd40698136502c094806928162ccc1878633087a)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x323ca21847703ee3fbc03d441980d211b42a0802900d2124469985f12bd633e409b815f20ee216c99a40bd817a01a40f280290c6610645c98daf199e1ffc84e4419817a01a4319809b03fe01a424884191dbe00bc96687db0bfa3e247c388b11cd2142c7dd8f1a8a171f8484087db109e05042a0816923925a6a20cc0690c6601048e78419094b11dc0f2909d158e1ffa20cc06903ca00a424886331a3600bc96687db1f123e1c45884a119f109168b38115a4fe427205ec54100d207940148491017a36d45c98daf199e17c46479443095e12d413a8d7b022a13b4ac8411580d200a44728cce817b01a40f280290c6602f408a824514ba10646998c6b1cde323ca2191c10aee12d42f786c124f6427220cca5d246207942f891c119f22fec7368c8f288619842bb84b5209a393a08ac069005202f405b8115115234b208ac1410a8201a40f2802914ba04546998c6b191e510c2bb84af096a1b04b4d927f1e4d045691885f1022a323c6988661146e413406241158abe2e5c53840bd805201a405e8419022a091220cc47708ea34cc68d889b1a6102f60148069017a1064122cf1f048a39a220cc1e50082114c22884af096a5a6c20c927f094a34cc63591672d2912960f285f123822fec72e9167113639b220ccf271cd609162f891c0817b15040348029017a04560f28d2d18be3c7c76f85f111364b8478e87db24ae11cc78d40bd82820794020845308a2157c36c84af096a5a6c05e84ed16264a8463580c9972e031205ec55f03ca3b847938c6311362e5c31e8f24805303240348633013607fc029802900d202f4b1740c980a600a403480bd1d5646643f49029022a36440308ec72bb244bca0f8eb6817b02f412280c900522a8c7f580530c6630446068166848b091491880c923321fa481487f1017a00a402984191892242ca528009094a55bc0334419aa3644bc7694245819246643f49029017a00a40298aa31d4644bc7108e9a819302f4014806900a6032460a81e50c66059e01e91cf106211a49ce902525ea12d407990b309850326029806900523ac40648e99017a18cca52941f246230540f2829f083257ea064c05300d200a405e803d019217c460a81e5008e38840628a4b0e561854444888b205a21847e68eaf08ea58dc228856f095e4b4c96d927f1d5903262af85652c6e3aba05ec029022a01a4319809b017a48c4234944b2bf6125c90796b88053124401480c902ce46643f69081048a156415c80fd2c9e49142854559848a059c8cc87ed210203f490b80c90052491415d8eea848b15640b391990fde208416480c9005203f4248964f283e5294122455982ce03f490b80c90052124477c88a12c9e47ca0b3c167019300a407e811500d203246d791990fd61fb4816908100d6491411094d31b75142e15d94151ce9091673a96851d01059e01480fd00d212442a086931cd205440628143247a059cb478f1a805303f412280291c4a142caed92171fd60a62285c2450052389403080690c66026c1028245005203f4248964f0a8238940238069057603140a1923d02ce05748fb86451f9a1f54840915924421a440f284290bfa3f1c5fd966d1cd500a612280fd022a1564aed9199242e1fac3f6902d2102494c9228029239e0a645d2850b1b7d1566122811500c201a4319809b0ab200a401691cf040a36722acc0fd09220454b2780691af6091494b92471b6109162ce82452462166c8cc80fd0fda4204aed84912c9e4914a0f85588b3703f4248964f0a8201840348053283e03140a1923d02ce05742cd95ca8c8b39b49688f248b3748c4842814d1cda198432193a31fe6032c84942458b3a00f407e82452bb6466490b87e90fd61fb414c9029205a4204b1b806b0abe49142cd8f992375091607e80690922593c8db854101fa01a42488143247a059c0ae91f7048a572a2cec0fd022a018403480530a82167491886452bb6376433288a10c8636fc9d18ff329a519162ce923101fa124408a964f0a8201a40f28db5172635ec6d986610c8611a405b8043227211448eb857722c5167603080690136014c07e86330b3a0b24aed9217053211d447f896d26fe4e8c175459d822a01a407e84912c9e575c03080531b3a00b494b8db10b3a097c4c3932c8b3b13b423a95ad254249ca2acd4a51ced045603480530922241c2ac81151d551566042809b02520184034863324620814042809b025248c4021802b00d2014c6118c4903ca305475894b1018a534c9c288b30ab2461a18dc42310650a5634b9598848f191424c41638d2e153c2a0899c822b0b2419c831480d301a40b18719052a1674123831b1a921a541568b5f16b612449de89db0bfa0e2c15f811519fa1f64245431b863601a40b18719052a167412385f10cc247048268cfd146e34e218dc719052a1674123831b1a8e1a3c6a4431b8136014c03481630e320a542ce82470be2351c12581410a82470467e803f0fce45cc4608d38848f220c2d4831b0529038e45981d700860c3ca6993851e86091c2bb802101c64b4c082488388d2220a460c55f172d220e14a859d0e3201a40b1920f246244e45b78d570abe05042a085f1172e470469e93dd1a01216623484bd0ecd20ce07e854123a516762ce81628fcf0a5c1cb92a1029e1224957827b003e0b3a2cec90700d112862349025273a) (ReplayFast.packedGroup 6 0x19c27280691d8e3a7424191431d8901a6040806908d904a61648491167e2d0c68a8d0f0cca38846868ef1225e1cac4428f8910a20d2c2cc812900ce4c44272846917e104a67108039029a02dc7a7921f1f7a4b4c02291691fcd0206026809b025201a431981ff00a6013420c809b025200a40408067061a332c6c88b8b1712323ca21857712de2392186c4e5059218cc19c813b011621343ed830d185630b47638ecf2462094e93f808990b24092040c053009a106404d812903ae00fc01480b7146e172c02280811152332a040c49101020ce47de87e90fde451481488211132022c04481452b86002412985f1230110660268053083200a40348d0b08da3aaa20cc053009a01a404d81291d56014c034804d0c6600a46858c1503ca323ca2192310aee4b4c93f95fa84330a94b1285fd280211c402a95bf08ca3f2c253856d0432513c597917a87630534578437589da442493843198a8e110a13ac65f211d08060a680b709da3d3404c416386ea52d205ec6bd236101360268163085202f4100827505760b2401480530a82141ca338d3919fa106c9f442758c66084c13a93f5191e11dcb454275805201a431982458bf600e44188469273a40942c4857327322b3412f96ad00762dac3598a60842711a48128ac70d7e059a100d4270099058e02680690c66026c0ff80bd009a058c2a082c90c6608040198213048a500423895bf0bfa086422e8fbb273209d2122c541009a02f41228319028200cc164863308e2015497a85cb27320ec472f8a2d1df90ec624882832d523e2c73f43199eaa5aa477a4213840202f402681630a82014c1094245828215040b491892d3609143f690810989084e23d82c92b7e2b1c25d8213173609146e3939908e609d66e78d7f08464482122c49102d246d48c44213ab7e12eca31805508f600cc1648dc504261b8c2a7868b0609084e0a0841b050e44ac94787e30fc220848409348840302f402681630052334c68f94271129058e3198041239e11a49ce902528964bd45638453096a03cc01d90b323c1013605e8029092201340b182011a922bc4098814d02b23a04063815f09ca15047fc420182c6013405e80290a822284100941f18fe34e2100c8a10cca0b241008af1029a056473a8eeb02be1394890831920ae45e479c869711a1080601c93b31a71058e02680bd059200a40b1941f0ab2080406385410836050c9f49228840315644509231283e00e4014863316a620c49ce90252bc657ea0b1c04d017a0b24014854102c608049fa8af108ee09fc0ac91d72bce031c03d80450836088495a8fbc840300a42a0816300720b243198b71040212847108d032a22031a100cb7316e200e423a96370ade48fc9698e2124fe031c60b8d5082c719940b193f515e2323ca21847704fe04c42af84af2bce42d402287e91f79058e45085f10922058c7108d1d063234f20b1c03908ea58dc91f857f0ade12bc25a82751c422d4c5ab8cfb0d8205342dd404d817a013401480690c66058c1d882011b961994109940108e2015497a8599296a206a109c8a10e4a36ea100c069005202f40268163076200fc2a086330402075c12282c90426031c947841b0fb644847c48e811f7a01142e54201851608021d8c8ef19a5058e05e804d005201a40b183b10832372c77c96a91eb91066a4a82011b420c646e443b180d200a405e804d02c612441d88ca31b96329c77c92410fb6142c7c48f871eae22c4ae043b188f6525410083b1110a55e47a28dce87632e6c5cf84911f123e1c42885091162371c2398d7e84030b24248928f0fc62264a01834a82c7334c68f802f184d01360208163246229740268477191e157c2bb9443095e12d4100863303ae091614e95a9280108062a082c90402031c20d8c1702864484122866922562e9c3e78d84848b32e47b48cb7275508062a084910c6617c44508a8f04ea35f45ca84a0809b058c918802900d2014c02680b9808228dc14e94d3270a22cc9f38e55151a15dc8c3903925a602e4082404d8592013466c8d57018e0504334841b225501364508cd116a22d54145804d251d058e0b1969502c61504034805304020ec4647856f288612d425b84af0a82014c319809b06ce10645d38ba904891066b4d841902be08fc94092928833300c60294cb1d110d9e05b814f072e4abc49b836706c2315a1d8c2010592026c15e80c70836305c8908c8f0ade510c25a84b708ee58843e78e89180a11aa100cc8f0ade510c25a84b7095e157c23b84910be2228413a8201191e157c5479443096a0ec46bc8b85170e0a148b38f9924fe22146c088510a110ec6647856f288612d425b84770136053c95787ce84032a3c6be8b950f9d058e01481630402336469296a91aad0806034802902c608042f883b108322a3c35091c10aca340220cc029166210f21d8c04100a618cc0a78ad30941080612f8aeb057a24f492488a127dd058e03480530a820104014849108ea58dc228855f095e08040b183b119b2349468182831f150ec624885f1151e0ec20b1d2a109da058c24c420195d60af41008cd1151e031a100c41b1142305c4ad8d512b5a110a05ec02900d202f4100841928ce34b220cd46700d207940148633169e059a100c0bd005201a42488541083234b478f8af10be204c40a681591cd208040624559a7ea)) (q (ReplayFast.packedGroup 6 0x19b458a926f162d0456a028029022a01d46e6423d9b42111c6e4823d1b9d0456a1a820c80a3502c02880131b96004c66c80fd174e00a46ef85410fe636149288dd3247a050c08a80c680a3502c028423d8cda2c7a028c0510026334c07e8047005237342a0809b0fe635fc248914b1b92368411e87e71b75124601494331b99120e5768b2880f7010423a807a862f1cac39182cc822b045452e80410d1211a4a238ac7092a114c25a854f0aee2afc39884371e225302028c013061a466c0148cdb062e00a4187854101fa01440208bad273a409425784bb09b2215483e823f1b0e4f7434c405180822eb423a963708a212bc8e880511b0d0c5e020802919b603f42a083171b861cac2418541273a409425784bb0d71120e0a184752b5a11446f184af083e531218bc30f2816095e2a080291baa336c247923d2aea03f434981430976361c6e182438592409211ec5651f9a0a3c3e8405182be08fc09b96808027004c0288f1f0026014463581e5047a510c257969b1e4e49fc12195bf10b25a52121c0291e62510c257969b1e4e323c36c8c6b03ca15bc7e7423d802601444838d3280a700a404f8d5c80a3004c029805100ea00a47b98f63288611dc2a084af2d363db44ce854728123dd2028c01300a2452c009823d00260454028423d920e3522029c0130052014caf4823d229650d412b423dabde3d8a029c01300a60142074c9071a0501eeb1b96bf08a1014e34d8013048611bc7c88ca71a9200842a08141259e1f7c3f0902d210203a2028c029120e3572009c23d00f6014caf4805100ea317c0af854109ca04a4ac380f708e2015498280c5006601e478e8221002603d476f40138aca004a028c053047a01ec0288e6900eb1a249f14053847a01ec028805300ea027c696407580f6452c03d8051047a014ca19815f0266027c68f8d47005e0a44970854109ca1fd49cd92c70fc61f6c401807480a739a467e8053158108f603d823d006f0c3c18b9443096a11dc64780372b7e015456393d104aa12a47bd8078862f4c14b4a423d80f608f418b914b061e15042178b4f08d2512c9e88473892e1196342854e862f0454099854109ca10bc68d8317288d10be09980fd00564044a9740758e461ca44098074862f0a44a40423d80f6014411e830da2960452124c90719fd08f64838cf8822b11a4020845308a212d436c8689092a0c3c1218ac7236243442a9865515fe146c22f407b80a200a403d8e830052027c6a58541025203dc071c47100aa48ea03dc0e32886323c1878029096a08f4186813300f631bc08a918680f711dc124807b23ae2442186d4651ce108f60719443095e00a411e8e7115ba3b9c2a084e50aa108f6a2184af08ee323c01b95ef2d0e43942ab823d092e1264298812901ee56bc03d423d8052399414892b920a5038e07180291ce2027c69a40e3847a02140148317061a4b3c5bd80e2861b150404287db0fbe1f847c3902d10c20c34094959f047e03dc05784af02090c36014943b1a0908f6014830d047a2604107423d80520c343f088610fbe40b402080290a82050411e842f087b512411f442f8052341473288871d1d08f623a95ad08a212bc11f92911d2d083e0148d531d16027e07e85410251025e809808a80a3025c028820f087a10bc62f80332bd202dc2a08141146e03149ea9587251e11f426e84df0fc61f6c3f08f1b107e3e248408a5101de151c3ab85290a5a03c40ae8189034e027c11e80f7008a11c403c442f885e10f6af48454841f014404b95e9041e10f476f854102824c142238f1d0aca2e5c062814f123110f604d87e704ae5774344907b251e1f6c01984712b7e4df402a944d093a08842e5851b039a446c7c08ef484af1a2423d82571f4e17a455d9262841f510c25b84af191e157c23b9435006602dc04d854102822e5cb4d80c5029e0ca421e90e52d0e083c38085531f7624c4792443d896e15bc1b34051812e57a40148051087a0904790443da462281a028c097005201447908efb0a8205048fa8f5f088e159448c8b97029e3cf2028d5e90052323ca21855f095e014477382910a8205045cb905323fa0312028c477191e00ccaf7805121c9025e04b843d08ca11cc4838d2c88e7079422a4465887a025c2328d2d18964c4a232d45f03ca0ff221ec029012e241c69a4097812e452c21e445d8282114424a84af2d364a44af682cc88ab297423494470b022b1c25a8abe887b00a421e89071a9510f63a88317805215040a089071a820a4c5cb928f0abe1f8457e8861235907be2ff92d2812f0c5c0f786890a82050420c8447120e351c68f92c705224b845cb94d50fb61f8469c872310c2053c6a68a1f142a182c04b4419861e0ff60208469288e2b1c22984b7096a4984b488afe862f50cc0f740e99f22011400d91b90b3e03f40158063034e0884b0a85eb07fa03a478a8c3a84870c3c12141ef805207bc4838d4b16ee010425041ef80520c343ed87e110c211bc01485410282241ca268d4b16ee511c16484af03dd0c3697092cf1a4d0b262378ac708a907be94895ed01860c14ad68f3c8253057c3fa88032a5d02067e8928e80eb05047c3802f02be4ec418b81a9109207ba034c72d228e221a029c0fd2c3900a604080391f5a00a2026caf10072450c03a402981021064026802900a604a4578814d212e) (q (ReplayFast.packedGroup 6 0x1e8449682f712690c5e38b83c307920ef449d8929127224b472b962d25f5065e14e90af1e6a0e4409b957a80a3053c05b803700260bb404d805125420e5c24493df032e430c13e8367003e48ca0cbc40f1d520d8c1754163816e053c19492af072e0d9c9ef86af03ba430c207816280a3566c04d805126fe053ca0b81c480a30144acd90012b7d0146acd814f0136065c277805081971474adf40bb9bbe04cc749409f82be05a4745403780260bb404d809f006e032c19882ed0886151c3ab86851d6a1004853843f06a20ddc1c187b9017649fc2cb40bb85da41fca288aeb057a02ea065c013013e0c5c01b911d07a2494493f874322f203f40308fed11fa032c9bf9117074a031c06185450ce244ea18bc037013e004c176809b24a20c5c198c443163a1a143ab85472cf614bc2968459232d0c5e2548037013e1404009833122f21d0c4ca8541131e16ec733868113220c5c3388727018d0c5e18b8d5e8b7743d42cec66f0ce6357a254c03709434c6ca0095bf27c61454323848a87a300dc04f8013066245e41e843318d0a151c19843d1a4a204560ad9123121d03a63409637267e459a01bc09f07a200dc14f80bc806f00dc0748f570026027c1e8829f216e0184176825f088e4a3488d894a81d30f4401c803701fa018404f80130a7605a4a0d923d0fd61fb4098902d21022b4c0d5841b22920454a2383ff01d211544fc4115822a3ce21e8c46d0026027c1e88305083600dc4198dc687a300dc00980fd013e14ec0b4941b0fd21fb48a290810356106c063902308da36ea01bc3d1095200dc05ed44710620ffc05e80e8806f12a41e8809f00260bb457582bd006e1284a2f8d2104be353c115893c806f00dc254c2431a8a090c6a48243013e004c9928d3889430bb404d8169124a444c4ad841b0a0e33421e8c46d07a206246a4443d82d2513440093e487a311b404f83d1053f0a7c0eb908520f2053455a43d1813e004c0c483d1087a4a3c4c08d44887b33549928cd087a30bb49ea828919a1079e947898106090626a5b95be813f508c04f40e9ab0612a204fc0130a82062404f81e7028211b488e83d124a203a40af842f0fea16ec6af43d18282150414596710116566c3f08861120e10f468341e780260bb40c4809f28be1504236911d2d5a0f4466c8dd91bc203f411a86f30ce6079c4d143d180260bb40c4809f08da4474a2f925107a2011c2ce842309424564401880920fa21bcaf8891f29ed128607e81370f0602e42508d788b3b03f42a087f31b110f466648cdd02be14220f3c64327463fcca0c894e813f004c0c481e707a2027cacd854101d210bc6a4409fab3642dcb38828b0a82167404f8d471a9a19bc342854713690f460f3814103120f446a4923d1ead0f460f381410312004c145808b13020f4473e8541085e35121e8c1e700260504145808b130215040a789170a9e1a1448d866f216e3d521e0c9071a89079e00981891b9617a431e860303ce1a04237859f152e12720f3c0130312372c2f4863d0c061504305899d0a8e373c21187230ce226344d289a107a20f041ea900d12f63ff44ae899f03ce3682305c0130312372c2f4863d0c06150488e8dcf08461c8c305849324fe263c4dc873d07a20f041eb83d50daa55a413d460b8ce226444e48487136a1ec437987830c1518f604d854103224674499854f0d0a24d43378dc908de24ba2f4cdcb216e17a2305c9170b96151c33786711bb917a61768dc9146e097c2238da10aca58f22e5c9170926246a2ddc803294106260c480128a1304dcaf8900f2941062602a8471120a0bb401993051f462b1caf480f481db11c44828ac72b7e02dc0a792af065214240768369031241a22ced31319f9166e291848a81db00cca0095bf0dd6169407684c306d213bc7a4458181fa1fca2bfd07d0e5649ac73940b9960602e2103c66f165507664ad895f1f72259a037c0b700824a6c1a094bb0aee076403782068ab34e1c80790b88aa3057c4998131082a0f4c3db93e9124a0bc449a452987be0f6449c8e571251142e49a892305fa24b2284c0330206537491994928a0f260494744738a8a44ea236d44b08d211ca232c41b2a01060e1459312822b11bc4f3846f114d014612a95be802701440148013030611b4790811504874c6c23293e2822b4c1478e8f1f27ea2bc488e80ef27261c8c0ac81150e86488476f84470aca2b820f7d0492521060e009854100a2060c69680fd03de3c6c247923d0d26050ca8b41ef80523c846968f1f022a3b7c0f78f1d088e097ca9141ef80523c843408cb128b9060e2a081e50052060c7988d3301fa07bc793848f0d2639bcac18455095107be69980fd00523cc4635803d0a82079493f87f31cde02dc7dd814d25a207bc37f41838a82079401481830a0e34d479480fd091e48f4aba8693028612ec73882430189141e0c182010a0e507c062850b01fa1422285c72b028634bc8af84692d811426a0f80c50286150491e87f3294a39aa283c1e5095300f44188469158e4e744b586d92362434c35d8553029a087c12a8640894319b4641420183ca560a0c1c03d0a8200a40c18d3501fa1fcc1008e7083074474a119221088641048aa4115a83e060a009c051002636d46d780291b6e1504a2f8db3022a1a14a25411581de5ab4336941c80a3014400981148923) (ReplayFast.packedGroup 6 0x11b485b818f013600040c8803701c6448c0ad8908831f004cb37854f0002004c33d85f70e72063cb3f41978cf617dcb128fc2831f18a415b92c482d300a474141298da6154c2c94103a2b6122a071c15f02d209248ce40cd863e0c8c16d95c480a311bcabe4001802610a400992470002014400980412d9211a4a238ac7204a114c25a86bf0eb9032e0148bab04ad0146000801300a2491c051c02901323d649fc8d4a813300a46e640518026491c0284053a7323d9a028c001002600a402880531eb2141c93382871e41014e01485411baa499c238843d1b6d0146000801300523cf46548471140e2b1c34681f8800300042148012800300044de80128003014400985f70916137492a800100a6004c92a85f7091613740288001028615041d184ef0cf6026405b803324ce3c6c20d8287271e022c25787e1210221840d684fb01ee1c7406c862d0c52497c1a98bf72b7d02660098dc70003050c91e80011386334a000c1690a825a6c4c08099259a200400084c5154d0266247867b1f12213c0518513057e1d249554051802610a400989bd0026495401b805100a70f046e34051806e004c92a80512cde2af42a74051891e36ec6298d38806f270c009c029002600dc02880530132032c066854101c63a4c2c08d5c81c7050c2a0802905121564682924502063a0a066c037009a014a065c0291cf2150402685811a8102660298039029a02641ba80530072053404c80cd0026038c20d80370052026c2a08b2709ba04a46ae80cb1ed904a6014932520e2354c432880b2489040e2bf880281c7014c0288037005203346a08f3d01c60c142768fbb029a49c41378d4281c700a479e8c89191648f4aba8131097602dc812921f00f503361d8805380a200dc00982ed00a6038c066955d2246056c08185410a0e106c48b820f06320452071c01300a6014401b8029019a040c20d80e310663572071c013006e014402980cd0206106c0148ad12aba022c3f0908102521504568808b0fc242043f1883f295605740714129805215040d694ab01fa05a46a941038052241c6a040cd80260bb40298051006e00a46ef8cdb1b86150439580fd248a106c144814303b253146e68803057a12bc739855f15f9032e07e853b02d2506c92d81aa80a7014401b80130052032c066955d00a6040c749854102be1fd440190b88207004c014803700a2032c066955d00a6448c04587e12102150401490b9172e157c6478e8280a739e4272905300a63cf2066c0291bbe361c6e185410ab1032e028803700260bb401480cd019613b401980b7020655745688129198232fc0638541251e106c3f187e1107e420452890cf1eea05742a3943f0a560e2ca64839f07720edc38e833501b20154a5a81db03ae09b40ee8f09075a2b34aef8f3f04b248e2094c02902065574019808b0fc61f84446883f21022184094841b031e05742a081a8831f50fc1c581838e560ee2094c0290a823cf4647847708ba3eec2af865f1029040e6ef8dc30a821cac14481430252040c27f41298286106c4318865107e202c1dc95b527c9038e39594f12189032e0288037002600a4065955d15a2079c07185071ed9038e014854101161f848408861219e05a4af684af28863d62066c051006e004c01480f70a82038c0668ddf018e570caae8f9f251d033605b854101ee04a4aae8ad1251e025c3f0815d210241a40d680cd0836510c79e41298a82370c0a18465020712bca218dcc81c7014401b80130052038c065c0cb1bbd038e2a08051006e004c014955d251e141c3f083052102106c56881ac8197370c9928dd480a3508c028409d8a8204a4247969b09924cea029c4af2885014604e803700a200a405d801301c61504065810300a610bc272828b20a651246a541038a8200a47498d052ce203f491e8e971202151c74540cb8a8200a46ef8d8719b6057c07e923d0a12032c48040e3813a038a065cdd50a8e378a05dc1370282361a04ec09d00a200dc009809b01964dfc98785410052040c05d8e931b0e060c6824103832e063a065c09d00a200dc0098029020609c4066944301963a0c2a080bb82be04c428080f705da24cc1778547082a0efc1e987b11cb64fa4495892512720fb42038707075602ec49d42ef926624b42a384231bc604a474b40cb813a040c065427180a200dc00980290196065c2a0818e832f057c09b8908831f3a4c6c381412ce2245c2a38e96819701441d180130052026c0c783ed0826101420585410a02065c21180cb1649065e4c189970e12463205dc8bf0ea5027602883a3006e004c17680290136064404f8541013a4dfc9d1893305d6153c493876b058a0bdc49d874f12560c5c49282ef05e224b44fa8934813b00a401b854100a2027c07b80bb026203340d39443013a00a401b854100a2027c04d8191002624cc0cb854e813b20047c48803228a028c04e848f00023a2cb288dd4832f00a40cb892505de24b42a88e82832f0f4c1e383df125a24ac49c852926ce0fba060c141012d02ee0858103005200dc2a08051013e026c0c8801305da242449985ab0176153c0cb80c1072209a41388f33124a38b4142876081831dac085810300660e8c495874f127647a484387a501820f920cbc09b0322027c3b580bb0746249c16281970ec20a14492831712561d3c49d82f78f4a)))) (q (q (ReplayFast.packedGroup 6 0x926000854d1a9a1c8c3798248841f05a4344820f0935095e39186f3092108f62998d44841f000434485310a9a083c6a38f5d1eaa3d84023802b09be1c8c8609587273639fc79c8131016e10d41cd889f07421d942db420f80021534298820f1a923d5c7b280470056137c8608aa91ea5083e34480010a9a14c410786f30cda1c8c124420f80020bb40478caf1eb6353426f80692b0e3bf406680c280a3000402885492d3e000411e805102d2083c29f8dcf0a9240c2107ccd31b5e372411a8dcb0cde15245cf8b9b041e09ba122ca791fc22c52107c5490d0a1d5c5778a790cb63954216930280a308f40b48051041e0912028cdcb047a05a43018b9f1736000412b803f1f1e09c4340846f114a167c01b8051249a017440b8745144909c66e5823d1b5e371c29981690002180c12b8dc90cde26d4342826f9b9e09b639186f3137249bc4db42579b5e15346e786710e4600fc7c7825704b31a0402842578a9a373c6698daf1b9208d43798249092640ca124c54d090d09166698daf1b9208d46e58e0d088e090e12f894a847b0004a1986891b96452c851823c819b10d41548b090199084e01f8147016e3e3c44f858f165248d43a181b50725083e23781a903b24932106c6f3136d07e638e872b2309079e344955883b71524b4f41d98d5246f20d4c46f120a167c340922f1f4a178a0c8c6730b8105a6850800082cf1c8c863415f828a1d1a050c7230a7e2e8a01bc03f1612075c14e9413159100060148001006e30c461780a102d2057c0b38d9882bf05a40508001005200dc0af8d17008e0644759833920ce1f7c81696c9272e3b520c8c001006e00a40af8d1702d202846178c3101361a5402096c91daa08ec7528c7115a204ec167806682bf0004014803702d202846178c31191e510c56d84790abe15cc2578ea51daa58047598339045649047c087db0bfa00347c4966d1da24dbc53586ed1d7d028601b8001005206a46cc8ec91db2028476a815f1a2e11d47108ebf247e12bc0238c2f186211ac0c88ed10fd241f496d41a9800200dc014815f1a2e011c0508ed51d9248c47528ed90e5a1f6c7c48191985e30c403d86b50d4a1adc23a846b0f9e29ac768415f8052000401b80a11daa057c8a18d9882bf000401480371db2028476a8ec924623a94af78eb3050a510c2578c8f0abe30bc618802f275a1f8c3ed888d237e3b6cad68ed126de56ec75f91d100cd02860008029006e3b64050816902be345c02381911d66388475f8197212e3a920cbc66f0aca46947cd950c832302848cd816882bf057c0b4c001005200dc76440a1800200a401b8ed91d9200a400080371b32057c68b8037000200a40348ea50b5230bc61880a082bf00dc106409da5a6511a01bc09d137a00da09ad44926dd02f69938b04814700ac811823529f5027601b800108d2057c04e8831247e515c301907901c63abc06580bd1c4246c4b3d86a708863aec76b92f7083a265204ec15f014600dc000860320f204d40718d131b2a0a64769872d0fc22184236911d24a2027476b415f806e11a490c813520f216a4234846d092e1454230845f0036154c8d8939c826b11a45638043227215dc9ce858b08da512c01d8fce813b432403340378002180c83c803701c63b1201bc0010146343c01b809d01963a7401688911d5608a433d8fc7054e4bac3699079183a308430185a904be04a44eb95cd0caa0afca898ec30cf21484b298a9913c9027601b80010146343c0238d91026a3aac04e833924123a7209ac0370cf6452cad5922d1fa6167c09440e38d02167c237845f0caa2c348f84037800200dc85b8ec4806f000476380a31a1e16a401b8d9111223aac11a80cb088e097ca8f40378002028c687804700d23a748a580371d55027604d90790c0619ec99e80010542075c81796210fb244dc38e8067157a0272065d41f053d028e2508242813b13940008d910276343c765802b1419014e3ec91fe806f408c11a92068027155cb0840018052004c000803700a6028c04e82bb2d920acc06580e30a82160415996c90489038e6828e8f1cf2423473840cbad92084a04ec001006e028c0098053013a02ee187809f88d20c7204ec0290176027c065820f247a34143fa88690139028e029804100263eb402980130b0a00dc00080290176323c23b8adb288612bc25a80a3213a4e64071815f026a12943fa84e51006414ca5082831e1904d60148bad17561ffa071cc071812217a051c0532c02004a029c0370002014c0b480291a9603f42a087f280a7004ca3380a30026000401b802924ce02ec7418dcd1e42057c3fa880308e2528402940a38146004c000803728160aec014809f1d063c847ac81351e79028e0718037014600dc0c7c0332121038ea138012806f004cb378013137a038c00985470a6200dc33d85f70002026c0c782bb2816122c93f96530662145432a859f1f8e2a6433d92ab057e488445592eb1a460ae48a080ef2b9a164494691211a0d063e07180130a8e19ec2fb818f09d6145428b86550b3e168c54c81a90c52065c0718547000206420cbc73b032d06468e681908353004c07185470bee19ec0c785170caa167c54c85a30a2a13ac274933d00023e345c6845b032206a439d81290d8200fc82341a98cf60a94975419182b6448c489418f9f92004a071c0132cca) (ReplayFast.packedGroup 6 0x1f0497540eb8a9a19ec2fb933d0202070454a80eb23c6573464281f5843a19542d1827081d719ec2fb8a95267a00fc2c39649182607f40fa92eb00a603aa080c54d020204240da82a70566401c8778244856719ec2fb933d119619542d185930d560b7a153c54d28e600fcb24867b0bee4cf4084810105be232a14fc54d0cf617dc850829f03820a9c7df862905621414a1580d6854f15340668c852a1e27b48f1429f85da023c33d85f7267a040408482d70cae0c7c19085a5055a4c8a066c2ed011e153433d85f7267a232c10e865505b63dfc2d1827113d21b64ae686c113da03347cb4271a546394406b42578e1a0a943a04245a8f23f2210fc2a11f7d004e0008ff10025057e2b28f38806f197ca864013806e004c7768000825b2c6c50b8ef71565047600d80211cf64962028c6a92ae5004e01b945f00a2004c08e8dd3008e00dc0008f6900c211a4b3a96b51e4e3dbcb5682350de619cc82d8a650fae097c3e490cd2271047601b945f006e01440238013000211a4b5a96ad023a00ac0968cb721823a3422a83fc825b00ac00084692d6a5ab4023812d21824ffc74a412d883200ac021939d095e057c19f411d9bb24ffc6f04051802600dc00080511aa211dc851945f1ede50247b44051806e517c00980370002014400090a116e20104a2384af023a1154440411d9a064f04add812c80a3428466c4013806e0914000803700a2428408e8013043e0a2c23496b504ae408c05187e30fc23dac44688610a7e1c8c8df91a90abe121496f90e284af0a2c6a78d550a7e095c69082712481095e3918b6308d244e42af94d508aa4f0210fc001214234bc792806908d23b84b5a899327fe03ba009c001006e428408e825709be14cc009828b2b0e087c023802b2046028c86087db1f1250e40ae826f0186541c748421f89be561c145826f043d09c67c1823884df11a4020944708a6157c2578852843f11a45be80c320f20104a2384b5096e055422984af271e4f041cb821f0a464f7a009c53309be00dc12b96ad08d22b1c08e80510002023c077826f008e00ac8608aa9018a4ffc736839b0082511c25a84b7013a114c009821e84df095c02880ef0002023c01b90a1023a511c2578aaf10b62194add87e519f24b8422a8d1a838b1bcc0e24257806e0004124c4692d69047601b945f023909162cf8afe83cf264c0f341db83b62c1208ec051023a36c46e88037000211a485096b519aa375c02391250e4609141248da2848b08e47cd91a483cf503c124411d806e01440008469158e5ad48508245008e079c08e88db0e46137c24784690a66010c89c939d0abe12bc42984f704fe216c7c48d3e823b0004b5a853300522ebc6ee823520f204746c484ef09e21d9c90941e79b6603bc59186f30492097c0f38a6724de2992124c99322722c142c58aec848b14cc26f8cd7199e337433787230de6512427b8863111a21bc3cb841d20f2334411c8ccd008649b4459823da2ae4e7211cc2852a6907e612f894883cf08d44c3411d89be123c9b8816d0fd21fb49ad907d10d600149c385130e9e04720edca4f20310716b5689c680a359d401bc00100a207142a4824903ce076c78f8d4903f23d9429f8239047a1f7c8168f650a7e011c6538ca30002469477c803708de1d0c1d48af2847b00ac78f90672ca24d54aae42399eca3c7c08f8f5d1e0a1bcc11a824483f3047c2a490551d0204ec24a8a35046a11bc7ae41db80a209240f381c50002076c3428681047a1a146968d4d05160e543f187e1111a21848d490c90bde3eec67e41db838a076c028824903ce00040e2854903f208e411ec2570fc221841378001014608f2137c00101de4324634425794c6552413641f980a209240f38001038a152412b800120aa011c13687df205a416c11081f92682312a0fcc00120aa09b43f088610fbe40b4893826f1cd207e489a426f8056011c0009055224e028c73f913500ca1c7456a8f3884db00acb2890231cd1095e3ab800120aa46ac6a38d2d16b64f0467e828b0cde022c27287e30fc220844308603263e087432a87d3057e0b8c2d1871d20a20c0c180858d09fa347c20a8221095e152c3688f7f26f1076e0ed80008473351c11c8d4c84930714562800083cf00040f381c4847b3d8486493a4847314fc12b420f886a54f20a5c14b206d01f629c807c838b014485b8169041e07146a38f5d1eaa3c74023802b09be14cc81190c12b0e1f7c73f8f39205a28dc109d28d20b507161078169042635247ab8f1f008e08d4015848f146a4d6c8608131028a0712109c213041e05a411c823d04921a141368d4c8473000402380a3005601a40478f1b21823b7c26f85331cd2561c11c42499a5a08f4145866f0d062ac469c829d088e4b1c5884213841e05a4000854d1e0a084c6a38f5d1eaa327478e8c991ec200ac24787230516408c8938315209e1f8407f80fb05820b142f985f510c21f1c9b98aae842700042a68531041e05a41098d491eae3c7c7b28047046a00ac24784df146a4d6c8608aa9026207160ae8e81038a031a109c20f00021534782853102d2084c01d84930492011c051802b00d23c6c86086831dbe39a411cc147047109266a687230de6268c93789a48427083c000854d1e0a05a41248047014600ac034808f18be3c6c07790c11dbe1bcc39182131cd1)) (q (ReplayFast.packedGroup 6 0x23ac80b88e8863b097c0758a7f0dfa405ca7e8a7b14fa1e1452943198d22068a18bc66b2979068e2fe82a50345086e34885fd13b64ef4150902f1ca62bd439c872f222e00fc5fc821a862b022c7c19336861f11a410fc041043e5b3210dc9db03ae394c013821b05d50c2626f904281c757bc07142058c56081217bc5f105263eda17ac8b30ecd0bc633286611a610bbe0008e4085bf00bc16f42e3828a1b1216fc2910aca173404642dba25e412483842d7abda412489742cfac2e3f449c342c589ba16cca4d42c18a8243b215dc341008222cc9c294d3053a160c2c5857727ce2a3436092d32bfd0ae62f8866520990ace02d939525fa22bc35d85230e1d0abe114802d205a2044a8442a7a25e1cac20d829f1116088441e948721250a7e332912f08364262138c58904df00fc19e80571535091630182d30d121964b299440847b41e4344907b0e2a457479d801f047908e683c914b0086180cb1191070e3611a4563939d09461d9a10fc4b508a10876301827720da0af41cc839722ad01a652d806884170e5c27941fd852e440a0fac91b07be27220e0c28928b506fe2fb933d251103367e280cd053d065e7e484ef09e202dc33d85f7267a00fc2ae93cd28f631b4314405d8d0222942cf846f2afa4cf402e845f0caa205c926849d0d7e1e7c2f185eb041607620c1d3d52ac603120b4c67b023d054e88f80c28297356cb388d308227050433a4101961e3962075d1c5130d028e1148006813b31cc542409b88361cac10340998da654a2044c2ad0fb101a642192ec80bf110c3a18a0a8053106c0c140139a5a347c6a484471a8e097c11c935d0d0a3532000c05f00525b240208013000211a4a239025158e114c25a85732be6130caab803b0c3259b2023d6c9008211a4a238453096a4a1c2fd88668053004c0148069008e026404d8f210112482c77d40898026026c044805e8137004c0148ca9013201a4015804700be00049fd8f5921823a0c0a3809b1df64fec7ac8695284e3bbc7b3889f0e2628ac2db84351e79026e0a382ad0c6e0aba04cc05f0026000401481531b99022604d81fe80d3004c01481691a95017e04c806908d200049ba80290026017c7b68ddf014635740158047197e01a400080eb2462291c7848f75218228ac74982c9018d017e000805f0a9201a40808475092a00ec563846a80bf01a4080805f0112554c9188475002600040148a47158e0104a239637095e12dc2af856f013a0a2c81187e30fb622347c48113237e3dc2089c013000200a49b8943902ba214c6628f411d2d027600980291e523b9c077872d1fa22aba044c0690202017c05180130052354c0a58d35246200a40098d2705220004523826f1ac1017e03480a3002600040148bad175601040a58db700be11d4918807b2c6e11446d4855f095e0a1493f8dd510a6291c6f1405f802600a466d8db7008e2eac5d68ddb037e49fc02f8dc3032e02246d4405f8052004c0008cdb1b6e06fc7fd8d871bb608d45d58bad02aa49fc0208469204a12b404e84530ece436c959825f0a46017c4f78a33023a044cac741bf8026219a0a5d553020300040348eed01d7004c034804101c757ec44040a380d2004caea800080d301a404ccff1000101a604c8013005201a40b48f631a96028c79090230fc2218414580470e3a000490591271df603dc89a803f1d0622d4a5d9520814702640b48029002601a46a58f630e3a00ac00980010052028c7ac8ffb1d0659443ef87e1205a218489a8f768147004c0148047000200ac655853309be4304ac38e8302e63cf2034c0eb00d2026408f865f0026000401480e31e420a2c8508d4b2046028c3ed87e11ebe3e2443086971ece1c8c29f90c920ca1a0c741903502963cf2071c02900261a749d38f6680d303ac0098029294602647b18d4b00d23c840518f5f08de00ac9d687e110c21f7c81687db1f120a2c0148013008e000489391ef234a03dc77d81011eb23fec74190c900ca3d9c0718f3c820314cc90e82f515dd01a601480130002528c6a594371ebe01a477d87591e7a1cac14989b9224e135c26684d3139a26c478a89aa8133004c04c40e3887205541a080e30f8503ae00080eb092615340098029023e29047b340eb8002153400980292aa23d8c7b396ab1ebd038e06b86cf1e2a1cfc6094013802626f407180130bee000424581010e1a59bc36585490a9a266cac28b3b01d6035a080c5f7091619ec314966f0cf617dc2a4854d2456171457440eb828e055487c40e3802617dc24580e300260004075867b2ab103ae009966f002619ec2fb80010a9a03ac0a3815502021e3c3144101800203ac0a38013020251e47e541018026000407581470cf605545fa40eb802600042a6867b0bee03ac20181bf019a04047df8629079a0f54b0280d6820319ec2fb8403267a04048f195cd180207d2066c67b0bee03347df862906121e6c46540cd837e153408080cd23c630020b6c6d5167503ae009867b0bee026c00080eb0c523efc2a6816d054a581428280d682db004c33d85f7013600040758629053e153408381c104be05b497484110332097c4b8416d8002004c14f8107038206d404d80eb0002004c33d8fbf119609a4877854d0b6e097c07785b50a163a440b68f6a8383004c000809b01d6087a080c67b007e161c609834103fa) (q (ReplayFast.packedGroup 6 0x8a401682850cca4ab47cc423f83ce00f4021828504520a7c01682ed0476077c12f80790cca17c4304823f247e3f94257855f1f322214444888b111e2144816881110c2208c192800703da0c1c00681cf0842105c03181a501f213fc27c935708fa2094370882a847f033c223894a83cf502c021803d0be213a42a09423018a292c23491528087079c021823f055613a20f3c253008600f42e281e70a11094ea0f823f8b8a010ea118043212e466c2f44043807a08ec02185e30b66079e1448143054d010e31980430b7648c4afd9231083a1aec3198252808700f433285f102860a2482582a7053e10a494695ad02a500f60f3815103ce010c01e90a9047e466c2c7423f83ce010c01e90a90a0e0ff41d6912f111621847a784af096a12dc96d90d91f76134a0f3c1e71fe2502c2c741e783ce08fa121c22b0b65079e7f885891fe208ec2d284e5288e20c4257855f03ce10fca0f8507027a17920f3c28503cd08fe7f88066847718cc026407988d201e20f3c2af100d01e62e280790b52182422380cf0c660bb4115804d048501e6237846908bd01567f8843e80873fc42c4401580aa00542a8923108d244e42bb807900864e741e095772bf501e6918902480ab01540f380790aa2151c23641ff847e403c8cf40798aa201e42a5855d0e46079c2988015008648c42c1866d13261bcc0ed858b03fe1144249848283ff01542ae81e70a9e005403c854b2462160c33687230a62264c37981db0aee0f042ab896e83cf01e42a881e72672152c2ae872300aa1ae42a188d283cf00542a892310b06015435c854109361a142ae899318e9015600a80552462154202ac58300f2152c02a85590cde428c2a885830aba1bcc29f80790a961c8c0f38014817b2bb405e41db95fa44e40fb849303b62c6a0fbcb2903b71b54576407980f2161400a83c10aae076c33d81d705424ef483c902f0fb24bcc18541db80f2161433d80150782155c0ed82a1277a41e4932870d1f7e1f6497983cb0e7607ec2ba93cd1406128c06d41db8bee19ec97581f70c5101e603c863303fe005203cc3c10aae005434a823b0aa101568a580158aa2116c02a955300f1004600a80112a0501e62ac83c10aae517ca2594270b0a4b9c34b854b0be212bc2ae82852352222c4308aaf08d614ba02ac0550b02116c2c1822f03b65acc12f807904bb1a44a2541db80aa16042c1846908b6152c2b2825d051e5ab42ae8f030de61c8c0ed8af8851f160c2b2822f08d205dca4e852f0d7214cc57f80fd0b3201ac3e887d7051e1f242f585bd047a19842c2425d8a96160c22d856500aa160411784690ab2097c142866f295201e4342858525ba0956157888880f3160c23496ad1b5a157202ac71b0e320154b4a855080ab1c942c28fc908e251143928585120a00cc02a95bf094e095412e80788e4b00cc45c471b8aa211c49f9859f0782155c235909c8e3356fc25e84710782155c2a8902721665a52086c58f021a135a38ac28b27aa4a8430c41ef83de55e2387c0150902045a000c0012ae11c2600093ea86570004195470780024a9a380c00124951bfe0008f168dfb00047a546ed800256da067c001019d1bae0008bb08d9f00045e346c580022f8235fc00117c51af60008bd08d7700045e446b98002358a35ac00117a51abe0008bd48d57000467746a1800233c234cc00117ad05c6000817082df00040b74693800238ca347c0011c391a2e0008dfe8cf30004672467580022f0232dc001179d191e0008bcc8c8b00047154641800237a231ec0011bd518ae0008df08c3300046f3460b8002337a2fac0011bd917b60008e1a8bd700046b445e9800238122f1c00119cd17360008b368b8b000470445c180022eea2ddc0011c0d16ce0008ce28b5700045de45a5800233822c8c0011c05163e0008df48b1300046fc4585800235ca2c1c0011add16060008cc68abb00046ba45598002359a2abc0011705154e0008dee8aa300046b5454b800235c2297c0011ad914b60008e3c8a57000470f45298002392a290c0011c01144e0008e268a1300047114507800237da282c0011c6d13f60008e3489ef000467444e98002385a26bc0011c31134e0008dfa899b000471c44ad800233aa254c0011c5d12960008e3a8943000471f449d8002391a248c0011c85123e0008cec88f30004722445f800238c222ec0011bf9116e0008d6488b3000470844558002383a21fc0011be510f60008e12885f0004724442d800233ca214c0011c1510760008bc4883300045ef440f80022cd2205c0011769101e0008bec880700045f3440180022f621fec001176d0fbe0008bee87db00045e143e580022f2a1e8c00117b50f0e0008bb8878300045c043b980022f721dbc00117d10ec60008be4875b00045d943ab845619a418343a9867644a4810434386864dda1d2c417104a20dc45b938d200a262a1cfc91712be26ec1ec83d30e9a25f44c788bb2012395a1ccc743088629621bac66906e90b0696787e121020b021cac5fb11590e4e010801b01a50e460119222862b0a2c18a437584562a021b3c267004d0d8e34b86f90bd90d5e27784f1203a520c38e8735077251ec1c590c282a71824176819b0e86110c910913f02a50cf6ace85fd245a0d5c13d43318d2e423a194c4eb1b810c8e55587948643336cab68cdc863f) (ReplayFast.packedGroup 6 0x1a2469686851a9a09d40b441ad8106352c27b81ad1a9a1a14a6641ad89ee45fc0d68d390222352469681e3031a09d6b38854a83c713dc041946f1a9506b60418d4b07465a8427b41118106352c27b867b24aa3f2408888730a4a4352088c4f70106352c2fb89e116be2d6c2fb867b05ca47ec15286571f7e4bac2b68128810713dc04183a3035a334c08892ff03c60e546a441e3810613dc08892ff19fa04f427284c51a5a1cac897888b10c213ec9ca8541031904460d68cd309ee020c2628d2d1a8a12340f18d490be21994144912f209622140c6951519fa044409e936083c706b466980830746078c52484c51a5a020c0d68cd31fd6347c1408d45074618cc34686911a8e097c6a6871304561c9c29a874b148a2a443668a7e83c706b44368cd2835b020c2628d2d010a0a1c15c8d4903c6197c334866b1a8e35345fe818d251e1f8484082751a8a599c0d68cfc84eb131469681e30cd609d46a641e3857235242628d2d01060a1c0a2808507462d7c5ad8315031a106c540912b251e0afc3f189db107e17f468f83751a8e1a341918d450bf60f047dd89e10e3a056c80e81e3143d0c8e15c8d49062a06342628d2d0106106c0a2912b057e276c68f83751a8e1a342fe848b050e4a3c3f0886121021f8c41f8b5f16b64d1429b8d4d29a20d5c67e43158572352404184c51a5a13dc5fe8d4d272a35149a285350e960c8a15cc083098a0ae46964181aa06053c46a40b194364e12041cd390c66020cb3280b10302351418a84930d22353438985352ba50c560c08cd3098a34b424d831517fa06341c781ad0a5e19a46a34315893614c46a284c51a5a18cc6a687130cd6089e3a5845a830313dc0c0849b2ab24f641c741818162131469684f709261a343488d471a9a4e540c685410de6108c38140b189ee126434880b12ce63512058cd4d09ee125c29884c51a5a137c97e964d27020afc87440839a92020c058818119a6125c2628d2d0516351426f848d09ee14c4235818d281a4a3a0c0cd39010602c46a4849708d605441c740b189ee4bfc9ba838f092d020e6a484f70162020c6a2854925fe0e3a041c4931a72020c67e81810a0211ac0c684c51a5a199429740b19a9234e42628d2d09ee02c46a2808319fa04440ba818d0a6e089c8d98cd305164a3c4679308844f01fc0c0d1b319a5044645784f6810713dca8c81110106137c24685f1098a34b4a118cd305164f0483b87db011a001400487fa8163352427b93d919fa152c27b818b16be2d6c058818d030245442158155038d02c609d84e5098a34b4145866516ba2d6427b932b062a1f8c38f888d10423e6497e88af08de0afc0ae8d4727da0dc41818a7320a615841138417016256c22a5d42319a514be0a094ce898b13dc7d4805b09ed11ae2f88d4509ee14c42a68d4d0e96198c26f846a871f13141c7451d892659ca262c63309ee016c97e88af0a3a146423393812b1641721c7ccfd098a334c0c6838f1a89131667e818d09ca14c4a118039281634e469682db1f5a3522241cad71426110c1e983d729350e3e0998531091a05843fa880310d24cec26294e1067d06b6669818d0282351424d8cd30222063403f848d16ba2d6427b85310a9e0c6469c848308360a1c94792c105561f6c3f084b309621c8484081ad27ca13240ae816b0c6a112c23788c3071e237c13488dc8907334c5af8b5b1a72106c143912b251e0afc3f185fd107e0d5c24543c193c2314218fd6650b0106361e082d90b4a125c24c854f0d2e063216cc31f1a2e120c16c8cca89073fb4a1185a52776342c93f813125fe019c18f8d171a1a22b468a84e50bca12bca238d0e88231dac391866d0de61bec241431f8c061694172831f1a2242f468c903f0156006c011815d030e09f488a8067153e45fc1c5827f1a2a342c208913d1995104627285a503162d0c59f841d02321fe43fb888d107e1f848df8d8327ee157c68690bb1a110c7e2d2850120f20c5e172903f0156008c02b93472652064a16cc5a516862cfc2978d130a9634542f884111a320c7c3318b0103160c5c8268d091a16343416a869b05520b622a5c52f284e344a297c5a90b4a06365498d0e80f31d8c0c6807888b726ec4d384931395104622d8d0f1a22104468586650672137c246807f0c6614bc75c855f00820c4a297c4690b4a21dc020845310ce170c470431f9a221044685833909be123403f86330ed61c8c3a5853525ae153c18f441189be17c42d284111a3211f6331874b0a6a11ae02d8ebc88231a74208445b8a8e116c7918d0a88b7169420e833901161f8c4468f990abe343cad684691a2644e4a5c441d8262427c089441189320f062348d0e862f17c42d28317213e57dc9ec81310716422c68643178e46044c18a430b94522b949c98ac285574a3c7e8915e854f108c2228316853f19b48a580cf088e2c841078742851f157c647870884a713f406792dd08bd08ee20889be83cf4b643b48079882202aa021d40b09d100f601e804303be079c1428079047600b4114829f04a63e64444902d102207b4006942c84a7157c7f2823fa846142211dc23b081e173411f803d0086079c14286650be2508c2f1904b095a49fc03d84f6847f00f402181e7047608fc24794230136178a11fc6090086077c01e81e700f20a3c129823e851f157c7f280ce84a7))))) (q (q (q (ReplayFast.packedGroup 6 0x37a187d17f01fd0c2e0b78d590a021c4c2218d5b03fa1d2c54e42dba73e4f0213bc48d061107f607f942702de090c0fe818d04ee354c29e854f05b509de07f942702de090c0fe801304ee0c2c66a427781fe509c0b7824303fa09dc6a7830b8e961c4c4cb9393124109de12180ff284e05bc0fe818d04fe0ae42a1928f0fc62084a59822b04ee1d2c389845a84ef0a8469041fd9ab635840d6801319ba063415280c306ea07f2121c2770c3a004c04782d91f76090c152811485b7263c9c9891684ef09dc24d42b98572356c3348d6085af0a948bc429b811e0b640a0811084ef09dc04782d9284e03fc009829b19ae337433986f30846044416b82da8223004c00a808f02220b6216dcae32726289a14dc16f04ee023c16c942701fe050414d842305720b3a16bcfdf21e90b3ea5790f4857319ac3398d58853709dc04782d901fe05bca138d5b0536358213bc277053f06b40c6427782de09dc6b080ff284e356c14dc66904860a94910899084ef05bca1380ff035a0634211829f1aa6356429d86730e2609dc14d429f81fe06b40c6842302de509c335871304ee151414dd0f515b109de7ef844307aa1db2121c19b054a110a10cc16f284e03fc3508357091e19a44e541fd854234a2040c5430282020427d41ad8266020a0b7c67b2896020a088c013026204dc84f8cc881ff020c33c813903ca2d3c2fd830f1a59004e00983170105004e009867911220c52009d6651fe2004c0c6942310da09d42a084e501fe425c6928d1d05b6349a07fc039012a004c84b913d0b65004e0418013062e0ae2009d4230106004c07f82851fe206347fb81312d424dac6a08469247e3f94257855f03de3e6494582cc802703fc1428ff1031a5994176841b02861cac00996a1035a05bc3a1830b0d3e11d424b8531022105be07f966500260bb40ef96a1035a1cac1428ff1031a1504088816f08ea097c2f38a7d16320b6c43684e504e906b632f86650cde126423a8d5882df1504395841b05da044423a849304be179c5728a891e7e27143da8b1913d62ca426a82d682231cac0a181fc81ff508c2f1872b01063fc40c685e308360c54b3281df05da517c2f3848f04be19bc11583990d0a2a22056c4dd091209dc13c8023071653cc05640df80b631dc457409f8176037c933840f013e044206fc0bb011e037c07f821902de162207fc1ad2d4e090c07f4219acca023c23895bf273212f4260816f0a0a15042fe8fcb04322fdc28a84430a12056c502863c82df56fc25e85a928021acc2388ac72166323a06fc4e90cf2079433a87fe8177037c05d84e92cca00540478589259e1f7c81686bd0c8e16a4878822f0536171206fc0df00c20bb411a80ff8b525a9c234921281bf59940478235002a16247a892ce811f05bc7768549011e4c6c088408f9dda4e541f2865b011e05bcb3280150a92066c2808ffb0c7a037ca31845e81bf00acb2887df205a1f6c7c3813b046a452482d8e2901fe03ec005804b23b60fe47f180de811f4e54776808f09d105be776808f272a13a47fd8eed272a18f47769395033614047f8801502760a7c16790230fb61f847c3886106564324282816f08be11bc34b955682df408c3ef865b205a0a2c337823522923f648968e2920b603fc07d83f102de012c7f142cfa72a3bb485084f6853f4e54776869284c34474216417988d219bc11a905b001a011469d84630b3216f42df855f0de644e421e408f8a92125c234808f27f62b14009408faad64e541ca854926d64e549fd802b011e140422f8509147e1a4ca58872b09fa1a240bc863d20aa0a7c2824179a7f64e5434982cf0a7e1a1c282408f9dda4e5413080150a9210d40bc863d02764fec34986bd05da023ca1b845f07ee13f416f94db0b890fde21a86892a79037e06f816e878300ac00943959fe200521c7d3431a664a34a2a43718d961cf21abc42d095a1d2c350432389423d6c18bc041152621dca2585c32c6d0b2e34a82ca862b0ae401e86a085cf122c4f084eb22cd0a26355819b05110ae6b3286aa8513125c13ec05b115e4e04b2b80f1193509d6041860b0336016c23488af2cae59cca7641fda2a612145f841cd88ae1b4c59441938326340423a8f448327182c2d48a9282d311a404141399f9604e423488770266122490c94990ae615ec7bc95f30b4e1acc461835d2512064a0a8d2c11a9d04e67e48317026704cc0a884ad248e054425693fb0a9204e418c81392d9219e4216853f091e10b4379831f0b9a103c1fb85fd054a59b42d9862f050649bc55941398c160c7cb64848f0cf2178c14383f70b6604e411587e3104213d4888842c82a326f428096c910cd04cea25868d1525020e27b80831a9609d48b5801384ea508c13a80831a9613dc5af8b5b0026063408cc2e92d6e0b9c21881551efe078c2a681ca8027352466980130106352c14582910511004e66981ad1a8a054467e813302c2139c13a81690106352c27b92b11a3e00bc04687e30fb622347c38119071607f481e801282a3352413a80831a9613dc30182e51e76054495883971a5a334c68f827d039a008c41688a51a8d0a26a718d2c82d3020c6a584f72d42020c6a5868509ee0b9c33d8b5f16b605a40c682e903c65ada13ac4f701065a846a541e3886205547bf833b01ae0e4c4f480a926da54120b4c0831a96) (ReplayFast.packedGroup 6 0x52fa075d59b0135007604d808f05b202b4247801d111e1f9499593d91a0100760b480ad0cca17c4308855f091e026c0758d0109da061c0418453003a56f2075c08f05b2139482990730105026e04782d9015a4a3c3f1888d01363e64897855f2a4a2664041409b811e0b6494787e3107e22340a080ad1ab23504337808301362a0420d872b077654346938221066a157c87040ad800a1aac04782d9015a4bfc14440ad800a1aac97f8005010611d46ab80891a6602b424d85470b3a07146af40ad810600140098cd9011e0b642a0808908ea1aac20e865f0926172c0ad80b9000a355c044838f03f10226002808922fe1aaa044d17f011212b4299808301d61cac2f18297015a10dc38e869d2aa6123c0098015011208f435080ff0a9a06340a082df2bf616ca07fc7bf0f861b441f140eb811212b426f8013002a17340758141028a4f040c681730bc503ae009801500fe022425684fb10b603ac004802f2a061c1c2d940eb80264e6c00a40ad885a022425685350e46137caa9848f0026005400286f3015a218c9a284fb2232178c9e083e1031902b62168089095a14d43919553091e19b443787930e920d5c16986030d121962044c08302fa02248bf86a1085a198c2f88013002a023c16c87230a8602b414982910bc616cc307808f05b2004c00a888b10c2527c3f38274815b1c8c00980150282198c2f8800503de41142579447078102261228082810301040fb81cc800b020404491dd035a509c044816f0102004c2fe82a1277a122c552931d221e04cc96a91e5000a0c6457b926502461b9c5b78a8d122a16c2002c133011202044ed82e101fe05bc0568005035a0634075835516fe2dec1538b66826702044ed80ff02de02b400281ad031a1a44075835516fe2dec5b38cb508461d2c4cb40eb81020a8498e808904e2020a044c16f015a020400281ad031a17344ed93bd0812022407f821b05d610b41ab821906a2108c65a8996811302049de82a103ae103c2e68695245a486c01f86d30e2215d49e68fcb0112280c2519265067a57e2056c081000a1c5c9de4081815a06b40c685b302de349c16880ff284e0a6433480051a42020418c87131a521d2c29e845a810302b40d6818d0b6605bc69382d101fe509c14c8669002633342fe848b1a3a04fc20d828701020a04b3440818d22246cb1488ae800b06b40c680ad002603ac2d98ccd0bfa122c26e82d101fe001468e8081261634a2002c1ad031a02b40758319000a150c69440818e4e0a1c0404005835a004c05680eb199a06342fe8fbb104e09d424584dd13c217ec5a38b4b054a020cb36862f0e3a1ceca4f86c110b607749cd8f8704f60014a7f40eb8ae2189c04140b18bfa15c4058848a815b509c05686910266077c07580ff02de097c09a8d3d1a824924334894e826b0c6405640eb815a1a4409982d10346178a056c13303be004c0568cd119ba04d404782d90bf604442a1819301fe097c075842303fa04e412189f114a60efc1eb85fd04f218bc75085cf1365090e009851d002904e60c9808f0026337416c80ff084607f466b816f19b6199c4fb8a5507ae04e43184193802600540b782d51f8904d600980ad002a0b4400980ad19ba335429a816f19b61d2c3898cd70cce077c12f80eb063a2a2c2498a68815b04cc0ef82730c6602b424785e3026a0d5c0c980ff04be0a0c11582a503e229120c9c0ad026a04cc2f181df0d2a56aca258fcb19ee51e209ac0ad085a04cc2f1802f011e0b6409a81410a861a5415882c50c0902b61878243011e09cc20e85fb05b218cc17693f705021f6c7c385fd09163eec13a81931cc202b20c9c2730486023c20e93f70fb63e1c3f188210c660bb416c828103be097c15c828309ca0a346ad85fd0846064c245428d850601fc115905111b2291431c863b105d0a060c6828101fd090e16880ff03be097c121828302660c14a778d4e848709cc16880ff04864fdc3ed884f0c660ae424688af25fa057415f830920a2356a140c2d703f909ce14f828101fe00bc099828d0bc610b435082b10cfa1c74139854302824294a4f84ad24aa09d2146c30f050300bc0ef828302de1a846ac8d611632090c04687e3104206b4a59818c8487050416d818c83270c0c15f80ac8273004c66e898919ad04d609985e3091e0c7c0ef80ff04be53d2099c1390266064c1218083223a04d4256424383261a4412185472882020a121c1330d42064c348848f027212b40d6818d027e3bfc1ba87e10cf221849c5915e832704cc21681390326090c0c68eff1456150c39387e1095a218492a949f04e9090e0998139011e090a0c9c133085a04e40c98243945612b20c9c133085a123c35086670272023c16c841f0a8a1bcc77f87272b721f8a099c2d10272020c099818d027e05bc146802f03be03fc20d808d0fc61f84410908104860a045bb8b7b1aa6356458c94b3060e358432f85fd0266064c0c64281848604e4017808302660634146813f01fe02343f090810fc6208420d83a307562dac5b78d4f061617f43488193827e14dc15594d10e3a53940c942438272020c099818d051a04fc07f841b0746004c2fe84f51f76110c121815b13f504e6009801501065acc0098083026606341d181df01fe097c0758281083604e466a84f5088628e414d81fc8273140409c42d585aa)) (q (ReplayFast.packedGroup 6 0x1f24409802b076205e424890c9059218aa003c0830a4215340034083800a03f4041849d20461f7c8169149092259c42948697289613f2041c0fd284e12448a487d1228a4b3a03ec0830a6201f42a0852081070a1c00280830a42106c9a7813f0fc242048564083800a00ac03e808f0a5a153429484df155101f627e808f0a5a0014003852900fa14e43228083093a5b2424896ad0419020e14386712ac501f6294808f0a5a055427e804100fa1274811828b0fc61f844468861273a12bc050407d8a5214e4a2096c90922227c379932700f9001e04784fd21d6219a002c005000d020605b80a701564f7c00d8057065e1024b078216803f05542a68916803b59c429b816126564b043fa8a73012e1f6c4348f87002252243a784c90a21004e05c81550575002623a9430800f511c04140038e5617c49e48613110a000c0049502800b00140418013062e0052002c083003a001c0028141278205140c6801f0b9a103c2f1839b00f6219a00fd4a7073a0e5c5ab40058136007c05680050cca0a2c2f8818d000e12bc960904d060a414c26e92a12921001600f818d010612bc044800500260204aae828301723492056c01d0106007c2578007000a02b46a891af10ca1f949fb8aa11a4902b600f828b0136020c25780ad011a1f8443091af051619942f890450e46001c2568d55148e2a4a056c09b00fe020c0038009015a0c5c25640ad8be212bc24692848137007404183170d41007e00e84af000e02240028d2f1a6634d42f8848d0136020c044867903ca004c6678b4f003e04c40a08145031a02dc02080c5263205d41d0805719ea085a04dc007011234bc24680051a6617c40098ccf2782007e0098089199e01fc0038d2f250a002419f401d895e007405e801f031a02b404d40e986aa0d9412d9596803f02f40c6801d010602b425780070102007c0a8866f258206340568081000e2d8c5b3854120a61a0c24284dd2922557c95e848b1a4217fc94d401f817a020c07480070112001400996a50a9e03fc5b1801e81ff02f40c6801d095e02b496040e9817a0634257801d015a001c96084ac817b03a404480bd0cf103a6041945f152502f685180bd05d2001c074868128be27a43b290d481d3020c54980bd803a00143558007095a02b425784df214610b4338816710a6218c44691a90bde09642af80050d5610b43918007095a14cc206848f0e121bcc0ed80828137001c044809a815b0224002827f015a1aac699907505063492056c27f01120a2c14895270cf1026e9608d2e8103001c00292c11aa1007e918907905ca128c451821d003e03a200ec013118a0052003c08f05b215040038111002602246678015015a020405e8cdd02a6108c39180eb0136427c00e409b802602240038ccf015a023c16c8015013644fc1e595f70039026e0568723002602240038ccf0ce200541df83d72bee27246648681013503ae48b898f07ae26e205ec3310103004c00380150316023c16c85410222022466780ad0a02335c33780bd19ba151c4da891701d626e4394872b19a203fc4c78421010226dc368879d12fa26ec19b962d0e0903fe3d18433077e0f3c4dd810f130a25f41fd836d12010206009800719ae1bd4377808f05b2044405e8cdd0a8e15040448015015a333c33789b501d626e43958cd10e3e1ca448b818b16622ccc20a84170f7a1d6c07f897d066e209441b838d130a0f1c4af82850102333207fc33b03a903ae48b8015011e14043d387af0f3226dc4c78b9113761bd4378841b02b60f2c1ee898512fa4184b168336817b004c0448007199e02b466b866f002a023c16c80050ed6108c39186f302a6081c2438ccd25621a7a04dc013000e336c0448ccf015a023c16c876b2be2218c44683212af2157c1429385199900760098007011e0054237827c800f023c04480ad000e0a2c9ea82910039020605c8082800f020423780068103001c14a80ad011e0b6404480810cf259c42164081800e02b404782d90112020494787e3111a026c0778d611f32157ca178082813702b404782d9011255e4b388d3481034f6c003c08f05b2001c88e80eb0106150404d8633015a14040a080810cde59c40a9808b0fc2218407f85cb017a126c4af8ef7078e26e4afb96ad0e3e09d44db839f2592131c53689ac817b03fc24980bc81ff02b404782d90282020404587e110c2001c88e809b0106054c2a0895d12220f1cafb804104ea4b2c22840bd8102023c16c8007223a03ac056866f0282022c3f1882104661f8443096710a82558c0a98083013618cc280808912c6246c16781f5078e0f6439495f712fe5ab413a8337138e4b2426389af0a360e92040c08f05b20504003911d01d6020c2a080ad0112001407787230cda1bccb5680ff017a020420840bd8082124c05e84b708a103fe096849a81d702b404782d90112052a04dc007015a023c16c80890cf259c41304007811e0b6404480071a6a02b417885410306001c0448d35015a34c404782d902820b7c00ecd1b0106004c05c4007815a023c16c80890026026c1d1801d0d422de45ba8d590cde020c9ec814104ea022c3f187e1111a2084409886104661504272949f25921ca438f84af0962438c2af881f0be61f3405c88251a4e2c643648006803b023c16c80ad003a03ac0a082750c02020c2af90e3095e) (q (ReplayFast.packedGroup 6 0xa2c33290230fc620842f8888d0c222264015904f0e52479c03b88750ad501de43c88b700ed00660168015008e00148118007051619943f18821016617c44468611113200ac827872900320fc41fa91e706de18fa059c2c3044a0c0200cc047000e1994002802d002a00ac14585f1209e005c05e800f209a408c3f187db1f0e017c44686110fbe40b444c882103a6038c423884310fa22dc03b82f30032002c059806306e6203200cc007008e003c0168015000a0a2c332802b0be2413c81187e310422264446861101c6210c45b884710fa01dc179904d0fb6112403f8f8700be1f7c81680190176407a071c007008e17c4332802d002a0014826902305161f7c816802b209e1c8c2138373046201aa05ec00f000e011c2f88665005a0054002904d20460a2c3f1888d0c221f7c8168899104200ac8278723117621ec4228077084e0bcc05dc37300d5005e003802d001e00540028047051617c4332904d20461f8c3ed8f8700be223430887df205a2264410802b209e1c8c38f87290f9a2104425889710ea22f443f8077058e0b0c00b856b009244b48a483730f8d026e179809a815b10a4047843e81430c140478506813710843e3809781f21cda03bc6650be20c0c93a830080bf00541938fc107860fb4375829d072e256200bc02b0f9a225c42188750ad608d48f3912d00c60b1c161837329d6109a007c047000e017c332802d002a0a2c2f8800520461f8c44686110abe01fc3ed92770892112c00b848d11321b8440988210056413c38f8729209a003c1f285090f9a20949c285c5103a08a472b81e8801f011c003805f0cca00b400a828b0be2001481187e3111a18442af807f0fb649dc00787df205a1404a1795fb0425017e00384df0a02011c0168015000a00ac02f81e509d214cc17180c500ee48c42f48291288e0b2403ec4af2136186203bc5ed2bf6226c2f4405f80be554c04d405f891a137c2f8807f0a66017c3f187db0fc221bc427927710c201dc03e85050e46198c3a5878080fb137c015853305c6142434e807d08be1984468407d8a0211bca4e858902820b04a4796070f1901de03f85f100be1f6c93b8449001e112c3f088610fbe40b43f1888d07ca196c304802b0b8a0a44abc82530a0a11bca4e8589028203f4160948f0556018c0b5816509661c7c111883480bf137c015853305c6142435e86470c124b3c2c4805f0b8a0a44046813b02e618f202fc155086a0aa41a08afb0eb218dc4734047800e017c023807d012e01dc05084e9015a0c6428086690a0a0a940f88533044d01de02f804700fa025c280869500ee251cad58469245a1b4cace96250bfa0ac467b848b27ae040ca3c84a7078a1ac401f88d7165901de02f80970d2a001c023807d015a17f418c9625245a0b2c03b83ef043e1412056c45f0a0211a481292f50bfa0a947e5857904f6129c105409780fa025c22f802d002a01f404b8513008e017cb5382991456097423c4097812e1424050c07d008e026e2808866812f00b402f809701361a440569301002a001405087df205a171405cc22f21e21622056c05f04ba025a050d2cf1dfe10fa04dc09700be01f4102869105424c7435e9264812f01f40238501012e219c2824097808e00b400a8005012e1424023800700fa1d2c28086f308d25ab43898b06812f14d426f802b1551022627482830b89020e29892e280fb509c02f404780be509c03e80830d5e100402384a8810700b400a8005011e02ec22e85ed261620cc211847880fb001434a944b08be02ec254405f800a00b400a802b00fa1a3c044845500be1294047868b259a1f7c42b808305de1a4c234902502ee12ec217853f01fa136a02fc0830a02017a044c07d0d1e00b400a8007000a022404b82ef0d2608bc015846901365274ad2868a8137409423482ef094a10bcb56826527f9025e34d944b0d250226002802d002a00ac047868b259a1f7c816808929b20bba044c08f0d1601f43478005005a0054349846902ee10bc2a1802b259a1f84430908102821b148ac841f018e002416484af2592154a03ec69300fa022423482ed048e23b2044c005005a005403e845524821f8484080890d16512c0a080fd27521a5c2174089805a0014003801500fa1154234808924821f6c427822905da1afc362808f148e1294389842f09be123429a874b0a1a2b2c25d887108c2490c08e4089805a0054063807d05da0af422a800504520a0c34984690f6649043f09081248a1a2c0478a47094a28ac217407d80fa020e918869280fb00b400a800505da001c03e80130d2501f61778669046a031c540868b011e017eafd8692805b00b47fb8007007a5994349402d9fe25994003803d000a0564063868b281600e4347869301fa49144018805101e40b48a482ef246258dc22a855f005a08a495d9460800f001c00a9665000a502c7f885210a8203f404194230a4203f4295849d0c8a1cac20d8143229a01f402f84fd0a5a56b424840839fe21484a05852b2cca1274098870102b21394322872b0836453a03ec2352292439c0e04007800e14ac002807d093a13f40418521011e01040714083805611a4a2492cd0fc221840a09291067e14a40bb852c80fb13f400396b30a55001e003849d08060ec402384fc800f01f43228005000e13f429490230fc221843ef902d0fc6) (ReplayFast.packedGroup 6 0x1332014d0230fbe40b43f187c9102600ac1248178803b0014015858f2046517c3f187df08ba204c3e4902d02f2447423640198026510c64784af096e157c00e87230a7e42842c78339237e222c430801909fd0076009801d2142164200ecc8f0abe11dc00990a1075a163c1fe8339003a026cb3d85210c02226c376811300de10fa00ed0a109a614cc26984df0672510c25b84af271e006637681630225004e0098141033600640f2868f0cea13a42f480ad25c21f84430801d2886323c25784b520a60124086401d8bd20014007945f0bda097c50e401980260064002800f259e20cc07e87df084640b48a4801d0082517c23c911d1101007685b845e8033004c0a0807f00521a4c00c85c5011259c49fb87e30fb61f844468861005a01dc067847b0d2e025c25484df22be4edc00e805d0c1a14240c0863c80ef15040a08b9729aa01dc284871d09fa1a1402e84a90eae151c3df8aad07a6285202ec4fd0a1205040cd84df003a03b431e402d8b8a4fdc3f1888d0d26157c22381d91b7201dc04b924d09f900a6009819b2886323c25784b7017600a405980c720a6058c05040298abe12d4257854102820a2c94790530fc61374446907900ee00b41d884032b21004e2a0805d002600a491884772886323c25784b50abe02ec064828b251e414c3f1848509ba223483c8077103e1242064c6c50d7e0bd406340bb8abe12d4257854102820a1c5cb92c120a61b1435f84a500931374ac840298282066c042869305164a3c3f187e1111a20fc8408861009214249db802927ca4e1c254838b02ba431431e40498c8e1af49c280f50abe01dc27e40138a8201740428005001e4b3c41980fd0c061f7c20d902d2292004c00c804908bd004e91880130a2501760a080850d1e13a402e8005001e004c0159079018a1374171405d8cea079423b9443191e12d42af82f501910126024805c81671a3c1418454815b0a2c14885e8814313942a94097852a1412045cc7f08b101de1458f9880bf0a440158c8725c101262cf867e805b022c9c787e309be2234252852d1f32135a012c2152b45006628296710d25005e2c4808f0951003e002802d002a00ac00b800f0d32023c20592cd0fbe215c37280970cb5005e00780190092005c21484a90b5257ea00bc019009201dc002802d002a011c0078017000e00aca58808f004a2e8405683fd01420ecc2c44025800e001400c8049005a005401592cd0fc221843ef902d028201dc0238017296216a430480b30b8a0f9428482c1106643c488583f3044208dc02f8025219218f2059c00500320124016801500564b343ef88570b52409425d8097800a150407e944909b101de023800f002e16a430484d70cba13a2024c00f002e012404b80bb00ee11e42a3944108bd01de0078049012e01dc00b9231017625cc28240978852133491884a88093005c0078047000a00b400a802b000e198c9e48049060a10a426684d704961a6c154946909a64b340a087e30fc22234430956d01664a42024c007008e001401680150056198c9e48723001e012404b92cd0282150c3f187e12736223443084dd09ca55b49488715016712bc2af80b308be2bf414c40b38166171423a844e816748c41258ca50a11025e04780ad08ba48c42c44049800e011c33187230be20014016847f002900660038047005a0054580802d002a011c003889b002e003c0238005005a0054015800701664b343f1888d012e006417b8563012e02cc01592cd0fc221843ef902d0282150416090f1221620cc17195ed07e6088c116804909c656c204bc6b5076e0f44ad683e4803300140168015001e005c0598047000e20cc00a85f1052200ac05992cd0fc6223404b881300320d241a38223039e109480581e880330054059814100320fcc16040bb817603bc34d847881771a7434b85ec812f1ca42b48614803300ac96687e121021f7c81687e3102605041488019012e018c1168425108e21144068541034e038405d871f09c64e6a05dc07f259a1f6cb5d8141052202ec998939081770a4403f848109c21f140e881e1112e1ca4a6a40b38136128426984cd0952135c23a949c8137023c2c8845d2b5a162204bc00d00be08b41b581e880bf58e4212401986e603e42ad4017801e001c02385f1005a0054002802b20460a2c332904d209e1f8c3ef8723111a2084409902d0c2202cc00b8325103a226c1148301058e017c00c81e9001a018c07e90230fc62084332881d04521f7c816802b00c60dcc1458301058e17c440983250166413c391904d084e211c07d880c803300ac1b58019012e1f2a02fc699080e196cad6841880330dac213884710521b1a00bc047000e19940168015051617c400290230fc62234308855f0056413c391904d001e006400b856100ee005400290230fc60a2c33285f1111a18442af904d00bd01de214843d053256b42e2405fa70a144c918850880331b3c9c285aa802f001c016800f002a0014023828b0be2199482690230fc62234308855f002e20cc05093850159005e0168015008e001481187db000e17c400b84e1001e0a2c332904d0fc63e1c02f882101661f7c816802b209e00640a08417084201dc179809b03a6025c40687fd0176002c05e883925de046c0b840bd82820b0205dc4e1089200ac03f80630f8a069424f939080ef)))) (q (q (ReplayFast.packedGroup 6 0x4e600c9392826b4f2c000413380324372096c8af0001047600c91008237427c000411180321a7a02cc0590001015e02b8000821f006478f410d803236ba083c0191d55040600c8c5e81ff006478d40fb80323c8207cc0191cd103d616e8000814b029400040f385ca0002076c019088503a600c844481c7006422040e180323c72067c0190579033617080008197006413140c98032096a027c04f000102ee00c825e815702ac00040a7814e0002054c0a9000102e60ba8000816705ec00040ad82fe0002050c7ad15d9027eb268000813705549b14099862e000204bd1290001022e00c844322f20452044c6691679005e00c8016810f000402c8211015101f60008979047602aa03dd6c5000101de88a800080eb00641f393e107d101be00c8eab06723642035c5df0001017e7c3870f2919017600085f108f9016e015808d259e44c2020c53309be010202ac7270e46031a029c00100ae0614053404d8a9e126a024c4f12449011e0a280408087176496a40418056316a01ec00108de59ca017c345135100b648188fd05fa23da012cef3000100763ee9662803345fc00040179b4a040200ac8c50001004e02d8000800f4164000c0012cca005400380130cf6005c1dc845f008211a4a2096a7288e114c2988299095e06fc01785f52ca23f449644017800219dc009c0070002509c0008609008e5004012845f23ca323a003c013000e13f400385a9000217dc33d8019000a00740cd8017257214cc01685c5045e00f431e80012cca005409d822f005659449cd87df0e3a40b4314862d1f9a157c13f9200807b171404780010cf617dcb328015028e3f2406684ef09d202249059241001a1f8c3ef8f81102640b42af945901b900b600c8005003a066c00b8533000217dc95c86470cf600b431e8147032d00b60009665002a00ac09d8ae72735007632380012cca005433d85f7267a16242a092cf01fa1f7c3f0902d10c2452405c84e90b8a477c4f682ad0e3a014ca4f863c8033000433d90a108e2499cadf9401294616242d1853100321b8c0c440198002599400a814109d219ec2fb85a90b8a0224017924104561f8c3f0882110c252cc282967b25724e6c27c871d095e18a42c986a90db64f1c2614007800e11a47c68000800f004c0008007013e4272009c6330b5200043048047013e063a007c28b1031002623880048003000400a8ff10012003c00980050032010c2c4866f0a8243cc3e8907d2052462c11f4019801e1a4a009c00f0d26000400a9097000200549fa827f15e204c443693b5001e00242d48ff1019e142439580130cde010a009c01309ca18f2009c6171116218427d85410b11003e00080150dba004c0048001002a3fc4a058005001e00642c7866f1c42141c77880cb00aa159412a950c8033000400a8e210032001407e8541001e00240098001002a502c062801d0fa201ac11782390bd1007683e942920e1006600280fd0a82002400780130b52000400a8ff1281619bc11a864327463fcc00c81530d0a253a00cc0011c420052009c009000200547f8940b0d1e1a2c0098005046a43c43ea9081248a46ea009c0010dba0052004c001002a0024177914300120bbc34986c500020054ac1800e8013000400a8ff1001216240048001002a010c004801308be000400a82850032077c01c940b260a001423791b91f2606a411480f30abe076426194c7012d006601e84fc8013004c000801500320024026800e80133fc400483ad2b050026a058201260a001407e96a50a62502c34081df08ea03a401c96370ade157c00484b7096a12bc7f882850452531c00e802d15a601ec86882e70eaa1eec32a85c713de508c37f402d8a6205640a682cd03fe190200ec14308c900660098001002a3fc4a0585ed08ba0a142a080190bea04dc7fb86fd0afe200c92281df000a0a3c952865f0c45006600095eb0029004e0008015007a004c24880cb0531004e01e8013246211642e09582802700f400980cb0b89004e045800e8003004c00e800f2cea004c00e800f0d12001401580010032066c00b84df0a660b8c1078508803b428400040198002428400986932cea003a000c0010082004c00c8c8f286a233200cc01300020c34007400180261a4c00c81df003a0004007401d8c8e09040094019802616242e28141005e0a4404687df205a0064002800f286602e422f40198b8a00bc0a08291011a1f8c44680130066550c03a82528027004c00c801d005a0124007800509d2171411490b7019e017a024d0a10b1100b600980190b1200b40098019003a005c3c88508805b023c01f8019003a00b40aa9385068228dca69829d2406175c31e813b13fe280426784c70996274c84d8107078100b614584e8803b1a4c00cc01300321a2c00e8029a142001200ec01300321a2c34780610056003c0149067010e5574098801c8053023c02087e30f9211a4a2383ff08a65ad4177855f085e08d43798190803b0aec059401980260064002800f00560074047802909ae137c29982e3018a055401682bb015900b6020939d00320014009800f003a00a4015808f09ae14cc26f82e3018a00b402084af2136186418985ed089a5ad407796ad01323852016c67503ca010491880092c6e4744056807c8053023c145802904920104234944707fe114c25784791572) (q (ReplayFast.packedGroup 6 0x1e2039c76b01f20524079876b00e6013c0538179041a16e2039c03300721b9c03981f183b2078a0bcc04f014e00cc04c876b07be0f6c0bc81f1041b14648c18148840f1a8c356873c83e31dac1da86250222076424b41798d96406c609413982721dac2a78099139e046c365901b242a3ec41ef83c906a6035c1c981852a6612e209cc76b00f904be844950f0155046e08d8997132a1dc44c7411b823627443c489ba82371dcc3bf89b881a708043b5813902e603b40bc80e901ea05d41ea83830702081c069811b0ed6153c06b81f123c200944e0877b025e4a3208dc0b51615034e3b58201027203d407683d501d20e0c1c08207141e046c0b981750132508c1c980d703e200944e08229041e304c06986d906860832107c76b040204e408d80f501da0f5407483830702081c507942303e200944e0822902e605d41c9803f041b082c83781130a86362a105c0a7015214648c1420781d20e0407683bd02e605d409c82070132035c4f48079838a01e2103c0e907020e0c0bc80990a9e300435b89e90ded01ce8158389070e01ca09ecc551afe04f46dd42058e863e5c2fe8102840308141008968840b1dac07dc07d01f303ec07c875f09361924327852501550806100853f12bd0806100896309262572100c76f0eea1df44b389650f56256a03bc077004605320ffc0b9284205aa0e2c1c50299062601281891b960a0c77c41fd804a3ce433780c682bf057c77540078d0a001a0fcc099023e126a0fbc28b1fad0356010801b00ae583c51880d483eb257c47c81a512b507ce07a877681cb039451841f1806601ca0ddc0991b2103a60b980e881eb05cc07a416f83ba0e14899409782a2025a06dc151029502f6180905b057e011405440ad8a4604b201dc0cd015a02aa01cc039009e00cc82340398132036c56f803b069a0d6c1968333007200fc06c8a310376126a01cc09915be0d341ad832d066605bc51880d9003600e4053815d173602f460e416f81b63fc40aa808f069a0d64064816f01322e6c6498c3f18f614cc51582291292153465640db81322b7c19680db1fe2592406b803f006603dc0f840db81322b7c1a6835b065a0ccc06b80db146200ca0f8c16f173654c461f41ef82e610ec0a541dd810e0182085c10b03ba01ca0f5c3891461079e2458fcb0c960442099c143025a19343258100802f04cc01f8017019e2432099c0d701a6304c36c83430266005c48641df8012078a0edc03503b607640ef4149809e02a2013c1d7277a17f40a4802683cb013c01983670151078e0278033014e02a40f0c1df0b5a0012035c00900d5032e14e81d72b51018603080ca8193018406440bb80c202ea002d1c70009077e9bd800480e701cc002410b821600120eec24d0009076e128800483b311ec002403180620012019c033000900d601a8004809f013c002408b8336022a0e7c1510bf106fe19681be81431b5405040038526000a0e1cb3d004902de8968024816b02dc05a40fb81f61c4a0c9c10f21e10626a4a802482cb34ac01240c59e5e03120a9d1490049006630f801880e7013c0394137819a07ca08cc01326a1043e11a8024821b004c23341079afe04dc6c840f586fe03a206fc46f028603d406f41018026166c23340ff839e181c7ea40b5804202d40c240fb865201e207cc5170a3e194405540e18172070a012c099004a3e1c070808f020e004c09681430326057407c93b902a602bc00280bd021a00e41b3809481c303fc2998189021a0594083810103a603e409d807f09be00947c3816f025a054c0ae80050e1e00ac070810f2a060b8c07d8119018906260c4816583b2043401c801302ca050c09681d9021a066c04a94f906cd07660a98005017a06c60ae812c804b040401281070362074c0e3c015035b509c0d68fca804b009408687db038d06c6012810d0fb606c407f808f03b106c6012810d10b61f6c0d881d9820e071e96781d48363043c26f853321f60314080816f03a6055407c90c901de10e42a68058804b216cb32810f004a508c0624025804a03fc9db81899fe2041a012c08f004a041ca1180f90a824e1c06240e181320384b32810c81c30264427812d02ba509c07080130a0204040b780bd020e2ff40b580ef00fa03e4379813b04ee03ec0c490792cde19ec54c81090a4606dc0d889d5127e1df45174059aa8e071c0e580ad02123dfc04b8059015107560a980048183150496780c10fbe057481681eb014d02067a89022803315542c640078032001a000c0810001074e1ce800083a3078c00041cf83ce000203cc0790001037e06f80008233046400041cd8032120a0e2c391000107069c48000837f0ea400041ad856600020d4c26f0001069e00c826c83274bfc0004191986600020c7c019247106369d78000831700647874189ad6e00020c3d4a70001061642e8000830700649104181a56200020bfc0191cb505f600c8c6482f700646304179803230da0bbcaa5000105d600c83cc82e72ce40004171a2a200020b7c01903c904be097800082d74c64000416998320002062c019018903be00c80ee82cf5a8400040e781ce00020b2d6570001058e2e8800082c3062c000415bab260002095c12b000105669c0800082a7468c0004151a93200020a6d03f0001052e81d8000828b54540004143a5fa000209fc9fd0001) (ReplayFast.packedGroup 6 0x6ec84b80bb18e62a0c53b84d114dd001601180091de202640028c210066013c04280a7029200e404c81e103b200bc067844718e62582017c033009e042c0b140058072001461681de800b013c053815d0292026401a8031212e0254049802f03ca09ac0988067015e02d405f848b09ca045c00285190ff2076424d888d18e600da01ac0391716077a017c04f014e05240188095012609ac090848a80130024000803909321a4461a81e28047026475b401b86aa0d94064401786ba0d3c0304001802e09fc9f880170002006c017827f01321dac0c4817b0bfa3f2c09b8035072e09ec03a80230242029a01ac01b0132005c0c4800104fe17f4316868d0c5e1dac07d802502d200d41418dc904563f740008a190002006c0c789c0806b026400b801b031205ec09b803902d2000413f85fd0c5a1a3431794ad1f9651e40b083690ed603ec0178da1022600d450c8a0f07020efc65e827a806b1dac7ee402f84fe0264047802f031205ec2fe8fcb032218b4317868d28f100be04c80252cca508c0b292bb1df1006e024801b002e09fc01c8169007600bc373803502960e1c101402f8ed603ec000802f1431012600d801704fe00043b5804901f6286407480f513b101263b58051004a000400b876b01f6012402e82fb0ef1012600d801704fe1dac2ee958c803700043b580fb005e006c0fd80250f16015201ac6e706fa052a00dc01704fe00d4855802f0ed603ec90a801a806b00bc3b580fb00023e1450c402f82d2005c13f8fe9007202643b58173007e00bc07a837f011e052c0718025173e1ab4358812b051613cc7e58ca6805f05cc3b5801704fe05a401c90ab06ee036c074401b9432000601a801704fe00bc00d80011fd206ea000c76b0072005c13f8169005e075c0248001004901261af8361069e033409f944f0e850006211801704fe00bc7f4801b0ed6012402980ed0e864ef47e580010246243a029c05302d2005c13f8077005e006c01c876b279e22ccacd820706e21cf41b486d30dae093c101811103e5012600b827f00ee1dac801802f1fd2022c01788b300361daca69938501ea40647c285b6800304c49de8fcb00924f3c09291cd122a000201ac017006a009400d831b067100d600b827f005e3fa400d871d0132013c053815d004a01bc0a094a1100641f43fa952d006a2ffc0ad8c96806b00e401a8149009e029c00481e0805f005c13f93f100361c7400b80990ed60094037818902f6108c7e5802f0a8a20cc0a080eb009e153c28c80a6805f17f47e587330e76005c13f8077003600e404c8b9f005e28f4083402f804a02646e6866b0036005c0378545173e05b4211871d04fe1dac0178dc90de61e5c463880b270601aa017c0391f662adc34693bf0baa129c01781cc8037005c13f80990ed601f4050801b031201dc0c881ac80371dac00b807d014204ac3b5801700fa028401c809902d2034c010801b01aa1cec7e593bd16760f2cafc40d5916600ec103873d02961b4ca7440d38ed6005c03e80a102d200ec01c809901a6081c0e8814a81a7029c059876b002e01f405088b302d200ec04780391f964ef427983cb0d6212ac8ba40a1811e09fc04c817b0e1a2274455930702d6081203ec08f04fe05140488157040901e68ab8fca80e704ec73f405580f2034a028c38301d1005e02882010ed605cc0ba805501323fc4039807d0c124f140508017077a061c06a86e70dd22e7c5ff813b12ed03562188173007205a40a540179fe205d4071818b06220e040e9813d002d02860d7812c80fb1dac0b9817500e6023c04c807d035e051c0dc80a70042006c06c849b13d2455c7e5811e80fb1dac0b9817500e600e403e81b30702039c0538171023a00841b483d5077a049c281407d811e026406b80e113d2455c24d811f0c3a122a039c173037a06dc0bf8393014d017603c899480a3014402a808f0ed601f450c8055011e1dac03e8051004a017403984990bc20284069c77912a60bf44ca40a18ed601cc047807d00f31de43c3876f132d01ce35286a90ed6023c03e8073134a269c3b9898c80e7023c2ed8013015205ac27981e680bb1dac37d95510bb6172404f405180aa080401c80990ed6014437386cb1f62095c1a7835103a21d0a028c76b00aa023c10080731dee40541e481ff00ba0524312805104d6040a02ec0550ed608040398ef7202a0f240ff80990546189408f80510cbe023c38e8025020617bc309888f0fca408c6bf8dc709ca04cc02e8dcc80e71dac047812f0b6d0156100876b01a601cc15180a101f2015480a870d0e821b2c2db405581421dac07c807902c20a8c08a8025143207ac02a84990ef2178406a82fd0f0e254a02ac05514310456027820d014d0156249876b2cc2177401289a5022a1a3402a41158ed6485420689a726f21dcc9468a4c80f30a8c3b5807881430a8c3b5854f00fa01e608a811a80e7034c100876b00e601e42a7853f0142263a08ad0150935028604c817c80f3070404c817d022901ce06982010272566c0398079014205e41058025084611ca105c099037643f403392f9022628ea0bcc025013219c406a84231d8d03563b589950ede03e44cb40a1854a080203cc0990ed60f7c1ed80792036035c4f4816d1f960dc203cc76b027201e41ef8073139e16dc31280a101aa082a03cc3c90e16))) (q (ReplayFast.packedGroup 6 0x151c05280b5001a00740688366801b00040018009000e009420d8005005610540cc8023004216a401a802d04d2250c0d28949082e065400687a9004d00d60008003033600240038025083600140738a3103d60dec0068195003900ae0018007004a106c015803380120014aa8402b804a043c0018007083600a604c8f38800b009404c865f0d2e1a449418005212e006c79c955d021e006200dc0991b75006601290230fc61f7c410902d0179001e00480990006508c00c81d5004a001c05d928d0036197c34884471296290c96787e30fbe208481681890179006e00c81d5000e02ec0128003033610540118021003600ac00e401b800200640ea800701761054012819903864a341d180090132006c00681950b5e16d44a681290ca5006e0ea8019000e02ec0118021082a000c0128199251a066c1348943005200b407381ea800f002434b801b0346001a015c33b07b2174c0ce81a10a160394016401d803a009200dc0010b52000c0ea80190746002404380c90df20cec1c2801b032a23ea00dc1d50032021c0648385056a000a003c0990032075400486970036000c0128415000e00040ea802500660bf40048697082a000c0cc8023004209ac13385a90746066c07381bf03d600ac4bf40338002002434b841500060754012819900460084135826904ce16a41d1819b128600a401680e7037e07ac4a0802b832a0032014c0230042000c0128417082a06842e983d907be2504013c36d12a5008e01282f905f6253a010cbf30049006e00d85948033002401c8099007e0c649c28019009e05240ed810b02c61a8caa54019a9a64e1451b8181019605a400483192846006434b85d9093100662eb80090132000c0cd841500c23b8c1c28105004202d40538547021a149c3de8019020100764a082fd12fd0036012895105fa271a004c001000602640c194231b9e00040778003013205440048efd0506075407e82290181002e01c81f08013000c0c18009056e0d0401f8039082a002c00e8071221e3f2c09b81a929a605dc00685750b0e51dc01380d900ae4f4a00ec0090006060c01c819b1f964e143108a1b0099002e004800b001b00e4058400b813227a400580790011002e0048003030602640cd84152b36053ca3e854f07d605b4245861b093500260018183146e000c0c1800900160432004c001001a027c004800302a2004c0c1942301de00e404c819b082a02a405380f1030a037c00a829d29a6058c1c281f505163d9200ac0011b9d003600181830017032c004c0030302060a003c0fd0059001606380250176111c946815f1295000e0028009000e000c04c80290002023c1918533195e074c742813b0056245c19f84af025a06d406b88f5242a135448e4003800202640028007195e00240aa81d300020264061808f064600940e38f65002a3d9c3328002800f001401480050a9a002404c84150046001c005801d021e003403940318a663d5200ec54d0396042407b809900722ff400e80b300560094047800d02de252400890230fbe40b40318045012e02a2008c5331ead00362a680390d2e553402c400b800a153420a8007039603dc004905f001a01b2003c415000a02640048bfd0a9a00740ae8023004a023c098815520be55743f187db111a3e1c01880071d02031c8c883a70081001e0028099082a1534011800902620554012905f0fc622340038e75225e00547414007800a023c04c8bfd082a15340118009003a05740988155004a557482f87e3111a1f6c7c380310fc221843ef902d005629cc0058011000e019479e4007800a00245fe8155082a15340118085000d00c60128f571cfa0c148c8912f071607147ac401d804600ac012808501360724053955d027a03dc022801c804702e436f400d8012001401288c900562ff403f8099011e1054110810f05f2174c04686850d2e047c3ed8f5f2a063d52004c0051fe200040028099011e373c6e38bfd0a9a07e4009816b1afe14cc004814d1b990026096815d02860afc26f8025091a17c400488cf22c9002624688691126143c1a584bb0b320432002c0050012508c0dd40098012009400284150672419c3f187db111a22644278033001a000404c8ecb02b2027c2cc90b70b423b240118ec7266e1c740188ec30a661234b0d82bf031900c634b80390a8e13046bb400d800202640028025001200cc19c90670fbe40b43f188131d9600ac1d18ec5021e416c018800d1d3a02ec0f681e90abe31cc2b386c30d2229a424a879f14bd00ce00080250672002404c90670fbe3b2c00280331d3a0abc237831918e500ce04c803108de3b12018c0010132009419c800920ce1f7c8168c1b183e00141d1810f02a6416c07b8373009652ec03380691c51008e000809906323b2a004c039013230840ef4005804a00040b380090a6202640118ecb1d92151c76184df000a00c4763872b225e222c430886d262213ea018d665000b000404c80091d96151c76184df0a62001401181bb00de561c023805b1d8e1c741d787e30d22204ca41902f0abe028c74e4009801200be00080991d950026002849b00461a4434286970012008c77880991d8e3b24762872b225e043c44787e520ce06ec84b80bb088e0272004c6970d0a1a443d3870d0b2e1a9c04c858d1de23b1c7648ec5225e043c44787e520ce) (q (ReplayFast.packedGroup 5 0x122c09a826b012100160048151000e1824005800d212e05a401a928d017600144a58039007d00360088009003a00440058013000e023c0b580330062003401184df2b0e04ec00f8028802300240058151000e043c02280150376023c2a680110a66252401b837f03b90056087800b000e182484b8169006a02ec002894b00720102005c0070c120064022866f0016425c03d81110385000685b80090026001c000802f02d604b4013800b008600840ae85f1091a1f6c09d805e8013001c0048803228a408c402902d002a005c84b928d21e1005e0c9800c802b066c007c46f007a12fa004c54101fa06c40164003800e17c4332846f013e16840ac86972046003c23f87e30abe1c744108015002e088415f8363015600ec209840500061efa003c0070012599402380250016509c00681930faa420492283190035011eb3281bb17fa002a018c0990061000e00190f4808b000c0fb4039807207ba000c0010645010e04c81a6808302644ab403f813231ca01dc03928d900de001898e806b0264223403381323d52016c003035500ae04c8ec8804f02640008f668047026473f402180020264742401d81323b1200cc09900023d8200bc003060500560018306802302646e3400d81323722005c099002900260038001000602640a88009004a20cc19c8ecb20ce1a443f188210016057405582bf05fe043c1148ec50afa3a72005c0010006026401288330672419c3ed884f1d96002c762846f216e4e6404181591d923b0c25d883a80170004001809900720094419833920ce1f7c81687e3102620847658691021e02dc17f8e290cd20afc0338ec9015641e42fb84ef0242148c0cb81191d3a43dc0e78fb501b9002604c800117fa04b4a13815d01723d84742810f1c51001e0008099000600e40048f5d021e001c7b28ca710663b1c047854d0022263c4a4808703dd002600080991eca047c00495391d8d00260018833000f0264003811f2aa1001e04c8007004a01ec84b8f631eba047c04440078132372a002c00301764a344a24003800e000c004841500d61a5c00594271975000e00380090006066c012841b000a00341108019002e007406393f10102006a00ed3bf00863f2a00bc087013202ec0ee80171fd200fc0eb835506f20e1410494511dc62d347e540198006001c012841b001a00cc13f8221013202ec84b82a1018e006c0fe8018801b00040018009000e009420d8005013210540cc8023004200ac4a7800d01e609a40628943018e4c2c07f89550e9e19a479c400d8056000c0cd8009000e009420d80050046008420a81990b5200d401681a50342067c4a485d30a16) (ReplayFast.packedGroup 1 0xea8025000e002400290b7001600040dd828b0056000c0174001800a002c237808f220a0002005c46f02b2003c0a180ad092e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok37809 : (runProg 6 (evenMask 217) (s37809,get4 s37809 0) p37809).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012556.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H3_R1_H3_R1_H4_R1_H1_R1_H3_R1.H2 := by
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
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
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
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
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
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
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
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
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
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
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
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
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
  have Z570 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z583 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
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
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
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
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z699 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z726 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z728 := (m.upC 14 0 [15, 12, 46] (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z731 := (m.upC 14 0 [15, 10, 46] (by decide))
  have Z732 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z733 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z734 := (m.upC 14 0 [15, 30, 46] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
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
  have Z777 := (m.sepC 15 (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z799 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z801 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z802 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z803 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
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
  have Z830 := (m.sepC 16 (by decide))
  have Z833 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z852 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z859 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z862 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z868 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z887 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z909 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z913 := (m.upC 17 1 [16, 19, 49] (by decide))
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
  have Z989 := (m.sepC 19 (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z996 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1003 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1006 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z1007 := (m.upC 19 0 [23, 27, 51] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1009 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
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
  have Z1042 := (m.sepC 20 (by decide))
  have Z1069 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1072 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1073 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1079 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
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
  have Z1123 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1126 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1129 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1130 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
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
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1156 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1157 := (m.upC 22 0 [23, 30, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1176 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1178 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1182 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1183 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1188 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1189 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1205 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1208 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1225 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1226 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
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
  have Z1258 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1269 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1270 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1284 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1295 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1296 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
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
  have Z1385 := (m.upC 26 1 [24, 10] (by decide))
  have Z1387 := (m.upC 26 1 [30, 18] (by decide))
  have Z1388 := (m.upC 26 1 [30, 10] (by decide))
  have Z1389 := (m.upC 26 1 [30, 58] (by decide))
  have Z1390 := (m.upC 26 1 [18, 10] (by decide))
  have Z1391 := (m.upC 26 1 [18, 58] (by decide))
  have Z1392 := (m.upC 26 1 [10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [27, 24, 30, 18, 10, 58] (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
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
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1477 := (m.upC 28 1 [29, 30, 60] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1483 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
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
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1570 := (m.upC 30 0 [26, 22, 14] (by decide))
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
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1621 := (m.upC 31 0 [29, 23, 63] (by decide))
  have Z1622 := (m.upC 31 0 [29, 15, 63] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1626 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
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
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
  have Z1882 := (m.upC 36 0 [32, 44] (by decide))
  have Z1883 := (m.upC 36 0 [32, 52] (by decide))
  have Z1885 := (m.upC 36 0 [44, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2118 := (m.upC 41 0 [40, 43, 45] (by decide))
  have Z2129 := (m.upC 41 0 [43, 45, 57] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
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
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2350 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2355 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2403 := (m.lowC 46 0 [47, 44, 42, 38, 62] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2405 := (m.lowC 46 0 [47, 44, 42, 62, 14] (by decide))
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
  have Z2435 := (m.sepC 47 (by decide))
  have Z2436 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2438 := (m.upC 47 0 [46, 45, 63] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2441 := (m.upC 47 0 [46, 43, 63] (by decide))
  have Z2442 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2445 := (m.upC 47 0 [46, 63, 15] (by decide))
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
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2542 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2556 := (m.upC 49 0 [51, 57, 17] (by decide))
  have Z2559 := (m.upC 49 0 [53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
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
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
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
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2708 := (m.upC 52 0 [53, 60, 36] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2734 := (m.upC 52 1 [53, 60, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2740 := (m.upC 52 1 [54, 60, 36] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2746 := (m.upC 52 1 [60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [52, 55, 49] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2827 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2828 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2831 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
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
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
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
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3066 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3069 := (m.upC 59 0 [63, 51, 43] (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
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
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3142 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3168 := (m.upC 61 0 [60, 45, 29] (by decide))
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3174 := (m.upC 61 0 [63, 45, 29] (by decide))
  have Z3175 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3188 := (m.upC 61 1 [60, 63, 29] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3219 := (m.upC 62 0 [63, 54, 46] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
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
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3281 := (m.upC 63 0 [59, 55, 47] (by decide))
  have Z3282 := (m.upC 63 0 [59, 55, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
  have Z3284 := (m.upC 63 0 [55, 47, 31] (by decide))
  have Z3285 := (m.lowC 63 0 [62, 61, 59, 55, 47] (by decide))
  have Z3288 := (m.lowC 63 0 [62, 61, 55, 47, 31] (by decide))
  have Z3290 := (m.lowC 63 0 [61, 59, 55, 47, 31] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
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
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3331 := (m.conC 7 (by decide))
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
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3479 := (m.bitC 16 1 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3755 := (m.bitC 46 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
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
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3888 := (m.bitC 63 1 (by decide))
  have Z3890 := (m.bitC 63 3 (by decide))
  have Z3891 := (m.bitC 63 4 (by decide))
  have Z3892 := (m.bitC 63 5 (by decide))
  have Z3979 := (m.poolC true [7, 13] [32] 0 0 (by decide))
  have Z3987 := (m.poolC true [7, 19] [32] 0 0 (by decide))
  have Z4011 := (m.poolC true [7, 35] [32] 0 0 (by decide))
  have Z4023 := (m.poolC true [7, 47] [32] 0 0 (by decide))
  have Z4035 := (m.poolC true [7, 55] [32] 0 0 (by decide))
  have Z4151 := (m.poolC true [13, 35] [32] 0 0 (by decide))
  have Z4175 := (m.poolC true [13, 55] [32] 0 0 (by decide))
  have Z4215 := (m.poolC true [14, 35] [32] 0 0 (by decide))
  have Z4255 := (m.poolC true [19, 21] [32] 0 0 (by decide))
  have Z4275 := (m.poolC true [19, 35] [32] 0 0 (by decide))
  have Z4331 := (m.poolC true [21, 35] [32] 0 0 (by decide))
  have Z4475 := (m.poolC true [28, 35] [32] 0 0 (by decide))
  have Z4575 := (m.poolC true [35, 55] [32] 0 0 (by decide))
  have Z4583 := (m.poolC true [35, 61] [32] 0 0 (by decide))
  have Z4587 := (m.poolC true [35, 62] [32] 0 0 (by decide))
  have Z4659 := (m.poolC true [47, 55] [32] 0 0 (by decide))
  have Z4667 := (m.poolC true [47, 61] [32] 0 0 (by decide))
  have Z4671 := (m.poolC true [47, 62] [32] 0 0 (by decide))
  have Z4679 := (m.poolC true [49, 55] [32] 0 0 (by decide))
  have Z4715 := (m.poolC true [55, 61] [32] 0 0 (by decide))
  have Z4723 := (m.poolC true [59, 61] [32] 0 0 (by decide))
  have Z4727 := (m.poolC true [59, 62] [32] 0 0 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 49] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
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
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 49] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 28, 59] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 28, 62] [] 0 0 (by decide))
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
  have Z4864 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 42, 62] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 49, 50] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 49, 55] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 49, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 49, 62] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 50, 62] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [19, 49, 61] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 49, 61] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 35, 49] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 35, 50] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 49, 61] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 55, 61] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 59, 61] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 61, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [24] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [58] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 6] [24] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 6] [58] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 12] [24] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 12] [58] 0 1 (by decide))
  have Z5969 := (m.poolC false [3, 15] [24] 0 0 (by decide))
  have Z5970 := (m.poolC false [3, 15] [24] 1 0 (by decide))
  have Z5971 := (m.poolC false [3, 15] [58] 0 0 (by decide))
  have Z5972 := (m.poolC false [3, 15] [58] 0 1 (by decide))
  have Z5973 := (m.poolC false [3, 17] [24] 0 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [24] 1 0 (by decide))
  have Z5975 := (m.poolC false [3, 17] [58] 0 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [58] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 23] [24] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 23] [58] 0 1 (by decide))
  have Z5985 := (m.poolC false [3, 29] [24] 0 0 (by decide))
  have Z5986 := (m.poolC false [3, 29] [24] 1 0 (by decide))
  have Z5987 := (m.poolC false [3, 29] [58] 0 0 (by decide))
  have Z5988 := (m.poolC false [3, 29] [58] 0 1 (by decide))
  have Z5989 := (m.poolC false [3, 33] [24] 0 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [24] 1 0 (by decide))
  have Z5991 := (m.poolC false [3, 33] [58] 0 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [58] 0 1 (by decide))
  have Z6009 := (m.poolC false [3, 46] [24] 0 0 (by decide))
  have Z6010 := (m.poolC false [3, 46] [24] 1 0 (by decide))
  have Z6011 := (m.poolC false [3, 46] [58] 0 0 (by decide))
  have Z6012 := (m.poolC false [3, 46] [58] 0 1 (by decide))
  have Z6013 := (m.poolC false [3, 51] [24] 0 0 (by decide))
  have Z6014 := (m.poolC false [3, 51] [24] 1 0 (by decide))
  have Z6015 := (m.poolC false [3, 51] [58] 0 0 (by decide))
  have Z6016 := (m.poolC false [3, 51] [58] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 53] [24] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 53] [58] 0 1 (by decide))
  have Z6021 := (m.poolC false [3, 54] [24] 0 0 (by decide))
  have Z6022 := (m.poolC false [3, 54] [24] 1 0 (by decide))
  have Z6023 := (m.poolC false [3, 54] [58] 0 0 (by decide))
  have Z6024 := (m.poolC false [3, 54] [58] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 63] [24] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 63] [58] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 6] [24] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 6] [58] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 12] [24] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 12] [58] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 15] [24] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 15] [58] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [24] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [58] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 23] [24] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 23] [58] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 29] [24] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 29] [58] 0 1 (by decide))
  have Z6061 := (m.poolC false [5, 33] [24] 0 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [24] 1 0 (by decide))
  have Z6063 := (m.poolC false [5, 33] [58] 0 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [58] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 46] [24] 1 0 (by decide))
  have Z6086 := (m.poolC false [5, 51] [24] 1 0 (by decide))
  have Z6088 := (m.poolC false [5, 51] [58] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 53] [24] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 53] [58] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 54] [24] 1 0 (by decide))
  have Z6096 := (m.poolC false [5, 54] [58] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 63] [24] 1 0 (by decide))
  have Z6105 := (m.poolC false [6, 12] [24] 0 0 (by decide))
  have Z6110 := (m.poolC false [6, 15] [24] 1 0 (by decide))
  have Z6111 := (m.poolC false [6, 15] [58] 0 0 (by decide))
  have Z6112 := (m.poolC false [6, 15] [58] 0 1 (by decide))
  have Z6113 := (m.poolC false [6, 17] [24] 0 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [24] 1 0 (by decide))
  have Z6115 := (m.poolC false [6, 17] [58] 0 0 (by decide))
  have Z6122 := (m.poolC false [6, 23] [24] 1 0 (by decide))
  have Z6124 := (m.poolC false [6, 23] [58] 0 1 (by decide))
  have Z6125 := (m.poolC false [6, 29] [24] 0 0 (by decide))
  have Z6126 := (m.poolC false [6, 29] [24] 1 0 (by decide))
  have Z6127 := (m.poolC false [6, 29] [58] 0 0 (by decide))
  have Z6128 := (m.poolC false [6, 29] [58] 0 1 (by decide))
  have Z6129 := (m.poolC false [6, 33] [24] 0 0 (by decide))
  have Z6130 := (m.poolC false [6, 33] [24] 1 0 (by decide))
  have Z6131 := (m.poolC false [6, 33] [58] 0 0 (by decide))
  have Z6132 := (m.poolC false [6, 33] [58] 0 1 (by decide))
  have Z6149 := (m.poolC false [6, 46] [24] 0 0 (by decide))
  have Z6150 := (m.poolC false [6, 46] [24] 1 0 (by decide))
  have Z6151 := (m.poolC false [6, 46] [58] 0 0 (by decide))
  have Z6152 := (m.poolC false [6, 46] [58] 0 1 (by decide))
  have Z6153 := (m.poolC false [6, 51] [24] 0 0 (by decide))
  have Z6154 := (m.poolC false [6, 51] [24] 1 0 (by decide))
  have Z6155 := (m.poolC false [6, 51] [58] 0 0 (by decide))
  have Z6158 := (m.poolC false [6, 53] [24] 1 0 (by decide))
  have Z6160 := (m.poolC false [6, 53] [58] 0 1 (by decide))
  have Z6162 := (m.poolC false [6, 54] [24] 1 0 (by decide))
  have Z6164 := (m.poolC false [6, 54] [58] 0 1 (by decide))
  have Z6165 := (m.poolC false [6, 63] [24] 0 0 (by decide))
  have Z6166 := (m.poolC false [6, 63] [24] 1 0 (by decide))
  have Z6167 := (m.poolC false [6, 63] [58] 0 0 (by decide))
  have Z6168 := (m.poolC false [6, 63] [58] 0 1 (by decide))
  have Z6233 := (m.poolC false [12, 15] [24] 0 0 (by decide))
  have Z6234 := (m.poolC false [12, 15] [24] 1 0 (by decide))
  have Z6235 := (m.poolC false [12, 15] [58] 0 0 (by decide))
  have Z6236 := (m.poolC false [12, 15] [58] 0 1 (by decide))
  have Z6246 := (m.poolC false [12, 23] [24] 1 0 (by decide))
  have Z6248 := (m.poolC false [12, 23] [58] 0 1 (by decide))
  have Z6254 := (m.poolC false [12, 33] [24] 1 0 (by decide))
  have Z6256 := (m.poolC false [12, 33] [58] 0 1 (by decide))
  have Z6276 := (m.poolC false [12, 46] [58] 0 1 (by decide))
  have Z6282 := (m.poolC false [12, 53] [24] 1 0 (by decide))
  have Z6284 := (m.poolC false [12, 53] [58] 0 1 (by decide))
  have Z6286 := (m.poolC false [12, 54] [24] 1 0 (by decide))
  have Z6288 := (m.poolC false [12, 54] [58] 0 1 (by decide))
  have Z6293 := (m.poolC false [15, 17] [24] 0 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [24] 1 0 (by decide))
  have Z6295 := (m.poolC false [15, 17] [58] 0 0 (by decide))
  have Z6296 := (m.poolC false [15, 17] [58] 0 1 (by decide))
  have Z6302 := (m.poolC false [15, 23] [24] 1 0 (by decide))
  have Z6304 := (m.poolC false [15, 23] [58] 0 1 (by decide))
  have Z6306 := (m.poolC false [15, 29] [24] 1 0 (by decide))
  have Z6308 := (m.poolC false [15, 29] [58] 0 1 (by decide))
  have Z6309 := (m.poolC false [15, 33] [24] 0 0 (by decide))
  have Z6310 := (m.poolC false [15, 33] [24] 1 0 (by decide))
  have Z6311 := (m.poolC false [15, 33] [58] 0 0 (by decide))
  have Z6312 := (m.poolC false [15, 33] [58] 0 1 (by decide))
  have Z6333 := (m.poolC false [15, 51] [24] 0 0 (by decide))
  have Z6334 := (m.poolC false [15, 51] [24] 1 0 (by decide))
  have Z6335 := (m.poolC false [15, 51] [58] 0 0 (by decide))
  have Z6336 := (m.poolC false [15, 51] [58] 0 1 (by decide))
  have Z6338 := (m.poolC false [15, 53] [24] 1 0 (by decide))
  have Z6340 := (m.poolC false [15, 53] [58] 0 1 (by decide))
  have Z6342 := (m.poolC false [15, 54] [24] 1 0 (by decide))
  have Z6344 := (m.poolC false [15, 54] [58] 0 1 (by decide))
  have Z6346 := (m.poolC false [15, 63] [24] 1 0 (by decide))
  have Z6348 := (m.poolC false [15, 63] [58] 0 1 (by decide))
  have Z6354 := (m.poolC false [17, 23] [24] 1 0 (by decide))
  have Z6356 := (m.poolC false [17, 23] [58] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 29] [24] 1 0 (by decide))
  have Z6361 := (m.poolC false [17, 33] [24] 0 0 (by decide))
  have Z6362 := (m.poolC false [17, 33] [24] 1 0 (by decide))
  have Z6363 := (m.poolC false [17, 33] [58] 0 0 (by decide))
  have Z6364 := (m.poolC false [17, 33] [58] 0 1 (by decide))
  have Z6381 := (m.poolC false [17, 46] [24] 0 0 (by decide))
  have Z6383 := (m.poolC false [17, 46] [58] 0 0 (by decide))
  have Z6386 := (m.poolC false [17, 51] [24] 1 0 (by decide))
  have Z6388 := (m.poolC false [17, 51] [58] 0 1 (by decide))
  have Z6390 := (m.poolC false [17, 53] [24] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 53] [58] 0 1 (by decide))
  have Z6394 := (m.poolC false [17, 54] [24] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [24] 1 0 (by decide))
  have Z6450 := (m.poolC false [23, 29] [24] 1 0 (by decide))
  have Z6452 := (m.poolC false [23, 29] [58] 0 1 (by decide))
  have Z6453 := (m.poolC false [23, 33] [24] 0 0 (by decide))
  have Z6454 := (m.poolC false [23, 33] [24] 1 0 (by decide))
  have Z6455 := (m.poolC false [23, 33] [58] 0 0 (by decide))
  have Z6456 := (m.poolC false [23, 33] [58] 0 1 (by decide))
  have Z6474 := (m.poolC false [23, 46] [24] 1 0 (by decide))
  have Z6476 := (m.poolC false [23, 46] [58] 0 1 (by decide))
  have Z6478 := (m.poolC false [23, 51] [24] 1 0 (by decide))
  have Z6480 := (m.poolC false [23, 51] [58] 0 1 (by decide))
  have Z6482 := (m.poolC false [23, 53] [24] 1 0 (by decide))
  have Z6484 := (m.poolC false [23, 53] [58] 0 1 (by decide))
  have Z6486 := (m.poolC false [23, 54] [24] 1 0 (by decide))
  have Z6488 := (m.poolC false [23, 54] [58] 0 1 (by decide))
  have Z6489 := (m.poolC false [23, 63] [24] 0 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [24] 1 0 (by decide))
  have Z6491 := (m.poolC false [23, 63] [58] 0 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [58] 0 1 (by decide))
  have Z6493 := (m.poolC false [29, 33] [24] 0 0 (by decide))
  have Z6494 := (m.poolC false [29, 33] [24] 1 0 (by decide))
  have Z6495 := (m.poolC false [29, 33] [58] 0 0 (by decide))
  have Z6514 := (m.poolC false [29, 46] [24] 1 0 (by decide))
  have Z6516 := (m.poolC false [29, 46] [58] 0 1 (by decide))
  have Z6518 := (m.poolC false [29, 51] [24] 1 0 (by decide))
  have Z6522 := (m.poolC false [29, 53] [24] 1 0 (by decide))
  have Z6524 := (m.poolC false [29, 53] [58] 0 1 (by decide))
  have Z6526 := (m.poolC false [29, 54] [24] 1 0 (by decide))
  have Z6528 := (m.poolC false [29, 54] [58] 0 1 (by decide))
  have Z6530 := (m.poolC false [29, 63] [24] 1 0 (by decide))
  have Z6532 := (m.poolC false [29, 63] [58] 0 1 (by decide))
  have Z6549 := (m.poolC false [33, 46] [24] 0 0 (by decide))
  have Z6550 := (m.poolC false [33, 46] [24] 1 0 (by decide))
  have Z6551 := (m.poolC false [33, 46] [58] 0 0 (by decide))
  have Z6552 := (m.poolC false [33, 46] [58] 0 1 (by decide))
  have Z6553 := (m.poolC false [33, 51] [24] 0 0 (by decide))
  have Z6554 := (m.poolC false [33, 51] [24] 1 0 (by decide))
  have Z6555 := (m.poolC false [33, 51] [58] 0 0 (by decide))
  have Z6556 := (m.poolC false [33, 51] [58] 0 1 (by decide))
  have Z6557 := (m.poolC false [33, 53] [24] 0 0 (by decide))
  have Z6558 := (m.poolC false [33, 53] [24] 1 0 (by decide))
  have Z6559 := (m.poolC false [33, 53] [58] 0 0 (by decide))
  have Z6560 := (m.poolC false [33, 53] [58] 0 1 (by decide))
  have Z6562 := (m.poolC false [33, 54] [24] 1 0 (by decide))
  have Z6564 := (m.poolC false [33, 54] [58] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 63] [24] 1 0 (by decide))
  have Z6568 := (m.poolC false [33, 63] [58] 0 1 (by decide))
  have Z6674 := (m.poolC false [46, 51] [24] 1 0 (by decide))
  have Z6678 := (m.poolC false [46, 53] [24] 1 0 (by decide))
  have Z6688 := (m.poolC false [46, 63] [58] 0 1 (by decide))
  have Z6690 := (m.poolC false [51, 53] [24] 1 0 (by decide))
  have Z6692 := (m.poolC false [51, 53] [58] 0 1 (by decide))
  have Z6694 := (m.poolC false [51, 54] [24] 1 0 (by decide))
  have Z6698 := (m.poolC false [51, 63] [24] 1 0 (by decide))
  have Z6702 := (m.poolC false [53, 54] [24] 1 0 (by decide))
  have Z6704 := (m.poolC false [53, 54] [58] 0 1 (by decide))
  have Z6706 := (m.poolC false [53, 63] [24] 1 0 (by decide))
  have Z6710 := (m.poolC false [54, 63] [24] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 46] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 29] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 46] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 23] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 12, 29] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 46] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 12, 53] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 54] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 12, 63] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 29] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 46] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 29, 46] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 54] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 29, 63] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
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
  have Z6886 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 33] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 46] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 29] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 12, 53] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 63] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 46] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 29, 46] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 54] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 46] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 54] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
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
  have Z7053 := (m.poolC false [6, 12, 15] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 12, 23] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 12, 29] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 12, 51] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 12, 53] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 12, 54] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [6, 15, 46] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 15, 53] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 17, 46] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 23, 33] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 23, 46] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 23, 53] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 23, 54] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 29, 33] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [6, 29, 46] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [6, 29, 51] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [6, 29, 53] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 29, 54] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [6, 33, 46] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 33, 53] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [6, 46, 51] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [6, 46, 53] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 46, 54] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 46, 63] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [6, 51, 54] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [6, 53, 54] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [6, 53, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 54, 63] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 53] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 54] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [12, 15, 63] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [12, 17, 33] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [12, 17, 51] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [12, 17, 53] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [12, 17, 54] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 23, 29] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 23, 33] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 23, 46] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 23, 51] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 23, 53] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [12, 23, 54] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 23, 63] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 29, 33] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 29, 51] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [12, 29, 54] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [12, 29, 63] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 33, 46] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 33, 53] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 33, 54] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 33, 63] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [12, 46, 51] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [12, 46, 53] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 46, 54] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 51, 53] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 51, 54] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [12, 51, 63] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [12, 53, 54] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [12, 53, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [12, 54, 63] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 46] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 54] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 29, 33] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 29, 46] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 29, 53] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 29, 54] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 33, 54] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 46, 53] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 46, 54] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 53, 54] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 54, 63] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 46] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 29, 46] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 33, 46] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 46, 51] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 46, 53] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 53, 54] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 54, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 29, 46] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 29, 54] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 33, 46] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 33, 54] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 46, 51] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 46, 53] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 46, 54] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 46, 63] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [29, 33, 46] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 54] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [29, 46, 51] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [29, 46, 53] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [29, 46, 54] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [29, 46, 63] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [29, 51, 54] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 53, 54] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [29, 53, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [29, 54, 63] [] 0 0 (by decide))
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
  have Z7843 := (m.poolC false [46, 51, 53] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [46, 51, 63] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [46, 53, 54] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [46, 53, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [46, 54, 63] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  intro h8 h34 h36 h38 h44 h46 h72 h74 h85 h99 h102 h104 h108 h110
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u34 := negOk (f:=f) (i:=34) (fun eq => h34 ((cell (p:=z) (x:=33) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := negOk (f:=f) (i:=36) (fun eq => h36 ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u46 := posOk (f:=f) (i:=46) ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mpr h46)
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u74 := posOk (f:=f) (i:=74) ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mpr h74)
  have u85 := posOk (f:=f) (i:=85) ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mpr h85)
  have u99 := posOk (f:=f) (i:=99) ((cell (p:=z) (x:=34) (s:=1) (by decide) (by decide)).mpr h99)
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u10 := (R u74 Z459 74)
  have u21 := (R u85 Z1042 85)
  have u27 := Z1360
  have u91 := Z1361
  have u35 := (R u99 Z1765 99)
  have u37 := Z1871
  have u101 := Z1872
  have u103 := (R u104 (R u101 (R u99 Z1985 99) 101) 104)
  have u40 := (R u104 Z2011 104)
  have u57 := Z2912
  have u121 := Z2913
  have u69 := (R u101 (R u85 (R u65 Z239 65) 85) 101)
  have u97 := (R u101 (R u99 (R u65 Z1698 65) 99) 101)
  have good : Claims4 f s37809 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3469,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z930,Z5099,Z930,Z930⟩,⟨(R u91 Z1580 91),Z6276,(R u91 Z1580 91),(R u91 Z1580 91)⟩,⟨(R u101 Z2740 101),Z7080,(R u101 Z2740 101),(R u101 Z2740 101)⟩⟩,⟨⟨(R u37 (R u1 Z207 1) 37),Z3794,(R u37 (R u1 Z207 1) 37),(R u37 (R u1 Z207 1) 37)⟩,⟨Z1106,Z5404,Z1106,Z1106⟩,⟨(R u37 Z1882 37),Z6516,(R u37 Z1882 37),(R u37 Z1882 37)⟩,⟨(R u104 Z2891 104),(R Z7359 u34 34),(R u104 Z2891 104),(R u104 Z2891 104)⟩⟩,⟨⟨(R u74 Z592 74),(R (R Z4744 u8 8) u72 72),(R u74 Z592 74),(R u74 Z592 74)⟩,⟨(R Z1224 u8 8),(R Z5784 u36 36),(R Z1224 u8 8),(R Z1224 u8 8)⟩,⟨Z2382,Z6775,Z2382,Z2382⟩,⟨(R Z3102 u108 108),Z7558,(R Z3102 u108 108),(R Z3102 u108 108)⟩⟩,⟨⟨Z759,(R (R Z4836 u8 8) u72 72),Z759,Z759⟩,⟨(R u91 Z1426 91),Z6030,(R u91 Z1426 91),(R u91 Z1426 91)⟩,⟨Z2582,Z6927,Z2582,Z2582⟩,Z3275⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3550,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z989,Z5180,Z989,Z989⟩,⟨Z1623,(R Z6312 u34 34),Z1623,Z1623⟩,⟨Z2790,Z7117,Z2790,Z2790⟩⟩,⟨⟨(R Z323 u8 8),Z3835,(R Z323 u8 8),(R Z323 u8 8)⟩,⟨(R u85 Z1128 85),(R Z5468 u36 36),(R u85 Z1128 85),(R u85 Z1128 85)⟩,⟨(R u121 Z2093 121),(R Z6557 u34 34),(R u121 Z2093 121),(R u121 Z2093 121)⟩,⟨(R u57 Z2929 57),Z7407,(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨Z648,(R (R Z4767 u8 8) u72 72),Z648,Z648⟩,⟨(R Z1252 u72 72),Z5858,(R Z1252 u72 72),(R Z1252 u72 72)⟩,⟨Z2420,Z6801,Z2420,Z2420⟩,⟨(R u46 Z3168 46),(R Z7650 u34 34),(R u46 Z3168 46),(R u46 Z3168 46)⟩⟩,⟨⟨Z789,(R (R (R Z4864 u8 8) u36 36) u72 72),Z789,Z789⟩,⟨Z1496,Z6082,Z1496,Z1496⟩,⟨(R u99 Z2630 99),(R Z6949 u34 34),(R u99 Z2630 99),(R u99 Z2630 99)⟩,Z3298⟩⟩,⟨⟨⟨(R u74 (R u65 Z70 65) 74),Z3613,(R u74 (R u65 Z70 65) 74),(R u74 (R u65 Z70 65) 74)⟩,⟨Z1021,Z5323,Z1021,Z1021⟩,⟨Z1654,(R Z6363 u34 34),Z1654,Z1654⟩,⟨Z2829,Z7167,Z2829,Z2829⟩⟩,⟨⟨(R u74 Z488 74),Z3888,(R u74 Z488 74),(R u74 Z488 74)⟩,⟨Z1154,Z5502,Z1154,Z1154⟩,⟨(R u99 Z2214 99),Z6704,(R u99 Z2214 99),(R u99 Z2214 99)⟩,⟨(R u121 Z2945 121),Z7443,(R u121 Z2945 121),(R u121 Z2945 121)⟩⟩,⟨⟨(R u46 Z686 46),(R (R Z4786 u8 8) u72 72),(R u46 Z686 46),(R u46 Z686 46)⟩,⟨(R u74 Z1350 74),Z5971,(R u74 Z1350 74),(R u74 Z1350 74)⟩,⟨(R u46 (R u44 Z2448 44) 46),Z6837,(R u46 (R u44 Z2448 44) 46),(R u46 (R u44 Z2448 44) 46)⟩,⟨(R Z3207 u110 110),Z7723,(R Z3207 u110 110),(R Z3207 u110 110)⟩⟩,⟨⟨(R Z824 u72 72),(R (R Z4891 u8 8) u72 72),(R Z824 u72 72),(R Z824 u72 72)⟩,⟨Z1530,Z6124,Z1530,Z1530⟩,⟨(R Z2673 u36 36),Z6989,(R Z2673 u36 36),(R Z2673 u36 36)⟩,Z3315⟩⟩,⟨⟨⟨Z141,Z3746,Z141,Z141⟩,⟨Z1039,(R Z5377 u36 36),Z1039,Z1039⟩,⟨(R (R u99 (R Z1813 u97 97) 99) u103 103),Z6474,(R (R u99 (R Z1813 u97 97) 99) u103 103),(R (R u99 (R Z1813 u97 97) 99) u103 103)⟩,⟨Z2860,Z7316,Z2860,Z2860⟩⟩,⟨⟨(R u27 Z524 27),(R Z4575 u36 36),(R u27 Z524 27),(R u27 Z524 27)⟩,⟨(R u85 Z1188 85),Z5741,(R u85 Z1188 85),(R u85 Z1188 85)⟩,⟨(R u46 (R u37 Z2281 37) 46),Z6733,(R u46 (R u37 Z2281 37) 46),(R u46 (R u37 Z2281 37) 46)⟩,⟨(R u57 (R u27 Z3012 27) 57),Z7507,(R u57 (R u27 Z3012 27) 57),(R u57 (R u27 Z3012 27) 57)⟩⟩,⟨⟨Z728,(R (R Z4807 u8 8) u72 72),Z728,Z728⟩,⟨(R u91 Z1389 91),Z6009,(R u91 Z1389 91),(R u91 Z1389 91)⟩,⟨Z2542,Z6883,Z2542,Z2542⟩,⟨Z3258,(R Z7765 u34 34),Z3258,Z3258⟩⟩,⟨⟨Z887,Z5022,Z887,Z887⟩,⟨Z1547,Z6158,Z1547,Z1547⟩,⟨Z2693,Z7035,Z2693,Z2693⟩,Z3376⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),Z3473,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z934,Z5145,Z934,Z934⟩,⟨(R u91 Z1590 91),Z6288,(R u91 Z1590 91),(R u91 Z1590 91)⟩,⟨Z2753,(R Z7085 u34 34),Z2753,Z2753⟩⟩,⟨⟨(R (R Z270 u8 8) u38 38),Z3813,(R (R Z270 u8 8) u38 38),(R (R Z270 u8 8) u38 38)⟩,⟨Z1110,Z5413,Z1110,Z1110⟩,⟨(R u101 Z1901 101),Z6526,(R u101 Z1901 101),(R u101 Z1901 101)⟩,⟨(R u104 Z2895 104),Z7389,(R u104 Z2895 104),(R u104 Z2895 104)⟩⟩,⟨⟨(R u74 Z603 74),(R (R Z4751 u8 8) u72 72),(R u74 Z603 74),(R u74 Z603 74)⟩,⟨Z1229,Z5789,Z1229,Z1229⟩,⟨Z2398,Z6779,Z2398,Z2398⟩,⟨(R u57 Z3118 57),Z7564,(R u57 Z3118 57),(R u57 Z3118 57)⟩⟩,⟨⟨Z766,(R (R Z4847 u8 8) u72 72),Z766,Z766⟩,⟨(R u91 Z1430 91),Z6042,(R u91 Z1430 91),(R u91 Z1430 91)⟩,⟨Z2586,Z6931,Z2586,Z2586⟩,Z3280⟩⟩,⟨⟨⟨Z35,Z3566,Z35,Z35⟩,⟨Z1001,Z5188,Z1001,Z1001⟩,⟨Z1634,Z6336,Z1634,Z1634⟩,⟨(R Z2800 u102 102),Z7125,(R Z2800 u102 102),(R Z2800 u102 102)⟩⟩,⟨⟨(R (R (R Z349 u69 69) u72 72) u103 103),Z3854,(R (R (R Z349 u69 69) u72 72) u103 103),(R (R (R Z349 u69 69) u72 72) u103 103)⟩,⟨Z1132,Z5474,Z1132,Z1132⟩,⟨(R u121 Z2106 121),(R Z6562 u34 34),(R u121 Z2106 121),(R u121 Z2106 121)⟩,⟨(R u121 Z2933 121),Z7423,(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨(R Z666 u69 69),(R (R Z4771 u8 8) u72 72),(R Z666 u69 69),(R Z666 u69 69)⟩,⟨(R u57 (R u27 Z1269 27) 57),Z5869,(R u57 (R u27 Z1269 27) 57),(R u57 (R u27 Z1269 27) 57)⟩,⟨(R Z2429 u103 103),Z6805,(R Z2429 u103 103),(R Z2429 u103 103)⟩,⟨(R u46 Z3175 46),Z7680,(R u46 Z3175 46),(R u46 Z3175 46)⟩⟩,⟨⟨(R Z801 u8 8),(R (R Z4872 u8 8) u72 72),(R Z801 u8 8),(R Z801 u8 8)⟩,⟨Z1507,Z6092,Z1507,Z1507⟩,⟨Z2647,Z6957,Z2647,Z2647⟩,Z3302⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3620,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨Z1027,(R Z5342 u36 36),Z1027,Z1027⟩,⟨(R u37 (R u1 Z1677 1) 37),Z6386,(R u37 (R u1 Z1677 1) 37),(R u37 (R u1 Z1677 1) 37)⟩,⟨Z2834,Z7171,Z2834,Z2834⟩⟩,⟨⟨(R u74 Z496 74),(R (R Z3979 u8 8) u72 72),(R u74 Z496 74),(R u74 Z496 74)⟩,⟨Z1158,(R Z5546 u36 36),Z1158,Z1158⟩,⟨(R u44 Z2227 44),Z6715,(R u44 Z2227 44),(R u44 Z2227 44)⟩,⟨(R u57 Z2956 57),(R Z7451 u34 34),(R u57 Z2956 57),(R u57 Z2956 57)⟩⟩,⟨⟨Z699,(R (R Z4792 u8 8) u72 72),Z699,Z699⟩,⟨(R u27 Z1371 27),Z5975,(R u27 Z1371 27),(R u27 Z1371 27)⟩,⟨(R u104 Z2470 104),(R Z6845 u34 34),(R u104 Z2470 104),(R u104 Z2470 104)⟩,⟨Z3211,Z7727,Z3211,Z3211⟩⟩,⟨⟨(R Z828 u72 72),(R (R Z4899 u8 8) u72 72),(R Z828 u72 72),(R Z828 u72 72)⟩,⟨Z1535,Z6128,Z1535,Z1535⟩,⟨Z2678,(R Z6997 u34 34),Z2678,Z2678⟩,Z3326⟩⟩,⟨⟨⟨(R Z165 u36 36),Z3752,(R Z165 u36 36),(R Z165 u36 36)⟩,⟨(R u85 Z1070 85),(R Z5381 u36 36),(R u85 Z1070 85),(R u85 Z1070 85)⟩,⟨(R u104 (R u99 Z1845 99) 104),Z6482,(R u104 (R u99 Z1845 99) 104),(R u104 (R u99 Z1845 99) 104)⟩,⟨Z2866,(R Z7333 u34 34),Z2866,Z2866⟩⟩,⟨⟨(R u91 Z548 91),Z4667,(R u91 Z548 91),(R u91 Z548 91)⟩,⟨Z1194,Z5750,Z1194,Z1194⟩,⟨(R u101 Z2313 101),(R Z6738 u34 34),(R u101 Z2313 101),(R u101 Z2313 101)⟩,⟨(R u121 (R u91 Z3038 91) 121),Z7511,(R u121 (R u91 Z3038 91) 121),(R u121 (R u91 Z3038 91) 121)⟩⟩,⟨⟨Z733,(R (R Z4812 u8 8) u72 72),Z733,Z733⟩,⟨(R u91 Z1393 91),Z6013,(R u91 Z1393 91),(R u91 Z1393 91)⟩,⟨Z2559,Z6890,Z2559,Z2559⟩,⟨Z3263,Z7843,Z3263,Z3263⟩⟩,⟨⟨Z904,Z5039,Z904,Z904⟩,⟨Z1551,Z6165,Z1551,Z1551⟩,⟨Z2697,Z7057,Z2697,Z2697⟩,Z3384⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3491,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u91 Z967 91),(R Z5155 u36 36),(R u91 Z967 91),(R u91 Z967 91)⟩,⟨(R u91 Z1597 91),Z6296,(R u91 Z1597 91),(R u91 Z1597 91)⟩,⟨(R Z2776 u38 38),Z7093,(R Z2776 u38 38),(R Z2776 u38 38)⟩⟩,⟨⟨(R (R Z294 u69 69) u72 72),Z3818,(R (R Z294 u69 69) u72 72),(R (R Z294 u69 69) u72 72)⟩,⟨Z1114,Z5417,Z1114,Z1114⟩,⟨(R u37 Z1974 37),(R Z6549 u34 34),(R u37 Z1974 37),(R u37 Z1974 37)⟩,⟨(R u104 Z2899 104),Z7394,(R u104 Z2899 104),(R u104 Z2899 104)⟩⟩,⟨⟨Z618,(R (R (R Z4758 u8 8) u36 36) u72 72),Z618,Z618⟩,⟨Z1238,Z5839,Z1238,Z1238⟩,⟨Z2405,Z6788,Z2405,Z2405⟩,⟨(R u121 Z3138 121),Z7638,(R u121 Z3138 121),(R u121 Z3138 121)⟩⟩,⟨⟨Z772,(R (R Z4855 u8 8) u72 72),Z772,Z772⟩,⟨(R u85 Z1475 85),Z6054,(R u85 Z1475 85),(R u85 Z1475 85)⟩,⟨Z2590,(R Z6936 u34 34),Z2590,Z2590⟩,Z3284⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3577,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1006,Z5192,Z1006,Z1006⟩,⟨Z1644,Z6344,Z1644,Z1644⟩,⟨(R Z2805 u102 102),(R Z7133 u34 34),(R Z2805 u102 102),(R Z2805 u102 102)⟩⟩,⟨⟨(R u1 Z417 1),Z3868,(R u1 Z417 1),(R u1 Z417 1)⟩,⟨Z1136,Z5490,Z1136,Z1136⟩,⟨(R u46 (R u44 Z2118 44) 46),Z6674,(R u46 (R u44 Z2118 44) 46),(R u46 (R u44 Z2118 44) 46)⟩,⟨(R u121 Z2937 121),Z7431,(R u121 Z2937 121),(R u121 Z2937 121)⟩⟩,⟨⟨Z671,(R (R Z4776 u8 8) u72 72),Z671,Z671⟩,⟨(R u121 (R u91 Z1295 91) 121),Z5954,(R u121 (R u91 Z1295 91) 121),(R u121 (R u91 Z1295 91) 121)⟩,⟨Z2435,Z6825,Z2435,Z2435⟩,⟨Z3188,Z7685,Z3188,Z3188⟩⟩,⟨⟨Z807,(R (R Z4881 u8 8) u72 72),Z807,Z807⟩,⟨Z1514,Z6105,Z1514,Z1514⟩,⟨Z2654,Z6977,Z2654,Z2654⟩,Z3306⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3668,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1031,Z5365,Z1031,Z1031⟩,⟨(R (R Z1760 u97 97) u102 102),Z6394,(R (R Z1760 u97 97) u102 102),(R (R Z1760 u97 97) u102 102)⟩,⟨Z2847,Z7296,Z2847,Z2847⟩⟩,⟨⟨(R u74 Z502 74),(R (R Z4035 u8 8) u72 72),(R u74 Z502 74),(R u74 Z502 74)⟩,⟨(R u85 Z1177 85),Z5636,(R u85 Z1177 85),(R u85 Z1177 85)⟩,⟨(R u44 Z2235 44),Z6720,(R u44 Z2235 44),(R u44 Z2235 44)⟩,⟨(R u121 Z2976 121),Z7481,(R u121 Z2976 121),(R u121 Z2976 121)⟩⟩,⟨⟨Z705,(R (R Z4796 u8 8) u72 72),Z705,Z705⟩,⟨(R u91 Z1380 91),Z5985,(R u91 Z1380 91),(R u91 Z1380 91)⟩,⟨(R u57 Z2490 57),Z6875,(R u57 Z2490 57),(R u57 Z2490 57)⟩,⟨Z3234,Z7731,Z3234,Z3234⟩⟩,⟨⟨(R u1 Z840 1),(R (R Z4903 u8 8) u72 72),(R u1 Z840 1),(R u1 Z840 1)⟩,⟨Z1539,(R Z6132 u34 34),Z1539,Z1539⟩,⟨Z2685,Z7027,Z2685,Z2685⟩,Z3352⟩⟩,⟨⟨⟨Z181,Z3757,Z181,Z181⟩,⟨(R u85 Z1079 85),Z5387,(R u85 Z1079 85),(R u85 Z1079 85)⟩,⟨(R u104 (R u99 Z1851 99) 104),Z6489,(R u104 (R u99 Z1851 99) 104),(R u104 (R u99 Z1851 99) 104)⟩,⟨Z2874,Z7341,Z2874,Z2874⟩⟩,⟨⟨(R u91 Z557 91),Z4723,(R u91 Z557 91),(R u91 Z557 91)⟩,⟨Z1205,(R Z5771 u36 36),Z1205,Z1205⟩,⟨(R u101 Z2322 101),Z6746,(R u101 Z2322 101),(R u101 Z2322 101)⟩,⟨(R u44 Z3066 44),Z7519,(R u44 Z3066 44),(R u44 Z3066 44)⟩⟩,⟨⟨Z750,(R (R Z4822 u8 8) u72 72),Z750,Z750⟩,⟨(R u27 Z1399 27),Z6018,(R u27 Z1399 27),(R u27 Z1399 27)⟩,⟨Z2571,Z6898,Z2571,Z2571⟩,⟨Z3267,Z7848,Z3267,Z3267⟩⟩,⟨⟨Z909,Z5081,Z909,Z909⟩,⟨(R u27 Z1558 27),Z6233,(R u27 Z1558 27),(R u27 Z1558 27)⟩,⟨(R u37 Z2703 37),Z7066,(R u37 Z2703 37),(R u37 Z2703 37)⟩,Z3390⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3545,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u91 Z977 91),Z5176,(R u91 Z977 91),(R u91 Z977 91)⟩,⟨Z1618,Z6308,Z1618,Z1618⟩,⟨Z2780,Z7113,Z2780,Z2780⟩⟩,⟨⟨(R (R Z298 u69 69) u102 102),Z3824,(R (R Z298 u69 69) u102 102),(R (R Z298 u69 69) u102 102)⟩,⟨(R u85 Z1124 85),Z5442,(R u85 Z1124 85),(R u85 Z1124 85)⟩,⟨(R u104 (R (R (R Z2060 u72 72) u102 102) u103 103) 104),(R Z6553 u34 34),(R u104 (R (R (R Z2060 u72 72) u102 102) u103 103) 104),(R u104 (R (R (R Z2060 u72 72) u102 102) u103 103) 104)⟩,⟨Z2903,Z7399,Z2903,Z2903⟩⟩,⟨⟨Z642,(R (R Z4762 u8 8) u72 72),Z642,Z642⟩,⟨(R Z1248 u72 72),Z5849,(R Z1248 u72 72),(R Z1248 u72 72)⟩,⟨Z2412,Z6792,Z2412,Z2412⟩,⟨(R u121 Z3149 121),Z7642,(R u121 Z3149 121),(R u121 Z3149 121)⟩⟩,⟨⟨Z776,(R (R (R Z4859 u8 8) u36 36) u72 72),Z776,Z776⟩,⟨(R u85 Z1482 85),(R Z6061 u34 34),(R u85 Z1482 85),(R u85 Z1482 85)⟩,⟨Z2594,Z6944,Z2594,Z2594⟩,Z3292⟩⟩,⟨⟨⟨(R u74 (R u65 Z66 65) 74),Z3591,(R u74 (R u65 Z66 65) 74),(R u74 (R u65 Z66 65) 74)⟩,⟨Z1011,Z5316,Z1011,Z1011⟩,⟨Z1648,Z6356,Z1648,Z1648⟩,⟨Z2821,Z7163,Z2821,Z2821⟩⟩,⟨⟨(R u74 (R u65 Z441 65) 74),Z3881,(R u74 (R u65 Z441 65) 74),(R u74 (R u65 Z441 65) 74)⟩,⟨Z1140,Z5496,Z1140,Z1140⟩,⟨(R (R Z2164 u108 108) u110 110),Z6692,(R (R Z2164 u108 108) u110 110),(R (R Z2164 u108 108) u110 110)⟩,⟨(R u121 Z2941 121),Z7439,(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩,⟨⟨Z679,(R (R Z4782 u8 8) u72 72),Z679,Z679⟩,⟨Z1344,Z5966,Z1344,Z1344⟩,⟨(R u44 Z2441 44),(R Z6829 u34 34),(R u44 Z2441 44),(R u44 Z2441 44)⟩,⟨Z3199,(R Z7693 u34 34),Z3199,Z3199⟩⟩,⟨⟨Z815,(R (R Z4887 u8 8) u72 72),Z815,Z815⟩,⟨Z1524,Z6113,Z1524,Z1524⟩,⟨Z2662,Z6981,Z2662,Z2662⟩,Z3311⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3732,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1035,Z5371,Z1035,Z1035⟩,⟨(R u99 Z1799 99),(R Z6453 u34 34),(R u99 Z1799 99),(R u99 Z1799 99)⟩,⟨(R Z2856 u103 103),Z7305,(R Z2856 u103 103),(R Z2856 u103 103)⟩⟩,⟨⟨(R u74 Z509 74),Z4255,(R u74 Z509 74),(R u74 Z509 74)⟩,⟨Z1182,Z5734,Z1182,Z1182⟩,⟨(R u44 (R Z2245 u36 36) 44),Z6728,(R u44 (R Z2245 u36 36) 44),(R u44 (R Z2245 u36 36) 44)⟩,⟨(R u121 Z2980 121),Z7486,(R u121 Z2980 121),(R u121 Z2980 121)⟩⟩,⟨⟨(R u74 Z714 74),(R (R Z4801 u8 8) u72 72),(R u74 Z714 74),(R u74 Z714 74)⟩,⟨(R u91 Z1384 91),(R Z5989 u34 34),(R u91 Z1384 91),(R u91 Z1384 91)⟩,⟨(R u121 Z2525 121),Z6879,(R u121 Z2525 121),(R u121 Z2525 121)⟩,⟨Z3246,(R Z7761 u34 34),Z3246,Z3246⟩⟩,⟨⟨(R u65 Z866 65),Z4959,(R u65 Z866 65),(R u65 Z866 65)⟩,⟨Z1543,Z6152,Z1543,Z1543⟩,⟨Z2689,Z7031,Z2689,Z2689⟩,Z3359⟩⟩,⟨⟨⟨Z191,Z3784,Z191,Z191⟩,⟨(R u85 (R Z1092 u69 69) 85),Z5399,(R u85 (R Z1092 u69 69) 85),(R u85 (R Z1092 u69 69) 85)⟩,⟨Z1860,(R Z6493 u34 34),Z1860,Z1860⟩,⟨Z2887,Z7351,Z2887,Z2887⟩⟩,⟨⟨Z570,(R (R Z4736 u8 8) u72 72),Z570,Z570⟩,⟨Z1212,(R Z5776 u36 36),Z1212,Z1212⟩,⟨(R u46 (R Z2351 u38 38) 46),Z6767,(R u46 (R Z2351 u38 38) 46),(R u46 (R Z2351 u38 38) 46)⟩,⟨Z3096,(R Z7528 u34 34),Z3096,Z3096⟩⟩,⟨⟨Z754,(R (R Z4827 u8 8) u72 72),Z754,Z754⟩,⟨(R u91 Z1422 91),Z6023,(R u91 Z1422 91),(R u91 Z1422 91)⟩,⟨Z2578,Z6918,Z2578,Z2578⟩,Z3271⟩,⟨⟨Z924,Z5085,Z924,Z924⟩,⟨(R u27 Z1565 27),Z6246,(R u27 Z1565 27),(R u27 Z1565 27)⟩,⟨(R u101 Z2732 101),(R Z7072 u34 34),(R u101 Z2732 101),(R u101 Z2732 101)⟩,Z3447⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3470,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z931,Z5140,Z931,Z931⟩,⟨(R u91 Z1584 91),Z6282,(R u91 Z1584 91),(R u91 Z1584 91)⟩,⟨(R u101 (R u85 Z2742 85) 101),Z7081,(R u101 (R u85 Z2742 85) 101),(R u101 (R u85 Z2742 85) 101)⟩⟩,⟨⟨(R u37 (R u1 Z212 1) 37),Z3799,(R u37 (R u1 Z212 1) 37),(R u37 (R u1 Z212 1) 37)⟩,⟨Z1107,Z5405,Z1107,Z1107⟩,⟨(R u37 Z1883 37),Z6518,(R u37 Z1883 37),(R u37 Z1883 37)⟩,⟨Z2892,(R Z7360 u34 34),Z2892,Z2892⟩⟩,⟨⟨(R u74 Z593 74),(R (R Z4747 u8 8) u72 72),(R u74 Z593 74),(R u74 Z593 74)⟩,⟨(R Z1225 u8 8),(R Z5785 u36 36),(R Z1225 u8 8),(R Z1225 u8 8)⟩,⟨Z2388,Z6776,Z2388,Z2388⟩,⟨(R Z3103 u108 108),Z7561,(R Z3103 u108 108),(R Z3103 u108 108)⟩⟩,⟨⟨Z760,(R (R Z4838 u8 8) u72 72),Z760,Z760⟩,⟨(R u91 Z1427 91),Z6032,(R u91 Z1427 91),(R u91 Z1427 91)⟩,⟨Z2583,Z6928,Z2583,Z2583⟩,Z3276⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3551,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z992,Z5183,Z992,Z992⟩,⟨Z1626,Z6333,Z1626,Z1626⟩,⟨Z2792,(R Z7118 u34 34),Z2792,Z2792⟩⟩,⟨⟨(R Z324 u8 8),Z3837,(R Z324 u8 8),(R Z324 u8 8)⟩,⟨(R u85 Z1129 85),(R Z5469 u36 36),(R u85 Z1129 85),(R u85 Z1129 85)⟩,⟨(R u121 Z2096 121),(R Z6558 u34 34),(R u121 Z2096 121),(R u121 Z2096 121)⟩,⟨(R u121 Z2930 121),Z7408,(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨Z654,(R (R Z4768 u8 8) u72 72),Z654,Z654⟩,⟨(R Z1253 u72 72),Z5860,(R Z1253 u72 72),(R Z1253 u72 72)⟩,⟨Z2421,Z6802,Z2421,Z2421⟩,⟨(R u46 Z3172 46),(R Z7651 u34 34),(R u46 Z3172 46),(R u46 Z3172 46)⟩⟩,⟨⟨Z793,(R (R (R Z4865 u8 8) u36 36) u72 72),Z793,Z793⟩,⟨Z1500,Z6086,Z1500,Z1500⟩,⟨(R u99 Z2632 99),Z6954,(R u99 Z2632 99),(R u99 Z2632 99)⟩,Z3299⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3614,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1022,Z5324,Z1022,Z1022⟩,⟨Z1656,(R Z6364 u34 34),Z1656,Z1656⟩,⟨Z2830,Z7168,Z2830,Z2830⟩⟩,⟨⟨(R u74 Z489 74),Z3890,(R u74 Z489 74),(R u74 Z489 74)⟩,⟨Z1155,Z5504,Z1155,Z1155⟩,⟨(R Z2219 u108 108),Z6706,(R Z2219 u108 108),(R Z2219 u108 108)⟩,⟨(R u57 Z2950 57),(R Z7448 u34 34),(R u57 Z2950 57),(R u57 Z2950 57)⟩⟩,⟨⟨(R u46 Z687 46),(R (R Z4787 u8 8) u72 72),(R u46 Z687 46),(R u46 Z687 46)⟩,⟨(R u74 Z1353 74),Z5972,(R u74 Z1353 74),(R u74 Z1353 74)⟩,⟨(R u46 Z2451 46),Z6838,(R u46 Z2451 46),(R u46 Z2451 46)⟩,⟨(R Z3208 u110 110),Z7724,(R Z3208 u110 110),(R Z3208 u110 110)⟩⟩,⟨⟨(R Z825 u72 72),(R (R Z4893 u8 8) u72 72),(R Z825 u72 72),(R Z825 u72 72)⟩,⟨Z1531,Z6125,Z1531,Z1531⟩,⟨Z2674,Z6990,Z2674,Z2674⟩,Z3316⟩⟩,⟨⟨⟨(R Z162 u8 8),Z3747,(R Z162 u8 8),(R Z162 u8 8)⟩,⟨Z1040,(R Z5378 u36 36),Z1040,Z1040⟩,⟨(R (R u99 (R Z1814 u97 97) 99) u103 103),Z6476,(R (R u99 (R Z1814 u97 97) 99) u103 103),(R (R u99 (R Z1814 u97 97) 99) u103 103)⟩,⟨Z2861,Z7317,Z2861,Z2861⟩⟩,⟨⟨(R u91 Z541 91),(R Z4583 u36 36),(R u91 Z541 91),(R u91 Z541 91)⟩,⟨(R u85 Z1189 85),Z5747,(R u85 Z1189 85),(R u85 Z1189 85)⟩,⟨(R u46 (R u37 Z2284 37) 46),Z6734,(R u46 (R u37 Z2284 37) 46),(R u46 (R u37 Z2284 37) 46)⟩,⟨(R u57 (R u27 Z3014 27) 57),Z7508,(R u57 (R u27 Z3014 27) 57),(R u57 (R u27 Z3014 27) 57)⟩⟩,⟨⟨Z729,(R (R Z4809 u8 8) u72 72),Z729,Z729⟩,⟨(R u91 Z1390 91),Z6010,(R u91 Z1390 91),(R u91 Z1390 91)⟩,⟨Z2548,Z6886,Z2548,Z2548⟩,⟨Z3259,(R Z7766 u34 34),Z3259,Z3259⟩⟩,⟨⟨Z896,Z5026,Z896,Z896⟩,⟨Z1548,Z6160,Z1548,Z1548⟩,⟨Z2694,Z7036,Z2694,Z2694⟩,Z3378⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3475,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z935,Z5146,Z935,Z935⟩,⟨(R u91 Z1591 91),Z6293,(R u91 Z1591 91),(R u91 Z1591 91)⟩,⟨Z2755,Z7090,Z2755,Z2755⟩⟩,⟨⟨(R (R Z271 u8 8) u38 38),Z3814,(R (R Z271 u8 8) u38 38),(R (R Z271 u8 8) u38 38)⟩,⟨Z1111,Z5414,Z1111,Z1111⟩,⟨(R (R (R u101 (R (R Z1904 u69 69) u97 97) 101) u102 102) u103 103),Z6528,(R (R (R u101 (R (R Z1904 u69 69) u97 97) 101) u102 102) u103 103),(R (R (R u101 (R (R Z1904 u69 69) u97 97) 101) u102 102) u103 103)⟩,⟨Z2896,Z7390,Z2896,Z2896⟩⟩,⟨⟨(R u74 Z605 74),(R (R Z4752 u8 8) u72 72),(R u74 Z605 74),(R u74 Z605 74)⟩,⟨Z1231,Z5793,Z1231,Z1231⟩,⟨Z2401,Z6781,Z2401,Z2401⟩,⟨(R u121 Z3132 121),Z7565,(R u121 Z3132 121),(R u121 Z3132 121)⟩⟩,⟨⟨Z768,(R (R Z4848 u8 8) u72 72),Z768,Z768⟩,⟨Z1447,Z6044,Z1447,Z1447⟩,⟨Z2587,Z6932,Z2587,Z2587⟩,Z3281⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3572,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1002,Z5189,Z1002,Z1002⟩,⟨Z1635,Z6338,Z1635,Z1635⟩,⟨(R Z2802 u102 102),Z7126,(R Z2802 u102 102),(R Z2802 u102 102)⟩⟩,⟨⟨(R (R (R Z350 u69 69) u72 72) u103 103),Z3859,(R (R (R Z350 u69 69) u72 72) u103 103),(R (R (R Z350 u69 69) u72 72) u103 103)⟩,⟨Z1133,Z5478,Z1133,Z1133⟩,⟨(R u121 Z2109 121),(R Z6564 u34 34),(R u121 Z2109 121),(R u121 Z2109 121)⟩,⟨(R u121 Z2934 121),(R Z7424 u34 34),(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨(R Z668 u69 69),(R (R Z4772 u8 8) u72 72),(R Z668 u69 69),(R Z668 u69 69)⟩,⟨(R u57 (R u27 Z1270 27) 57),Z5870,(R u57 (R u27 Z1270 27) 57),(R u57 (R u27 Z1270 27) 57)⟩,⟨(R Z2430 u103 103),Z6818,(R Z2430 u103 103),(R Z2430 u103 103)⟩,⟨(R u46 Z3178 46),Z7681,(R u46 Z3178 46),(R u46 Z3178 46)⟩⟩,⟨⟨(R Z802 u8 8),(R (R Z4874 u8 8) u72 72),(R Z802 u8 8),(R Z802 u8 8)⟩,⟨Z1509,Z6094,Z1509,Z1509⟩,⟨Z2649,Z6958,Z2649,Z2649⟩,Z3303⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3661,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1028,(R Z5353 u36 36),Z1028,Z1028⟩,⟨(R u37 (R u1 Z1678 1) 37),Z6388,(R u37 (R u1 Z1678 1) 37),(R u37 (R u1 Z1678 1) 37)⟩,⟨Z2836,Z7172,Z2836,Z2836⟩⟩,⟨⟨(R u74 Z497 74),(R (R Z3987 u8 8) u72 72),(R u74 Z497 74),(R u74 Z497 74)⟩,⟨Z1167,(R Z5548 u36 36),Z1167,Z1167⟩,⟨(R u44 Z2229 44),Z6716,(R u44 Z2229 44),(R u44 Z2229 44)⟩,⟨(R u121 Z2973 121),(R Z7452 u34 34),(R u121 Z2973 121),(R u121 Z2973 121)⟩⟩,⟨⟨Z700,(R (R Z4793 u8 8) u72 72),Z700,Z700⟩,⟨(R u27 Z1377 27),Z5976,(R u27 Z1377 27),(R u27 Z1377 27)⟩,⟨Z2471,(R Z6846 u34 34),Z2471,Z2471⟩,⟨Z3219,Z7728,Z3219,Z3219⟩⟩,⟨⟨(R Z829 u72 72),(R (R Z4900 u8 8) u72 72),(R Z829 u72 72),(R Z829 u72 72)⟩,⟨Z1536,(R Z6129 u34 34),Z1536,Z1536⟩,⟨Z2679,(R Z6998 u34 34),Z2679,Z2679⟩,Z3331⟩⟩,⟨⟨⟨(R (R Z166 u8 8) u36 36),Z3754,(R (R Z166 u8 8) u36 36),(R (R Z166 u8 8) u36 36)⟩,⟨(R u85 Z1072 85),Z5382,(R u85 Z1072 85),(R u85 Z1072 85)⟩,⟨(R u99 Z1847 99),Z6484,(R u99 Z1847 99),(R u99 Z1847 99)⟩,⟨Z2868,Z7338,Z2868,Z2868⟩⟩,⟨⟨(R u91 Z550 91),Z4671,(R u91 Z550 91),(R u91 Z550 91)⟩,⟨Z1199,Z5751,Z1199,Z1199⟩,⟨(R u101 Z2316 101),Z6743,(R u101 Z2316 101),(R u101 Z2316 101)⟩,⟨(R u121 (R u91 Z3040 91) 121),(R Z7512 u34 34),(R u121 (R u91 Z3040 91) 121),(R u121 (R u91 Z3040 91) 121)⟩⟩,⟨⟨Z734,(R (R Z4815 u8 8) u72 72),Z734,Z734⟩,⟨(R u27 Z1395 27),Z6014,(R u27 Z1395 27),(R u27 Z1395 27)⟩,⟨(R Z2565 u34 34),(R Z6891 u34 34),(R Z2565 u34 34),(R Z2565 u34 34)⟩,⟨Z3264,Z7845,Z3264,Z3264⟩⟩,⟨⟨Z905,Z5052,Z905,Z905⟩,⟨Z1552,Z6166,Z1552,Z1552⟩,⟨Z2698,(R Z7058 u34 34),Z2698,Z2698⟩,Z3385⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3495,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u91 Z970 91),Z5168,(R u91 Z970 91),(R u91 Z970 91)⟩,⟨(R u91 Z1598 91),Z6302,(R u91 Z1598 91),(R u91 Z1598 91)⟩,⟨(R Z2777 u38 38),Z7094,(R Z2777 u38 38),(R Z2777 u38 38)⟩⟩,⟨⟨(R (R (R Z295 u69 69) u72 72) u102 102),Z3820,(R (R (R Z295 u69 69) u72 72) u102 102),(R (R (R Z295 u69 69) u72 72) u102 102)⟩,⟨Z1115,(R Z5421 u36 36),Z1115,Z1115⟩,⟨(R u104 Z2054 104),(R Z6550 u34 34),(R u104 Z2054 104),(R u104 Z2054 104)⟩,⟨Z2900,Z7395,Z2900,Z2900⟩⟩,⟨⟨Z621,(R (R Z4759 u8 8) u72 72),Z621,Z621⟩,⟨Z1240,Z5840,Z1240,Z1240⟩,⟨Z2406,Z6789,Z2406,Z2406⟩,⟨(R u121 Z3142 121),Z7639,(R u121 Z3142 121),(R u121 Z3142 121)⟩⟩,⟨⟨Z773,(R (R Z4856 u8 8) u72 72),Z773,Z773⟩,⟨Z1476,Z6056,Z1476,Z1476⟩,⟨Z2591,Z6941,Z2591,Z2591⟩,Z3285⟩⟩,⟨⟨⟨(R u74 (R u65 Z63 65) 74),Z3578,(R u74 (R u65 Z63 65) 74),(R u74 (R u65 Z63 65) 74)⟩,⟨Z1007,(R Z5198 u36 36),Z1007,Z1007⟩,⟨Z1645,Z6346,Z1645,Z1645⟩,⟨Z2806,(R Z7134 u34 34),Z2806,Z2806⟩⟩,⟨⟨(R u1 Z421 1),Z3874,(R u1 Z421 1),(R u1 Z421 1)⟩,⟨Z1137,Z5491,Z1137,Z1137⟩,⟨(R u46 (R u44 Z2129 44) 46),Z6678,(R u46 (R u44 Z2129 44) 46),(R u46 (R u44 Z2129 44) 46)⟩,⟨(R u121 Z2938 121),Z7432,(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩,⟨⟨Z673,(R (R Z4777 u8 8) u72 72),Z673,Z673⟩,⟨(R u121 (R u91 Z1296 91) 121),Z5956,(R u121 (R u91 Z1296 91) 121),(R u121 (R u91 Z1296 91) 121)⟩,⟨(R u46 (R u44 Z2436 44) 46),Z6826,(R u46 (R u44 Z2436 44) 46),(R u46 (R u44 Z2436 44) 46)⟩,⟨Z3193,Z7686,Z3193,Z3193⟩⟩,⟨⟨Z809,(R (R Z4882 u8 8) u72 72),Z809,Z809⟩,⟨Z1515,Z6110,Z1515,Z1515⟩,⟨Z2656,Z6978,Z2656,Z2656⟩,Z3308⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3670,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1032,Z5366,Z1032,Z1032⟩,⟨(R (R Z1761 u97 97) u102 102),Z6398,(R (R Z1761 u97 97) u102 102),(R (R Z1761 u97 97) u102 102)⟩,⟨Z2850,(R Z7297 u34 34),Z2850,Z2850⟩⟩,⟨⟨(R u74 Z506 74),(R Z4151 u36 36),(R u74 Z506 74),(R u74 Z506 74)⟩,⟨(R u85 Z1178 85),Z5656,(R u85 Z1178 85),(R u85 Z1178 85)⟩,⟨(R u44 Z2236 44),(R Z6721 u34 34),(R u44 Z2236 44),(R u44 Z2236 44)⟩,⟨(R u121 Z2977 121),Z7483,(R u121 Z2977 121),(R u121 Z2977 121)⟩⟩,⟨⟨(R u74 Z708 74),(R (R Z4797 u8 8) u72 72),(R u74 Z708 74),(R u74 Z708 74)⟩,⟨(R u91 Z1381 91),Z5986,(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨(R u121 Z2516 121),Z6876,(R u121 Z2516 121),(R u121 Z2516 121)⟩,⟨Z3237,Z7732,Z3237,Z3237⟩⟩,⟨⟨(R Z852 u21 21),Z4906,(R Z852 u21 21),(R Z852 u21 21)⟩,⟨Z1540,Z6149,Z1540,Z1540⟩,⟨Z2686,Z7028,Z2686,Z2686⟩,Z3353⟩⟩,⟨⟨⟨(R Z188 u72 72),Z3763,(R Z188 u72 72),(R Z188 u72 72)⟩,⟨(R u85 Z1083 85),Z5390,(R u85 Z1083 85),(R u85 Z1083 85)⟩,⟨(R u99 Z1854 99),Z6490,(R u99 Z1854 99),(R u99 Z1854 99)⟩,⟨Z2877,Z7342,Z2877,Z2877⟩⟩,⟨⟨(R u91 Z558 91),Z4727,(R u91 Z558 91),(R u91 Z558 91)⟩,⟨Z1206,(R Z5772 u36 36),Z1206,Z1206⟩,⟨(R Z2325 u110 110),Z6747,(R Z2325 u110 110),(R Z2325 u110 110)⟩,⟨(R u44 Z3069 44),Z7521,(R u44 Z3069 44),(R u44 Z3069 44)⟩⟩,⟨⟨Z751,(R (R Z4823 u8 8) u72 72),Z751,Z751⟩,⟨(R u27 Z1400 27),Z6020,(R u27 Z1400 27),(R u27 Z1400 27)⟩,⟨Z2573,Z6899,Z2573,Z2573⟩,⟨Z3268,Z7849,Z3268,Z3268⟩⟩,⟨⟨Z913,Z5082,Z913,Z913⟩,⟨(R u27 Z1559 27),Z6234,(R u27 Z1559 27),(R u27 Z1559 27)⟩,⟨(R u37 Z2706 37),Z7068,(R u37 Z2706 37),(R u37 Z2706 37)⟩,Z3441⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3546,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u91 Z979 91),Z5177,(R u91 Z979 91),(R u91 Z979 91)⟩,⟨Z1620,(R Z6309 u34 34),Z1620,Z1620⟩,⟨Z2781,Z7114,Z2781,Z2781⟩⟩,⟨⟨Z300,Z3827,Z300,Z300⟩,⟨(R u85 Z1125 85),Z5457,(R u85 Z1125 85),(R u85 Z1125 85)⟩,⟨(R u104 (R (R (R Z2061 u72 72) u102 102) u103 103) 104),(R Z6554 u34 34),(R u104 (R (R (R Z2061 u72 72) u102 102) u103 103) 104),(R u104 (R (R (R Z2061 u72 72) u102 102) u103 103) 104)⟩,⟨(R u104 Z2904 104),Z7400,(R u104 Z2904 104),(R u104 Z2904 104)⟩⟩,⟨⟨Z643,(R (R Z4764 u8 8) u72 72),Z643,Z643⟩,⟨Z1249,Z5850,Z1249,Z1249⟩,⟨Z2414,Z6794,Z2414,Z2414⟩,⟨(R u121 Z3150 121),(R Z7647 u34 34),(R u121 Z3150 121),(R u121 Z3150 121)⟩⟩,⟨⟨Z777,(R (R (R Z4860 u8 8) u36 36) u72 72),Z777,Z777⟩,⟨Z1483,(R Z6062 u34 34),Z1483,Z1483⟩,⟨(R Z2618 u35 35),Z6945,(R Z2618 u35 35),(R Z2618 u35 35)⟩,Z3294⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3596,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1016,(R Z5317 u36 36),Z1016,Z1016⟩,⟨Z1651,Z6358,Z1651,Z1651⟩,⟨Z2826,Z7164,Z2826,Z2826⟩⟩,⟨⟨(R u65 Z443 65),Z3882,(R u65 Z443 65),(R u65 Z443 65)⟩,⟨Z1141,Z5497,Z1141,Z1141⟩,⟨Z2170,Z6694,Z2170,Z2170⟩,⟨(R u121 Z2942 121),Z7440,(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨(R u46 Z680 46),(R (R Z4783 u8 8) u72 72),(R u46 Z680 46),(R u46 Z680 46)⟩,⟨(R u74 Z1345 74),Z5968,(R u74 Z1345 74),(R u74 Z1345 74)⟩,⟨(R u44 Z2442 44),Z6834,(R u44 Z2442 44),(R u44 Z2442 44)⟩,⟨Z3202,(R Z7694 u34 34),Z3202,Z3202⟩⟩,⟨⟨Z816,(R (R Z4888 u8 8) u72 72),Z816,Z816⟩,⟨Z1526,Z6114,Z1526,Z1526⟩,⟨Z2665,(R Z6982 u34 34),Z2665,Z2665⟩,Z3312⟩⟩,⟨⟨⟨(R u99 (R u65 Z127 65) 99),Z3742,(R u99 (R u65 Z127 65) 99),(R u99 (R u65 Z127 65) 99)⟩,⟨Z1036,Z5372,Z1036,Z1036⟩,⟨(R u99 Z1801 99),(R Z6454 u34 34),(R u99 Z1801 99),(R u99 Z1801 99)⟩,⟨(R Z2857 u103 103),Z7306,(R Z2857 u103 103),(R Z2857 u103 103)⟩⟩,⟨⟨(R u74 Z510 74),(R Z4275 u36 36),(R u74 Z510 74),(R u74 Z510 74)⟩,⟨Z1183,Z5735,Z1183,Z1183⟩,⟨(R u44 (R Z2248 u36 36) 44),Z6729,(R u44 (R Z2248 u36 36) 44),(R u44 (R Z2248 u36 36) 44)⟩,⟨(R u121 Z2981 121),Z7488,(R u121 Z2981 121),(R u121 Z2981 121)⟩⟩,⟨⟨(R Z721 u110 110),(R (R Z4802 u8 8) u72 72),(R Z721 u110 110),(R Z721 u110 110)⟩,⟨(R u91 Z1385 91),(R Z5990 u34 34),(R u91 Z1385 91),(R u91 Z1385 91)⟩,⟨(R u121 Z2529 121),Z6880,(R u121 Z2529 121),(R u121 Z2529 121)⟩,⟨Z3247,(R Z7762 u34 34),Z3247,Z3247⟩⟩,⟨⟨(R u85 (R u65 Z868 65) 85),Z4963,(R u85 (R u65 Z868 65) 85),(R u85 (R u65 Z868 65) 85)⟩,⟨Z1544,Z6153,Z1544,Z1544⟩,⟨Z2690,Z7032,Z2690,Z2690⟩,Z3372⟩⟩,⟨⟨⟨(R Z192 u72 72),Z3786,(R Z192 u72 72),(R Z192 u72 72)⟩,⟨(R u85 (R Z1093 u69 69) 85),Z5400,(R u85 (R Z1093 u69 69) 85),(R u85 (R Z1093 u69 69) 85)⟩,⟨(R u104 Z1863 104),(R Z6494 u34 34),(R u104 Z1863 104),(R u104 Z1863 104)⟩,⟨(R u104 Z2888 104),Z7352,(R u104 Z2888 104),(R u104 Z2888 104)⟩⟩,⟨⟨(R u44 Z574 44),(R (R Z4738 u8 8) u72 72),(R u44 Z574 44),(R u44 Z574 44)⟩,⟨Z1216,(R Z5779 u36 36),Z1216,Z1216⟩,⟨(R u46 (R Z2353 u38 38) 46),Z6768,(R u46 (R Z2353 u38 38) 46),(R u46 (R Z2353 u38 38) 46)⟩,⟨(R Z3099 u108 108),(R Z7529 u34 34),(R Z3099 u108 108),(R Z3099 u108 108)⟩⟩,⟨⟨Z755,(R (R (R Z4828 u8 8) u36 36) u72 72),Z755,Z755⟩,⟨(R u91 Z1423 91),Z6024,(R u91 Z1423 91),(R u91 Z1423 91)⟩,⟨Z2579,Z6920,Z2579,Z2579⟩,Z3272⟩,⟨⟨Z925,Z5091,Z925,Z925⟩,⟨(R u27 Z1566 27),Z6248,(R u27 Z1566 27),(R u27 Z1566 27)⟩,⟨(R u101 Z2734 101),Z7077,(R u101 Z2734 101),(R u101 Z2734 101)⟩,Z3449⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3471,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z932,Z5141,Z932,Z932⟩,⟨(R u91 Z1585 91),Z6284,(R u91 Z1585 91),(R u91 Z1585 91)⟩,⟨(R u101 (R u85 Z2745 85) 101),Z7083,(R u101 (R u85 Z2745 85) 101),(R u101 (R u85 Z2745 85) 101)⟩⟩,⟨⟨Z247,Z3810,Z247,Z247⟩,⟨Z1108,Z5406,Z1108,Z1108⟩,⟨(R u37 Z1885 37),Z6522,(R u37 Z1885 37),(R u37 Z1885 37)⟩,⟨(R u104 Z2893 104),(R Z7361 u34 34),(R u104 Z2893 104),(R u104 Z2893 104)⟩⟩,⟨⟨Z596,(R (R Z4748 u8 8) u72 72),Z596,Z596⟩,⟨(R Z1226 u8 8),(R Z5786 u36 36),(R Z1226 u8 8),(R Z1226 u8 8)⟩,⟨Z2389,Z6777,Z2389,Z2389⟩,⟨(R u57 Z3106 57),Z7562,(R u57 Z3106 57),(R u57 Z3106 57)⟩⟩,⟨⟨Z761,(R (R Z4842 u8 8) u72 72),Z761,Z761⟩,⟨(R u91 Z1428 91),Z6038,(R u91 Z1428 91),(R u91 Z1428 91)⟩,⟨Z2584,Z6929,Z2584,Z2584⟩,Z3277⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3563,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z995,Z5184,Z995,Z995⟩,⟨Z1628,Z6334,Z1628,Z1628⟩,⟨Z2794,Z7123,Z2794,Z2794⟩⟩,⟨⟨Z343,Z3839,Z343,Z343⟩,⟨(R u85 Z1130 85),(R Z5470 u36 36),(R u85 Z1130 85),(R u85 Z1130 85)⟩,⟨(R u121 Z2100 121),(R Z6559 u34 34),(R u121 Z2100 121),(R u121 Z2100 121)⟩,⟨(R u121 Z2931 121),Z7409,(R u121 Z2931 121),(R u121 Z2931 121)⟩⟩,⟨⟨Z660,(R (R Z4769 u8 8) u72 72),Z660,Z660⟩,⟨(R u57 (R u27 Z1258 27) 57),Z5861,(R u57 (R u27 Z1258 27) 57),(R u57 (R u27 Z1258 27) 57)⟩,⟨Z2424,Z6803,Z2424,Z2424⟩,⟨Z3173,Z7678,Z3173,Z3173⟩⟩,⟨⟨Z796,(R (R (R Z4866 u8 8) u36 36) u72 72),Z796,Z796⟩,⟨Z1501,Z6088,Z1501,Z1501⟩,⟨(R u99 Z2639 99),Z6955,(R u99 Z2639 99),(R u99 Z2639 99)⟩,Z3300⟩⟩,⟨⟨⟨Z88,Z3615,Z88,Z88⟩,⟨Z1025,Z5326,Z1025,Z1025⟩,⟨Z1657,Z6381,Z1657,Z1657⟩,⟨Z2831,Z7169,Z2831,Z2831⟩⟩,⟨⟨(R u74 Z492 74),Z3891,(R u74 Z492 74),(R u74 Z492 74)⟩,⟨Z1156,Z5540,Z1156,Z1156⟩,⟨(R u44 Z2224 44),Z6710,(R u44 Z2224 44),(R u44 Z2224 44)⟩,⟨(R u57 Z2953 57),(R Z7449 u34 34),(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨(R u46 Z691 46),(R (R Z4788 u8 8) u72 72),(R u46 Z691 46),(R u46 Z691 46)⟩,⟨Z1355,Z5973,Z1355,Z1355⟩,⟨(R u44 Z2454 44),(R Z6843 u34 34),(R u44 Z2454 44),(R u44 Z2454 44)⟩,⟨(R Z3209 u110 110),Z7725,(R Z3209 u110 110),(R Z3209 u110 110)⟩⟩,⟨⟨Z826,(R (R Z4897 u8 8) u72 72),Z826,Z826⟩,⟨Z1533,Z6126,Z1533,Z1533⟩,⟨Z2675,Z6991,Z2675,Z2675⟩,Z3317⟩⟩,⟨⟨⟨(R (R Z163 u8 8) u36 36),Z3749,(R (R Z163 u8 8) u36 36),(R (R Z163 u8 8) u36 36)⟩,⟨Z1041,(R Z5379 u36 36),Z1041,Z1041⟩,⟨(R u99 (R Z1815 u97 97) 99),Z6478,(R u99 (R Z1815 u97 97) 99),(R u99 (R Z1815 u97 97) 99)⟩,⟨Z2863,Z7318,Z2863,Z2863⟩⟩,⟨⟨(R u91 Z544 91),(R Z4587 u36 36),(R u91 Z544 91),(R u91 Z544 91)⟩,⟨(R u85 Z1190 85),Z5748,(R u85 Z1190 85),(R u85 Z1190 85)⟩,⟨(R u46 (R u37 Z2285 37) 46),Z6736,(R u46 (R u37 Z2285 37) 46),(R u46 (R u37 Z2285 37) 46)⟩,⟨(R u57 (R u27 Z3015 27) 57),Z7509,(R u57 (R u27 Z3015 27) 57),(R u57 (R u27 Z3015 27) 57)⟩⟩,⟨⟨Z731,(R (R Z4810 u8 8) u72 72),Z731,Z731⟩,⟨(R u91 Z1391 91),Z6011,(R u91 Z1391 91),(R u91 Z1391 91)⟩,⟨Z2554,Z6887,Z2554,Z2554⟩,⟨Z3260,(R Z7767 u34 34),Z3260,Z3260⟩⟩,⟨⟨Z898,Z5029,Z898,Z898⟩,⟨Z1549,Z6162,Z1549,Z1549⟩,⟨Z2695,Z7053,Z2695,Z2695⟩,Z3380⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z3479,(R u1 Z10 1),(R u1 Z10 1)⟩,⟨(R u27 Z945 27),(R Z5152 u36 36),(R u27 Z945 27),(R u27 Z945 27)⟩,⟨(R u91 Z1592 91),Z6294,(R u91 Z1592 91),(R u91 Z1592 91)⟩,⟨Z2764,Z7091,Z2764,Z2764⟩⟩,⟨⟨(R Z272 u38 38),Z3816,(R Z272 u38 38),(R Z272 u38 38)⟩,⟨Z1112,Z5415,Z1112,Z1112⟩,⟨(R u37 Z1972 37),Z6530,(R u37 Z1972 37),(R u37 Z1972 37)⟩,⟨(R u104 Z2897 104),Z7392,(R u104 Z2897 104),(R u104 Z2897 104)⟩⟩,⟨⟨Z608,(R (R Z4753 u8 8) u72 72),Z608,Z608⟩,⟨Z1234,Z5799,Z1234,Z1234⟩,⟨Z2403,Z6782,Z2403,Z2403⟩,⟨(R u121 Z3136 121),Z7566,(R u121 Z3136 121),(R u121 Z3136 121)⟩⟩,⟨⟨Z770,(R (R (R Z4849 u8 8) u36 36) u72 72),Z770,Z770⟩,⟨(R Z1469 u21 21),Z6046,(R Z1469 u21 21),(R Z1469 u21 21)⟩,⟨Z2588,Z6934,Z2588,Z2588⟩,Z3282⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3574,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1003,Z5190,Z1003,Z1003⟩,⟨Z1642,Z6340,Z1642,Z1642⟩,⟨(R Z2803 u102 102),Z7127,(R Z2803 u102 102),(R Z2803 u102 102)⟩⟩,⟨⟨(R (R Z352 u69 69) u103 103),Z3861,(R (R Z352 u69 69) u103 103),(R (R Z352 u69 69) u103 103)⟩,⟨Z1134,Z5488,Z1134,Z1134⟩,⟨(R Z2112 u97 97),(R Z6566 u34 34),(R Z2112 u97 97),(R Z2112 u97 97)⟩,⟨(R u121 Z2935 121),Z7429,(R u121 Z2935 121),(R u121 Z2935 121)⟩⟩,⟨⟨(R Z669 u69 69),(R (R Z4773 u8 8) u72 72),(R Z669 u69 69),(R Z669 u69 69)⟩,⟨(R u121 (R u91 Z1284 91) 121),Z5871,(R u121 (R u91 Z1284 91) 121),(R u121 (R u91 Z1284 91) 121)⟩,⟨(R Z2432 u103 103),(R Z6819 u34 34),(R Z2432 u103 103),(R Z2432 u103 103)⟩,⟨Z3180,Z7682,Z3180,Z3180⟩⟩,⟨⟨(R Z803 u8 8),(R (R Z4876 u8 8) u72 72),(R Z803 u8 8),(R Z803 u8 8)⟩,⟨Z1511,Z6096,Z1511,Z1511⟩,⟨Z2651,Z6971,Z2651,Z2651⟩,Z3304⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3663,(R u1 Z99 1),(R u1 Z99 1)⟩,⟨Z1029,(R Z5363 u36 36),Z1029,Z1029⟩,⟨Z1752,Z6390,Z1752,Z1752⟩,⟨Z2839,Z7293,Z2839,Z2839⟩⟩,⟨⟨(R u74 Z498 74),(R (R (R Z4011 u8 8) u36 36) u72 72),(R u74 Z498 74),(R u74 Z498 74)⟩,⟨(R u85 Z1175 85),Z5591,(R u85 Z1175 85),(R u85 Z1175 85)⟩,⟨(R u44 Z2230 44),Z6717,(R u44 Z2230 44),(R u44 Z2230 44)⟩,⟨(R u121 Z2974 121),Z7479,(R u121 Z2974 121),(R u121 Z2974 121)⟩⟩,⟨⟨(R u74 Z702 74),(R (R Z4794 u8 8) u72 72),(R u74 Z702 74),(R u74 Z702 74)⟩,⟨(R u91 Z1378 91),Z5982,(R u91 Z1378 91),(R u91 Z1378 91)⟩,⟨(R u104 Z2481 104),(R Z6847 u34 34),(R u104 Z2481 104),(R u104 Z2481 104)⟩,⟨Z3232,Z7729,Z3232,Z3232⟩⟩,⟨⟨Z830,(R (R Z4901 u8 8) u72 72),Z830,Z830⟩,⟨Z1537,(R Z6130 u34 34),Z1537,Z1537⟩,⟨Z2680,(R Z6999 u34 34),Z2680,Z2680⟩,Z3341⟩⟩,⟨⟨⟨(R (R Z167 u8 8) u36 36),Z3755,(R (R Z167 u8 8) u36 36),(R (R Z167 u8 8) u36 36)⟩,⟨(R u85 Z1073 85),Z5383,(R u85 Z1073 85),(R u85 Z1073 85)⟩,⟨(R u99 Z1848 99),Z6486,(R u99 Z1848 99),(R u99 Z1848 99)⟩,⟨Z2870,Z7339,Z2870,Z2870⟩⟩,⟨⟨(R u91 Z554 91),Z4679,(R u91 Z554 91),(R u91 Z554 91)⟩,⟨Z1201,Z5752,Z1201,Z1201⟩,⟨(R u101 Z2317 101),Z6744,(R u101 Z2317 101),(R u101 Z2317 101)⟩,⟨(R u121 (R u91 Z3041 91) 121),Z7517,(R u121 (R u91 Z3041 91) 121),(R u121 (R u91 Z3041 91) 121)⟩⟩,⟨⟨Z739,(R (R (R Z4816 u8 8) u36 36) u72 72),Z739,Z739⟩,⟨(R u27 Z1397 27),Z6015,(R u27 Z1397 27),(R u27 Z1397 27)⟩,⟨Z2568,Z6896,Z2568,Z2568⟩,⟨Z3265,Z7846,Z3265,Z3265⟩⟩,⟨⟨Z906,Z5066,Z906,Z906⟩,⟨Z1553,Z6167,Z1553,Z1553⟩,⟨Z2699,Z7064,Z2699,Z2699⟩,Z3386⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3496,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u91 Z971 91),Z5172,(R u91 Z971 91),(R u91 Z971 91)⟩,⟨Z1606,Z6304,Z1606,Z1606⟩,⟨(R Z2778 u38 38),Z7107,(R Z2778 u38 38),(R Z2778 u38 38)⟩⟩,⟨⟨(R (R (R Z296 u69 69) u72 72) u102 102),Z3822,(R (R (R Z296 u69 69) u72 72) u102 102),(R (R (R Z296 u69 69) u72 72) u102 102)⟩,⟨(R u85 Z1122 85),Z5436,(R u85 Z1122 85),(R u85 Z1122 85)⟩,⟨(R u104 (R (R Z2058 u102 102) u103 103) 104),(R Z6551 u34 34),(R u104 (R (R Z2058 u102 102) u103 103) 104),(R u104 (R (R Z2058 u102 102) u103 103) 104)⟩,⟨(R u104 Z2901 104),Z7396,(R u104 Z2901 104),(R u104 Z2901 104)⟩⟩,⟨⟨Z639,(R (R Z4760 u8 8) u72 72),Z639,Z639⟩,⟨Z1242,Z5847,Z1242,Z1242⟩,⟨Z2409,Z6790,Z2409,Z2409⟩,⟨(R u121 Z3143 121),Z7640,(R u121 Z3143 121),(R u121 Z3143 121)⟩⟩,⟨⟨Z774,(R (R Z4857 u8 8) u72 72),Z774,Z774⟩,⟨Z1477,Z6058,Z1477,Z1477⟩,⟨Z2592,Z6942,Z2592,Z2592⟩,Z3288⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3579,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1008,Z5215,Z1008,Z1008⟩,⟨Z1646,Z6348,Z1646,Z1646⟩,⟨Z2808,(R Z7135 u34 34),Z2808,Z2808⟩⟩,⟨⟨(R u74 (R u65 Z434 65) 74),Z3875,(R u74 (R u65 Z434 65) 74),(R u74 (R u65 Z434 65) 74)⟩,⟨Z1138,Z5492,Z1138,Z1138⟩,⟨(R u74 Z2152 74),Z6688,(R u74 Z2152 74),(R u74 Z2152 74)⟩,⟨(R u121 Z2939 121),Z7433,(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨Z674,(R (R Z4780 u8 8) u72 72),Z674,Z674⟩,⟨Z1307,Z5958,Z1307,Z1307⟩,⟨(R u46 Z2438 46),Z6827,(R u46 Z2438 46),(R u46 Z2438 46)⟩,⟨Z3195,Z7687,Z3195,Z3195⟩⟩,⟨⟨Z810,(R (R Z4885 u8 8) u72 72),Z810,Z810⟩,⟨Z1518,Z6111,Z1518,Z1518⟩,⟨Z2658,Z6979,Z2658,Z2658⟩,Z3309⟩⟩,⟨⟨⟨(R u99 (R u65 Z118 65) 99),Z3726,(R u99 (R u65 Z118 65) 99),(R u99 (R u65 Z118 65) 99)⟩,⟨Z1033,Z5369,Z1033,Z1033⟩,⟨(R Z1762 u97 97),Z6450,(R Z1762 u97 97),(R Z1762 u97 97)⟩,⟨(R Z2853 u103 103),Z7303,(R Z2853 u103 103),(R Z2853 u103 103)⟩⟩,⟨⟨(R u74 Z507 74),Z4175,(R u74 Z507 74),(R u74 Z507 74)⟩,⟨Z1180,Z5691,Z1180,Z1180⟩,⟨(R u44 Z2239 44),Z6726,(R u44 Z2239 44),(R u44 Z2239 44)⟩,⟨(R u121 Z2978 121),Z7484,(R u121 Z2978 121),(R u121 Z2978 121)⟩⟩,⟨⟨(R u74 Z709 74),(R (R Z4798 u8 8) u72 72),(R u74 Z709 74),(R u74 Z709 74)⟩,⟨(R u91 Z1382 91),Z5987,(R u91 Z1382 91),(R u91 Z1382 91)⟩,⟨(R u121 Z2519 121),Z6877,(R u121 Z2519 121),(R u121 Z2519 121)⟩,⟨Z3239,(R Z7759 u34 34),Z3239,Z3239⟩⟩,⟨⟨(R u65 Z859 65),Z4910,(R u65 Z859 65),(R u65 Z859 65)⟩,⟨Z1541,Z6150,Z1541,Z1541⟩,⟨Z2687,Z7029,Z2687,Z2687⟩,Z3355⟩⟩,⟨⟨⟨(R Z189 u72 72),Z3775,(R Z189 u72 72),(R Z189 u72 72)⟩,⟨(R u85 (R Z1089 u69 69) 85),Z5394,(R u85 (R Z1089 u69 69) 85),(R u85 (R Z1089 u69 69) 85)⟩,⟨(R u104 Z1856 104),Z6491,(R u104 Z1856 104),(R u104 Z1856 104)⟩,⟨(R Z2883 u40 40),(R Z7343 u34 34),(R Z2883 u40 40),(R Z2883 u40 40)⟩⟩,⟨⟨Z560,(R (R Z4733 u8 8) u72 72),Z560,Z560⟩,⟨Z1208,(R Z5774 u36 36),Z1208,Z1208⟩,⟨(R u46 Z2332 46),Z6764,(R u46 Z2332 46),(R u46 Z2332 46)⟩,⟨(R u44 Z3072 44),(R Z7526 u34 34),(R u44 Z3072 44),(R u44 Z3072 44)⟩⟩,⟨⟨Z752,(R (R Z4825 u8 8) u72 72),Z752,Z752⟩,⟨(R u27 Z1402 27),Z6021,(R u27 Z1402 27),(R u27 Z1402 27)⟩,⟨Z2574,Z6900,Z2574,Z2574⟩,⟨Z3269,Z7852,Z3269,Z3269⟩⟩,⟨⟨Z918,Z5083,Z918,Z918⟩,⟨(R u27 Z1560 27),Z6235,(R u27 Z1560 27),(R u27 Z1560 27)⟩,⟨(R u37 Z2708 37),Z7070,(R u37 Z2708 37),(R u37 Z2708 37)⟩,Z3443⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3547,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u91 Z980 91),Z5178,(R u91 Z980 91),(R u91 Z980 91)⟩,⟨Z1621,(R Z6310 u34 34),Z1621,Z1621⟩,⟨Z2783,Z7115,Z2783,Z2783⟩⟩,⟨⟨(R Z321 u8 8),Z3830,(R Z321 u8 8),(R Z321 u8 8)⟩,⟨(R u85 Z1126 85),Z5463,(R u85 Z1126 85),(R u85 Z1126 85)⟩,⟨(R u104 (R (R Z2063 u72 72) u102 102) 104),(R Z6555 u34 34),(R u104 (R (R Z2063 u72 72) u102 102) 104),(R u104 (R (R Z2063 u72 72) u102 102) 104)⟩,⟨(R u104 Z2905 104),(R Z7401 u34 34),(R u104 Z2905 104),(R u104 Z2905 104)⟩⟩,⟨⟨Z644,(R (R Z4765 u8 8) u72 72),Z644,Z644⟩,⟨(R Z1250 u72 72),Z5851,(R Z1250 u72 72),(R Z1250 u72 72)⟩,⟨Z2415,Z6795,Z2415,Z2415⟩,⟨Z3158,(R Z7648 u34 34),Z3158,Z3158⟩⟩,⟨⟨Z780,(R (R (R Z4861 u8 8) u36 36) u72 72),Z780,Z780⟩,⟨(R u85 Z1487 85),(R Z6063 u34 34),(R u85 Z1487 85),(R u85 Z1487 85)⟩,⟨(R u99 Z2623 99),Z6947,(R u99 Z2623 99),(R u99 Z2623 99)⟩,Z3295⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3602,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1018,Z5320,Z1018,Z1018⟩,⟨Z1652,(R Z6361 u34 34),Z1652,Z1652⟩,⟨Z2827,Z7165,Z2827,Z2827⟩⟩,⟨⟨(R u65 Z450 65),Z3883,(R u65 Z450 65),(R u65 Z450 65)⟩,⟨Z1147,Z5498,Z1147,Z1147⟩,⟨(R u99 Z2207 99),Z6698,(R u99 Z2207 99),(R u99 Z2207 99)⟩,⟨(R u121 Z2943 121),Z7441,(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨(R u46 Z681 46),(R (R Z4784 u8 8) u72 72),(R u46 Z681 46),(R u46 Z681 46)⟩,⟨(R u74 Z1347 74),Z5969,(R u74 Z1347 74),(R u74 Z1347 74)⟩,⟨Z2445,Z6835,Z2445,Z2445⟩,⟨(R Z3205 u110 110),(R Z7695 u34 34),(R Z3205 u110 110),(R Z3205 u110 110)⟩⟩,⟨⟨Z819,(R (R Z4889 u8 8) u72 72),Z819,Z819⟩,⟨Z1528,Z6115,Z1528,Z1528⟩,⟨(R Z2670 u36 36),Z6987,(R Z2670 u36 36),(R Z2670 u36 36)⟩,Z3313⟩⟩,⟨⟨⟨(R u99 (R u65 Z129 65) 99),Z3743,(R u99 (R u65 Z129 65) 99),(R u99 (R u65 Z129 65) 99)⟩,⟨Z1037,(R Z5375 u36 36),Z1037,Z1037⟩,⟨(R u99 Z1811 99),(R Z6455 u34 34),(R u99 Z1811 99),(R u99 Z1811 99)⟩,⟨(R Z2858 u103 103),Z7308,(R Z2858 u103 103),(R Z2858 u103 103)⟩⟩,⟨⟨(R u74 Z511 74),(R Z4331 u36 36),(R u74 Z511 74),(R u74 Z511 74)⟩,⟨(R u85 Z1186 85),Z5736,(R u85 Z1186 85),(R u85 Z1186 85)⟩,⟨Z2276,Z6730,Z2276,Z2276⟩,⟨(R u121 Z2982 121),Z7501,(R u121 Z2982 121),(R u121 Z2982 121)⟩⟩,⟨⟨Z724,(R (R (R Z4803 u8 8) u36 36) u72 72),Z724,Z724⟩,⟨(R u91 Z1387 91),(R Z5991 u34 34),(R u91 Z1387 91),(R u91 Z1387 91)⟩,⟨(R Z2537 u97 97),Z6881,(R Z2537 u97 97),(R Z2537 u97 97)⟩,⟨Z3251,(R Z7763 u34 34),Z3251,Z3251⟩⟩,⟨⟨(R u85 (R u65 Z875 65) 85),(R Z5019 u36 36),(R u85 (R u65 Z875 65) 85),(R u85 (R u65 Z875 65) 85)⟩,⟨Z1545,Z6154,Z1545,Z1545⟩,⟨Z2691,Z7033,Z2691,Z2691⟩,Z3373⟩⟩,⟨⟨⟨(R Z193 u72 72),Z3787,(R Z193 u72 72),(R Z193 u72 72)⟩,⟨(R u85 (R Z1094 u69 69) 85),Z5401,(R u85 (R Z1094 u69 69) 85),(R u85 (R Z1094 u69 69) 85)⟩,⟨(R u37 Z1879 37),(R Z6495 u34 34),(R u37 Z1879 37),(R u37 Z1879 37)⟩,⟨Z2889,(R Z7357 u34 34),Z2889,Z2889⟩⟩,⟨⟨(R u44 Z583 44),(R (R Z4740 u8 8) u72 72),(R u44 Z583 44),(R u44 Z583 44)⟩,⟨Z1219,(R Z5780 u36 36),Z1219,Z1219⟩,⟨(R u46 (R Z2354 u38 38) 46),(R Z6769 u34 34),(R u46 (R Z2354 u38 38) 46),(R u46 (R Z2354 u38 38) 46)⟩,⟨Z3100,(R Z7530 u34 34),Z3100,Z3100⟩⟩,⟨⟨Z757,(R (R Z4831 u8 8) u72 72),Z757,Z757⟩,⟨(R u91 Z1424 91),Z6026,(R u91 Z1424 91),(R u91 Z1424 91)⟩,⟨Z2580,Z6921,Z2580,Z2580⟩,Z3273⟩,⟨⟨Z927,(R Z5092 u36 36),Z927,Z927⟩,⟨(R u27 Z1570 27),(R Z6254 u34 34),(R u27 Z1570 27),(R u27 Z1570 27)⟩,⟨(R u101 (R u85 Z2736 85) 101),Z7078,(R u101 (R u85 Z2736 85) 101),(R u101 (R u85 Z2736 85) 101)⟩,Z3463⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3472,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z933,Z5144,Z933,Z933⟩,⟨(R u91 Z1586 91),Z6286,(R u91 Z1586 91),(R u91 Z1586 91)⟩,⟨(R u101 (R u85 Z2746 85) 101),Z7084,(R u101 (R u85 Z2746 85) 101),(R u101 (R u85 Z2746 85) 101)⟩⟩,⟨⟨(R (R Z269 u8 8) u38 38),Z3811,(R (R Z269 u8 8) u38 38),(R (R Z269 u8 8) u38 38)⟩,⟨Z1109,Z5412,Z1109,Z1109⟩,⟨(R (R u37 Z1888 37) u38 38),Z6524,(R (R u37 Z1888 37) u38 38),(R (R u37 Z1888 37) u38 38)⟩,⟨Z2894,Z7388,Z2894,Z2894⟩⟩,⟨⟨(R u74 Z602 74),(R (R Z4749 u8 8) u72 72),(R u74 Z602 74),(R u74 Z602 74)⟩,⟨(R Z1227 u8 8),(R Z5787 u36 36),(R Z1227 u8 8),(R Z1227 u8 8)⟩,⟨Z2392,Z6778,Z2392,Z2392⟩,⟨(R u57 Z3112 57),Z7563,(R u57 Z3112 57),(R u57 Z3112 57)⟩⟩,⟨⟨Z765,(R (R Z4846 u8 8) u72 72),Z765,Z765⟩,⟨(R u91 Z1429 91),Z6040,(R u91 Z1429 91),(R u91 Z1429 91)⟩,⟨Z2585,Z6930,Z2585,Z2585⟩,Z3279⟩⟩,⟨⟨⟨(R (R (R u65 Z34 65) u69 69) u97 97),Z3564,(R (R (R u65 Z34 65) u69 69) u97 97),(R (R (R u65 Z34 65) u69 69) u97 97)⟩,⟨Z996,Z5187,Z996,Z996⟩,⟨Z1629,Z6335,Z1629,Z1629⟩,⟨Z2797,Z7124,Z2797,Z2797⟩⟩,⟨⟨(R (R (R Z348 u69 69) u72 72) u103 103),Z3841,(R (R (R Z348 u69 69) u72 72) u103 103),(R (R (R Z348 u69 69) u72 72) u103 103)⟩,⟨(R u85 Z1131 85),(R Z5471 u36 36),(R u85 Z1131 85),(R u85 Z1131 85)⟩,⟨(R u121 Z2102 121),(R Z6560 u34 34),(R u121 Z2102 121),(R u121 Z2102 121)⟩,⟨(R u121 Z2932 121),Z7410,(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨(R Z665 u69 69),(R (R Z4770 u8 8) u72 72),(R Z665 u69 69),(R Z665 u69 69)⟩,⟨(R u57 (R u27 Z1267 27) 57),Z5862,(R u57 (R u27 Z1267 27) 57),(R u57 (R u27 Z1267 27) 57)⟩,⟨Z2427,Z6804,Z2427,Z2427⟩,⟨(R u46 Z3174 46),Z7679,(R u46 Z3174 46),(R u46 Z3174 46)⟩⟩,⟨⟨(R Z799 u8 8),(R (R (R Z4867 u8 8) u36 36) u72 72),(R Z799 u8 8),(R Z799 u8 8)⟩,⟨Z1504,Z6090,Z1504,Z1504⟩,⟨Z2642,Z6956,Z2642,Z2642⟩,Z3301⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3616,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z1026,Z5333,Z1026,Z1026⟩,⟨Z1658,Z6383,Z1658,Z1658⟩,⟨Z2833,Z7170,Z2833,Z2833⟩⟩,⟨⟨(R u74 Z495 74),Z3892,(R u74 Z495 74),(R u74 Z495 74)⟩,⟨Z1157,(R Z5545 u36 36),Z1157,Z1157⟩,⟨(R u44 Z2226 44),Z6713,(R u44 Z2226 44),(R u44 Z2226 44)⟩,⟨(R u57 Z2955 57),(R Z7450 u34 34),(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩,⟨⟨(R u74 Z698 74),(R (R (R Z4789 u8 8) u36 36) u72 72),(R u74 Z698 74),(R u74 Z698 74)⟩,⟨(R u27 Z1364 27),Z5974,(R u27 Z1364 27),(R u27 Z1364 27)⟩,⟨(R u104 Z2469 104),(R Z6844 u34 34),(R u104 Z2469 104),(R u104 Z2469 104)⟩,⟨(R Z3210 u110 110),Z7726,(R Z3210 u110 110),(R Z3210 u110 110)⟩⟩,⟨⟨(R Z827 u72 72),(R (R Z4898 u8 8) u72 72),(R Z827 u72 72),(R Z827 u72 72)⟩,⟨Z1534,Z6127,Z1534,Z1534⟩,⟨Z2677,(R Z6996 u34 34),Z2677,Z2677⟩,Z3321⟩⟩,⟨⟨⟨(R (R Z164 u8 8) u36 36),Z3750,(R (R Z164 u8 8) u36 36),(R (R Z164 u8 8) u36 36)⟩,⟨(R u85 Z1069 85),(R Z5380 u36 36),(R u85 Z1069 85),(R u85 Z1069 85)⟩,⟨(R (R u99 (R Z1817 u97 97) 99) u103 103),Z6480,(R (R u99 (R Z1817 u97 97) 99) u103 103),(R (R u99 (R Z1817 u97 97) 99) u103 103)⟩,⟨Z2864,Z7332,Z2864,Z2864⟩⟩,⟨⟨(R u91 Z546 91),Z4659,(R u91 Z546 91),(R u91 Z546 91)⟩,⟨Z1193,Z5749,Z1193,Z1193⟩,⟨(R u37 Z2291 37),Z6737,(R u37 Z2291 37),(R u37 Z2291 37)⟩,⟨(R u121 (R u91 Z3029 91) 121),Z7510,(R u121 (R u91 Z3029 91) 121),(R u121 (R u91 Z3029 91) 121)⟩⟩,⟨⟨Z732,(R (R Z4811 u8 8) u72 72),Z732,Z732⟩,⟨(R u91 Z1392 91),Z6012,(R u91 Z1392 91),(R u91 Z1392 91)⟩,⟨Z2556,Z6889,Z2556,Z2556⟩,⟨Z3262,(R Z7768 u34 34),Z3262,Z3262⟩⟩,⟨⟨Z901,Z5033,Z901,Z901⟩,⟨Z1550,Z6164,Z1550,Z1550⟩,⟨Z2696,Z7056,Z2696,Z2696⟩,Z3382⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3489,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨(R u91 Z964 91),(R Z5154 u36 36),(R u91 Z964 91),(R u91 Z964 91)⟩,⟨(R u91 Z1596 91),Z6295,(R u91 Z1596 91),(R u91 Z1596 91)⟩,⟨(R Z2774 u38 38),Z7092,(R Z2774 u38 38),(R Z2774 u38 38)⟩⟩,⟨⟨Z290,Z3817,Z290,Z290⟩,⟨Z1113,Z5416,Z1113,Z1113⟩,⟨(R u37 Z1973 37),Z6532,(R u37 Z1973 37),(R u37 Z1973 37)⟩,⟨Z2898,Z7393,Z2898,Z2898⟩⟩,⟨⟨(R Z616 u108 108),(R (R Z4757 u8 8) u72 72),(R Z616 u108 108),(R Z616 u108 108)⟩,⟨Z1236,Z5820,Z1236,Z1236⟩,⟨Z2404,(R Z6783 u34 34),Z2404,Z2404⟩,⟨(R u121 Z3137 121),(R Z7633 u34 34),(R u121 Z3137 121),(R u121 Z3137 121)⟩⟩,⟨⟨Z771,(R (R Z4852 u8 8) u72 72),Z771,Z771⟩,⟨(R Z1473 u21 21),Z6048,(R Z1473 u21 21),(R Z1473 u21 21)⟩,⟨Z2589,Z6935,Z2589,Z2589⟩,Z3283⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3575,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1005,Z5191,Z1005,Z1005⟩,⟨Z1643,Z6342,Z1643,Z1643⟩,⟨(R Z2804 u102 102),(R Z7132 u34 34),(R Z2804 u102 102),(R Z2804 u102 102)⟩⟩,⟨⟨Z406,Z3866,Z406,Z406⟩,⟨Z1135,Z5489,Z1135,Z1135⟩,⟨Z2117,(R Z6568 u34 34),Z2117,Z2117⟩,⟨(R u121 Z2936 121),Z7430,(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩,⟨⟨(R Z670 u69 69),(R (R (R Z4774 u8 8) u36 36) u72 72),(R Z670 u69 69),(R Z670 u69 69)⟩,⟨(R u121 (R u91 Z1293 91) 121),Z5872,(R u121 (R u91 Z1293 91) 121),(R u121 (R u91 Z1293 91) 121)⟩,⟨(R Z2433 u103 103),Z6824,(R Z2433 u103 103),(R Z2433 u103 103)⟩,⟨Z3186,Z7684,Z3186,Z3186⟩⟩,⟨⟨Z806,(R (R Z4879 u8 8) u72 72),Z806,Z806⟩,⟨Z1513,Z6098,Z1513,Z1513⟩,⟨Z2652,(R Z6972 u34 34),Z2652,Z2652⟩,Z3305⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3666,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1030,Z5364,Z1030,Z1030⟩,⟨(R (R Z1759 u97 97) u102 102),Z6392,(R (R Z1759 u97 97) u102 102),(R (R Z1759 u97 97) u102 102)⟩,⟨Z2841,Z7295,Z2841,Z2841⟩⟩,⟨⟨(R u74 Z500 74),(R (R Z4023 u8 8) u72 72),(R u74 Z500 74),(R u74 Z500 74)⟩,⟨(R u85 Z1176 85),Z5601,(R u85 Z1176 85),(R u85 Z1176 85)⟩,⟨(R u44 Z2233 44),Z6719,(R u44 Z2233 44),(R u44 Z2233 44)⟩,⟨(R u121 Z2975 121),Z7480,(R u121 Z2975 121),(R u121 Z2975 121)⟩⟩,⟨⟨(R u74 Z703 74),(R (R Z4795 u8 8) u72 72),(R u74 Z703 74),(R u74 Z703 74)⟩,⟨(R u91 Z1379 91),Z5984,(R u91 Z1379 91),(R u91 Z1379 91)⟩,⟨(R (R Z2484 u108 108) u110 110),Z6874,(R (R Z2484 u108 108) u110 110),(R (R Z2484 u108 108) u110 110)⟩,⟨Z3233,Z7730,Z3233,Z3233⟩⟩,⟨⟨(R u1 Z833 1),(R (R Z4902 u8 8) u72 72),(R u1 Z833 1),(R u1 Z833 1)⟩,⟨Z1538,(R Z6131 u34 34),Z1538,Z1538⟩,⟨Z2684,(R Z7000 u34 34),Z2684,Z2684⟩,Z3351⟩⟩,⟨⟨⟨Z175,Z3756,Z175,Z175⟩,⟨(R u85 Z1077 85),Z5384,(R u85 Z1077 85),(R u85 Z1077 85)⟩,⟨(R u104 (R u99 Z1850 99) 104),Z6488,(R u104 (R u99 Z1850 99) 104),(R u104 (R u99 Z1850 99) 104)⟩,⟨Z2872,Z7340,Z2872,Z2872⟩⟩,⟨⟨(R u91 Z555 91),Z4715,(R u91 Z555 91),(R u91 Z555 91)⟩,⟨Z1203,(R Z5770 u36 36),Z1203,Z1203⟩,⟨(R u101 Z2320 101),Z6745,(R u101 Z2320 101),(R u101 Z2320 101)⟩,⟨Z3052,Z7518,Z3052,Z3052⟩⟩,⟨⟨Z749,(R (R Z4819 u8 8) u72 72),Z749,Z749⟩,⟨(R u27 Z1398 27),Z6016,(R u27 Z1398 27),(R u27 Z1398 27)⟩,⟨Z2570,Z6897,Z2570,Z2570⟩,⟨Z3266,Z7847,Z3266,Z3266⟩⟩,⟨⟨Z908,(R Z5078 u36 36),Z908,Z908⟩,⟨(R u27 Z1554 27),Z6168,(R u27 Z1554 27),(R u27 Z1554 27)⟩,⟨Z2700,Z7065,Z2700,Z2700⟩,Z3388⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3508,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R u91 Z973 91),Z5175,(R u91 Z973 91),(R u91 Z973 91)⟩,⟨Z1614,Z6306,Z1614,Z1614⟩,⟨(R Z2779 u38 38),(R Z7108 u34 34),(R Z2779 u38 38),(R Z2779 u38 38)⟩⟩,⟨⟨(R (R (R Z297 u69 69) u72 72) u102 102),Z3823,(R (R (R Z297 u69 69) u72 72) u102 102),(R (R (R Z297 u69 69) u72 72) u102 102)⟩,⟨(R u85 Z1123 85),Z5440,(R u85 Z1123 85),(R u85 Z1123 85)⟩,⟨(R u104 (R (R (R Z2059 u72 72) u102 102) u103 103) 104),(R Z6552 u34 34),(R u104 (R (R (R Z2059 u72 72) u102 102) u103 103) 104),(R u104 (R (R (R Z2059 u72 72) u102 102) u103 103) 104)⟩,⟨(R u104 Z2902 104),Z7397,(R u104 Z2902 104),(R u104 Z2902 104)⟩⟩,⟨⟨Z640,(R (R Z4761 u8 8) u72 72),Z640,Z640⟩,⟨Z1245,Z5848,Z1245,Z1245⟩,⟨Z2411,Z6791,Z2411,Z2411⟩,⟨(R u121 Z3144 121),Z7641,(R u121 Z3144 121),(R u121 Z3144 121)⟩⟩,⟨⟨Z775,(R (R Z4858 u8 8) u72 72),Z775,Z775⟩,⟨(R u85 Z1481 85),Z6060,(R u85 Z1481 85),(R u85 Z1481 85)⟩,⟨Z2593,Z6943,Z2593,Z2593⟩,Z3290⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3589,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1009,Z5261,Z1009,Z1009⟩,⟨Z1647,Z6354,Z1647,Z1647⟩,⟨Z2815,(R Z7136 u34 34),Z2815,Z2815⟩⟩,⟨⟨(R u74 (R u65 Z437 65) 74),Z3880,(R u74 (R u65 Z437 65) 74),(R u74 (R u65 Z437 65) 74)⟩,⟨Z1139,Z5494,Z1139,Z1139⟩,⟨(R u74 Z2163 74),Z6690,(R u74 Z2163 74),(R u74 Z2163 74)⟩,⟨(R u121 Z2940 121),(R Z7434 u34 34),(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨(R u46 Z675 46),(R (R Z4781 u8 8) u72 72),(R u46 Z675 46),(R u46 Z675 46)⟩,⟨(R Z1330 u10 10),Z5960,(R Z1330 u10 10),(R Z1330 u10 10)⟩,⟨(R u46 Z2439 46),Z6828,(R u46 Z2439 46),(R u46 Z2439 46)⟩,⟨Z3197,(R Z7692 u34 34),Z3197,Z3197⟩⟩,⟨⟨Z813,(R (R Z4886 u8 8) u72 72),Z813,Z813⟩,⟨Z1521,Z6112,Z1521,Z1521⟩,⟨Z2660,Z6980,Z2660,Z2660⟩,Z3310⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3727,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z1034,Z5370,Z1034,Z1034⟩,⟨(R (R Z1763 u97 97) u102 102),Z6452,(R (R Z1763 u97 97) u102 102),(R (R Z1763 u97 97) u102 102)⟩,⟨(R Z2855 u103 103),Z7304,(R Z2855 u103 103),(R Z2855 u103 103)⟩⟩,⟨⟨(R u74 Z508 74),(R Z4215 u36 36),(R u74 Z508 74),(R u74 Z508 74)⟩,⟨Z1181,Z5728,Z1181,Z1181⟩,⟨(R u44 Z2242 44),Z6727,(R u44 Z2242 44),(R u44 Z2242 44)⟩,⟨(R u121 Z2979 121),Z7485,(R u121 Z2979 121),(R u121 Z2979 121)⟩⟩,⟨⟨Z711,(R (R Z4799 u8 8) u72 72),Z711,Z711⟩,⟨(R u91 Z1383 91),Z5988,(R u91 Z1383 91),(R u91 Z1383 91)⟩,⟨(R u121 Z2523 121),Z6878,(R u121 Z2523 121),(R u121 Z2523 121)⟩,⟨Z3245,(R Z7760 u34 34),Z3245,Z3245⟩⟩,⟨⟨(R u85 (R u65 Z862 65) 85),Z4957,(R u85 (R u65 Z862 65) 85),(R u85 (R u65 Z862 65) 85)⟩,⟨Z1542,Z6151,Z1542,Z1542⟩,⟨Z2688,Z7030,Z2688,Z2688⟩,Z3357⟩⟩,⟨⟨⟨(R Z190 u72 72),Z3776,(R Z190 u72 72),(R Z190 u72 72)⟩,⟨(R u85 (R Z1091 u69 69) 85),Z5397,(R u85 (R Z1091 u69 69) 85),(R u85 (R Z1091 u69 69) 85)⟩,⟨(R u104 Z1857 104),Z6492,(R u104 Z1857 104),(R u104 Z1857 104)⟩,⟨Z2886,Z7349,Z2886,Z2886⟩⟩,⟨⟨Z565,(R (R Z4735 u8 8) u72 72),Z565,Z565⟩,⟨Z1210,(R Z5775 u36 36),Z1210,Z1210⟩,⟨(R u46 (R Z2350 u38 38) 46),Z6765,(R u46 (R Z2350 u38 38) 46),(R u46 (R Z2350 u38 38) 46)⟩,⟨Z3074,(R Z7527 u34 34),Z3074,Z3074⟩⟩,⟨⟨Z753,(R (R Z4826 u8 8) u72 72),Z753,Z753⟩,⟨(R u91 Z1421 91),Z6022,(R u91 Z1421 91),(R u91 Z1421 91)⟩,⟨Z2577,Z6917,Z2577,Z2577⟩,Z3270⟩,⟨⟨Z922,Z5084,Z922,Z922⟩,⟨(R u27 Z1564 27),Z6236,(R u27 Z1564 27),(R u27 Z1564 27)⟩,⟨(R u101 Z2729 101),Z7071,(R u101 Z2729 101),(R u101 Z2729 101)⟩,Z3446⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3548,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u91 Z982 91),Z5179,(R u91 Z982 91),(R u91 Z982 91)⟩,⟨Z1622,(R Z6311 u34 34),Z1622,Z1622⟩,⟨Z2784,Z7116,Z2784,Z2784⟩⟩,⟨⟨(R Z322 u8 8),Z3833,(R Z322 u8 8),(R Z322 u8 8)⟩,⟨(R u85 Z1127 85),(R Z5467 u36 36),(R u85 Z1127 85),(R u85 Z1127 85)⟩,⟨(R u57 Z2074 57),(R Z6556 u34 34),(R u57 Z2074 57),(R u57 Z2074 57)⟩,⟨Z2907,Z7406,Z2907,Z2907⟩⟩,⟨⟨Z647,(R (R Z4766 u8 8) u72 72),Z647,Z647⟩,⟨(R Z1251 u72 72),Z5857,(R Z1251 u72 72),(R Z1251 u72 72)⟩,⟨Z2418,(R Z6796 u34 34),Z2418,Z2418⟩,⟨(R u46 Z3166 46),(R Z7649 u34 34),(R u46 Z3166 46),(R u46 Z3166 46)⟩⟩,⟨⟨Z783,(R (R (R Z4862 u8 8) u36 36) u72 72),Z783,Z783⟩,⟨(R u85 Z1493 85),(R Z6064 u34 34),(R u85 Z1493 85),(R u85 Z1493 85)⟩,⟨(R u99 Z2626 99),Z6948,(R u99 Z2626 99),(R u99 Z2626 99)⟩,Z3296⟩⟩,⟨⟨⟨(R u74 (R u65 Z69 65) 74),Z3603,(R u74 (R u65 Z69 65) 74),(R u74 (R u65 Z69 65) 74)⟩,⟨Z1019,Z5321,Z1019,Z1019⟩,⟨Z1653,(R Z6362 u34 34),Z1653,Z1653⟩,⟨Z2828,Z7166,Z2828,Z2828⟩⟩,⟨⟨(R u74 Z486 74),Z3886,(R u74 Z486 74),(R u74 Z486 74)⟩,⟨Z1148,Z5500,Z1148,Z1148⟩,⟨(R u99 Z2211 99),Z6702,(R u99 Z2211 99),(R u99 Z2211 99)⟩,⟨(R u121 Z2944 121),Z7442,(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨Z685,(R (R Z4785 u8 8) u72 72),Z685,Z685⟩,⟨Z1348,Z5970,Z1348,Z1348⟩,⟨(R u46 (R u44 Z2447 44) 46),Z6836,(R u46 (R u44 Z2447 44) 46),(R u46 (R u44 Z2447 44) 46)⟩,⟨Z3206,(R Z7696 u34 34),Z3206,Z3206⟩⟩,⟨⟨Z822,(R (R Z4890 u8 8) u72 72),Z822,Z822⟩,⟨Z1529,Z6122,Z1529,Z1529⟩,⟨(R Z2672 u36 36),Z6988,(R Z2672 u36 36),(R Z2672 u36 36)⟩,Z3314⟩⟩,⟨⟨⟨(R u99 (R u65 Z130 65) 99),Z3745,(R u99 (R u65 Z130 65) 99),(R u99 (R u65 Z130 65) 99)⟩,⟨Z1038,(R Z5376 u36 36),Z1038,Z1038⟩,⟨(R (R u99 (R Z1812 u97 97) 99) u103 103),(R Z6456 u34 34),(R (R u99 (R Z1812 u97 97) 99) u103 103),(R (R u99 (R Z1812 u97 97) 99) u103 103)⟩,⟨Z2859,(R Z7310 u34 34),Z2859,Z2859⟩⟩,⟨⟨(R u27 Z518 27),(R Z4475 u36 36),(R u27 Z518 27),(R u27 Z518 27)⟩,⟨(R u85 Z1187 85),Z5737,(R u85 Z1187 85),(R u85 Z1187 85)⟩,⟨(R u46 (R u37 Z2278 37) 46),Z6732,(R u46 (R u37 Z2278 37) 46),(R u46 (R u37 Z2278 37) 46)⟩,⟨(R u57 (R u27 Z3003 27) 57),(R Z7502 u34 34),(R u57 (R u27 Z3003 27) 57),(R u57 (R u27 Z3003 27) 57)⟩⟩,⟨⟨Z726,(R (R Z4806 u8 8) u72 72),Z726,Z726⟩,⟨(R u91 Z1388 91),(R Z5992 u34 34),(R u91 Z1388 91),(R u91 Z1388 91)⟩,⟨Z2541,Z6882,Z2541,Z2541⟩,⟨Z3257,(R Z7764 u34 34),Z3257,Z3257⟩⟩,⟨⟨Z883,Z5021,Z883,Z883⟩,⟨Z1546,Z6155,Z1546,Z1546⟩,⟨Z2692,Z7034,Z2692,Z2692⟩,Z3375⟩⟩,⟨⟨⟨(R u37 (R u1 Z201 1) 37),Z3789,(R u37 (R u1 Z201 1) 37),(R u37 (R u1 Z201 1) 37)⟩,⟨Z1095,Z5402,Z1095,Z1095⟩,⟨(R u37 Z1880 37),Z6514,(R u37 Z1880 37),(R u37 Z1880 37)⟩,⟨Z2890,(R Z7358 u34 34),Z2890,Z2890⟩⟩,⟨⟨(R u44 Z585 44),(R (R (R Z4741 u8 8) u36 36) u72 72),(R u44 Z585 44),(R u44 Z585 44)⟩,⟨(R Z1222 u8 8),(R Z5783 u36 36),(R Z1222 u8 8),(R Z1222 u8 8)⟩,⟨(R u46 (R Z2355 u38 38) 46),Z6774,(R u46 (R Z2355 u38 38) 46),(R u46 (R Z2355 u38 38) 46)⟩,⟨(R Z3101 u108 108),Z7557,(R Z3101 u108 108),(R Z3101 u108 108)⟩⟩,⟨⟨Z758,(R (R Z4834 u8 8) u72 72),Z758,Z758⟩,⟨(R u91 Z1425 91),Z6028,(R u91 Z1425 91),(R u91 Z1425 91)⟩,⟨Z2581,(R Z6922 u34 34),Z2581,Z2581⟩,Z3274⟩,⟨⟨Z929,Z5094,Z929,Z929⟩,⟨(R u27 Z1572 27),(R Z6256 u34 34),(R u27 Z1572 27),(R u27 Z1572 27)⟩,⟨(R u101 Z2738 101),Z7079,(R u101 Z2738 101),(R u101 Z2738 101)⟩,Z3465⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p37809 ok37809)
