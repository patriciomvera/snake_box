import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H3_R1_H3_R1_H2_R1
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
private def s16703 : Store4 := (node (node (node (node (node (node (lf 548871) (lf 8781641049076476379150) (lf 548871) (lf 548871)) (node (lf 12953575611) (lf 9445777915210640457808) (lf 12953575611) (lf 12953575611)) (lf 16712114405) (lf 109963645943866)) (node (node (lf 4093911069) (lf 114362363281476) (lf 4093911069) (lf 4093911069)) (lf 1958031) (lf 70927023808609) (lf 1112510063769780238)) (node (node (lf 22542605918217) (lf 8117450185926272122912) (lf 22542605918217) (lf 22542605918217)) (lf 53332690051153) (lf 3424567) (lf 1062958371697426502)) (node (node (lf 516147) (lf 1044943972181000234) (lf 516147) (lf 516147)) (lf 1908841) (lf 1143997876692451352) (lf 8560280116893024223240))) (node (node (node (lf 145137145552902) (lf 120956614574106) (lf 145137145552902) (lf 145137145552902)) (lf 12953559225) (lf 2023639) (lf 9298276011418640646208)) (node (node (lf 52231030448159) (lf 130855843250256) (lf 52231030448159) (lf 52231030448159)) (lf 51132995625029) (lf 141304359002361) (lf 16577511494)) (node (node (lf 3154468899) (lf 9445777888822361391136) (lf 3154468899) (lf 3154468899)) (lf 8657838113) (lf 3227975) (lf 8559928836122088685576)) (node (node (lf 1368215) (lf 1071984262045827114) (lf 1368215) (lf 1368215)) (lf 136904835899561) (lf 109961632677916) (lf 120955809267726))) (node (node (node (lf 1712289) (lf 140748226822176) (lf 1712289) (lf 1712289)) (lf 125357748953220) (lf 70926889361469) (lf 126457259884646)) (node (node (lf 10805829789) (lf 936833390257455130) (lf 10805829789) (lf 10805829789)) (lf 8120967255) (lf 3326217) (lf 87964353118240)) (node (node (lf 61026049777679) (lf 8117450188125295378468) (lf 61026049777679) (lf 61026049777679)) (lf 126459139874978) (lf 3277149) (lf 130851011411976)) (node (node (lf 138001528627387) (lf 8191291225207982391364) (lf 138001528627387) (lf 138001528627387)) (lf 1957999) (lf 900818892795314216) (lf 7231862345302922264590))) (node (node (node (lf 2214797321) (lf 14764703786) (lf 2214797321) (lf 2214797321)) (lf 1044949476249747652) (lf 70927023726687) (lf 1117018059967430756)) (node (node (lf 125905424130211) (lf 8781388857392947822624) (lf 125905424130211) (lf 125905424130211)) (lf 139103322218709) (lf 3277089) (lf 127555362160682)) (node (node (lf 417827) (lf 9445804912619148918820) (lf 417827) (lf 417827)) (lf 134706081079461) (lf 3187075) (lf 999873890375516168)) (node (node (lf 4094074909) (lf 8117504250012521594950) (lf 4094074909) (lf 4094074909)) (lf 70926084153425) (lf 1008901981559586862) (lf 7231970431693979353102)))) (node (node (node (node (lf 1335443) (lf 8707908115977032499214) (lf 1335443) (lf 1335443)) (node (lf 12819325103) (lf 8781650099156684619868) (lf 12819325103) (lf 12819325103)) (lf 16980549845) (lf 1144016568390123578)) (node (node (lf 121506840682651) (lf 129755526299716) (lf 121506840682651) (lf 121506840682651)) (lf 22549495889) (lf 70927023611969) (lf 12013797408)) (node (node (lf 57727112224777) (lf 8781532972581023940640) (lf 57727112224777) (lf 57727112224777)) (lf 8657838175) (lf 3326265) (lf 1071971067906097203)) (node (node (lf 974871) (lf 999913472794427434) (lf 974871) (lf 974871)) (lf 66528037642343) (lf 8486258964412544385052) (lf 9445732839631948070920))) (node (node (node (lf 7379454317793297612932) (lf 140747824168986) (lf 7379454317793297612932) (lf 7379454317793297612932)) (lf 17248559289) (lf 141303956185273) (lf 116561655234644)) (node (node (lf 86441664369572614550798358) (lf 129757136912476) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (lf 120960574963908) (lf 1157564759124410560) (lf 14764925020)) (node (node (lf 4093992997) (lf 891802890870800420) (lf 4093992997) (lf 4093992997)) (lf 123710025212065) (lf 3195211) (lf 84671522357256)) (node (node (lf 3825541145) (lf 8117450201319434911804) (lf 3825541145) (lf 3825541145)) (lf 1117020815994978472) (lf 9371954881531346681884) (lf 130851414065166))) (node (node (node (lf 14161240211) (lf 108862657576996) (lf 14161240211) (lf 14161240211)) (lf 1468229559387742274) (lf 139105067180253) (lf 1144050658216755320)) (node (node (lf 15100813469) (lf 8117504225823265783834) (lf 15100813469) (lf 15100813469)) (lf 8120868889) (lf 3326221) (lf 846766893926080548)) (node (node (lf 16040452263) (lf 8191246171619522560036) (lf 16040452263) (lf 16040452263)) (lf 64328477483077) (lf 3514795) (lf 8707583853505326350344)) (node (node (lf 1126004372998078618) (lf 8191345268403510935620) (lf 1126004372998078618) (lf 1126004372998078618)) (lf 13503584177088541573222) (lf 1026930677478359080) (lf 8191093037137563779086))) (node (node (node (lf 101165338640520) (lf 15972810794) (lf 101165338640520) (lf 101165338640520)) (lf 1044949476249747592) (lf 141304358887615) (lf 1144052852273938544)) (node (node (lf 810740302977712260) (lf 891800691847544864) (lf 810740302977712260) (lf 810740302977712260)) (lf 123160135106716) (lf 3195179) (lf 882808889044140092)) (node (node (lf 1466531) (lf 1071960072789655594) (lf 1466531) (lf 1466531)) (lf 1892455) (lf 3359103) (lf 1152996279987814408)) (node (node (lf 106115557138589) (lf 8560280150977884684358) (lf 106115557138589) (lf 106115557138589)) (lf 2007267) (lf 864790092018352180) (lf 8117450176030667472910)))) (node (node (node (node (lf 13221798021) (lf 9445795893325266255886) (lf 13221798021) (lf 13221798021)) (node (lf 17114325151) (lf 9445777921807710224476) (lf 17114325151) (lf 17114325151)) (lf 16443416757) (lf 1117002671636545600)) (node (node (lf 120958896832669) (lf 120959567364166) (lf 120958896832669) (lf 120958896832669)) (lf 1712329) (lf 70926889525313) (lf 2023466)) (node (node (lf 92919941079177) (lf 8560226086891635212320) (lf 92919941079177) (lf 92919941079177)) (lf 70925010329633) (lf 3440961) (lf 1062977062656868403)) (node (node (lf 1515687) (lf 999920069864292394) (lf 1515687) (lf 1515687)) (lf 62129454227497) (lf 7084360458003596869660) (lf 84671925010446))) (node (node (node (lf 148437156880390) (lf 107762877497376) (lf 148437156880390) (lf 148437156880390)) (lf 565315) (lf 1121531563521933496) (lf 1117010368754810966)) (node (node (lf 8191210140627843072142) (lf 129757271130206) (lf 8191210140627843072142) (lf 8191210140627843072142)) (lf 6376054855) (lf 3227907) (lf 15838576691)) (node (node (lf 499749) (lf 1044925280483098660) (lf 499749) (lf 499749)) (lf 1153045214564942032) (lf 3244369) (lf 103363220307976)) (node (node (lf 12416622745) (lf 8117459208518689669180) (lf 12416622745) (lf 12416622745)) (lf 1941613) (lf 9150620974244193681436) (lf 720654008523685902))) (node (node (node (lf 10268893331) (lf 127554355527716) (lf 10268893331) (lf 10268893331)) (lf 15503909063) (lf 141304224653501) (lf 1117015860944175200)) (node (node (lf 1335331) (lf 738678302637850656) (lf 1335331) (lf 1335331)) (lf 6241869851) (lf 3260687) (lf 1062939679999754276)) (node (node (lf 1071961176664227982) (lf 8191291207615796346916) (lf 1071961176664227982) (lf 1071961176664227982)) (lf 130307497681093) (lf 3195245) (lf 7674584199774221926408)) (node (node (lf 68723839311931) (lf 9445723865418042146884) (lf 68723839311931) (lf 68723839311931)) (lf 139654017630382) (lf 1008898683024703528) (lf 891790796242894862))) (node (node (node (lf 86871888846994) (lf 114361826410556) (lf 86871888846994) (lf 86871888846994)) (lf 1827025) (lf 9445881521099733975230) (lf 98415417835528)) (node (node (lf 1026919682362613892) (lf 1044923081459843104) (lf 1026919682362613892) (lf 1026919682362613892)) (lf 1826911) (lf 3408175) (lf 990899678147739716)) (node (node (lf 103916265447589) (lf 999906875724562474) (lf 103916265447589) (lf 103916265447589)) (lf 131407277777123) (lf 13422690371) (lf 8117450172732132589576)) (node (node (lf 1135012671898730676) (lf 8781713137456840015942) (lf 1135012671898730676) (lf 1135012671898730676)) (lf 2056403) (lf 109963243290676) (lf 8781532962685419290638)))) (node (node (node (node (lf 4764852231) (lf 103364428267546) (lf 4764852231) (lf 4764852231)) (node (lf 11806492703664705601592) (lf 8781713150650979549278) (lf 11806492703664705601592) (lf 11806492703664705601592)) (lf 974935) (lf 9371954901322555981888)) (node (node (lf 18144022421519) (lf 120960238452816) (lf 18144022421519) (lf 18144022421519)) (lf 14430150867) (lf 70926084087873) (lf 13153894451)) (node (node (lf 101716168319113) (lf 8781641058972081029152) (lf 101716168319113) (lf 101716168319113)) (lf 70925010313297) (lf 3227973) (lf 1153052355081388083)) (node (node (lf 1466519) (lf 1044957166320730154) (lf 1466519) (lf 1466519)) (lf 13282160193960349040680) (lf 837755300114546716) (lf 103363622961166))) (node (node (node (lf 1319055) (lf 122056528871456) (lf 1319055) (lf 1319055)) (lf 178126521409602) (lf 17114833147) (lf 1144037464077221984)) (node (node (lf 53328528793629) (lf 130857722298476) (lf 53328528793629) (lf 53328528793629)) (lf 1108007568553853078) (lf 3178761) (lf 15972810803)) (node (node (lf 1433647) (lf 8117414159328276348964) (lf 1433647) (lf 1433647)) (lf 7181492323) (lf 3424597) (lf 120955406614536)) (node (node (lf 16711622825) (lf 8781695117560772362300) (lf 16711622825) (lf 16711622825)) (lf 16913375460) (lf 109961766895646) (lf 8117288046444081840142))) (node (node (node (lf 14429708439) (lf 12616957994) (lf 14429708439) (lf 14429708439)) (lf 110514274869385) (lf 139104664395965) (lf 9372063005305799114848)) (node (node (lf 3557072931) (lf 8117306070738196004896) (lf 3557072931) (lf 3557072931)) (lf 53332555767837) (lf 3424531) (lf 103366105989162)) (node (node (lf 1581225) (lf 8191345250811324891172) (lf 1581225) (lf 1581225)) (lf 130307766132901) (lf 3424627) (lf 846751500763217928)) (node (node (lf 68723570860061) (lf 8781695121958818873412) (lf 68723570860061) (lf 68723570860061)) (lf 62129856913489) (lf 9150611973642008690728) (lf 1044913185855193102))) (node (node (node (lf 1286173) (lf 129754989428796) (lf 1286173) (lf 1286173)) (lf 1958087) (lf 70927023841401) (lf 12013649934)) (node (node (lf 15503532199) (lf 7231970441589584003104) (lf 15503532199) (lf 15503532199)) (lf 12913288357932669026390) (lf 3391797) (lf 1112503470458011718)) (node (node (lf 1098979476296319140) (lf 1153029265336860714) (lf 1098979476296319140) (lf 1098979476296319140)) (lf 9076870068535266394278) (lf 1008916277895102488) (lf 8560181037701221892104)) (node (node (lf 1564735) (lf 8707854109065387671632) (lf 1564735) (lf 1564735)) (lf 8121131061) (lf 1135006070466281524) (lf 9445669792535699652622))))) (node (node (node (node (node (lf 1161964990027153414) (lf 9445723835731228196878) (lf 1161964990027153414) (lf 1161964990027153414)) (node (lf 12953575599) (lf 9445804936808404729936) (lf 12953575599) (lf 12953575599)) (lf 16712114389) (lf 1008908578629353530)) (node (node (lf 6241394717) (lf 120959433146436) (lf 6241394717) (lf 6241394717)) (lf 1712209) (lf 70927023808577) (lf 1062947927880466446)) (node (node (lf 57727112241161) (lf 8191237162221244547104) (lf 57727112241161) (lf 57727112241161)) (lf 70925010329693) (lf 3473719) (lf 1071965570347876403)) (node (node (lf 417831) (lf 1062958370958917674) (lf 417831) (lf 417831)) (lf 62129454243941) (lf 6862945485923151052828) (lf 8781641045777941495816))) (node (node (node (lf 145138219294726) (lf 127553684439066) (lf 145138219294726) (lf 145138219294726)) (lf 12953559201) (lf 8658034793) (lf 9372062987713613070400)) (node (node (lf 52228882915343) (lf 140751448047696) (lf 52228882915343) (lf 52228882915343)) (lf 6241820741) (lf 141304359002305) (lf 13960110160)) (node (node (lf 3959808043) (lf 8781713116566119088160) (lf 3959808043) (lf 3959808043)) (lf 70925010214945) (lf 3293511) (lf 8707502788712033533960)) (node (node (lf 9076653869361316282518) (lf 1071986461069115434) (lf 9076653869361316282518) (lf 9076653869361316282518)) (lf 136904835670185) (lf 1117002669220626460) (lf 122055320911886))) (node (node (node (lf 114359947870344) (lf 11006197796) (lf 114359947870344) (lf 114359947870344)) (lf 1026937276696404100) (lf 114852675792889672658288700) (lf 1117019164847833190)) (node (node (lf 106113677910173) (lf 999883785980166170) (lf 106113677910173) (lf 106113677910173)) (lf 6510272537) (lf 3178765) (lf 882793492458659872)) (node (node (lf 61027123585039) (lf 8191237164420267802660) (lf 61027123585039) (lf 61027123585039)) (lf 1876069) (lf 3342685) (lf 6051252706886319079432)) (node (node (lf 138001394393243) (lf 8560226106682844512324) (lf 138001394393243) (lf 138001394393243)) (lf 62129856897071) (lf 900825489865179176) (lf 7305649321597894688782))) (node (node (node (lf 3825410057) (lf 14898937898) (lf 3825410057) (lf 3825410057)) (lf 936859236700815496) (lf 115457138711704186634616894) (lf 1117019159479058534)) (node (node (lf 125906229469349) (lf 9445471644047699640352) (lf 125906229469349) (lf 125906229469349)) (lf 139103322218653) (lf 3375401) (lf 130849266098218)) (node (node (lf 417811) (lf 882808885621522474) (lf 417811) (lf 417811)) (lf 130307497435301) (lf 3219847) (lf 1044909887320309768)) (node (node (lf 8389107741) (lf 8560226107782356140102) (lf 8389107741) (lf 8389107741)) (lf 1007733) (lf 9371954891426951331886) (lf 8117414147233648443406)))) (node (node (node (node (lf 89070240841860) (lf 8781695092272004923406) (lf 89070240841860) (lf 89070240841860)) (node (lf 12819325087) (lf 9445732885811436437596) (lf 12819325087) (lf 12819325087)) (lf 16980549813) (lf 954873085050912832)) (node (node (lf 121508719730843) (lf 130855037943876) (lf 121508719730843) (lf 121508719730843)) (lf 184725470445649) (lf 70926889590897) (lf 12013830180)) (node (node (lf 57728185999369) (lf 9445615759235775758368) (lf 57728185999369) (lf 57728185999369)) (lf 6510338081) (lf 3391803) (lf 1044956071842349148)) (node (node (lf 93696104730989123072213014) (lf 1044949469739221034) (lf 93696104730989123072213014) (lf 93696104730989123072213014)) (lf 62129454243881) (lf 756690506821730332) (lf 8707908112678497615880))) (node (node (node (lf 2195484) (lf 90170691190816) (lf 2195484) (lf 2195484)) (lf 141300197695649) (lf 1153058410315284712) (lf 1117009269243183188)) (node (node (lf 88521357615255) (lf 130856648556636) (lf 88521357615255) (lf 88521357615255)) (lf 134155184283858) (lf 1157564759124213952) (lf 14899634270)) (node (node (lf 352293) (lf 936838887815594020) (lf 352293) (lf 352293)) (lf 141302345490593) (lf 3244363) (lf 87970057289736)) (node (node (lf 94300641436780481642561560) (lf 8560172059089269456956) (lf 94300641436780481642561560) (lf 94300641436780481642561560)) (lf 7449976939) (lf 1026906484464451612) (lf 140747018862606))) (node (node (node (lf 2080579607) (lf 114360215797796) (lf 2080579607) (lf 2080579607)) (lf 1468220762288046086) (lf 139105067180221) (lf 1144030862041284692)) (node (node (lf 15100813465) (lf 8191291202118238208026) (lf 15100813465) (lf 15100813465)) (lf 8120967193) (lf 3162383) (lf 936838887815667748)) (node (node (lf 12819226767) (lf 8707755005684329529380) (lf 12819226767) (lf 12819226767)) (lf 57731139018789) (lf 3391845) (lf 738665108498317320)) (node (node (lf 1548349) (lf 8560280149878373056580) (lf 1548349) (lf 1548349)) (lf 13503521126143666995246) (lf 1035937876733116456) (lf 8707601871202370748430))) (node (node (node (lf 17044376608787) (lf 17180917802) (lf 17044376608787) (lf 17044376608787)) (lf 1044949476249731208) (lf 141304358756543) (lf 9372081032898448162936)) (node (node (lf 1026919682362613922) (lf 936836688792338464) (lf 1026919682362613922) (lf 1026919682362613922)) (lf 1135030266232471708) (lf 3375405) (lf 990895278289027123)) (node (node (lf 1466515) (lf 891820483057057834) (lf 1466515) (lf 1466515)) (lf 61029942616135) (lf 3383707) (lf 7231970428395444469768)) (node (node (lf 139101174472885) (lf 8781641079862801956934) (lf 139101174472885) (lf 139101174472885)) (lf 2007251) (lf 954873084245606452) (lf 8191237152325639897102)))) (node (node (node (node (lf 1006706695) (lf 9445804900524521013262) (lf 1006706695) (lf 1006706695)) (node (lf 1581121) (lf 8781713149551467921500) (lf 1581121) (lf 1581121)) (lf 991351) (lf 1008911877164236864)) (node (node (lf 1302559) (lf 127556637229126) (lf 1302559) (lf 1302559)) (lf 1843409) (lf 70926621089889) (lf 12616958003)) (node (node (lf 12416524453) (lf 8707800039481580060704) (lf 12416524453) (lf 12416524453)) (lf 6510321745) (lf 3547567) (lf 1062977063395098728)) (node (node (lf 1515671) (lf 1044956066809085994) (lf 1515671) (lf 1515671)) (lf 66527500738601) (lf 900818891990007836) (lf 87970459942926))) (node (node (node (lf 148437157003279) (lf 108862389141536) (lf 148437157003279) (lf 148437157003279)) (lf 581699) (lf 1153058410315186360) (lf 1035951073020133472)) (node (node (lf 1318945) (lf 130856782774366) (lf 1318945) (lf 1318945)) (lf 5839052823) (lf 3318163) (lf 15839158380)) (node (node (lf 892965) (lf 1071946878649974820) (lf 892965) (lf 892965)) (lf 9445746397716005126304) (lf 3260753) (lf 107761266884616)) (node (node (lf 16711622837) (lf 8560280145480326545468) (lf 16711622837) (lf 16711622837)) (lf 7584194661) (lf 1116978477548830748) (lf 6936696425724523053070))) (node (node (node (lf 10268893319) (lf 129753378816036) (lf 10268893319) (lf 10268893319)) (lf 1035945575462789254) (lf 141304224522429) (lf 1135030259722092640)) (node (node (lf 11208532131) (lf 6936714450018637217824) (lf 11208532131) (lf 11208532131)) (lf 1810525) (lf 3293455) (lf 1071946878650048548)) (node (node (lf 12953444521) (lf 8560226089090658467876) (lf 12953444521) (lf 12953444521)) (lf 130307497681061) (lf 3285391) (lf 8191093033839028895752)) (node (node (lf 4094124085) (lf 8560289157077627813956) (lf 4094124085) (lf 4094124085)) (lf 62129856946281) (lf 9371954888128416448552) (lf 936826793187688462))) (node (node (node (lf 102265185861787) (lf 120958896275516) (lf 102265185861787) (lf 102265185861787)) (lf 1958097) (lf 9445881518900173848766) (lf 135798813179912)) (node (node (lf 3154452519) (lf 1062937480237760544) (lf 3154452519) (lf 3154452519)) (lf 53332690001951) (lf 3440943) (lf 1112516664463523908)) (node (node (lf 134702859460773) (lf 1044942872669356074) (lf 134702859460773) (lf 134702859460773)) (lf 128108608643271) (lf 1026943867054456899) (lf 8191237149027105013768)) (node (node (lf 1135012671898730652) (lf 9445795924111591833670) (lf 1135012671898730652) (lf 1135012671898730652)) (lf 1859795) (lf 1008905280094470196) (lf 9445615749340171108366)))) (node (node (node (node (lf 13355786375) (lf 107762474844186) (lf 13355786375) (lf 13355786375)) (node (lf 11806492703664705601568) (lf 9445795937305731367006) (lf 11806492703664705601568) (lf 11806492703664705601568)) (lf 2040055) (lf 1116998268758130752)) (node (node (lf 52229017165847) (lf 122059750096976) (lf 52229017165847) (lf 52229017165847)) (lf 14430134419) (lf 116061638510497148659695712) (lf 13154803780)) (node (node (lf 128105521160357) (lf 8707863089876363362336) (lf 128105521160357) (lf 128105521160357)) (lf 53332555735073) (lf 3342661) (lf 78074452492296)) (node (node (lf 1564839) (lf 1062971565098647594) (lf 1564839) (lf 1564839)) (lf 13282196226605860044840) (lf 9371783744745506291740) (lf 107761669537806))) (node (node (node (lf 1712271) (lf 127554087092256) (lf 1712271) (lf 1712271)) (lf 178127595151426) (lf 16980598971) (lf 1035953272043389028)) (node (node (lf 35736342732825) (lf 140753327095916) (lf 35736342732825) (lf 35736342732825)) (lf 9076798001593970114710) (lf 3211529) (lf 17181335680)) (node (node (lf 25841409253391) (lf 8560136017098110894116) (lf 25841409253391) (lf 25841409253391)) (lf 15504023779) (lf 3211609) (lf 122054918258696)) (node (node (lf 16711622809) (lf 8560181070686570725444) (lf 16711622809) (lf 16711622809)) (lf 1941732) (lf 1008893185466564638) (lf 8707583856803861233678))) (node (node (node (lf 14429642887) (lf 13153894442) (lf 14429642887) (lf 14429642887)) (lf 128106595147913) (lf 139104127525053) (lf 9372081019704308629600)) (node (node (lf 6778298403) (lf 8191093047033168429088) (lf 6778298403) (lf 6778298403)) (lf 12839366271999406669852) (lf 3359007) (lf 103362079457322)) (node (node (lf 12886327464) (lf 8707854084876131860516) (lf 12886327464) (lf 12886327464)) (lf 134705812644005) (lf 3252619) (lf 882780298319052808)) (node (node (lf 4362575925) (lf 9445777908613570691140) (lf 4362575925) (lf 4362575925)) (lf 70926084202577) (lf 1035920280788975656) (lf 1062927584633110542))) (node (node (node (lf 2214830107) (lf 130854501072956) (lf 2214830107) (lf 2214830107)) (lf 1630351) (lf 70927023841393) (lf 16577052686)) (node (node (lf 15503515811) (lf 8117414157129253093408) (lf 15503515811) (lf 15503515811)) (lf 17114603743) (lf 3424565) (lf 1112510067527876678)) (node (node (lf 1098981675319574692) (lf 936857579513495594) (lf 1098981675319574692) (lf 1098981675319574692)) (lf 9076843046387410583718) (lf 1117002668952191000) (lf 8707754990291166740488)) (node (node (lf 8523358271) (lf 9445723872015111913552) (lf 8523358271) (lf 8523358271)) (lf 7852564565) (lf 1144013269855240244) (lf 8191345238716696985614))))) (node (node (node (node (node (lf 1204357) (lf 8707863079980758712334) (lf 1204357) (lf 1204357)) (node (lf 12953575583) (lf 8560289170271767347292) (lf 12953575583) (lf 12953575583)) (lf 16712114357) (lf 9371954898024021098554)) (node (node (lf 6241624093) (lf 122058944790596) (lf 6241624093) (lf 6241624093)) (lf 184725470445649) (lf 70927023743073) (lf 12013748250)) (node (node (lf 31338833158153) (lf 8560172043696106668064) (lf 31338833158153) (lf 31338833158153)) (lf 53332690051105) (lf 3522871) (lf 1071965570952183878)) (node (node (lf 974911) (lf 1071965570347876394) (lf 974911) (lf 974911)) (lf 66527500755045) (lf 900812294920142876) (lf 9445723832432693313544))) (node (node (node (lf 1188972293469052934) (lf 129752707727386) (lf 1188972293469052934) (lf 1188972293469052934)) (lf 17248559293) (lf 8121032761) (lf 9372081002112122585152)) (node (node (lf 52228882882575) (lf 122060555403356) (lf 52228882882575) (lf 52228882882575)) (lf 12544308438262509879364) (lf 141304224751841) (lf 14764703795)) (node (node (lf 7181033515) (lf 846766893926006820) (lf 7181033515) (lf 7181033515)) (lf 123710025212113) (lf 3342663) (lf 8781289765007005958152)) (node (node (lf 4362543157) (lf 1153052355081388074) (lf 4362543157) (lf 4362543157)) (lf 1117020816129425576) (lf 1008892085954936860) (lf 127552879132686))) (node (node (node (lf 10109185075051814371347) (lf 103365099356196) (lf 10109185075051814371347) (lf 10109185075051814371347)) (lf 125358554259588) (lf 141304224768237) (lf 136352864600176)) (node (node (lf 12953329823) (lf 7674728324857902694426) (lf 12953329823) (lf 12953329823)) (lf 8120885273) (lf 3195149) (lf 882793495881351200)) (node (node (lf 11142112669538808283150) (lf 8781532974780047196196) (lf 11142112669538808283150) (lf 11142112669538808283150)) (lf 57731139264581) (lf 3162463) (lf 720650709988802568)) (node (node (lf 1126004373065261234) (lf 8707800059272789360708) (lf 1126004373065261234) (lf 1126004373065261234)) (lf 61030076833839) (lf 954873083440300072) (lf 7674584203072756809742))) (node (node (node (lf 828750302635278472) (lf 15570108458) (lf 828750302635278472) (lf 828750302635278472)) (lf 8560226109437932765320) (lf 141304358985967) (lf 1135043453861691504)) (node (node (lf 125905424130181) (lf 846764694902751264) (lf 125905424130181) (lf 125905424130181)) (lf 139103053717661) (lf 3408169) (lf 130849870561322)) (node (node (lf 1482931) (lf 891816085010481194) (lf 1482931) (lf 1482931)) (lf 9003074085041039229092) (lf 3391869) (lf 1062924286098227208)) (node (node (lf 139101174472891) (lf 8707800060372300988486) (lf 139101174472891) (lf 139101174472891)) (lf 111830139851395718072385586) (lf 7084387492795500675124) (lf 8781496933888400261134)))) (node (node (node (node (lf 11074084997) (lf 9445777878926756741134) (lf 11074084997) (lf 11074084997)) (node (lf 17114325179) (lf 8707908158857985982556) (lf 17114325179) (lf 17114325179)) (lf 16443547861) (lf 1008916280579457088)) (node (node (lf 121508719763613) (lf 140750642741316) (lf 121508719763613) (lf 121508719763613)) (lf 184725470445649) (lf 70926889590849) (lf 417834)) (node (node (lf 10920940896786378440740) (lf 8117504229121800667168) (lf 10920940896786378440740) (lf 10920940896786378440740)) (lf 70925010329681) (lf 3350935) (lf 1153042459476590643)) (node (node (lf 1515699) (lf 1062963868517138474) (lf 1515699) (lf 1515699)) (lf 66527500754985) (lf 9150341751067296202780) (lf 8781713103371979554824))) (node (node (node (lf 1171471) (lf 10737762336) (lf 1171471) (lf 1171471)) (lf 17248559265) (lf 9445854497302812360888) (lf 1144030867007455316)) (node (node (lf 122606352326811) (lf 140752253354076) (lf 122606352326811) (lf 122606352326811)) (lf 134155184283844) (lf 1157563659344150720) (lf 15570231400)) (node (node (lf 499755) (lf 990882084149346340) (lf 499755) (lf 499755)) (lf 141302345474257) (lf 3178833) (lf 90169080578056)) (node (node (lf 12953526453) (lf 8707746011679214305340) (lf 12953526453) (lf 12953526453)) (lf 8255299691) (lf 9150611967044938924060) (lf 7231817309306648477710))) (node (node (node (lf 5838675991) (lf 120957285662756) (lf 5838675991) (lf 5838675991)) (lf 1468229558381068294) (lf 139105067049149) (lf 1008923971792142422)) (node (node (lf 15101075617) (lf 8781587012478017601562) (lf 15101075617) (lf 15101075617)) (lf 1549304248956256280) (lf 3211535) (lf 1044933530847346724)) (node (node (lf 16040583343) (lf 8781541981979301953572) (lf 16040583343) (lf 16040583343)) (lf 107598678076773038304280612) (lf 3539303) (lf 6936714436824497684488)) (node (node (lf 35738222026805) (lf 8707854102468317904964) (lf 35738222026805) (lf 35738222026805)) (lf 13503584177088541540398) (lf 109962437984296) (lf 846754799298101262))) (node (node (node (lf 50029859676187) (lf 107764756545596) (lf 50029859676187) (lf 50029859676187)) (lf 181426532859970) (lf 9445881521099734106334) (lf 9127223304)) (node (node (lf 1026913085091496068) (lf 990879885126090784) (lf 1026913085091496068) (lf 1026913085091496068)) (lf 138553499295900) (lf 3440941) (lf 1112497972765573188)) (node (node (lf 93091568025198314593337380) (lf 936856480001851434) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (lf 57731273252903) (lf 3277185) (lf 8117414143935113560072)) (node (node (lf 139100905971869) (lf 8560289158177139441734) (lf 139100905971869) (lf 139100905971869)) (lf 2023651) (lf 1008916279774150708) (lf 8560172033800502018062)))) (node (node (node (node (lf 4764803079) (lf 87971265249306) (lf 4764803079) (lf 4764803079)) (node (lf 70922862567457) (lf 9445795936206219739228) (lf 70922862567457) (lf 70922862567457)) (lf 1040503) (lf 9150593972437638709312)) (node (node (lf 18144022454287) (lf 129755660517446) (lf 18144022454287) (lf 18144022454287)) (lf 15101206729) (lf 70926621089857) (lf 12617932860)) (node (node (lf 11342749833) (lf 8191345248612301635616) (lf 11342749833) (lf 11342749833)) (lf 8657838173) (lf 3178821) (lf 1071984262045827123)) (node (node (lf 1564851) (lf 1062970465587003434) (lf 1564851) (lf 1564851)) (lf 66528037642281) (lf 7084387479601361141788) (lf 90169483231246))) (node (node (node (lf 11745353871) (lf 114359947362336) (lf 11745353871) (lf 11745353871)) (lf 1613893) (lf 8389615675) (lf 123158725001312)) (node (node (lf 18144022470681) (lf 129757942218856) (lf 18144022470681) (lf 18144022470681)) (lf 1108007568553951382) (lf 3326211) (lf 15838666860)) (node (node (lf 892989) (lf 1153011673150603300) (lf 892989) (lf 892989)) (lf 1153045214564843680) (lf 3293521) (lf 108860778528776)) (node (node (lf 12953526425) (lf 8781641074365243818044) (lf 12953526425) (lf 12953526425)) (lf 13429788193594314408036) (lf 1144000075715706908) (lf 7231844330904412749838))) (node (node (node (lf 14429659287) (lf 130852890460196) (lf 14429659287) (lf 14429659287)) (lf 114912455614661) (lf 139104664527069) (lf 1144037459111051360)) (node (node (lf 15235063971) (lf 7231862355198526914592) (lf 15235063971) (lf 15235063971)) (lf 53332555816989) (lf 3326223) (lf 1071946879254511652)) (node (node (lf 1433769) (lf 8707800041680603316260) (lf 1433769) (lf 1433769)) (lf 125909316706469) (lf 3309935) (lf 8707601867903835865096)) (node (node (lf 33539064504349) (lf 8781650085962545086532) (lf 33539064504349) (lf 33539064504349)) (lf 62129856946257) (lf 8486529186987256873000) (lf 990869989521440782))) (node (node (node (lf 102265051635858) (lf 122058407919676) (lf 102265051635858) (lf 102265051635858)) (lf 1712271) (lf 9408965512754617893054) (lf 1071931485487259656)) (node (node (lf 6912548903) (lf 1071944679626719264) (lf 6912548903) (lf 6912548903)) (lf 69825498701855) (lf 3457327) (lf 936857586157355078)) (node (node (lf 9002857885867424759972) (lf 1062957271447273514) (lf 9002857885867424759972) (lf 9002857885867424759972)) (lf 131407277777095) (lf 1117015860944044099) (lf 8781532959386884407304)) (node (node (lf 1135011022429913244) (lf 8191345275000580702288) (lf 1135011022429913244) (lf 1135011022429913244)) (lf 9224480056518695862450) (lf 9371954894725486215220) (lf 8117459183229922230286)))) (node (node (node (node (lf 7305658333200028598407) (lf 108861986488346) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 11806492703664571351072) (lf 9445804944504986124382) (lf 11806492703664571351072) (lf 11806492703664571351072)) (lf 2089207) (lf 1135012667536048192)) (node (node (lf 34636831121423) (lf 127557308317776) (lf 34636831121423) (lf 34636831121423)) (lf 117661972979858) (lf 116061638510497148122693696) (lf 13154312260)) (node (node (lf 15637749897) (lf 8781650066171335786528) (lf 15637749897) (lf 15637749897)) (lf 8657838161) (lf 3162439) (lf 6051171642093026263048)) (node (node (lf 1564823) (lf 1071978764487606314) (lf 1564823) (lf 1564823)) (lf 13282196226605860028456) (lf 8265006121918684200988) (lf 108861181181966))) (node (node (node (lf 1319049) (lf 129753110380576) (lf 1319049) (lf 1319049)) (lf 125358554284229) (lf 17114816699) (lf 125357748256868)) (node (node (lf 53328528777241) (lf 140753461313646) (lf 53328528777241) (lf 53328528777241)) (lf 6510272597) (lf 3227913) (lf 720660606197432346)) (node (node (lf 34637770743823) (lf 8781496945983028166692) (lf 34637770743823) (lf 34637770743823)) (lf 15369789603) (lf 3227993) (lf 127552476479496)) (node (node (lf 1531963) (lf 9445624786226239815748) (lf 1531963) (lf 1531963)) (lf 2064621) (lf 9371954882630858309662) (lf 738668407033200654))) (node (node (node (lf 1253401) (lf 13288128554) (lf 1253401) (lf 1253401)) (lf 128107132035269) (lf 9445872513900345000124) (lf 1035953266137808996)) (node (node (lf 3557105701) (lf 8560027928508030550048) (lf 3557105701) (lf 3557105701)) (lf 12839492374438441861148) (lf 3440927) (lf 114354578415658)) (node (node (lf 434227) (lf 8781641061171104284708) (lf 434227) (lf 434227)) (lf 128108474179749) (lf 3408249) (lf 936823494652805128)) (node (node (lf 68723839311925) (lf 8781713136357328388164) (lf 68723839311925) (lf 68723839311925)) (lf 62129722695761) (lf 9150620980841263448104) (lf 1071934784022069262))) (node (node (node (lf 4093878299) (lf 140750105870396) (lf 4093878299) (lf 4093878299)) (lf 1958111) (lf 70927023841345) (lf 806234502782550030)) (node (node (lf 15503581351) (lf 8781496943784004911136) (lf 15503581351) (lf 15503581351)) (lf 1843297) (lf 3359031) (lf 1112511167039520838)) (node (node (lf 466995) (lf 990900775847247914) (lf 466995) (lf 466995)) (lf 9076870068535266164902) (lf 1008889886931681304) (lf 9445669789237164769288)) (node (node (lf 4228243487) (lf 9445732879214366670928) (lf 4228243487) (lf 4228243487)) (lf 7852564533) (lf 864793390553235514) (lf 8560280120191559106574))))) (node (node (node (node (node (lf 1335429) (lf 9445732842930482954254) (lf 1335429) (lf 1335429)) (node (lf 17114341567) (lf 8707863122861712195676) (lf 17114341567) (lf 17114341567)) (lf 16980549861) (lf 1135009369001164858)) (node (node (lf 103914654638235) (lf 127556503011396) (lf 103914654638235) (lf 103914654638235)) (lf 22549364817) (lf 70927023743041) (lf 10737836064)) (node (node (lf 57728185999397) (lf 8707745996286051516448) (lf 57728185999397) (lf 57728185999397)) (lf 6510338129) (lf 3309881) (lf 1112516665268830288)) (node (node (lf 974887) (lf 990906273405468714) (lf 974887) (lf 974887)) (lf 57731273498665) (lf 8412471988117571960860) (lf 8781650052977196253192))) (node (node (node (lf 145138219417609) (lf 130852219371546) (lf 145138219417609) (lf 145138219417609)) (lf 12953526433) (lf 113643749955258445950943288) (lf 1008922878186094676)) (node (node (lf 52231030431759) (lf 127558113624156) (lf 52231030431759) (lf 52231030431759)) (lf 121510330785989) (lf 141304224751809) (lf 14765416540)) (node (node (lf 10994736881380318601250) (lf 882795691481841700) (lf 10994736881380318601250) (lf 10994736881380318601250)) (lf 141302345490653) (lf 3162443) (lf 9445372551661757775880)) (node (node (lf 8120639541) (lf 7305793462074738245692) (lf 8120639541) (lf 8120639541)) (lf 1049465172316979368) (lf 9150593952646429409308) (lf 129751902421006))) (node (node (node (lf 10403111059) (lf 107763145932836) (lf 10403111059) (lf 10403111059)) (lf 1630279) (lf 141304224768221) (lf 139651399532656)) (node (node (lf 12953329821) (lf 8560172040397571784730) (lf 12953329821) (lf 12953329821)) (lf 8120967253) (lf 3244301) (lf 90163376373796)) (node (node (lf 11142328850567594852390) (lf 9445615761434799013924) (lf 11142328850567594852390) (lf 11142328850567594852390)) (lf 59930430971973) (lf 3318163) (lf 6936696422425988169736)) (node (node (lf 1126003273486450842) (lf 9445669822222513602628) (lf 1126003273486450842) (lf 1126003273486450842)) (lf 69826438324271) (lf 1008916278968844328) (lf 8117306060842591354894))) (node (node (node (lf 101165808427158) (lf 15838576682) (lf 101165808427158) (lf 101165808427158)) (lf 1044945627757707400) (lf 141304358887647) (lf 1144050653250650224)) (node (node (lf 125906229436549) (lf 882793492458586144) (lf 125906229436549) (lf 125906229436549)) (lf 138553499295956) (lf 3424553) (lf 882808885621522483)) (node (node (lf 1532083) (lf 1044938474622779434) (lf 1532083) (lf 1532083)) (lf 9003056068993060733092) (lf 3416479) (lf 1071931485487185928)) (node (node (lf 139100906021045) (lf 8191345269503022563398) (lf 139100906021045) (lf 139100906021045)) (lf 2056437) (lf 837768494254080052) (lf 7674728318260832927758)))) (node (node (node (node (lf 13221568645) (lf 8781713106670514438158) (lf 13221568645) (lf 13221568645)) (node (lf 17114325167) (lf 8781695135152958406748) (lf 17114325167) (lf 17114325167)) (lf 16443547829) (lf 109964048597056)) (node (node (lf 120958896808090) (lf 114362497499206) (lf 120958896808090) (lf 120958896808090)) (lf 184725470445649) (lf 70926889525345) (lf 1466410)) (node (node (lf 11342766245) (lf 8191291205416773091360) (lf 11342766245) (lf 11342766245)) (lf 53332689952801) (lf 3375425) (lf 1153042462899437660)) (node (node (lf 1564857) (lf 1153035862406725674) (lf 1564857) (lf 1564857)) (lf 66528037642341) (lf 6862999529118679597084) (lf 9445804897225986129928))) (node (node (node (lf 148436083138566) (lf 103364830920736) (lf 148436083138566) (lf 148436083138566)) (lf 9445602264933595545760) (lf 1153058410315284664) (lf 1008923977697722454)) (node (node (lf 8191210140627843104918) (lf 127558247841886) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 5839151175) (lf 3162371) (lf 16577790056)) (node (node (lf 892971) (lf 999889283538305060) (lf 892971) (lf 892971)) (lf 141302345474209) (lf 3211601) (lf 9127149576)) (node (node (lf 12416622761) (lf 8781532987974186729532) (lf 12416622761) (lf 12416622761)) (lf 7449960491) (lf 1035913683719208988) (lf 6051252710184853962766))) (node (node (node (lf 5838725143) (lf 122056797306916) (lf 5838725143) (lf 5838725143)) (lf 127008023060679) (lf 141304224653533) (lf 1035951067114553440)) (node (node (lf 8265006124671624773784) (lf 9445723842328297963546) (lf 8265006124671624773784) (lf 8265006124671624773784)) (lf 6376104027) (lf 3244303) (lf 1062939679261089828)) (node (node (lf 16040452239) (lf 8117504231320823922724) (lf 16040452239) (lf 16040452239)) (lf 128108474425509) (lf 3309929) (lf 7231862342004387381256)) (node (node (lf 4362575931) (lf 8781641078763290329156) (lf 4362575931) (lf 4362575931)) (lf 17114718383) (lf 1117002670025932840) (lf 882783596853936142))) (node (node (node (lf 102815008792731) (lf 108864268189756) (lf 102815008792731) (lf 102815008792731)) (lf 1712327) (lf 9445881521099734106302) (lf 12013600776)) (node (node (lf 1026919682161262724) (lf 999887084515049504) (lf 1026919682161262724) (lf 1026919682161262724)) (lf 138553297895580) (lf 3359023) (lf 990899676335603763)) (node (node (lf 11363716799950966136882) (lf 990899676335603754) (lf 11363716799950966136882) (lf 11363716799950966136882)) (lf 108203214782563847118798886) (lf 3309953) (lf 8781496930589865377800)) (node (node (lf 864795044787683484) (lf 8707863110767084290118) (lf 864795044787683484) (lf 864795044787683484)) (lf 2056419) (lf 1035937877538422836) (lf 8707745986390446866446)))) (node (node (node (node (lf 1543626759) (lf 10335109146) (lf 1543626759) (lf 1543626759)) (node (lf 70922862534689) (lf 9445804943405474496604) (lf 70922862534689) (lf 70922862534689)) (lf 974951) (lf 9298167925027583557696)) (node (node (lf 52229017165851) (lf 130855172161606) (lf 52229017165851) (lf 52229017165851)) (lf 6107619411) (lf 70926620958785) (lf 12617441340)) (node (node (lf 15637749925) (lf 8707854082677108604960) (lf 15637749925) (lf 15637749925)) (lf 6510321697) (lf 3195205) (lf 1153049056546455603)) (node (node (lf 1466535) (lf 1071977664975962154) (lf 1466535) (lf 1466535)) (lf 13282196226605860044900) (lf 8264979100320919928860) (lf 9529802766))) (node (node (node (lf 1171593) (lf 120957017227296) (lf 1171593) (lf 1171593)) (lf 1459221260487139394) (lf 8523833435) (lf 1117015866312949856)) (node (node (lf 35736342749213) (lf 130857453863016) (lf 35736342749213) (lf 35736342749213)) (lf 1108003719927611542) (lf 3383707) (lf 16577822828)) (node (node (lf 1351139265865924644) (lf 7231970443788607258660) (lf 1351139265865924644) (lf 1351139265865924644)) (lf 6913040483) (lf 3342673) (lf 114358336749576)) (node (node (lf 16711688377) (lf 8707908141265799938108) (lf 16711688377) (lf 16711688377)) (lf 16913375460) (lf 9372062967922403770396) (lf 7674566188674247294990))) (node (node (node (lf 14429642899) (lf 140748495257636) (lf 14429642899) (lf 14429642899)) (lf 128106595147973) (lf 139104664527037) (lf 9298276029010826690656)) (node (node (lf 1351717) (lf 7674584212968361459744) (lf 1351717) (lf 1351717)) (lf 51133398294557) (lf 3391763) (lf 103358119960618)) (node (node (lf 1581231) (lf 8781587017975575740452) (lf 1581231) (lf 1581231)) (lf 130307766132933) (lf 3482023) (lf 8781388844198808289288)) (node (node (lf 4094124061) (lf 8707908145663846449220) (lf 4094124061) (lf 4094124061)) (lf 70926084202601) (lf 1026913081534218280) (lf 999877188910399502))) (node (node (node (lf 102265185853586) (lf 127555966140476) (lf 102265185853586) (lf 102265185853586)) (lf 1827015) (lf 2105473) (lf 9529876494)) (node (node (lf 6912598055) (lf 1153009474127347744) (lf 6912598055) (lf 6912598055)) (lf 69825364451359) (lf 3506479) (lf 936857582130823238)) (node (node (lf 1098981675520925874) (lf 1071964470836232234) (lf 1098981675520925874) (lf 1098981675520925874)) (lf 9076870068535266394310) (lf 963880281621315608) (lf 9445615746041636225032)) (node (node (lf 1135012671898681500) (lf 8560280156475442823248) (lf 1135012671898681500) (lf 1135012671898681500)) (lf 8389599349) (lf 1116991671688364084) (lf 8707754993589701623822)))) (node (node (node (node (lf 1122313) (lf 114359544709146) (lf 1122313) (lf 1122313)) (lf 141300197744801) (lf 2023655) (lf 1144019866925006912)) (node (node (lf 52229017165839) (lf 129756331606096) (lf 52229017165839) (lf 52229017165839)) (lf 1744981) (lf 116061638501487749844697152) (lf 16577495108)) (node (node (lf 8560118005452542083208) (lf 8707908125872637149216) (lf 8560118005452542083208) (lf 8560118005452542083208)) (lf 6510223393) (lf 3211591) (lf 6936615357632695353352)) (node (node (lf 2023615) (lf 1062977062656868394) (lf 2023615) (lf 2023615)) (lf 128108608659625) (lf 864776897878818844) (lf 114358739402766))) (node (node (node (lf 1712265) (lf 130852622024736) (lf 1712265) (lf 1712265)) (lf 116561655931012) (lf 2072701) (lf 1117018065336205412)) (node (node (lf 10625756950164884652056) (lf 738675004102967322) (lf 10625756950164884652056) (lf 10625756950164884652056)) (lf 5839167513) (lf 3293449) (lf 738678303241830432)) (node (node (lf 61026049810447) (lf 7674728330355460833316) (lf 61026049810447) (lf 61026049810447)) (lf 15504007331) (lf 3195229) (lf 129751499767816)) (node (node (lf 94905178124558541550665754) (lf 8117504248913009967172) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (lf 16913375460) (lf 1144001175227334686) (lf 6936714440123032567822))) (node (node (node (lf 1677910025) (lf 13959299114) (lf 1677910025) (lf 1677910025)) (lf 128106595131529) (lf 2089087) (lf 9150621013826612281444)) (node (node (lf 6778331173) (lf 8707601881097975398432) (lf 6778331173) (lf 6778331173)) (lf 12839492374438441811996) (lf 3490079) (lf 135803645329450)) (node (node (lf 483379) (lf 8781650068370359042084) (lf 483379) (lf 483379)) (lf 134706081079493) (lf 3449251) (lf 990866690986557448)) (node (node (lf 4362575901) (lf 9445804930211334963268) (lf 4362575901) (lf 4362575901)) (lf 70926084186193) (lf 1116985074618597416) (lf 1152999578522697742))) (node (node (node (lf 6241361947) (lf 108864805060676) (lf 6241361947) (lf 6241361947)) (lf 1826959) (lf 70927023808625) (lf 98415820488718)) (node (node (lf 1384489) (lf 7674728328156437577760) (lf 1384489) (lf 1384489)) (lf 6510338141) (lf 3408183) (lf 1062958370958917683)) (node (node (lf 516153) (lf 999907975236206634) (lf 516153) (lf 516153)) (lf 9076870067985174806694) (lf 9371954879332323426328) (lf 8191345235418162102280)) (node (node (lf 8523341871) (lf 8707908152260916215888) (lf 8523341871) (lf 8523341871)) (lf 16980582645) (lf 1035937877941076026) (lf 8707854072781503954958))))))
set_option maxRecDepth 524288 in
private def p16703 : Prog := (q (q (q (ReplayFast.packedGroup 6 0x2b7e18d828684db15641d5826c95bb130429b44b5896a135a565cacb02d92b6e42c812b10892b3e56784c895b3113c1734ad786c6001a540c36315012b56283853095a7299c0154ad194ee0b7a567c0150056130c263851d097a2b360b6838b144d2b2e1c38a26867b04bc4b4429b867a0cec005825304ee0a6a55ec32705d92ace13b8a3a94c3298411d4a8b803200ba136c50704d929ee26a8ac4817f018405f456d84be2aca2b0c075157a01c2209c1a70825138609f8a2086a30d441af83f4817f004c05f4305860a2a2a158c0eb002a0ac42b044d18ada12ea185c01314f502fe04f830b158a02fc27084d0959312e43318ac4958f003408a8028958b027c0174ac384160712560c019012a01ec55fc02f143e00aa55ec20b0a712aee1b183ba957304245134ab780c2151a52eca5d00552ad62278a24954710145514ab386ae29c2557c2b1155d2ac619782ec955f0dac1244a5d94ba08ea556c0e901da0d840bb4aab889e0ef2554c2b104952a9e1d78502954b0d0c11d4aa3836610ba550c00901d92a7e1b18a7c953b06cc0bb4a8d951a0082541c109150e2a0c0114209841214e254dc0a3005d2a6622783b6952f09641b18a70952b00441b182449527083421e847495230cec1bc4a8f827e14f2546ca8304712a2e16782da81b303642574a8993f600aa543c34b04752a1651380df0475282e1ac83ba87370e6c06f83968adf147c2b6c4c5005515ae28e84b88acf0d5c1dd45658cc600ba1b2c40d06c9158e541823a8ac312e428e824a868303541a0455f8722008a2adc2a3047115661b5816c8aa70f2c2a5c5550a45151e009802086e30ac4213434f802600ba1a0c34f06e20d0229ec0130061118e21e820d0389109e00c824a86df105c1b74239846208e211bc231046d08ee118823a8827104c213424d882a118a124c233049105b6119824c82bb05740b6424b8466092a29cc16714150f962af83e489b3157c26c40458abe0112286c55f0a7113fe28684fe8007143400144d58a1a1352281c5630a0512d62b384b48a57159c2b245298ace152a285c5670a1513be2b584ee89b715ac26d41ab8a8e06aa293c5470add14862a9856c8963156c25845098ab614f2283c55b0a4114062b08500895f158425743e58ab20f92136c52b04d9140e294826c8a03149c13641ab8a0e06aa27fc5090355062e281818a89b314040c544d789fe062a022c4d9008912d626b8044800712d400144b18962000a257c4af000529c6007824094cb106c532429b853629c251fc41d147d0e860dc83a0948f107c5234a2f883628ba07ec41f01f90df620f837c88db107423641c982ce07220e3c167038d11d620e847488df10742374431883610c2216c41b085910ae20d842a88e71074239417782ca05da1bdc41f06f50dfe20f837e86ef107c1bb4379883e0de215dc42105750ad621082b48573108415c42e9853e0ba2541c517097515562a38554950309a4120404d803208cc25d84cd0a3e0084011802f0062092c02681fd14ff03cc271c023004206a427144c18a1a1302264c02b0992143429b82888a2704bc42c40f1826604bc49240eb802a1522003c0f1000e03aa282c18b0a261412262c563098929f6008824094f713142b18a7989761526030802089bf152426f4a778a7e14ba53ac2a314bd07160b381c4843f087c0d184290959282e21d81c493fb0c0c16e49fb8a1a1322270c55309c114fe2b1853e856f108415b422b863a0a3a10fc21f0456068a18ac16b02d2002a184c313063e245217fc30905fe0c1c1898a0a85ff0c244fd82ff13f90c26184831d062a27d2539c31b051d090e008824294e3015c15a44fd883a083427e4471883a11c20d8c165036205da265c0210996158425c4a6f86520bb2536c231050e08e4535c5170a5d29a61438a678992143429b442f883610ba156c41b055912f62ad84bc8aa3158c2a84a2588362892532c1bb144906fe0af81be8ad315ac2b44a63883606e42164a61899a145e2b1851694bf08c41d1ca5f00550ab61d182ac94bf08e452ec4c90a1a146a52dc5210ab6133a2a2c5450ac214b227dc55f09f5296603f881a80cb06740324a45883606e452243a188360e842164a5788362912511c3f108b9138e086818b1446138a2abc0a90316155c26e4a55810a21da0b7c15d02dd294e20e843908d929460b281eb035a102c0bb4a4f814620520bdc16502f520660b281ad02ed157603d881889f313e42ae4a4d903201fc4394a4b88161172524c41b080a06cc2164a4786760dea27cc56709f113f621e8470896f12dc27e818a89cf14442af84e6948b0ffc2164a4381062052520c07f00f620da0bac16502e905e60b28178947f10e42374a3d82ce10ec0e34a3b8842015414c82b49473107c07d833f06f128de1f383f1055528d615187a09467186432a84950cb119960c7819b023d153e30d866508fa199a259c4b30a9d14662ad85189463062c27985578abe1402219c41b055b06e421942a985520fac15644f58aae13d21bec0f906f903f607e833b06f128be200842a945b08c41a3823a945706b411745418aa61502514c109004513a62b184e8944f00540114a2587fe10ba28ec5610a39288e2b584fc944300640184a1f8986198e2b084ca8bbf0f0c07b81468bbb177c33183910bb9177e1c183870bbd) (q (ReplayFast.packedGroup 6 0x5da1b3cb11005506b60b880068307103c0ba418183e2021c0e4417d87ce0fbc1b3403580721a1c01a803b050206041dd834302fa0ef422786770e121c520c0c3bb16920d0c3528a5c80b3108402c81a282fb1bac52e414b883e2bb201aca0b006904360d68204806b00d45be86d702561b2201ac035021a0d6408b83b9000e07ac0ad410d80721afc01d83ed05022d2411886a5096209ec1de810d08a21b2a086c703002a19d201ac1cb007200ec1c0814b029e00d40ab81550d82035c1ac83b9000e116c2288a3f03da079c039810d0d4a290435e410d82fa060c0c0815f0b32166c2c18595021a121c27382188d831b4c35fc6c102561afa369c3bd08b6114436986cb8d4a1b2c01584c50a5e0a2456f83db0e191b2e365812b0db91a9604186a4970b0d2c34946eb8102020c3754b8388b602345374719825a21c238bc08114b91c56438812d0db91c2638b8b808cef1c2438a871907c219da38bc3d907b61c5a33bcb810e1119b6336867696bf08ec1fcca6b16e10fb633680370ced0a6e1f6829a834f294c1fc415d834e0572078c13501e101160b1804485970cbc1654a6583d62d7a2a2c4a514c910062058544874310041d04b8196f60a225bfc177000d2df609681310d8d2dee535823a96ab14bc2e542ef88b60bba349c23b14d62c0a336c66d0d4a1a4c358812f0d191a4e1de868d08b604b4349466d8462058c0b0855b0a2a12bc009866d14ea020c01e86868963058c0b084b100552c6e0068b548dc70f7458d46d38da604ac371424386ba090a001c23102c605840098289000614da538c25914e12de600a802085df022c1774b77815a021c0384b758a2a146c33184c114fd2dce02584e296e30c041434b6f95460ea25b6c08314e92b260098ac90a912dae201842a96d30f541444b6784ba26de1ae8a7c8a8312f42988b1285b70b6c2a089b696cb00ac58cc4c516312d8e0078259047d2d860848b4289f30b3c280441387ba0a221bbc27704fa0dda0aec15d09f2104a27ec05500cd0fe623984fd040e07ca0aec3f902b92d7e0d6840b02e92d7625381b714492d6e09588f291a304bc4684b59826604bc4954b57811a2d3a5aac11501d910d61ff842a837f10d40df4b53841e11ca5a8ca6b051508de1778343053e08da5a7c45305d9134600984d1004508be1a18a5c836710140d94205840a08ba0d9c1b308612d3626c84f3028d287e50f802a9033104440c4b4b88a20ef25a4c45b077929de0008030823300340b8811901d1116622c83f485bb00642ac409994ee0b7200bc017013200ba5a3c013051214bc2968531098a198c25e802b005e008403c8b458126017406749ad92ea04b44d645538aa62cca2b5c4610cb1135600c85590a4a1354018433b86760dda012c56b00492d0e0098b4185122b740114b3f85122b7451340ab802a289c2b58558808f011c055807086c30d841a983f4967b0c04146426784d609bc1334acb8a5e14b429885170a3a12f4565823a96770f541454b39863e01843174b1b963628b20b9c0ed000e03540b983f494f70dc400c8a7b0a492cde18e8286966b004c53f80df00452a0e0098a82966700540b64b31898a145c174c02b047201e41744b2f86b20ee2544c2dd1512150a596c13310a92cae0958854881310241554b298442056a593c12f10d12c9622883b895b30c9c56c4b23806e1d02590c12d10cd2c7e020889e958700e43d349b78a660a1a057c205015e064c11746318c6220f2321c62f0f4d132e265834e8c63020443c462f802606d6577802080cb06d4032822e8bcb01d456180708b970c7c14342b7861e0a1a15ac2b704ee0ad20ebc1df03c2075c2f2457b8c86173c1c485ca8acb004c2b280228af315e44cf813512cd15e6097812d136d014e183828680a3158c010400b80a60144005457794d60a1a175c013099600c2165c08d08a60baa162c019160d015e02b800a85830b2c1628579058215ea162c2c5058618da165c62f0aee0b2c3184b1d860e0a3258dca6b0511104e1fc84128b5f0e342d74643872a0e2c321463f8026008a31ec013160d17262e4863f0c7a0e4c322463f87220e5431f45c98b9a173c1c785c8963314bc5894b17859e140a58ac01902d92c4e18982869623299c1454a7f802614f40178023004207f40258a7e961f00541254b0d86260a8c5364b0b94d608e2584c07f005518ee0d0837a8a8b07b40d842f985f2173c2e583850b910be617c8393071a18ea17cc643070e18fa142c2850a8a0be2583c28915c600c2582c43908e127f616789fc950300445404b0387b20a22136c23304d92c0600a8aff8ab20f6457ecad505112bee108847495f30c64272c3db05090d3608684e5069914a609c8a2089cb14a42724ae995d21cc257bc31f15de1522579caf514ce2b7a574c87115e62ba257ac08300552bce4378af1863e03ac577cadd050d15962b284b895db106c1d24ae995d21cc2575ca51000d12c625884c695d321bc134826310b221c4417812f070200e4574828706260c7443c887315d621f2574c0150a5a14740b684170d262ba2575c35715312ba63cc80150a5a14c4331851d097a14f4017824b025604ec09e804f09c52b962628ae515cf14bc1434a1f943e2a3a572c0150986131c28e84bd00420b0c1254ae195c20a1a571c4d50a6d2b862968663069d) (ReplayFast.packedGroup 6 0xba61748287166e0bf4117844f10d508be1dc822f05d921ae4358bb9825a21f2174c52f0a5a14c426285170cc612f41748b5b0a7a2ed631f8b91827203fc5d74b5b8e622cd6096872e8d6b1e7c06f86b5161a1e8235ac6b515df1e6409687968d6b116c59786b18f2a0f7e095879681bf037c01f80df17660f7c1d9883d113e2bcc45485cb023a0ecc297852d098a145c331802b0476020403d834310f22094433812b0d62214c45c88e504f2024c54588948d6304ac09f8853176a00ca1efc03d01bf0ecc39f80df17660f7c02144b180c220f21efc3b3107a12c404183df115112c635a86b117410f7e00983b3064b152425d84b9098a145c33182e9158a0c9445840df80822ecc1d98b910e7e227c00983b304622bbc52e802b09a212c426280df0d6a0f7a577c3b315de088c43c808511512bbe03c8aed047608e435886b511522d6c16c8aef16692e465c88bb787662c86590887897230ecc5c8889e95db004c28a851b0a32198c260853115d92e461d9873f04460ecc35886b510ce04ac1ef88530a2e045c11c815b053e04e4165853d172222ea5dac09311c92ece1d987a69763063c0a84baf819a056a369c6d30efe0c343c24bad810602143d949fd888227f25d5c131025a24c25d4c37f074908be03c822e974f04ac3ea46bd86861af25d2c07b08cd233e56f828700660c8c04a88ce88cf119c0154ba3932a04ac4ad494b930604ac4a54b5b899a198c28b852d04720b6414348df96b6237a5a8cb5104752e8652e802b09a2131406f83de973f2e3c1438759817202f4265474d8e9a04ac3ac4b9d8f7e04ac3e64aed8a8e0a1c017805d05fa2bb25cdc12b133d23ae09588ea973304ac3d84b978256261a5c9c13901fe056a5c8c6630a5a2cda289c08110f50ece1d98512971b0af42134b5581021e624b4c96910e12ade0a48ab688cf13145aa445388ce08942294a6782ca05a40744691825e210a1d9c295007e2e245c8812f10be04bc533807900f6020c348868f10c2205c1d98b6f8476146429885ca87670a5408a800d06860ecc0d680ed11e2239414480d300ea082c02c852f0386145c0b98239053e0a7255bc14d0345299e0158a5d098a0ecc2978288945b299c57a43c394420f0c58a46e381061ce214ac21f0007000c14a803b145a146c260812f0dc62e423b3c08310990a56097886500062e2401d8b91026a04bc14a802b098e12f4371cab70f2d0a5603c807b01061e5c42c881710c2004c14a83430476146c196c4c10a910a5608b800711e201d40f382ed052a0cb45b740038ece000c3718b7d825e2192474cb8f0511239604588f100e1000e0018766845714742614003843e2e340978b891726000c578885c8007045c09a812f00062df447288e902b6089411588f6972b0afc1444b7d8006053c4748b7d11e92e4e13d8b8c972304bc001882c971f14bc2968531098a198c25e802b069e02d42a34b8d8086000e01c80029193021403e88c897171afc1444b89825e04cc421422b857e08aa5bec2bf16d106c620781b0868f006c129400380060104097834704761464298841310bd000e097800310c90ed61d583d30769295652a88a68997004c265400380062c7209ec663097a29fa001c13d000529860f380748d2f145c29685310476198c25e8b3487bf12ec2668a7e800700f45be80030446298410f4003826a0e0443e83df051214bc29685310a2e198c25e823b0e62000c34b8b3496fb01043b34513826a144a5bdc085115904f601e813c8ecf04bc42f44e38026130c2638663097a00bc01884e3004104f6020813c843f04bc397413d843e04f43b38b0b068e08ec28d84c10a2a198c116812f0eba2dce009802301fe056c09c80309617010444e4767827a04bc02087d2827b1d9c10f86e3045a04bc5308762827714f40178021027604f45b94767843e04bc37187d888a7114c255421f807a087a339c31316a2156a10fc21f16f604cc396421f96f62df40978135007a010410f87590eba1d9c16583d5053e19c65858288843f08b408b815b007a0cbc0a4814d0ce619c43ac808d08a612ac0f9821f08ca011c0e44b87899e141c1b844638a72118c2554b7d96f604bc01e80410ebe2c343ae4b7b808208b458e812f14c2217a58ec12f0f2d0d6e1ad840b000d29860098a610272056c07f8b4300460ecc2b14a6180262c1c29e83b314c12c460a6846907a12bb604980ce89c7012c0fe814109c52b2e0c8806895530a8c41b4aa1882a105c1e44a7381160bb2115c3df0455080610081e50a7116ae1c985aa94d701ec41e4a4395aa2aa2520c531163928461038472857f14bc28b82390a6212f4296851d161e0afc5bc450b94d62a1a004c00901d1135e28584d692d3020441a49539482290c41048f1800a2a822aec0810ab92376096813112551c563b3812d0edd1c3611181f68e1320dc042882e8e0723f404289188dd701f440b46cb8d9624f409689328dbb0f641ed8a108da70c0418c87888d9704c409589688d93116c1dc46c1862620da182c08306091afe00a8aca8d7b2dec15b46a591ba1a1e09588f08cef254c095898a8ceb212c336c12b10bd166e16783af0a01166600a8558835b044c0d6452b82d6059c03a44f18a5613c2146c30f0519160e57a84c50a5e29ca273c52f16790fb621182cc806b00d433641778816))) (q (q (ReplayFast.packedGroup 6 0xd5c1db41dd83ba07442f3452b82ce05ac03b41a3832e06540c681990345127e3448ba5093d148e1418042893f127c344452188a207c224fc49f0d1e1a14295808b025a1a520b4c68b01df05a40b2836301dd146e161828689e3045441044c18a2e130454244e784ae288a24fcaf30d4d110e09581310db110de5168b70885329a4015440f822e0d6459781ed000d0fde22d8b2e804f042401343c989862bd21dac221085d0e6613d8003072f04bc42e437d84ae26da196c40f07e90a56095875a84db0df419d822b947203b20ffc49f0a4214ca094cb1709cd009620b8b32800704a401b8737052a04a401b80250006227444f85990a3e13140ff802b0d9a116c4b441ff906a15ec0154025802a0a540948025006e00b411581ff113a1664196852483ff0b4c12388ff12220dac2cc851f0a4615442aa84b31502244c1d583d304da154c1e481ff086e10a41a183b5072e0e641fb8479020604bc09a844309e20512214c26914f908ae14a8129106a227444c859904562bd214ac1290ab20a540128129006e000c44f8359106a217c28d86c90e310a5609488810ace098e42f812f113d04a6094803704c60a542148a6d0dc61cf43498b5b106f0d0c36446e395e61b8c27287808853293414acaf1160220ea131c129006e0a540128263149a2bcc39f873906b21b245ad426395e2045c01b8295046a091c41e8359165e001c1318b0d075220dc5518429156904a6012803702522bc4533873314d629b610f873e94d7091c5404a67806e1ccc3978567025e1cfa520c12f10b5254e097886082532934094883d0cef04bc416412996020094123803714162a044824025804a04a2272c3d909910096012823512a600dc0758af11781036e06d84ae804b0094094c84b006e1cb4578882a804b29040128af101d704ac4164025906a290401280eb097622642628af4804b2904030802509ca299c094894b0ced299e099889e949b00dc3954a41806e2f02511c3570479252e1ab86c889cb211c4a58a2312a50c8e19184e494472bc44dcc12b11cd254e4408953106a146e119857b0a35254e44089530ab2227c094883508b600543668a788253217c09488708ab300dc39b426d802a09b2055c1090155009600a8109004a15624a9c03b16b1252e01b873292770ecc418493182562612494c12b11e915ae211856a8a0f0f64557850714812396099812f124d237619a8654904b2094098812d124d209649b812b12c5068e35b86b3034520860068a668f732374498812d12750fae1f58a228e8b293403e808510411b8603d88248d9b145c17446c181062292354c3d907c2258234bc6e102561b320e2c07700e2021c0e246418256214222cc45b14e5113622684588b9b252c099812f125115ee041889888a71d1c096874487472eb43dc80810fc50b2e2bd86450c820e342e6420b899a133c3318517097a14b411d855f051106b604188a882e70b744d14059823a0ecc165869700b22c8401584c50a5e08c41d183b3107a05cc15188a882e70ecc0b983b305120a1c58182b707c20bf445c88b108a622ea02cc3b30c620ecc5358079107a209404188a90d52214c02c8173807e227a02cc3b30d661adc08a800d0b960c7c2978a6d0a2e0a7c11d834311ca2c6c0d688f101a601d40e1820b02e6016414e46a987660c9234bc03d0595152642983258256219a165c11d07661aa45d982cb064a1cfc01584c7097a0ecc009854910790c9608e86a917660b2c1d9873f0d2e004c44f883d01060c944544697876604743548bb305961cfc34b883c85970ecc39f82cb00562974262852f098e12f4009855f05121b02165c3b30e7e2edc16586c187662c7a165c07907660b2c58688a88597088c5768239053e0b2c11d834300260ecc45d83e116860a2407f852d0a62198c25e802f0a8e024c02e88e5019e209419480a31161043e089810f03451aa608e83b30f4e1cfc54188528d2f23a45cf8a5d0722134208ec6a90d82047406f869691bb04ac09889668d2f229c34b8b6d10751a5e58588a715e620ec01a803d0d2d21ae09588648d2f229c579883b0d5a1cf434b8ba1050e01e452a82d9044621aa467c9b907b621f2360c0df023a2d2435ac877025a219234bc73d0d5a1a5a354c0df0f490ba611d83430771047606f83b31169037e174803f05d2037c35a88dd177e08c408e8899106a020c28dcbbd0745047608e8bc706b22cbc00388f114a2056c09c86c10a362bcc35446c1964a07b40f3807512a600ac26184c50cc614bc14388cf0d812f1e5e38af3109a04ac4304bc7961a20da5e2c44f045d237601e82e88ecf237443842e9977e037c1748bc506860d6452e8041178e04ac3b3882a9793020c4394bc780822184041882c978b0eec06f4bc38e5a2f06095872e977f037c5a483bb06b22b6e56d812d0262210a5cecb9d025a04c43de4bbd854622625ddcb0d0e711d363a6812d02621d2a5d8c12d0fa529d60ad882f83222ec2174c6b501be0ba4021451b905e04b441642e985d2146c5dd88711132021453a4bbb961a1aa6439812d10c1146e17486a90e6e22642ad8a750a3601e403f84c1103e18fc07f867506b22cbc530c00711e22982435caed04711aa61118035161a1ce43548697166e22b459283430476297403c8aec8d2f1a5c29742e996920ba4438812d10bd) (ReplayFast.packedGroup 6 0x86e1a9835906ed06961548883034a0c4c31a83950c6d083e00680ad068608ec28a85190a3a14c4151873916062ccc45582791121071615481c5110106860d085c4838b06945de81a18c520e5431540ad81ca0714056820f05960d4c1ac8377049a068210cc26f04e60cea0d0c0e5038a02b410782cb043200341a98359034209e410d41a183420dea10dca9103430684160420f841e0d8c1ac811d110d08662278359076e0d641a980e5089e071410c821b05c21124165841f000a0d4c1ac824d053a05941b0424d84a218ec15c421b86ee28bc165421988b60d6435a420f84ea113c1ac8a2f038a0034072828104fe09ec19d82cb113a224c39e8591115d07161ac8363001a099a0aec11d0fd902b62278359076d023e05680e7001a03941a9836306b20d0c107808f04f209cc132408f887200140e28a5315f611d45498451089e128c03b866f011e1d140eb858902ba26aa107c2710d65057622784510872001457d8a9300ee1d1452e40ad815a039c072835306b20572056c27d01ca0d4c1ac8377038a0b2c0568a3f040e083a0e2c4a114ae063c51f40ad88d6128c227845105f610e41ac887708c6039c00281d7011e024405681c482bb10e400280d70432086c5298afb08ea2a4c23b8451089e128c03b866f011e1d14165815c8433086425183cf02b505762d181d702ba164a10cc439043211c4107c20f02b50866582827d08dd06962e785c5058e171a0b7c487034a0864288850f09f615a40b783e3049919be0cd846906f118965e487088aa700ec2a943a187420ee2306c2ed146d065e0db81968bdb04b4460448d8ca2194c24686128b430cbc5a7406980d20b022afcb45005d02c60c9818f0161134e2f681db0c19133e00a8acc85b70c0416782da87972a3c2698555099e004c1d7813f0b42157c1e540298036096c014456f8d9a14ba2b1c3270add15462b1863e80cf002c033425f84be26da202c3dd16c10ad61c5828883db06dc21641e983da292a086c1e90219016e2028a9c80af016c02b429985320ad2295ca5307790666009813f160d06561c0811c82cb059401f85510d45059633781650082059401d82710d1206640ca80b10cf21aac05f852b00f61a120b2c1650d4516e62a185b90c49168654784cd099e145c25e85a104751c3e02c88888b430e1c31f44b783fa012c25b45858b4616141ca85a08e17205c03d882c8dc704cc5cd4471840e11c2088c00d02211b66441808310611aee46f813311a11ace13b82648223044432f457b8af620d2353c07f11590c2618383088d1721f443a830d10e1198601b849f0fd9197e06980ec871b0e34436465d823a26aa2eec34704f228e22d8c8c700fa26aa1d4c359075116be096813512e916262d885af0b120e242c545af872a16ba2d8c58d0b660e2c2d8438d810a220a1c2c3850bba19841c6865e8bb70a2456a84268997027c26545d980322bfa1dbc42b145e0ffc1db42f38a2a1464331851d0a622a2c21382f3050d15be2278ad905da0a7c2b745d78462166a2eaca3102890c6e18d8ad115bd0f4e09f83d2871b0e2c2ec43858baa0e342eb83850bb50e361c9838d0cb917561ca8389071e175210eca5f098a0874573456f80f2297a2a7c56f162906d600a81b4843b1a2c261421b8942294a0bfc21d02fe086a149c29306610cfe2a1854f067e187a15bc2b715c62b1214dc00f05351a6e5628ae305191a5e0078259003600a22a1c45f0a8518f61ee863c8d2b08cc553455f897a14642af823a86170c2c57a468f95ca00aa345c51d1719164600a83070b211a0e1c1823a8cff0d74538467d955621f2335c34b16a1155e26e80a887e70a2456e854685570fcc1f482aa8a9707f42ab43d385ba152c1e9836b07560f2a334ca591105188601b80588b730cfc2a78595867e16522a1c5b90a9e0cfc2a145b988fe121c23d86208b2b1244335433f892a120c19f454388fe11e430e433f891a19a2182c3050a8627ec57a429b94e2096400d829b067d164652182868b1f0c1c1438ad506e115662278ab08aa700e4001452182fa0eda1b2c4cd0a3e14bc1e18288867f29c41b28b6281f703ec19f837a893f00dc08e449980fa1e42221c5b50b6612042d241d783ae110c2c781cf0b21110e0ed81d30b29100e20184430c2a121c32c4443890a12643114403892a124c23f861883430684565435186a229c218ac87d07c2233a17ac83b0106229a0fac6350b720bd432341ef812a132a0cbc403085d05a657e8b3282cb0074097868e803b059400e869a82cb1acc0b28695025a1a3a0b2c169093e059403c802b098a14bc11181f50a42065c387870b03470f84144419780561314297828706321aea0b4c0df093d059e01c811c81bf0e0401c80de82cb059c0b281ee823f045c1ac800681df2b8c270401d8d6603bc01681a3032e06642a8801d034605a406b8697034603bc2a8816901ae19bc0098a290972198c0188139023e110a00ec553003a0c52290c16702ca14822a8c03d093d03be2a881a30d061564077867c8ab304ac33f455386ae095c12041a38aa2068c33c41ef844607ba0d1c5530346004400785590272159c08fc197031a047c24f85998446056a2acc00f093e059c0b2822303de01e401584c30cc614f433745538022110c34541f582ce059422d808d03e9154601c849e8a67)) (q (ReplayFast.packedGroup 6 0xa0c0b380030262050a0b3c1670049050e095875f0eca0a041e1876e804b009442881430d22159c429443188621cb2229c0190466130c262851d02c22ccc20b804c85ab0b54143439f80721e520a1c847004b21ac1cf84a5028600945798b3908a50096123816d099e009401e8bc088a704ac099875f0ada2e8a0a1c4a5073e11ac0a18b39004b00945894143873e11ac579812b048e114c0b6410585122cfc29680ff0cc614a40ad4025803208cc29681430a3a05840128104894b0e7c25283df099e134e12384d195e611c2267c1330ace2e8a260c03d02d912961cf84a5063e0a1c095852f098a2bd44b744a5848e121e0b680390f3511d61238471807205b2235c12b12dd11163e780370eb50e7e4358445048e05b4099812b073e2ce442d846b10cd0e7e222812b0266091c0b6839f08e2159c5788463880e1d921cfc445025604c4099824702da0a0c23184750ada2bc41cf886888eb091c0b68283080e2bc4136447185021f3a231c4630f9e000c5a489ae88c7277400187ee888b1114231812b08e216444cc8b830f7111c601e876288df20341ed880a88c71b8c222c4450ace118a235c56d12961d32231c44516922092229c03d0eb511160998324886315b44294411810a27f204cc2cf0602026459e4407806e1e9a19cc3390e590fe6016804287c700dc3d043a3806e1e0a1cfc0030e350ce601b879485a32bc40b64249882e1064124426d8e46000c3c641fb84fa26420b6c16d1065072e0078115067105b60e582d1006e0e7c3c9816d025e07ea0b6c16d03960b441368037073e2aec1d18792878b04b443c43a38b1e09f448d439f874620ea19cca9506c60a9c1df844902c509b61688037039609b41cf8339025607ee13e81fa8673163c19c439f97321eba136c037073e09b45cc439f873e2142136c12b0d4a176447a41cb82da0b4412f816d05a215b435d416d9276072c0b6826d120d05b60b688308787116c117416d82da0b4424f839907c22d2c42043a3907e17643c9439f91c217643d7422f8d9a14bc14382fd045d05b60b688f905f304b4473416d873e072c0b6826d8c421d220b6c3c304da127c0b68aab07760d0c5c083e110fa04b447b416d893e00dc1cc82f9074605b4042812d11d905b600c88fb04fa21d418082f30d0605b217cc03703421ecc09687b0858f0b1c28f426d8786045424f800d04da0f6441f426d870209b41418b810686001c02d826105f10f0e0e58452873f20c40e5839f10560f0c01b849f078a01621cfc1cb073d0f161a5813117020f8433e439f873e0f1401b849f170a0d2c5438a5d07461c0c17983cf84fa04c443a43c583960f0e0988746873f1d0c46988d9006e02140d087ae87332e041b7c34307750ce613e88da85a3072c39541fb8b1e23ba0a1c015046614b40b0852d05a2147401241418a3e13042924105846614bc29686630a3a07ec5108a8b16662c3c59f8141078a050c02781050a0613e41cc42d1802a08cc297852d0a62198c28e84bd14422a2c5998b0f004603dc0fe804f020a136428284dd0a9a0dbc19c8503162e0b44054439989b20b442ab43878a5a14c428e84bd099d072e00f828306f6007c1418043039620fa1bdc28100850dde5c0867105122e2c0b48b3f066e0fec29880f5097a0d340d48b7886c3146c587433b87b22d8209dc0130a5a14c433184bd0275072e14180031065058e076800701aa10441fa416182c2058c25741c78396071c0eb40f981f20e7c5234327827e00ca051c0a300fe2afa191c3d9023906be5698322830706bc071818281fb0b2c07e85c885f7172452382ca813b005c5458a21013a2d3215ac2b516290bd61ec89d682db0a1c56a816c858f145c11d40ef81de2c4a154c52709390a8e0e98874853b04b449642938a3a2cca148c08d0b4109d61938b56821b121c2ca40c381860432073c3ff01cd099e059839884a3137c27b424d876622a210eca411111086e0f58a2a84332394444420f935a04bc2d7896283f7198c28e83c2838b04744ed41a589a2153c1c38a5c834308740154193977225e20c6c2a9053905ae2f280e582d601241b040ad845a010a047c0ad0522023a056c08f001a0d8c1ac826a811f0394056808f031a064c0d28359043606820d2c451065612940d2419381ca063404780ad000a064c22884a5034a07140648584838b01e42b08744834b02442c28709010218920d0c3b70595064e0568293011d063604782fd015a0d8c1ac8343032606840c689cb0aee08ea0d0c0ad000a0d8c1ac83430341064e1ac819304e222720c9c08f015a0d6421f889d114e0bf445782cf1512010417a408f801a0d8c1ac80d70686023c0c9873d113a09d444380350d5a1e945ba823a8327023c056800506c60d641a181930343229c4438a5d05ea01fc52a8b771045064e453818d910e08ec1fc88ae82df107c20d82ca81cf129c0f6408f815a039c1b18359080e0aa40d0841b08620edc5ae8193031a11442228361011e05bc43881a5177a22020d2c5eb03b6182a0b7c00504e209bc15c829c811f0d640d083b708a2023c5ae8363015a0aa40738343034a08ec28c853102de21cc26983071606229413e88aa82df0a8c2f586290c4e18b4305830103f6076c0b741a5910621b418984d283430d8c05682a901ca0d641658369043207140d0820f0349) (ReplayFast.packedGroup 6 0x14607a8047961a09341d9810701de01e400b80d706ee00545868165048e02dc340811d16020f8435f880110060a1c17e87d5025a1f8c5928451044a0d0c0fb84ab03e601440b880e308d2119405e815b039205b40238ab6816f091c05b4107961a009439c40f5804a1cca077c02b002e035c56780f4804b005c012825f01dd009601e824702da0094097810710ca0094097802500320f7434d85d910d2044613e8862820f00dc58e802481df03bc097802481df00941d9885a804b03bc012825f002d009601b8025020e1e9c2ec88b481df009401b870e81db272c04289aa804b091c00b8107078203b401b80ef003a0a0c0888151004a19ec2ec86ae82a31e6c2ec8886822300dc1e1849f0bb22bba077c1070782005c123811101da00dc12380ef0bb21e8401e808302d9044608383c1002e091c272803701da03be45387a501de2192076c037022a00341ac811f165e03b4088835b14a203540ad837f02a20e940c7805b164a10ba083c1071172041c01b87a702e709f40b44107802e2aec08381730342222c12383c30a261302083c1730342091c08384c08343068400b83bb06862d245058247007a05b4040833710ee21b41f08b808343091c01e816d01060f8c00c82b704fa22920b9c173006e1ea40d0888a82e705cc5a483bb068606ac01b8a5d0f9e04b43f0417382e606ae01e824702da068400c82b702ff09f44424173848e00f40b6803715e61e820b4c58f1161041e04188aa81b3021443640b985e608ea04ec4770669013e20a8419050900960e58a80802f009404e80b9002e2b3c03f8af3002a08cc2c88313162606d4296838700c6017c3318161167e05a41628a8b0206105c2a54017813a005c027859101b209f44ac8b49125e036e096887481b3091c04e8025002e2c040278af102da16444ae895f17061b2a05cc017048e02e4579839f02d902e604e8247002e2bc40b680b900721f1c5a487bf025a1ef205cc247013a005c578816d00721ef409787ca816f2bc4238409d816e09f404e40b7816e163c05c409d804a027405cc017067102de00b884e813b176404e404f809e005c0978852813b005c42a406b80fa21d2027c843002f009400b8ab9097a14c45898025002e042459f8ab909721474599838906da105c25e8531050e2c3c1f080150466058433184bf159e04c40958af10b220acc161804f0aca28840fe85df09e613dc27784d909be143c054817f00d603640d5404f802e0094099810902562cfc1f08591009e027414084750fa902761238b01021204ac59f83e115e205b41368996809f1f6c13f899a802f009400b8af3009e091c00b8af302da00e41ef404f8bb204ac589858f0a5e14b426286630a3a2c245108a8b162a109c02781fd06da01160a382510151005e0128017008a0274095858f03f50276022812b05021f52022c0450bb20af2022c29d0256154c3ea4017817200941c08283048e005c04e804502da0c7c23a8aab07c2108c1db865104fa0cd204ecb490b1e0f3a022cb49026204ac01c87cc802f08cc12380db02da05cc00c85d90d722b0409585cb0a5e14b429b84c50cc614740158a211516005c58a842703fa02d405b841706da0abc0a3809d09e6041c21284ff008a03620b9c24701b605b4095831f050e14bc29a84c5096600ac03c817316461f720b9c28306d60f6428380030736108c3ef844f157a1f5a06dc38101b60f641f081730b1e04c45558315170628720b9c0db07c20f64098823902e602342ac426d80722aac40940db816608cc144852f0a6a14b4098812b098a12cc331851d005601e413680190bb21ae416285db15162c542c781fd0832013c1b6814709e613dc26c84df020e1094054839d00d6036a136c559051214d4259817308460e6c1b5803d00721c9211cc76f006e1f920b9c87d170605cc01b878f0a0e1e220b9c8070a0e204a05cc133017204ac4ca40b98266091c05c8173047200640958765007a05b415b827d133508e6095826c82e700941ec8133117102e611c8235004a04cc1198247051214bc29a852d0a6214dc09584c50966198c28e8509005605cc1e0826d00320b142ed8a8b162a1d940b081fd0832013c1b6814709e6143426c8107007a05b405c80b5016e0abc21282cd09fe0e741fe82a484db04cc2314173804a0a24099852d0a3a14d4259812b02e604c443c826d04ea108c1cd836b0f1a00dc407426d8506101c13642758072203c408850704ea201211cc025048e08e41fd83e1088a1294543834b025611d426784dd16de05b226ec0390fa9133e17981fa894b11d43b880370fd2163c13e89c888eb04c419b444587b2092c54385190a6204c4143812b05fa265c1c083c3178a0c521fdc025051214bc296812b0a2e147454383fb0eb600dc3e7837104fa25c21fdc2890a5e145c543812b12ee0a242978517150e04ac2ec8444847304cc095823904310e8e1978458869b2c941798aa4866f2aac5a4887c857b04ac4cb429d87462002125c12b12ed08e602c80370ec9059e24b85e8828315841708005048900960a08af1004a11d408e4143810a0a7207ac4c3098e147425e85191666289c5bc8239047603d40d4833707f60d320a0c141004a047424f828302ce000c1408756828300940a1801502820afc125828705860af45464143804a2c3408e83b3093e)))) (q (q (q (ReplayFast.packedGroup 6 0x9e401283bd02e6038c124806906621124171824d033e05ac0e3886e80d302f40b9827902260ef4522836304ca09340ce82b900d1093613c80f9160a0912124c27902e603e401283bd148a02f41b18039046609945a4833105fe18dc31983890c6909160aa83d082e7009413c80bd06c600e41328244801305cc004838b0bfe074c2f74247803a1bd2122c15b0292081e517820385f608ca05cc19b040e080c05c41d98c3a167c0ec85fc84831bb437c86fb16be1bf211cc0c9058108ce08e89ba83e321c44d8887516be269a03fc07f0f6a025c3d641c1889607040f841dd8ca20774329422f949210cc0034225937e0c0c4e0420d9492298c0034205836612a20fdc6a7105107d632a865308fa184a036c22303e2083421e822300d900260d5860e800b001400441dd88f219520edcb7b10f9073e24681cf0cae125430b41678bee059c2f941cf8922123c2458614839311ec2478618837307d42f882a30c0106d60e985fc8357076c0e785e6834b07742fc81cd0c0d06864648870829f056c0a780428317100c51986510906184a00bc18b002d064e2d3847f0b51062e0c583950b55062e2d983910b5906062cb81cf0b3904362a185b9067e0434245862282ff15841dc41738b86076c2e0417188ee0cc20b4ca8302561f4a0b1c1b91651058608485410c7d05465d387c6820b04ac3e740f59372235205ec279017902c6058820481bf0d2c5c040bd804a212401280bc8147028c42440bd8256217205cca4707a1028e095813112c901b60c0870c80a312643cc4047890616d2012c051008e2d245058024808f014455d801510e2011c03683bb06860a043f387170f6d01b6023801510e200e45d8404784fa00540288abb008e0eec4b4834314ba01b447f4047802a21c455d8a0b004a0eec1de83430892011c044816b025a1b7a023c015008e08ec52e851500fa14741b888ca8033006400a80b9118a028c4e040b9805a0652028c0bd169200941c08567002a037c08284c3098e198c28c80b9169200942b3827d0032005407a855b00a1041608288d715ea253a082c8eb15ea2e5a06fc0bd169200942b38381002a00e40828b49004a159c00a80df024b04ac4b640df9692037c01240b9850202e2090c3810171041608e893e81eb243456289f481df04744df40e5848208f400282e50ac102f600a8766817304743f3407f813e293a023c0151382231400c804680db005453d89c080a323fc56289c0804b00540128898808f2e1c54d4025804a2aec00a8674804b00940168015008e013608e89c2808f0134012824704ca00544408019002a1cdc02381a500f201fc40f805109721454011823b01fe0d0c00381b30b91013601e8015110200542bd836f14b9011e4258a830e6d009600a82810f3d00865a58aac802f162c2c3838f0b190056023806d009a059400b8011004a0a0c12380b901ca0d744db8245054e02f400a802b004204bc09a8079050e2da417e811715d2052c0b1886906ba045c0a58011048a0a9c1a0844d0c190396036804d017a0054010812f0826219205ec0bd009a04bc07740bd817a01b205cc04d0172254a026c105008e005c00880e506ba0914153804d048e01b407a801500560084143875902da01e400e81690d6e29bc08b8b3702c6111c45d40e5809a039407a804d02e5041602680b9115103d602680f51172154c3d340f5802e011c55d82810f4d039603688b9160222d205cc06d01ca02e4097824715e605b4077c0390f2d02e603680b901cb00540108b128173091c579816d008e005c55d8ac280db01b4012821e816f159c540406d804a1cfc026c0171576011e05c8a41017202dc0778015008e222200ac015002e035c11984c3098e131428e8161097a14bc1248b3300460a241c5804c808f011c07780b9016e005c123802b00f2008414482870eb205b42ac80e500da01e41dd83bd14161124379816b0b6101b605c83e1032500860158015002e035c119852f0a5a14c4331851d02c212f45108a8b04922c3c011802101e6012c0fe8a7f0352062c58084f5028e04940908503095e0a5c03684b481df02dc572802b01de02e412384870172020443640ef81ca02e444440e59692011a05cc0b7017202dc0238b3105fa0afc14340b98976147c297836116f102de07a80b7005a016405b802d008e0094117844f023a17643a0802d023a00941dd839904fa0d0c1f080b90f1102de05b83b3004a1cfa05bc047004a0f0c05b8715166a154c38f40b7845e113c01280170776282c1a18b8105021c9c1f08720808f011c05b80e501de0414083c9cd025e25ba082c01701ca011c05b80ef01ae25bc08289cb08a6045c5978359005604b403c89a914c219a2082c047016e0394077896f048e2ce40b6812d1352088c08283e116962742077c02d172a047435f80ef144e154425c8383052503be15a8391058d03960728b0d0439039602380b70d1e2c3400b80d70d3a1a6442d80e5111617641b2813b05aa1a52072c047016e1a3c5868669002e01e4028852d16e205fa05bc047003200b401280b70ee2016408e8aff0f061d7c1cc83e10f0a04b413e876d069a1dfa05bc025161a1cca028c51d162a0da43318a8b0126288409c83d107760ef420e843901ca01c2023c051008e02dc01c87e880a3014405ec24705a102de02384d30f35) (ReplayFast.packedGroup 6 0x57c07081d100fe09ec0b682bb06fe085c04d80970c9a193c0df841901ee135a03fc381061a0f6c2308655042216ec5978091023a01fa048c3e7031e01cc04881790381023e00c8009107e10dc455407d945a2cf202bc3e10239006601c8018808f19545088612803300640ca80570cda011a034c0091141011e23b81650016006402b803d0012011a02bc0570702047400cc019169211dc0b2800b1049015e01e800908ee0594005801900ae01a45a4810f00fa21d4098875312be1f2442883cb125d01f600486cb08c209ac3234057807a015a034c46d14a6148202bc057021e1dcc3f589d316c2250a02bc10f1692015c230806902621dac3f08b61135501a6186893705120d9c29a81e303be0aa202bc7750fe225145b089d8803300f402b81950031015e02b847702ca002c047405780320e0408e847702ca002c412800908ee0594005811300ae0a2c296866300fa0d9c03c812b034e044c23b897712e21184198865480af002423b816500160f6c026c24b1289006623b81650016002403480190426015c23b8009021e013406080ed051e14bc29a84c50a2e149c015823b06860ee421f849d018a02144ac846112b9031643a84611279030623b804d018e0d9a00cc16508ee01a400580090032015e4388bab00ae0314096875c80af26fc11289c108820b3c02b404792ae1d4406088508033006423b816500160134004810f00d2011c2398a9308da294c0cd818f0cca0f9c1f7817d039e0de40ba80c9070a03e432e4047803211dc0b2800b009a002408780690022032402380c701c603b6335811c81c721443a686cb017a24941e587be818f11dc026828b0a5e14c429f84bd018e04c4071876b0c7e1f82071c0ed026204243b540c7926e250c20889408033002423b80e102ca002c026810f003211dc21a401988ee0062062c16912ae03063e283cb1255023e092893e80d30ef403482230012294c08d407d924e25143e08a8f0e9d01a611183bd0012050a026c6d302260c3418c87fb12b22a0c5024019866207d200bc3ff00420832008c4030316004424b84890ccd00460c584030c3e120430d400b877a002400b811f001629441ac845b022e0d6c062400b802e0d6408b83bd0012002c0088a9506fa197c01082ab1751002e1de8017022e047c0048a5102b620bc0bb83bd002e0d6408f8a51009a045c478814b06b60e04225840f14c200640058021074a0ea41b9824f031a0fd200cc0150031013600b835900120ef45298021023500661c08121003203ba00bc3bb077a023c00b8abb009a116c004806901ce00f40e2826b02b2089c1658a39155901a61de8017029a116c55d804d10fa0024529803d028603ec0e280690306075c17180c104d621f40dc83d900eb04b44d24069807a2aec004815b04d601a2026c3bd002e116c03a8149077a01d4073801708b611240048a53007a054c0ac804d04d621c400480e302de033406383d7029e05ac03e88cc82a7039c004810f04d6038e3228647019a120431a4075877a005c03a83ba818b056c4178b7e80eb00240a1803d08b6294c0a680c510e2038c0ad818303ae0b8c201807481c700240a1826b01c601320a6c45b089228f429c8089033e05aa062c009007a043c0a18a5304d6183c32284830c8d01d60b381ab0369005e55d8017018a01d20a4c22702b2001c2058b7e80eb002401e80fb038a054c0ed84c8802f0314111803d077a00240a180fb038a05240a9801701fe01d4144852d0a62053425e863f0f5501d64098b430f1d005e225800711e2079c0f4807503f6005a0a9c3d9117903ee4c78a0314021fe407d89c682930d0c0e281490d2622320a6c7850eee1e242eb87688293287450b8b5f13bd03161de814d018a056457540c5877a053407382230402002452983430292033406280c700e60684221814f8326124c24285b6829308041988223018a031c039810f02921d142d2414d877a00245298143023505265c081128287291453a8a5682370bfc198818a82270c6418689c8808f16cc023859e821f0f841ed811d13b103f61b183b881f70f2c3be40f9834a0762071c15500d10386239846d031e0f9c21640d396d62a5205ec131028502e627881ca80d30e0407e405b945e08ba012c491039100865518a250236001a004c0bd14160022005c11d137900261dd800900d209e41de84a302a602f4047822902ae0f4407d802080130eec13e8281017a009413c83bd06862aec0348451089e10fc005811502b605340a4853903e202e41308a4705f6016c00440b993c627b44f482cf0602015e0428a88801702f41d8802504f2091c1de808f06862aec0348451089e099405c80e101c603e4588853901a609040f8810f03ae002c02b82390085034e0348279017203e41de84a1048902e60128279017a2aec119826506860ef40348451089e056c0a7814d029207c40898539148e06cc0044069817a2aec140827d01a600f41dd80bd022a00340348279077a02e4582821b01d203ec0ab83d081a70eec0348279077a02e458280d302a703e40a983d081a709e401283bd00d202f4047823304ca039c02182fb0446089c0698aac82e70fa41f7845c80d30eec13e8068822709e4012815b007a0524132820280d3009413c80bd06c601a408a815b0292098408a803706c6081a034c37b017a)) (q (ReplayFast.packedGroup 6 0x14c402f80630cc612f429e802f004607f407786d514fd03be0958101028e13cc37284d880230a0c43e801110e9036600a85cc8097012c1418009002a09e42e640a5802602cc209840507ba18f4022852d168604bc18082cf0cc6040c085804f005e02940fe814709e61b1c26c404b80960362076c7130e2203244cf40d98506002400a82791129012e29180b300962df406c80e7802a0e5a025c01308260f7431e80450a5a2d0c0978301059e198c081810b009e00bc05380a5028e13cc34684d8808b004c20983dd0c7a14bc29683f3168604bc262866302062c2401781fd00960112065cb1d0195036612b837506ba045c1d340cb8f520a0c00487a6818f04e40ad402796062b740134073818e2422002c07100e6012400288f103860cb2064c13b1625021e06480871049032604380c9052a1d3a064c0870196032457980d91372088c08280e3962614b429880e18cc612f45b940d98f82036458940dd867625ca06cc52d0cc62a3c49340c9810e0a0c06482188197021c57980cb0072239a065c12b00722352064c0090099031e59c87f08183130c26286630a5e0302061c08516c9021e04380c281832c0c0608972818703645b240bb802a09ec43f40b18f9e04bc3f7408795e6021a047c40f0185021e10e82d30162023c04386d90175021e043803901861e6c399885b110e03165478ae31605030e5978359022e2982060ca8f16061fb2058c2d30cd2023c05d80b110b502ee01584c50a5e2be4581890b120a114459740b180721e6c50f8732811f0a0c04740af84b20d1c14c8b62814315bc581409d802a224204dc31d084607fc0d14097862618d2048c015112d01be005894680d70cbc5e24069898a145c0484065883e094a02bca350ce1011e00a8894804b0c0418789168043005442e4011861a006423b8009004a011c0328057066a004432a846100d1004623b8019008e019419a800900ae009404d83db004200440ac80990d9500861ab847700421b2a032c047061a11dc004806b00ca118419a807e80cb01ac0238025003211dc004806f14a60cd41868065012e194400881590ba2026453285f301ba108c428409986c62a5440c8006812f115423b842a80cb0c3421f83b1003a11dc032801102b22aec2e88a650be6037449e895d03c20262032c17307d610fc20d8a4907fe295c07383f50be606ec309843b0afa180c0e688fd00ca26d2037c0090032011c035830d08ee0cd423b807f012e117c0ee81b700dd01ae00483db07c222da023c025061a006423b800900d611841ed80470ada0d5c02b8655013605c422a82e305c216d40a08a9509ce08f451e817b15d218240ea85fa813714cc00c404780d61184186804680ff11dc32a8a1114a601fa023c3db08ee0024023809b14a6032c2c0817108aa0b84215864b0592199a04dc00907b6011c23b83b70a560334086409788ee07d403fc0e1039d01ae0048019004a01a655d86ca80af294c2994025861a11dc0048057004a01a42308335008d01a6012805708ee0024295830d00d60cd4034406b804a015c00c8477001214ac1998567061a11dc035822102ae05642f085d100de07740f581e50be62b5c30180dd024624ca037c1ed14ae0d7c1dc406b861a195423b861303ea062c23e845701a62914524842d0ba217cc0dd80dd0afa23844ae806581760262012c009169211dc295830d077a0cc41118477004a062a02bc01900120f841ed8567116d009601c8a25105e058a00cc0251136015c012801908ee019403580c110ea0204012806b001206bc459406b804a006441c406580ae009400c800900ca01ac43a806f010206ba037c12d133901ae004802500ae2214364834311660f6c5c0406988b611dc17381dd032e07d2032c91d102a0f6c18e8b4900d60d9a02bc02511360094032800900ae1b040d7406580320094004891d121e245448183db0ce5015e4ea8b0d14110096063801900ae02c4062806900fe00244508477001211840128871042a0c4401a808100ca0cd429586190b5216f403780c30c0a074c2fa406590e211dc0018461042a0c44050809b066a00242958037005a21c430c812d00ca15fc0ac81570ba6178c13d80f303521bdc2ea407f804a002443888a108c208541888477013a002429588710c3202bc2de80970bd901a600480570162031c0628019004a21c44508461042a11dc08e83d710e20024295807f013e2ec2012c47700120c440348461066a11dc295845b0d92011c173865b081a122c01283b50cb1011e23b80470caa084c5298b53039e0e840ad40c7818a02c402b8069018e2db44c340c79132175c1e440c580ae2202058c01900ae20d2048c02b00f208dc1dc407f8b7e02c430f4057803201fc02b809101920c3400480c7000603140d78b49010209ec43740c981220c3400c84770012222c23080e2818b09ec0b6409180fe006404883db061a002406280c9061a002443d80810851032635e86c8818b0314143405780fe006402b80c908c20c3423b80e3801214ac46e40c98012222c1868009018f031c1b38b490a25031e14580c58a5e145c174845b11fa04b447a40c1866a116202bc05701230f6c047c009111501fe186801908ee0024199808f08c20f6c32a804708e62a4c508846d14a62d4c0ce819b03f2084430181cf07e20fbc32985e10b76) (ReplayFast.packedGroup 6 0x4cc4ba40658fd2273c03289cb018a25ba032c9cf020e0e0437786f10fd211ac4a084e3005619a4047838c804f113c597401180020044032809d007205b40368283016e00540388897002a2124013889280e300544a580a280db05b400a88970506099c44a406584f6004202fc12f11e9014e09588ec8023004407380150506014c05b889480a70054018c05f10b9004613b8010805f24a44704023818a2182010c223168d0046000801101ce005414180210fee02dc3e1812b0fa100860108015050627bc05b8949025625fa010c01505060c1c01089f1016e24c44a6402180460a0c01083db00a602dc1ec80150062252c0174053802a01b44f94031802a028a017c0a513010086145852d0cc62a3c0104023802a279c00a87f513d6014c2968663151e25f2008c00102ca004458e8953005e22cc0118b69171e20e2011c13510ea088c1ea8022805f0a0c021802f0192088c0468307011100be1ea80c7005e0df4078402f805e0a0c1ea801316822c1c09a80ff02721a2c43e8baf08c201fa017c3d5065e08b45a3402380262d0c5838b91168d00460178011004600c202ec42100c9008e5a480710046017418e83071435017602e8223011a0226143852d0a62198c25e853d176a032a038cb49052201c2018c03114260f6c50a8a070ffe01b604b80528063159c044828300da0a1c04b8b8f00621b74005891880db0a0c17e830905fe088c22884ad095606cc03640318112004c2988097097a1b740188a29141d008e40783db102100460178023002221e404c838106fa030c14381310a5a14c43e586d10d9e04f204cc8790af204b41ec89a2812f14c425e852d0cc60a0c29e863f027203fc056815a8023159c55d8aab002204c4018404988de0f641f0881280631aa442840238046012443c4023804600c2028c95902562642018c08900620c24143852d171e198c4768a8f123100c6044828300a20bfc116803109860384263408990020f643fe4051850e14bc262803180562aec04b402f805e00c4028807181b2017625886428063014402e808d0446030c01887a680bb284c3ff8995025603144ad837d1419014602882830086252c22d808d05da0bf4145852d0cc603f4358853d00ba04fc595405d814e21a2028c56705060a24297852d098a198c015807900860a0c111805d00e20bfc19880510196034c40087fb0ffa15ac401405d9526069c22881f280a3088c03880d6805f00bc5904049825a2652017c0490506010c1418089005e2aac34582890a5e04b426286eb005500be1b3828b00f214b42988663097a2b6c54a836300a2004c01785470c7e0efc049805d01fe0b8404c80ce811302242ac828300162b6a024c049051214bc2628745005501262b382890a5e13140158079012e2a541b180fd02fe012420440d9860e0c7c48d4031851614b433180130062032c5c88b4281af0a0c19880cb0f8e20043fd87fd1006042421184610cb218e415685d28197004c2af862e817b00945034097817a025a061c3071161025e3f189b512720cec4d940878136215a000c001010e005439a4087810e000413d809714da0a0c004874080972a5429f829f00960b7a04bc2770626030c189873b0e361cf41ec828b012e1cba061c56706fa030c39181330e39030e065812f1676030c3b040cb8eca04ac3aa40c38a5a01143a581330ec9025e022852c80e3114410281f6808b198c09f8a770b35008e1be8ada8003021c011804504f60002031ca95053e0c6c025c43f01f90006000804b025e0f54189807106cd012e0008045012e012c06187988097012c06180cb00261b6c36b896706262c4c1ec862f0a5a2d0c09b80630cc6040c275853d096e00ba065c0d706761ee2052c12b018a214204bc0970f2e095c1e28a9f1739025e025809704ae029413b892f153e266a052c25715b62a7c1218879053e021416d409781ae2b6a038c08510b1000614180010085009e030802680030004038812f0f2e0f54111801310ca18f45c98b4080e30004022812f04ae0df403881330f7901c61c083d5026601c405289350656025a052c3d507562be429a852d0a62155433184bd15421b1c53f407187aa0eac497857102510006052800100e21e5c063c22305122d0c29680ff0cc6031c29e407187b21f6411180e280030ebc052804500e2032c0cc87a502561e541b18b2501a6000413b87a280030b4c14182f1060204a419880010ae615d41c98b4081970f041ec804b08de114407e864080e301c406b80cb07b20a242968663151e1e9a065c0ed1011029e421833b10c90296022837d0ace01c42b3886680e3012c09587ca808b1344073804480972c4c5718a8e808b0054141804b04d2011c54f8044809700540258b19161200ac042881d10de2174047805f82562122025c381002a1fdc37f870101b22c4c06b813b130501163ce88490676224a011c02300720114579883e808b0a04011c0870a46032c02586b9004602cc03880a5116e004c20983dd0c7a01142968b4107e604bc18082cf0cc6040c085805f009e00bc0538b4c814b035c1c0837d0149032609a833c814b005438280c9130901c601180a501dd008e00980f311720d8c589852f0a5a14c42628663097a2c24015802f004601e404980ff11e201c441340f381de058442a40ef80260c4c589862f0a5a))) (q (q (ReplayFast.packedGroup 6 0xd9c1a180810d9224f2018c02f008a00440188583109900c60178045005e00440168047063e0d9c08e8021006a10fc22d8030808f0084227831f051601a42974011805a011c0ca802d00be0044027828300420024494802d00be004402783d90d0d013e14180210012005446a832311c100460238045008e00b40ca805f008e00b4008867311b1004614180210012238442880110d260d0c01a8a990d9210fc027805b11a5011e02f801501e9011601680df023900c642281df010d00be00a806d002a211a010c0010c420082002c08b000900860108015111100860008621025e0082013c01500be20c2012c0151115008e00a88868043216c00ac01504f200541418009008e039c13c801480372d8c538869706aa003a00ac0150002008c00d8021004a1a8405c4025804600c400dc3b1003a0004010825900362d8c02e82a706a211241de400f84b2003c013802509fa01540c88379015d00961a3806b1521008e0118895072e008e0008b6314e200f412c801b001e008c14d8115158e009c01281b101d1009e55985dc804b09dc51d85dd0232019a011c00104be007c01183250861008e000825f17110086010809d004a000401e802102da008c000856d0106009c2c180010ada0f640318850804f0054095858307b22602011c0210046017c0b64023804600960108090804700842c183d5008d0086000805f004200940118917152e014a011c025000209dc02f80210506008c54b8045005e009a022c001006e0542017c001152e15b4028809f005e0a341ec8641132500be2968663064e2182011c02504ee017c0108a13017a00bc50683d900460a2a017c0010cfe2e8a012c2770002017c0108025005e00040228b63152e0a7c182899d0256257a022ca1900de0c12012c001006e09dc02f8af3004a15b454b8793008a0f64352404580022a5c0388b3d0a5a0114416407191b604ac477402595e6000401b827700be00843dd891b004a01c448f83d9051614b402288f280e3000433f88de80df0a7c5b1402792ba04ac013402f92462a5c017405380a62362035c19100cd017e01e80008043254c13b802100be2cb4000867f025e26744d083dd00f9008613b867707aa01f4010400b806e0006005801500021cd2024c563134900d6050811c80030004141827b00850006024800b000201ac037803500722eec22d83a3170601c2035c2830002002c024806b00e6002401a407380720164046845b17061564038c11d0ade2c0c1438787061a1e3a035c00100d601be01c828300120162035c00b000200e43a08729023a2c0c29784c516121ce2024c04900161cc2024c00b166900d601c80588023139408e400b801600440008049006900ae36684c508b6144c0154065898a145c015823b01020d0c364887c809f24845c288e28093012413d8015063e0a1c29784c50d9a00ac22d808110dd012613d8470806b000400a803504f6002a01ac3b31129002e00880010506059401a804305060164004811d070201ac0058049051214bc29a84c50d9a149c01587a300b2116c21f811d07020a0c004806b0092013c40987e500b7077c04d404f85060164004806b087e04741c08049060e013c3d5400b823a016c14180590012004c105834f0a7a2a0c0358381046a09ac032800b10a901961c08283001208c43498b0307b20194297852d16860cbc366839314a610d432482f7078e140202dc11d00b60162032cb03166214ba02dc3810506002411a826b11660e043498b0307b20d0c2978b4315321b3407f84350b91013e2118461093500d600880010506010c08e838100b2158c1418009046a0ca45c18b310a5e2c0c144810f00ea0c52013c9950012265a008c28300220004004828100b100460088001161a005413d8890804714bc26281ad005500460008011161a22aa008c011000208c402c811d006a2c0c5c283d90d260d141a4852f0a6a19c426285550056008c5798b09010a0a8416c82d70a060eb41d7813709da13ac1f284db09de105420b8185030e062402780a9079a2b840a24023823a0f643388023146900461d980018002004439940018022000439c80270e7e1cbc095872d025a0d8c3648730804f004410f4021825e218a008c01104f20054141800901ce2252008c01101760044000802100e6009c3cd8b3900e6241406288e6804f1e6c013805b167224041fb80f480b7004c1c0806502660f545b488e90a5a14c436286c30279009e01387b50fc20204233402780de004c02d802715ee23e2013c01300e20f6c0988af71216009c46a407191d20be2037c06f0fde04d43f0406f8702004c032813300e1019657b890680b72bdc48040218022222c010828300020044032826b00de01fc0ae8b030a5e131401580790ab21fcc18e8423020a1f0402d8637065203343f5861108c2077c32481a70fc101fe0b2806f00fe0a0c0448847018200ac03c85590015022600a827712d60314119407f82560372037c0b100de0a242968663168603fc29e81390b32083a037c3d505e900860b280010022222c0328021050601b403f801900de113c2ac8b2f011a209203fcb83104a045c08f8b2f14a229d40bb406d8256216a010c0b1070201b401082fd050e14b4298869d0d3204f2010c38111120f54010807196d204d429685310dd21b9c09e406d8256) (ReplayFast.packedGroup 6 0x143ce4009800a1c6a003c0050021000e03180250012000c0274005800e00340028007001100160038063000a010403f40078082001600382730009001e0078007107d0016002800f801e0034138800f001a00fc0038741000e2b24459400f801e09cc004400f800200fc0078001002609c439f8895056222c2009c00f04f2001c45c400f801e00fc000400f801e087c03084cb025e0442007c007164d00360278007802e09c4016807d000e003c00a800d00b21cbc09f812d0e62116c36684cd002600ca006c007001a003c3994013813e1cea006c00d1576001c0078017002600643b2807704de1dea009c00d002e2d9c007800700262aec3c54013801a005c5b3800f000e004a00ac00f000e1ce4003800f002a01f45b68732802b005c00a800f000e09bc0404019801e001c10f4015801e0034003807d002a005c5b382550f021de404183170ec604bc270878b0096133200ac00d001e001c54f800116ce1e2c009c12f0ec5003e03e8061010e00b401e807d000e01840078042801b003400a807d00c2021c007c4cb0045003600a807d00c200340438019004e02ac265803104ee006a006c02d0702047400e801f001e005403e803d004209c400980290056252c006402b8aba02fc06d402984e21c2c05f886280270054009807d007a04bc38580bf008a2afa010c01f00e2008200fc00f00fa0054030801f010e01840f788be804709c4431400f805a0e0408e800f003b216c0958846801f005403e803d17120074010800f12961522007c25d04e2003c1ab80e507710086039894b00ca04ac034401d80fa0054030801f003a021c496401f8256218400ec07d0616005200dc02b0256007200bc007007a0fe2006c6e10019003e318800d817e22c2003c01f002a00fc08a800d00fa001c0418317001e01fc00d825b0052018c1ac811f165e10041d480170a8a129c592815b00de08240c0401b805a003c00d807f0702045400683c100b60d645978b1b0cbe03541bf83a5002e0474592802f025a01ba00dc56d0001003e003800f00fa2db4029400f807a003c00d806c801f045400683c104b21a5c5388355001e08fa00dc02500ee0142003c00704be0e040168a0b00fe016a003c02d0036015400d803d0782008402b8115001a001c03a8a5c804300b4010808900a62aac011806f08b61b34266853b006a01f403d8051009a011c09f82ef00660a7c05a8078806b20dc52e4023825a0142010c02d07620164097802e8037006c02e8037004e02e4097806a8037006c01a813f09aa008c54b812f00bd006e08a803d0782006c0428049027e135403380210171012602480b900c90216042812f0061016e08e805a8113016402d407f825e014200ac015007e2f0a00ac07f0029020639a80770e5d001e1c083430456001a03ec07d005a00f4040808b00fa00f4416803d079620c203ec07d01122d9c01e808d153e095441d883300ee20b2046c08b007a20b409f812f09620baa045c089007a00fc39540078686023c0d980068113001401ec041005a022401e808c811302cc044808a811f0d0c1c2408d823a002c1e58050811701040294089808201f455d8000810f04fc175408587a6014202ac11d00a9020608e883080fb01f403f804101d501fe095805080fb20ac020801480f30c841f6407785ba296c27040018002098a03ac0010af501ce000876680e300045ac406f800221c2036c001113901ae00089fe80d300044aa406780022792032c0011319018e000889e80bf00044fc405d800227da02dc0011389015e00089be80ab00044e1405380022202028c00110bd013e00088a0809b0004451404980021b7a023c001103d00de0008706806b00044c34031800225ea017c00112d900ae0008988804f00044c540258002223a011c00113c1008600086f8803b00044a84019800224aa00ac00110950046000879e8017000439b4005906a000600080370022065400580150506008400480050f5100560028015000200dc00e80190cc20f6402b401d8042007400c8001000a005401b866107b20c7c01a836708b62d5200ec001000a00dc02f87928033000401b8011802a1e6c002c00505060084004801915e622ac00c80110b9614bc0028283004200240154019800a0a0c010800900be20fa008c021004a0016008802114160014016811d000a00840088001022a0a0c004869306862c6c0038a3903660e12002c019000a008c569801c804702cc00a86d8803b172c00c4005804600640088021004e0d4c2e580210022000408a80190762007400a852d0cc61a7c42d832701260254096881b000a21b2013c01907b200440008115002a2c6c47880d1051214bc29684e90cc6216c1d7813f064e049c0498095037a01dc40d4019804e00b408e802700be0f643388aa90042009c0168b030a5e017c1418019006a113c19a8b308033017c13b816c80230064579801080330a0c0108011002a011c017803100320c7c01082870a5e1b342278064805f011c0178011005a0a0c010800912ba172c285811c806300bc018802d05060084004811d0ac60f844b0812b0091011e141802100120054026802f80620f64016811d005d009614180090049011604a88c2806300bc008858300620a0c0108009008e01144ae4047806200bc008804505060084004831f1702)) (q (ReplayFast.packedGroup 1 0x2c002800700260024158826f0019003e008800e802700fc003400b84e2001a004c00b00760022008c0410072001a002c0050f45003e0028792801b) (ReplayFast.packedGroup 0 0xa001c0088001076209ec00140018002001e01d8005801e)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok16703 : (runProg 6 (evenMask 217) (s16703,get4 s16703 0) p16703).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012556.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H3_R1_H3_R1_H2_R1.H3 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z324 := (m.lowC 6 0 [7, 4, 14, 22, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z387 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z583 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z673 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z685 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z686 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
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
  have Z742 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z744 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z754 := (m.upC 14 1 [15, 12, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z799 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z830 := (m.sepC 16 (by decide))
  have Z859 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z888 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z890 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z913 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z935 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z977 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1003 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z1004 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1009 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1043 := (m.upC 20 0 [21, 22, 16] (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1046 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1100 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1103 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1112 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1115 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1162 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1168 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1182 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1183 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1233 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1235 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1244 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1249 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1258 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1269 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1270 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1284 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1295 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1296 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.pinC 26 0 (by decide))
  have Z1361 := (m.pinC 26 1 (by decide))
  have Z1362 := (m.upC 26 0 [27, 24] (by decide))
  have Z1363 := (m.upC 26 0 [27, 30] (by decide))
  have Z1367 := (m.upC 26 0 [24, 30] (by decide))
  have Z1368 := (m.upC 26 0 [24, 18] (by decide))
  have Z1373 := (m.upC 26 0 [30, 58] (by decide))
  have Z1375 := (m.upC 26 0 [18, 58] (by decide))
  have Z1376 := (m.upC 26 0 [10, 58] (by decide))
  have Z1377 := (m.lowC 26 0 [27, 24, 30, 18, 10, 58] (by decide))
  have Z1378 := (m.upC 26 1 [27, 24] (by decide))
  have Z1379 := (m.upC 26 1 [27, 30] (by decide))
  have Z1380 := (m.upC 26 1 [27, 18] (by decide))
  have Z1381 := (m.upC 26 1 [27, 10] (by decide))
  have Z1383 := (m.upC 26 1 [24, 30] (by decide))
  have Z1384 := (m.upC 26 1 [24, 18] (by decide))
  have Z1385 := (m.upC 26 1 [24, 10] (by decide))
  have Z1387 := (m.upC 26 1 [30, 18] (by decide))
  have Z1388 := (m.upC 26 1 [30, 10] (by decide))
  have Z1389 := (m.upC 26 1 [30, 58] (by decide))
  have Z1390 := (m.upC 26 1 [18, 10] (by decide))
  have Z1393 := (m.lowC 26 1 [27, 24, 30, 18, 10, 58] (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1477 := (m.upC 28 1 [29, 30, 60] (by decide))
  have Z1483 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1570 := (m.upC 30 0 [26, 22, 14] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1622 := (m.upC 31 0 [29, 15, 63] (by decide))
  have Z1625 := (m.upC 31 0 [27, 15, 63] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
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
  have Z2011 := (m.sepC 39 (by decide))
  have Z2032 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2036 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2037 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2172 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2175 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2249 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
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
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2403 := (m.lowC 46 0 [47, 44, 42, 38, 62] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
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
  have Z2452 := (m.upC 47 0 [43, 39, 63] (by decide))
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2454 := (m.upC 47 0 [43, 63, 15] (by decide))
  have Z2455 := (m.upC 47 0 [39, 63, 15] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2544 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2555 := (m.upC 49 0 [51, 57, 33] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2582 := (m.upC 49 1 [51, 57, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2584 := (m.upC 49 1 [53, 57, 33] (by decide))
  have Z2585 := (m.upC 49 1 [53, 57, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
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
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2714 := (m.upC 52 0 [54, 60, 36] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2827 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2831 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2854 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2864 := (m.upC 55 0 [54, 51, 63] (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2867 := (m.upC 55 0 [54, 63, 39] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2873 := (m.upC 55 0 [53, 63, 39] (by decide))
  have Z2876 := (m.upC 55 0 [51, 63, 39] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2915 := (m.upC 56 0 [57, 60] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2954 := (m.upC 57 0 [56, 49, 41] (by decide))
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
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3069 := (m.upC 59 0 [63, 51, 43] (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3174 := (m.upC 61 0 [63, 45, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3187 := (m.upC 61 1 [60, 63, 45] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3194 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3203 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3219 := (m.upC 62 0 [63, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3275 := (m.upC 63 0 [61, 59, 55] (by decide))
  have Z3277 := (m.upC 63 0 [61, 59, 31] (by decide))
  have Z3278 := (m.upC 63 0 [61, 55, 47] (by decide))
  have Z3279 := (m.upC 63 0 [61, 55, 31] (by decide))
  have Z3281 := (m.upC 63 0 [59, 55, 47] (by decide))
  have Z3282 := (m.upC 63 0 [59, 55, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
  have Z3284 := (m.upC 63 0 [55, 47, 31] (by decide))
  have Z3285 := (m.lowC 63 0 [62, 61, 59, 55, 47] (by decide))
  have Z3288 := (m.lowC 63 0 [62, 61, 55, 47, 31] (by decide))
  have Z3290 := (m.lowC 63 0 [61, 59, 55, 47, 31] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3405 := (m.bitC 8 2 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3587 := (m.bitC 27 5 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3890 := (m.bitC 63 3 (by decide))
  have Z3891 := (m.bitC 63 4 (by decide))
  have Z4575 := (m.poolC true [35, 55] [32] 0 0 (by decide))
  have Z4651 := (m.poolC true [47, 49] [32] 0 0 (by decide))
  have Z4663 := (m.poolC true [47, 59] [32] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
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
  have Z5757 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5961 := (m.poolC false [3, 9] [24] 0 0 (by decide))
  have Z5962 := (m.poolC false [3, 9] [24] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 20] [24] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 20] [58] 0 1 (by decide))
  have Z6021 := (m.poolC false [3, 54] [24] 0 0 (by decide))
  have Z6101 := (m.poolC false [6, 9] [24] 0 0 (by decide))
  have Z6102 := (m.poolC false [6, 9] [24] 1 0 (by decide))
  have Z6104 := (m.poolC false [6, 9] [58] 0 1 (by decide))
  have Z6114 := (m.poolC false [6, 17] [24] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 20] [24] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 45] [58] 0 1 (by decide))
  have Z6158 := (m.poolC false [6, 53] [24] 1 0 (by decide))
  have Z6170 := (m.poolC false [9, 12] [24] 1 0 (by decide))
  have Z6173 := (m.poolC false [9, 15] [24] 0 0 (by decide))
  have Z6174 := (m.poolC false [9, 15] [24] 1 0 (by decide))
  have Z6178 := (m.poolC false [9, 17] [24] 1 0 (by decide))
  have Z6181 := (m.poolC false [9, 20] [24] 0 0 (by decide))
  have Z6182 := (m.poolC false [9, 20] [24] 1 0 (by decide))
  have Z6184 := (m.poolC false [9, 20] [58] 0 1 (by decide))
  have Z6189 := (m.poolC false [9, 29] [24] 0 0 (by decide))
  have Z6190 := (m.poolC false [9, 29] [24] 1 0 (by decide))
  have Z6191 := (m.poolC false [9, 29] [58] 0 0 (by decide))
  have Z6193 := (m.poolC false [9, 33] [24] 0 0 (by decide))
  have Z6194 := (m.poolC false [9, 33] [24] 1 0 (by decide))
  have Z6195 := (m.poolC false [9, 33] [58] 0 0 (by decide))
  have Z6196 := (m.poolC false [9, 33] [58] 0 1 (by decide))
  have Z6200 := (m.poolC false [9, 34] [58] 0 1 (by decide))
  have Z6202 := (m.poolC false [9, 39] [24] 1 0 (by decide))
  have Z6209 := (m.poolC false [9, 45] [24] 0 0 (by decide))
  have Z6210 := (m.poolC false [9, 45] [24] 1 0 (by decide))
  have Z6211 := (m.poolC false [9, 45] [58] 0 0 (by decide))
  have Z6214 := (m.poolC false [9, 46] [24] 1 0 (by decide))
  have Z6219 := (m.poolC false [9, 51] [58] 0 0 (by decide))
  have Z6220 := (m.poolC false [9, 51] [58] 0 1 (by decide))
  have Z6221 := (m.poolC false [9, 53] [24] 0 0 (by decide))
  have Z6222 := (m.poolC false [9, 53] [24] 1 0 (by decide))
  have Z6223 := (m.poolC false [9, 53] [58] 0 0 (by decide))
  have Z6224 := (m.poolC false [9, 53] [58] 0 1 (by decide))
  have Z6225 := (m.poolC false [9, 54] [24] 0 0 (by decide))
  have Z6230 := (m.poolC false [9, 63] [24] 1 0 (by decide))
  have Z6233 := (m.poolC false [12, 15] [24] 0 0 (by decide))
  have Z6293 := (m.poolC false [15, 17] [24] 0 0 (by decide))
  have Z6297 := (m.poolC false [15, 20] [24] 0 0 (by decide))
  have Z6309 := (m.poolC false [15, 33] [24] 0 0 (by decide))
  have Z6311 := (m.poolC false [15, 33] [58] 0 0 (by decide))
  have Z6349 := (m.poolC false [17, 20] [24] 0 0 (by decide))
  have Z6357 := (m.poolC false [17, 29] [24] 0 0 (by decide))
  have Z6369 := (m.poolC false [17, 39] [24] 0 0 (by decide))
  have Z6386 := (m.poolC false [17, 51] [24] 1 0 (by decide))
  have Z6389 := (m.poolC false [17, 53] [24] 0 0 (by decide))
  have Z6391 := (m.poolC false [17, 53] [58] 0 0 (by decide))
  have Z6393 := (m.poolC false [17, 54] [24] 0 0 (by decide))
  have Z6395 := (m.poolC false [17, 54] [58] 0 0 (by decide))
  have Z6405 := (m.poolC false [20, 29] [24] 0 0 (by decide))
  have Z6406 := (m.poolC false [20, 29] [24] 1 0 (by decide))
  have Z6407 := (m.poolC false [20, 29] [58] 0 0 (by decide))
  have Z6417 := (m.poolC false [20, 39] [24] 0 0 (by decide))
  have Z6420 := (m.poolC false [20, 39] [58] 0 1 (by decide))
  have Z6434 := (m.poolC false [20, 51] [24] 1 0 (by decide))
  have Z6441 := (m.poolC false [20, 54] [24] 0 0 (by decide))
  have Z6443 := (m.poolC false [20, 54] [58] 0 0 (by decide))
  have Z6493 := (m.poolC false [29, 33] [24] 0 0 (by decide))
  have Z6495 := (m.poolC false [29, 33] [58] 0 0 (by decide))
  have Z6509 := (m.poolC false [29, 45] [24] 0 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [58] 0 1 (by decide))
  have Z6545 := (m.poolC false [33, 45] [24] 0 0 (by decide))
  have Z6547 := (m.poolC false [33, 45] [58] 0 0 (by decide))
  have Z6556 := (m.poolC false [33, 51] [58] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 39] [24] 1 0 (by decide))
  have Z6571 := (m.poolC false [34, 39] [58] 0 0 (by decide))
  have Z6572 := (m.poolC false [34, 39] [58] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 45] [58] 0 1 (by decide))
  have Z6584 := (m.poolC false [34, 46] [58] 0 1 (by decide))
  have Z6589 := (m.poolC false [34, 53] [24] 0 0 (by decide))
  have Z6591 := (m.poolC false [34, 53] [58] 0 0 (by decide))
  have Z6593 := (m.poolC false [34, 54] [24] 0 0 (by decide))
  have Z6595 := (m.poolC false [34, 54] [58] 0 0 (by decide))
  have Z6616 := (m.poolC false [39, 51] [58] 0 1 (by decide))
  have Z6621 := (m.poolC false [39, 54] [24] 0 0 (by decide))
  have Z6658 := (m.poolC false [45, 51] [24] 1 0 (by decide))
  have Z6669 := (m.poolC false [45, 63] [24] 0 0 (by decide))
  have Z6670 := (m.poolC false [45, 63] [24] 1 0 (by decide))
  have Z6689 := (m.poolC false [51, 53] [24] 0 0 (by decide))
  have Z6691 := (m.poolC false [51, 53] [58] 0 0 (by decide))
  have Z6693 := (m.poolC false [51, 54] [24] 0 0 (by decide))
  have Z6697 := (m.poolC false [51, 63] [24] 0 0 (by decide))
  have Z6709 := (m.poolC false [54, 63] [24] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 6, 9] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 29] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 20] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 29] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 20, 45] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 20, 46] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 20, 54] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 20, 63] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 54] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 45, 46] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 45, 54] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 45, 63] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 46, 54] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 46, 63] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [6, 9, 12] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [6, 9, 20] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [6, 9, 29] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [6, 9, 33] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [6, 9, 34] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [6, 9, 39] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [6, 9, 45] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [6, 9, 46] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [6, 9, 51] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [6, 9, 53] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [6, 9, 54] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 15, 20] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 15, 53] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 20] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 45] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 17, 46] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [6, 20, 29] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [6, 20, 33] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 20, 34] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 20, 39] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 20, 45] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [6, 20, 46] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [6, 20, 51] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [6, 20, 53] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [6, 20, 54] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 20, 63] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 29, 33] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 29, 45] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 29, 54] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 45] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [6, 33, 46] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 33, 53] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 45] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 34, 53] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 45, 46] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 45, 51] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 45, 53] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 45, 54] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 45, 63] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [6, 46, 53] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 46, 63] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [6, 51, 54] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [6, 53, 54] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [6, 53, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 54, 63] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 12, 29] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 12, 45] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [9, 12, 53] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 12, 54] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 12, 63] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 15, 45] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [9, 17, 46] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [9, 17, 54] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [9, 20, 34] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [9, 20, 39] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [9, 20, 45] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [9, 20, 46] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [9, 20, 54] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [9, 20, 63] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 29, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [9, 29, 46] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 29, 54] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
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
  have Z7261 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 34, 54] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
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
  have Z7290 := (m.poolC false [9, 53, 54] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 53, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [9, 54, 63] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [12, 20, 39] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [12, 20, 46] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 33, 39] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [12, 39, 45] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 39, 54] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 45, 63] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 20] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 45] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 46] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 54] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 20, 29] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 20, 33] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 20, 34] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 20, 39] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 20, 45] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 20, 46] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 20, 51] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 20, 53] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 20, 54] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 20, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 29, 33] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 29, 54] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 33, 45] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 33, 54] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 45, 53] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 45, 54] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 46, 53] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 46, 54] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 53, 54] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 20, 45] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 20, 46] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 20, 54] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 20, 63] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 29, 54] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 33, 46] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 46] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 39, 46] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 45, 46] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 45, 54] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 46, 54] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 54, 63] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [20, 29, 34] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [20, 29, 54] [] 0 0 (by decide))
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
  have Z7603 := (m.poolC false [20, 34, 54] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [20, 39, 45] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [20, 39, 46] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [20, 39, 63] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [20, 45, 46] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [20, 45, 51] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [20, 45, 53] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [20, 45, 54] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [20, 46, 51] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [20, 46, 53] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [20, 46, 54] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [20, 51, 54] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [20, 53, 54] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [20, 54, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 54] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [29, 45, 54] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [29, 51, 54] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 45, 46] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 45, 54] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 45, 63] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 46, 54] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 53, 54] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 54, 63] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 45, 46] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 45, 51] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 45, 54] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 46, 53] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 53, 54] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 53, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 45, 46] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [39, 45, 51] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [39, 45, 53] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 45, 63] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 46, 63] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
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
  have Z7842 := (m.poolC false [45, 54, 63] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [46, 53, 54] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [46, 53, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [46, 54, 63] [] 0 0 (by decide))
  intro h2 h6 h8 h10 h22 h24 h36 h38 h44 h72 h74 h85 h88 h103 h108 h120
  have u2 := negOk (f:=f) (i:=2) (fun eq => h2 ((cell (p:=z) (x:=1) (s:=0) (by decide) (by decide)).mp eq))
  have u6 := posOk (f:=f) (i:=6) ((cell (p:=z) (x:=5) (s:=0) (by decide) (by decide)).mpr h6)
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u10 := negOk (f:=f) (i:=10) (fun eq => h10 ((cell (p:=z) (x:=9) (s:=0) (by decide) (by decide)).mp eq))
  have u22 := posOk (f:=f) (i:=22) ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mpr h22)
  have u24 := negOk (f:=f) (i:=24) (fun eq => h24 ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := negOk (f:=f) (i:=36) (fun eq => h36 ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u72 := posOk (f:=f) (i:=72) ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mpr h72)
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u70 := (R u6 Z247 6)
  have u86 := (R u22 Z1095 22)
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
  have u5 := (R u37 (R u6 (R u1 Z201 1) 6) 37)
  have good : Claims4 f s16703 := ⟨⟨⟨⟨⟨⟨(R u1 Z11 1),Z7161,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨(R u91 Z1580 91),Z7814,(R u91 Z1580 91),(R u91 Z1580 91)⟩,(R u121 Z2974 121),(R (R Z5668 u36 36) u120 120)⟩,⟨⟨(R u6 Z685 6),(R (R Z7249 u10 10) u74 74),(R u6 Z685 6),(R u6 Z685 6)⟩,(R u103 (R u101 Z2000 101) 103),Z3270,Z6148⟩,⟨⟨Z992,Z7447,Z992,Z992⟩,Z2437,Z3575,Z6591⟩,⟨⟨(R u27 Z1367 27),(R Z7601 u85 85),(R u27 Z1367 27),(R u27 Z1367 27)⟩,Z2647,(R Z5053 u120 120),Z6870⟩⟩,⟨⟨⟨(R (R (R Z163 u2 2) u8 8) u36 36),(R (R Z7182 u10 10) u74 74),(R (R (R Z163 u2 2) u8 8) u36 36),(R (R (R Z163 u2 2) u8 8) u36 36)⟩,(R u88 Z1643 88),(R u121 (R u91 Z3041 91) 121),Z5750⟩,⟨⟨Z734,(R (R Z7270 u10 10) u74 74),Z734,Z734⟩,Z2122,Z3291,(R (R Z6200 u10 10) u74 74)⟩,⟨⟨(R u22 Z1043 22),Z7485,(R u22 Z1043 22),(R u22 Z1043 22)⟩,(R u44 Z2454 44),Z3645,Z6744⟩,⟨⟨(R u91 Z1390 91),(R Z7628 u85 85),(R u91 Z1390 91),(R u91 Z1390 91)⟩,Z2688,(R (R Z5153 u36 36) u120 120),(R (R Z7047 u10 10) u74 74)⟩⟩,⟨⟨⟨(R u88 (R u72 Z399 72) 88),(R (R Z7201 u10 10) u74 74),(R u88 (R u72 Z399 72) 88),(R u88 (R u72 Z399 72) 88)⟩,(R (R Z1761 u97 97) u102 102),Z3174,(R (R Z5779 u36 36) u120 120)⟩,⟨⟨(R u72 Z805 72),(R Z7324 u85 85),(R u72 Z805 72),(R u72 Z805 72)⟩,(R u44 Z2229 44),Z3359,(R Z6297 u85 85)⟩,⟨⟨Z1167,Z7525,Z1167,Z1167⟩,(R (R Z2537 u97 97) u117 117),Z3746,(R (R Z6762 u10 10) u74 74)⟩,⟨⟨Z1477,Z7743,Z1477,Z1477⟩,Z2806,(R Z5342 u36 36),Z7085⟩⟩,⟨⟨⟨(R u44 Z583 44),(R (R (R Z7221 u10 10) u74 74) u85 85),(R u44 Z583 44),(R u44 Z583 44)⟩,(R Z1865 u108 108),Z3219,(R Z5857 u120 120)⟩,⟨⟨Z913,Z7409,Z913,Z913⟩,Z2367,Z3472,(R Z6434 u85 85)⟩,⟨⟨(R u57 (R u27 Z1269 27) 57),Z7566,(R u57 (R u27 Z1269 27) 57),(R u57 (R u27 Z1269 27) 57)⟩,Z2585,Z3866,(R Z6813 u85 85)⟩,⟨⟨(R u22 Z1517 22),Z7770,(R u22 Z1517 22),(R u22 Z1517 22)⟩,Z2876,(R Z5568 u120 120),Z7118⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z7167,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u91 Z1590 91),Z7835,(R u91 Z1590 91),(R u91 Z1590 91)⟩,(R u121 Z2978 121),(R Z5704 u120 120)⟩,⟨⟨Z701,(R (R Z7254 u10 10) u74 74),Z701,Z701⟩,(R (R (R (R Z2034 u8 8) u36 36) u38 38) u39 39),Z3274,(R (R Z6174 u10 10) u74 74)⟩,⟨⟨Z1005,Z7451,Z1005,Z1005⟩,(R u44 Z2441 44),Z3587,Z6621⟩,⟨⟨(R u27 Z1376 27),(R Z7607 u85 85),(R u27 Z1376 27),(R u27 Z1376 27)⟩,Z2652,Z5083,Z6877⟩⟩,⟨⟨⟨Z191,(R (R Z7187 u10 10) u74 74),Z191,Z191⟩,(R u88 Z1650 88),Z3096,(R (R Z5757 u36 36) u120 120)⟩,⟨⟨Z747,(R (R Z7280 u10 10) u74 74),Z747,Z747⟩,(R (R Z2165 u74 74) u108 108),(R Z3312 u120 120),(R (R Z6211 u10 10) u74 74)⟩,⟨⟨(R u22 Z1100 22),(R Z7492 u85 85),(R u22 Z1100 22),(R u22 Z1100 22)⟩,Z2465,Z3663,(R (R Z6748 u10 10) u74 74)⟩,⟨⟨(R u27 Z1402 27),Z7691,(R u27 Z1402 27),(R u27 Z1402 27)⟩,(R Z2699 u120 120),Z5177,(R (R Z7051 u10 10) u74 74)⟩⟩,⟨⟨⟨(R u65 Z450 65),(R (R Z7206 u10 10) u74 74),(R u65 Z450 65),(R u65 Z450 65)⟩,(R (R Z1786 u36 36) u39 39),Z3192,(R Z5787 u36 36)⟩,⟨⟨(R u72 Z818 72),Z7371,(R u72 Z818 72),(R u72 Z818 72)⟩,(R u44 Z2239 44),Z3380,Z6357⟩,⟨⟨(R u88 Z1181 88),Z7534,(R u88 Z1181 88),(R u88 Z1181 88)⟩,Z2555,Z3763,Z6790⟩,⟨⟨(R Z1499 u85 85),Z7754,(R Z1499 u85 85),(R Z1499 u85 85)⟩,(R Z2827 u39 39),(R Z5376 u36 36),Z7090⟩⟩,⟨⟨⟨(R (R Z615 u74 74) u108 108),(R (R (R Z7225 u10 10) u74 74) u85 85),(R (R Z615 u74 74) u108 108),(R (R Z615 u74 74) u108 108)⟩,(R Z1869 u108 108),Z3246,(R Z5871 u120 120)⟩,⟨⟨(R Z930 u86 86),(R Z7414 u85 85),(R Z930 u86 86),(R Z930 u86 86)⟩,(R (R Z2377 u102 102) u109 109),Z3519,Z6495⟩,⟨⟨(R u121 (R u91 Z1295 91) 121),(R Z7586 u85 85),(R u121 (R u91 Z1295 91) 121),(R u121 (R u91 Z1295 91) 121)⟩,Z2594,Z3880,(R Z6817 u85 85)⟩,⟨⟨Z1538,Z7783,Z1538,Z1538⟩,(R u121 Z2932 121),(R Z5604 u120 120),Z7131⟩⟩⟩,⟨⟨⟨⟨(R u65 Z71 65),Z7171,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u91 Z1598 91),Z7839,(R u91 Z1598 91),(R u91 Z1598 91)⟩,(R u121 Z2982 121),(R Z5714 u36 36)⟩,⟨⟨(R (R Z723 u70 70) u74 74),(R (R Z7259 u10 10) u74 74),(R (R Z723 u70 70) u74 74),(R (R Z723 u70 70) u74 74)⟩,(R u103 (R u72 Z2044 72) 103),Z3279,(R (R (R Z6184 u10 10) u74 74) u85 85)⟩,⟨⟨Z1018,Z7464,Z1018,Z1018⟩,Z2445,Z3616,Z6689⟩,⟨⟨(R u91 Z1380 91),(R Z7618 u85 85),(R u91 Z1380 91),(R u91 Z1380 91)⟩,Z2660,Z5116,(R (R Z7037 u10 10) u74 74)⟩⟩,⟨⟨⟨(R (R (R Z323 u5 5) u8 8) u39 39),(R (R Z7192 u10 10) u74 74),(R (R (R Z323 u5 5) u8 8) u39 39),(R (R (R Z323 u5 5) u8 8) u39 39)⟩,(R u37 (R u1 Z1666 1) 37),(R Z3102 u108 108),(R Z5765 u36 36)⟩,⟨⟨Z775,(R (R Z7284 u10 10) u74 74),Z775,Z775⟩,(R u44 Z2175 44),Z3321,(R (R Z6221 u10 10) u74 74)⟩,⟨⟨(R u22 (R u6 Z1112 6) 22),(R Z7497 u85 85),(R u22 (R u6 Z1112 6) 22),(R u22 (R u6 Z1112 6) 22)⟩,(R Z2482 u108 108),Z3691,(R (R Z6753 u10 10) u74 74)⟩,⟨⟨(R u91 Z1423 91),Z7699,(R u91 Z1423 91),(R u91 Z1423 91)⟩,Z2753,Z5184,(R Z7069 u85 85)⟩⟩,⟨⟨⟨(R u91 Z541 91),(R (R Z7211 u10 10) u74 74),(R u91 Z541 91),(R u91 Z541 91)⟩,(R u103 Z1808 103),Z3199,(R Z5847 u120 120)⟩,⟨⟨Z830,(R Z7398 u85 85),Z830,Z830⟩,(R u37 Z2285 37),Z3386,Z6391⟩,⟨⟨(R Z1200 u85 85),Z7541,(R Z1200 u85 85),(R Z1200 u85 85)⟩,Z2573,Z3811,Z6798⟩,⟨⟨Z1504,Z7758,Z1504,Z1504⟩,(R (R Z2854 u117 117) u120 120),(R Z5399 u120 120),(R Z7098 u85 85)⟩⟩,⟨⟨⟨(R (R Z666 u69 69) u109 109),(R (R Z7240 u10 10) u74 74),(R (R Z666 u69 69) u109 109),(R (R Z666 u69 69) u109 109)⟩,(R u103 (R u101 Z1986 101) 103),Z3260,(R Z5978 u85 85)⟩,⟨⟨(R Z935 u86 86),(R Z7419 u85 85),(R Z935 u86 86),(R Z935 u86 86)⟩,Z2382,Z3538,Z6547⟩,⟨⟨Z1344,(R Z7592 u85 85),Z1344,Z1344⟩,Z2621,(R (R Z4575 u36 36) u120 120),Z6842⟩,⟨⟨(R Z1548 u86 86),Z7794,(R Z1548 u86 86),(R Z1548 u86 86)⟩,(R u121 Z2940 121),(R (R Z5613 u36 36) u120 120),Z7135⟩⟩⟩,⟨⟨⟨⟨(R u1 Z101 1),(R (R Z7177 u10 10) u74 74),(R u1 Z101 1),(R u1 Z101 1)⟩,⟨(R Z1628 u24 24),Z7846,(R Z1628 u24 24),(R Z1628 u24 24)⟩,(R u57 (R u27 Z3015 27) 57),Z5737⟩,⟨⟨Z729,(R (R Z7266 u10 10) u74 74),Z729,Z729⟩,(R u121 Z2093 121),Z3284,(R (R Z6193 u10 10) u74 74)⟩,⟨⟨Z1029,Z7477,Z1029,Z1029⟩,Z2449,Z3635,Z6709⟩,⟨⟨(R u91 Z1385 91),(R Z7623 u85 85),(R u91 Z1385 91),(R u91 Z1385 91)⟩,(R Z2670 u36 36),(R Z5134 u120 120),(R (R Z7042 u10 10) u74 74)⟩⟩,⟨⟨⟨(R u88 (R u72 Z387 72) 88),(R (R Z7197 u10 10) u74 74),(R u88 (R u72 Z387 72) 88),(R u88 (R u72 Z387 72) 88)⟩,(R (R (R Z1734 u2 2) u36 36) u38 38),(R u121 Z3132 121),(R Z5773 u36 36)⟩,⟨⟨Z781,(R (R Z7290 u10 10) u74 74),Z781,Z781⟩,(R Z2221 u108 108),Z3351,(R (R Z6225 u10 10) u74 74)⟩,⟨⟨Z1148,Z7516,Z1148,Z1148⟩,(R u57 Z2499 57),Z3710,(R (R Z6758 u10 10) u74 74)⟩,⟨⟨(R u91 Z1429 91),Z7728,(R u91 Z1429 91),(R u91 Z1429 91)⟩,(R (R (R Z2801 u86 86) u117 117) u120 120),(R (R Z5273 u36 36) u120 120),Z7076⟩⟩,⟨⟨⟨(R u91 Z557 91),(R (R (R Z7216 u10 10) u74 74) u85 85),(R u91 Z557 91),(R u91 Z557 91)⟩,Z1848,Z3203,Z5851⟩,⟨⟨(R u22 Z888 22),Z7405,(R u22 Z888 22),(R u22 Z888 22)⟩,Z2342,Z3405,(R Z6406 u85 85)⟩,⟨⟨(R u88 (R u72 Z1244 72) 88),Z7552,(R u88 (R u72 Z1244 72) 88),(R u88 (R u72 Z1244 72) 88)⟩,Z2580,Z3837,(R Z6807 u85 85)⟩,⟨⟨Z1510,Z7764,Z1510,Z1510⟩,Z2865,Z5405,(R Z7103 u85 85)⟩⟩,⟨⟨⟨Z671,(R (R Z7245 u10 10) u74 74),Z671,Z671⟩,(R u103 (R u101 Z1996 101) 103),Z3265,(R (R Z6102 u10 10) u74 74)⟩,⟨⟨(R u91 Z971 91),Z7434,(R u91 Z971 91),(R u91 Z971 91)⟩,(R Z2403 u39 39),Z3564,Z6572⟩,⟨⟨(R Z1357 u74 74),(R Z7596 u85 85),(R Z1357 u74 74),(R Z1357 u74 74)⟩,Z2642,(R Z5014 u36 36),Z6852⟩,⟨⟨Z1553,Z7805,Z1553,Z1553⟩,(R u57 Z2950 57),(R Z5648 u120 120),Z7151⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R u1 Z18 1) u2 2) u5 5),Z7162,(R (R (R u1 Z18 1) u2 2) u5 5),(R (R (R u1 Z18 1) u2 2) u5 5)⟩,⟨(R u91 Z1584 91),Z7817,(R u91 Z1584 91),(R u91 Z1584 91)⟩,(R u121 Z2975 121),(R Z5689 u120 120)⟩,⟨⟨(R u6 Z686 6),(R (R Z7251 u10 10) u74 74),(R u6 Z686 6),(R u6 Z686 6)⟩,Z2011,Z3271,Z6158⟩,⟨⟨Z999,Z7448,Z999,Z999⟩,Z2438,Z3577,Z6593⟩,⟨⟨(R u27 Z1368 27),(R Z7602 u85 85),(R u27 Z1368 27),(R u27 Z1368 27)⟩,Z2648,Z5076,Z6872⟩⟩,⟨⟨⟨(R (R (R Z164 u2 2) u8 8) u36 36),(R (R Z7184 u10 10) u74 74),(R (R (R Z164 u2 2) u8 8) u36 36),(R (R (R Z164 u2 2) u8 8) u36 36)⟩,(R u88 Z1646 88),(R u44 Z3069 44),Z5751⟩,⟨⟨Z739,(R (R Z7271 u10 10) u74 74),Z739,Z739⟩,(R u44 Z2128 44),Z3294,(R (R Z6202 u10 10) u74 74)⟩,⟨⟨(R u22 Z1044 22),Z7486,(R u22 Z1044 22),(R u22 Z1044 22)⟩,Z2455,Z3649,Z6745⟩,⟨⟨(R u91 Z1393 91),(R Z7630 u85 85),(R u91 Z1393 91),(R u91 Z1393 91)⟩,Z2693,(R Z5154 u36 36),(R (R Z7048 u10 10) u74 74)⟩⟩,⟨⟨⟨(R u72 (R Z401 u70 70) 72),(R (R (R Z7202 u10 10) u74 74) u85 85),(R u72 (R Z401 u70 70) 72),(R u72 (R Z401 u70 70) 72)⟩,(R Z1762 u97 97),Z3181,(R Z5780 u36 36)⟩,⟨⟨Z806,(R Z7327 u85 85),Z806,Z806⟩,(R u44 Z2230 44),Z3372,Z6309⟩,⟨⟨Z1168,Z7526,Z1168,Z1168⟩,Z2541,Z3749,Z6779⟩,⟨⟨Z1483,Z7744,Z1483,Z1483⟩,Z2813,(R Z5363 u36 36),Z7086⟩⟩,⟨⟨⟨(R u44 Z585 44),(R (R (R Z7222 u10 10) u74 74) u85 85),(R u44 Z585 44),(R u44 Z585 44)⟩,(R Z1866 u108 108),Z3234,(R Z5863 u120 120)⟩,⟨⟨Z924,Z7410,Z924,Z924⟩,Z2371,Z3508,(R Z6441 u85 85)⟩,⟨⟨(R u57 (R u27 Z1270 27) 57),(R Z7578 u85 85),(R u57 (R u27 Z1270 27) 57),(R u57 (R u27 Z1270 27) 57)⟩,Z2586,Z3868,(R Z6814 u85 85)⟩,⟨⟨(R u22 Z1520 22),Z7772,(R u22 Z1520 22),(R u22 Z1520 22)⟩,(R u57 Z2915 57),Z5571,Z7122⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u69 69) u97 97),Z7168,(R (R (R u65 Z34 65) u69 69) u97 97),(R (R (R u65 Z34 65) u69 69) u97 97)⟩,⟨(R u91 Z1591 91),Z7836,(R u91 Z1591 91),(R u91 Z1591 91)⟩,(R u121 Z2979 121),(R Z5708 u36 36)⟩,⟨⟨Z707,(R (R Z7255 u10 10) u74 74),Z707,Z707⟩,(R (R (R Z2035 u8 8) u38 38) u39 39),Z3275,(R (R Z6178 u10 10) u74 74)⟩,⟨⟨Z1009,Z7452,Z1009,Z1009⟩,(R u44 Z2442 44),Z3591,Z6658⟩,⟨⟨(R u27 Z1377 27),(R Z7608 u85 85),(R u27 Z1377 27),(R u27 Z1377 27)⟩,Z2654,(R Z5084 u120 120),Z6878⟩⟩,⟨⟨⟨(R (R (R u6 (R (R Z269 u2 2) u5 5) 6) u8 8) u38 38),(R (R Z7188 u10 10) u74 74),(R (R (R u6 (R (R Z269 u2 2) u5 5) 6) u8 8) u38 38),(R (R (R u6 (R (R Z269 u2 2) u5 5) 6) u8 8) u38 38)⟩,Z1651,(R Z3099 u108 108),(R Z5758 u36 36)⟩,⟨⟨Z751,(R (R Z7281 u10 10) u74 74),Z751,Z751⟩,(R (R Z2166 u74 74) u108 108),(R Z3314 u120 120),(R (R Z6214 u10 10) u74 74)⟩,⟨⟨(R u22 (R u6 Z1101 6) 22),(R Z7493 u85 85),(R u22 (R u6 Z1101 6) 22),(R u22 (R u6 Z1101 6) 22)⟩,Z2471,Z3665,(R (R Z6749 u10 10) u74 74)⟩,⟨⟨Z1420,Z7693,Z1420,Z1420⟩,(R u37 Z2703 37),(R Z5179 u120 120),(R (R Z7052 u10 10) u74 74)⟩⟩,⟨⟨⟨(R u27 Z518 27),(R (R Z7207 u10 10) u74 74),(R u27 Z518 27),(R u27 Z518 27)⟩,(R (R Z1787 u36 36) u39 39),Z3193,(R Z5813 u120 120)⟩,⟨⟨(R u72 Z821 72),Z7372,(R u72 Z821 72),(R u72 Z821 72)⟩,(R u44 Z2242 44),Z3382,Z6369⟩,⟨⟨(R u88 Z1182 88),Z7536,(R u88 Z1182 88),(R u88 Z1182 88)⟩,Z2557,Z3776,(R Z6793 u85 85)⟩,⟨⟨Z1500,Z7755,Z1500,Z1500⟩,(R Z2829 u39 39),(R Z5377 u36 36),Z7092⟩⟩,⟨⟨⟨Z619,(R (R (R Z7226 u10 10) u74 74) u85 85),Z619,Z619⟩,(R Z1870 u108 108),Z3247,Z5872⟩,⟨⟨(R Z931 u86 86),(R Z7415 u85 85),(R Z931 u86 86),(R Z931 u86 86)⟩,(R Z2378 u109 109),Z3527,Z6509⟩,⟨⟨(R u121 (R u91 Z1296 91) 121),(R Z7588 u85 85),(R u121 (R u91 Z1296 91) 121),(R u121 (R u91 Z1296 91) 121)⟩,Z2600,Z3881,Z6829⟩,⟨⟨Z1539,Z7785,Z1539,Z1539⟩,(R u121 Z2933 121),(R Z5608 u36 36),Z7132⟩⟩⟩,⟨⟨⟨⟨(R u1 Z89 1),Z7172,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z1606,Z7840,Z1606,Z1606⟩,(R u57 (R u27 Z3003 27) 57),(R Z5734 u120 120)⟩,⟨⟨Z724,(R (R Z7261 u10 10) u74 74),Z724,Z724⟩,(R u103 (R u72 Z2046 72) 103),Z3281,(R (R Z6189 u10 10) u74 74)⟩,⟨⟨(R u88 Z1026 88),Z7465,(R u88 Z1026 88),(R u88 Z1026 88)⟩,(R u44 Z2446 44),Z3620,Z6691⟩,⟨⟨(R u91 Z1381 91),(R Z7619 u85 85),(R u91 Z1381 91),(R u91 Z1381 91)⟩,Z2662,(R Z5117 u36 36),(R (R Z7038 u10 10) u74 74)⟩⟩,⟨⟨⟨(R (R (R Z324 u5 5) u8 8) u39 39),(R (R Z7193 u10 10) u74 74),(R (R (R Z324 u5 5) u8 8) u39 39),(R (R (R Z324 u5 5) u8 8) u39 39)⟩,(R u37 (R u1 Z1672 1) 37),(R Z3103 u108 108),(R Z5769 u36 36)⟩,⟨⟨Z777,(R (R Z7285 u10 10) u74 74),Z777,Z777⟩,(R u44 Z2179 44),Z3326,(R (R Z6222 u10 10) u74 74)⟩,⟨⟨(R u22 (R u6 Z1114 6) 22),(R Z7499 u85 85),(R u22 (R u6 Z1114 6) 22),(R u22 (R u6 Z1114 6) 22)⟩,Z2485,Z3692,(R (R Z6754 u10 10) u74 74)⟩,⟨⟨(R u91 Z1424 91),Z7719,(R u91 Z1424 91),(R u91 Z1424 91)⟩,(R u22 Z2766 22),(R Z5187 u120 120),Z7071⟩⟩,⟨⟨⟨(R u91 Z546 91),(R (R Z7212 u10 10) u74 74),(R u91 Z546 91),(R u91 Z546 91)⟩,(R Z1815 u97 97),Z3200,(R Z5848 u120 120)⟩,⟨⟨(R u65 Z859 65),Z7400,(R u65 Z859 65),(R u65 Z859 65)⟩,Z2329,Z3388,Z6393⟩,⟨⟨(R u88 Z1232 88),Z7542,(R u88 Z1232 88),(R u88 Z1232 88)⟩,Z2574,Z3823,Z6801⟩,⟨⟨(R u22 Z1505 22),Z7759,(R u22 Z1505 22),(R u22 Z1505 22)⟩,Z2860,Z5402,(R Z7099 u85 85)⟩⟩,⟨⟨⟨(R (R Z668 u69 69) u109 109),(R (R Z7242 u10 10) u74 74),(R (R Z668 u69 69) u109 109),(R (R Z668 u69 69) u109 109)⟩,(R u103 (R u101 Z1987 101) 103),Z3262,(R Z5980 u85 85)⟩,⟨⟨(R u27 Z941 27),(R Z7420 u85 85),(R u27 Z941 27),(R u27 Z941 27)⟩,Z2389,Z3539,Z6556⟩,⟨⟨Z1351,(R Z7593 u85 85),Z1351,Z1351⟩,Z2623,Z4651,Z6843⟩,⟨⟨(R Z1550 u86 86),Z7795,(R Z1550 u86 86),(R Z1550 u86 86)⟩,(R u121 Z2942 121),(R Z5634 u120 120),Z7136⟩⟩⟩,⟨⟨⟨⟨(R u65 Z118 65),(R (R Z7178 u10 10) u74 74),(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R Z1630 u24 24),Z7847,(R Z1630 u24 24),(R Z1630 u24 24)⟩,(R u121 (R u91 Z3029 91) 121),(R Z5747 u120 120)⟩,⟨⟨Z731,(R (R Z7267 u10 10) u74 74),Z731,Z731⟩,(R u121 Z2106 121),Z3285,(R (R Z6194 u10 10) u74 74)⟩,⟨⟨Z1030,Z7480,Z1030,Z1030⟩,Z2450,Z3641,(R (R Z6731 u10 10) u74 74)⟩,⟨⟨(R u91 Z1387 91),(R Z7624 u85 85),(R u91 Z1387 91),(R u91 Z1387 91)⟩,(R Z2672 u36 36),Z5137,(R (R Z7043 u10 10) u74 74)⟩⟩,⟨⟨⟨(R u88 (R u72 Z389 72) 88),(R (R Z7198 u10 10) u74 74),(R u88 (R u72 Z389 72) 88),(R u88 (R u72 Z389 72) 88)⟩,(R (R (R Z1735 u2 2) u36 36) u38 38),(R u121 Z3138 121),(R Z5774 u36 36)⟩,⟨⟨Z789,(R (R Z7291 u10 10) u74 74),Z789,Z789⟩,Z2222,Z3352,(R (R Z6230 u10 10) u74 74)⟩,⟨⟨Z1160,Z7518,Z1160,Z1160⟩,(R u121 Z2516 121),Z3726,(R (R Z6759 u10 10) u74 74)⟩,⟨⟨(R u91 Z1430 91),Z7737,(R u91 Z1430 91),(R u91 Z1430 91)⟩,(R (R (R (R Z2802 u86 86) u102 102) u117 117) u120 120),(R Z5294 u120 120),Z7079⟩⟩,⟨⟨⟨(R u91 Z558 91),(R (R (R Z7217 u10 10) u74 74) u85 85),(R u91 Z558 91),(R u91 Z558 91)⟩,Z1854,Z3204,Z5852⟩,⟨⟨(R u22 Z890 22),Z7406,(R u22 Z890 22),(R u22 Z890 22)⟩,(R Z2351 u38 38),Z3460,(R Z6407 u85 85)⟩,⟨⟨(R (R u88 (R Z1249 u86 86) 88) u120 120),Z7554,(R (R u88 (R Z1249 u86 86) 88) u120 120),(R (R u88 (R Z1249 u86 86) 88) u120 120)⟩,Z2582,Z3854,(R Z6808 u85 85)⟩,⟨⟨(R u22 Z1511 22),Z7765,(R u22 Z1511 22),(R u22 Z1511 22)⟩,Z2867,(R Z5408 u120 120),(R Z7104 u85 85)⟩⟩,⟨⟨⟨(R u6 Z673 6),(R (R Z7246 u10 10) u74 74),(R u6 Z673 6),(R u6 Z673 6)⟩,(R u103 (R u101 Z1997 101) 103),Z3266,(R (R Z6104 u10 10) u74 74)⟩,⟨⟨(R u91 Z977 91),Z7438,(R u91 Z977 91),(R u91 Z977 91)⟩,(R u103 Z2416 103),Z3566,Z6580⟩,⟨⟨(R Z1358 u74 74),(R Z7597 u85 85),(R Z1358 u74 74),(R Z1358 u74 74)⟩,Z2644,(R Z5018 u36 36),Z6853⟩,⟨⟨(R u27 Z1560 27),Z7807,(R u27 Z1560 27),(R u27 Z1560 27)⟩,(R u57 Z2954 57),(R Z5649 u120 120),Z7158⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z7164,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u91 Z1585 91),Z7833,(R u91 Z1585 91),(R u91 Z1585 91)⟩,(R u121 Z2976 121),Z5692⟩,⟨⟨(R u6 Z691 6),(R (R Z7252 u10 10) u74 74),(R u6 Z691 6),(R u6 Z691 6)⟩,(R (R (R Z2032 u36 36) u38 38) u39 39),Z3272,(R (R Z6170 u10 10) u74 74)⟩,⟨⟨Z1003,Z7449,Z1003,Z1003⟩,Z2439,Z3579,Z6595⟩,⟨⟨(R u27 Z1373 27),(R Z7603 u85 85),(R u27 Z1373 27),(R u27 Z1373 27)⟩,Z2649,(R Z5078 u36 36),Z6873⟩⟩,⟨⟨⟨(R (R Z165 u2 2) u36 36),(R (R Z7185 u10 10) u74 74),(R (R Z165 u2 2) u36 36),(R (R Z165 u2 2) u36 36)⟩,(R u88 Z1647 88),(R u44 Z3072 44),Z5752⟩,⟨⟨Z742,(R (R Z7278 u10 10) u74 74),Z742,Z742⟩,(R Z2142 u10 10),Z3302,(R (R Z6209 u10 10) u74 74)⟩,⟨⟨(R u22 Z1046 22),(R Z7490 u85 85),(R u22 Z1046 22),(R u22 Z1046 22)⟩,Z2463,Z3651,Z6746⟩,⟨⟨(R u27 Z1395 27),(R Z7632 u85 85),(R u27 Z1395 27),(R u27 Z1395 27)⟩,(R Z2695 u120 120),(R Z5174 u120 120),(R (R Z7049 u10 10) u74 74)⟩⟩,⟨⟨⟨(R Z429 u10 10),(R (R Z7204 u10 10) u74 74),(R Z429 u10 10),(R Z429 u10 10)⟩,(R (R Z1763 u97 97) u102 102),Z3186,(R (R Z5783 u36 36) u120 120)⟩,⟨⟨(R u72 Z811 72),Z7354,(R u72 Z811 72),(R u72 Z811 72)⟩,(R u44 Z2233 44),Z3373,Z6311⟩,⟨⟨(R Z1169 u24 24),Z7529,(R Z1169 u24 24),(R Z1169 u24 24)⟩,Z2544,Z3750,(R Z6780 u85 85)⟩,⟨⟨(R Z1495 u85 85),Z7745,(R Z1495 u85 85),(R Z1495 u85 85)⟩,Z2819,(R Z5373 u36 36),Z7087⟩⟩,⟨⟨⟨(R Z612 u74 74),(R (R (R Z7223 u10 10) u74 74) u85 85),(R Z612 u74 74),(R Z612 u74 74)⟩,Z1867,Z3239,(R Z5869 u120 120)⟩,⟨⟨Z925,(R Z7412 u85 85),Z925,Z925⟩,Z2374,Z3509,(R Z6443 u85 85)⟩,⟨⟨(R u121 (R u91 Z1284 91) 121),(R Z7579 u85 85),(R u121 (R u91 Z1284 91) 121),(R u121 (R u91 Z1284 91) 121)⟩,Z2589,Z3874,(R Z6815 u85 85)⟩,⟨⟨Z1530,Z7773,Z1530,Z1530⟩,(R u57 Z2929 57),Z5587,Z7126⟩⟩⟩,⟨⟨⟨⟨(R u65 Z64 65),Z7169,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u91 Z1592 91),Z7837,(R u91 Z1592 91),(R u91 Z1592 91)⟩,(R u121 Z2980 121),(R Z5710 u36 36)⟩,⟨⟨Z713,(R (R Z7256 u10 10) u74 74),Z713,Z713⟩,(R (R (R Z2036 u8 8) u36 36) u39 39),Z3277,(R (R (R Z6181 u10 10) u74 74) u85 85)⟩,⟨⟨(R Z1011 u24 24),Z7462,(R Z1011 u24 24),(R Z1011 u24 24)⟩,Z2443,Z3613,Z6669⟩,⟨⟨(R u91 Z1378 91),(R Z7609 u85 85),(R u91 Z1378 91),(R u91 Z1378 91)⟩,Z2656,Z5085,Z6881⟩⟩,⟨⟨⟨Z300,(R (R (R Z7189 u10 10) u74 74) u85 85),Z300,Z300⟩,(R u88 Z1652 88),Z3100,(R Z5760 u36 36)⟩,⟨⟨Z754,(R (R Z7282 u10 10) u74 74),Z754,Z754⟩,(R (R Z2169 u74 74) u108 108),(R Z3316 u120 120),(R (R Z6219 u10 10) u74 74)⟩,⟨⟨(R u22 (R u6 Z1103 6) 22),(R Z7495 u85 85),(R u22 (R u6 Z1103 6) 22),(R u22 (R u6 Z1103 6) 22)⟩,Z2475,Z3689,(R (R Z6750 u10 10) u74 74)⟩,⟨⟨(R u91 Z1421 91),Z7694,(R u91 Z1421 91),(R u91 Z1421 91)⟩,(R u37 Z2714 37),Z5180,Z7058⟩⟩,⟨⟨⟨(R u27 Z522 27),(R (R Z7209 u10 10) u74 74),(R u27 Z522 27),(R u27 Z522 27)⟩,(R (R Z1788 u36 36) u39 39),Z3194,(R Z5819 u120 120)⟩,⟨⟨(R u72 Z823 72),Z7375,(R u72 Z823 72),(R u72 Z823 72)⟩,(R u44 (R Z2249 u36 36) 44),Z3384,Z6386⟩,⟨⟨(R u88 Z1183 88),Z7537,(R u88 Z1183 88),(R u88 Z1183 88)⟩,Z2563,Z3792,Z6795⟩,⟨⟨Z1501,Z7756,Z1501,Z1501⟩,(R Z2831 u39 39),(R (R Z5378 u36 36) u120 120),(R Z7096 u85 85)⟩⟩,⟨⟨⟨Z622,(R (R Z7238 u10 10) u74 74),Z622,Z622⟩,(R (R (R u37 (R Z1888 u5 5) 37) u38 38) u39 39),Z3258,(R (R Z5961 u10 10) u74 74)⟩,⟨⟨(R Z932 u86 86),(R Z7417 u85 85),(R Z932 u86 86),(R Z932 u86 86)⟩,(R (R Z2379 u102 102) u109 109),Z3530,Z6536⟩,⟨⟨Z1329,(R Z7589 u85 85),Z1329,Z1329⟩,Z2604,Z3890,Z6833⟩,⟨⟨Z1545,Z7787,Z1545,Z1545⟩,(R u121 Z2936 121),(R Z5610 u36 36),Z7133⟩⟩⟩,⟨⟨⟨⟨(R u1 Z92 1),(R (R Z7173 u10 10) u74 74),(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z1622,Z7841,Z1622,Z1622⟩,(R u57 (R u27 Z3012 27) 57),Z5735⟩,⟨⟨Z726,(R (R Z7262 u10 10) u74 74),Z726,Z726⟩,(R u72 Z2055 72),Z3282,(R (R Z6190 u10 10) u74 74)⟩,⟨⟨(R u88 Z1027 88),Z7474,(R u88 Z1027 88),(R u88 Z1027 88)⟩,(R u44 Z2447 44),Z3632,Z6693⟩,⟨⟨(R u91 Z1383 91),(R Z7620 u85 85),(R u91 Z1383 91),(R u91 Z1383 91)⟩,Z2665,Z5127,(R (R Z7039 u10 10) u74 74)⟩⟩,⟨⟨⟨(R u72 Z334 72),(R (R Z7194 u10 10) u74 74),(R u72 Z334 72),(R u72 Z334 72)⟩,Z1712,(R u57 Z3112 57),(R (R Z5770 u36 36) u120 120)⟩,⟨⟨Z778,(R (R Z7287 u10 10) u74 74),Z778,Z778⟩,(R Z2219 u108 108),Z3327,(R (R Z6223 u10 10) u74 74)⟩,⟨⟨(R u22 (R u6 Z1115 6) 22),(R Z7500 u85 85),(R u22 (R u6 Z1115 6) 22),(R u22 (R u6 Z1115 6) 22)⟩,(R Z2486 u108 108),Z3694,(R (R Z6755 u10 10) u74 74)⟩,⟨⟨(R u91 Z1426 91),Z7721,(R u91 Z1426 91),(R u91 Z1426 91)⟩,(R Z2774 u38 38),(R Z5189 u120 120),Z7072⟩⟩,⟨⟨⟨(R u91 Z548 91),(R (R Z7213 u10 10) u74 74),(R u91 Z548 91),(R u91 Z548 91)⟩,Z1845,Z3201,(R Z5849 u120 120)⟩,⟨⟨(R u65 Z866 65),Z7401,(R u65 Z866 65),(R u65 Z866 65)⟩,Z2333,Z3390,Z6395⟩,⟨⟨(R u88 (R u72 Z1233 72) 88),Z7543,(R u88 (R u72 Z1233 72) 88),(R u88 (R u72 Z1233 72) 88)⟩,Z2577,Z3824,Z6803⟩,⟨⟨Z1506,Z7761,Z1506,Z1506⟩,Z2862,Z5403,(R Z7101 u85 85)⟩⟩,⟨⟨⟨(R (R Z669 u69 69) u109 109),(R (R Z7243 u10 10) u74 74),(R (R Z669 u69 69) u109 109),(R (R Z669 u69 69) u109 109)⟩,(R u103 (R u101 Z1988 101) 103),Z3263,Z6021⟩,⟨⟨(R u27 Z945 27),(R Z7421 u85 85),(R u27 Z945 27),(R u27 Z945 27)⟩,Z2392,Z3540,Z6570⟩,⟨⟨Z1355,(R Z7594 u85 85),Z1355,Z1355⟩,Z2626,Z4663,Z6846⟩,⟨⟨(R Z1551 u86 86),Z7803,(R Z1551 u86 86),(R Z1551 u86 86)⟩,(R u121 Z2945 121),Z5637,Z7139⟩⟩⟩,⟨⟨⟨⟨Z139,(R (R Z7179 u10 10) u74 74),Z139,Z139⟩,⟨(R Z1632 u24 24),Z7848,(R Z1632 u24 24),(R Z1632 u24 24)⟩,(R u121 (R u91 Z3038 91) 121),(R Z5748 u120 120)⟩,⟨⟨Z732,(R (R Z7268 u10 10) u74 74),Z732,Z732⟩,(R (R Z2112 u97 97) u109 109),Z3288,(R (R Z6195 u10 10) u74 74)⟩,⟨⟨(R u88 Z1034 88),Z7481,(R u88 Z1034 88),(R u88 Z1034 88)⟩,(R u44 Z2452 44),Z3642,Z6734⟩,⟨⟨(R u91 Z1388 91),(R Z7625 u85 85),(R u91 Z1388 91),(R u91 Z1388 91)⟩,(R Z2673 u36 36),Z5141,(R (R Z7044 u10 10) u74 74)⟩⟩,⟨⟨⟨(R u88 (R u72 Z396 72) 88),(R (R Z7199 u10 10) u74 74),(R u88 (R u72 Z396 72) 88),(R u88 (R u72 Z396 72) 88)⟩,(R (R Z1759 u97 97) u102 102),(R u121 Z3144 121),(R (R Z5775 u36 36) u120 120)⟩,⟨⟨Z790,(R (R Z7292 u10 10) u74 74),Z790,Z790⟩,(R u44 Z2224 44),Z3353,Z6233⟩,⟨⟨Z1162,Z7520,Z1162,Z1162⟩,(R u121 Z2523 121),Z3727,(R (R Z6760 u10 10) u74 74)⟩,⟨⟨Z1447,Z7740,Z1447,Z1447⟩,(R (R (R (R Z2803 u86 86) u102 102) u117 117) u120 120),Z5297,(R Z7082 u85 85)⟩⟩,⟨⟨⟨Z565,(R (R (R Z7218 u10 10) u74 74) u85 85),Z565,Z565⟩,Z1856,Z3207,(R Z5853 u120 120)⟩,⟨⟨(R u22 Z894 22),Z7407,(R u22 Z894 22),(R u22 Z894 22)⟩,(R Z2353 u38 38),Z3463,(R Z6417 u85 85)⟩,⟨⟨(R u57 (R u27 Z1258 27) 57),Z7555,(R u57 (R u27 Z1258 27) 57),(R u57 (R u27 Z1258 27) 57)⟩,Z2583,Z3859,(R Z6810 u85 85)⟩,⟨⟨Z1513,Z7766,Z1513,Z1513⟩,Z2871,Z5409,(R Z7105 u85 85)⟩⟩,⟨⟨⟨(R u6 Z679 6),(R (R Z7247 u10 10) u74 74),(R u6 Z679 6),(R u6 Z679 6)⟩,(R u103 (R u101 Z1998 101) 103),Z3268,Z6114⟩,⟨⟨(R u91 Z980 91),Z7442,(R u91 Z980 91),(R u91 Z980 91)⟩,Z2435,Z3572,Z6584⟩,⟨⟨(R u27 Z1362 27),(R Z7599 u85 85),(R u27 Z1362 27),(R u27 Z1362 27)⟩,Z2645,(R Z5038 u120 120),Z6862⟩,⟨⟨(R u27 Z1570 27),Z7811,(R u27 Z1570 27),(R u27 Z1570 27)⟩,(R u57 Z2955 57),(R Z5659 u120 120),Z7159⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z22 65),Z7166,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u91 Z1586 91),Z7834,(R u91 Z1586 91),(R u91 Z1586 91)⟩,(R u121 Z2977 121),(R Z5703 u120 120)⟩,⟨⟨Z700,(R (R Z7253 u10 10) u74 74),Z700,Z700⟩,(R (R (R (R Z2033 u8 8) u36 36) u38 38) u39 39),Z3273,(R (R Z6173 u10 10) u74 74)⟩,⟨⟨Z1004,Z7450,Z1004,Z1004⟩,(R u44 Z2440 44),Z3586,Z6616⟩,⟨⟨(R u27 Z1375 27),(R Z7606 u85 85),(R u27 Z1375 27),(R u27 Z1375 27)⟩,Z2651,Z5082,Z6876⟩⟩,⟨⟨⟨(R (R (R Z167 u2 2) u8 8) u36 36),(R (R Z7186 u10 10) u74 74),(R (R (R Z167 u2 2) u8 8) u36 36),(R (R (R Z167 u2 2) u8 8) u36 36)⟩,(R u88 Z1649 88),Z3074,(R Z5754 u36 36)⟩,⟨⟨Z744,(R (R Z7279 u10 10) u74 74),Z744,Z744⟩,Z2148,Z3303,(R (R Z6210 u10 10) u74 74)⟩,⟨⟨(R Z1068 u5 5),(R Z7491 u85 85),(R Z1068 u5 5),(R Z1068 u5 5)⟩,Z2464,Z3661,Z6747⟩,⟨⟨(R u27 Z1398 27),Z7688,(R u27 Z1398 27),(R u27 Z1398 27)⟩,(R Z2696 u120 120),Z5175,(R (R Z7050 u10 10) u74 74)⟩⟩,⟨⟨⟨(R u65 Z443 65),(R (R Z7205 u10 10) u74 74),(R u65 Z443 65),(R u65 Z443 65)⟩,Z1765,Z3187,(R (R Z5785 u36 36) u120 120)⟩,⟨⟨(R u72 Z817 72),Z7358,(R u72 Z817 72),(R u72 Z817 72)⟩,(R u44 Z2235 44),Z3375,(R Z6349 u85 85)⟩,⟨⟨(R Z1170 u24 24),Z7530,(R Z1170 u24 24),(R Z1170 u24 24)⟩,Z2553,Z3756,Z6782⟩,⟨⟨(R Z1498 u85 85),Z7747,(R Z1498 u85 85),(R Z1498 u85 85)⟩,Z2821,(R Z5375 u36 36),Z7089⟩⟩,⟨⟨⟨(R (R Z614 u74 74) u108 108),(R (R (R Z7224 u10 10) u74 74) u85 85),(R (R Z614 u74 74) u108 108),(R (R Z614 u74 74) u108 108)⟩,(R Z1868 u108 108),Z3245,(R Z5870 u120 120)⟩,⟨⟨Z929,(R Z7413 u85 85),Z929,Z929⟩,(R (R Z2376 u102 102) u109 109),Z3510,Z6493⟩,⟨⟨(R u121 (R u91 Z1293 91) 121),(R Z7584 u85 85),(R u121 (R u91 Z1293 91) 121),(R u121 (R u91 Z1293 91) 121)⟩,Z2591,Z3875,(R Z6816 u85 85)⟩,⟨⟨Z1533,Z7782,Z1533,Z1533⟩,(R u121 Z2931 121),(R Z5594 u120 120),Z7129⟩⟩⟩,⟨⟨⟨⟨(R u65 Z65 65),Z7170,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u91 Z1597 91),Z7838,(R u91 Z1597 91),(R u91 Z1597 91)⟩,(R u121 Z2981 121),(R (R Z5713 u36 36) u120 120)⟩,⟨⟨(R (R Z722 u70 70) u74 74),(R (R Z7257 u10 10) u74 74),(R (R Z722 u70 70) u74 74),(R (R Z722 u70 70) u74 74)⟩,(R (R (R Z2037 u8 8) u36 36) u38 38),Z3278,(R (R (R Z6182 u10 10) u74 74) u85 85)⟩,⟨⟨(R u88 Z1016 88),Z7463,(R u88 Z1016 88),(R u88 Z1016 88)⟩,Z2444,Z3614,Z6670⟩,⟨⟨(R u91 Z1379 91),(R Z7611 u85 85),(R u91 Z1379 91),(R u91 Z1379 91)⟩,Z2658,Z5115,Z6883⟩⟩,⟨⟨⟨(R (R (R Z322 u5 5) u8 8) u39 39),(R (R Z7191 u10 10) u74 74),(R (R (R Z322 u5 5) u8 8) u39 39),(R (R (R Z322 u5 5) u8 8) u39 39)⟩,Z1655,(R Z3101 u108 108),(R Z5761 u36 36)⟩,⟨⟨Z773,(R (R Z7283 u10 10) u74 74),Z773,Z773⟩,(R u44 Z2172 44),Z3317,(R (R Z6220 u10 10) u74 74)⟩,⟨⟨(R u22 (R u6 Z1105 6) 22),(R Z7496 u85 85),(R u22 (R u6 Z1105 6) 22),(R u22 (R u6 Z1105 6) 22)⟩,Z2477,Z3690,(R (R (R Z6751 u10 10) u74 74) u85 85)⟩,⟨⟨(R u91 Z1422 91),Z7695,(R u91 Z1422 91),(R u91 Z1422 91)⟩,(R u37 Z2716 37),(R Z5183 u120 120),Z7068⟩⟩,⟨⟨⟨(R u27 Z531 27),(R (R Z7210 u10 10) u74 74),(R u27 Z531 27),(R u27 Z531 27)⟩,Z1799,Z3198,(R Z5843 u120 120)⟩,⟨⟨Z826,Z7387,Z826,Z826⟩,(R u37 Z2278 37),Z3385,Z6389⟩,⟨⟨(R u88 Z1184 88),Z7540,(R u88 Z1184 88),(R u88 Z1184 88)⟩,Z2571,Z3799,Z6796⟩,⟨⟨(R u22 Z1502 22),Z7757,(R u22 Z1502 22),(R u22 Z1502 22)⟩,(R u103 Z2852 103),(R Z5379 u36 36),(R Z7097 u85 85)⟩⟩,⟨⟨⟨Z647,(R (R Z7239 u10 10) u74 74),Z647,Z647⟩,(R u103 (R u101 Z1985 101) 103),Z3259,(R (R Z5962 u10 10) u74 74)⟩,⟨⟨(R Z934 u86 86),(R Z7418 u85 85),(R Z934 u86 86),(R Z934 u86 86)⟩,(R (R Z2380 u102 102) u109 109),Z3536,Z6545⟩,⟨⟨(R Z1330 u10 10),(R Z7591 u85 85),(R Z1330 u10 10),(R Z1330 u10 10)⟩,Z2616,Z3891,Z6837⟩,⟨⟨(R Z1547 u86 86),Z7788,(R Z1547 u86 86),(R Z1547 u86 86)⟩,(R u121 Z2939 121),(R Z5612 u36 36),Z7134⟩⟩⟩,⟨⟨⟨⟨(R u1 Z99 1),(R (R (R Z7175 u10 10) u74 74) u85 85),(R u1 Z99 1),(R u1 Z99 1)⟩,⟨Z1625,Z7842,Z1625,Z1625⟩,(R u57 (R u27 Z3014 27) 57),Z5736⟩,⟨⟨Z728,(R (R Z7263 u10 10) u74 74),Z728,Z728⟩,(R u57 Z2076 57),Z3283,(R (R Z6191 u10 10) u74 74)⟩,⟨⟨(R u88 Z1028 88),Z7476,(R u88 Z1028 88),(R u88 Z1028 88)⟩,(R u44 Z2448 44),Z3633,Z6697⟩,⟨⟨(R u91 Z1384 91),(R Z7621 u85 85),(R u91 Z1384 91),(R u91 Z1384 91)⟩,(R Z2668 u36 36),Z5131,(R (R (R Z7040 u10 10) u74 74) u85 85)⟩⟩,⟨⟨⟨(R u88 (R u72 Z385 72) 88),(R (R Z7196 u10 10) u74 74),(R u88 (R u72 Z385 72) 88),(R u88 (R u72 Z385 72) 88)⟩,(R (R Z1733 u36 36) u38 38),(R u57 Z3117 57),(R Z5771 u36 36)⟩,⟨⟨Z780,(R (R Z7288 u10 10) u74 74),Z780,Z780⟩,(R Z2220 u108 108),Z3341,(R (R Z6224 u10 10) u74 74)⟩,⟨⟨(R (R u22 Z1117 22) u24 24),Z7512,(R (R u22 Z1117 22) u24 24),(R (R u22 Z1117 22) u24 24)⟩,(R u57 Z2490 57),Z3696,(R (R Z6756 u10 10) u74 74)⟩,⟨⟨(R u91 Z1427 91),Z7727,(R u91 Z1427 91),(R u91 Z1427 91)⟩,(R (R (R Z2800 u102 102) u117 117) u120 120),Z5191,Z7074⟩⟩,⟨⟨⟨(R u91 Z554 91),(R (R Z7214 u10 10) u74 74),(R u91 Z554 91),(R u91 Z554 91)⟩,Z1847,Z3202,Z5850⟩,⟨⟨Z883,Z7403,Z883,Z883⟩,Z2336,Z3403,(R Z6405 u85 85)⟩,⟨⟨(R u88 (R u72 Z1235 72) 88),Z7544,(R u88 (R u72 Z1235 72) 88),(R u88 (R u72 Z1235 72) 88)⟩,Z2579,Z3830,Z6804⟩,⟨⟨(R u22 Z1508 22),Z7763,(R u22 Z1508 22),(R u22 Z1508 22)⟩,Z2864,(R Z5404 u120 120),(R Z7102 u85 85)⟩⟩,⟨⟨⟨(R (R Z670 u69 69) u109 109),(R (R Z7244 u10 10) u74 74),(R (R Z670 u69 69) u109 109),(R (R Z670 u69 69) u109 109)⟩,(R u103 (R u101 Z1995 101) 103),Z3264,(R (R Z6101 u10 10) u74 74)⟩,⟨⟨(R u27 Z954 27),(R Z7422 u85 85),(R u27 Z954 27),(R u27 Z954 27)⟩,Z2398,Z3542,Z6571⟩,⟨⟨(R Z1356 u74 74),(R Z7595 u85 85),(R Z1356 u74 74),(R Z1356 u74 74)⟩,Z2641,(R Z5013 u36 36),Z6847⟩,⟨⟨(R Z1552 u86 86),Z7804,(R Z1552 u86 86),(R Z1552 u86 86)⟩,(R u57 Z2947 57),(R Z5647 u120 120),Z7142⟩⟩⟩,⟨⟨⟨⟨Z141,(R (R Z7180 u10 10) u74 74),Z141,Z141⟩,Z1642,(R u121 (R u91 Z3040 91) 121),(R Z5749 u120 120)⟩,⟨⟨Z733,(R (R Z7269 u10 10) u74 74),Z733,Z733⟩,Z2117,Z3290,(R (R Z6196 u10 10) u74 74)⟩,⟨⟨Z1039,Z7483,Z1039,Z1039⟩,(R u44 Z2453 44),Z3644,Z6737⟩,⟨⟨(R u91 Z1389 91),(R Z7627 u85 85),(R u91 Z1389 91),(R u91 Z1389 91)⟩,Z2677,(R Z5144 u120 120),(R (R Z7045 u10 10) u74 74)⟩⟩,⟨⟨⟨(R u88 (R u72 Z398 72) 88),(R (R Z7200 u10 10) u74 74),(R u88 (R u72 Z398 72) 88),(R u88 (R u72 Z398 72) 88)⟩,(R (R Z1760 u97 97) u102 102),Z3158,(R Z5776 u36 36)⟩,⟨⟨(R Z799 u8 8),(R Z7307 u85 85),(R Z799 u8 8),(R Z799 u8 8)⟩,(R u44 Z2227 44),Z3357,Z6293⟩,⟨⟨Z1164,Z7523,Z1164,Z1164⟩,(R u121 Z2529 121),Z3743,(R (R Z6761 u10 10) u74 74)⟩,⟨⟨Z1470,Z7742,Z1470,Z1470⟩,(R (R (R Z2804 u86 86) u102 102) u117 117),(R Z5309 u120 120),Z7084⟩⟩,⟨⟨⟨(R u44 Z574 44),(R (R (R Z7219 u10 10) u74 74) u85 85),(R u44 Z574 44),(R u44 Z574 44)⟩,Z1860,Z3211,Z5854⟩,⟨⟨(R u22 Z896 22),Z7408,(R u22 Z896 22),(R u22 Z896 22)⟩,(R Z2355 u38 38),Z3465,(R Z6420 u85 85)⟩,⟨⟨(R u57 (R u27 Z1267 27) 57),Z7559,(R u57 (R u27 Z1267 27) 57),(R u57 (R u27 Z1267 27) 57)⟩,Z2584,Z3861,(R Z6812 u85 85)⟩,⟨⟨(R u22 Z1514 22),Z7768,(R u22 Z1514 22),(R u22 Z1514 22)⟩,Z2873,(R Z5412 u120 120),(R Z7106 u85 85)⟩⟩,⟨⟨⟨(R u6 Z680 6),(R (R Z7248 u10 10) u74 74),(R u6 Z680 6),(R u6 Z680 6)⟩,(R u103 (R u101 Z1999 101) 103),Z3269,(R Z6118 u85 85)⟩,⟨⟨Z989,Z7445,Z989,Z989⟩,(R u44 Z2436 44),Z3574,Z6589⟩,⟨⟨(R u27 Z1363 27),(R Z7600 u85 85),(R u27 Z1363 27),(R u27 Z1363 27)⟩,Z2646,Z5041,Z6869⟩,⟨⟨(R u27 Z1571 27),Z7812,(R u27 Z1571 27),(R u27 Z1571 27)⟩,(R u121 Z2973 121),(R Z5667 u36 36),Z7160⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p16703 ok16703)
