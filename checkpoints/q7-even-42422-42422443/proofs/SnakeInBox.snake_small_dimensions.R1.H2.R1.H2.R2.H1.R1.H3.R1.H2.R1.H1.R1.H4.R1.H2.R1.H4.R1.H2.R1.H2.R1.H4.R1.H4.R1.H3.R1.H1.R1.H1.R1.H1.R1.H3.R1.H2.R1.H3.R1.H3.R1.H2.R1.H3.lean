import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1_H3_R1_H3_R1_H2_R1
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
private def s22266 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 8412417942723020161048) (lf 155653) (lf 155653)) (node (lf 32438747488291) (lf 738668413609869326) (lf 32438747488291) (lf 32438747488291)) (lf 14430134419) (lf 141303956185273)) (node (node (lf 1171471) (lf 1144024267790204968) (lf 1171471) (lf 1171471)) (node (lf 2023609) (lf 1071965572361470022) (lf 2023609) (lf 2023609)) (lf 778333) (lf 8658034801)) (node (node (lf 50031738707987) (lf 87970325880864) (lf 50031738707987) (lf 50031738707987)) (node (lf 139100906021037) (lf 8560289127390813863950) (lf 139100906021037) (lf 139100906021037)) (lf 1908841) (lf 3408183)) (node (node (lf 4362346525) (lf 1112519960582537248) (lf 4362346525) (lf 4362346525)) (node (lf 14027399367) (lf 8191345248612301635616) (lf 14027399367) (lf 14027399367)) (lf 1076488969238724782) (lf 711652313336627224))) (node (node (node (lf 1335431) (lf 9297933715856727310360) (lf 1335431) (lf 1335431)) (node (lf 15906218125) (lf 990876589812842522) (lf 15906218125) (lf 15906218125)) (lf 1108007568553853078) (lf 17114816699)) (node (node (lf 1319053) (lf 9298023798844391161900) (lf 1319053) (lf 1319053)) (node (lf 8120705081) (lf 1153043559793819742) (lf 8120705081) (lf 8120705081)) (lf 1056801) (lf 3260675)) (node (node (lf 51129505521691) (lf 135803645821008) (lf 51129505521691) (lf 51129505521691)) (node (lf 8523358271) (lf 1062934181702877210) (lf 8523358271) (lf 8523358271)) (lf 136904835915977) (lf 3162443)) (node (node (lf 55528894308389) (lf 1062963873282097232) (lf 55528894308389) (lf 55528894308389)) (node (lf 12175328519692063621130) (lf 8117459195324550135844) (lf 12175328519692063621130) (lf 12175328519692063621130)) (lf 1007715) (lf 85771236016156))) (node (node (node (lf 1006706695) (lf 109961364242456) (lf 1006706695) (lf 1006706695)) (node (lf 1433773) (lf 90169349062692) (lf 1433773) (lf 1433773)) (lf 14832853203) (lf 141304224719069)) (node (node (lf 5704491027) (lf 1135009369001164858) (lf 5704491027) (lf 5704491027)) (node (lf 67624059232299) (lf 6936696425724523053070) (lf 67624059232299) (lf 67624059232299)) (lf 130307766132963) (lf 3293455)) (node (node (lf 121508719730829) (lf 936847138313863182) (lf 121508719730829) (lf 121508719730829)) (node (lf 11806492703664705568800) (lf 8191093047033168429088) (lf 11806492703664705568800) (lf 11806492703664705568800)) (lf 16846266603) (lf 3309929)) (node (node (lf 8412526037914533249156) (lf 1062926487001071624) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 1941709) (lf 1062952873400696874) (lf 1941709) (lf 1941709)) (lf 8389599349) (lf 1026919680415924276))) (node (node (node (lf 9740061028098481635332) (lf 7084360458003596869660) (lf 9740061028098481635332) (lf 9740061028098481635332)) (node (lf 33538930286629) (lf 129751768203306) (lf 33538930286629) (lf 33538930286629)) (lf 995415378645057692) (lf 141304358985951)) (node (node (lf 14429642887) (lf 9150621013826612281444) (lf 14429642887) (lf 14429642887)) (node (lf 33539064504349) (lf 1044913185855193102) (lf 33539064504349) (lf 33539064504349)) (lf 1892455) (lf 3227941)) (node (node (lf 122606352326799) (lf 1112497970349654048) (lf 122606352326799) (lf 122606352326799)) (node (lf 116561924391044) (lf 8560136014899087638560) (lf 116561924391044) (lf 116561924391044)) (lf 1135037413930401964) (lf 3408249)) (node (node (lf 57727112224777) (lf 8781370829800298774536) (lf 57727112224777) (lf 57727112224777)) (node (lf 14966989007) (lf 8560226107782356140102) (lf 14966989007) (lf 14966989007)) (lf 16443416757) (lf 1035953267949748324)))) (node (node (node (node (lf 286727) (lf 900806797093486616) (lf 286727) (lf 286727)) (node (lf 90068884532266470469812234) (lf 936826797214531598) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (lf 761941) (lf 1153058410315186360)) (node (node (lf 81605370723245044522893318) (lf 8486529186987256873000) (lf 81605370723245044522893318) (lf 81605370723245044522893318)) (node (lf 1564839) (lf 1044949472155336784) (lf 1564839) (lf 1564839)) (lf 1056863) (lf 141304359002361)) (node (node (lf 85232590957988797898440714) (lf 98417297686564) (lf 85232590957988797898440714) (lf 85232590957988797898440714)) (node (lf 103915996946589) (lf 6936696432321592819738) (lf 103915996946589) (lf 103915996946589)) (lf 66528037642343) (lf 3195197)) (node (node (lf 10805829785) (lf 1071946878650048548) (lf 10805829785) (lf 10805829785)) (node (lf 114912455614601) (lf 8560289137286418513952) (lf 114912455614601) (lf 114912455614601)) (lf 62129856946281) (lf 837753098071392280))) (node (node (node (lf 729663413244969092) (lf 900818891721572376) (lf 729663413244969092) (lf 729663413244969092)) (node (lf 1062952877763625100) (lf 1153006176398475290) (lf 1062952877763625100) (lf 1062952877763625100)) (lf 8120885273) (lf 2072701)) (node (node (lf 1712289) (lf 7084387492795500675124) (lf 1712289) (lf 1712289)) (node (lf 12953526453) (lf 1071986463082397804) (lf 12953526453) (lf 12953526453)) (lf 15369789603) (lf 3547567)) (node (node (lf 4093911069) (lf 135804585345118) (lf 4093911069) (lf 4093911069)) (node (lf 12953575583) (lf 8191291202118238208026) (lf 12953575583) (lf 12953575583)) (lf 136904835670185) (lf 3293515)) (node (node (lf 88255274378863047984037892) (lf 1071986461069115443) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 1679499) (lf 8191291207615796346916) (lf 1679499) (lf 1679499)) (lf 2007267) (lf 109961767116830))) (node (node (node (lf 4764852231) (lf 954846691403137048) (lf 4764852231) (lf 4764852231)) (node (lf 1581229) (lf 990882087370981412) (lf 1581229) (lf 1581229)) (lf 16846151899) (lf 141304224522429)) (node (node (lf 10182981046451145162756) (lf 1144030867007455316) (lf 10182981046451145162756) (lf 10182981046451145162756)) (node (lf 138001394393243) (lf 8191075022739054264334) (lf 138001394393243) (lf 138001394393243)) (lf 130307497681061) (lf 3227925)) (node (node (lf 8117414157133615939724) (lf 1112477079225761818) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 17248559293) (lf 9445471644047699640352) (lf 17248559293) (lf 17248559293)) (lf 1941613) (lf 3309933)) (node (node (lf 6912548903) (lf 7674485120582419595272) (lf 6912548903) (lf 6912548903)) (node (lf 15906480269) (lf 1044949469739221034) (lf 15906480269) (lf 15906480269)) (lf 8389566549) (lf 1026922978950807610))) (node (node (node (lf 13490135177) (lf 1144024266984898588) (lf 13490135177) (lf 13490135177)) (node (lf 134702859460773) (lf 936852085981970492) (lf 134702859460773) (lf 134702859460773)) (lf 1135028616360984732) (lf 140204578824415)) (node (node (lf 270361) (lf 135799082385416) (lf 270361) (lf 270361)) (node (lf 35738221977645) (lf 8117414147233648443406) (lf 35738221977645) (lf 35738221977645)) (lf 128108608643271) (lf 3424553)) (node (node (lf 122608365592719) (lf 990890335050367008) (lf 122608365592719) (lf 122608365592719)) (node (lf 12027736550504854511682) (lf 7674737335355692335136) (lf 12027736550504854511682) (lf 12027736550504854511682)) (lf 69826572574823) (lf 3539321)) (node (node (lf 11342766245) (lf 936823494652805128) (lf 11342766245) (lf 11342766245)) (node (lf 13893165199) (lf 9445732873716808532038) (lf 13893165199) (lf 13893165199)) (lf 974935) (lf 1144039659006836836)))) (node (node (node (node (lf 548899) (lf 756688307798474776) (lf 548899) (lf 548899)) (node (lf 59926403964965) (lf 1062927586781134862) (lf 59926403964965) (lf 59926403964965)) (lf 1761367) (lf 8523833403)) (node (node (lf 14026924173) (lf 9150620980841263448104) (lf 14026924173) (lf 14026924173)) (node (lf 2023575) (lf 999920072951316572) (lf 2023575) (lf 2023575)) (lf 761937) (lf 1157564759124410560)) (node (node (lf 6862900449933387776138) (lf 16577036330) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 7084401006900703232156) (lf 8560009910810986151962) (lf 7084401006900703232156) (lf 7084401006900703232156)) (lf 62129454227497) (lf 3440961)) (node (node (lf 2885984291) (lf 1112503469786923068) (lf 2885984291) (lf 2885984291)) (node (lf 15638012041) (lf 8707908125872637149216) (lf 15638012041) (lf 15638012041)) (lf 70926084202577) (lf 1035911486507892760))) (node (node (node (lf 303109) (lf 9150395792063801491480) (lf 303109) (lf 303109)) (node (lf 61026049810447) (lf 891800696545394720) (lf 61026049810447) (lf 61026049810447)) (lf 991257) (lf 114852675792889672658419772)) (node (node (lf 221203) (lf 9298023803242437673012) (lf 221203) (lf 221203)) (node (lf 16711688377) (lf 693632410759413774) (lf 16711688377) (lf 16711688377)) (lf 1053968771944571042) (lf 3227913)) (node (node (lf 88521223397517) (lf 130853897338990) (lf 88521223397517) (lf 88521223397517)) (node (lf 17114325179) (lf 8560280126788628873242) (lf 17114325179) (lf 17114325179)) (lf 1117020815994978472) (lf 3244369)) (node (node (lf 125906229436579) (lf 738667313829806088) (lf 125906229436579) (lf 125906229436579)) (node (lf 1925339) (lf 9445669804630327558180) (lf 1925339) (lf 1925339)) (lf 2023635) (lf 1026913083346157608))) (node (node (node (lf 13355835527) (lf 900806797361922076) (lf 13355835527) (lf 13355835527)) (node (lf 483379) (lf 1071946880663797796) (lf 483379) (lf 483379)) (lf 9224371956933029675162) (lf 139104127525053)) (node (node (lf 2080579607) (lf 1117019164847833190) (lf 2080579607) (lf 2080579607)) (node (lf 1126003273486450842) (lf 9445453619753585475598) (lf 1126003273486450842) (lf 1126003273486450842)) (lf 130307766132901) (lf 3244315)) (node (node (lf 52229017165851) (lf 806234503990509600) (lf 52229017165851) (lf 52229017165851)) (node (lf 9445602264933595545760) (lf 999887084515049504) (lf 9445602264933595545760) (lf 9445602264933595545760)) (lf 13429734148749317144620) (lf 3342703)) (node (node (lf 15503515811) (lf 720650709988802568) (lf 15503515811) (lf 15503515811)) (node (lf 5436465167) (lf 7674737350748855124028) (lf 5436465167) (lf 5436465167)) (lf 16712114405) (lf 105562445316160))) (node (node (node (lf 122891) (lf 1144024267119116318) (lf 122891) (lf 122891)) (node (lf 1098979476296319140) (lf 1062952875548573756) (lf 1098979476296319140) (lf 1098979476296319140)) (lf 52232909938719) (lf 2105473)) (node (node (lf 87971199107208) (lf 936823497270362120) (lf 87971199107208) (lf 87971199107208)) (node (lf 68723839311917) (lf 8117459183229922230286) (lf 68723839311917) (lf 68723839311917)) (lf 131407143526599) (lf 3244331)) (node (node (lf 8191210140627843104910) (lf 999887086193197088) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 118210990497927) (lf 8707755003485306273824) (lf 118210990497927) (lf 118210990497927)) (lf 110620845065368920025317422) (lf 3416479)) (node (node (lf 15637749925) (lf 8191246156226359771144) (lf 15637749925) (lf 15637749925)) (node (lf 1712209) (lf 8781641085360360095824) (lf 1712209) (lf 1712209)) (lf 2023639) (lf 1135043454868357240)))) (node (node (node (node (lf 1204357) (lf 7822194189957278826520) (lf 1204357) (lf 1204357)) (node (lf 11611185293) (lf 738675010679635994) (lf 11611185293) (lf 11611185293)) (lf 122609976533143) (lf 16980599003)) (node (node (lf 1712271) (lf 900818893063749676) (lf 1712271) (lf 1712271)) (node (lf 3825639465) (lf 1153042460282191964) (lf 3825639465) (lf 3825639465)) (lf 6241787937) (lf 141304157634752)) (node (node (lf 8043618172539877081226) (lf 135802974732358) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 1564735) (lf 7674584209669826576410) (lf 1564735) (lf 1564735)) (lf 13282160193960349040680) (lf 3211591)) (node (node (lf 1351717) (lf 990906279244038224) (lf 1351717) (lf 1351717)) (node (lf 647179) (lf 9445804910420125663264) (lf 647179) (lf 647179)) (lf 70926084153425) (lf 109961632899100))) (node (node (node (lf 11074117765) (lf 864774698855563288) (lf 11074117765) (lf 11074117765)) (node (lf 16040583343) (lf 1044923083876270112) (lf 16040583343) (lf 16040583343)) (lf 6241869851) (lf 139105067180253)) (node (node (lf 10403111059) (lf 1135006070466281524) (lf 10403111059) (lf 10403111059)) (node (lf 9150449853405299277976) (lf 8707556835206096961550) (lf 9150449853405299277976) (lf 9150449853405299277976)) (lf 59930430971941) (lf 3162383)) (node (node (lf 121506572230797) (lf 140754065391744) (lf 121506572230797) (lf 121506572230797)) (node (lf 70922862567457) (lf 6936714450018637217824) (lf 70922862567457) (lf 70922862567457)) (lf 7449960491) (lf 3490139)) (node (node (lf 125906229436549) (lf 936825697434468360) (lf 125906229436549) (lf 125906229436549)) (node (lf 1712333) (lf 8781695104366632828964) (lf 1712333) (lf 1712333)) (lf 1859795) (lf 1116987274916986924))) (node (node (node (lf 1122313) (lf 6641602571436743295004) (lf 1122313) (lf 1122313)) (node (lf 1532083) (lf 114358605185066) (lf 1532083) (lf 1532083)) (lf 139103053766869) (lf 2089087)) (node (node (lf 10268893319) (lf 1144050658216755320) (lf 10268893319) (lf 10268893319)) (node (lf 35738222026797) (lf 8707601871202370748430) (lf 35738222026797) (lf 35738222026797)) (lf 16443613413) (lf 3178785)) (node (node (lf 88521357615255) (lf 846775146974248992) (lf 88521357615255) (lf 88521357615255)) (node (lf 15369674953) (lf 7305757417884556427296) (lf 15369674953) (lf 15369674953)) (lf 139104127639725) (lf 3482023)) (node (node (lf 1384489) (lf 8117288043145546956808) (lf 1384489) (lf 1384489)) (node (lf 7449862223) (lf 8707800054874742849596) (lf 7449862223) (lf 7449862223)) (lf 16980549845) (lf 136352864755832))) (node (node (node (lf 1171595) (lf 900822191330246696) (lf 1171595) (lf 1171595)) (node (lf 1515699) (lf 990900779068653638) (lf 1515699) (lf 1515699)) (lf 1144036915530088654) (lf 8658083905)) (node (node (lf 101165808427144) (lf 98415821291534) (lf 101165808427144) (lf 101165808427144)) (node (lf 95507501207548606221221916) (lf 8707800029585975410702) (lf 95507501207548606221221916) (lf 95507501207548606221221916)) (lf 9076870068535266394278) (lf 3440943)) (node (node (lf 18144022470681) (lf 1062947929088426016) (lf 18144022470681) (lf 18144022470681)) (node (lf 963883583378350214) (lf 8191291205416773091360) (lf 963883583378350214) (lf 963883583378350214)) (lf 140203773485231) (lf 3441023)) (node (node (lf 15637881001) (lf 8707800026287440527368) (lf 15637881001) (lf 15637881001)) (node (lf 6107586579) (lf 9445732885811436437596) (lf 6107586579) (lf 6107586579)) (lf 8121032761) (lf 6641530511643681980440))))) (node (node (node (node (node (lf 286725) (lf 702645112269930520) (lf 286725) (lf 286725)) (node (lf 90067113590792198824411146) (lf 78074721157134) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (lf 14698569875) (lf 1153058410315284712)) (node (node (lf 9961593097067773902854) (lf 7896161319033439420456) (lf 9961593097067773902854) (lf 9961593097067773902854)) (node (lf 1564851) (lf 1153030365654286406) (lf 1564851) (lf 1564851)) (lf 6376104017) (lf 70926621089857)) (node (node (lf 85231410240267290920763402) (lf 98417029251104) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 139100906021021) (lf 8707908115977032499214) (lf 139100906021021) (lf 139100906021021)) (lf 62129454243941) (lf 3424567)) (node (node (lf 4362346521) (lf 1153019921635999776) (lf 4362346521) (lf 4362346521)) (node (lf 15638012103) (lf 8560280130087163756576) (lf 15638012103) (lf 15638012103)) (lf 1144045712696787118) (lf 783709907374686232))) (node (node (node (lf 1204363) (lf 6641611576436974796824) (lf 1204363) (lf 1204363)) (node (lf 103915460010125) (lf 999883789067599898) (lf 103915460010125) (lf 103915460010125)) (lf 712789) (lf 16846250171)) (node (node (lf 1712269) (lf 1144024268058640428) (lf 1712269) (lf 1712269)) (node (lf 3825541145) (lf 1062977064804384872) (lf 3825541145) (lf 3825541145)) (lf 8657707041) (lf 3293443)) (node (node (lf 4093878299) (lf 120958292688988) (lf 4093878299) (lf 4093878299)) (node (lf 4228243487) (lf 7674692296060883664922) (lf 4228243487) (lf 4228243487)) (lf 136904835915945) (lf 3195211)) (node (node (lf 55528894341157) (lf 1071971067906097203) (lf 55528894341157) (lf 55528894341157)) (node (lf 1695949) (lf 8191246171619522560036) (lf 1695949) (lf 1695949)) (lf 111830139851395718072385586) (lf 1116978478823964700))) (node (node (node (lf 1543577607) (lf 1135017067461705752) (lf 1543577607) (lf 1543577607)) (node (lf 1433769) (lf 846766899294863396) (lf 1433769) (lf 1433769)) (lf 16846135515) (lf 141304224719037)) (node (node (lf 3557007385) (lf 1117002671636545600) (lf 3557007385) (lf 3557007385)) (node (lf 94905178124558541550665770) (lf 7305631307199385174030) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (lf 15638241507) (lf 3326223)) (node (node (lf 846764701413228684) (lf 1112503466699915278) (lf 846764701413228684) (lf 846764701413228684)) (node (lf 11806492703664571351072) (lf 8560027928508030550048) (lf 11806492703664571351072) (lf 11806492703664571351072)) (lf 16040943843) (lf 3178861)) (node (node (lf 8412526040113556504708) (lf 1071933686255829000) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 1679501) (lf 1153024867290284074) (lf 1679501) (lf 1679501)) (lf 8121131109) (lf 864793392365174842))) (node (node (node (lf 1188972293469052932) (lf 7084387479601361141788) (lf 1188972293469052932) (lf 1188972293469052932)) (node (lf 4094074917) (lf 130851279847466) (lf 4094074917) (lf 4094074917)) (lf 1135028616763703452) (lf 141304358887647)) (node (node (lf 7895918115861830975622) (lf 1117018059967430756) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 68723570860085) (lf 1062927584633110542) (lf 68723570860085) (lf 68723570860085)) (lf 61029942616135) (lf 3309861)) (node (node (lf 122608365609119) (lf 936847139521822752) (lf 122608365609119) (lf 122608365609119)) (node (lf 125358017413252) (lf 8707709967489032486944) (lf 125358017413252) (lf 125358017413252)) (lf 9298226494919463764140) (lf 3424633)) (node (node (lf 57728185999369) (lf 9445453616455050592264) (lf 57728185999369) (lf 57728185999369)) (node (lf 16040730831) (lf 8191345269503022563398) (lf 16040730831) (lf 16040730831)) (lf 991351) (lf 125353654616164)))) (node (node (node (node (lf 548871) (lf 711652311524687896) (lf 548871) (lf 548871)) (node (lf 90068884532267569981440010) (lf 990869992743075854) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (lf 14832804051) (lf 8523849851)) (node (node (lf 11745353871) (lf 1026913081534218280) (lf 11745353871) (lf 11745353871)) (node (lf 1564823) (lf 1062963870664851536) (lf 1564823) (lf 1564823)) (lf 778273) (lf 141304359002305)) (node (node (lf 85232590957989897410068490) (lf 135800693030948) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 139100905971885) (lf 7674566195271317061658) (lf 139100905971885) (lf 139100905971885)) (lf 62129454243881) (lf 3350935)) (node (node (lf 10805813401) (lf 114361222430762) (lf 10805813401) (lf 10805813401)) (node (lf 128106595147913) (lf 8707863089876363362336) (lf 128106595147913) (lf 128106595147913)) (lf 70926084202605) (lf 864774700667502616))) (node (node (node (lf 1089541) (lf 7822230218754297856024) (lf 1089541) (lf 1089541)) (node (lf 1433647) (lf 738678309214519328) (lf 1433647) (lf 1433647)) (lf 991317) (lf 70926889492541)) (node (node (lf 936836692953890952) (lf 837768494254080052) (lf 936836692953890952) (lf 936836692953890952)) (node (lf 12416622761) (lf 1153051256375214188) (lf 12416622761) (lf 12416622761)) (lf 15772475619) (lf 3383707)) (node (node (lf 6241394717) (lf 127555362455656) (lf 6241394717) (lf 6241394717)) (node (lf 17114341567) (lf 8560226083593100328986) (lf 17114341567) (lf 17114341567)) (lf 1117020816129425576) (lf 3342667)) (node (node (lf 88255274414891845003001860) (lf 639588122027474952) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 1794255) (lf 8560226089090658467876) (lf 1794255) (lf 1794255)) (lf 2007251) (lf 1026907585788018718))) (node (node (node (lf 13355786375) (lf 9150539907251877609496) (lf 13355786375) (lf 13355786375)) (node (lf 1581225) (lf 999889286625738788) (lf 1581225) (lf 1581225)) (lf 14967070875) (lf 139104664527069)) (node (node (lf 10182981059645553180690) (lf 1144031966519083094) (lf 10182981059645553180690) (lf 10182981059645553180690)) (node (lf 855787295844221082) (lf 8560009904213916385294) (lf 855787295844221082) (lf 855787295844221082)) (lf 15369789605) (lf 3277077)) (node (node (lf 990895282853224588) (lf 936847139119169562) (lf 990895282853224588) (lf 990895282853224588)) (node (lf 17248559289) (lf 891800691847544864) (lf 17248559289) (lf 17248559289)) (lf 68727060930661) (lf 3342701)) (node (node (lf 6912598055) (lf 5903651732698609958920) (lf 6912598055) (lf 6912598055)) (node (lf 5436465223) (lf 1062963868517138474) (lf 5436465223) (lf 5436465223)) (lf 8389566517) (lf 102263910432826))) (node (node (node (lf 110512261243017) (lf 6862963501421172195358) (lf 110512261243017) (lf 110512261243017)) (node (lf 846777897163571364) (lf 990895281510514748) (lf 846777897163571364) (lf 846777897163571364)) (lf 1826911) (lf 140203773386943)) (node (node (lf 204809) (lf 806232303356608520) (lf 204809) (lf 204809)) (node (lf 35738221977629) (lf 8560136005003482988558) (lf 35738221977629) (lf 35738221977629)) (lf 131407277777095) (lf 3457321)) (node (node (lf 7010483411371519295630) (lf 990879886938439712) (lf 7010483411371519295630) (lf 7010483411371519295630)) (node (lf 12027664488512300269574) (lf 8117459193125526880288) (lf 12027664488512300269574) (lf 12027664488512300269574)) (lf 62129856897071) (lf 3187075)) (node (node (lf 15637749927) (lf 7674692286165279014920) (lf 15637749927) (lf 15637749927)) (node (lf 16040845519) (lf 8191345275000580702288) (lf 16040845519) (lf 16040845519)) (lf 2040055) (lf 126453166243942)))) (node (node (node (node (lf 77978150488493595035746308) (lf 6641602569237720039448) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 59927477723179) (lf 1071934786035892238) (lf 59927477723179) (lf 59927477723179)) (lf 6376054855) (lf 8255135803)) (node (node (lf 10805698697) (lf 1116985074618597416) (lf 10805698697) (lf 10805698697)) (node (lf 9076653869361316282518) (lf 1044956069225103452) (lf 9076653869361316282518) (lf 9076653869361316282518)) (lf 1056861) (lf 1157564759124410560)) (node (node (lf 8043492070650799079562) (lf 103366106644540) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 9298023808194401697964) (lf 8707583863400931000346) (lf 9298023808194401697964) (lf 9298023808194401697964)) (lf 66527500738601) (lf 3473729)) (node (node (lf 11208532131) (lf 936857586157355078) (lf 11208532131) (lf 11208532131)) (node (lf 1044949476249747592) (lf 8781695102167609573408) (lf 1044949476249747592) (lf 1044949476249747592)) (lf 70926084186217) (lf 83570400100363))) (node (node (node (lf 9463472261) (lf 9297969744653746339864) (lf 9463472261) (lf 9463472261)) (node (lf 11142328850567594852390) (lf 936836692819181600) (lf 11142328850567594852390) (lf 11142328850567594852390)) (lf 1549304248285167640) (lf 114852675792889672658288700)) (node (node (lf 679955) (lf 1117002670831239220) (lf 679955) (lf 679955)) (node (lf 12416524441) (lf 7674539167076483022862) (lf 12416524441) (lf 12416524441)) (lf 1876069) (lf 3260681)) (node (node (lf 103914654638235) (lf 130851279921262) (lf 103914654638235) (lf 103914654638235)) (node (lf 17114325167) (lf 8781650062872800903194) (lf 17114325167) (lf 17114325167)) (lf 1925227) (lf 3293521)) (node (node (lf 99517413531813) (lf 76974941093896) (lf 99517413531813) (lf 99517413531813)) (node (lf 1794187) (lf 8560280132286187012132) (lf 1794187) (lf 1794187)) (lf 2056419) (lf 810742500255236140))) (node (node (node (lf 13355901063) (lf 9297870667660967264284) (lf 13355901063) (lf 13355901063)) (node (lf 417827) (lf 1153011673956614180) (lf 417827) (lf 417827)) (lf 1810525) (lf 9445872513900345131196)) (node (node (lf 5838725143) (lf 1144040762612105318) (lf 5838725143) (lf 5838725143)) (node (lf 1126004372998078618) (lf 7674584203072756809742) (lf 1126004372998078618) (lf 1126004372998078618)) (lf 16443580645) (lf 3277083)) (node (node (lf 52229017165839) (lf 738678307805233184) (lf 52229017165839) (lf 52229017165839)) (node (lf 581699) (lf 1044923081459843104) (lf 581699) (lf 581699)) (lf 13429788193594314407980) (lf 3408241)) (node (node (lf 11745419399) (lf 6936696422425988169736) (lf 11745419399) (lf 11745419399)) (node (lf 6375989319) (lf 8117504244514963456060) (lf 6375989319) (lf 6375989319)) (lf 16712114389) (lf 1116998270033264704))) (node (node (node (lf 221195) (lf 1116979577060458526) (lf 221195) (lf 221195)) (node (lf 1098981675319574692) (lf 1071960074803331132) (lf 1098981675319574692) (lf 1098981675319574692)) (lf 140202699612375) (lf 70927023841393)) (node (node (lf 101165808427158) (lf 1112503466297262088) (lf 101165808427158) (lf 101165808427158)) (node (lf 68723839311901) (lf 8117504219226196017166) (lf 68723839311901) (lf 68723839311901)) (lf 131407143526567) (lf 3260715)) (node (node (lf 8191210140627843072142) (lf 1044923081459916832) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 127007083520135) (lf 8781541979780278698016) (lf 127007083520135) (lf 127007083520135)) (lf 110621361578709332567638062) (lf 3359103)) (node (node (lf 101716168319113) (lf 8117504215927661133832) (lf 101716168319113) (lf 101716168319113)) (node (lf 184725470322766) (lf 9445723872015111913552) (lf 184725470322766) (lf 184725470322766)) (lf 2039929) (lf 5829873772398985314328)))) (node (node (node (node (lf 1335429) (lf 8412490000317058220056) (lf 1335429) (lf 1335429)) (node (lf 15906218149) (lf 846761401736724506) (lf 15906218149) (lf 15906218149)) (lf 1108007568553951430) (lf 16980598971)) (node (node (lf 10805682313) (lf 9297969755648862617644) (lf 10805682313) (lf 10805682313)) (node (lf 8120639541) (lf 1044957168736731230) (lf 8120639541) (lf 8120639541)) (lf 8657805345) (lf 3162371)) (node (node (lf 1286173) (lf 114358605185075) (lf 1286173) (lf 1286173)) (node (lf 4362592315) (lf 8560027925209495666714) (lf 4362592315) (lf 4362592315)) (lf 13282196226605860028456) (lf 3227975)) (node (node (lf 29139809902627) (lf 1112510068198965328) (lf 29139809902627) (lf 29139809902627)) (node (lf 745539) (lf 936838887815594020) (lf 745539) (lf 745539)) (lf 13577380161132323242088) (lf 954848892238331932))) (node (node (node (lf 1155205) (lf 954873082366558232) (lf 1155205) (lf 1155205)) (node (lf 16040452239) (lf 1062937482385784864) (lf 16040452239) (lf 16040452239)) (lf 6376087579) (lf 139105067180221)) (node (node (lf 14161207443) (lf 864793390553235514) (lf 14161207443) (lf 14161207443)) (node (lf 1531963) (lf 8781343811501069385742) (lf 1531963) (lf 1531963)) (lf 64328477483045) (lf 3211535)) (node (node (lf 121508719730843) (lf 806232303759261710) (lf 121508719730843) (lf 121508719730843)) (node (lf 11806492703664705601592) (lf 7305649331493499338784) (lf 11806492703664705601592) (lf 11806492703664705601592)) (lf 8255266859) (lf 3318163)) (node (node (lf 6641602578041397330052) (lf 990868892963012616) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 14832771277) (lf 9445777891021384646692) (lf 14832771277) (lf 14832771277)) (lf 1859763) (lf 963865987097739310))) (node (node (node (lf 9740061028098481635332) (lf 6862963500321660567580) (lf 9740061028098481635332) (lf 9740061028098481635332)) (node (lf 1466531) (lf 120955675050026) (lf 1466531) (lf 1466531)) (lf 121510733455517) (lf 115457138711704186634747966)) (node (node (lf 14429659287) (lf 1144052857240010876) (lf 14429659287) (lf 14429659287)) (node (lf 35738222026781) (lf 846754799298101262) (lf 35738222026781) (lf 35738222026781)) (lf 15906676901) (lf 3244321)) (node (node (lf 105014166282395) (lf 1112492472791433248) (lf 105014166282395) (lf 105014166282395)) (node (lf 14295834757) (lf 7674692299359418548256) (lf 14295834757) (lf 14295834757)) (lf 1135037413930598604) (lf 3391859)) (node (node (lf 22542605918217) (lf 8191075019440519381000) (lf 22542605918217) (lf 22542605918217)) (node (lf 6375989263) (lf 8781587031169715273788) (lf 6375989263) (lf 6375989263)) (lf 16980549813) (lf 139651399639166))) (node (node (node (lf 1269899) (lf 1035937876733116456) (lf 1269899) (lf 1269899)) (node (lf 1564857) (lf 999907978323411014) (lf 1564857) (lf 1564857)) (lf 1004422578034032798) (lf 70926889590897)) (node (node (lf 32437673631771) (lf 135799216635918) (lf 32437673631771) (lf 32437673631771)) (node (lf 103916399665325) (lf 8781587005880947834894) (lf 103916399665325) (lf 103916399665325)) (lf 9076843046387410583718) (lf 3424565)) (node (node (lf 35736342749209) (lf 1112518861070893088) (lf 35736342749209) (lf 35736342749209)) (node (lf 1035941177416278150) (lf 8560226086891635212320) (lf 1035941177416278150) (lf 1035941177416278150)) (lf 140203773255855) (lf 3539327)) (node (node (lf 8560118005452542083208) (lf 8781587002582412951560) (lf 8560118005452542083208) (lf 8560118005452542083208)) (node (lf 14430150867) (lf 9445804952201567518828) (lf 14430150867) (lf 14430150867)) (lf 113643749955258445950943288) (lf 6862891440528599253016))))) (node (node (node (node (node (lf 90119) (lf 9297861658262689251352) (lf 90119) (lf 90119)) (node (lf 90068884478223274941366282) (lf 846754804666957838) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (lf 981902380739747986) (lf 1153058410315284664)) (node (node (lf 9961593105863866925062) (lf 9150539916047970631720) (lf 9961593105863866925062) (lf 9961593105863866925062)) (node (lf 1466535) (lf 990906276626792528) (lf 1466535) (lf 1466535)) (lf 6376103969) (lf 8658034753)) (node (node (lf 85232590831888008332066826) (lf 87970326437920) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 106115557138589) (lf 6051252716781923729434) (lf 106115557138589) (lf 106115557138589)) (lf 66527500755045) (lf 3359035)) (node (node (lf 10625612834976808796184) (lf 936847139790258212) (lf 10625612834976808796184) (lf 10625612834976808796184)) (node (lf 13490512009) (lf 8707854082677108604960) (lf 13490512009) (lf 13490512009)) (lf 1144045712428351662) (lf 810731500307120152))) (node (node (node (lf 1335435) (lf 6862999526919656341528) (lf 1335435) (lf 1335435)) (node (lf 130303739076749) (lf 1044919785341386778) (lf 130303739076749) (lf 130303739076749)) (lf 991319) (lf 16846119099)) (node (node (lf 1319049) (lf 9150539918246993887276) (lf 1319049) (lf 1319049)) (node (lf 8120639529) (lf 1071984264059142248) (lf 8120639529) (lf 8120639529)) (lf 15504023779) (lf 3318163)) (node (node (lf 6241361947) (lf 135804451127388) (lf 6241361947) (lf 6241361947)) (node (lf 8523341871) (lf 7674737332057157451802) (lf 8523341871) (lf 8523341871)) (lf 136904835899593) (lf 3244363)) (node (node (lf 88253503491431971867082756) (lf 1071984262045827123) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 1794253) (lf 9445624768634053771300) (lf 1794253) (lf 1794253)) (lf 2023669) (lf 837756401438113822))) (node (node (node (lf 2617319431) (lf 1144024266716463128) (lf 2617319431) (lf 2617319431)) (node (lf 1581231) (lf 891802895568650276) (lf 1581231) (lf 1581231)) (lf 14832853147) (lf 141304224653533)) (node (node (lf 5704687641) (lf 1144024269400817728) (lf 5704687641) (lf 5704687641)) (node (lf 94905178124558541550665754) (lf 7674566188674247294990) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (lf 128108474425509) (lf 3178773)) (node (node (lf 990879889489084556) (lf 1071934784022142990) (lf 990879889489084556) (lf 990879889489084556)) (node (lf 17248559295) (lf 8707601881097975398432) (lf 17248559295) (lf 17248559295)) (lf 16846282987) (lf 3195245)) (node (node (lf 8412526040113757855876) (lf 1152998479548645384) (lf 8412526040113757855876) (lf 8412526040113757855876)) (node (lf 15906611405) (lf 936857579513495594) (lf 15906611405) (lf 15906611405)) (lf 8121131061) (lf 109963646165050))) (node (node (node (lf 110511187370119) (lf 109961632677916) (lf 110511187370119) (lf 110511187370119)) (node (lf 93091568025198314593337380) (lf 140746884644906) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (lf 1135028616763637916) (lf 141304358887615)) (node (node (lf 1253401) (lf 1117019159479058534) (lf 1253401) (lf 1253401)) (node (lf 33539064438813) (lf 7305757407988951777294) (lf 33539064438813) (lf 33539064438813)) (lf 57731273252903) (lf 3326245)) (node (node (lf 122606218076303) (lf 1112503467907874848) (lf 122606218076303) (lf 122606218076303)) (node (lf 125358554316932) (lf 8781496943784004911136) (lf 125358554316932) (lf 125358554316932)) (lf 1135037413527748780) (lf 3449251)) (node (node (lf 10920940896786378440740) (lf 7674584199774221926408) (lf 10920940896786378440740) (lf 10920940896786378440740)) (node (lf 14966972615) (lf 8560280150977884684358) (lf 14966972615) (lf 14966972615)) (lf 1040503) (lf 1117018061242564708)))) (node (node (node (node (lf 286739) (lf 6420223625954293252120) (lf 286739) (lf 286739)) (node (lf 1417261) (lf 999877191997833230) (lf 1417261) (lf 1417261)) (lf 16443482325) (lf 8389615675)) (node (node (lf 7600842271574514024582) (lf 9150611973642008690728) (lf 7600842271574514024582) (lf 7600842271574514024582)) (node (lf 2023615) (lf 1071971069919608912) (lf 2023615) (lf 2023615)) (lf 8657821777) (lf 141304224751809)) (node (node (lf 102815008792731) (lf 9395658794) (lf 102815008792731) (lf 102815008792731)) (node (lf 139100905971869) (lf 8117288053041151606810) (lf 139100905971869) (lf 139100905971869)) (lf 66527500754985) (lf 3375425)) (node (node (lf 864779649745649816) (lf 130849266098218) (lf 864779649745649816) (lf 864779649745649816)) (node (lf 15638077641) (lf 8781650066171335786528) (lf 15638077641) (lf 15638077641)) (lf 62129856946257) (lf 109961364463640))) (node (node (node (lf 73733) (lf 8412526029114077249560) (lf 73733) (lf 73733)) (node (lf 25841409253391) (lf 87970325807136) (lf 25841409253391) (lf 25841409253391)) (lf 696345) (lf 68726792364093)) (node (node (lf 1204243) (lf 9297996781644673400884) (lf 1204243) (lf 1204243)) (node (lf 12416622745) (lf 1153052355886841966) (lf 12416622745) (lf 12416622745)) (lf 15504007331) (lf 3178761)) (node (node (lf 51131384602653) (lf 129754385711212) (lf 51131384602653) (lf 51131384602653)) (node (lf 12819325103) (lf 8707800036183045177370) (lf 12819325103) (lf 12819325103)) (lf 1049465172316979368) (lf 3178833)) (node (node (lf 88255274414894044026257412) (lf 693631317556019208) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 1925327) (lf 8707800041680603316260) (lf 1925327) (lf 1925327)) (lf 2007219) (lf 1144001176099864606))) (node (node (node (lf 10134610055) (lf 9150548914451132366872) (lf 10134610055) (lf 10134610055)) (node (lf 105564794618024) (lf 1044925282899525668) (lf 105564794618024) (lf 105564794618024)) (lf 14698569883) (lf 139104664527037)) (node (node (lf 10182981059645284696068) (lf 1144039663100477540) (lf 10182981059645284696068) (lf 10182981059645284696068)) (node (lf 1126004373065261234) (lf 8707583856803861233678) (lf 1126004373065261234) (lf 1126004373065261234)) (lf 134706081112293) (lf 3162395)) (node (node (lf 1302559) (lf 1112503467505221658) (lf 1302559) (lf 1302559)) (node (lf 141300197695649) (lf 936836688792338464) (lf 141300197695649) (lf 141300197695649)) (lf 68727060930605) (lf 3285391)) (node (node (lf 15503532199) (lf 7674539163777948139528) (lf 15503532199) (lf 15503532199)) (node (lf 6376005711) (lf 1044956066809085994) (lf 6376005711) (lf 6376005711)) (lf 7852564533) (lf 1116994971498381370))) (node (node (node (lf 7379454317793297612932) (lf 9297933719155262193694) (lf 7379454317793297612932) (lf 7379454317793297612932)) (node (lf 9002857885867424759972) (lf 999902480765272124) (lf 9002857885867424759972) (lf 9002857885867424759972)) (lf 6376054815) (lf 9445881521099734106302)) (node (node (lf 2214797321) (lf 1112477078017802248) (lf 2214797321) (lf 2214797321)) (node (lf 68723839311925) (lf 9445579720543152078862) (lf 68723839311925) (lf 68723839311925)) (lf 131407277777063) (lf 3162411)) (node (node (lf 8191075032088930599054) (lf 1112510064977739808) (lf 8191075032088930599054) (lf 8191075032088930599054)) (node (lf 12027736546106338197510) (lf 8191246169420499304480) (lf 12027736546106338197510) (lf 12027736546106338197510)) (lf 69826572574767) (lf 3219847)) (node (node (lf 12416524453) (lf 7674737322161552801800) (lf 12416524453) (lf 12416524453)) (node (lf 14966972559) (lf 8560280156475442823248) (lf 14966972559) (lf 14966972559)) (lf 2089207) (lf 136348770959472)))) (node (node (node (node (lf 1106053) (lf 6862963498122637312024) (lf 1106053) (lf 1106053)) (node (lf 59927477723173) (lf 1152999579328708622) (lf 59927477723173) (lf 59927477723173)) (lf 122609976631495) (lf 17114833147)) (node (node (lf 1171593) (lf 6862999537914772619308) (lf 1171593) (lf 1171593)) (node (lf 1515577) (lf 1062970467734618204) (lf 1515577) (lf 1515577)) (lf 761889) (lf 141304291885248)) (node (node (lf 8043618172539944263818) (lf 135802303643708) (lf 8043618172539944263818) (lf 8043618172539944263818)) (node (lf 9298023808194401697948) (lf 8781370839695903424538) (lf 9298023808194401697948) (lf 9298023808194401697948)) (lf 66528037642281) (lf 3522881)) (node (node (lf 15235063971) (lf 1112503470458011718) (lf 15235063971) (lf 15235063971)) (node (lf 745551) (lf 8781713116566119088160) (lf 745551) (lf 745551)) (lf 62129722695761) (lf 810733704162213916))) (node (node (node (lf 11074084997) (lf 900822190256504856) (lf 11074084997) (lf 11074084997)) (node (lf 16040452263) (lf 990879888347725856) (lf 16040452263) (lf 16040452263)) (lf 1794139) (lf 141304224768221)) (node (node (lf 1812127763) (lf 1144024268595511348) (lf 1812127763) (lf 1812127763)) (node (lf 16711622825) (lf 8117261024846317568014) (lf 16711622825) (lf 16711622825)) (lf 57731139264549) (lf 3293449)) (node (node (lf 121506840682651) (lf 135805659086958) (lf 121506840682651) (lf 121506840682651)) (node (lf 17114325151) (lf 8707908122574102265882) (lf 17114325151) (lf 17114325151)) (lf 7449976939) (lf 3342673)) (node (node (lf 125906229469349) (lf 846753704886894600) (lf 125906229469349) (lf 125906229469349)) (node (lf 1925259) (lf 8560289139485441769508) (lf 1925259) (lf 1925259)) (lf 2056403) (lf 837764098019508268))) (node (node (node (lf 13356032135) (lf 6862945485923151052828) (lf 13356032135) (lf 13356032135)) (node (lf 417811) (lf 103363488743466) (lf 417811) (lf 417811)) (lf 8389369941) (lf 9445872513900345000124)) (node (node (lf 10268893331) (lf 136352864600176) (lf 10268893331) (lf 10268893331)) (node (lf 1548349) (lf 8117306060842591354894) (lf 1548349) (lf 1548349)) (lf 134705812644005) (lf 3293467)) (node (node (lf 52228882915343) (lf 1112479278651703328) (lf 52228882915343) (lf 52228882915343)) (node (lf 680003) (lf 1062937480237760544) (lf 680003) (lf 680003)) (lf 13429788191944845590572) (lf 3441009)) (node (node (lf 15503581351) (lf 7305631303900850290696) (lf 15503581351) (lf 15503581351)) (node (lf 7449731143) (lf 8191291220809935880252) (lf 7449731143) (lf 7449731143)) (lf 16712114357) (lf 1135012668542779456))) (node (node (node (lf 352267) (lf 6641602578033813061672) (lf 352267) (lf 352267)) (node (lf 516153) (lf 1153024868096147516) (lf 516153) (lf 516153)) (lf 140202699612319) (lf 8658083961)) (node (node (lf 101165338640520) (lf 1071931485487259656) (lf 101165338640520) (lf 101165338640520)) (node (lf 33538661785629) (lf 8191291195521168441358) (lf 33538661785629) (lf 33538661785629)) (lf 131407143297191) (lf 3309867)) (node (node (lf 8191210140077751713934) (lf 1044933530578911264) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 127008023044231) (lf 9445624766435030515744) (lf 127008023044231) (lf 127008023044231)) (lf 140203773485287) (lf 3383707)) (node (node (lf 128105521160357) (lf 8191291192222633558024) (lf 128105521160357) (lf 128105521160357)) (node (lf 14027448521) (lf 8560289163674697580624) (lf 14027448521) (lf 14027448521)) (lf 8121131113) (lf 6198808653873847435288)))) (node (node (node (node (lf 1138823) (lf 774702706307989528) (lf 1138823) (lf 1138823)) (node (lf 12684992653) (lf 891797398010511386) (lf 12684992653) (lf 12684992653)) (lf 1108007568553951382) (lf 17114816747)) (node (node (lf 1155209) (lf 7084387488397454164012) (lf 1155209) (lf 1155209)) (node (lf 4362543145) (lf 1062971567246245982) (lf 4362543145) (lf 4362543145)) (lf 1056849) (lf 3195139)) (node (node (lf 2214830107) (lf 114361222922320) (lf 2214830107) (lf 2214830107)) (node (lf 4362592303) (lf 8707601877799440515098) (lf 4362592303) (lf 4362592303)) (lf 136904835916005) (lf 3293511)) (node (node (lf 29140078370853) (lf 1044949474772582480) (lf 29140078370853) (lf 29140078370853)) (node (lf 876611) (lf 7674692301558441803812) (lf 876611) (lf 876611)) (lf 13577380161132188991568) (lf 963856091493089308))) (node (node (node (lf 1351813) (lf 963880281621315608) (lf 1351813) (lf 1351813)) (node (lf 1071961176664227982) (lf 1071944681640542240) (lf 1071961176664227982) (lf 1071961176664227982)) (lf 104576584825608357357961242) (lf 139105067049149)) (node (node (lf 14161240211) (lf 9298023806540972556346) (lf 14161240211) (lf 14161240211)) (node (lf 34638710399019) (lf 6051252710184853962766) (lf 34638710399019) (lf 34638710399019)) (lf 64328745918501) (lf 3244303)) (node (node (lf 103914654638221) (lf 720654013691068430) (lf 103914654638221) (lf 103914654638221)) (node (lf 96718788228421268288241696) (lf 7674584212968361459744) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (lf 16040960235) (lf 3514795)) (node (node (lf 8412526040113757855906) (lf 999876092217769992) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 15906513101) (lf 9445795905419894161444) (lf 15906513101) (lf 15906513101)) (lf 1728691) (lf 1026916381881040942))) (node (node (node (lf 1188963496369373188) (lf 7084324429206577840156) (lf 1188963496369373188) (lf 1188963496369373188)) (node (lf 1466515) (lf 122055186694186) (lf 1466515) (lf 1466515)) (lf 139103053717661) (lf 115457138711704186634616894)) (node (node (lf 14429642899) (lf 9150548947436481200212) (lf 14429642899) (lf 14429642899)) (node (lf 68723839311931) (lf 936826793187688462) (lf 68723839311931) (lf 68723839311931)) (lf 16443547813) (lf 3178789)) (node (node (lf 122606352326811) (lf 891800691847618592) (lf 122606352326811) (lf 122606352326811)) (node (lf 15369576581) (lf 8117414157129253093408) (lf 15369576581) (lf 15369576581)) (lf 1135037413930598572) (lf 3506547)) (node (node (lf 31338833158153) (lf 8560009900915381501960) (lf 31338833158153) (lf 31338833158153)) (node (lf 7449731087) (lf 8117504250012521594950) (lf 7449731087) (lf 7449731087)) (lf 16443547861) (lf 1026937272601968724))) (node (node (node (lf 11611119757) (lf 109962437984296) (lf 11611119757) (lf 11611119757)) (node (lf 1515687) (lf 1044943974597197894) (lf 1515687) (lf 1515687)) (lf 1144036915530023070) (lf 70926889590849)) (node (node (lf 32437539397651) (lf 98416626597914) (lf 32437539397651) (lf 32437539397651)) (node (lf 103916399665309) (lf 9445669792535699652622) (lf 103916399665309) (lf 103916399665309)) (lf 9076870068535266164902) (lf 3473717)) (node (node (lf 2214846489) (lf 1071944679626792992) (lf 2214846489) (lf 2214846489)) (node (lf 1035945575462789254) (lf 8707800039481580060704) (lf 1035945575462789254) (lf 1035945575462789254)) (lf 1144045712696983758) (lf 125353654517827)) (node (node (lf 25841543503907) (lf 693632417336082446) (lf 25841543503907) (lf 25841543503907)) (lf 14698586323) (lf 141303956283625) (lf 900805697581842456))))) (node (node (node (node (node (lf 155655) (lf 6346391613663047041048) (lf 155655) (lf 155655)) (node (lf 90068884532267570048622602) (lf 891790800940744718) (lf 90068884532267570048622602) (lf 90068884532267570048622602)) (lf 1744981) (lf 1121531563521933496)) (node (node (lf 9961593105864873598986) (lf 9150548923247225389096) (lf 9961593105864873598986) (lf 9961593105864873598986)) (node (lf 1466519) (lf 999913475881549904) (lf 1466519) (lf 1466519)) (lf 778321) (lf 8657969217)) (node (node (lf 85232590957989897477251082) (lf 135800424595488) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 139101174472885) (lf 720660605593452570) (lf 139101174472885) (lf 139101174472885)) (lf 57731273498665) (lf 3391803)) (node (node (lf 10805829789) (lf 1112518861339328548) (lf 10805829789) (lf 10805829789)) (node (lf 128107132035271) (lf 8781641058972081029152) (lf 128107132035271) (lf 128107132035271)) (lf 9372022478413690945710) (lf 837753102903230488))) (node (node (node (lf 1335443) (lf 7084360455804573614104) (lf 1335443) (lf 1335443)) (node (lf 130304812884109) (lf 1071941383105658906) (lf 130304812884109) (lf 130304812884109)) (lf 712729) (lf 9372081034554964132026)) (node (node (lf 1712265) (lf 1144024268192858158) (lf 1712265) (lf 1712265)) (node (lf 8120639513) (lf 1153049057351958632) (lf 8120639513) (lf 8120639513)) (lf 15772459235) (lf 3326211)) (node (node (lf 51131384569883) (lf 122057804316766) (lf 51131384569883) (lf 51131384569883)) (node (lf 12953575611) (lf 8117504225823265783834) (lf 12953575611) (lf 12953575611)) (lf 136904835899561) (lf 3260747)) (node (node (lf 88255274414894044227608610) (lf 1071984266676387944) (lf 88255274414894044227608610) (lf 88255274414894044227608610)) (node (lf 1925325) (lf 8117504231320823922724) (lf 1925325) (lf 1925325)) (lf 2056437) (lf 864777999202385950))) (node (node (node (lf 4764803079) (lf 7896161310237346398232) (lf 4764803079) (lf 4764803079)) (node (lf 1417385) (lf 936838891842437156) (lf 1417385) (lf 1417385)) (lf 14967070931) (lf 141304224653501)) (node (node (lf 10182836931263069306884) (lf 1135012667536048192) (lf 10182836931263069306884) (lf 10182836931263069306884)) (node (lf 105016045559963) (lf 8117288046444081840142) (lf 105016045559963) (lf 105016045559963)) (lf 15906676963) (lf 3195157)) (node (node (lf 990895282853224602) (lf 806232304564568090) (lf 990895282853224602) (lf 990895282853224602)) (node (lf 12953559201) (lf 8781388857392947822624) (lf 12953559201) (lf 12953559201)) (lf 1126030764565946594) (lf 3244397)) (node (node (lf 3154452519) (lf 5903597689503081414664) (lf 3154452519) (lf 3154452519)) (node (lf 14832738445) (lf 990906273405468714) (lf 14832738445) (lf 14832738445)) (lf 8389566565) (lf 109963645575226))) (node (node (node (lf 11342651529) (lf 1117002669220626460) (lf 11342651529) (lf 11342651529)) (node (lf 103916265447589) (lf 891816089708183612) (lf 103916265447589) (lf 103916265447589)) (lf 9298154428528259072156) (lf 141304358756543)) (node (node (lf 2214797321) (lf 98415687041032) (lf 2214797321) (lf 2214797321)) (node (lf 68723570860077) (lf 7674692289463813898254) (lf 68723570860077) (lf 68723570860077)) (lf 131407277777123) (lf 3375401)) (node (node (lf 122606218043535) (lf 990879885126164512) (lf 122606218043535) (lf 122606218043535)) (node (lf 1630279) (lf 9445579730438756728864) (lf 1630279) (lf 1630279)) (lf 1957999) (lf 3473785)) (node (node (lf 10920940896786378440712) (lf 8560027915313891016712) (lf 10920940896786378440712) (lf 10920940896786378440712)) (node (lf 16040714439) (lf 9445723866517553774662) (lf 16040714439) (lf 16040714439)) (lf 974951) (lf 1135032459752079460)))) (node (node (node (node (lf 548883) (lf 6641584554839210524696) (lf 548883) (lf 548883)) (node (lf 33538124898341) (lf 1044913188271620110) (lf 33538124898341) (lf 33538124898341)) (lf 134155184283858) (lf 8523833435)) (node (node (lf 1171597) (lf 1035920280788975656) (lf 1171597) (lf 1171597)) (node (lf 1368215) (lf 1153035863212425296) (lf 1368215) (lf 1368215)) (lf 6376005665) (lf 141304291885304)) (node (node (lf 120409073901723) (lf 12013633578) (lf 120409073901723) (lf 120409073901723)) (node (lf 139100905906333) (lf 8191075029336124031002) (lf 139100905906333) (lf 139100905906333)) (lf 66528037642341) (lf 3408193)) (node (node (lf 1335331) (lf 936852088599216188) (lf 1335331) (lf 1335331)) (node (lf 14027399305) (lf 9445732852826087604256) (lf 14027399305) (lf 14027399305)) (lf 62129856913489) (lf 1026904287253135384))) (node (node (node (lf 2483101701) (lf 810731503327019032) (lf 2483101701) (lf 2483101701)) (node (lf 34637770743823) (lf 846764700271607840) (lf 34637770743823) (lf 34637770743823)) (lf 8120868889) (lf 114852675792889672658419804)) (node (node (lf 188435) (lf 864790092018352180) (lf 188435) (lf 188435)) (node (lf 16711622837) (lf 5903651735997144842254) (lf 16711622837) (lf 16711622837)) (lf 15772442787) (lf 3211529)) (node (node (lf 6241624093) (lf 130851279847475) (lf 6241624093) (lf 6241624093)) (node (lf 12819325087) (lf 8781587012478017601562) (lf 12819325087) (lf 12819325087)) (lf 1117020816129196200) (lf 3211601)) (node (node (lf 88255274414894044227608580) (lf 720652915320291336) (lf 88255274414894044227608580) (lf 88255274414894044227608580)) (node (lf 1695883) (lf 8781587017975575740452) (lf 1695883) (lf 1695883)) (lf 2023651) (lf 837761898996252712))) (node (node (node (lf 11208351879) (lf 1116976278525575192) (lf 11208351879) (lf 11208351879)) (node (lf 434227) (lf 1062939681409040420) (lf 434227) (lf 434227)) (lf 16846119067) (lf 139104664395965)) (node (node (lf 10182981059645553180676) (lf 126457259884646) (lf 10182981059645553180676) (lf 10182981059645553180676)) (node (lf 9224227824150620029082) (lf 8781370833098833657870) (lf 9224227824150620029082) (lf 9224227824150620029082)) (lf 15906709733) (lf 3195163)) (node (node (lf 18144022454287) (lf 738678303241830432) (lf 18144022454287) (lf 18144022454287)) (node (lf 17248559265) (lf 990879885126090784) (lf 17248559265) (lf 17248559265)) (lf 13429788193594314408036) (lf 3309935)) (node (node (lf 11745419427) (lf 6051252706886319079432) (lf 11745419427) (lf 11745419427)) (node (lf 7449747535) (lf 1153049056546455594) (lf 7449747535) (lf 7449747535)) (lf 16980582645) (lf 1026926277485690944))) (node (node (node (lf 1138699) (lf 963880282023968798) (lf 1138699) (lf 1138699)) (node (lf 1098981675520925874) (lf 1044938477039059004) (lf 1098981675520925874) (lf 1098981675520925874)) (lf 8523603999) (lf 9445881521099733975230)) (node (node (lf 828750302635278472) (lf 936847137911209992) (lf 828750302635278472) (lf 828750302635278472)) (node (lf 35738221912093) (lf 7674737325460087685134) (lf 35738221912093) (lf 35738221912093)) (lf 128108608413863) (lf 3195179)) (node (node (lf 8191210140627843104918) (lf 999897534305124384) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 127008023060679) (lf 8560181050895361425440) (lf 127008023060679) (lf 127008023060679)) (lf 110621361578709332567834702) (lf 3391869)) (node (node (lf 11342749833) (lf 8117459179931387346952) (lf 11342749833) (lf 11342749833)) (node (lf 16040714383) (lf 8707854109065387671632) (lf 16040714383) (lf 16040714383)) (lf 2023655) (lf 138547794247792)))) (node (node (node (node (lf 1138821) (lf 900814493674995736) (lf 1138821) (lf 1138821)) (node (lf 12684992677) (lf 720660612170121242) (lf 12684992677) (lf 12684992677)) (lf 122609976631447) (lf 16980599019)) (node (node (lf 1319055) (lf 7084360466799689891884) (lf 1319055) (lf 1319055)) (node (lf 4362543157) (lf 1071977666989375580) (lf 4362543157) (lf 4362543157)) (lf 8657805393) (lf 141304291852480)) (node (node (lf 8043618171440365453450) (lf 108863664783430) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 9298023808194401632412) (lf 9445453626350655242266) (lf 9298023808194401632412) (lf 9298023808194401632412)) (lf 13282196226605860044900) (lf 3162439)) (node (node (lf 1017911383462019235) (lf 1071965570347876403) (lf 1017911383462019235) (lf 1017911383462019235)) (node (lf 876623) (lf 9445795903220870905888) (lf 876623) (lf 876623)) (lf 70926084186193) (lf 864776899690758172))) (node (node (node (lf 1122437) (lf 9297996766251510611992) (lf 1122437) (lf 1122437)) (node (lf 12819226767) (lf 999887087602483232) (lf 12819226767) (lf 12819226767)) (lf 6376104027) (lf 141304224768189)) (node (node (lf 5570256915) (lf 9150548929844295155764) (lf 5570256915) (lf 5570256915)) (node (lf 16711622809) (lf 8559982882616152113166) (lf 16711622809) (lf 16711622809)) (lf 59930162520101) (lf 3326217)) (node (node (lf 103914386186381) (lf 140749501988992) (lf 103914386186381) (lf 103914386186381)) (node (lf 1581121) (lf 9445777885523826507802) (lf 1581121) (lf 1581121)) (lf 7315742763) (lf 3227993)) (node (node (lf 125906229502117) (lf 891789701160681480) (lf 125906229502117) (lf 125906229502117)) (node (lf 1053962173398220938) (lf 8707908128071660404772) (lf 1053962173398220938) (lf 1053962173398220938)) (lf 2056371) (lf 1026915282369413164))) (node (node (node (lf 7305658333200028598407) (lf 900812294920142876) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 1482931) (lf 108861046964266) (lf 1482931) (lf 1482931)) (lf 8389369885) (lf 9335178535360133824700)) (node (node (lf 10671562903) (lf 139651399532656) (lf 10671562903) (lf 10671562903)) (node (lf 35738222026805) (lf 8560027918612425900046) (lf 35738222026805) (lf 35738222026805)) (lf 15638241445) (lf 3359007)) (node (node (lf 86441664369572614550798358) (lf 98417028448288) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (node (lf 14295867593) (lf 1071944679626719264) (lf 14295867593) (lf 14295867593)) (lf 139104127639781) (lf 3457393)) (node (node (lf 15503515783) (lf 7674566185375712411656) (lf 15503515783) (lf 15503515783)) (node (lf 5302181903) (lf 8560226102284798001212) (lf 5302181903) (lf 5302181903)) (lf 16980549861) (lf 125357748478052))) (node (node (node (lf 1155211) (lf 900814494748737576) (lf 1155211) (lf 1155211)) (node (lf 93696104730989123072213014) (lf 936857583540109382) (lf 93696104730989123072213014) (lf 93696104730989123072213014)) (lf 140202699579551) (lf 70927023743041)) (node (node (lf 828750302635278472) (lf 1152996279988445192) (lf 828750302635278472) (lf 828750302635278472)) (node (lf 68723570810925) (lf 8560226076996030562318) (lf 68723570810925) (lf 68723570810925)) (lf 9076870068535266394310) (lf 3326251)) (node (node (lf 1318945) (lf 1112516662047604768) (lf 1318945) (lf 1318945)) (node (lf 1035945575865450695) (lf 8117504229121800667168) (lf 1035945575865450695) (lf 1035945575865450695)) (lf 131407411994799) (lf 3408255)) (node (node (lf 12416524425) (lf 8560226073697495678984) (lf 12416524425) (lf 12416524425)) (node (lf 114912791199944) (lf 9445732879214366670928) (lf 114912791199944) (lf 114912791199944)) (lf 8658034793) (lf 6420169582758764707864)))) (node (node (node (node (lf 1204359) (lf 9150359763266782461976) (lf 1204359) (lf 1204359)) (node (lf 15906349229) (lf 936833394284298266) (lf 15906349229) (lf 15906349229)) (lf 1108003719927611542) (lf 17114816731)) (node (node (lf 14026907785) (lf 9297996777246626889772) (lf 14026907785) (lf 14026907785)) (node (lf 4362543129) (lf 1071978766501003358) (lf 4362543129) (lf 4362543129)) (lf 663585) (lf 3227907)) (node (node (lf 33537319477275) (lf 114358605504592) (lf 33537319477275) (lf 33537319477275)) (node (lf 4362592287) (lf 936833390257455130) (lf 4362592287) (lf 4362592287)) (lf 128108608659625) (lf 3342663)) (node (node (lf 55528357437477) (lf 1112516665268830288) (lf 55528357437477) (lf 55528357437477)) (node (lf 876635) (lf 7674737337554715590692) (lf 876635) (lf 876635)) (lf 974965) (lf 1026906486276390940))) (node (node (node (lf 1105927) (lf 1035937875659374616) (lf 1105927) (lf 1105927)) (node (lf 12953444525) (lf 1153009474933358624) (lf 12953444525) (lf 12953444525)) (lf 14967087323) (lf 141304224719085)) (node (node (lf 945853788618670227) (lf 1144024268998164538) (lf 945853788618670227) (lf 945853788618670227)) (node (lf 33539064422427) (lf 720654008523685902) (lf 33539064422427) (lf 33539064422427)) (lf 13134604257418583777378) (lf 3260687)) (node (node (lf 121508719763613) (lf 1112477078420455438) (lf 121508719763613) (lf 121508719763613)) (node (lf 11806492703664705601568) (lf 8117306070738196004896) (lf 11806492703664705601568) (lf 11806492703664705601568)) (lf 15906726115) (lf 3424613)) (node (node (lf 8412490009117514285188) (lf 1044912088491556872) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 1810637) (lf 936852081955274794) (lf 1810637) (lf 1810637)) (lf 9224480056518695862450) (lf 837768496066019380))) (node (node (node (lf 1188972292462395396) (lf 6862999529118679597084) (lf 1188972292462395396) (lf 1188972292462395396)) (node (lf 1482805) (lf 127552744914986) (lf 1482805) (lf 1482805)) (lf 1135028616763703500) (lf 141304358985967)) (node (node (lf 14429708439) (lf 1035953266137808996) (lf 14429708439) (lf 14429708439)) (node (lf 33539064504365) (lf 990869989521440782) (lf 33539064504365) (lf 33539064504365)) (lf 9003074085041039229092) (lf 3195173)) (node (node (lf 122606352326807) (lf 891800695136108576) (lf 122606352326807) (lf 122606352326807)) (node (lf 125358554317000) (lf 8191201133424225517600) (lf 125358554317000) (lf 125358554317000)) (lf 1067481769849749676) (lf 3252619)) (node (node (lf 57728185999397) (lf 8707583853505326350344) (lf 57728185999397) (lf 57728185999397)) (node (lf 14027448519) (lf 8191291226307494019142) (lf 14027448519) (lf 14027448519)) (lf 16443547829) (lf 1026938372113596502))) (node (node (node (lf 7527046286980775231620) (lf 1117002670025932840) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 1515671) (lf 1062958373106712646) (lf 1515671) (lf 1515671)) (lf 9371950412022486253726) (lf 70926889525313)) (node (node (lf 50031738740763) (lf 135800021942298) (lf 50031738740763) (lf 50031738740763)) (node (lf 139100906021045) (lf 8560280120191559106574) (lf 139100906021045) (lf 139100906021045)) (lf 9076870067985174806694) (lf 3359031)) (node (node (lf 4362346527) (lf 1071955128343183392) (lf 4362346527) (lf 4362346527)) (node (lf 1035945575865442438) (lf 8781587015776552484896) (lf 1035945575865442438) (lf 1035945575865442438)) (lf 1144045712696983726) (lf 702645114081869848)) (node (node (lf 32438747504683) (lf 720654015100354574) (lf 32438747504683) (lf 32438747504683)) (lf 14698602707) (lf 136905641238713) (lf 7822122132363240767512))))))
set_option maxRecDepth 524288 in
private def p22266 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x221e2f58886839b17bc0e6411580f60452088c07b0221045e03d8116823301ec08c466d80f22392046c07901190b4e12c82d285a3096416846078bda19b2089c07b022501fe03b807e8c0717ac30345cd8bd6180a05fc25d017d09be12b826e89f717bc27d45118bde144227fc5ef09fd13de2f784f6834717340d147ad8bde2ffa27cc5ef09f113f62f784fc832f096c0cb41f98be207e220dc5f1083510762f8841c884317c421045d1863e1eb2293c5270ba1334601e83bf081a333e26e8364999b0f9c1db4cbd888632f23a7c41307420dac391876d0e311cee39d874e9997130c26985be99930efc1c9836282c30fb421f8160833701840cd80c6998f0fbc11d8580998b0fac5ed451789c6145a661c3eb087e11ea1ccc02d07313306075873500ba1ade38586b6982b1274534439981d601721cbc5d70ca50e560238caa838b09dc2d18c150e0106f61cc8395072d006e0e2801b037932fe0738806997b11042df4c9d993a28ca65dc6b300b932e637a86d499071a5464186968d9f1db436745fd8bfa1a6265bc3b906c129ae5178a1b024229aa65ac02d195532ce01e8362980309646004cb1887e118230fc61f0cdd32be3168552859f096419782ce995b1abc655c0ed00b932a6654811f025a2882654ca35024e285a653c3fb1915329615f8b548d9b1b34064876b0d89328e1fd85be8eb71d6c2d14ca1939a0afc4f44c9f804206fa64ec11f143d1d163a2876d0e5d32561df8c9499371abc363c76d0d8d32661dc838d07ed325664a845e992f10342058c8a992b10342058c8c988f17c4623441f88f217c406f841e8d931d7c3644c9381d6018e0168062859b09641664c91830a1b343b586d8991f10fc2324c8d99160eda622c5f11889322e2a285430b7d0e5e1cb82bf0de61b4c0834c898162031a643c66b08f9321633185829907173c32b4c7b8c360b32384c76d0e110e5e1cc839718f53206376874298970e641ca8c4a98ff197c2c14c7d8be2107a63dc2bf040d31e621f847c98ef10fc6364c75878600ec26b836298e717c42f6847e98e317c42f6847898df13ac2c045ff8bfe16fa3a6c25f03811b4e3a686d298db198c23e4c6b8c6e190c2df4c6980960e141bd4c67908a10c446c4c6584ba096c0144c638922127c5c04bf989222a425fbc4eb07060dea0b0c16108f52fce6318bf3090e12445fc4bf398c62fcc2408bf698c7122424e849317d531860118019079201fa3a4c73b0e91317e1e1807e98bb0eb41d8847a98b7037420e466f8bda19ba339c60b0bca19cc2b6865a8fe3095c156826e8fdb01ec165c25905951f4e09f840e8cf719ec3e987f10cfe1fb262cc05d0d731ae43b586ac8e571cac1d042cb865e0b2a302c5eb0c091ac63af86b098af1db43a24c178bd6305a3c5c0d718a603ca3c0c2b7182d05f60be87810f1505f60c1817c909b009400b801d075e036c4264c5581ae03ca162c2510589314e03d807918a309fc13d816a8f5b0c6c19087a50eb21eb2627c0d702d609ec07947738eea1dca626c43b02aa0412625c0b10209312638b8742988f037c622c3fb083d1fbe38d875f0d791bee3b286fa8e0b1dd4382478182fe1e023eac07b00f201dc51b8a1702aa27fa3e8c07b05fe30ea3d9c4c10b7d0cce1998580833f067c3f686850fa1067e340819e8eb30cc4622467d80f601dc3d9807b00ee04740958a20860f095c18382a90bb609ba33dc7590cfa19ec3e847598fde1a0c3ea46eb8eb21baa622c07b04b218841694c438e221d8e3b287629883175c32a417d82fa1e9a139c25704e50c9e03d8259064d05c612b82a904dd05b60b6828b02e11ece3d987cd824a285a0bac33502e91c5615f87cc8d531aa438a47b380ee28d2193c327059505d603d807901be05d237fc4a509f51aae35586ff04ed1ba63b286e88eaf1d643ab419f8d0e1f4a0bac47702e906763d9819f033a1f023d9c7b703421eca136c25704d909c612b827085870944161481f8c2a19b2159c2b3187d206640f842b103130fe06d80f48d971d343654c3d888a044a135c25704d530ee12c861b05a130e62f880db07f6107261bc839105e0bac40145d18bd617444434c3584b20b2a619c5d90cad30c618e8c0f868209dc607870c910b17ac4424c2f8bde074425684f881f3169c2da840e81e303e413f80f08e830d2c1a282928d4b1a943a0460985621822449c03b112530b62f582b50c1107360e684fc910f0ad4303484d81ae035423d83b30051212e423884b08462132442c2b70c0d220e441888708462212441c4250856220a423c4250856211a615c5d10c05081603a82048ddb1dac3764c298bae16fa613c02f03c2017a37ac6a50de930961de802507c6308e29e83b68dc71cec3714c21888e16fa60fc53d0abd1bbe3b686ee983b0214602cc050ddd306e22583b69833011c02f4c178b9e1812042c071010930563b8875a98271b7438bc76b0e2d304636f876d0d5d303e3ba86fe981b01240424c0b8ed61ae2604c76b0d99301e3678c058eda1aea370c75f0dc1172625c855088ab11542e4863298070fac2c24c018662188416748e587de0232449c3c306c5224618f817f068114460ea84fe8a07140c47285111121140e281850711252ffe0e684f883470a5c12781a305d209920fcc0db083907ae0fc81eb05252ff614b82d70675) (ReplayFast.packedGroup 6 0x2f5c1f3838309d6224c1b083770b02134c65340fd808201c4534803b0336046c61e820d1aa22d6c1a983d7072a1abc35686ef0d3a302c10480ad18da0aec07e814d1a7d36560f08d949b2f0e4c4494d95805e12e46aa8d93982206a26c8c02f19c5363e25285be9b1b11242238b229b1701241eb80828e471c6c3914d898d86357a0dbc1b704d9361e29b87209a930e446a44c8d87ce32326abc1171aae044a14dc29b0bf5360e1188c0c8c4318840644cc588ca11842ec86170b7d1886003805c840b02c410243318c420cc4303419b833635445ad849517a532ee227844d16452f563658cba9647131c26c85be93d7011c0168cd51a0e32aa400c411089611ea3faccdf180a30320cdca69013a35445ad8a690786066c0748cc500ee03c45918139088a0edc0478a6900760f0c03f89eb1aa22d6c4c7899115ce122c11082190482091c5ea8bd9173a2efc3fb87f519e208c40f0880117b62f5c25384eb0a8a0e0c2698377082a16fa625c04118952c8e59189eb1aa22d6c6bf8ae7011e29a26bfc02d008232ac35786ad0d9e302c625419b9b06066a67cc42306d5066e5e889eb008e00b41a98cc514d200ec1e180771aa22d6c0cd8b230272111403f83b7011e083410c853315ce2e745df807103220e5435786ef0d3a082405682bb022d066e5e889eb14d2066c0478ae6833702c40238d5116b6039c016835307ae053c67c8d7f01062e7435d86bd0d8e1ac40cd4cc59aa22d6c66283e509162f526c2c09d13d5360626b81c0998b29a46c08b23027200ec1e1807f1aa22d6c04e808f048227ac5738bbf01ce03c424587f717aa08c46624d8197a236044f58d83813a29a267cc07306a601240a7869d19f1004e36980129b03011c6a88b5b005a0e540588d5116b61abc35686cf181608146258bd507da2b9a6bfcd5116b6039c01680b100e629a401d8219011e2b9c0a780830d761af4363869d0d62031c0c7805b04be07640dd44ad83a212b40cb4d7d81be10826bdc5d709bd35e619682cc9aef059c0b482928803100463e4ce3872a011c1e9841319c535d61db81170c460b326b9c43f08bd105e20b8404840b054421d8104809f14e4102404d809a013c1494d218782348266ac3d519a935c610d801a9adf351c1db4d6d8232211c23f46bf8872053c35f81049ad7322c6774d69980a021a6b3c081015535963568c0b1abd358e01a81ef00d9358602a82929abf0f6c6af4c4b829e312c0414d5f82a6020a6aec3c51ab714f4677c07b19dd356623381171aaf0cbc39e4d2189b634826aac1e11831354e0768c7e8eeb0f9c3ba4d51814229a26a7c3c9044a00e403f4d4d8a7a33326a5c6c90da134ce2ea8d329a930f042678c5a86d3104c1ea84e306d1351e2a08d458a7e16fa6a1c5e104d935062ef82729a7f04445914d3d86da08ac27085809a77104c1b54cdf8a72064466f4d39997a16fc2a083b69a6f0f041db4d2f878234ba69ac53d18dd34ce15786049a63009c0df4d2f89b632ca696c2af04dd34ae1b687ef181934a622685be9a4f0f142ad8d258c9632f41db4d23865a1cf2690c53d0436157a68fc3c51a3b19142ad4d1b855617841374d19807a136c1b247b3899a1eca68bc4a509f1345634486549a270f741188bfc9a230e8c1d6855e9a1f0fec20e4d0d8bc21fc2685c4d10abd34261e084d90ac617641b24d078e2e1ab2682c3c1099e157a681c66308f134063a486a299ff02c40928104859f18941674cfd9816020a35fc6d30d7e020a67dc0b1020933e635d808299ef18a42aa4cf583220812679c4eb06ed33c625984b911260e0c5eb4cef87d6306a676c69b0d5a017a675c4b306c533a62ee84de99cf012c0144ce587621d7a353c53703221a9c3954ce38d5a1c5c1b54ce1876215f2262c1950989337e118820489bb132c26e85be99bb112c3af4cdb8cc61a5266cc43919af02c40844cd589c60db2669c36d0ae2321e39d871c98ff010402e4c7b88261dc2637c3e718dd31b60208082989b0f9c1bc44c5898a139c2584bfd808202125fbc3e900a20232423c62106620b323bac4eb06f51dc6024836a8edf302c042476d877e316a3b5c3cb07e51d962a28c7e8ebf0fac636475d87d6321a3adc073189919762188846840701d4101420980ea0822105c0750415081e03a82068bf7178c2fd45e58bca197232dc5e50cb5042e039810a820701cc081410980e60422083c073020d0da61a9836886db0d4c1b6410580e60412043c071010d09961278264811301c4044408380e2020a1b5c35306d51cfe18d8bfc8e7b096463d473987ce2fda39bc3eb18ed09de3b282768e171d9439f46a78e161a9a37bc70b0ded1b9638586e48d871c2c36147218eda1c8234ec76d0d391b7e3b686de887b1cf421e47298ee21d6a393c7710edd1c1e3b887068daf1dd436b469f8ebe1a7a392c75f0e6d1c6e3af871a8e031dac380469b8ed61a6a2d1c75d0b4510f639c843c87431c9c1d047238e4a0e82390c72307411c0e39483a08e031c841d042778e0609da350c70104ed004e35080128d3b1a7400946a78d4e004a351c6a300251a7e34f80128d371a6c0094c5f80f601e40b64c0d87ae01c46064c5b806e0d8a3c0c5eb0f0130f603b8c5e8ce70c943394c2b8802316a40fc5ed103d1bfe2f786fe97ff01ec61e48e58bd630aa304c5eb0c11)) (q (ReplayFast.packedGroup 6 0x396615786029caf051422986329cab0abc2ea826c8e070f5c3814e5384ee1be411941718bc205c2728c6470ac11d163a285529c9f1dcc3734e4d865a30d2725c1870ebd392632885609c8f029407a437181c20dc462242678ba622120f9c03504ce07cc0dd42238282088a722c13900fd193e32785be808b10fc1f0847c8087010c0224e4380a200a26d0cda10d7923461ed88d0844700e41114e41991636f2111c22300fd0e76023839d0ed538fe156826a8ae715cc04247098092335217cc0b10d8e1b3c38480c7020605ec17c4cfd99fa0172461c041196919e633c88c2993f005464f45738d821cec2b94e3d804230bc1bd4d55805e35523a8c3d506d91bde2b886f70ea138ee1ef838900960dea71cc4a509ed38de0308d079936031a60ccd0700c11b561e8804107e60e765ec805e8737011c60c8d0719a9003e1cd800f073a38cc15f86d51c6b1bd41044e33857e049c0844159817205640894e31855609aa717c23118b136ae1d28daa9c5b054c44e477187ae1dc2659c3b9196538ae1e783f29c5314f41e28dbd0c3e0eda69ec4d10792089460f47038092302c38b8d3d010909a60df801b032a09a42df43a180e614dc10982bf07421c0c36986f5021200346ed4d8998f601246c4871e9c4f1d142a84ddf8722316a3b8c717181601243b880830822377a1b6c04706d9389626384d91c4732f422f4e2189a2157270fc3b907020d8270ec44b082a386e05e84049c3317642074e178c8e15725ebc43f17ad35861c18cb280a7014c6b04e1587860d82230c13908c1384e0b281189143228432585d90bae12742508e13077e383451d4e13814202a45454e1181fa028c5384e0f887e0f9423c4e0d80760d92022c0450d55382e02083989c13098c3fc4cf387ce33ca703c6ed040538161df83649143192c32085d90bae2282701c3bf1c0300dc1b24dff882226461eb877091a3055463648a1877e0d9401d8aaa912f0efc1af487f878e050403f45e398fa264420e42a78bc60a9c068827690bb137417ac03d06c90b9617782f505ca22a242dc85b05c2216416b885c85c3216c16d82e1112d21ee468887f0a1221ea44ec04119fa017a42dc85b112a0bac44e489f91fa249c0aa88f88bfb19042fe48839106228444d82d7113d220e441889d05c6225a441c2dd05da225206cc1e11105035606c80d5005137f61e8808498b30f440208c59010937ee39683f28983130465e4df9808201244db4df7816227f26fac0491b8937ce2f082709be318cc39387769863071c618481b87a20fca2a5c821103a152c40d429b8b8a0a6a468c5150a1623426f7c3b1075637b62f785ed0af937ae020805e9bd3014c1bd4de7808237126f2c5210c051d6e603875a9097212c32e88dd884e10b446e4de387c60fda6f0c535079e1c026efc14d08f5361e03a8d8688d301241b6446388c60e942344d7f823a35fa6eec13517fd33fe21c8cfe9bb714dc1044dd9808e0daa625c0e7023a02c406486c51816302462545658a52221a2aec55d074e15926ebc44b0229073e0148c65039e0a4a30cc6170c320eda6eac2b701ed196e192865a9ba7005401081c287170e2c02587749ba30efc1db4dcf8d2e1a542e788869b9b1844162460b8c16196a6e5c3b918b5372618687f09b8f176c3f84dc587a20fcc39a80849b8714f42b04dc18c2a19ba6dfc3bd07ed1cae038815508761cac0414dbd887e0fac1db4bd1807a2f426ddc3cf0b1e0fca601c663180536e60238db799aa163c6d945198a3236d6352871c9b672e743b54db1843201fa6d7c62908bd36b611880849ab335640894b5b887e2d6a6d5c3b10abd36a609a8461888a11826d3c3b108c1310e2fd8c430675369601d8221099e3692572c49f01f9108e07e849f08462b9405089d29b4b01fc1b2845d0ac9368e15d8d85888a045a572c42315ca02845ac4ae5884603f45728393008e33046c24da18d620e626cfc04707313616023876b014200b40758491090e127402e8b5d16be2d9c356843f0e2e0dac2088d0316ca16345b182211b09340e1f58d0299fb33f43564d9d8bd614aa6a2c5650abe185c6a24423884626d26cdc4cf183d108e533839301fa2b942114d998b72151a60ac03d09ae0d92211ca550846011c0168a2f012e03ac502805d0d5a302c38b808501060dac118814d08da30545398a6d19ba29d26c2c4cf0c8a1592211ca5500ea011c1a9802d143602c4075805d0d5e1ab4363869d0e2e063c0c8836b1486108c01e84d703e21d363a680cc9ae3117c6a8c5410a7e103469fc40b0b7d33c60c8869c998300b46604cc981d6032239ac6c30e6932b605884390d4d1d2e108874a994f053c041474b8b2a14dc25c8551177e1b96372874a97b716540178d550ed62f6635b873497af191422f4bd389b635c25e8c4db19912b961e88ae4977f06440d44b9d8e361cc25adc3ed08f52b9e21c872095cb0f2c5ac809715c912a625484a500520df41bd83e5185529a61f28c3893230f941bd419b889605ca07eca691b0a35445ad819b14d203f41e3812b17a5263e29e85828e571b0c39541b78bbe06da07ecd5116b629a40cd811b011e2b9c020803b187a08645ce802f195a29a401d819b023630f41108bd904322e740478ae7177e14dc0c8802f01fa2f446788241041a263c4c886df0dde06a466f81e117b6) (q (ReplayFast.packedGroup 6 0x19dc06287e883070c7403c833b17862bb438982310eae166a061c06b0fce09243e782410f7a0c743f182470f62010c185830f0f821e7c0c187e50f02030c3c74183853a14542e286831885031602183b5075e173c60b85cd04f6207c2c085210fad01ae12487cf04821ef418e82470f62071c14e87e300860ed41d480770c5219fc2ad806b06761c44386870f0ec61dcc39388870ce61f943f48d330eb21f0473487c9049e172c114860d062a395c052818b030e1e3c3d580d104ee30c447b406b876a0ea4314855b04921f3c12387b1053a1f8c12087bd00860b5416e82ed0f921f043ac8d330fd21f943398e4f0e0d010e03b8671067a010c3e487590fd201ac73387e7048e092412087b10f9e1ef43f18691053a071c19086730ef21dec37486a90c220b541148e8b033214040f2406b80861f2403583270f9e1edc72687bd00f630ec3f382f10fda17443ac87e90ce203143e0829706761f8c38687730ce5031602187c900f601ac16885a7186a09ec3db8025002e03140df826c80d71edc02187c90eb21fa4338807905aa0d243e7832100d61f443f380c50f620a7419d870d0ee6182c2b38183065a1f8c11e856903aa1f820c1c06b06921edc12680c580861f243e887e70eb21fa419e83b500ee0ebc12187e30b061ef42a6856d155101ae02187c90eb21fa41a487cf06420b54338807b0f820a5c19d870d0ee601ac12187e30f7a19cc3f3861b06061924169879f051609ec061867d1c8e1e3a035c7cf0eb21fa419086710f820a5c19d87110df601ec3d8819d04ca172c3f3861b05a60cb4126404380861f3c1a4833d00861f3c03582490f6e009400b824b048a06fc3f187bd055207fc5e0406b80861f3c12480430f9e0d2473f82450f79010e03580430f6e0b6419b82bb00f601dc0c181e70f5603140c5879f062203ec50d40c585760cdc02187b705b201ac0c181e70f1e06343e080c50fba08040ce87b108621f943eb85d30ac908060128017038601dc52183130c861f4c21383fb0fbd079e3e08189030e1e3c061879e830701ac021833d03ce05fc0c187ab0f161e3a0f3c7b71cf63a0a035c0430f6e0b6418d8337057619c403d807903ce01ac3d8829d06761c3438787050ee61c9c10087ab04e2317c2358e610fd205d419a87df02d6109c426878e84e3095c1da80250312061c3c78431085a109c3f287d70fba1f7c2f582af0baa39546f283fb062e12c4635420185b20c6c19b8271052a1e7c0c582010f1e395421887e4852b053408d80fb031a373416282ad0fd218346f987e70fba1a2473b427182fe0b6403d80771cfa08043cf80fb142d080616c83370ce20c343f3860d08aa1f742f08271055e1a620f3c043002e00940df806b8fae01ac73785290fc9010e3f1833d00ee0a7c23783410e221ba40218229033239a412382410f621ef414e81c70e0e07943f285011cbd010e19e829f08de0d04386870506361c443b186e90eee1f9c30682c3058a1c3c393833704a20aec338807b00ee091c12087b10f7a0a740e38201110e1f9422a87dd0ba6010c2808e590f820c542e586310c6630c42ca8453028a02a405288f10529010e374820d0efa01bc0f281e7005e30c42cf85cb04ee010c0d680b50dc61a8a618c07b00ee18cc22984570f3e05140c580eb0f1d221e2e085150bf51dde33886890fca0a84383830b0f820a6c28a82470f611c1e03b82290332091c12087b10f7a145432dc1c703c911be16a82dd05ae1f9c3e086891b8e221c3f24341863619c4308429f863619c43f4846f0ef61aa414f83410f3e0b6c308c24706760a743d84341866e0cf403b8695061e08a47468e6908ba371c3ee842d0f1d0a7e33887e908de1dec35487770e0e0cdc14f879f0d2a0c3c1a0429f82ee0c6c16d829e867b19c41da83a900f61f8c2ad855f0c8e30ec32287c918621f9415886890f9e1fa418d8e8d02ee0d043cf82db08de1ddc3bd87070d520a7e6e6833d01f60a7c3d581890f1d11be32d82410f790d060bb807b18761f24308831b0316061c3c787ab053e11bc2f2877b0d520d02618c07b076a0ea42ad864718761f243228c310f9e3a34747879f0316221a747ce8d00f601dc16d8a1b01f61eac0c488869d1b01ec03b81490f3e0b6c5354c31876a0ea4124855e910f10c43c7429584a20aec3e781770c0639644438885052a0c543d8878f030e30c406887aa9d1701ec61a82d104f6169c30142a985521a362ed826c85631a341588c169d130b5c3e085db05ae09cc3e04e878f1e10bc3ee4e8598a63a02741c077004a005c0e18a2a9d03035c07b4e7f8f8201dc3db81ff05be29525e0c7e70a9a0b9c5e04e7d80ee28ba72bc7c905aa1f0403d80770fce0c542e5860d1cad39ee03b8a2d1cf3084451d4d018a6e064468085509cef10ac3f24e65827e399273ac5cf0b99196e2b686770c22196a739c07b00ee26b44d982bf1369393603d8e4c9ce30cb41694e6f80d61f942ea888680d7109421887df0f1e01ac1594e6d865a160a735c025002e34cc61681c09cd3009400b81c3048e0702733c07b060230ea3dac2410f6932b60188cac82131bb4604820704060e7c00681089ad30f746b48cde8ae70f742b94e658c921192731c28f0479398630885e49cbf175472c47c382ee317c0be417b8f861e1c0bd87a49cbb117472dc0f91865) (ReplayFast.packedGroup 6 0xe2602583890751074e0e781d305253246322877c847b09f411e41fd8d5e07f434e4a6b87c229aa11ec27b0479322610f855d0c9a351239ec79f059a1cf42a0855a98f7087c70b4c6b89fe14aa62fc3db15d9312e0a98d8a910f13844434207980a081a11ac23518950d2e1a5824c98b7095c12d81ba989708e41494c45981a15ac2344c43817a16fa61ec1e1177d30c63008d76985b0d241264bfd9b422ff2615c7171bb12fee22883b697ab13ac6798de90afa0ccc20e85b50cdd2f0e2ef87f09783012c1be405380a610641bf4bbd8b2a206a5b3c5350b12153a576c04119f929d62f6826494d710fc3b84a1b86de212a4d4c5eb0bda1a5a297c3e709d614bc6f4866503d5269629a858d0aa51dd629a858d0aa1135626a85db003514be1f384eb0eea14bc6f480550c020a4c332c2390cca09924d1c2290499265e1dd8de2931b01441bc4989888a04ec23249458cce1a5a497c3bb1ae51d36006818f0e99042615f81088f7b04d43de44638286118a380c62f0e4e1a8221ec445023102ce05980b108790f6638b8522824b0f6438040c981d60494064475d887e1d7247bc6490d3123d608f80e704c63222309c1510c2523c60a88c910409184e08f81848b47184c21ec43d0b45221e11582648c831904720484d8c460b4240fc4f506fd1d8e08f82bf0ec51fb60c887e984c60692313c6690c4d1f9e33186968fcb095c12d81c08fc706cc155830904d51f8639b8aaa8fbf14dc1088cf4874310e409383a08f570fa43d547dd823a33ea3ebc537177e1b942aa47d3878e39123e8c0b902311f3e39b8a828f930f1c3e0c139088a119a3dec44502291c0603987008f6f33141db459b878e166a3d8c0191a611446288838709f11eb61d283b10ac11eae2f785f100a20dfa3cfc21f0f1f19442ae478b8bde0dfa2e1c21f0b85013e0c8804e8f030f1469c477d878a156c1d8845e8ef70fb411d87798a7a32123bbc9cd040a27d2380c43b0e011dce0238cd48ec710ec0a881068eaf097412c81168e570fb40b2824101191c4e2278d288e1f0e941d8856284df374c2ed826e84db177c13647078be2037c14947058bde367237ec34103491ba634d86ac8db70f1432885af827e323a254c5af09511afe1ed872a8243048435f4691846235a2343c3d71b110b961ed8e2c85c30b941704683887238ca340c30d1cb900464728e6a801f0044007467f87ae31ea32ec02d18950396072865c8cfb0f246d246778436342a234c3d708d119ce1f08dbe8c87036c6ea463382ba3372182c12519b1088e1e3822282e30c140b8463180763852308c3c31c19182e1568df28c13176c6e445fb81b63112262c543098917462f88c2a84a309444a245cb8a7208222e2cc070215170e1e28e488b3f09bc00d459b888a33322c2c645078a11922bfc6510a410cce199857c8a3f129428f87ac8af703ac06345798d961acc1cc425184a224ba2b6c59507e50c3e36486da80b71ab402d425184a200b4187425184a20104187425184a20c3e04e88f484a3094408d80a112fa039c5ea830e84a309442b4c03b18790c3e12a824f04a7039c063425180e209541288253049e08342b488f5008215b44d1892f043208844c489a9131a00bc6ed830f0de22694370869f035a0d4c25989970706224a2b6c0a3125d15a604e892e8acb0e1462d454d871e372a294c4431645148e1e5836c8a43111409d846688df0574225813302251186115808888ab0adc30243a987be0de21a0c6e10de10cf60208d5e865b0104193cd651955081608e8204858b08942b1429f94ea0a7c1628ae4864300bc18743178ba6173218ac3cf0b1a0fca189c38d09ae32ca187c1e10e950c0e02381e6859f0e346df42c5814629d2161c3c11a310ad601b838506c10ac60f0802f0da90aa61e38460821f043c16742a59822069214fc0a116cd0a661fd841a852f14d42c48550852b16543b542718602348a132c585075a15fa100c3c900fd079e1e98d3a838f036c079419d8af215ec1db4187961205545af41838c1a18ca062c07b00ee030e6548a6a80d7170c28982a50bf5010e1da83a900ee009400b83af008601ac3db80c30fca060c3d8824b04861f3c3f1855f0f7a1a0c0c381ff033a1f24062875903861fa42c187d10ada1f9c2a68bfa830f030c3f281830f62092c3e787e30d06010c03b8a64830701ac3db8043076a0ea403b8183030e157c532819d84222aaa0c3c18300d6005c01281d9037e010c06241838fc6030c34087e4818701ac0218025002e34cc0e187e301861f9c1588c170f9e0ad43d8819d0d0e031603b8a5281870ea41da806b0abe1f8c3db8043075e153406180c50f62092c12185230f9e1ef43f085810cfe15ac5fd40c58186140403587b70fc615340218d330f82172c17b83a9076a157c012801703860a640ce8265177a1bf433f86eb0f9e079412281c70f79030e03587b70fc615341d483b50abe009400b80431a66070c61686090f621f3c0ce867f177901ae02182490f9e01ac3f38e670f92030c16a82d705b63a243e0879f043634cc2ed8dc91cba3a1c3f240c384921f3c12087bd063a091c3d8829d0fc6010c06180c50fca1454341833b03061c442a486e90e0d0316061806b0fce09243e782470f620a743f182410f7a010c03b8025002e173c69985cd0382140411485490306)))) (q (q (ReplayFast.packedGroup 6 0x8c44bf8d210a7a0f9c637895103f616044ba81e106e621e40ff887681ef0fac3bc403f80ee00ec63280f70e8e1ac404e803f073223aa07bc0770076319401f893b07a20a141418287092225a407b8569013a04e4475805702d6251c075802d15da18bc0aa849d12fe25bc4c183e718ed03de106821d0432255c4a88537106615442ca8975013a25444ac8077007631941428279050e095c475805701ee0e0c41cc26301d620a2419c077007631941428287096612e4449897507220e0c02b482f84b6095c6c0482d87e202aa413c1ef19e9200e24f8802901707846494803811e240a380c3c107061c023ffc3c51a991e4e11d83ef0a7a1602366c25b04ba339a365c1390b15199e09d858a8cc3089c1004121816204822c5c4450ead157603e87fa861b087c0f884d11c420c3400d44bf878a3514325855c86af085c3288e2086a3093413e828906a10a4e0f08062800b00140058de083db12cc67b845e83d301441f487ab03d207b46bb858a82ff1a6434a86010cce0a4a0a5c383099903e624f80951372016c53b802d01ce12fc2a48567012a01e43d583e900a205fc48e8a89150a1624095866101e210243658bf70b1609044018811108221240a2814b03c20d641ad835701f2112c52383b71b3209a2365c14d02ca287c05886cd19fd19865428349890a2a1a0bfc0e7097e0254544858901e21b2c0bf8165143e047425f80950ace15240738a890b1203c436583e900f210fc6e8817f069201441f4837f095610fc69c847882ff2fdc122817e86930fa403c843f1ba20254078816508ee1ffc1a484a1151d0d261a486490d2913be25584f8897f016c53b83e900a201e41c1898d097e0e0c1bd84e909de247449083bf09162a1c20c841509422a3c3a085fd0b7e1864330417f907205fc40544cd89ae1e4a260c4cd098107360e68e39185e06fa402c7051a8d1c2e43e871c80b7023c02d46b38eea1d243998dba86e31cbc18a41cf8426269208bc19100ea35a202dc0950e1628cc4dc805b13d62a2202dc70b00b6073c0f8891d1466248401e84d71c0a102c1b8811b0252047407e8a1f042e09a416484450f62045a1b8c793007a3814203809501e226e451980e700f21acc10b86cb07da10fc6e887ff02ca1cac00f83711ad91ffe07e8a59143e050c15f884d0ff51b2e2458a86839f1c2c542856706ce016c48e8921039e2a2c26b8a33025607c404a89b901ce03c420486cb042e03f40a5862d0ffe396c40246cb881204ac359c02d01ce006c12f80cf0d961acc1ca47f982ca02323c9c03d077e0d8a3aac21b09b61572385c49f00b602544d7870b1b7228e23a9c7310ed5153e1df8cd1007a381425984cb0a9e32f46d7470b812a26bc023890712060d9c2b381cf0c5e28ea0e7c4d7007a07c404a821b05862f4c7108d05037e327c3d885e1060e03c429f8d470326093427f83fb0116073a327c3931a5d073e29580e3055e073a2b5c34911ed02be1e2864e80b7016c523849f1455016e69d80af00b514a62208528815f00bc24f80af01d6306451c870b147628b41078a2f0f1e0af62488a34815f0254078802f01d6306451c870b1476133c057821f18f620742c88a3e815f00bc0758c1914720d9c2b38a2f1b3a098c057814b146a04bc3fc40af81d600bc60c8a391476098c4178591147e133c4168813145a064403a83c112022414023835308a61914419855b0b8e14fc2b587190dbe1bbc34e81a50b9602bc0ed81dd057915ae4178591147e241c48180470a46079c2b58a37104608fc2fe86608e17011c317c39917b20c522d0c6450ab916760c88b4c80b7016c519458b8486023202dc05b097f1254542405b9a7600bc0768c19012a03c41b3856700b62a24267878f1b4a336407e8263102620bc41684bf151e0ce41248826897f152422986710c8a167441987550ea6171c3858727097e1684317405b81da0254078802f1516371c02d811b023a287c2c58ce3150d162e01781651bae0e5452c82bb0d5e084437785ca80b70efc023835300b6162c547864909162a1c647813b143e02c452c819100ea00bc02383d506a61a7434f87190de20db42b587de8cc332f41df845f0d2a102c33085be80b7200c09d8a1f016233ec3c9802f103a0c2452c882f0322340434d81a100b5371e0178c1915122a2c07e8263042a0d9c2b38d9d0452204a6cec2730bbe369269dcd9d1a75369672a827304d60aac29585a904fa13fa6cec0951b13127c4d74701899e0d7a15ec2bd05821c023c7c21f099e1e3a6b9c3c1105209cc26c85e106bd35a605882bf0d3e1bc42e54751841e1d426b2c44b02ca044a69dc09513710e6e017839a8ea30afc2e5439b83c20e6a391c353086e1c8c181451989c616240f084b90a321d4260cc04703c2306466a4c4999aa31242a84cad80ea32b269cc61d0a8d1bde01b8c64809f14e437b804e9a6316d43294d29806204a4691c263018d172e0c885ca9a33098c0d64d0b84222efa0e7c079046e073a67eccb9020533ee1088a5891ff23fc47e829292232444487829299eb00d462d4cdd94ae083c5334cd994b2083c07e4989921e083c48948d58932120c51b487d8e7615ba327c651131118f631e864e8aaf155c22f487b90f62354467850d10f9041e0818107001a0e7c10443a987521ec2654c3dd15d90ea60f681e90525) (q (ReplayFast.packedGroup 6 0x308e1e08364924b0f242ad48e3890e318a40fc3a3074a11f202ac05507ce207a0c9c193037d238602d89d48bdb28f402d8a308bd7327407e453197820de41f38c2e8a0b17ac2f6868e8a07134429840c5818a1e621bac3750a06238c28288e0922b241c492812d1229032601684090191301e3b886ac973b1dac5ce899097f715141db4bcf808e3302526ccc10ad9155e1e38d510aae184246fc15318bd206e0248cd50b1e206a447c3d7132233fc20883b11a05223653586ac91170ccc6e0488980920f5c67045cd8b9a23942e7855a853b14f41e38139088a08846308d570ac106ce0d9829c8ec7137442e85bf0bc2070a391c07907de308a2e8c645127506be1d38da6834f06bc00181a68b670afc3b181911972376a287c2311499142e0f08c068a1300bc61e44af94e2329458943d387a61c8a0cbc1970b7216cc2578bfa8a0b142c446437586ea14244458505111d1426289850d11bd0dd628a85090a1e22220c3c187158103862e8802906ea03842104b37853e2cdc15f8bce9ae7055444e4d6f9b1a35ba6b6cd8d1b5535a629e83eb1a6d206e5ce881a99db322c4ba4c0f8ee20ec438148a98d5e1b1c06743438422337a19fc3e107ed0bde0248cac853b0aac34641c98bce0a740e48c0e84eb0d0c13a833e85cf0bdc17388a8915b0b6417882e91159290e5388a430422295256bc03715ad2f4e1a9804719d925fe1e0897e80db00dc1c2804b00d9279e1e489e68b3701ec2cd451183aa144246ec5951bcd039607288dc8ebb0f245e9416382c61d72200c21b1c41037606e840092c700fc4b149a18086268269dc07b1ae91a9e03a86a685f304a417c4d39805a38da310c02d0c4109a63f28268998b0ec46624d2b8c3a0eda60cc6a50d692d8e0178c1894e33844538849f16c534660168aec94e302845384d0f8bba103a680c6ad073133fe024866307d633862c1857d045613846954c2b8cc6340c1f58ce0982311b46154b5f89e2260a4c6c6450f5a2632536ca6d182202845af4c1198222b925ecc3f317b231fa297c3830a5d33ee0178d931bd533de39c8015105533662dc84de990f15f4199861e9823028c5364c07805e011c0768bbb80c2304461e45a98b7216a42074bb9871a378a5dbcb1b0ee52ed66f48d0e97671fbc4c84a4d8e12321c4c4c58909c614d41ea857090c7293443189889757055467f8c071b152d0e023830316371c7c35b83988aef15dc0ea84ee95af15941c2804b09522182431c863090e2ed24f3c139044200ec03f498d8c8a1192431c98d10c62b5a4c6ccd9175626342488bb2931b293404e89e7005a02845a180e716362edc0518bab131a31fc57686b1094605343988bbb062a1cdc5dc43ad8a820eb402582b512fe33d61fd837899c7025c02d4b1b99b2338c5d98a4d01422c6a675c22710fd2c6e5d58b4319ce04e458d84a31776217c203808f013a2b5c32e89e699cf08842b44ce399b2293467180a11685338e24c8baa99b3028c5264c979aa23742642c01500aa345c1b14c7782ba3772637c16508f93166223844907620fac3318dc30abe15f431f8d8e988f101c42f4bfd80ee18c45ebcc9712e92f4e11386478c8e370a4c6ca4d10c62b5c1e8898981462eaa431c08f149921862b28ce90569217e1e28bd690b7053c6c5429b8a2a0a6a170c85b05c2218c42f82d910c1218e17482df10c5260e29f84b092ff2c8c2b24979887e340c623873692eb0efc6de4959878a19146e14957807236c2496cdb30a4520be01e81f1105d0c1600a8cea820b1b3c082401383220afc01880b1001e004c18248958896096412e89588f7f0fac64247af843607c4268801a8eaf01e412d825d1c85162e09a858a86b714f41e28dbc83430afc44a40f5805a03ac62c4043808600fc050892c8087255c04080f5050a0a1c4b7835b1056015c63283b51a0a091c4b783c101ea255c1f8835b1056133c1b18285050e020402b8c65076a341410f8423008601ec01f80a10eae0a0c13c825904ae244447e82bf0f7e06843d7435b807e028449580f512ae25bc1e8897500821d5c61386ad1816021435786df03c200fc050802f03320a141418279050e24441ad819113121fa44894757807e02843ab890892eb00fc05088e692df029401f482b878220aa4b4c663126d255e01f8097007e028447c482b899e0e0c1b140f58076254447c83d101ea00f401b803b007e24b4473804117fa0d6e13c8285045625a4498853d043e0d1c68281fb049903d64a8803d006e00ec015803f050a0a0c13c828704b2095c12e8957125a23e4484891307a2098c07580f515da20946b9814d06b620ac4888409057e248c6ee88fe92d30a141418279050e08c4488495982ba04624abc0370076239a43ac26310e9254604b803e833723e40a7819a92770f04267855a91ef04dc088474785da0b744554225807608943a348eb85c6376a019c077006521f603b803b18c921e61f88059015510f612c825d087921de0c8884980623462019c0330d9920ce0a08803843a15a23abc21b0e8d066e0a6825904ba23e447e81530232112c493411185060a1c12c825d0222066c3ab47798436209a3a3c25b04ae136c0e1403f893e00fa0ffc2bf10d500fe4018285050e24ec1e8890300ee00fc4bc8221013a23ac020803b18ca015c5fe88eb12ae0a1413c82590456) (ReplayFast.packedGroup 6 0x63618e833a82af196c45f8271114d03ee2ec8869066e05dc438818d063e17ec465846d01a6109446c82c5110a19c413a87110e1a1bec36b815701f622fc18082ff114622d412781a3119a149c28e88810392234a2fdc5d90bf630e41fd83e518f2103a026c04d011907562be81d50b051ede1e083608d9b14f42be44a9806e32da221c4c10e450ece1df82b5081610342b2804b070a00dc1d583b3088613a436684a90b7d1c3e47283171c091c2e271870b0ee514a62058cbd0f6d13a62f885ef06ed12c6294870e80430efc220844319960d7c20683ab076232f427484b100420dea413c03d19a2135c2628e05100732f42058c8b1ba105ce13f827b02e51fd66c68d688fd710fc4bc845e8fbb14dc1088550826f04dc40147cd878e01fa3adc53d077a17323abc43f1cc9080611082008d4f1a9c0508b388d4f028c57245e38896044a2eac0e7005a2f622e9c03100cb02c403245cb846208443fa45c5832236522decd8b0e6a0a522ddcc3d145916de0aa88d1087617122d6c75b11a116460d7810591a2055421d80b1020a1aea1d4c3e1088e0eda135c3ef08a906be0d78a1681ab0354079425f872213320d7c1af013a272a0d7ca17078606bc10c8957011e046c557804104d6135c308819b005a03ac203825f11520e62135c3a91616285c0d7808f155e0f440208b1104d62c546908a4d162515ee66083f286eb14dc1098cae84d72c441d48b0b142e023c1ba8aae835f2c140d7826b005e285c01d83a9161615ec589867d044208046758b11011e046c58481e1155e37ac13186af0d8e03ac243849d019e2c3c6238b168af7285c1d48b0b011e2abc22dc0410c5d09ae13583a91616285c0478aaf1c5601043968c0b1bfa08c4583426b942e00ec1d48b0b0b1a163c2c88b1316222c5c1108201099e31ec0a341af835e2c341d48491161506be1d48b0b160a116c5578b15005e285c03b8949128e09ac2b48221160e2c4c1908b1118be165c58b852f090e2c3c4ba8979035d09ae58a8a1700ee0ea4585807d04d62c4c1ad8959161e123458b434b8b2a0ac2135ca1702822c24582821507522c2c131807d08b62abc017805901e203ac07a8bd9102608ac2cb8e3104d60d2c58b445b811e285a22ac45b08ba32521bacdbb06ea1cb221ec53d0b850ed629a858918910ea60518a1686eb302c6898b0686bb07845a240b981720ea2162c5d308a90a0e2ea8d2c84f30fec2f1425d841e172a12dcd4f078e136c1618d5108ba0b1212cc3d1079e284a12bc34f19b5066e0f8801a81df096412e844b1c25032605880c8806b098c2bd4033806a00cc48e809901dd04461c7838d050a09e401e835d03f60dd2077c035006624740778381122e23e41eb838f11ce02a4481819b01da3462077c035006624741dc8285050609e4143809911f203bc19f8927014e02a4473890302e60cf40cd843d0d7623fc367843b0fb903be01a8033123a248c05489030772121419f89268067023c019887d050a0a1c04e80568067028401d875701de028c4c5803311ee03f41078213130a08944d0403392c600ec3ab8941006623bc6bf894a81df095c12d80a100761d5c019828304f20a1c051807d11de25044b18111129605ac07780ed023a053c3f9425b814200ec3ab8033050609e414380a311de25044b189990d9616ea12bc0a100761d5c01985b70b5a096412b845304b615a405185bd01fa0ed41128c5b0cae092c44145bd92c62504477828304f20a1c09b85bb929605ac077814f197d0ed64c2803311de00ec142827904ae03f41da89a1105607ec4ce81e110e90ed607e84530b6e16b412b85490c5a195c131889a84b7114c050803b0eae16dc2d68283050e08741108657014601f407e894112c62684088812d0c5a252c0b587cc806b00fc050803f012e25bc01a88e681371abc1cc4035813600d448b8491124623e402083d104b63684041425b91f20104021814d113e0f9463c862f093a25a4498409b84b600fa01ac03f006a00ec04d88fd04b7162c44a89230906249a04dc0350076254447c803711ce011c01e890900560f2c1a98043050a0a0c13c828701622444032c0710422064435388650d3e1aec378808301fe376a01ac03f012e0d9c01f8285050e00d443e809b00ad00d61b38285050e00d44b78056806b23e40248071006a24241e58353008600fc142828304f2096c143825d18ca0ed403d890f11fe084429b80a511ce019401783f310ca1cba032c0430b2e24dc2c6893111f201241e583530d7e33fc493403586ce010c01f85bb050a0a0c13c825b050e096412e882f09f60284495859512a223e401a8c65076a0ebc03d87eb0f96243c47f84e3057e24c44898581042e08ac41388dd11cd00d6417803f014224ac2dd8367050a13ec2d682790b7a0a1c02b81ef006a31f4301887b00ca0d644254c6187760cfa1bac5010b7616b414282790702180c27d83748fcb00b41ce4035806a1f92602cc051bf90bde1a983d705ed317e0758bd890cf1ce400a838319e60e9c2a2836106c60fec66546ab8646034435548658dde06446c388578d3a04046ed436b80820f44357871918fe109c1b5485389b235ba28ac86710ae1454432432b865619ba095c12b1442047451a45b18b62103a3e6c14f10a504ae09587cc97b30f445ec43b5876a00a261ece791455))) (q (ReplayFast.packedGroup 6 0x25cc5658c0d03ca362a0b8ca2b01c6218c4a9894f01360f2c1a9805907e205c42b3808f157a074c5a28595052a23742de8b9d125a1cbc0e581dd01a6078c3f241dd968a0f0c03b8d87086a11c45a083eb076e150c6cb8ce9072618c20e9c3c300ee255401f8221183e1fd45a081d309062cfa0e9c03b0402046c4f3859082e3011c6db8b4681c701641f880e302e2074c055809b1a4228ec26b81f1008e0f2c01f8a2d00ea14dc1588597147e07742708b1b0a4507761f7823b00f21c14663852b04ca0ec43318689146e32541d68a3483a7038c0cdc05907e210dc05541719456038e04d80470796016401f8077078600ec18682a30432023c0f884d712ae066c07887b10c22327c0b8868103ba1c14126822b0a6216342cb8553047215546fe86bd0e36148c6ec84e1082214ac15782831a66074c09b869501c6198c0b645558136149c5688b4312f22b222a9c0f5159d14c607a8acc83cb00b40f2452789222b1a28fc23101e90a8e0238b4503ba16342cb8b471692023c55e82a31a0214760238c0b0e2e37f444385228547198c2438b4083cb24b40e5839d17b20a8c0f2430d8076088433e84cf04020c04682853f0a3a07c43d7830d0506064c635451d89222cfa22ec73718621f9a22bc53704261542221c43f1a050ac60ee809a84ef2e1c1cd8b8283bb011c660876a8137115c59d809b16de09dc51881dd16d6115c59d809b16de0784158802f00ee279c1ad81af011e2db456183cd1ae507760ee8a3086ab0f0460f8dc300f208ec1f787930e461fd430c86ff16460a3c13e8289089a01320eec09b16de115c59d81dd04ef2dc41908b4a83bb0f0c03b82b112c200fc1108c1f0fea120c5b6409b813628c20edc53d07de01e41e284431a4d026e22e82b10a3a2dc44ae895f08ae2cec2b3808f158603442cb8b75008200ec01781db03ba08745a58b5904ee12cc04d81ad8a6e064462b86df0dde155447581ac84ef0ac43088979090e2db20eec03b08ae2cec01785690fa621fc08d81af16b203ac1cc80b104c6341a0edc20d042a21fc5ac40d180820f44038802f0daa2f641f98dc503b60774397872d18ae1bbc605808301a20c8c35082770df208cc0c882110a6e376c2a985510c1a171c25b872906aa1a741fc8d868a3b0ac427ec22106010ac65188b73089e2b0c22b8b3b09fa2dc428e82b089fb113c561804109f9147633e845c89fb163428e8dc485632dbc2c782b0895308c46028cde88af28c4047845715862dbc2548b7309fa2dc446e851d84622d2a27ec45709f701641f8864e895328c422b8b6f005a023c5618d2116e2165462f445788ae11762488b6a88af135c01e896100b20efc70280f101d628c4111822516b22dc45a582130432255c22e854a889f159c1f8808f0bd910de1f885ec8713025447089e0832b06fc00d81950bc216fa155cb43150d09b65a189b882e315a40b8861083af01ec2278c8c819f177465140cb871238ec2a682ff0a3e30e40364001819e000406541b5855606d413641d183a2075c014442d8c3e34ac33743ad86a610dc3a7404d82de0132069c5950b7a2e746fa80d3075910ae25c86b2884b315c14b437787be0ee41c08379190a0dda1d6c3231ca50e9e1e587711bf50e962438a9c8677010c4c2431f8c2a173c68a431d94a2083c5314053850e014a12dc21f1ca10896112825a85e3012c29842e785e20b9a18dc3e119310c6626b8d60856f0adc61f430b87c636fa184c3bb19610c061e08d9a85ff0e3c254417f935205fa17ec3d719fd045e107811684ab0f9c5ea40b384aa02ca17dc3a707590bce1d28c5880a709fc02942ef874e3312175c3c51319094e016825281f305dc07c42dd878a1cf2162c02f11e90ace08e88f0855b05540d742a1908e31e214dcc0b0e2e311213ac5e104e509c635888c283cb1aac37381e4849f11245fd41d584221f5a0e4c3c110a506e61188a5a836f01ec22287fe836716ac69841b18a7a0f8c2c141a38ee629ea0c6c4f703170f8c0c4c1d50dfe15f20c1c4fb09fa12ac33583eb0b0506061c18cf282af0f54669410d903210b421888a481f7026467140d788960fb4637408b87220e1427d406b91b22314150808b116a01ac3b386eb18ce0ab406b88a301f60b540db88cd021a236c17982dd10d222fc3f887e31c7e169c44081990a26196c6bc88a6821b0ab416a81b7119a0a8430481b30d1a21a4440819905b6144c0ab40fb81ae228c04588b518ce236407d830b1a1a060207dc0d71146236404588b500d61d8439388c50d0a236c34985c1053e0bec18488bf10d2115c0c140d798ce236404588b500d61da435488c50d0a0a8407d810d0d260a7c06b886905fa22fc18d833a821b03ec304810c81f70bc417788db0c1221a2035c1c9118a1a1421588c90bc21f6c156860b1a1a0b540c6888100d623340d881b9084a0354465818903160fec61c80fb103e323c207418d884a0634465418188562322045c8d9118a1a140458425119610c442281811102063603382b28303236414d88d68117236446281a30d0a1da4354808b021b21a406bc18104e9022e3b486a911b210c442281a30d0a0a840c6889104ea0cec39f88a710e205dc18c88bf01ae0434045816a83470bac176886911b610ac464842508ba17640d141b3861606ca0e4c4311089068e20783fb1195) (q (ReplayFast.packedGroup 6 0x28ec14a872f18ae28ec5158a2d0b7614dc16043ad843e18ec6e14389812a28f451c881b13fd00d601a82af135d00fe1578035135e0e4401f84cd057900fe1578035135e02544ff83891a9228ec2438a37145601241c88037120e0f2c1a9803f145a0af41df876d06c2134c20585d31ad606ba1c4c3f91a9200d41f88389055e28f44ff83ad14750fe601a83f107120abc05543d98a6e1f7c64082c0875b09ac5164157846214e40ab43a1841a21dc516439d878a0d6c6ad81430f410dd61078cde858316542e442b190ee141c0d242af855e20cc04e8035011e271c4ea82af13a60ac41f889d10582277c109853706ea27746cb859503c60a521bac9d106a601241e888ed00ee00fc24389db087e25d41868c8b0816184419184d7035e174c4e74323878e04e405e8d58861b103426986108583274401d89d3078e08844f3867d1a4214f46e18959035e27744e78d091876278c15f859904c609cc45542b1855e00d404e89d5011e271c4f089d11b0609ac35e89df0e3619f438489dc855f027401a849113b109ae6c187350629078e2598e2683b714f417e41038c4a0b42007c00f074102ce36f87e8813733441df83ef00f20d8c1b084cb04d614a203fc6c9000101966a5810280bf14f41e4872307de01dc1ad81db0982139c4928d1f11161b3201ac09b00fe00d45ed806500be28e2032c03500fe026c02f80650166159c1e58905120227fc0688597147e124451a8083035902ce02f81ad00be026c03f803500ca02cc2488a35077e127451f819b8c921faa059c0b3145e0af40cd81ad890e28da0cdc907047601e401f89750a66078c51f86630e6e09940b384ed0e821172080c26304e608a444c40b3842a28ba032c19b00bf019401d811700be019404d807f006a023c2298101035a0a8c157848703220854038802f008e0f2c1a9897101660daa157c48716a10a8e023827787d610fc10ecc070731078e2cb862b0e8a1daa0d6c3c700b200fc1f8895b0846121c5fe8a6c8203011c1e58353157e04042438ac88203064403a8ac1042a24f4229802f08d60e6435780b38dde06b46c3869d1bb612f425b82c10165020e023843f0e6e020c6814065806a01fc04d804707960d4c0478101026e06bc0f1802f008e0f2c1a9849100ca2d3a0f1cac7195a2afa080c52703c612440804083829a104404187ef1bb104065a78101090e2e02080c19112ce25ac10a8071005e011c1e5835308d60dac37781ad1b0e1a746ed84bd096e0fe408085a283c712445ae40e38bde29d202fc03500fe026c02380e3011e18bc017804707962b3c01d848706d62e34363839901d61ab438b8cf900be045e10e887e80bf10fc1e38b6504c60004066811b024602b46478d57035d00d601a8a3b00be00d403f809b022e0f2c51c89ff1aaa0e6c3568a3d0e2e14f46ec870307d6104c51b411780be00d403f809b089e28e451e8d550f261ab427083d880bf00d451d803507e2016401f805f022e02ac0cec53d07de1e4c6f684e703b5045e01a8879006a10da02fc035147600d404d819b0a7a017c4ff811711aa28d208bc2fd146a125c51f405f946a235424b877b147d00d603f809b00b20fc40ce82af1b2e12cc02f8b911aaa1abc36f8035041a14245aa4035808e00d202fc3f100b2365c01d83c700ee01fc017809b0442279c100808f035e046c0f181171b8614f41ad895900be1dac01f80b10b5a0a8c2cc8b8e822f026c03f803b19d6279c0d7802f008e0d4c13b839b16c2045c5a9427780e600bc5c981e101622f4c0c88b5683c7078c1ad895904ed0abe0ce807f005e026c023867d011e2b3401a820d043a0abc5aa8b9503222d540388077008e0d4c1b584870dde1a745c580ad12ea14cc10482bb095e04e46c240358af200ec017856910fe1f4c08d8a71035e02c401a42af841a12a45aa42a7835e048c08242779592123456841e5841e12a20cec19d00fe00bc04d83cb03ca2e445c28d5503c20e6c356839d172a1c5c2cc85231bb2120c5cb84e1082230ac5c541e5878601dc110808f03ca124413b42a392ee1fd45c44277983e00bc1e5803f170625b45638d5503c21fd4356889d18222e02119c46d1bb10796248827683c72b2c1cd8ace83971adc6aa419d81c613f40f240e381c601fa0b8c20f10ed038e017808f09222e1c5a78ac701d638ba02fc0470e5a1cc4381851d0d620eac1f5819d0c2a017c0ec824d0d160caa03fc09b00fe05c40718a39179e0a520b8c07f02e2072c6908a3a839701fc071809b008e28e46db8a3c80ff05c401e80e30136011c1a98059007e0fc410c808f03960ac403f859512ee2b2c5a9853709222e0c3e981af0d7e078c5c4407f82e2072c690807f03cb12445c2407f82e2072c69080e3011e2b344bd803d04320f0c03f811b00b200fc1f887d3035e02c42d68b8b03c70e4c5fe41dd957e115c56041cb81c6026c0ee81e5039616542c68b928397026c0718171011e07740f2804707960d4c3b5872f18ae072c6db897d159e0a8c25981e30a6e0abc2a88b870426088c5b241e391ba16f4191892d09ca011c6db876b0e621ac439986a50bce034c11981e30df2018c153851a855f315c1ba8d8716ca10e409b81ae8547038c02c83f11b2d072e49685e7039507960238b911b6e2e520eec0e309f605c20e9c231169d072e3b5872d1816) (ReplayFast.packedGroup 6 0x29b40c8860883cf020c01f839b0b92079c24e8aac83cf1724041803f1aaa0e6c1e08161153e124454b86ad1816034c6c5814d07961c5c6ec84110c8a31742b0855b0966020c01f839b0b9208342d18a6282c3020c01f8d550d5a034c1e5823281a700fc04183cb1aaa1ab438b8dd908220db42708bdb008e17240698303092212740b0879303ce2a542218aaa82c3283450584431429034e041803f1aaa0f2c35687171bb210445ed8043073617241b38aa9126a284c03c830309222a7c54b843f07da05846e880351aa2128c27d403f8922034c04185010b920fc41b3868513760e4c282803f1386121c4de835b03b6005c4e2870f0bee1f6201fc0830b92138c2c7803f1365141634285c901a626ec2a489ab0a0a14a4337450580f21a141b383f1010614041c985c901a626ec4e184e30b1e121c4de83ed087e34dc29f84f7119d13962438a9088ff0f1432284bd09b2131c1ac8e2288d3127450a40d38922034a192c3eb08fe0ec42c341df9386025450940d38106172406989c1152a025450881df0b1e16645548aab074a0a5e39b8443029a10445d98d8a83bf172404a8a1103be2aa42e484870cc22a720efc5c9012a28440248db70105034e04182970106165425c82950e5e315c3ee87330d4a077c39687170b920c945ce84690bd2139448680d2864b020c2ca84b9052a1cbc62b87dd0b9226cc041859509720a543978c570fba172404a8a0283bf077c2fc851a852f0a5439986a50e761cbc62b872d097216541e584e3090e14d46db829716ce262428b856f000a08542fb85f50c1e0c946f885e488db1c0c680434d878219143d685051ae21582066c40b1646197c3478695069a180a041c5c9019a020c2488a928107178c066886308da0d9c1d085c907961a345528097141e020c24e8aa68d1b00bc02385c907960e6407586ad0e2e37642088161141e38bc52f45e3819a1724238c4871535033634685c9019a178c23680470d4211c452846a1819a1724346846d01ea08c4520468d819a0d9c1d085c9012e28022f1c5c9019a121c525445789222a62066c367074211b422b86a10d1a033402385e308e311c468045e38b920dae2488a96819b0efc21f85c9019a127410ec047155a0fac10e40cd805e0dac36380470b920f2c041875714e603ac1cc826315da1ab40a6871719f20004066811b024602b42f18a268d43115c236804707321ab4358829b0ea5115e346846d06ce0e8435086ab0b9200bc023835308ae025c5098a031aba0e6403a81911bee1ba222bc097005e011c2e483cb06a6284450983990d5e280c24e8457142a18cc4fe46a186ce0e8435086ab812e1aa62e486a38922282a350c46d008e0d9c1d085c90d4219c424e809714291a8604b862f14211a362e4868d0d3f121c5fc468d8d1a01c4236802f008e0d9c1d085c907960d4c2438a5d01d60e640c88aed0d5e1a740a680ad01623774511423398161c5c1198d8a8d272d0c506468d86ce0e8404b85c90d17121c506446d88da17241b383a1014a26c2344c0971355187e24e8a9888db0d9c1d0809706ce0e842e4846d0a4702944df446d88da172434289ab0a46174624889ba8a4717244e08049099e148c4e1853d093a1742236c3670742025c1b383a10b920f2c1a986851356012424389bd092226ec1df89b308da174c4d6807b0c3d1a161b38681814a0e822a9c5c90aa50d161a289448cff11147324671899e00cc1a78c911a3e26a46a8466f890e26f22e8c9c10ba2271231fc63f0ab5198621f83eb074d079e0f38a9c8cb733943df43658922292204dc3ef01360d941c9463b804e0e2230fcc771b7a057406e8c5c8c1b02f408c41d1805a237a045c1d101150a9601888c303c20a92006c8c301ce07843578d390dbe0032305c0a1091e00d21b2ccd1098a135c40183648c13098c10781a4801b00340d545ed82ee17b22fdc53704220b022f6c3670741179e02485a7073f1a8c1cf8e348bbf00c42d345dd814200d22ecc0a107f117261b385c781420e8209ec13d0cc117062ef86108b5b00c467845a7824602c40398191057e1a7c3688cd68b47011c61386af0dbe14222c8c19119f5093e1f5824e8ac711241db455587da1fe22a9ca9704d6296a001c0030e990a46148828d02d631ca29cca010a631a1c5254529938226ac03c835a8a4f09ac52f45238f3e26d40f289b28a0f128c2478aa089f7217c55644e780b62802083c6cf0dde041a25ec53d1a3912de64d82c4893310fc1f683b688e30fac607446d9386172c4d9446b88961dc222ec4911529115e0c882110a6e01cc37788570e41113e06e8118886f003442442fd8cc60bf41d88d0308fa10440a68dd90fde362a21ac3eb1bde31c21fcc49900690e8624f8034857b0fac30c82bc8713139c4c140b3832202cc35742bd87d637b461083b6855f01cc573419584c61e5201ac2af006a28c20abc03703de065201fc04902ad00d601f82af006a0e2415e4195877e086c16184db081635442b1863903290e7610b8c2c871302541e58353147227fc1c480711a4228ec5168595052a16f429b8b9d0e5e05343908411086a11c451b83eb08f50af601a803f055e0e2451c83f9145602544ff83c10a7a0af42e18a2f073a166451f8d1f05fa25642598a370742304c33f439d945e121c51b8d5b073a108e09181ae87f3))))) (q (q (q (ReplayFast.packedGroup 6 0xf1413985e10c96119a0d5c0030d0e28ca056c0ad1b45065e0a982ac8243192c31c8c431aad004600887d880df326c031400d8006003409089f3005a2fb429e854900de2a140cb8ba703c23554356870307d62fac17280a116ed065e1e482211b86307c2eb8077005a266429e80a109922ddc15e80e711be2faa090c00d0006027454240c181821a6a006c0330782000c006899f151201dc11080a1183e2dec3fa848517e9003601982fd0a7a000c690836b001a028452389b91aaa1ab438183eb0555003669083c100920f5c001800d032e048411081ab183d04865198121143d06ae00181ab146625940d7807717561fd45bc41ab80920f5c00180310242287c4e6894d00ee039c3fa88df1651003669083c10006356c1a4803b044204dc1008c1f01fa046c259800d0006275c59e802d1aaa078413186af0dbe16740d5400d8092000c1b68263001a12144fa400d806200321b6c48517510d261a48a3286d7000c04e836b014a28ca1b5c003013a0f0402483d70242287c6ad834886ab01240018d5f10b62ca217ec54900dd01361f7823b0a7a37b41e0879300f21fd419282770dfe0a3c13e809700990a561e08c1e832f2cf40908b18831711440cb8403005103160a480c480df000c14a82fd052a062c1108d2100dd0b2602385a683170a54507818b059228040188355135607846aa86af0dbe01bc10f8a050fda280a1aac003014e2822192c07b19760eda14ac2950132000c0478a8a852b062c164808f06ce026404a800313722a2452c802d148e35540f081910d5e1b7c0d28263052a087c07e418b841a000c1b382c9052a0bf4037c03300060f0429e8c1f1b861364263806f00ee028405182bd158a2bcc2428af480df14f41e0803300060d4c1b38a0911f6283c50080a7031626ac30a80471aaa2c8c35786930a7a356c1d48df700de16b450142958066023c14a8793012e17bc1aa42c98006348417e8d2105910bf650880a315f10b26047829581322a2a13bc2890dfe0cca10eccd10066136c5e881db043607c44028d0483bf0f142bf415f8426280a07dc6871535026e03c83bf007a026a01fc3eb087e110c32485f11929000e2f685c90006159c07d81df02be09dc192876b0b2e00fc21f8297043900fe0ef80471a0203ec0ef832504ee121c2e4829515361dac2cb8aa106ce00d41a785fd000600fc262892902be00cc28e865f0b7e102c01e84d71c0909de0af848703be03ec00185c907960c943b582770b2e115c1f582fc82bf121c07d803300060d9c01a85c905920c9414a876b0b2e0dac04b8a0f142a058c1a789a908861cdc3f3815f0c0208d438384ed18050dae04b8a0c864b2f3c0ef42c9812e1a8a135c0971405077e1b38035014a17241b38035000609ac24380fb137a1a241f5843f052e077c1d3426b86ce00d4052826a84ef17245fc426b8b9217420efc597138903ee0ef804900061724164826b04ee03ec5a1826a8593172422e82778006348401f426b80060d9c01a803f0b92348405289c083bf000c01f8d2106ce00d42e48097142105861e284bc81f709dc54e40d38cd22222001c367006a00fc07d80d303e205840ef80a50b92270c0248071007e0f2c1a9803d09ae3814203839901d600b43578aed0d8e0534001869d015a02c46ee8a2683bf172404b8a1282c3172407d836a81a7034c2e480fb15520d9c01a8aa5052a1cc43588161009202941cc89c282c3172439886b11b3e077a07dc0d302c203ec164803f04be0c9418a87310d62367c13543258b9228442e4803f099a0e44530851f13810b2606980fb05921aa4248855284d717244d5826b13650b262e4845c850704cc0f3c2c9022905860698367006a172407d8161141e2a8c2e4852682c303ec6dc816083b7102c16140d381a600fc2688367078200f410d87af03e219dc0c9853f09fe14ac6998c7b050505862e485230b92029440d89aa81a70d9c01a803f07e202943274093887e325a041c5410ac500fe01f85c901a626c402380830126293c14a87310d6232d40ed40d383b6020c2e4803f0126293c14a872d181616540b080d314960fac04a8a010b7a216c5ce814d10022862069c1db0106172401f8093149e0a543968c0b01a5076e04185c9007e024c52782950e5a1c5c2ca83cb06ce00d405289b1008e36e44968dd914a2138420884871496025c50085bd1b8a05341158cc3064a292433181e681270d9c04980350b9200fc0ed8a5106da123c52541db83b60d9c049803513d6020a0edc367012600d42e4803f1362076c1b680950a710db61b38093006a172401f836d14920d6c03c8a01052e128c52941db8b9200fc049808307e229446db804909cd024e2e4803f0106024c5288097140202944d8839b0b32294c0ed8b4314950e6e2e4803f012e28040498a5106da292424386611495024e2e4803f0106024c40d8a008127020c2e4803f012636e44d8436d86ce0db404b83f886db05842e4803f0906292c50081db03cf125c52940d39896034a0b0c03f010617245288db91b6e26c402480d3812a280201fc0830b920f2c01f8bdb073635543568c0b0e2e376420880d31b1605340b0849103ce2aa454e8cc31529079e2488161010600fc6aa86ad1816034c606822b0d5e0f2c38b836d09c21b7c01781e10b92079c29e858107d62a442e1823394ba) (q (ReplayFast.packedGroup 6 0x14c50f816f02920afc13f81fb10a9014e1e08052818b14ec0e2408986b21012029c3250c7e1c4a026c00d009a291467b8067009a242c0628549008606d40908a4b019a0aca026c067001a01344db804d018a15240218067011206744d583e70a7a13ac2be833304ce00741bf8175004a1d640db89ad087a014c73989bd02aa1e92044c04d00ce152402180c5036a26ac1e8843d136a26fc0db89ad11d226cc0c8820f057e04844de8155087605e411582030de61bd436986c10216001c0444179836e26b421e89b50a92010c1f389b3057e23a429e8581131e13c460081790f961f142cc847f138905e61f383c50a7a06ac6a64121887a14f41ad843f046a092c01184d9098e39340fc86390c4d01360628549008605e4026819d001a10f450383d1123200bc2a480430a7a06a453d893b099e03ac57688df02aa00d40908a1c8353003448c8549008614f41ad8017004a0b82026c179001a29f40268a0703c200bc6f586af0dbe031421e8a57057a1fb4533404d82f203142a4804300f20d6c026417999ee0bcc0bc80c500ce0f9c29e8ded087a0f340db802f0a92010c0d481e1019a123450a8d73145103360b084d9098e32f43ff8017019a02aa0d4ca25141e29bc1368a5e82f30bcc062802f0a92010c21e830103c205e41e88041005e37ac35786ad0dbe302c042822b049608ca0bcc1b7141a28144fe8a03046a092c0c8820f057e12cc115817903510c0621e81b70a92010c54d8a2514de297c1ad824b041e0afc72687b485e703142a4804303690b8649d84cf0c9618e470283891a7d099e29e8ded078a0edc71484c102c1092e11a835b00460f9c29e8ded131e160433484f109b207e211ac35b004a008c1f3853d1bda0f142ad864b0c722d7c0fcc43f0b7e1054205840480a70f9c29e8ded1a6a13ac11c86cd00a60dfc33481eb046a10543d9852b071217fa0dac3e70a7a37b41e280790f261c8c27881ab88821e0426c8d26818b03141b2419587ce08ec3918bf708ea263a0c5c47706fd03160628067092226ec0c58a0b09ca0f9c0ca8a9309d61b34331861e832b01041e88c270d5a302c042822b01ee187a0c5c48709220314548807907ce14f411d8bf70b0611d469b40e18e621ac440540c5801a124453c4067812a027403340c3951217dc547406781c2062c03381b7018a029406140e180ce15240da8195067603820cac067087a06d406280fd00ce0d6c0c581b7014a06ac0a18194836b019c21e818b00ce06dc1e2804b014a0ad41c2840b189a050c0fc81b482f3381c36e40c3887a17aa033c09d018a062c1c58a8902f2019c019830080cf062c1e082b5070a0e2c05280c3029206d413380670a2906d606280fd03160f9c1c284e9009631341e08565098e0ad401b806d036a091c12580331b860b8430d80ce82f314f40c583e700f6012c1e086f702f234da062c09d018905e62b2838509d232ea070c179031503160c580c501c215240218179814a0f9c0db843f05220f1415a8565081a102c26385bf0c7219a46e18241131d0386052818b018a06dc0b680e102f210f4062417985e60f1402582b5070a0ecc2058c4d0ffe07e43d481790f190bce0db83b30ffe0e140a1879881c3062c06281b7014a06bc2a48043070a0c041d98143145e1ffc0918798818b127c0c580a50672062c07080a50a92010c1f3853d120e0f042b2838505e603143fa43018602062a070c0a503160ce4070430187ce012c1e082b50aca0e142638c4d09d20c0219cc5490086012c48383c1056a15941c284c7189a0c061d680ce81c31524021818b07ce029429e80e10186245417940e1831602941f3804b006e0e146348c4d095a03841c2854900860f9c29e8ded05e605243cc42f387820c942b242c98946123c5f442bd99ba29120c5c00d013a1a0453b4055831611441ff80548567123452940cd82c211fc32284d9019a1eda155c48714f502fe2da80be83ef14f41f582f3076d06d60fb81b51a86308a0d5c3c104e6178426c8e00824314f409a8445024218ec6ab415980ea0562090c3c5026a1114090855a82b300c40c882bf041e169c058839e801b14f4001803302b201dc04e808f0792088460f8dc30bae0aac69e80a1007213240068117057a256414e80fd0356272457a8ac515fa2acc073833905650aae0ac83c9011e027403b800306a614f4164800d0142170c6de829d01fa06ac56989c915ea2b74559802f008e0aaa0d5c003009206aa164c4fd02b10aae21d85a6835706ac35d86bd0d9e1ac41558cb50eed0aae0d789d7169a2de4136c2bf016216da0accd210a7a05642e1800d043e0c020d5cd8b032e000c1aa8b7882b3000c1648159001a0f046a48d5b055626e20acc2c900f6000c29e83c5088a36f43918a87141209b40d5800315122a1c5238445078a03f41b3813502b2161454784210b9a0ab420985f704c622da136c2c900060f1429e807b1b7a2a1c6a4826c8593000c50f8349000603f41a98a4714b20dac5428031012a10e416489b8869314f41e283491b7a01e400180fd06d701cc1a98a4714b2282401880b1057e064410785e6869300cc1b3836b0692013611d83ef131e0f1439180790a7a01340b0855b085a116419a8c23002a19b21b5c033033a0d260018a09000603f41a98049148e2a1c52c843b0bbd0bf60938a1e855b) (ReplayFast.packedGroup 6 0x6040d5824f019d092e1e1831916a5090e02082311bf908f610884a8846b16542ea400f8426003a0c5c4eb03160992119cd130e6a36ea117c625076d08b61df8756844f0efc33f4203800629e20e2c385009631a45e08279038907fe1e883cd1419015634a86991802397c02a41ed877e07b470241fb8bde0df20fcc3af094a31a20fbc003140d015e143828500ae31920dec22b029a06f2098c59b0a860f0c1f3844500ee088c6688c8d100604c20fac5a50b61076e4338254838b0e8c15a41c18b56336208ac15b058e04520a3c1291c1102b63778191028e02b46ed41b7968602da0b9c17318a906d6020857a834f1b940d341ab870613ac1f38bb5030106a621b8d28833b1b8c35a8062832b195c6198cce832700cc10d8cd10782136c0ed8d44831b0f04712877c8043008438083e9192d060e26c855a82f30c745394175811e28f2099c04103c90456099811482af1d5400681750f5e05e4183821b09a219440f884d502ad05e60ba84d103e21d5410d800d007a0f0416183190326006c2d48c6a82eb1d545f986510436136c161840b014a344425f8bd102df0a04137805e82af093411e859e818b031461a807b076d019e426806682930eac643408b806e022a0a3c0750b5904f63bc815682631104191412d87aa1c2a067c5f1019d049e10883d882431d6c00640bb888e02ea087c03d0ec5042e252818c82130ec42ab40e58512060a010c3830041036610885b2819b0e1417d40bb8176105a00dcd33182e07d400d4025804a070205bc03516d101ae03586750cf102d620d884a8167141c51b8489147d02263d1879b085e1dfa02ac055117622bc17188c680cf211c7368c3480bf17c43c540558e8e22e416b88c080a703f417e8a8480471e8c3ce84290efd004e009888305ce22c416f88bc80270cdc4568882801b3484009843d001a015402989951326008c009806700be0222033c053001a0154011807700260d6c5ef806713da2e7c0178be103c202cc57782e501422da2044c05301fa003402a8b9f178a083c577802300ee004c1ad8bdf079202841108dc3053a065c61d8b2502da07fa009c01309fa008a009c05500a600345ee801300a6003402a8023044e264c0508b69090a03345ef401380a6003402a8be117ba2f140598aef01120154029800d178a2c9403a806713da2bbc02080fd173e2f7410780128113014c033800d00aa27b45cf81e100a6003402a853d00460f246778bdf01fa2e7c107806713da00bc1108c1f1b8612cc2eb8bbf04e604bc13186dd10b2302c098833d16d101560118055006602d202accf700a6008c033805511de02dc02980fd00ce015405989c911e62794477802300ee0f246a68221183e02240508cbb13ea27a4081816d032e3284107886a80ab014c0118055174e03643ae80a11762126c59e40d9804600cc03b83c907ce088429e8ded183e35346738cbb0142051a02ac0230066015405bc109016d015601780230066023c03b83c907ce08846e186191a9a014c29e8089021611441ff83fd00760284318805506e616042be8243063e036408783db032e0394576410f97d612545bc40d981b22bda085c02300660f241108c1f07ce14f46f6807719763532029c10b0046014c006807706b60284110803512b20b22085c0230a92010c02980b580ee0f246a683e706b614f41108dc31bda256469284f1190d014e011800d016a014c0858ba10eba125c5d2410b8046014c11385490086033405b4053801a02d402980230a92010c044860b1745031631282cc816b152402180b5018a04260118227019b0f2429e807707d60edc2238c1f1bda0722062c023016a1d7400680c5019a2f8c2468be6819b031401180b5007604f41fc40c5804602d42a48043016f01dc1e48d4d07ce1d74113853d075a370c6f68c870c9a13c438985bf00760ff402a83730c6102d602985490086008c033800d016a27bc044800d00ce120c4f840b58a92010c01180b501130f2429e807707d60edc12782211bda022205ac00d00a602cc01180b517c62bc405b84fd17c902de01781e105ca177205ac02300a61762059c08f004502260fb808880ab0f9c02a40898abe31043d64053804601dc1e48d4d0a92010c1f3853d1bda08843d686190abe175c32a81f7009b02844714023804601345234023801a013453b8cf7009a019c4dc8053151207840178023009a282403381b7143e24844dc891d024202d45434053804600cc0da402387ce0134033853d006637b44dc8a89005e07841e080b3041a307c26384d900a61fd46c6802314b2083c07e8647075a030c2e685bf0fb210540444053809a14f41f380331bda0f0460f8325143e019c4dc8a8700a6282405ac15507b62272059c04d0782019c4dc8a8903c200bc54283e70a7a37b4059819519de282450f80b7016a37aa05bc3c1006614f410f8647183e030c2e687b90fe902d635786ef0dbe1b3c35681e1005e246c48f80fd024e29640c882bf0a12042434181a5041212ec25a822d045e02d405b8261018902ce026806713722a240f08a8700a628241ed81e1005e02cc6b98a1e81670f0401783e70a7a37b40198325183e087c52c8deb016603f2029c3c1009a2a141f3853d1bda00cc033807900a21e4c11d8723012e19b427a84f1131e28cc19a842d04b603f4087812d14b2))) (q (ReplayFast.packedGroup 6 0xf9421f8dd10a6600ec08b80a100d602cc5678017172502ce2c683c312ae046c18a872f0e62315c36386b108b603ac31084070c2212cc0ee406b80be116c5a3834b1725017e55e8ac11596098c10a82c1097207840d340298142127c5c18233158d008624f8021070601dc1f2843f1ba2224c27486310816332c30b8029078604e4647402980ee0f9421f8dd10706224c27486310816332c30e861709a602847078c79083231440b58289065205d4302806b1732116c5684021870631d40508ac7170e2cfc020823d169d005e0208cc11779000e00b84910006073c01080b2804f098c40940218066008404b849f0359008603c897504762fdc0b287ab17ae025c02883ef0a8602fc1bf85751c1d000e1f8800d00660084013802900be000c155405f83ee0f44001802d01d62f645768597029a1f3a013c82d006600841f8800d01c20e9409a80e103fe04541f383bf08e216541f9872f0e5a1cc460586b104ce085c0b4807b088a089c6e885450a86009c6ee814d18da11a2013c01f004e02f402f810e826b03841f8800d074a03840ff811507ce0efc238859507e61cbc39886b104ce33440b4807b088a04d40bf815b1a76007c05e805f191905fe222807b07ce1ef46ee80c5017a0a34646416983fe382c50189fd141a0e6403a85370876002c39040e181c20fc40068a1107a203ac0168aed029a12743f040e182d200b40704169822a0f441358a0f06422804012846881c30454070859507e61cc43588267004a12747058a14804b334401e843f07ce31c408a8257069e110c33186350fce10546e784dd1cbe009467640e1941e03ac07a8aed17b208ac0a685970cb62a9a010c203141601041e883f1001a04545498a4d1529005e00b80210167025c1d04029800629fa010c0170922073c01480330042038404b807907d21eac01080b30c8a0634206840b1aa21e042638d1e81c32a7404b848f1475008601083e900f210fc6e88097077e1eac07080830a7e354442f81c902d2181c707843f02fd07261f48079087e37443d5805117ee09042bb837f082a072425f417f882a1e04325845e804301e43d58021012e03820bac74102fd038624f8a3a8053073c01981e5005102fe21f83bf082a0bbc22f863d028500a6014809702ea025c1f880f9035900a604b817501c200f41f48079087e37442a4805103ea0dfc617857709de12ac0148bf7051e151c0b280be83eb025c1f880f9147203841f480790f5610442c6843f1ba214cc1df83150e5e1cc462b86c70d621c940758c9303ea2d9c314854f191e101c08d862083eb12cc28982f5080e10ca070c09702ea025c1f880f9062a28ac0708a3883cb025c1c180f103ca05d624f817483cb16340758840839f025c099c49f1469005e2488017040607dc0fa800300820fc45408a7f14ae08741218a450d7a12a435882bd184e1e3c53e40178266124400b41b9887e0406638819281a3127c5c14055845a0d3c4d1401787e200cc00b8055141602ac50980d101d6163429a843f077e23ec18a872f0e62315c36386b10a9e101c310849d1406046c50a8465045a18a40e78a0481a30fc40558a0114060efc1b8821118ae1bbc4d281e50c5216bc50240558066005c0208259037201540a5845b149a2a9202ac1b90a92116c128893314a20d2c068849f154a165c51e8383155a298c116834f0bfa08440808a72802f015450588fb142628440c983e511f610fc00b8a0f1406280401781e1043e127c4ff421f83221b6c5028263041e1bf40f24017877e20ac38080171aa20eda0f2c25d0ea20aec4fe81a582ba1ef202ac1e5034a01545548935032501561f880ab029610fc1f28c7103262a8c016858f00a9069612c821f15520694136c49f1479069652883e514c60644017843f00821b6c539817901d60e641318aed0d5e053436f847d034a211c0f087bd154a289c1c18159057e1f1a10fc3f10156087c07a8231093a29843388a64843f087c2c7826d01e9087e0168055887e0f9424e80f501d608c4654814d08fa29845328645069e1b6c4238a550f7a01520f2ca970a3e296a099c491006604cc0f281f703eb000c22d8a8083cb07dc10f83f10082000c53d8a7f043a291401781e5064e00d20f2c1f500062a040208a6703ca295a10fc003090e2f8a099c491006604cc345848708b62a7a0dcca97008216340dc8dc483f717c40fd416f8436136c0c987551a2205ba0abc02f065904ce09983a502ae0fc405581f5843e04fc175813f0ca20f0414284b108c9055e0fa815684672d3c1198b8682af282c54b8a5b04662a4a099c3a50d3e0fc4055813307e2086c1a681568267121c5368a9f141a29740998a4a850b24a424689388507121c24f8b8a850302c409182631a71099e1cc804104cd09a626e826884ff000c4db422f8c4608ba13cc24704920ae20f5c3c109b207aa062c2cd0c460312137cb5503ca2d12136c23114bd099e4058a0083eb0e0c1e087011056133c10f81f5002a344467a8c8884c30abc38c41eb9a8e0c920edc35d172101fe03f86f0822b04541f3838309d2076a08ac3eb0706060427584e908321054433857d066619a40f58ccb0a5902e60ae844b08de31cc14180bd09ba085c2258115017211ba0edc3830a5e076a12dcabb001a2ae212acacd001a2b3a126c3831126130c31883c300ee) (q (ReplayFast.packedGroup 6 0x15443a487330ada28e2056ca3b0b1a14d4001825f077e1594259809513fe28ac05685510e861bb466f8a2c815b000c12f80ac81ab085c06a40ff9c7a29a417840d581fe0ebc1f28c3905e207cc06a40ff80960de471e81f3038d03d61df856515ae07e443040e186ea0d040b840d994ce29141ba8a56806b02cc01a40d1813a000a05fc27d01a902e60598003013a021a059c0a5000502b604e85ba810f1244099405f87ce10fc6768c95082a110c0d940098cc61efc13283b106de340a003c2bf029e041c35d8ca70012001c67e820880ab10fc1f5829108861cdc3318419082a05ac32083290d29013e0d18a9a804b08c4516401d87de08ec028818b17ed005e0f08263101d002e1df873903020e0c00a801d0be20d845eb81aa800b04fc6584003800a171c001827f000b000c24883f10066002c00b80a1000a003402a80a10076045c1f3808f022a0f0c0128957093e01dc47689d313ba271c4e884550b2a0f4429b82130c22078c1f94025893e045401d81170142273c4e989dd097200944e84005801600ec2488003002e045c050804f000a05bc02ac49f13bd0016027803b04321f4c04780a1093e27844e381af000a2742027c49f0076045c01480a1078601dc4f089cf13a6098c02789df0442279c0d7848713b60f9404189d105a2083c0d0404f842a013c1c1842b13b9013e10a85350b1a023c44989c7096615443a186ed06ea2742012c5fb0dca05c200bc0a1093e2762005c003092200cc005804f105a26ec08a89bf00aa19bc012801680ab0fc400689c1136200c44d981270e96121c24e822b03b226f402a89c48017000c00589ab009f025c6c4400b800612444dd800b009e0204416404f87a227044e1805f137e163c4d9866f04620f940dc86db136226d40188191041e0dd4131804f0de21b84158405f8ce2005e24e89c4801702041f88003092226ec05580330cde270c1f289b30462002c4df81271362005c4d6815d034a02e4150401793860016118858d0a6a0f4418a8dc50e5e1cb400486ef1816001410580ff010d002e118858d07a20efc1c1814b1362084466f804f0dda13843a1837b060a1dd2001c0030b8e002c0018491002d01362ae8814802f0f9c1f8800d00ee00cc1e18115002e017c05080f1009a02cc222859b0272150c4ab806b130e02b2059c03b01420fc400681170786023c2b380770166086406c80bf093e095205fc3f1001a127c020807101d62d5425781af005a02c41cc88150f1207f407a40b395b22d146bf8b1c809b0f9c01d8117014204541e1808f07e200342b3807703320134222859b02721f4c2a1824101c601ac056c4df10061842035c40d1142119a026c02f01d629c41f8804d1606096c12a8ae305260afc107826305f21aba026c02f033203ac53883d100822bb4035814f166a2c840c8804c80d701ac0d7405f87e20034050849f1709013610782630549005e019811500760f0c047804d0142045c05680f10166166c09c87d30a66255c12488630d4e00a42ca8c3701da005c02f40b38066028404780b3017e086424f80d081b3040c4268ccc81a300ec08b80a1022a023c5608acb157e03ac2ca8213103902fe24f8abc8167045400b849f07a200ec08b80a1022a02cc0d7821907ce092c5b08213057e03ac0338814802f005c43140b38b2a06d2056c03b022e028408a808f00ee066401480f1015a02cc07680bf02721f4c12380d10b2a078440840d1828e2baa05fc0bf06420a4c56d84b7156102fe55b8aeb15c202fc15f826312ea213441240ad822e01041a580d102721f4c106849f16c22d4c13180eb07321e1405686ae81a3127c1a5804107a206bc5b08b530ba6098c0758784817f2bac57080d9160102ce5658321157d01360508115009a02cc10c80d101c204dc07880bf15d22bfc56f8ac704261654073881c817f127c05f40e1956a06bc11a8b3081a3034424f8ac681a335fc05fc017170502ce56a8b3f046a218a026c0a1022a013419080d0809b2b7c1a58bcc8017000c047800a805309cc20685c08017000c00585c680430d140b5400b80061244019800b0042028401480f1009a02cc24f893f044a2b32059c03b0142045c059820113ce046c24f8acb15822af40d7802d01d6098c0588d07052502ce24f8acc8053127c014404d8076045c05083c300ee19f41c18c75061a29c407588930c6209cc205838310520a0c1c183e5087e13a41db8ccb0c32188c42182e3106900a6020803b022e02841e18029027206bc078804d016626045c98b9516ca03ac1128b4703c20a02059c03b014204e408d83d1022e02cc05f816f01d62e2c016819715d902fe05083e5087e0a4411280eb005a38bc5aa40b3835e010403580b3017e04145a040bf835e01041e8802f01d60e640588aed0d5e061c3638d2281670f0c03b83e5087e0edc148810880d729c407581db05022d12026c03b022e028433e838318ea0c3453880eb168a09cc1318828805308044ab8b9504de29c2010c49f005200840508ac6805302845c340218142074c07a400b804200a4026849f014202cc01d80a1022e14d403582190fa606bc18a872d0e621ac47058ac9024a002c317404d8076045c050838318ea0c3413980f1093e00ec08b80a1009a116c059c4871719013655e8839158100a6026802180660084014849f00ee) (ReplayFast.packedGroup 6 0x11ec32c833501e6374403d8e8502d6021c3dd84270f0503ce1ee80850d7a1ac42998573196a03ca070c2311366295c09a8a5e80ff054c140404f80d20094070807f009e28044d5828504e2281a142c1e701da2d8c1078a0e8507237c5768281829e288a03fc04f00fe09c61ef80d9870236fa003c11f000d01fe03f80d901ea00bc137c0ed11be354c53d86ad1816360c52e40d981b2083e1f082ce81b303b406c80f5005e237c53d8b631535036607683dd041e00bc6a98aed0d5e1ab40a786ef14d6287405780d8841f218c5228159148101fe4d8806107760e34267878f13660d7c4da80e9080e01fa030c9b7137e05644d9404f809e2804508806103cf122c506406180c203545074061935614640728a06809f0184027413d81da0744525406187be01761dd838107ed013e030804f01ea37e40bb838d01e20414076802f00ba210446f86ad053629ea084c83d1afa2022027cdf901ea0414076802f00ba237c3568717009d041624589bc81eb14c4522406180c203961dd8381067d018603080d5871a3182030c3e1087e159c03080e501aa03cc076802f1aa632a4356814d029e1dc463c847b143a0cc422740d59bf203544db8a7d14fe2a0c076802f0209035606a802f14d61ab46a940d5937e27044e28cd5097217dc06a40619bf20f8421f80e500c203cc0178cab0d5a1dc453e858914fd03ce4df8589138101860728df901e626dc53e8a7f01da00bc61384b900c21abc2f986c70dbe15ac06d8a6681e703946fc8a6b0d5a03cc4e08c27154503ce2e580f314bd03964318a4501e6293a070c0a700d1035638e86a50a2d01a6012806902b6035413280e1005a052c0dc82591b061ae41ca40e182b601a4132819b04b201041ee8231010a1aec377834306ea09ac3c780fc81ab009406a825f00d10356012806902b6352406a407f8252098c03f837481b7085406d40d584d6066c137818b077e0e4401b8ddf06c212cc26984c3081632f42df82590422038434880fd029a053c12d813b03cd01a60ad806904ca01041ee8259019b08c405cc08504e21af2034c069031605dc2b381ef027a02e4072406983360634137815b0316159c084806901ea194412c80cd02b206e2066c3bf019a03520acc7090fde360a07ac19b01ea0422034c0fd02b20efc0cd818d04de062c2b380690c8a096410783750d221bc40a9871b041a1c2442f81b91aa20352034c03701861c3c03440ad8a2e36d4384406981fa066c05680e904c622cc03488308213056c1ee8265008200bc6a986ad1816042404240f581ea039607281b882b3066c0c6826b01ea12e410a81b900920ed2029c0fd02b206ba001c00300a5030e00180c284ff000c479427d8006266a07ec00301f909be001891c84db000c546426b80062a2a133c00316fd099600189b884bb000c519425b8006287a12cc00314b109560018a8e84a3000c4b2424b8006250a121c00313f108f60018bac8473000c5e5423580062df2119c003150908ae0018bee844f000c5f6421f80062faa106c003150d082e0018b788413000c4fa4207800627ea101c00317e108060018b2a83ff000c5bb41fd80062c7a0fdc003156507e60018b2c83ef000c59741f580062c620f9c003165107960018b2683c7000c4e641dd80062c920edc00313ed07660018b7a83af000c4f441d380062f1a0e7c003179107260018b4c838f000c56e41c5800627b20ddc003173d06e60018a76836b000c5ee41ad800627ca0d5c00313ad06a60018ba8834f000c4f241a580062cf20d1c003173506860018ba68337000c523419780062eba0c6c0031511062e0018920830f000c57d418580062b120c0c00315e905fe0018af682eb000c569417180062bca0b7c003128105a60018aee82bb000c4e4415b8006282209fc00315f1049e0018afc820f14d41ee823104260afc1038084804b041c09380a313fe029c4d7804107ba0e6401286ac826b011c5db413387321ab4118876e824f02a4083c003020e28cc0018ac500060f7404e89d700820e643568c0b010a08c45a641078142000c50483dd014a26e402083990d5a302c0838084824b0f9421f83b6821f12e407041098006041e1188a58820b17dc03040ff8e120da4506406183c212e40308c190a3503ce079850f1356146450040f39366146452040e580062a245458a090a1e2962012cc0b004a0212063c185061e031a06dc0e90351034611c80e50cc9033e5058a9714f2143c52d40b38e2e37fa043c28b1cc5012e10a8a4280870efc0cd403580960e1462680db07ce31a427881fb077e0ecc3b68cd1056a03cc06788031872314c334847c800703440598087000600cc04a8043077e03fc66881ef006a0e1402583b3056a15941f3806d189a13a4052840b0996033c61c81c703ae19a4628847c81ff0fc4021800d000600d405fc38b01e9010e001809d0166010c13640b9877e0ad42b2806d099602fa056cd4104e610347014043815a00d42a48043000602e41df838500960ad40fd8d51081625fc31c80d58aca131c15a8d49014a02fc03682470ac102fe1c2803701fe02fc0e380db04fa13e40e240bf80962f041bc8d17075e02fa056c0ad006b127c01a40ad800602e41df8037070a012c15a8565013a12cc052849f015a03d40f78d6301fe03545e181bb041a28ec1e785350b1a)))) (q (q (ReplayFast.packedGroup 6 0x13a409685211c3e225c31e803d038102164db808501da074453d40c18276199c1f1807b077611141db85430a8a0d9c1eb8085018203ec34389bd125204cc076812d005a04f4576885d029a02f45ff4133897226f452e82110a150306024835306ce04ec33383e300f60eec22283b70a8601c4189838d01ea1a1c4de892914ba03b4016812d118606443fe883b01821ab2042c667010904be00380a704d9041e30c8194819b033424a80a7013a08ca066c0cd092a08ac0518a94819b03340518495137603b4016810711be2a42083c4951376041c1f18d7f11862884356844b07720cfc3b8838114f104561dc8bb881a715140694107800e028c080c495152d033605681070202033424a81b507d635fc46181e508d61ab2080c0cd006601b40808107892a06b2080c0ed092a089c13e823300ee0f0c12780f11afe230c0f286af026e1b1c36f80fd03a6084c06d81a10432065440b854b06b2387426e40db8972036a079c1e1097208442c840cd8916125410f40ad800e1254101408580f604ec184843517ad01b60198114806b07bc01a806c80c30f8460d4007834e125407981a7000e020403080698cfa00c2030c0f30146018402083dd0266074a003c0f3014601840038177046a01041ee88c30d5a302c6d68238800f0214079849500c20f0c02083dd000e255c0348139019a074a034c069044635fc0f24069808201641ee80fd01c208c408380ac800f01840208081000e068403481d2810b01840bb804107ba0e643568c0b010a08c40e44001825e098c2bc800081e70204012c025092a013a067c09d035501862b381bf0202114c0e280a3014e0c4c0308313019e03ca0e2c1bf020205dc0e28177013a070e24a825c82030204012804f014600e410c809d035a09fc08b87d30062040411280fd03c603840248107048506fe0e181be838b12540d541c38102125401241bf8102013c00380a3009e02740d641b1897200bc0f081d482ef05dc0d3c081004901ae1df806a82631b2c0984195807a06520d1c02d199105261d8814881ff03fc6e14193889a386a0bfc1b100190566185800c82af03fc6ad4147984a003209ac07b0faa01dc08e8a2300f2054c4fe412d881a200a092c31711ca0bd2087c1bf1a36070a080c1c5029606b2067c313019d01a61ee806881ff0ef400640c7827203f40328146800f00940278031013a001a032c3c704e6176c2f087c0800f028c003402780fa009a003c30d007605dc08b80fd000e04e43e980f104e6090403280b981d2051a032c17701e2069c0d180ed0171001e01d811701fa19f41ee808701b2038410a853504621f7c37a86c1000e021402081e2806300c4051806502fe0f1c04e815d12ae27ac0b4817701e204e40fd80ed044603f4125821900ee089409f81c704260afc40a884d0596049440381510301019604e806501460f1c0ed8957027203fa032c0a300c902e609482310fed019604e8065078e255c09c822301fa0f7403b817700de0f94092843f0522038411880ad0a660894003821301b102b60f18041017101be037848b1afe07ca037c48b041101960bb83c712ae03c409c82190072159c10e83931b2e073406c8631096616242038065038a19740ee406589c602b4218883e80630404018809d0076028c4f3811702fe05740ba81fb01fa0784076806f058900c604e8177044203c401d80a313ce045c043802901fa15a408d803101fe010407e8c270d5e1bbc1ba80e08063078c0a780e90062098c0588027018e34a416c806482030404051810f013a0574076813f0076045c07e821502fe078425c8063084a1aba087c0a302e9040604e80a30076045c07e817701e200a408081390fa609041248247025a04d4087824301d608e40f08231101904d60bb80f103b6073c07682630462208a087c17701e216240878c3701da075a096c863047a03a42c48c368203021c06c80e1021e076c07fcd7f040103860eb8d7f03f9009e074802681b3090c6bf81f8810f07d46bf81a6809f006c11980870626006c5058087009e2a4c1198d2f14b60e040ac8a78819f00f41bb83811c3e10546878cb2809f006c04382330626006c54a801b1526162429a808714160f7411980250ace00f402789bb008203b406783771c3e10442038a5b0462021436086bd0e761ac4392857100c6143421940cf80362a4c2b380ce810f006c5248025010e036407080e589162a42070c20f0465036600d82331416009406c8a91014e055c4dd40d984660f8454980a7137603b45b180d914f1021e00d8a4914162a541ee804f1376010452d8069846230741a1404f814e08ca00dc02500d2013c00d88fb0326021a00dc087077605dc2b3821b01ca07c426884010cee0d5c2d0801b0a7e140c295838701c1039607280a70ace03cc030802d04dd0396043843f07c20402070c51106a213fa043c08703ce0c4c04380a7135603b40bb80e51422283c2c483e1087e14d44d58567140e138c0968659008a11e406f8c7d0b6a16e42a384f71ba23a143c8408786260384043856701e70f7c1c08cb3007a0ddc70f84cb07f6107414784f91bd1038607280878626029c04380fb01c237e41ee80850d7a1ac438d80ff01e503ee07d8a7c810f029c07083e11bf20f7404286bd0d621c6c0438411132203ce65a89b6810f10fc0bb856708f2) (q (ReplayFast.packedGroup 6 0x764011800d046a02740d5802b01e60692015c02103560104011800b043206ac1e1807703fe003411a80f1073203ac35786c70902032410581af07d604dc08380fd042618b4410400b8042001c015800b002f028c133400b805601dc1e3800b1b7a150c1f5835b004200ec051896304a207240678bd701d6016402080f1002e093441380b7034a0d4c01b811700a5005e30881c9046a10fc1548035035e03f442682bf0426048c026400b80ae015401089630016015401080eb04160164078802b00ba005c0db405d8076045c07e82a70415005e01d811701fa094409887d300ca0694123801680ab015402bc0a3005501560158021019d00ae0158021000e28f2005c02103b2082c00581b68057008401589af00aa008412e804118c20e041cc888d14610156010802b135e28dc12e80b3168628c2022c07b088a0eda015c0a700470974010c0210056008c02280a300ad011604e802180aa008c0158021028a050c328804500ae0174630892f06b21e7a02ec02300dd015e00381f71afe081a02ac02119ce001c011802b00aa015c003802300d603a4078806700420f04015877f006601741f0843f191e34dc32880d080bb02040b6805d0fe501ae03380230056001c1c78c6100aa008c0158007010205b402e885080cf008c0654045825e008e010808b004200ac0228145025602b4033806b01e201fc090802302420212011c00d077a14f406383fb00460ea2042c0330a7a00341f18ded077a02241db8d6d048205fc239884a80ff00341f1853d01ee19cc33183810afa042c120829480d700341de853d01760e3c3cc83a880cf0204015816d008a04ac0a28021010a03c403f80e90fe50116010853d001a0f8c6f683bd0056152404380f101a602b40908067087e0d6c63081470702170c690803302860ab4647830900d618e42058359008a16fc14a866b1306092413c84f302fa067c38380cc80cf008405680810056021c06980f102da03540a18066815b00341f182ce80cf00341f1853d0242019c31c80ad015e02d414a80bf0f8502d60c482771b8102be006838102b102b600683e30a7a3744057844108b202d2033c0330a7a00341f18ded077a03fc2ad84c709b2019c65e83b708ce0d64124824702f602b433d8b37053e0b6c28a40d5887a0082069c00d0a7a0584322899706b2170c23140cd80460a7c08f8a28817f0cac11f817e815f00341f183bd0a7a0edc0a4845914360562056c797026a1e9a015c02b017e02bc05180ac815f00844f3802a80c3072c38f402b805602fc02bc007020100ae015844b000e02fc0668021078201ec04080f101a60f8403082cf015e31841c080d1134e044402b40d187c231c41678d5101a224bc42f81790ab239d408640d3819a359a015c0bf005503461e082c31a5e35441fa83b6819b02fc09740cb800e09b2063ce190306103a05fc0bf0116008205fc495004214f400683bd00f60f8c1db844502ae039205dc54d05fe1364207408b81460032043c021010b029c006406f800e122c54f405d829e054c5994055823a289a022c43f083e011201ac3c70282088c6bd84668043033401080350146027401d8117000e081c07683c701e235fc0fb813912ae031c0cb403580420334015800704da029c4e1802d000e09b405389c307c2354c3568a6b00ba2a02015c007153e054c04080e9005607444e1402b953e09b417f838f01960a645408413021205cc43740218056027401a802b01e200cc066802100de00ec08b80e900ee1f4c10c824101c60154343808507ce002c2cd8543025a18446bd87c8810b031c0dd4055818e06a2010c0cd0076045c01983c700ee020421f83eb049e00dc1488bfd17ae1844010839300aa0e5c22f4021819a00cc03b8081087e0fac01b829117ae18445fe83c701c2093c01d811701b203c44138ccb0a4a00a404380bb010a008439b408581fa084c1e38397004e119a01bc07700761f4c12080e317ae0aa201ac0a3005700ac01980cd014e00dc01a80be806f06e401b8687041900de0dc80cd077e00dc135803301020964045825b01a2034c22180430e6e02143f540d3831a096c0a780e90102095438780c30b26213c627887281a301241eb835304be174c0cd408b837201241eb83bf006e062c03d8cef17ae150c1b080c108861cdc06e888f029a022c38f8c030d861182060c4a104a9021606f816b18fa03440d9402b819a03a401589c1005a09ac46f88c3153a1ab46308a6b070229fa015c081005602aa025c4b904221422015c0e901e20334040802b00960e04630816d00fe2022025c0e9019a02141eb804b02860304082802d050503061dd83e30612323c206897901a6194a042c9b71afe2872025c04b0d0e26f46bf8a2280970d9c0218a6b0d5a230c25089c4805701ec22280850056012c059c3e300b9012e1f183bb076e150c29989b714ae246448b8a67118604b424582130d5e29ec62b86c70dbe035453e80db148a00f40f6402b87c601ec1dd8445076e150c2a28367018200ac07d80330d0e04cc4de892901ea04b4461885d0d5a02cc0c9402b80920f8c1dd83b70a8a10d40198bd7052e29ac64a86ad0ca60e5c73a8cd11c0a08a4015810d1956012c4d840c186ce0354189838d045203d402580e9102d0216060808500da199c1f1807b077611141db85430702) (ReplayFast.packedGroup 6 0x12fa00cc001011e000401e823b001d004e000844b02ca00f400280230aaa08ec11b808f0026044c6eb80bd0032000400d83ed0896059463980ef078a020c3d982dc8033003c00040138002001401185550e5608dc122813b01fa000400d83ed0896059463980ef077e03145ad804302321f4463e80190706052c1b1836104ea130c0278012804700042258165003e359408c80010276211c06b40118002007c6b2813b02ca112c08c8847103d001e0238000800b0264000400383c20672000c053007a0104000803d00ca01340738023004a0fac0148059077e00d4006804900ae01dc01c803b0006093c07e8e05042604a401b8089000a0afc0138c511d02001c008402781fa000401e8065009a039c0118025001a012401480590e6e03c402283970c5620da003c07d1029000e00080250052016402b809d00362f5a000c00300ce001c00040038002000c02e800d005201640138048807300a44198058800700a402c80390432088c05087d300060192014c001092a00a2029c0a30001009600080250002028c033404382ca1832010c0210132010c000404f8c3230a2021c043014601360118052807b025c01e40478132005a020c0410155010e0488020807b0284000403187d21eac64b402b811e00aa016ce7105a60cbc046402b804a028c0068066804b028c003401b80ee01e40004007800e006c0248059014201a4032401b8146005c051802500ba086400d8053005a00e41e387d304461f3405080890236019403980b100620c6460a84d700aa101c08781a3008e063c36283530d3500a60508064804b028c0128059004f028401d811701fa06640148549004d009605180068037027c0114001816e02940278453016a00ac04280af00f6011c00d806f009a01ac21f803d1a4201b429b83990d5e315c01289790086021c00081ec809b02bc03d802b16860212015c0b300990096038804d01521284052401b809a006c042802500fe00ac035805b014e01ec0308302804b018c012808080c70454026404f892a022a015c04d003602141a9805b0172013c040811500de01fc03a8191014e02a403d80a5008e00bc076806300561abc036869d02ae02b205cc04d015212540524063809a029c1ca807a803701341c080630036265c04040b78152013200dc01b00c502d6027808080c7022c031804d06361204035406380c609c40264063815e01ec02d806d00fe12e40f0804d005e02a405280ed00c61abc36f8d0b00dd02be053804c804f008c032805d009203c405c8215004d0086020802080bf01e424c4003811202c407e80030046014c073805f02da08140a886d118121b2436c82530c260bb416b82e9043221b461d886a800300040af40ad800237da052c00113fd0276000824a811700045054089800207ea043c001140902160008a0681030004509407f8002283a03dc001135501c60008a1480df0004501406d80022842035c0011419019e000818680cb00040c2405f8002060202ec00102e9016e0008a0080b300040b84057800205ba02ac00102d1014e000815c809b00040ad4049800204fa022c001024d010604a8022806b00040e34023800202740ad40078002114c0034021800205740478264802f0004003c00702e2005c05084950309005e0ad8007800e023c119401185aa0afc00287fa800f023c003400f84ba09ac07c826c801709b402d81b8800f025c0e140038252108a000c0010042001c136800300420032002c84d02060eda001c003000302840004003800202a41358003001601b400081b9000a08cc00783d706a618cc12c888f04b614dc1304005802e01b415181b88007005c000800b000a08cc001800f89260952001c233031a062c1a7863304ae198c12c825b0c5206c40cd801101fa000c6418213001e151422487bf037a1d7a008c03d04ae0d3c3f385cf0c0609ec72f86631b9e18cc01982170c6e0b4c1348311088e392a002c0170002002c02083eb087e31c41df803300b2063412c802d01d600ac0cd803d000a0e4c1b08bd712f2030c008400599a200f41f5843f18e2008c12d825902c600cc01a825501861c3c00280fd186a1c5402f4005807a1c3c1f5843f18e20efc0198347000a067c5eb403587d610fc6388023006608b41a7844304ae03f461d805f0fce0adc15f87868047162c011400b800202a40058481041900ae25c81e104222eea005c001015208cc106800b04ca00cc1ed818b000203ac0168b4315da06e40aa83e704b6008e1df807b1b5201142a1812c804302a4000401784ca002e0528001804200040038017000e008451e8001805600d40118041001614f400083e308d900d601a80211461008e0158022801700ac010800100160ee45dc8a388017008451d8021006a002c2dd8023146228b42e28a2a8047008401189ae801700040108313147200d40118021001626bc51d802301e2000418983b9004228c40758049024a28fc2fb8593109d01260208b1b111d002e005804d004226bc0248a3a809b00845164049804201c429b8a3107a628da01ac001070200041dc8de28017002c0108a348057028c0004023814e00060108963006a008c0e4824d016e003411a800b03fe02740d580490056069402680fd081203ac000404d826e0bdc0d7402b8042008c0e4809d005500d601081c90042))) (q (ReplayFast.packedGroup 3 0x740b38c030f7e0964016818d09ea0ec4001874103d20e7407e82bf1a06002434b86431069003600080970029001e000809700360004015800d0066002c0098255000e005c21f803110bd001e0158006802b122c12e40138056128412e400b80160002008c00107de1d92001c26b04b209740cd804b01da000a003c01304b90016002803d0022097400280070022004e245820c8023023c0004007800e000404c80010036004c04a83ed0896059463980ef003202345fb801f002a00441c9811900be08bc1b18361094e2f5c04985468033006c00083ed0896059463980ef046e090400c83c50126077c062804303d6) (q (ReplayFast.packedGroup 2 0x2c12e818b0066025404d84950465001612c8003007a002c01081b9000e09ac002825b0066066c00d8211032200bc12e8d91072a083435786ef1bb60afc07e8495094208cc01f82548007000404b825d0182000404b825d012a00840768007001e08ec5fb805107d2001412d818b00660044006820d0cc6) (ReplayFast.packedGroup 0 0x404c8001011e00040028003007a))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok22266 : (runProg 6 (evenMask 217) (s22266,get4 s22266 0) p22266).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012556.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1_H3_R1_H3_R1_H2_R1.H3 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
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
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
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
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z324 := (m.lowC 6 0 [7, 4, 14, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z387 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z578 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z583 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z624 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z672 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z674 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z675 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z684 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z687 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z699 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z726 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z728 := (m.upC 14 0 [15, 12, 46] (by decide))
  have Z733 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z754 := (m.upC 14 1 [15, 12, 46] (by decide))
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z759 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z760 := (m.upC 14 1 [15, 30, 46] (by decide))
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
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z798 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z830 := (m.sepC 16 (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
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
  have Z918 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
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
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z973 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z977 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z1003 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z1004 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1009 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1032 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1033 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1043 := (m.upC 20 0 [21, 22, 16] (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 0 [22, 16, 28] (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1066 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1100 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1104 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1113 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1132 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1135 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1136 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1141 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1162 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1182 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1183 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1230 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1233 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1235 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1239 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1241 := (m.upC 23 1 [21, 31, 7] (by decide))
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
  have Z1307 := (m.sepC 25 (by decide))
  have Z1318 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1324 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.pinC 26 0 (by decide))
  have Z1361 := (m.pinC 26 1 (by decide))
  have Z1363 := (m.upC 26 0 [27, 30] (by decide))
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
  have Z1392 := (m.upC 26 1 [10, 58] (by decide))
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
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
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
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1570 := (m.upC 30 0 [26, 22, 14] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1622 := (m.upC 31 0 [29, 15, 63] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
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
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
  have Z1881 := (m.upC 36 0 [38, 4] (by decide))
  have Z1882 := (m.upC 36 0 [32, 44] (by decide))
  have Z1883 := (m.upC 36 0 [32, 52] (by decide))
  have Z1885 := (m.upC 36 0 [44, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
  have Z1893 := (m.upC 36 1 [37, 4] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1896 := (m.upC 36 1 [38, 52] (by decide))
  have Z1897 := (m.upC 36 1 [38, 4] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1902 := (m.upC 36 1 [44, 4] (by decide))
  have Z1903 := (m.upC 36 1 [52, 4] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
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
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1986 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2130 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2175 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2209 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2247 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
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
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2436 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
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
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2545 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2556 := (m.upC 49 0 [51, 57, 17] (by decide))
  have Z2559 := (m.upC 49 0 [53, 57, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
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
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2587 := (m.upC 49 1 [57, 33, 17] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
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
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2720 := (m.upC 52 0 [60, 36, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2734 := (m.upC 52 1 [53, 60, 36] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2740 := (m.upC 52 1 [54, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2827 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2854 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2861 := (m.upC 55 0 [54, 53, 63] (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2867 := (m.upC 55 0 [54, 63, 39] (by decide))
  have Z2870 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2873 := (m.upC 55 0 [53, 63, 39] (by decide))
  have Z2876 := (m.upC 55 0 [51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58] (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2948 := (m.upC 57 0 [56, 59, 49] (by decide))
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
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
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
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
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
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3240 := (m.upC 62 1 [63, 60, 46] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3275 := (m.upC 63 0 [61, 59, 55] (by decide))
  have Z3277 := (m.upC 63 0 [61, 59, 31] (by decide))
  have Z3279 := (m.upC 63 0 [61, 55, 31] (by decide))
  have Z3281 := (m.upC 63 0 [59, 55, 47] (by decide))
  have Z3282 := (m.upC 63 0 [59, 55, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
  have Z3284 := (m.upC 63 0 [55, 47, 31] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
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
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3951 := (m.poolC true [49] [4, 32] 1 0 (by decide))
  have Z4050 := (m.poolC true [11, 13] [4] 1 0 (by decide))
  have Z4054 := (m.poolC true [11, 14] [4] 1 0 (by decide))
  have Z4066 := (m.poolC true [11, 22] [4] 1 0 (by decide))
  have Z4071 := (m.poolC true [11, 25] [32] 0 0 (by decide))
  have Z4074 := (m.poolC true [11, 28] [4] 1 0 (by decide))
  have Z4075 := (m.poolC true [11, 28] [32] 0 0 (by decide))
  have Z4078 := (m.poolC true [11, 31] [4] 1 0 (by decide))
  have Z4082 := (m.poolC true [11, 35] [4] 1 0 (by decide))
  have Z4098 := (m.poolC true [11, 49] [4] 1 0 (by decide))
  have Z4102 := (m.poolC true [11, 50] [4] 1 0 (by decide))
  have Z4105 := (m.poolC true [11, 55] [4] 0 0 (by decide))
  have Z4138 := (m.poolC true [13, 25] [4] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [4] 1 0 (by decide))
  have Z4150 := (m.poolC true [13, 35] [4] 1 0 (by decide))
  have Z4154 := (m.poolC true [13, 41] [4] 1 0 (by decide))
  have Z4158 := (m.poolC true [13, 42] [4] 1 0 (by decide))
  have Z4166 := (m.poolC true [13, 49] [4] 1 0 (by decide))
  have Z4174 := (m.poolC true [13, 55] [4] 1 0 (by decide))
  have Z4178 := (m.poolC true [13, 59] [4] 1 0 (by decide))
  have Z4206 := (m.poolC true [14, 28] [4] 1 0 (by decide))
  have Z4210 := (m.poolC true [14, 31] [4] 1 0 (by decide))
  have Z4214 := (m.poolC true [14, 35] [4] 1 0 (by decide))
  have Z4230 := (m.poolC true [14, 49] [4] 1 0 (by decide))
  have Z4250 := (m.poolC true [14, 62] [4] 1 0 (by decide))
  have Z4266 := (m.poolC true [19, 28] [4] 1 0 (by decide))
  have Z4290 := (m.poolC true [19, 49] [4] 1 0 (by decide))
  have Z4318 := (m.poolC true [21, 25] [4] 1 0 (by decide))
  have Z4322 := (m.poolC true [21, 28] [4] 1 0 (by decide))
  have Z4346 := (m.poolC true [21, 49] [4] 1 0 (by decide))
  have Z4358 := (m.poolC true [21, 59] [4] 1 0 (by decide))
  have Z4390 := (m.poolC true [22, 42] [4] 1 0 (by decide))
  have Z4398 := (m.poolC true [22, 49] [4] 1 0 (by decide))
  have Z4422 := (m.poolC true [25, 28] [4] 1 0 (by decide))
  have Z4446 := (m.poolC true [25, 49] [4] 1 0 (by decide))
  have Z4470 := (m.poolC true [28, 31] [4] 1 0 (by decide))
  have Z4474 := (m.poolC true [28, 35] [4] 1 0 (by decide))
  have Z4475 := (m.poolC true [28, 35] [32] 0 0 (by decide))
  have Z4490 := (m.poolC true [28, 49] [4] 1 0 (by decide))
  have Z4498 := (m.poolC true [28, 55] [4] 1 0 (by decide))
  have Z4502 := (m.poolC true [28, 59] [4] 1 0 (by decide))
  have Z4530 := (m.poolC true [31, 49] [4] 1 0 (by decide))
  have Z4538 := (m.poolC true [31, 55] [4] 1 0 (by decide))
  have Z4542 := (m.poolC true [31, 59] [4] 1 0 (by decide))
  have Z4546 := (m.poolC true [31, 61] [4] 1 0 (by decide))
  have Z4566 := (m.poolC true [35, 49] [4] 1 0 (by decide))
  have Z4578 := (m.poolC true [35, 59] [4] 1 0 (by decide))
  have Z4586 := (m.poolC true [35, 62] [4] 1 0 (by decide))
  have Z4598 := (m.poolC true [41, 49] [4] 1 0 (by decide))
  have Z4626 := (m.poolC true [42, 49] [4] 1 0 (by decide))
  have Z4674 := (m.poolC true [49, 50] [4] 1 0 (by decide))
  have Z4678 := (m.poolC true [49, 55] [4] 1 0 (by decide))
  have Z4682 := (m.poolC true [49, 59] [4] 1 0 (by decide))
  have Z4686 := (m.poolC true [49, 61] [4] 1 0 (by decide))
  have Z4690 := (m.poolC true [49, 62] [4] 1 0 (by decide))
  have Z4694 := (m.poolC true [50, 55] [4] 1 0 (by decide))
  have Z4710 := (m.poolC true [55, 59] [4] 1 0 (by decide))
  have Z4714 := (m.poolC true [55, 61] [4] 1 0 (by decide))
  have Z4722 := (m.poolC true [59, 61] [4] 1 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 35, 42] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [24] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [58] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 15] [24] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 15] [58] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 39] [24] 1 0 (by decide))
  have Z5999 := (m.poolC false [3, 39] [58] 0 0 (by decide))
  have Z6000 := (m.poolC false [3, 39] [58] 0 1 (by decide))
  have Z6021 := (m.poolC false [3, 54] [24] 0 0 (by decide))
  have Z6027 := (m.poolC false [3, 63] [58] 0 0 (by decide))
  have Z6030 := (m.poolC false [5, 6] [24] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 6] [58] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 12] [24] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 12] [58] 0 1 (by decide))
  have Z6041 := (m.poolC false [5, 15] [24] 0 0 (by decide))
  have Z6042 := (m.poolC false [5, 15] [24] 1 0 (by decide))
  have Z6043 := (m.poolC false [5, 15] [58] 0 0 (by decide))
  have Z6044 := (m.poolC false [5, 15] [58] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [24] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [58] 0 1 (by decide))
  have Z6049 := (m.poolC false [5, 20] [24] 0 0 (by decide))
  have Z6050 := (m.poolC false [5, 20] [24] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 20] [58] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 29] [24] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 29] [58] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [24] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [58] 0 1 (by decide))
  have Z6069 := (m.poolC false [5, 39] [24] 0 0 (by decide))
  have Z6070 := (m.poolC false [5, 39] [24] 1 0 (by decide))
  have Z6071 := (m.poolC false [5, 39] [58] 0 0 (by decide))
  have Z6072 := (m.poolC false [5, 39] [58] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 45] [24] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 45] [58] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 46] [24] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 46] [58] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 51] [24] 1 0 (by decide))
  have Z6090 := (m.poolC false [5, 53] [24] 1 0 (by decide))
  have Z6093 := (m.poolC false [5, 54] [24] 0 0 (by decide))
  have Z6094 := (m.poolC false [5, 54] [24] 1 0 (by decide))
  have Z6095 := (m.poolC false [5, 54] [58] 0 0 (by decide))
  have Z6096 := (m.poolC false [5, 54] [58] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 63] [24] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 63] [58] 0 1 (by decide))
  have Z6110 := (m.poolC false [6, 15] [24] 1 0 (by decide))
  have Z6111 := (m.poolC false [6, 15] [58] 0 0 (by decide))
  have Z6112 := (m.poolC false [6, 15] [58] 0 1 (by decide))
  have Z6138 := (m.poolC false [6, 39] [24] 1 0 (by decide))
  have Z6140 := (m.poolC false [6, 39] [58] 0 1 (by decide))
  have Z6161 := (m.poolC false [6, 54] [24] 0 0 (by decide))
  have Z6234 := (m.poolC false [12, 15] [24] 1 0 (by decide))
  have Z6236 := (m.poolC false [12, 15] [58] 0 1 (by decide))
  have Z6262 := (m.poolC false [12, 39] [24] 1 0 (by decide))
  have Z6264 := (m.poolC false [12, 39] [58] 0 1 (by decide))
  have Z6293 := (m.poolC false [15, 17] [24] 0 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [24] 1 0 (by decide))
  have Z6295 := (m.poolC false [15, 17] [58] 0 0 (by decide))
  have Z6296 := (m.poolC false [15, 17] [58] 0 1 (by decide))
  have Z6298 := (m.poolC false [15, 20] [24] 1 0 (by decide))
  have Z6306 := (m.poolC false [15, 29] [24] 1 0 (by decide))
  have Z6308 := (m.poolC false [15, 29] [58] 0 1 (by decide))
  have Z6313 := (m.poolC false [15, 34] [24] 0 0 (by decide))
  have Z6315 := (m.poolC false [15, 34] [58] 0 0 (by decide))
  have Z6316 := (m.poolC false [15, 34] [58] 0 1 (by decide))
  have Z6318 := (m.poolC false [15, 39] [24] 1 0 (by decide))
  have Z6320 := (m.poolC false [15, 39] [58] 0 1 (by decide))
  have Z6325 := (m.poolC false [15, 45] [24] 0 0 (by decide))
  have Z6326 := (m.poolC false [15, 45] [24] 1 0 (by decide))
  have Z6327 := (m.poolC false [15, 45] [58] 0 0 (by decide))
  have Z6328 := (m.poolC false [15, 45] [58] 0 1 (by decide))
  have Z6330 := (m.poolC false [15, 46] [24] 1 0 (by decide))
  have Z6331 := (m.poolC false [15, 46] [58] 0 0 (by decide))
  have Z6333 := (m.poolC false [15, 51] [24] 0 0 (by decide))
  have Z6334 := (m.poolC false [15, 51] [24] 1 0 (by decide))
  have Z6336 := (m.poolC false [15, 51] [58] 0 1 (by decide))
  have Z6338 := (m.poolC false [15, 53] [24] 1 0 (by decide))
  have Z6340 := (m.poolC false [15, 53] [58] 0 1 (by decide))
  have Z6341 := (m.poolC false [15, 54] [24] 0 0 (by decide))
  have Z6342 := (m.poolC false [15, 54] [24] 1 0 (by decide))
  have Z6344 := (m.poolC false [15, 54] [58] 0 1 (by decide))
  have Z6346 := (m.poolC false [15, 63] [24] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 39] [24] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 53] [58] 0 1 (by decide))
  have Z6393 := (m.poolC false [17, 54] [24] 0 0 (by decide))
  have Z6418 := (m.poolC false [20, 39] [24] 1 0 (by decide))
  have Z6441 := (m.poolC false [20, 54] [24] 0 0 (by decide))
  have Z6502 := (m.poolC false [29, 39] [24] 1 0 (by decide))
  have Z6504 := (m.poolC false [29, 39] [58] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 39] [24] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 39] [58] 0 1 (by decide))
  have Z6593 := (m.poolC false [34, 54] [24] 0 0 (by decide))
  have Z6606 := (m.poolC false [39, 45] [24] 1 0 (by decide))
  have Z6608 := (m.poolC false [39, 45] [58] 0 1 (by decide))
  have Z6614 := (m.poolC false [39, 51] [24] 1 0 (by decide))
  have Z6616 := (m.poolC false [39, 51] [58] 0 1 (by decide))
  have Z6618 := (m.poolC false [39, 53] [24] 1 0 (by decide))
  have Z6621 := (m.poolC false [39, 54] [24] 0 0 (by decide))
  have Z6693 := (m.poolC false [51, 54] [24] 0 0 (by decide))
  have Z6694 := (m.poolC false [51, 54] [24] 1 0 (by decide))
  have Z6701 := (m.poolC false [53, 54] [24] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 46] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 20] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 29] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 45] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 45] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 45] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 12] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 6, 20] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 45] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 46] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 29] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 63] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 46] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 20, 45] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 20, 46] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 20, 63] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 29, 34] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 29, 46] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 54] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 45] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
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
  have Z7034 := (m.poolC false [5, 53, 54] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 54, 63] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 12, 15] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 12, 20] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 12, 39] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 12, 45] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 12, 51] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 12, 53] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 12, 54] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 15, 20] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 15, 34] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [6, 15, 46] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 15, 53] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 45] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [6, 20, 29] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 20, 39] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 20, 45] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [6, 20, 51] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [6, 20, 53] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 29, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 29, 45] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [6, 29, 51] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 39] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 45] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 39, 45] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 39, 46] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 39, 53] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 45, 51] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [6, 46, 51] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 53] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 54] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [12, 15, 63] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [12, 17, 39] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [12, 17, 51] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [12, 17, 53] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [12, 20, 39] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [12, 20, 53] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [12, 29, 39] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [12, 39, 45] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [12, 39, 53] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 39, 54] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 45, 51] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 46, 54] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 51, 53] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [12, 51, 63] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 45] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 46] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 54] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 20, 34] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 20, 39] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 20, 45] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 20, 46] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 20, 51] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 20, 53] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 20, 54] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 29, 34] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 29, 46] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 29, 53] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 29, 54] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 34, 45] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 34, 53] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 34, 54] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 45, 51] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 45, 53] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 45, 54] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 46, 53] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 46, 54] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 46, 63] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 53, 54] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 53, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 54, 63] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 45] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 46] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 63] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 39, 46] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 46, 51] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [20, 29, 63] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [20, 39, 45] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [20, 45, 51] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [20, 51, 63] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [29, 34, 39] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [29, 39, 46] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [29, 39, 54] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 45, 46] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 45, 51] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 45, 63] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 46, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 45, 46] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [39, 45, 51] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [39, 45, 53] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [39, 45, 54] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 45, 63] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 46, 63] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [45, 46, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  intro h6 h8 h10 h24 h36 h38 h44 h48 h72 h74 h85 h88 h98 h108 h120
  have u6 := negOk (f:=f) (i:=6) (fun eq => h6 ((cell (p:=z) (x:=5) (s:=0) (by decide) (by decide)).mp eq))
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u10 := posOk (f:=f) (i:=10) ((cell (p:=z) (x:=9) (s:=0) (by decide) (by decide)).mpr h10)
  have u24 := negOk (f:=f) (i:=24) (fun eq => h24 ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := negOk (f:=f) (i:=36) (fun eq => h36 ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u48 := posOk (f:=f) (i:=48) ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mpr h48)
  have u72 := posOk (f:=f) (i:=72) ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mpr h72)
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u98 := posOk (f:=f) (i:=98) ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mpr h98)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u27 := Z1360
  have u91 := Z1361
  have u34 := (R u98 Z1712 98)
  have u37 := Z1871
  have u101 := Z1872
  have u112 := (R u48 Z2435 48)
  have u57 := Z2912
  have u121 := Z2913
  have u97 := (R u101 (R u98 (R u65 Z1692 65) 98) 101)
  have good : Claims4 f s22266 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z4915,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z1053,(R Z6887 u6 6),Z1053,Z1053⟩,(R u121 Z2106 121),Z3096⟩,⟨⟨Z300,(R Z5381 u36 36),Z300,Z300⟩,⟨(R u91 Z1382 91),(R Z7007 u6 6),(R u91 Z1382 91),(R u91 Z1382 91)⟩,(R u48 (R u44 Z2436 44) 48),(R u48 Z3281 48)⟩,⟨⟨Z637,(R Z6041 u6 6),Z637,Z637⟩,⟨Z1535,Z7163,Z1535,Z1535⟩,Z2647,Z3574⟩,⟨⟨(R u48 Z793 48),Z6344,(R u48 Z793 48),(R u48 Z793 48)⟩,⟨(R u98 Z1845 98),Z7474,(R u98 Z1845 98),(R u98 Z1845 98)⟩,(R Z2855 u120 120),Z4054⟩⟩,⟨⟨⟨(R u65 Z26 65),Z4964,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u88 Z1137 88),(R Z6926 u6 6),(R u88 Z1137 88),(R u88 Z1137 88)⟩,(R Z2221 u108 108),(R u121 Z3144 121)⟩,⟨⟨(R u88 (R u72 Z393 72) 88),Z5462,(R u88 (R u72 Z393 72) 88),(R u88 (R u72 Z393 72) 88)⟩,⟨(R u27 Z1401 27),(R Z7030 u6 6),(R u27 Z1401 27),(R u27 Z1401 27)⟩,(R u48 (R u44 Z2454 44) 48),Z3323⟩,⟨⟨Z675,(R Z6072 u6 6),Z675,Z675⟩,⟨(R u27 Z1560 27),(R Z7329 u85 85),(R u27 Z1560 27),(R u27 Z1560 27)⟩,Z2681,Z3661⟩,⟨⟨Z898,Z6618,Z898,Z898⟩,⟨(R (R u37 Z1888 37) u38 38),Z7533,(R (R u37 Z1888 37) u38 38),(R (R u37 Z1888 37) u38 38)⟩,(R u57 Z2923 57),(R Z4174 u120 120)⟩⟩,⟨⟨⟨(R u1 Z89 1),(R (R Z5017 u36 36) u120 120),(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R u88 (R u72 Z1230 72) 88),(R (R Z6946 u6 6) u85 85),(R u88 (R u72 Z1230 72) 88),(R u88 (R u72 Z1230 72) 88)⟩,(R u101 Z2307 101),Z3196⟩,⟨⟨(R u10 Z466 10),(R Z5703 u120 120),(R u10 Z466 10),(R u10 Z466 10)⟩,⟨Z1456,Z7071,Z1456,Z1456⟩,Z2568,Z3388⟩,⟨⟨Z717,Z6138,Z717,Z717⟩,⟨(R Z1631 u24 24),Z7406,(R Z1631 u24 24),(R Z1631 u24 24)⟩,(R u101 Z2734 101),Z3799⟩,⟨⟨Z933,(R Z6728 u6 6),Z933,Z933⟩,⟨(R u101 (R u98 Z1937 98) 101),(R Z7585 u85 85),(R u101 (R u98 Z1937 98) 101),(R u101 (R u98 Z1937 98) 101)⟩,(R u57 Z2947 57),Z4446⟩⟩,⟨⟨⟨(R Z165 u36 36),Z5116,(R Z165 u36 36),(R Z165 u36 36)⟩,⟨Z1318,(R (R Z6968 u6 6) u85 85),Z1318,Z1318⟩,(R Z2377 u112 112),Z3240⟩,⟨⟨(R u91 Z558 91),Z5854,(R u91 Z558 91),(R u91 Z558 91)⟩,⟨Z1506,(R Z7103 u85 85),Z1506,Z1506⟩,Z2594,Z3491⟩,⟨⟨Z759,Z6316,Z759,Z759⟩,⟨(R u98 (R Z1760 u97 97) 98),Z7440,(R u98 (R Z1760 u97 97) 98),(R u98 (R Z1760 u97 97) 98)⟩,(R Z2803 u120 120),Z3859⟩,⟨⟨Z1005,Z6791,Z1005,Z1005⟩,⟨(R u101 Z1986 101),Z7772,(R u101 Z1986 101),(R u101 Z1986 101)⟩,(R u121 Z2982 121),Z4674⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),(R Z4927 u36 36),(R u1 Z10 1),(R u1 Z10 1)⟩,⟨Z1067,(R Z6893 u6 6),Z1067,Z1067⟩,(R u44 (R u10 Z2130 10) 44),(R Z3103 u108 108)⟩,⟨⟨Z326,Z5403,Z326,Z326⟩,⟨(R u91 Z1387 91),(R Z7012 u6 6),(R u91 Z1387 91),(R u91 Z1387 91)⟩,(R u48 (R u44 Z2441 44) 48),Z3291⟩,⟨⟨Z643,(R Z6046 u6 6),Z643,Z643⟩,⟨Z1543,Z7296,Z1543,Z1543⟩,Z2652,Z3599⟩,⟨⟨(R u72 Z808 72),Z6393,(R u72 Z808 72),(R u72 Z808 72)⟩,⟨Z1851,Z7479,Z1851,Z1851⟩,Z2860,Z4075⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u97 97),(R Z4981 u36 36),(R (R u65 Z34 65) u97 97),(R (R u65 Z34 65) u97 97)⟩,⟨(R Z1146 u85 85),(R Z6931 u6 6),(R Z1146 u85 85),(R Z1146 u85 85)⟩,(R u44 Z2233 44),Z3158⟩,⟨⟨(R u88 (R u72 Z399 72) 88),Z5587,(R u88 (R u72 Z399 72) 88),(R u88 (R u72 Z399 72) 88)⟩,⟨(R u91 Z1421 91),(R Z7034 u6 6),(R u91 Z1421 91),(R u91 Z1421 91)⟩,(R u121 Z2523 121),Z3339⟩,⟨⟨(R u10 Z683 10),(R Z6084 u6 6),(R u10 Z683 10),(R u10 Z683 10)⟩,⟨(R u91 Z1585 91),Z7372,(R u91 Z1585 91),(R u91 Z1585 91)⟩,Z2693,Z3668⟩,⟨⟨Z906,Z6701,Z906,Z906⟩,⟨(R u101 Z1893 101),Z7541,(R u101 Z1893 101),(R u101 Z1893 101)⟩,(R u121 Z2932 121),(R Z4214 u36 36)⟩⟩,⟨⟨⟨(R u1 Z101 1),(R Z5025 u120 120),(R u1 Z101 1),(R u1 Z101 1)⟩,⟨(R u88 (R u72 Z1241 72) 88),(R Z6953 u6 6),(R u88 (R u72 Z1241 72) 88),(R u88 (R u72 Z1241 72) 88)⟩,(R u101 Z2316 101),Z3200⟩,⟨⟨(R u10 Z481 10),(R Z5760 u36 36),(R u10 Z481 10),(R u10 Z481 10)⟩,⟨Z1483,Z7077,Z1483,Z1483⟩,Z2574,Z3415⟩,⟨⟨Z721,Z6236,Z721,Z721⟩,⟨(R u88 Z1647 88),Z7410,(R u88 Z1647 88),(R u88 Z1647 88)⟩,Z2753,Z3816⟩,⟨⟨(R u27 Z945 27),Z6740,(R u27 Z945 27),(R u27 Z945 27)⟩,⟨(R u101 Z1941 101),(R Z7608 u85 85),(R u101 Z1941 101),(R u101 Z1941 101)⟩,(R u57 Z2952 57),Z4490⟩⟩,⟨⟨⟨(R u72 Z185 72),(R Z5156 u36 36),(R u72 Z185 72),(R u72 Z185 72)⟩,⟨Z1351,(R Z6984 u6 6),Z1351,Z1351⟩,(R Z2381 u112 112),Z3251⟩,⟨⟨(R u44 (R u10 Z578 10) 44),(R Z5956 u6 6),(R u44 (R u10 Z578 10) 44),(R u44 (R u10 Z578 10) 44)⟩,⟨Z1511,Z7122,Z1511,Z1511⟩,Z2623,Z3510⟩,⟨⟨Z770,Z6326,Z770,Z770⟩,⟨(R Z1786 u36 36),Z7453,(R Z1786 u36 36),(R Z1786 u36 36)⟩,Z2811,Z3864⟩,⟨⟨(R u88 Z1016 88),(R Z6810 u85 85),(R u88 Z1016 88),(R u88 Z1016 88)⟩,⟨(R u101 Z1997 101),Z7790,(R u101 Z1997 101),(R u101 Z1997 101)⟩,(R u57 (R u27 Z3015 27) 57),Z4690⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R Z4948 u120 120),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z1102,(R Z6898 u6 6),Z1102,Z1102⟩,Z2170,(R u57 Z3118 57)⟩,⟨⟨(R u72 Z383 72),Z5409,(R u72 Z383 72),(R u72 Z383 72)⟩,⟨(R u91 Z1392 91),(R Z7022 u6 6),(R u91 Z1392 91),(R u91 Z1392 91)⟩,(R u48 (R u44 Z2446 44) 48),(R Z3312 u120 120)⟩,⟨⟨Z665,(R (R Z6052 u6 6) u85 85),Z665,Z665⟩,⟨Z1547,Z7303,Z1547,Z1547⟩,Z2660,Z3616⟩,⟨⟨(R u1 Z836 1),Z6504,(R u1 Z836 1),(R u1 Z836 1)⟩,⟨(R u98 Z1860 98),Z7483,(R u98 Z1860 98),(R u98 Z1860 98)⟩,Z2867,Z4102⟩⟩,⟨⟨⟨(R u10 (R u1 Z43 1) 10),Z4988,(R u10 (R u1 Z43 1) 10),(R u10 (R u1 Z43 1) 10)⟩,⟨Z1164,(R Z6937 u6 6),Z1164,Z1164⟩,(R u48 (R u44 Z2242 44) 48),Z3180⟩,⟨⟨(R u10 (R u1 Z411 1) 10),Z5606,(R u10 (R u1 Z411 1) 10),(R u10 (R u1 Z411 1) 10)⟩,⟨(R u91 Z1427 91),(R Z7055 u85 85),(R u91 Z1427 91),(R u91 Z1427 91)⟩,(R Z2537 u97 97),Z3353⟩,⟨⟨Z699,(R Z6094 u6 6),Z699,Z699⟩,⟨(R u91 Z1592 91),Z7384,(R u91 Z1592 91),(R u91 Z1592 91)⟩,(R Z2699 u120 120),Z3691⟩,⟨⟨Z918,(R Z6717 u6 6),Z918,Z918⟩,⟨(R u101 Z1901 101),Z7545,(R u101 Z1901 101),(R u101 Z1901 101)⟩,(R u121 Z2937 121),Z4290⟩⟩,⟨⟨⟨(R u65 Z127 65),(R Z5063 u36 36),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R u57 (R u27 Z1267 27) 57),(R Z6957 u6 6),(R u57 (R u27 Z1267 27) 57),(R u57 (R u27 Z1267 27) 57)⟩,Z2325,Z3204⟩,⟨⟨(R u27 Z518 27),(R Z5780 u36 36),(R u27 Z518 27),(R u27 Z518 27)⟩,⟨(R Z1498 u85 85),Z7081,(R Z1498 u85 85),(R Z1498 u85 85)⟩,Z2580,Z3445⟩,⟨⟨Z728,Z6294,Z728,Z728⟩,⟨Z1655,(R Z7418 u85 85),Z1655,Z1655⟩,(R Z2776 u38 38),Z3825⟩,⟨⟨(R u91 Z977 91),(R Z6780 u85 85),(R u91 Z977 91),(R u91 Z977 91)⟩,⟨(R u37 Z1962 37),Z7697,(R u37 Z1962 37),(R u37 Z1962 37)⟩,(R u121 Z2974 121),(R Z4538 u120 120)⟩⟩,⟨⟨⟨(R u37 (R u1 Z207 1) 37),(R Z5276 u36 36),(R u37 (R u1 Z207 1) 37),(R u37 (R u1 Z207 1) 37)⟩,⟨(R Z1357 u74 74),(R Z6989 u6 6),(R Z1357 u74 74),(R Z1357 u74 74)⟩,Z2395,Z3264⟩,⟨⟨(R (R Z613 u74 74) u108 108),Z5999,(R (R Z613 u74 74) u108 108),(R (R Z613 u74 74) u108 108)⟩,⟨Z1515,Z7139,Z1515,Z1515⟩,Z2632,Z3521⟩,⟨⟨Z774,Z6331,Z774,Z774⟩,⟨Z1800,Z7458,Z1800,Z1800⟩,Z2829,Z3875⟩,⟨⟨(R u88 Z1028 88),Z6851,(R u88 Z1028 88),(R u88 Z1028 88)⟩,⟨Z2011,Z7806,Z2011,Z2011⟩,(R u121 (R u91 Z3041 91) 121),Z4722⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4957,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u88 Z1133 88),(R Z6918 u6 6),(R u88 Z1133 88),(R u88 Z1133 88)⟩,Z2214,(R u121 Z3137 121)⟩,⟨⟨(R u88 (R u72 Z389 72) 88),(R Z5433 u36 36),(R u88 (R u72 Z389 72) 88),(R u88 (R u72 Z389 72) 88)⟩,⟨(R u27 Z1396 27),(R Z7026 u6 6),(R u27 Z1396 27),(R u27 Z1396 27)⟩,(R u48 Z2450 48),(R (R Z3316 u112 112) u120 120)⟩,⟨⟨Z670,(R Z6068 u6 6),Z670,Z670⟩,⟨Z1553,Z7312,Z1553,Z1553⟩,(R Z2670 u36 36),Z3644⟩,⟨⟨Z883,Z6606,Z883,Z883⟩,⟨(R u37 Z1881 37),Z7488,(R u37 Z1881 37),(R u37 Z1881 37)⟩,Z2876,(R Z4150 u36 36)⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z5008 u120 120),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u88 Z1183 88),(R Z6942 u6 6),(R u88 Z1183 88),(R u88 Z1183 88)⟩,(R u37 Z2285 37),Z3192⟩,⟨⟨(R u65 Z443 65),(R Z5648 u120 120),(R u65 Z443 65),(R u65 Z443 65)⟩,⟨Z1446,Z7065,Z1446,Z1446⟩,Z2554,Z3382⟩,⟨⟨Z706,(R Z6100 u6 6),Z706,Z706⟩,⟨Z1622,Z7400,Z1622,Z1622⟩,(R u37 Z2716 37),Z3739⟩,⟨⟨Z929,(R Z6723 u6 6),Z929,Z929⟩,⟨(R u101 (R u98 Z1932 98) 101),Z7562,(R u101 (R u98 Z1932 98) 101),(R u101 (R u98 Z1932 98) 101)⟩,(R u121 Z2942 121),Z4358⟩⟩,⟨⟨⟨Z141,Z5089,Z141,Z141⟩,⟨(R u121 (R u91 Z1293 91) 121),(R (R Z6963 u6 6) u85 85),(R u121 (R u91 Z1293 91) 121),(R u121 (R u91 Z1293 91) 121)⟩,Z2361,Z3211⟩,⟨⟨(R u91 Z546 91),(R Z5787 u36 36),(R u91 Z546 91),(R u91 Z546 91)⟩,⟨Z1502,Z7092,Z1502,Z1502⟩,(R u98 Z2584 98),Z3469⟩,⟨⟨Z751,Z6306,Z751,Z751⟩,⟨(R u98 Z1752 98),Z7435,(R u98 Z1752 98),(R u98 Z1752 98)⟩,Z2788,Z3830⟩,⟨⟨Z989,Z6787,Z989,Z989⟩,⟨(R u37 Z1972 37),Z7709,(R u37 Z1972 37),(R u37 Z1972 37)⟩,(R u121 Z2978 121),(R Z4578 u36 36)⟩⟩,⟨⟨⟨(R u101 (R u65 Z233 65) 101),(R Z5353 u36 36),(R u101 (R u65 Z233 65) 101),(R u101 (R u65 Z233 65) 101)⟩,⟨(R u91 Z1378 91),(R Z7003 u6 6),(R u91 Z1378 91),(R u91 Z1378 91)⟩,(R Z2429 u112 112),(R u48 Z3274 48)⟩,⟨⟨(R (R Z617 u74 74) u108 108),(R Z6030 u6 6),(R (R Z617 u74 74) u108 108),(R (R Z617 u74 74) u108 108)⟩,⟨Z1521,Z7149,Z1521,Z1521⟩,Z2642,Z3539⟩,⟨⟨Z778,Z6338,Z778,Z778⟩,⟨(R Z1813 u97 97),Z7463,(R Z1813 u97 97),(R Z1813 u97 97)⟩,Z2847,Z3883⟩,⟨⟨(R u88 Z1033 88),Z6860,(R u88 Z1033 88),(R u88 Z1033 88)⟩,⟨(R u57 Z2083 57),Z7836,(R u57 Z2083 57),(R u57 Z2083 57)⟩,(R u44 Z3072 44),Z4908⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R Z4917 u120 120),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z1063,(R (R Z6888 u6 6) u85 85),Z1063,Z1063⟩,(R u121 Z2109 121),(R Z3099 u108 108)⟩,⟨⟨(R Z322 u8 8),Z5382,(R Z322 u8 8),(R Z322 u8 8)⟩,⟨(R u91 Z1383 91),(R Z7008 u6 6),(R u91 Z1383 91),(R u91 Z1383 91)⟩,(R u48 Z2437 48),Z3282⟩,⟨⟨Z639,(R Z6042 u6 6),Z639,Z639⟩,⟨Z1536,Z7167,Z1536,Z1536⟩,Z2648,Z3575⟩,⟨⟨(R u48 Z796 48),Z6346,(R u48 Z796 48),(R u48 Z796 48)⟩,⟨(R u98 Z1847 98),Z7475,(R u98 Z1847 98),(R u98 Z1847 98)⟩,(R Z2856 u120 120),Z4066⟩⟩,⟨⟨⟨(R u65 Z28 65),Z4966,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1138,(R Z6927 u6 6),Z1138,Z1138⟩,(R u48 (R u44 Z2224 44) 48),(R u121 Z3149 121)⟩,⟨⟨(R u88 (R u72 Z395 72) 88),(R Z5472 u36 36),(R u88 (R u72 Z395 72) 88),(R u88 (R u72 Z395 72) 88)⟩,⟨(R u27 Z1402 27),(R Z7031 u6 6),(R u27 Z1402 27),(R u27 Z1402 27)⟩,(R u48 Z2455 48),Z3325⟩,⟨⟨(R u10 Z677 10),(R Z6078 u6 6),(R u10 Z677 10),(R u10 Z677 10)⟩,⟨(R u27 Z1570 27),Z7345,(R u27 Z1570 27),(R u27 Z1570 27)⟩,Z2682,Z3663⟩,⟨⟨Z901,Z6621,Z901,Z901⟩,⟨(R u101 Z1889 101),Z7534,(R u101 Z1889 101),(R u101 Z1889 101)⟩,(R u57 Z2929 57),Z4178⟩⟩,⟨⟨⟨(R u1 Z90 1),(R Z5019 u36 36),(R u1 Z90 1),(R u1 Z90 1)⟩,⟨(R u88 (R u72 Z1233 72) 88),(R Z6948 u6 6),(R u88 (R u72 Z1233 72) 88),(R u88 (R u72 Z1233 72) 88)⟩,(R u101 Z2310 101),Z3197⟩,⟨⟨(R u10 Z471 10),(R Z5714 u36 36),(R u10 Z471 10),(R u10 Z471 10)⟩,⟨Z1469,Z7073,Z1469,Z1469⟩,(R u98 Z2570 98),Z3390⟩,⟨⟨(R Z718 u74 74),Z6140,(R Z718 u74 74),(R Z718 u74 74)⟩,⟨(R Z1632 u24 24),Z7407,(R Z1632 u24 24),(R Z1632 u24 24)⟩,(R u101 Z2738 101),Z3810⟩,⟨⟨Z934,(R Z6729 u6 6),Z934,Z934⟩,⟨(R u101 (R u98 Z1938 98) 101),(R Z7587 u85 85),(R u101 (R u98 Z1938 98) 101),(R u101 (R u98 Z1938 98) 101)⟩,(R u57 Z2948 57),Z4470⟩⟩,⟨⟨⟨(R (R Z167 u8 8) u36 36),Z5127,(R (R Z167 u8 8) u36 36),(R (R Z167 u8 8) u36 36)⟩,⟨(R u10 Z1324 10),(R (R Z6969 u6 6) u85 85),(R u10 Z1324 10),(R u10 Z1324 10)⟩,(R Z2378 u112 112),Z3245⟩,⟨⟨Z560,(R Z5857 u120 120),Z560,Z560⟩,⟨Z1507,(R Z7104 u85 85),Z1507,Z1507⟩,Z2600,Z3495⟩,⟨⟨Z760,Z6318,Z760,Z760⟩,⟨(R u98 (R Z1761 u97 97) 98),Z7441,(R u98 (R Z1761 u97 97) 98),(R u98 (R Z1761 u97 97) 98)⟩,Z2804,Z3860⟩,⟨⟨Z1009,Z6792,Z1009,Z1009⟩,⟨(R u101 Z1987 101),Z7782,(R u101 Z1987 101),(R u101 Z1987 101)⟩,(R u57 (R u27 Z3003 27) 57),(R Z4678 u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),(R Z4933 u120 120),(R u1 Z11 1),(R u1 Z11 1)⟩,⟨Z1068,(R Z6895 u6 6),Z1068,Z1068⟩,(R u98 Z2148 98),(R u57 Z3106 57)⟩,⟨⟨(R u72 Z334 72),(R Z5404 u120 120),(R u72 Z334 72),(R u72 Z334 72)⟩,⟨(R u91 Z1388 91),(R Z7013 u6 6),(R u91 Z1388 91),(R u91 Z1388 91)⟩,(R u48 (R u44 Z2442 44) 48),Z3294⟩,⟨⟨Z644,(R Z6048 u6 6),Z644,Z644⟩,⟨Z1544,Z7299,Z1544,Z1544⟩,Z2654,Z3613⟩,⟨⟨(R u72 Z814 72),(R Z6418 u85 85),(R u72 Z814 72),(R u72 Z814 72)⟩,⟨Z1854,Z7480,Z1854,Z1854⟩,Z2861,Z4078⟩⟩,⟨⟨⟨Z35,Z4982,Z35,Z35⟩,⟨Z1148,(R Z6932 u6 6),Z1148,Z1148⟩,(R u48 (R u44 Z2235 44) 48),Z3173⟩,⟨⟨(R u72 Z401 72),(R Z5594 u120 120),(R u72 Z401 72),(R u72 Z401 72)⟩,⟨(R u91 Z1422 91),(R Z7035 u6 6),(R u91 Z1422 91),(R u91 Z1422 91)⟩,(R u121 Z2525 121),Z3341⟩,⟨⟨(R u10 Z684 10),(R Z6086 u6 6),(R u10 Z684 10),(R u10 Z684 10)⟩,⟨(R u91 Z1586 91),Z7373,(R u91 Z1586 91),(R u91 Z1586 91)⟩,(R Z2695 u120 120),Z3670⟩,⟨⟨Z907,(R Z6713 u6 6),Z907,Z907⟩,⟨(R u101 Z1895 101),Z7542,(R u101 Z1895 101),(R u101 Z1895 101)⟩,(R u121 Z2933 121),Z4230⟩⟩,⟨⟨⟨(R u65 Z118 65),Z5026,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R u88 (R u72 Z1244 72) 88),(R Z6954 u6 6),(R u88 (R u72 Z1244 72) 88),(R u88 (R u72 Z1244 72) 88)⟩,(R u101 Z2317 101),Z3201⟩,⟨⟨(R u10 Z482 10),(R Z5767 u36 36),(R u10 Z482 10),(R u10 Z482 10)⟩,⟨(R Z1494 u85 85),Z7078,(R Z1494 u85 85),(R Z1494 u85 85)⟩,(R u98 Z2577 98),Z3417⟩,⟨⟨(R Z723 u74 74),Z6262,(R Z723 u74 74),(R Z723 u74 74)⟩,⟨(R u88 Z1650 88),(R Z7414 u85 85),(R u88 Z1650 88),(R u88 Z1650 88)⟩,Z2764,Z3817⟩,⟨⟨(R u27 Z954 27),Z6764,(R u27 Z954 27),(R u27 Z954 27)⟩,⟨(R u37 Z1959 37),(R Z7609 u85 85),(R u37 Z1959 37),(R u37 Z1959 37)⟩,(R u57 Z2953 57),(R Z4498 u120 120)⟩⟩,⟨⟨⟨Z187,Z5210,Z187,Z187⟩,⟨(R Z1354 u74 74),(R Z6986 u6 6),(R Z1354 u74 74),(R Z1354 u74 74)⟩,Z2382,Z3257⟩,⟨⟨(R u44 (R u10 Z580 10) 44),Z5970,(R u44 (R u10 Z580 10) 44),(R u44 (R u10 Z580 10) 44)⟩,⟨Z1512,Z7124,Z1512,Z1512⟩,Z2626,Z3512⟩,⟨⟨Z771,Z6327,Z771,Z771⟩,⟨(R Z1787 u36 36),Z7455,(R Z1787 u36 36),(R Z1787 u36 36)⟩,Z2813,Z3866⟩,⟨⟨(R u88 Z1022 88),Z6831,(R u88 Z1022 88),(R u88 Z1022 88)⟩,⟨(R u101 Z1998 101),Z7803,(R u101 Z1998 101),(R u101 Z1998 101)⟩,(R u121 (R u91 Z3029 91) 121),(R Z4694 u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z4953,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z1104,(R Z6899 u6 6),Z1104,Z1104⟩,(R u44 Z2175 44),(R u57 Z3124 57)⟩,⟨⟨(R u72 Z384 72),(R Z5412 u120 120),(R u72 Z384 72),(R u72 Z384 72)⟩,⟨(R u91 Z1393 91),(R Z7023 u6 6),(R u91 Z1393 91),(R u91 Z1393 91)⟩,(R u48 (R u44 Z2447 44) 48),(R Z3313 u112 112)⟩,⟨⟨Z666,(R Z6058 u6 6),Z666,Z666⟩,⟨Z1548,Z7304,Z1548,Z1548⟩,Z2662,Z3617⟩,⟨⟨(R u65 Z859 65),Z6570,(R u65 Z859 65),(R u65 Z859 65)⟩,⟨(R Z1869 u108 108),Z7484,(R Z1869 u108 108),(R Z1869 u108 108)⟩,Z2870,(R Z4105 u120 120)⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4989,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R Z1170 u24 24),(R Z6938 u6 6),(R Z1170 u24 24),(R Z1170 u24 24)⟩,(R u44 (R Z2247 u36 36) 44),Z3181⟩,⟨⟨(R u10 (R u1 Z415 1) 10),(R Z5614 u36 36),(R u10 (R u1 Z415 1) 10),(R u10 (R u1 Z415 1) 10)⟩,⟨(R u91 Z1428 91),Z7060,(R u91 Z1428 91),(R u91 Z1428 91)⟩,Z2541,Z3355⟩,⟨⟨Z700,(R Z6095 u6 6),Z700,Z700⟩,⟨(R u91 Z1597 91),Z7390,(R u91 Z1597 91),(R u91 Z1597 91)⟩,Z2700,Z3694⟩,⟨⟨Z920,(R (R Z6718 u6 6) u85 85),Z920,Z920⟩,⟨(R u101 Z1902 101),Z7553,(R u101 Z1902 101),(R u101 Z1902 101)⟩,(R u121 Z2939 121),Z4318⟩⟩,⟨⟨⟨(R u65 Z129 65),Z5071,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R u57 (R u27 Z1269 27) 57),(R Z6958 u6 6),(R u57 (R u27 Z1269 27) 57),(R u57 (R u27 Z1269 27) 57)⟩,Z2329,Z3206⟩,⟨⟨(R u27 Z531 27),(R Z5782 u36 36),(R u27 Z531 27),(R u27 Z531 27)⟩,⟨(R Z1499 u85 85),Z7087,(R Z1499 u85 85),(R Z1499 u85 85)⟩,(R u98 Z2581 98),Z3446⟩,⟨⟨Z733,Z6295,Z733,Z733⟩,⟨(R u37 (R u1 Z1672 1) 37),(R Z7419 u85 85),(R u37 (R u1 Z1672 1) 37),(R u37 (R u1 Z1672 1) 37)⟩,(R Z2777 u38 38),Z3827⟩,⟨⟨(R u91 Z979 91),Z6782,(R u91 Z979 91),(R u91 Z979 91)⟩,⟨(R u37 Z1969 37),Z7706,(R u37 Z1969 37),(R u37 Z1969 37)⟩,(R u121 Z2975 121),Z4542⟩⟩,⟨⟨⟨(R u37 (R u1 Z212 1) 37),(R Z5307 u120 120),(R u37 (R u1 Z212 1) 37),(R u37 (R u1 Z212 1) 37)⟩,⟨(R Z1358 u74 74),(R Z6990 u6 6),(R Z1358 u74 74),(R Z1358 u74 74)⟩,Z2420,Z3266⟩,⟨⟨(R (R Z614 u74 74) u108 108),Z6000,(R (R Z614 u74 74) u108 108),(R (R Z614 u74 74) u108 108)⟩,⟨Z1516,Z7146,Z1516,Z1516⟩,Z2633,Z3522⟩,⟨⟨Z775,Z6333,Z775,Z775⟩,⟨Z1801,Z7459,Z1801,Z1801⟩,Z2830,Z3880⟩,⟨⟨Z1029,Z6857,Z1029,Z1029⟩,⟨(R (R (R Z2034 u8 8) u36 36) u38 38),Z7807,(R (R (R Z2034 u8 8) u36 36) u38 38),(R (R (R Z2034 u8 8) u36 36) u38 38)⟩,Z3052,Z4904⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4960,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u88 Z1134 88),(R Z6921 u6 6),(R u88 Z1134 88),(R u88 Z1134 88)⟩,(R Z2217 u108 108),(R u121 Z3138 121)⟩,⟨⟨(R u72 Z390 72),Z5441,(R u72 Z390 72),(R u72 Z390 72)⟩,⟨(R u27 Z1398 27),(R Z7027 u6 6),(R u27 Z1398 27),(R u27 Z1398 27)⟩,(R u48 Z2451 48),Z3317⟩,⟨⟨Z671,(R Z6069 u6 6),Z671,Z671⟩,⟨(R u27 Z1554 27),Z7316,(R u27 Z1554 27),(R u27 Z1554 27)⟩,(R Z2673 u36 36),Z3645⟩,⟨⟨Z885,Z6608,Z885,Z885⟩,⟨(R u37 Z1882 37),(R Z7493 u85 85),(R u37 Z1882 37),(R u37 Z1882 37)⟩,(R Z2881 u24 24),Z4154⟩⟩,⟨⟨⟨(R u98 (R u65 Z68 65) 98),(R Z5012 u36 36),(R u98 (R u65 Z68 65) 98),(R u98 (R u65 Z68 65) 98)⟩,⟨(R u88 Z1184 88),(R Z6943 u6 6),(R u88 Z1184 88),(R u88 Z1184 88)⟩,(R u37 Z2291 37),Z3193⟩,⟨⟨(R u65 Z447 65),(R Z5659 u120 120),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1447,Z7066,Z1447,Z1447⟩,Z2556,Z3384⟩,⟨⟨Z707,Z6110,Z707,Z707⟩,⟨(R Z1628 u24 24),Z7402,(R Z1628 u24 24),(R Z1628 u24 24)⟩,(R u37 Z2720 37),Z3756⟩,⟨⟨Z930,(R Z6725 u6 6),Z930,Z930⟩,⟨(R u101 Z1933 101),Z7563,(R u101 Z1933 101),(R u101 Z1933 101)⟩,(R u121 Z2943 121),Z4390⟩⟩,⟨⟨⟨(R Z162 u8 8),Z5090,(R Z162 u8 8),(R Z162 u8 8)⟩,⟨(R u121 (R u91 Z1295 91) 121),(R (R Z6965 u6 6) u85 85),(R u121 (R u91 Z1295 91) 121),(R u121 (R u91 Z1295 91) 121)⟩,Z2362,Z3233⟩,⟨⟨(R u91 Z548 91),(R Z5788 u36 36),(R u91 Z548 91),(R u91 Z548 91)⟩,⟨Z1503,(R Z7096 u85 85),Z1503,Z1503⟩,(R u98 Z2586 98),Z3471⟩,⟨⟨Z753,Z6308,Z753,Z753⟩,⟨(R u98 Z1753 98),Z7436,(R u98 Z1753 98),(R u98 Z1753 98)⟩,(R Z2800 u120 120),Z3835⟩,⟨⟨Z992,Z6788,Z992,Z992⟩,⟨(R u37 Z1973 37),Z7710,(R u37 Z1973 37),(R u37 Z1973 37)⟩,(R u121 Z2979 121),(R Z4586 u36 36)⟩⟩,⟨⟨⟨(R u101 (R u65 Z238 65) 101),(R Z5377 u36 36),(R u101 (R u65 Z238 65) 101),(R u101 (R u65 Z238 65) 101)⟩,⟨(R u91 Z1379 91),(R Z7004 u6 6),(R u91 Z1379 91),(R u91 Z1379 91)⟩,(R Z2430 u112 112),Z3275⟩,⟨⟨Z621,(R Z6032 u6 6),Z621,Z621⟩,⟨Z1531,Z7150,Z1531,Z1531⟩,Z2644,Z3566⟩,⟨⟨Z783,Z6340,Z783,Z783⟩,⟨(R Z1814 u97 97),Z7464,(R Z1814 u97 97),(R Z1814 u97 97)⟩,Z2852,Z3886⟩,⟨⟨Z1039,Z6861,Z1039,Z1039⟩,⟨(R u121 Z2093 121),Z7852,(R u121 Z2093 121),(R u121 Z2093 121)⟩,Z3074,Z4909⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z4919,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨Z1065,(R Z6890 u6 6),Z1065,Z1065⟩,(R Z2112 u97 97),(R Z3101 u108 108)⟩,⟨⟨(R Z323 u8 8),Z5387,(R Z323 u8 8),(R Z323 u8 8)⟩,⟨(R u91 Z1384 91),(R Z7010 u6 6),(R u91 Z1384 91),(R u91 Z1384 91)⟩,(R u48 Z2439 48),(R u48 Z3283 48)⟩,⟨⟨Z640,(R Z6043 u6 6),Z640,Z640⟩,⟨Z1538,Z7293,Z1538,Z1538⟩,Z2649,Z3589⟩,⟨⟨(R Z798 u8 8),Z6370,(R Z798 u8 8),(R Z798 u8 8)⟩,⟨(R u98 Z1848 98),Z7476,(R u98 Z1848 98),(R u98 Z1848 98)⟩,(R Z2857 u120 120),Z4071⟩⟩,⟨⟨⟨(R u65 Z29 65),Z4979,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1140,(R Z6928 u6 6),Z1140,Z1140⟩,(R u48 (R u44 Z2229 44) 48),(R u121 Z3150 121)⟩,⟨⟨(R u88 (R u72 Z396 72) 88),Z5478,(R u88 (R u72 Z396 72) 88),(R u88 (R u72 Z396 72) 88)⟩,⟨(R u27 Z1403 27),(R Z7032 u6 6),(R u27 Z1403 27),(R u27 Z1403 27)⟩,(R u121 Z2516 121),Z3326⟩,⟨⟨(R u10 Z678 10),(R Z6080 u6 6),(R u10 Z678 10),(R u10 Z678 10)⟩,⟨(R u27 Z1571 27),Z7362,(R u27 Z1571 27),(R u27 Z1571 27)⟩,Z2687,Z3665⟩,⟨⟨Z904,Z6693,Z904,Z904⟩,⟨(R u101 Z1891 101),Z7538,(R u101 Z1891 101),(R u101 Z1891 101)⟩,(R u121 Z2930 121),Z4206⟩⟩,⟨⟨⟨(R u1 Z91 1),(R Z5020 u36 36),(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R u88 (R u72 Z1235 72) 88),(R Z6950 u6 6),(R u88 (R u72 Z1235 72) 88),(R u88 (R u72 Z1235 72) 88)⟩,(R u101 Z2311 101),Z3198⟩,⟨⟨(R u10 Z475 10),(R Z5716 u36 36),(R u10 Z475 10),(R u10 Z475 10)⟩,⟨Z1470,Z7074,Z1470,Z1470⟩,Z2571,Z3412⟩,⟨⟨(R Z719 u74 74),Z6161,(R Z719 u74 74),(R Z719 u74 74)⟩,⟨(R u88 Z1641 88),Z7408,(R u88 Z1641 88),(R u88 Z1641 88)⟩,(R u101 Z2740 101),Z3811⟩,⟨⟨Z935,(R Z6730 u6 6),Z935,Z935⟩,⟨(R u101 Z1939 101),(R Z7597 u85 85),(R u101 Z1939 101),(R u101 Z1939 101)⟩,(R u57 Z2950 57),(R Z4474 u36 36)⟩⟩,⟨⟨⟨Z176,(R (R Z5153 u36 36) u120 120),Z176,Z176⟩,⟨Z1329,(R (R Z6970 u6 6) u85 85),Z1329,Z1329⟩,(R Z2379 u112 112),Z3246⟩,⟨⟨Z565,(R Z5863 u120 120),Z565,Z565⟩,⟨Z1508,Z7119,Z1508,Z1508⟩,Z2604,Z3496⟩,⟨⟨Z765,Z6320,Z765,Z765⟩,⟨(R u98 (R Z1763 u97 97) 98),Z7442,(R u98 (R Z1763 u97 97) 98),(R u98 (R Z1763 u97 97) 98)⟩,(R Z2805 u120 120),Z3861⟩,⟨⟨(R Z1011 u24 24),Z6798,(R Z1011 u24 24),(R Z1011 u24 24)⟩,⟨(R u101 Z1995 101),Z7783,(R u101 Z1995 101),(R u101 Z1995 101)⟩,(R u57 (R u27 Z3012 27) 57),Z4682⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z4938,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z1095,(R Z6896 u6 6),Z1095,Z1095⟩,(R u98 Z2160 98),(R u57 Z3112 57)⟩,⟨⟨Z352,Z5405,Z352,Z352⟩,⟨(R u91 Z1389 91),(R Z7014 u6 6),(R u91 Z1389 91),(R u91 Z1389 91)⟩,(R u48 Z2443 48),Z3303⟩,⟨⟨Z647,(R (R Z6049 u6 6) u85 85),Z647,Z647⟩,⟨Z1545,Z7301,Z1545,Z1545⟩,Z2656,Z3614⟩,⟨⟨(R Z826 u112 112),(R Z6441 u85 85),(R Z826 u112 112),(R Z826 u112 112)⟩,⟨(R u98 Z1856 98),Z7481,(R u98 Z1856 98),(R u98 Z1856 98)⟩,Z2862,(R Z4082 u36 36)⟩⟩,⟨⟨⟨(R u10 (R u1 Z37 1) 10),Z4985,(R u10 (R u1 Z37 1) 10),(R u10 (R u1 Z37 1) 10)⟩,⟨Z1160,(R (R Z6933 u6 6) u85 85),Z1160,Z1160⟩,(R u48 (R u44 Z2236 44) 48),Z3178⟩,⟨⟨Z406,Z5596,Z406,Z406⟩,⟨(R u91 Z1423 91),(R Z7036 u6 6),(R u91 Z1423 91),(R u91 Z1423 91)⟩,(R u121 Z2529 121),Z3351⟩,⟨⟨Z687,(R Z6090 u6 6),Z687,Z687⟩,⟨(R u91 Z1590 91),Z7374,(R u91 Z1590 91),(R u91 Z1590 91)⟩,(R Z2696 u120 120),Z3689⟩,⟨⟨Z908,(R Z6715 u6 6),Z908,Z908⟩,⟨(R u101 Z1896 101),Z7543,(R u101 Z1896 101),(R u101 Z1896 101)⟩,(R u121 Z2934 121),Z4250⟩⟩,⟨⟨⟨(R u65 Z125 65),Z5033,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨(R (R u88 Z1249 88) u120 120),(R Z6955 u6 6),(R (R u88 Z1249 88) u120 120),(R (R u88 Z1249 88) u120 120)⟩,(R u101 Z2320 101),Z3202⟩,⟨⟨(R u10 Z483 10),(R Z5778 u36 36),(R u10 Z483 10),(R u10 Z483 10)⟩,⟨(R Z1495 u85 85),Z7079,(R Z1495 u85 85),(R Z1495 u85 85)⟩,Z2578,Z3441⟩,⟨⟨Z724,Z6264,Z724,Z724⟩,⟨Z1651,(R Z7415 u85 85),Z1651,Z1651⟩,Z2768,Z3823⟩,⟨⟨(R u91 Z971 91),Z6771,(R u91 Z971 91),(R u91 Z971 91)⟩,⟨(R u37 Z1960 37),(R Z7619 u85 85),(R u37 Z1960 37),(R u37 Z1960 37)⟩,(R u57 Z2955 57),Z4502⟩⟩,⟨⟨⟨Z191,Z5220,Z191,Z191⟩,⟨Z1355,(R Z6987 u6 6),Z1355,Z1355⟩,(R u48 Z2389 48),Z3259⟩,⟨⟨(R u44 Z583 44),Z5972,(R u44 Z583 44),(R u44 Z583 44)⟩,⟨Z1513,Z7127,Z1513,Z1513⟩,Z2627,Z3517⟩,⟨⟨Z772,Z6328,Z772,Z772⟩,⟨(R Z1788 u36 36),Z7456,(R Z1788 u36 36),(R Z1788 u36 36)⟩,Z2815,Z3868⟩,⟨⟨(R u88 Z1026 88),Z6848,(R u88 Z1026 88),(R u88 Z1026 88)⟩,⟨(R u101 Z1999 101),Z7804,(R u101 Z1999 101),(R u101 Z1999 101)⟩,(R u121 (R u91 Z3038 91) 121),(R Z4710 u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z4954,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z1113,(R Z6900 u6 6),Z1113,Z1113⟩,Z2207,(R u121 Z3132 121)⟩,⟨⟨(R u88 (R u72 Z385 72) 88),Z5431,(R u88 (R u72 Z385 72) 88),(R u88 (R u72 Z385 72) 88)⟩,⟨Z1394,(R Z7024 u6 6),Z1394,Z1394⟩,(R u48 (R u44 Z2448 44) 48),(R (R Z3314 u112 112) u120 120)⟩,⟨⟨Z668,(R Z6060 u6 6),Z668,Z668⟩,⟨Z1549,Z7305,Z1549,Z1549⟩,Z2665,Z3619⟩,⟨⟨(R u65 Z866 65),Z6572,(R u65 Z866 65),(R u65 Z866 65)⟩,⟨(R u37 Z1879 37),Z7486,(R u37 Z1879 37),(R u37 Z1879 37)⟩,Z2871,Z4138⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z4992 u36 36),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u88 Z1181 88),(R Z6940 u6 6),(R u88 Z1181 88),(R u88 Z1181 88)⟩,Z2276,Z3187⟩,⟨⟨(R u1 Z417 1),(R Z5616 u36 36),(R u1 Z417 1),(R u1 Z417 1)⟩,⟨(R u91 Z1429 91),Z7062,(R u91 Z1429 91),(R u91 Z1429 91)⟩,Z2545,Z3357⟩,⟨⟨Z701,(R Z6096 u6 6),Z701,Z701⟩,⟨(R u91 Z1598 91),Z7392,(R u91 Z1598 91),(R u91 Z1598 91)⟩,(R u37 Z2703 37),Z3696⟩,⟨⟨Z924,(R Z6720 u6 6),Z924,Z924⟩,⟨(R u101 Z1903 101),Z7557,(R u101 Z1903 101),(R u101 Z1903 101)⟩,(R u121 Z2940 121),Z4322⟩⟩,⟨⟨⟨(R u65 Z130 65),Z5076,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R u57 (R u27 Z1270 27) 57),(R (R Z6960 u6 6) u85 85),(R u57 (R u27 Z1270 27) 57),(R u57 (R u27 Z1270 27) 57)⟩,(R u48 Z2341 48),Z3207⟩,⟨⟨(R u91 Z541 91),(R (R Z5783 u36 36) u120 120),(R u91 Z541 91),(R u91 Z541 91)⟩,⟨Z1500,Z7089,Z1500,Z1500⟩,Z2582,Z3447⟩,⟨⟨Z739,Z6296,Z739,Z739⟩,⟨(R u37 (R u1 Z1677 1) 37),(R Z7420 u85 85),(R u37 (R u1 Z1677 1) 37),(R u37 (R u1 Z1677 1) 37)⟩,(R Z2778 u38 38),Z3828⟩,⟨⟨(R u91 Z980 91),Z6784,(R u91 Z980 91),(R u91 Z980 91)⟩,⟨(R u37 Z1970 37),Z7707,(R u37 Z1970 37),(R u37 Z1970 37)⟩,(R u121 Z2976 121),Z4546⟩⟩,⟨⟨⟨(R u37 (R u1 Z213 1) 37),Z5314,(R u37 (R u1 Z213 1) 37),(R u37 (R u1 Z213 1) 37)⟩,⟨(R u27 Z1363 27),(R Z6991 u6 6),(R u27 Z1363 27),(R u27 Z1363 27)⟩,Z2424,(R u48 Z3270 48)⟩,⟨⟨(R (R Z615 u74 74) u108 108),Z6021,(R (R Z615 u74 74) u108 108),(R (R Z615 u74 74) u108 108)⟩,⟨Z1517,Z7147,Z1517,Z1517⟩,Z2639,Z3524⟩,⟨⟨Z776,Z6334,Z776,Z776⟩,⟨Z1811,Z7460,Z1811,Z1811⟩,Z2843,Z3881⟩,⟨⟨Z1030,Z6858,Z1030,Z1030⟩,⟨(R u72 Z2044 72),Z7808,(R u72 Z2044 72),(R u72 Z2044 72)⟩,(R u44 Z3066 44),Z4905⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R Z4962 u120 120),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u88 Z1135 88),(R Z6923 u6 6),(R u88 Z1135 88),(R u88 Z1135 88)⟩,(R Z2219 u108 108),(R u121 Z3142 121)⟩,⟨⟨(R u88 (R u72 Z391 72) 88),Z5443,(R u88 (R u72 Z391 72) 88),(R u88 (R u72 Z391 72) 88)⟩,⟨(R u27 Z1399 27),(R Z7028 u6 6),(R u27 Z1399 27),(R u27 Z1399 27)⟩,(R u48 (R u44 Z2452 44) 48),Z3319⟩,⟨⟨(R u10 Z672 10),(R Z6070 u6 6),(R u10 Z672 10),(R u10 Z672 10)⟩,⟨(R u27 Z1558 27),Z7317,(R u27 Z1558 27),(R u27 Z1558 27)⟩,Z2675,Z3649⟩,⟨⟨Z894,Z6614,Z894,Z894⟩,⟨(R u37 Z1883 37),Z7514,(R u37 Z1883 37),(R u37 Z1883 37)⟩,(R Z2885 u24 24),Z4158⟩⟩,⟨⟨⟨(R u98 (R u65 Z71 65) 98),(R Z5013 u36 36),(R u98 (R u65 Z71 65) 98),(R u98 (R u65 Z71 65) 98)⟩,⟨(R Z1200 u85 85),(R Z6944 u6 6),(R Z1200 u85 85),(R Z1200 u85 85)⟩,Z2299,Z3194⟩,⟨⟨(R u65 Z450 65),Z5661,(R u65 Z450 65),(R u65 Z450 65)⟩,⟨Z1449,Z7068,Z1449,Z1449⟩,Z2559,Z3385⟩,⟨⟨Z711,Z6111,Z711,Z711⟩,⟨Z1629,Z7403,Z1629,Z1629⟩,(R u101 Z2729 101),Z3763⟩,⟨⟨Z931,(R Z6726 u6 6),Z931,Z931⟩,⟨(R u101 Z1934 101),Z7565,(R u101 Z1934 101),(R u101 Z1934 101)⟩,(R u121 Z2944 121),Z4398⟩⟩,⟨⟨⟨(R (R Z163 u8 8) u36 36),Z5091,(R (R Z163 u8 8) u36 36),(R (R Z163 u8 8) u36 36)⟩,⟨(R u121 (R u91 Z1296 91) 121),(R (R Z6966 u6 6) u85 85),(R u121 (R u91 Z1296 91) 121),(R u121 (R u91 Z1296 91) 121)⟩,Z2374,Z3234⟩,⟨⟨(R u91 Z554 91),Z5793,(R u91 Z554 91),(R u91 Z554 91)⟩,⟨Z1504,(R Z7099 u85 85),Z1504,Z1504⟩,(R u98 Z2587 98),Z3488⟩,⟨⟨Z754,Z6313,Z754,Z754⟩,⟨(R u98 Z1754 98),Z7438,(R u98 Z1754 98),(R u98 Z1754 98)⟩,(R Z2801 u120 120),Z3840⟩,⟨⟨Z1003,Z6789,Z1003,Z1003⟩,⟨(R u37 Z1974 37),Z7770,(R u37 Z1974 37),(R u37 Z1974 37)⟩,(R u121 Z2980 121),Z4598⟩⟩,⟨⟨⟨(R u72 Z287 72),(R (R Z5378 u36 36) u120 120),(R u72 Z287 72),(R u72 Z287 72)⟩,⟨(R u91 Z1380 91),(R Z7005 u6 6),(R u91 Z1380 91),(R u91 Z1380 91)⟩,(R Z2432 u112 112),Z3277⟩,⟨⟨Z624,(R Z6038 u6 6),Z624,Z624⟩,⟨Z1532,Z7151,Z1532,Z1532⟩,Z2645,Z3568⟩,⟨⟨(R u48 Z784 48),Z6341,(R u48 Z784 48),(R u48 Z784 48)⟩,⟨(R Z1815 u97 97),Z7465,(R Z1815 u97 97),(R Z1815 u97 97)⟩,(R Z2853 u120 120),Z3951⟩,⟨⟨Z1043,(R Z6885 u6 6),Z1043,Z1043⟩,(R u121 Z2096 121),Z3089,(R Z4911 u36 36)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z4922,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z1066,(R Z6892 u6 6),Z1066,Z1066⟩,Z2117,(R Z3102 u108 108)⟩,⟨⟨(R Z324 u8 8),Z5394,(R Z324 u8 8),(R Z324 u8 8)⟩,⟨(R u91 Z1385 91),(R Z7011 u6 6),(R u91 Z1385 91),(R u91 Z1385 91)⟩,(R u48 (R u44 Z2440 44) 48),(R u48 Z3284 48)⟩,⟨⟨Z642,(R Z6044 u6 6),Z642,Z642⟩,⟨Z1539,(R Z7294 u85 85),Z1539,Z1539⟩,Z2651,Z3591⟩,⟨⟨(R u72 Z805 72),Z6392,(R u72 Z805 72),(R u72 Z805 72)⟩,⟨Z1850,Z7477,Z1850,Z1850⟩,Z2858,Z4074⟩⟩,⟨⟨⟨(R u65 Z31 65),Z4980,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1141,(R Z6930 u6 6),Z1141,Z1141⟩,(R u48 (R u44 Z2230 44) 48),Z3155⟩,⟨⟨(R u88 (R u72 Z398 72) 88),(R Z5550 u36 36),(R u88 (R u72 Z398 72) 88),(R u88 (R u72 Z398 72) 88)⟩,⟨(R u27 Z1404 27),(R Z7033 u6 6),(R u27 Z1404 27),(R u27 Z1404 27)⟩,(R u121 Z2519 121),Z3327⟩,⟨⟨Z681,(R Z6082 u6 6),Z681,Z681⟩,⟨(R u91 Z1580 91),Z7371,(R u91 Z1580 91),(R u91 Z1580 91)⟩,Z2688,Z3666⟩,⟨⟨Z905,Z6694,Z905,Z905⟩,⟨(R u101 Z1892 101),Z7540,(R u101 Z1892 101),(R u101 Z1892 101)⟩,(R u121 Z2931 121),Z4210⟩⟩,⟨⟨⟨(R u1 Z92 1),Z5021,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R u88 (R u72 Z1239 72) 88),(R Z6951 u6 6),(R u88 (R u72 Z1239 72) 88),(R u88 (R u72 Z1239 72) 88)⟩,(R u101 Z2313 101),Z3199⟩,⟨⟨(R u10 Z480 10),(R Z5748 u120 120),(R u10 Z480 10),(R u10 Z480 10)⟩,⟨Z1476,Z7076,Z1476,Z1476⟩,(R u98 Z2573 98),Z3413⟩,⟨⟨(R Z720 u74 74),Z6234,(R Z720 u74 74),(R Z720 u74 74)⟩,⟨(R u88 Z1646 88),Z7409,(R u88 Z1646 88),(R u88 Z1646 88)⟩,(R Z2748 u85 85),Z3813⟩,⟨⟨(R u27 Z941 27),Z6733,(R u27 Z941 27),(R u27 Z941 27)⟩,⟨(R u101 Z1940 101),(R Z7606 u85 85),(R u101 Z1940 101),(R u101 Z1940 101)⟩,(R u57 Z2951 57),(R Z4475 u36 36)⟩⟩,⟨⟨⟨(R u72 Z184 72),(R Z5154 u36 36),(R u72 Z184 72),(R u72 Z184 72)⟩,⟨Z1344,(R Z6983 u6 6),Z1344,Z1344⟩,Z2380,Z3247⟩,⟨⟨(R u10 Z576 10),(R Z5954 u6 6),(R u10 Z576 10),(R u10 Z576 10)⟩,⟨Z1509,Z7120,Z1509,Z1509⟩,Z2621,Z3508⟩,⟨⟨Z768,Z6325,Z768,Z768⟩,⟨Z1765,Z7443,Z1765,Z1765⟩,Z2806,Z3862⟩,⟨⟨(R Z1014 u24 24),Z6802,(R Z1014 u24 24),(R Z1014 u24 24)⟩,⟨(R u101 Z1996 101),Z7786,(R u101 Z1996 101),(R u101 Z1996 101)⟩,(R u57 (R u27 Z3014 27) 57),Z4686⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z4939,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z1100,(R Z6897 u6 6),Z1100,Z1100⟩,(R (R Z2166 u74 74) u108 108),(R u57 Z3117 57)⟩,⟨⟨(R u88 (R u72 Z382 72) 88),(R Z5408 u120 120),(R u88 (R u72 Z382 72) 88),(R u88 (R u72 Z382 72) 88)⟩,⟨(R u91 Z1390 91),(R Z7015 u6 6),(R u91 Z1390 91),(R u91 Z1390 91)⟩,(R u48 Z2444 48),(R (R Z3311 u112 112) u120 120)⟩,⟨⟨Z660,(R (R Z6050 u6 6) u85 85),Z660,Z660⟩,⟨Z1546,Z7302,Z1546,Z1546⟩,Z2658,Z3615⟩,⟨⟨Z830,Z6502,Z830,Z830⟩,⟨(R u98 Z1857 98),Z7482,(R u98 Z1857 98),(R u98 Z1857 98)⟩,Z2865,Z4098⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z4987 u120 120),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1162,(R Z6935 u6 6),Z1162,Z1162⟩,(R u44 Z2239 44),Z3179⟩,⟨⟨(R u10 (R u1 Z408 1) 10),(R Z5604 u120 120),(R u10 (R u1 Z408 1) 10),(R u10 (R u1 Z408 1) 10)⟩,⟨(R u91 Z1424 91),Z7053,(R u91 Z1424 91),(R u91 Z1424 91)⟩,(R u121 Z2532 121),Z3352⟩,⟨⟨(R u10 Z690 10),(R Z6093 u6 6),(R u10 Z690 10),(R u10 Z690 10)⟩,⟨(R u91 Z1591 91),Z7375,(R u91 Z1591 91),(R u91 Z1591 91)⟩,(R Z2698 u120 120),Z3690⟩,⟨⟨Z909,(R Z6716 u6 6),Z909,Z909⟩,⟨(R u101 Z1897 101),Z7544,(R u101 Z1897 101),(R u101 Z1897 101)⟩,(R u121 Z2936 121),Z4266⟩⟩,⟨⟨⟨(R u65 Z126 65),(R Z5051 u120 120),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R u57 (R u27 Z1258 27) 57),(R Z6956 u6 6),(R u57 (R u27 Z1258 27) 57),(R u57 (R u27 Z1258 27) 57)⟩,(R u101 Z2322 101),Z3203⟩,⟨⟨(R u10 Z485 10),(R (R Z5779 u36 36) u120 120),(R u10 Z485 10),(R u10 Z485 10)⟩,⟨Z1496,Z7080,Z1496,Z1496⟩,(R u98 Z2579 98),Z3443⟩,⟨⟨Z726,Z6293,Z726,Z726⟩,⟨(R u88 Z1652 88),(R Z7417 u85 85),(R u88 Z1652 88),(R u88 Z1652 88)⟩,(R Z2774 u38 38),Z3824⟩,⟨⟨(R u91 Z973 91),Z6779,(R u91 Z973 91),(R u91 Z973 91)⟩,⟨(R u37 Z1961 37),(R Z7629 u85 85),(R u37 Z1961 37),(R u37 Z1961 37)⟩,(R u121 Z2973 121),Z4530⟩⟩,⟨⟨⟨Z194,(R Z5269 u36 36),Z194,Z194⟩,⟨(R Z1356 u74 74),(R Z6988 u6 6),(R Z1356 u74 74),(R Z1356 u74 74)⟩,(R u48 Z2392 48),Z3260⟩,⟨⟨(R Z612 u74 74),Z5998,(R Z612 u74 74),(R Z612 u74 74)⟩,⟨Z1514,Z7137,Z1514,Z1514⟩,Z2630,Z3519⟩,⟨⟨Z773,Z6330,Z773,Z773⟩,⟨Z1799,Z7457,Z1799,Z1799⟩,Z2827,Z3874⟩,⟨⟨(R u88 Z1027 88),Z6850,(R u88 Z1027 88),(R u88 Z1027 88)⟩,⟨(R u101 Z2000 101),Z7805,(R u101 Z2000 101),(R u101 Z2000 101)⟩,(R u121 (R u91 Z3040 91) 121),(R Z4714 u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z4956 u36 36),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u88 Z1132 88),(R Z6917 u6 6),(R u88 Z1132 88),(R u88 Z1132 88)⟩,Z2209,(R u121 Z3136 121)⟩,⟨⟨(R u88 (R u72 Z387 72) 88),Z5432,(R u88 (R u72 Z387 72) 88),(R u88 (R u72 Z387 72) 88)⟩,⟨(R u27 Z1395 27),(R Z7025 u6 6),(R u27 Z1395 27),(R u27 Z1395 27)⟩,(R u48 Z2449 48),(R (R Z3315 u112 112) u120 120)⟩,⟨⟨Z669,(R Z6066 u6 6),Z669,Z669⟩,⟨Z1550,Z7306,Z1550,Z1550⟩,(R Z2668 u36 36),Z3642⟩,⟨⟨(R Z878 u85 85),Z6593,(R Z878 u85 85),(R Z878 u85 85)⟩,⟨(R u37 Z1880 37),Z7487,(R u37 Z1880 37),(R u37 Z1880 37)⟩,Z2873,Z4146⟩⟩,⟨⟨⟨(R u98 (R u65 Z65 65) 98),Z5000,(R u98 (R u65 Z65 65) 98),(R u98 (R u65 Z65 65) 98)⟩,⟨(R u88 Z1182 88),(R Z6941 u6 6),(R u88 Z1182 88),(R u88 Z1182 88)⟩,(R u37 Z2278 37),Z3188⟩,⟨⟨(R u1 Z424 1),Z5629,(R u1 Z424 1),(R u1 Z424 1)⟩,⟨(R u91 Z1430 91),Z7064,(R u91 Z1430 91),(R u91 Z1430 91)⟩,Z2548,Z3359⟩,⟨⟨Z705,(R Z6098 u6 6),Z705,Z705⟩,⟨Z1606,Z7394,Z1606,Z1606⟩,(R u37 Z2710 37),Z3727⟩,⟨⟨Z927,(R Z6722 u6 6),Z927,Z927⟩,⟨(R u101 (R Z1904 u97 97) 101),Z7561,(R u101 (R Z1904 u97 97) 101),(R u101 (R Z1904 u97 97) 101)⟩,(R u121 Z2941 121),Z4346⟩⟩,⟨⟨⟨Z139,(R Z5078 u36 36),Z139,Z139⟩,⟨(R u121 (R u91 Z1284 91) 121),(R (R Z6962 u6 6) u85 85),(R u121 (R u91 Z1284 91) 121),(R u121 (R u91 Z1284 91) 121)⟩,(R u48 Z2345 48),Z3209⟩,⟨⟨(R u91 Z544 91),(R (R Z5785 u36 36) u120 120),(R u91 Z544 91),(R u91 Z544 91)⟩,⟨Z1501,Z7091,Z1501,Z1501⟩,(R u98 Z2583 98),Z3460⟩,⟨⟨Z747,(R Z6298 u85 85),Z747,Z747⟩,⟨(R u98 Z1749 98),(R Z7421 u85 85),(R u98 Z1749 98),(R u98 Z1749 98)⟩,Z2784,Z3829⟩,⟨⟨(R u91 Z982 91),Z6785,(R u91 Z982 91),(R u91 Z982 91)⟩,⟨(R u37 Z1971 37),Z7708,(R u37 Z1971 37),(R u37 Z1971 37)⟩,(R u121 Z2977 121),(R Z4566 u36 36)⟩⟩,⟨⟨⟨(R u101 (R u65 Z227 65) 101),(R Z5317 u36 36),(R u101 (R u65 Z227 65) 101),(R u101 (R u65 Z227 65) 101)⟩,⟨(R u27 Z1377 27),(R Z7001 u6 6),(R u27 Z1377 27),(R u27 Z1377 27)⟩,Z2427,Z3273⟩,⟨⟨(R Z616 u108 108),Z6027,(R Z616 u108 108),(R Z616 u108 108)⟩,⟨Z1518,Z7148,Z1518,Z1518⟩,Z2641,Z3525⟩,⟨⟨Z777,Z6336,Z777,Z777⟩,⟨(R Z1812 u97 97),Z7462,(R Z1812 u97 97),(R Z1812 u97 97)⟩,Z2845,Z3882⟩,⟨⟨(R u88 Z1032 88),Z6859,(R u88 Z1032 88),(R u88 Z1032 88)⟩,⟨(R (R Z2058 u112 112) u120 120),Z7811,(R (R Z2058 u112 112) u120 120),(R (R Z2058 u112 112) u120 120)⟩,(R u44 Z3069 44),Z4907⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4963,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u88 Z1136 88),(R Z6924 u6 6),(R u88 Z1136 88),(R u88 Z1136 88)⟩,(R Z2220 u108 108),(R u121 Z3143 121)⟩,⟨⟨(R u72 Z392 72),Z5452,(R u72 Z392 72),(R u72 Z392 72)⟩,⟨(R u27 Z1400 27),(R Z7029 u6 6),(R u27 Z1400 27),(R u27 Z1400 27)⟩,(R u48 (R u44 Z2453 44) 48),Z3321⟩,⟨⟨Z674,(R Z6071 u6 6),Z674,Z674⟩,⟨(R u27 Z1559 27),(R Z7324 u85 85),(R u27 Z1559 27),(R u27 Z1559 27)⟩,Z2677,Z3651⟩,⟨⟨Z896,Z6616,Z896,Z896⟩,⟨(R u37 Z1885 37),Z7531,(R u37 Z1885 37),(R u37 Z1885 37)⟩,(R u57 Z2914 57),Z4166⟩⟩,⟨⟨⟨Z88,(R Z5016 u36 36),Z88,Z88⟩,⟨(R u88 Z1229 88),(R Z6945 u6 6),(R u88 Z1229 88),(R u88 Z1229 88)⟩,(R u101 Z2304 101),Z3195⟩,⟨⟨(R Z455 u74 74),(R Z5671 u36 36),(R Z455 u74 74),(R Z455 u74 74)⟩,⟨Z1455,(R Z7069 u85 85),Z1455,Z1455⟩,(R Z2562 u34 34),Z3386⟩,⟨⟨Z713,Z6112,Z713,Z713⟩,⟨(R Z1630 u24 24),Z7405,(R Z1630 u24 24),(R Z1630 u24 24)⟩,(R u101 Z2732 101),Z3778⟩,⟨⟨Z932,(R Z6727 u6 6),Z932,Z932⟩,⟨(R u101 (R u98 Z1936 98) 101),(R Z7580 u85 85),(R u101 (R u98 Z1936 98) 101),(R u101 (R u98 Z1936 98) 101)⟩,(R u121 Z2945 121),Z4422⟩⟩,⟨⟨⟨(R (R Z164 u8 8) u36 36),Z5115,(R (R Z164 u8 8) u36 36),(R (R Z164 u8 8) u36 36)⟩,⟨Z1307,(R (R Z6967 u6 6) u85 85),Z1307,Z1307⟩,(R Z2376 u112 112),Z3239⟩,⟨⟨(R u91 Z557 91),(R Z5853 u120 120),(R u91 Z557 91),(R u91 Z557 91)⟩,⟨Z1505,(R Z7101 u85 85),Z1505,Z1505⟩,Z2589,Z3489⟩,⟨⟨Z757,Z6315,Z757,Z757⟩,⟨(R u98 (R Z1759 u97 97) 98),Z7439,(R u98 (R Z1759 u97 97) 98),(R u98 (R Z1759 u97 97) 98)⟩,(R Z2802 u120 120),Z3854⟩,⟨⟨Z1004,Z6790,Z1004,Z1004⟩,⟨(R u101 Z1985 101),Z7771,(R u101 Z1985 101),(R u101 Z1985 101)⟩,(R u121 Z2981 121),Z4626⟩⟩,⟨⟨⟨Z298,(R Z5379 u36 36),Z298,Z298⟩,⟨(R u91 Z1381 91),(R Z7006 u6 6),(R u91 Z1381 91),(R u91 Z1381 91)⟩,Z2434,Z3279⟩,⟨⟨Z634,(R Z6040 u6 6),Z634,Z634⟩,⟨Z1533,Z7159,Z1533,Z1533⟩,Z2646,Z3572⟩,⟨⟨(R u48 Z787 48),Z6342,(R u48 Z787 48),(R u48 Z787 48)⟩,⟨(R Z1817 u97 97),Z7466,(R Z1817 u97 97),(R Z1817 u97 97)⟩,(R Z2854 u120 120),Z4050⟩,⟨⟨Z1044,(R Z6886 u6 6),Z1044,Z1044⟩,(R u121 Z2102 121),Z3093,Z4912⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p22266 ok22266)
